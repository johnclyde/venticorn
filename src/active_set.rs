use std::collections::{HashMap, HashSet};

use crate::clause::{Clause, ClauseTrace, LiteralTrace};
use crate::fingerprint::FingerprintUnifier;
use crate::literal::Literal;
use crate::pattern_tree::LiteralSet;
use crate::proof_step::{DirectDetail, DirectInfo, ProofStep, Rule, Truthiness};
use crate::rewrite_tree::{Rewrite, RewriteTree};
use crate::term::Term;
use crate::term_graph::{StepId, TermGraph, TermId};
use crate::unifier::{Scope, Unifier};

/// Indexes activated clauses for resolution, rewriting and simplification.
/// The indexes narrow the candidates for each inference. A lookup can still
/// examine a linear number of clauses when many share the same pattern.
#[derive(Clone)]
pub struct ActiveSet {
    // A vector for indexed reference
    steps: Vec<ProofStep>,

    // The long clauses (ie more than one literal) that we have proven.
    long_clauses: HashSet<Clause>,

    // The short clauses (ie just one literal) that we have proven.
    literal_set: LiteralSet,

    // An index of all the positive literals that we can do resolution with.
    positive_res_targets: FingerprintUnifier<ResolutionTarget>,

    // An index of all the negative literals that we can do resolution with.
    negative_res_targets: FingerprintUnifier<ResolutionTarget>,

    // A graph that encodes equalities and inequalities between terms.
    pub graph: TermGraph,

    // Information about every subterm that appears in an activated concrete literal,
    // except "true".
    subterms: Vec<SubtermInfo>,

    // An index to find the id of a subterm for an exact match.
    subterm_map: HashMap<Term, usize>,

    // An index to find the id of subterms for a pattern match.
    subterm_unifier: FingerprintUnifier<usize>,

    // A data structure to do the mechanical rewriting of subterms.
    rewrite_tree: RewriteTree,
}

/// A ResolutionTarget represents a literal that we could do resolution with.
#[derive(Clone)]
struct ResolutionTarget {
    // Which proof step the resolution target is in.
    step_index: usize,

    // Which literal within the clause the resolution target is in.
    literal_index: usize,

    // Whether we index starting with the left term of the literal.
    // (As opposed to the right term.)
    left: bool,
}

/// Information about a subterm that appears in an activated concrete literal.
#[derive(Clone)]
struct SubtermInfo {
    // The subterm itself
    term: Term,

    // Where the subterm occurs, in activated concrete literals.
    locations: Vec<SubtermLocation>,

    // The possible terms that this subterm can be rewritten to.
    // Note that this contains duplicates.
    // We do use duplicates to prevent factual-factual rewrites, but it is displeasing.
    rewrites: Vec<Rewrite>,

    // The inspiration id for a subterm is the first activated concrete proof step that contains it.
    inspiration_id: usize,
}

/// A SubtermLocation describes somewhere that the subterm exists among the activated clauses.
/// Subterm locations always refer to concrete single-literal clauses.
#[derive(Clone)]
struct SubtermLocation {
    // Which proof step the subterm is in.
    // The literal can be either positive or negative.
    target_id: usize,

    // Whether the subterm is in the left term of the literal.
    // (As opposed to the right one.)
    left: bool,

    // This is the path from the root term to the subterm.
    // An empty path means the root, so the whole term is the relevant subterm.
    path: Vec<usize>,
}

impl ActiveSet {
    pub fn new() -> ActiveSet {
        ActiveSet {
            steps: vec![],
            long_clauses: HashSet::new(),
            literal_set: LiteralSet::new(),
            positive_res_targets: FingerprintUnifier::new(),
            negative_res_targets: FingerprintUnifier::new(),
            graph: TermGraph::new(),
            subterms: vec![],
            subterm_map: HashMap::new(),
            subterm_unifier: FingerprintUnifier::new(),
            rewrite_tree: RewriteTree::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.steps.len()
    }

    fn is_known_long_clause(&self, clause: &Clause) -> bool {
        clause.literals.len() > 1 && self.long_clauses.contains(clause)
    }

    /// Finds all resolutions that can be done with a given proof step.
    /// The "new clause" is the one that is being activated, and the "old clause" is the existing one.
    pub fn find_resolutions(&self, new_step: &ProofStep, output: &mut Vec<ProofStep>) {
        let new_step_id = self.next_id();
        for (i, new_literal) in new_step.clause.literals.iter().enumerate() {
            let target_map = if new_literal.positive {
                &self.negative_res_targets
            } else {
                &self.positive_res_targets
            };

            let targets = target_map.find_unifying(&new_literal.left);
            for target in targets {
                let old_step = self.get_step(target.step_index);
                let flipped = !target.left;

                if new_step.truthiness == Truthiness::Factual
                    && old_step.truthiness == Truthiness::Factual
                {
                    // No global-global resolution
                    continue;
                }

                let step = if new_literal.positive {
                    self.try_resolution(
                        new_step_id,
                        new_step,
                        i,
                        target.step_index,
                        old_step,
                        target.literal_index,
                        flipped,
                    )
                } else {
                    self.try_resolution(
                        target.step_index,
                        old_step,
                        target.literal_index,
                        new_step_id,
                        new_step,
                        i,
                        flipped,
                    )
                };

                if let Some(step) = step {
                    output.push(step);
                }
            }
        }
    }

    /// Tries to do a resolution from two clauses. This works when two literals can be unified
    /// in such a way that they contradict each other.
    ///
    /// There are two ways that A = B and C != D can contradict.
    /// When u(A) = u(C) and u(B) = u(D), that is "not flipped".
    /// When u(A) = u(D) and u(B) = u(C), that is "flipped".
    ///
    /// To do resolution, one of the literals must be positive, and the other must be negative.
    fn try_resolution(
        &self,
        pos_id: usize,
        pos_step: &ProofStep,
        pos_index: usize,
        neg_id: usize,
        neg_step: &ProofStep,
        neg_index: usize,
        flipped: bool,
    ) -> Option<ProofStep> {
        let pos_clause = &pos_step.clause;
        assert!(pos_clause.literals[pos_index].positive);

        let neg_clause = &neg_step.clause;
        assert!(!neg_clause.literals[neg_index].positive);

        // Figure out which of the positive and negative clauses are long and short.
        let (short_id, short_step, short_index, long_id, long_step, long_index) =
            if pos_clause.len() < neg_clause.len() {
                (pos_id, pos_step, pos_index, neg_id, neg_step, neg_index)
            } else {
                (neg_id, neg_step, neg_index, pos_id, pos_step, pos_index)
            };
        let short_clause = &short_step.clause;
        let long_clause = &long_step.clause;

        // Do some heuristic filtering before trying unification, because unification is expensive.

        // We need only the simplest form of two-long-clause resolution.
        // Concluding from "A or B" and "not A or B" that "B" is true.
        // So let's allow that case, and return None otherwise.
        if short_clause.len() > 1 {
            if short_clause.len() != 2 || long_clause.len() != 2 {
                return None;
            }
        }

        // Check the non-matching short literal.
        // This code would support short clauses longer than two literals, if we wanted.
        for (i, literal) in short_clause.literals.iter().enumerate() {
            if i == short_index {
                continue;
            }
            if literal.has_any_variable() {
                return None;
            }
            if let Some(index) = long_clause.literals.iter().position(|lit| lit == literal) {
                if index == long_index {
                    // This is a weird case. Two different literals in the short clause
                    // match the same literal in the long clause.
                    return None;
                }

                // This is the good case, where the other parts of the short clause match
                // things already in the long clause, thus we can ignore them
                continue;
            }
            return None;
        }

        // Heuristics done. Let's unify.
        let mut unifier = Unifier::new();

        // The short clause is "left" scope and the long clause is "right" scope.
        // This is different from the "left" and "right" of the literals - unfortunately
        // "left" and "right" are a bit overloaded here.
        let short_a = &short_clause.literals[short_index].left;
        let short_b = &short_clause.literals[short_index].right;
        let (long_a, long_b) = if flipped {
            (
                &long_clause.literals[long_index].right,
                &long_clause.literals[long_index].left,
            )
        } else {
            (
                &long_clause.literals[long_index].left,
                &long_clause.literals[long_index].right,
            )
        };
        if !unifier.unify(Scope::LEFT, short_a, Scope::RIGHT, long_a) {
            return None;
        }
        if !unifier.unify(Scope::LEFT, short_b, Scope::RIGHT, long_b) {
            return None;
        }

        let mut literals = Vec::with_capacity(long_clause.len() - 1);
        let mut trace = Vec::with_capacity(long_clause.len());
        for (i, literal) in long_clause.literals.iter().enumerate() {
            if i == long_index {
                trace.push(LiteralTrace::Eliminated {
                    step: short_id,
                    flipped,
                });
                continue;
            }
            let left = unifier.apply(Scope::RIGHT, &literal.left);
            let right = unifier.apply(Scope::RIGHT, &literal.right);
            // The pivot direction applies only to the eliminated literal.
            let (literal, reversed) = Literal::new_with_flip(literal.positive, left, right);
            trace.push(LiteralTrace::Output {
                index: literals.len(),
                flipped: reversed,
            });
            literals.push(literal);
        }
        let (clause, trace) = ClauseTrace::from_inference(long_id, literals, trace);
        let mut step = ProofStep::resolution(long_id, long_step, short_id, short_step, clause);
        step.trace = Some(trace);
        Some(step)
    }

    /// Look for ways to rewrite a literal that is not yet in the active set.
    /// The literal must be concrete.
    /// The naming convention is that we use the pattern s->t to rewrite u in u ?= v.
    pub fn activate_rewrite_target(
        &mut self,
        target_id: usize,
        target_step: &ProofStep,
        output: &mut Vec<ProofStep>,
    ) {
        assert!(target_step.clause.len() == 1);
        let target_literal = &target_step.clause.literals[0];

        for (target_left, u, _) in target_literal.both_term_pairs() {
            let u_subterms = u.rewritable_subterms();

            for (path, u_subterm) in u_subterms {
                let u_subterm_id = if let Some(id) = self.subterm_map.get(&u_subterm) {
                    // We already have data for this subterm.
                    *id
                } else {
                    // We've never seen this subterm before.
                    // We need to find all the possible rewrites for it.
                    let rewrites = self.rewrite_tree.get_rewrites(u_subterm, 0);

                    // Add these rewrites to the term graph
                    let id1 = self.graph.insert_term(&u_subterm);
                    for rewrite in &rewrites {
                        let id2 = self.graph.insert_term(&rewrite.term);
                        self.add_to_term_graph(
                            rewrite.pattern_id,
                            Some(target_id),
                            id1,
                            id2,
                            rewrite.forwards,
                            true,
                        );
                    }

                    // Populate the subterm info.
                    let id = self.subterms.len();
                    self.subterms.push(SubtermInfo {
                        term: u_subterm.clone(),
                        locations: vec![],
                        rewrites,
                        inspiration_id: target_id,
                    });
                    self.subterm_map.insert(u_subterm.clone(), id);
                    self.subterm_unifier.insert(u_subterm, id);
                    id
                };

                // Apply all the ways to rewrite u_subterm.
                for rewrite in &self.subterms[u_subterm_id].rewrites {
                    if target_id == rewrite.pattern_id {
                        // Don't rewrite a literal with itself
                        continue;
                    }

                    let pattern_step = self.get_step(rewrite.pattern_id);
                    if target_step.truthiness == Truthiness::Factual
                        && pattern_step.truthiness == Truthiness::Factual
                    {
                        // No global-global rewriting
                        continue;
                    }

                    let ps = ProofStep::directed_rewrite(
                        rewrite.pattern_id,
                        &pattern_step,
                        target_id,
                        target_step,
                        target_left,
                        &path,
                        rewrite.forwards,
                        &rewrite.term,
                    );
                    output.push(ps);
                }

                // Record the location of this subterm.
                self.subterms[u_subterm_id].locations.push(SubtermLocation {
                    target_id,
                    left: target_left,
                    path,
                });
            }
        }
    }

    /// When we have a new rewrite pattern, find everything that we can rewrite with it.
    /// The naming convention is that we use the pattern s->t to rewrite u in u ?= v.
    pub fn activate_rewrite_pattern(
        &mut self,
        pattern_id: usize,
        pattern_step: &ProofStep,
        output: &mut Vec<ProofStep>,
    ) {
        assert!(pattern_step.clause.len() == 1);
        let pattern_literal = &pattern_step.clause.literals[0];
        assert!(pattern_literal.positive);

        for (forwards, s, t) in pattern_literal.both_term_pairs() {
            if s.is_true() {
                // Don't rewrite from "true"
                continue;
            }

            // Look for existing subterms that match s
            let subterm_ids: Vec<usize> = self
                .subterm_unifier
                .find_unifying(s)
                .iter()
                .map(|&x| *x)
                .collect();

            for subterm_id in subterm_ids {
                let subterm_info = &self.subterms[subterm_id];
                let subterm = &subterm_info.term;

                let mut unifier = Unifier::new();
                if !unifier.unify(Scope::LEFT, s, Scope::RIGHT, subterm) {
                    continue;
                }
                let new_subterm = unifier.apply(Scope::LEFT, t);

                for location in &subterm_info.locations {
                    if location.target_id == pattern_id {
                        // Don't rewrite a literal with itself
                        continue;
                    }
                    let target_id = location.target_id;
                    let target_step = self.get_step(target_id);

                    if pattern_step.truthiness == Truthiness::Factual
                        && target_step.truthiness == Truthiness::Factual
                    {
                        // No global-global rewriting
                        continue;
                    }

                    let ps = ProofStep::directed_rewrite(
                        pattern_id,
                        pattern_step,
                        target_id,
                        target_step,
                        location.left,
                        &location.path,
                        forwards,
                        &new_subterm,
                    );
                    output.push(ps);
                }

                // Add this rewrite to the term graph.
                let id1 = self.graph.insert_term(&subterm);
                let id2 = self.graph.insert_term(&new_subterm);
                self.add_to_term_graph(
                    pattern_id,
                    Some(subterm_info.inspiration_id),
                    id1,
                    id2,
                    forwards,
                    true,
                );

                self.subterms[subterm_id].rewrites.push(Rewrite {
                    pattern_id,
                    forwards,
                    term: new_subterm,
                });
            }
        }
    }

    /// Tries to do inference using the equality resolution (ER) rule.
    /// Specifically, when one first literal is of the form
    ///   u != v
    /// then if we can unify u and v, we can eliminate this literal from the clause.
    pub fn equality_resolution(clause: &Clause) -> Vec<Clause> {
        let mut output = Vec::new();
        Self::equality_resolution_inferences(clause, 0, |clause, _, _| output.push(clause));
        output
    }
    fn equality_resolution_inferences(
        clause: &Clause,
        id: usize,
        mut emit: impl FnMut(Clause, Rule, Option<ClauseTrace>),
    ) {
        for i in 0..clause.literals.len() {
            // See if we can eliminate the ith literal.
            let literal = &clause.literals[i];
            if literal.positive {
                // Negative literals come before positive ones so we're done
                break;
            }

            // The variables are in the same scope, which we will call "left".
            let mut unifier = Unifier::new();
            if !unifier.unify(Scope::LEFT, &literal.left, Scope::LEFT, &literal.right) {
                continue;
            }

            // One position for each original literal, including the pivot.
            let mut literals = Vec::with_capacity(clause.len() - 1);
            let mut positions = Vec::with_capacity(clause.len());
            for (j, lit) in clause.literals.iter().enumerate() {
                if j == i {
                    positions.push(LiteralTrace::Impossible);
                } else {
                    let (literal, flipped) = unifier.apply_with_direction(Scope::LEFT, lit);
                    positions.push(LiteralTrace::Output {
                        index: literals.len(),
                        flipped,
                    });
                    literals.push(literal);
                }
            }
            let (clause, trace) = ClauseTrace::from_inference(id, literals, positions);
            if !clause.is_tautology() {
                emit(
                    clause,
                    Rule::EqualityResolution(DirectInfo {
                        id,
                        detail: Some(DirectDetail::Resolution { pivot: i }),
                    }),
                    Some(trace),
                );
            }
        }
    }

    /// Tries to do inference using the function elimination (FE) rule.
    /// Note that I just made up this rule, it isn't part of standard superposition.
    /// It's pretty simple, though.
    /// When f(a, b, d) != f(a, c, d), that implies that b != c.
    /// We can run this operation on any negative literal in the clause.
    pub fn function_elimination(clause: &Clause) -> Vec<Clause> {
        let mut output = Vec::new();
        Self::function_elimination_inferences(clause, 0, |clause, _, _| output.push(clause));
        output
    }
    fn function_elimination_inferences(
        clause: &Clause,
        id: usize,
        mut emit: impl FnMut(Clause, Rule, Option<ClauseTrace>),
    ) {
        for (i, target) in clause.literals.iter().enumerate() {
            // Check if we can eliminate the functions from the ith literal.
            if target.positive {
                // Negative literals come before positive ones so we're done
                break;
            }
            if target.left.head != target.right.head
                || target.left.head_type != target.right.head_type
            {
                continue;
            }
            if target.left.num_args() != target.right.num_args() {
                continue;
            }

            // We can do function elimination when precisely one of the arguments is different.
            let mut different_index = None;
            for (j, arg) in target.left.args.iter().enumerate() {
                if arg != &target.right.args[j] {
                    if different_index.is_some() {
                        different_index = None;
                        break;
                    }
                    different_index = Some(j);
                }
            }

            if let Some(j) = different_index {
                let mut literals = clause.literals.clone();
                let (literal, flipped) = Literal::new_with_flip(
                    false,
                    target.left.args[j].clone(),
                    target.right.args[j].clone(),
                );
                literals[i] = literal;
                let positions = (0..literals.len())
                    .map(|index| LiteralTrace::Output {
                        index,
                        flipped: index == i && flipped,
                    })
                    .collect();
                let (clause, trace) = ClauseTrace::from_inference(id, literals, positions);
                emit(
                    clause,
                    Rule::FunctionElimination(DirectInfo {
                        id,
                        detail: Some(DirectDetail::Function {
                            literal: i,
                            argument: j,
                        }),
                    }),
                    Some(trace),
                );
            }
        }
    }

    /// Tries to do inference using the equality factoring (EF) rule.
    ///
    /// Given:
    ///   s = t | u = v | R
    /// if we can unify s and u, we can rewrite it to:
    ///   t != v | u = v | R
    ///
    /// Restrict the first equality to the leading position. The second
    /// can be any later positive literal, in either orientation.
    pub fn equality_factoring(clause: &Clause) -> Vec<Clause> {
        let mut output = Vec::new();
        Self::equality_factoring_inferences(clause, 0, |clause, _, _| output.push(clause));
        output
    }
    fn equality_factoring_inferences(
        clause: &Clause,
        id: usize,
        mut emit: impl FnMut(Clause, Rule, Option<ClauseTrace>),
    ) {
        let Some(st_literal) = clause.literals.first() else {
            return;
        };
        if !st_literal.positive {
            return;
        }
        for (first_forwards, s, t) in st_literal.both_term_pairs() {
            for i in 1..clause.literals.len() {
                let uv_literal = &clause.literals[i];
                if !uv_literal.positive {
                    continue;
                }

                for (second_forwards, u, v) in uv_literal.both_term_pairs() {
                    // The variables are all in the same scope, which we will call "left".
                    let mut unifier = Unifier::new();
                    if !unifier.unify(Scope::LEFT, s, Scope::LEFT, u) {
                        continue;
                    }
                    let mut literals = Vec::with_capacity(clause.len());
                    let mut positions = Vec::with_capacity(clause.len());
                    let mut push = |(literal, flipped)| {
                        positions.push(LiteralTrace::Output {
                            index: literals.len(),
                            flipped,
                        });
                        literals.push(literal);
                    };
                    push(Literal::new_with_flip(
                        false,
                        unifier.apply(Scope::LEFT, t),
                        unifier.apply(Scope::LEFT, v),
                    ));
                    push(unifier.apply_with_direction(Scope::LEFT, uv_literal));
                    for (j, lit) in clause.literals.iter().enumerate().skip(1) {
                        if j != i {
                            push(unifier.apply_with_direction(Scope::LEFT, lit));
                        }
                    }
                    let (clause, trace) = ClauseTrace::from_inference(id, literals, positions);
                    emit(
                        clause,
                        Rule::EqualityFactoring(DirectInfo {
                            id,
                            detail: Some(DirectDetail::Factoring {
                                second: i,
                                first_forwards,
                                second_forwards,
                            }),
                        }),
                        Some(trace),
                    );
                }
            }
        }
    }

    pub fn get_clause(&self, index: usize) -> &Clause {
        &self.steps[index].clause
    }

    pub fn has_step(&self, index: usize) -> bool {
        index < self.steps.len()
    }

    pub fn get_step(&self, index: usize) -> &ProofStep {
        &self.steps[index]
    }

    /// Iterate over all active proof steps.
    pub fn iter_steps(&self) -> impl Iterator<Item = (usize, &ProofStep)> {
        self.steps.iter().enumerate()
    }

    /// Iterate over all proof steps that depend on this id.
    pub fn find_consequences(&self, id: usize) -> impl Iterator<Item = (usize, &ProofStep)> {
        self.steps
            .iter()
            .enumerate()
            .filter(move |(_, step)| step.depends_on_active(id))
    }

    /// Identify the active premise and its orientation, or a self-comparison.
    fn evaluate_literal(&self, literal: &Literal) -> Option<(bool, LiteralTrace)> {
        literal.validate_type();
        if literal.left == literal.right {
            return Some((literal.positive, LiteralTrace::Impossible));
        }
        let (agrees, step, flipped) = self.literal_set.find_with_direction(literal)?;
        Some((agrees, LiteralTrace::Eliminated { step, flipped }))
    }

    /// Simplifies the clause based on both structural rules and the active set.
    /// If the result is redundant given what's already known, return None.
    /// Specializations are allowed, though, even if they're redundant.
    /// If the result is an impossibility, return an empty clause.
    pub fn simplify(&self, mut step: ProofStep) -> Option<ProofStep> {
        if step.clause.is_tautology() {
            return None;
        }

        if self.is_known_long_clause(&step.clause) {
            return None;
        }

        // Filter out any literals that are known to be true
        let mut new_rules = vec![];
        let initial_num_literals = step.clause.literals.len();
        let mut output_literals = vec![];
        let mut incremental = step
            .trace
            .as_ref()
            .map(|_| Vec::with_capacity(initial_num_literals));
        for literal in std::mem::take(&mut step.clause.literals) {
            match self.evaluate_literal(&literal) {
                Some((true, _)) => {
                    // This literal is already known to be true.
                    // Thus, the whole clause is a tautology.
                    return None;
                }
                Some((false, trace)) => {
                    // This literal is already known to be false.
                    // Thus, we can just omit it from the disjunction.
                    if let Some(entries) = &mut incremental {
                        entries.push(trace)
                    }
                    if let Some(id) = trace.step_id() {
                        new_rules.push((id, self.get_step(id)));
                    }
                    continue;
                }
                None => {
                    if let Some(entries) = &mut incremental {
                        entries.push(LiteralTrace::Output {
                            index: output_literals.len(),
                            flipped: false,
                        });
                    }
                    output_literals.push(literal);
                }
            }
        }

        if output_literals.len() == initial_num_literals {
            // This proof step hasn't changed.
            step.clause.literals = output_literals;
            return Some(step);
        }

        let (simplified_clause, trace) = Clause::new_composing_traces(
            output_literals,
            step.trace.take(),
            incremental.as_deref().unwrap_or_default(),
        );
        if simplified_clause.is_tautology() {
            return None;
        }
        if self.is_known_long_clause(&simplified_clause) {
            return None;
        }
        let mut result = ProofStep::simplified(step, &new_rules, simplified_clause);
        result.trace = trace;
        Some(result)
    }

    fn add_resolution_targets(
        &mut self,
        step_index: usize,
        literal_index: usize,
        literal: &Literal,
    ) {
        let tree = if literal.positive {
            &mut self.positive_res_targets
        } else {
            &mut self.negative_res_targets
        };
        tree.insert(
            &literal.left,
            ResolutionTarget {
                step_index,
                literal_index,
                left: true,
            },
        );
        tree.insert(
            &literal.right,
            ResolutionTarget {
                step_index,
                literal_index,
                left: false,
            },
        );
    }

    /// Indexes a clause so that it becomes available for future proof step generation.
    /// Return its id.
    fn insert(&mut self, step: ProofStep) -> usize {
        let step_index = self.next_id();
        let clause = &step.clause;

        // Add resolution targets for the new clause.
        for (i, literal) in clause.literals.iter().enumerate() {
            self.add_resolution_targets(step_index, i, literal);
        }

        // Store long clauses here. Short clauses will be kept in the literal set.
        if clause.literals.len() > 1 {
            self.long_clauses.insert(clause.clone());
        }

        self.steps.push(step);
        step_index
    }

    pub fn next_id(&self) -> usize {
        self.steps.len()
    }

    fn add_to_term_graph(
        &mut self,
        pattern_id: usize,
        inspiration_id: Option<usize>,
        term1: TermId,
        term2: TermId,
        forwards: bool,
        equal: bool,
    ) {
        // Store graph edges in the direction of the original pattern.
        let (term1, term2) = if forwards {
            (term1, term2)
        } else {
            (term2, term1)
        };
        if equal {
            self.graph.set_terms_equal_with_inspiration(
                term1,
                term2,
                StepId(pattern_id),
                inspiration_id.map(StepId),
                None,
            );
        } else {
            assert!(inspiration_id.is_none());
            self.graph
                .set_terms_not_equal(term1, term2, StepId(pattern_id));
        }
    }

    /// Inference that is specific to literals.
    fn activate_literal(&mut self, activated_step: &ProofStep, output: &mut Vec<ProofStep>) {
        let activated_id = self.next_id();
        assert_eq!(activated_step.clause.len(), 1);
        let literal = &activated_step.clause.literals[0];

        // Using the literal as a rewrite target.
        if !literal.has_any_variable() {
            // Add this to the term graph.
            let left = self.graph.insert_term(&literal.left);
            let right = self.graph.insert_term(&literal.right);

            self.add_to_term_graph(activated_id, None, left, right, true, literal.positive);

            // The activated step could be rewritten immediately.
            self.activate_rewrite_target(activated_id, &activated_step, output);
        }

        // Using the literal as a rewrite pattern.
        if literal.positive && !activated_step.rule.is_rewrite() {
            // The activated step could be used as a rewrite pattern immediately.
            self.activate_rewrite_pattern(activated_id, &activated_step, output);

            // Index it so that it can be used as a rewrite pattern in the future.
            self.rewrite_tree.insert_literal(activated_id, literal);
        }

        self.literal_set.insert(&literal, activated_id);
    }

    /// Generate all the inferences that can be made from a given clause, plus some existing clause.
    /// This function does not simplify the inferences, or use the inferences to simplify anything else.
    /// The prover will do all forms of simplification separately.
    /// After generation, this clause is added to the active set.
    /// Returns the id of the new clause, and pairs describing how the generated clauses were proved.
    pub fn activate(&mut self, activated_step: ProofStep) -> (usize, Vec<ProofStep>) {
        let mut output = vec![];
        let activated_id = self.next_id();

        // Unification-based inferences don't need to be done on specialization, because
        // they can operate directly on the general form.
        let mut emit = |clause, rule, trace| {
            let mut step = ProofStep::direct(&activated_step, rule, clause);
            step.trace = trace;
            output.push(step);
        };
        Self::equality_resolution_inferences(&activated_step.clause, activated_id, &mut emit);
        Self::equality_factoring_inferences(&activated_step.clause, activated_id, &mut emit);
        Self::function_elimination_inferences(&activated_step.clause, activated_id, &mut emit);

        self.find_resolutions(&activated_step, &mut output);

        if activated_step.clause.len() == 1 {
            self.activate_literal(&activated_step, &mut output);
        }

        self.insert(activated_step);
        (activated_id, output)
    }

    pub fn iter_clauses(&self) -> impl Iterator<Item = &Clause> {
        self.steps.iter().map(|step| &step.clause)
    }

    /// Find the index of all clauses used to prove the provided step.
    pub fn find_upstream(&self, step: &ProofStep, output: &mut HashSet<usize>) {
        self.find_upstream_with_inspiration(step, false, output);
    }

    /// Traverse mathematical dependencies and, when requested, search inspiration.
    pub fn find_upstream_with_inspiration(
        &self,
        step: &ProofStep,
        include_inspiration: bool,
        output: &mut HashSet<usize>,
    ) {
        let mut pending = vec![];
        for i in step.active_dependencies_with_inspiration(include_inspiration) {
            pending.push(i);
        }
        while !pending.is_empty() {
            let i = pending.pop().unwrap();
            if output.contains(&i) {
                continue;
            }
            output.insert(i);
            for j in self
                .get_step(i)
                .active_dependencies_with_inspiration(include_inspiration)
            {
                pending.push(j);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn eliminate_only_the_unique_differing_argument() {
        let mut set = ActiveSet::new();
        let (_, steps) = set.activate(ProofStep::mock("c3(c1, x0) != c3(c1, c2) or c4(x0)"));
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::FunctionElimination(_)))
            .unwrap();
        let Rule::FunctionElimination(info) = &step.rule else {
            unreachable!()
        };
        assert_eq!(
            info.detail,
            Some(DirectDetail::Function {
                literal: 0,
                argument: 1
            })
        );
        assert_eq!(step.clause, Clause::parse("c2 != x0 or c4(x0)"));
        assert!(
            ActiveSet::function_elimination(&Clause::parse("c3(c1, x0) != c3(c2, c4)")).is_empty()
        );
    }
    #[test]
    fn equality_resolution_records_the_pivot_and_survivor() {
        let mut set = ActiveSet::new();
        let (_, steps) = set.activate(ProofStep::mock("c1(x0) != c1(x1) or c2(x0, x1)"));
        let step = steps
            .iter()
            .find(|s| matches!(s.rule, Rule::EqualityResolution(_)))
            .unwrap();
        assert_eq!(step.clause, Clause::parse("c2(x0, x0)"));
        assert_eq!(
            step.literal_trace(),
            [
                LiteralTrace::Impossible,
                LiteralTrace::Output {
                    index: 0,
                    flipped: false
                }
            ]
        );
    }
    #[test]
    fn factoring_uses_the_actual_orientation_of_each_equality() {
        for a in [true, false] {
            for b in [true, false] {
                let mut source = ProofStep::mock("c4 = c2 or c4 = c1");
                if !a {
                    source.clause.literals[0].flip();
                }
                if !b {
                    source.clause.literals[1].flip();
                }
                let mut set = ActiveSet::new();
                let (_, steps) = set.activate(source.clone());
                let n = crate::normalizer::Normalizer::new();
                let mut proof = crate::proof::Proof::new(
                    &n,
                    &crate::acorn_value::AcornValue::Bool(false),
                    crate::proof::Difficulty::Simple,
                );
                proof.add_step(crate::proof_step::ProofStepId::Active(0), &source);
                let step = steps
                    .iter()
                    .find(|s| matches!(s.rule, Rule::EqualityFactoring(_)))
                    .unwrap();
                let inputs = proof
                    .reconstruct_step(step, crate::variable_map::VariableMap::new())
                    .unwrap();
                assert_eq!(inputs.len(), 1);
                assert_eq!(
                    inputs[0].1.specialize_clause(&source.clause),
                    Some(Clause::parse("c4 = c2 or c4 = c1"))
                );
            }
        }
    }
    #[test]
    fn factoring_records_the_selected_terms() {
        let mut set = ActiveSet::new();
        let (id, steps) = set.activate(ProofStep::mock("c3 = c1 or c2 = c1"));
        let found = steps
            .iter()
            .filter_map(|s| match &s.rule {
                Rule::EqualityFactoring(info) => Some(*info),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            found,
            [DirectInfo {
                id,
                detail: Some(DirectDetail::Factoring {
                    second: 1,
                    first_forwards: false,
                    second_forwards: false
                })
            }]
        );
    }
    #[test]
    fn factoring_requires_two_positive_equalities() {
        for clause in [
            Clause::impossible(),
            Clause::parse("c1 = c2"),
            Clause::parse("c1 != c2 or c3 = c4"),
        ] {
            assert!(ActiveSet::equality_factoring(&clause).is_empty());
        }
    }
    #[test]
    fn rewrite_direction_is_relative_to_the_original_sides() {
        let target = Literal::parse("c3 != c1");
        assert_eq!(
            target.replace_at_path(false, &[], Term::parse("c4")),
            (Literal::parse("c4 != c3"), true)
        );
        assert_eq!(
            target.replace_at_path(false, &[], Term::parse("c2")),
            (Literal::parse("c3 != c2"), false)
        );
        assert_eq!(
            target.replace_at_path(true, &[], Term::parse("c0")),
            (Literal::parse("c1 != c0"), true)
        );
    }
    #[test]
    fn preserve_the_position_of_a_self_disequality() {
        let pattern = ProofStep::mock("c3 = c1");
        let target = ProofStep::mock("c3 != c1");
        let step = ProofStep::rewrite(0, &pattern, 1, &target, true, &[], &Term::parse("c1"));
        assert!(step.clause.is_impossible());
        assert_eq!(step.literal_trace(), [LiteralTrace::Impossible]);
    }
    #[test]
    fn rewrite_positions_start_after_replacement() {
        let pattern = ProofStep::mock("c3 = c1");
        let target = ProofStep::mock("c3 != c2");
        let step = ProofStep::rewrite(
            1,
            &pattern,
            2,
            &target,
            true,
            &[],
            &crate::term::Term::parse("c1"),
        );
        assert_eq!(step.clause, Clause::parse("c2 != c1"));
        let trace = step.trace.unwrap();
        assert_eq!(trace.base_id, 2);
        assert_eq!(
            trace.literals,
            [LiteralTrace::Output {
                index: 0,
                flipped: false
            }]
        );
    }
    #[test]
    fn simplification_composes_positions_with_elimination() {
        let mut set = ActiveSet::new();
        let premise = set.activate(ProofStep::mock("c1 != c2")).0;
        let mut step = ProofStep::mock("c1 = c2 or c3 = c4");
        let i = step
            .clause
            .literals
            .iter()
            .position(|l| l.left == set.get_step(premise).clause.literals[0].left)
            .unwrap();
        step.trace = Some(ClauseTrace {
            base_id: 7,
            literals: (0..2)
                .map(|index| LiteralTrace::Output {
                    index,
                    flipped: true,
                })
                .collect(),
        });
        let step = set.simplify(step).unwrap();
        assert_eq!(step.trace.as_ref().unwrap().base_id, 7);
        assert_eq!(
            step.literal_trace()[i],
            LiteralTrace::Eliminated {
                step: premise,
                flipped: true
            }
        );
        assert_eq!(
            step.literal_trace()[1 - i],
            LiteralTrace::Output {
                index: 0,
                flipped: true
            }
        );
        assert_eq!(step.simplification_rules, vec![premise]);
    }
    #[test]
    fn pivot_reversal_does_not_reverse_an_unrelated_output() {
        let set = ActiveSet::new();
        let mut long = ProofStep::mock("c2 = c1 or c4 = c3");
        let short = ProofStep::mock("c2 != c1");
        let i = long
            .clause
            .literals
            .iter()
            .position(|l| l.left == short.clause.literals[0].left)
            .unwrap();
        long.clause.literals[i].flip();
        let step = set.try_resolution(0, &long, i, 1, &short, 0, true).unwrap();
        let trace = step.trace.unwrap().literals;
        assert_eq!(
            trace[i],
            LiteralTrace::Eliminated {
                step: 1,
                flipped: true
            }
        );
        assert_eq!(
            trace[1 - i],
            LiteralTrace::Output {
                index: 0,
                flipped: false
            }
        );
    }
    #[test]
    fn a_synthetic_assumption_has_no_resolution_history() {
        let assumption = ProofStep::mock("c0 = c1");
        assert!(assumption.trace.is_none());
        assert!(assumption.literal_trace().is_empty());
    }
    #[test]
    fn normalizing_a_literal_records_its_own_direction() {
        let a = Term::parse("c1");
        let b = Term::parse("c2(c1)");
        let (first, flip) = Literal::new_with_flip(false, a.clone(), b.clone());
        let (second, other) = Literal::new_with_flip(false, b, a);
        assert_eq!(first, second);
        assert!(!first.positive);
        assert_ne!(flip, other);
    }
    use super::*;

    #[test]
    fn rewrite_graph_retains_the_first_concrete_inspiration_in_both_activation_orders() {
        for pattern_first in [false, true] {
            let mut set = ActiveSet::new();
            let pattern = ProofStep::mock("c1(x0) = x0");
            let target = ProofStep::mock("c1(c2) != c2");
            let (pattern_id, target_id) = if pattern_first {
                (set.activate(pattern).0, set.activate(target).0)
            } else {
                let target_id = set.activate(target).0;
                (set.activate(pattern).0, target_id)
            };
            let subterm = set.subterm_map[&Term::parse("c1(c2)")];
            assert_eq!(set.subterms[subterm].inspiration_id, target_id);
            let contradiction = set.graph.get_contradiction().unwrap();
            assert_eq!(contradiction.inequality_id, target_id);
            assert!(contradiction.rewrite_chain.iter().any(|step| {
                step.source.pattern_id == StepId(pattern_id)
                    && step.source.inspiration_id == Some(StepId(target_id))
            }));
        }
    }

    #[test]
    fn specialization_advice_reaches_inspiration_without_changing_proof_dependencies() {
        let mut set = ActiveSet::new();
        let pattern = ProofStep::mock("c1(x0) = x0");
        let pattern_id = set.insert(pattern.clone());
        let support = ProofStep::mock("c2 = c3");
        let support_id = set.insert(support.clone());
        let inspiration = ProofStep::new_direct(
            &support,
            Rule::FunctionElimination(support_id.into()),
            Clause::parse("c1(c2) = c4"),
        );
        let inspiration_id = set.insert(inspiration);
        let specialized = ProofStep::new_specialization_with_inspiration(
            pattern_id,
            Some(inspiration_id),
            &pattern,
            Clause::parse("c1(c2) = c2"),
        );
        assert_eq!(specialized.active_dependencies(), vec![pattern_id]);
        assert!(!specialized.depends_on_active(inspiration_id));
        assert_eq!(
            (
                specialized.truthiness,
                specialized.proof_size,
                specialized.depth
            ),
            (pattern.truthiness, pattern.proof_size + 1, pattern.depth)
        );
        let mut mathematical = HashSet::new();
        set.find_upstream(&specialized, &mut mathematical);
        assert_eq!(mathematical, HashSet::from([pattern_id]));
        let mut advice = HashSet::new();
        set.find_upstream_with_inspiration(&specialized, true, &mut advice);
        assert_eq!(
            advice,
            HashSet::from([pattern_id, inspiration_id, support_id])
        );
        let legacy =
            ProofStep::new_specialization(pattern_id, &pattern, specialized.clause.clone());
        assert_eq!(
            legacy.active_dependencies_with_inspiration(true),
            vec![pattern_id]
        );
    }

    #[test]
    fn test_activate_rewrite_pattern() {
        // Create an active set that knows c0(c3) = c2
        let mut set = ActiveSet::new();
        let mut step = ProofStep::mock("c0(c3) = c2");
        step.truthiness = Truthiness::Hypothetical;
        set.activate(step);

        // We should be able replace c1 with c3 in "c0(c3) = c2"
        let pattern_step = ProofStep::mock("c1 = c3");
        let mut result = vec![];
        set.activate_rewrite_pattern(1, &pattern_step, &mut result);

        assert_eq!(result.len(), 1);
        let expected = Clause::new(vec![Literal::equals(
            Term::parse("c0(c1)"),
            Term::parse("c2"),
        )]);
        assert_eq!(result[0].clause, expected);
    }

    #[test]
    fn test_activate_rewrite_target() {
        // Create an active set that knows c1 = c3
        let mut set = ActiveSet::new();
        let step = ProofStep::mock("c1 = c3");
        set.activate(step);

        // We want to use c0(c3) = c2 to get c0(c1) = c2.
        let mut target_step = ProofStep::mock("c0(c3) = c2");
        target_step.truthiness = Truthiness::Hypothetical;
        let mut result = vec![];
        set.activate_rewrite_target(1, &target_step, &mut result);
        assert_eq!(result.len(), 1);
    }

    #[test]
    fn test_equality_resolution() {
        let old_clause = Clause::new(vec![
            Literal::not_equals(Term::parse("x0"), Term::parse("c0")),
            Literal::equals(Term::parse("x0"), Term::parse("c1")),
        ]);
        let clauses = ActiveSet::equality_resolution(&old_clause);
        assert_eq!(clauses.len(), 1);
        assert!(clauses[0].len() == 1);
        assert_eq!(format!("{}", clauses[0]), "c1 = c0".to_string());
    }

    #[test]
    fn test_mutually_recursive_equality_resolution() {
        // This is a bug we ran into. It shouldn't work
        let clause = Clause::parse("c0(x0, c0(x1, c1(x2))) != c0(c0(x2, x1), x0)");
        assert!(ActiveSet::equality_resolution(&clause).is_empty());
    }

    #[test]
    fn test_equality_factoring_basic() {
        let old_clause = Clause::new(vec![
            Literal::equals(Term::parse("x0"), Term::parse("c0")),
            Literal::equals(Term::parse("x1"), Term::parse("c0")),
        ]);
        let new_clauses = ActiveSet::equality_factoring(&old_clause);
        let expected = Clause::parse("c0 = x0");
        for c in &new_clauses {
            if *c == expected {
                return;
            }
        }
        panic!("Did not find expected clause");
    }

    #[test]
    fn test_matching_entire_literal() {
        let mut set = ActiveSet::new();
        let mut step = ProofStep::mock("not c2(c0(c0(x0))) or c1(x0) != x0");
        step.truthiness = Truthiness::Factual;
        set.activate(step);
        let mut step = ProofStep::mock("c1(c3) = c3");
        step.truthiness = Truthiness::Counterfactual;
        let (_, new_clauses) = set.activate(step);
        assert_eq!(new_clauses.len(), 1);
        assert_eq!(
            new_clauses[0].clause.to_string(),
            "not c2(c0(c0(c3)))".to_string()
        );
    }

    #[test]
    fn test_equality_factoring_variable_numbering() {
        // This is a bug we ran into
        let mut set = ActiveSet::new();

        // Nonreflexive rule of less-than
        let step = ProofStep::mock("not c1(x0, x0)");
        set.activate(step);

        // Trichotomy
        let clause = Clause::parse("c1(x0, x1) or c1(x1, x0) or x0 = x1");
        let output = ActiveSet::equality_factoring(&clause);
        assert_eq!(output[0].to_string(), "c1(x0, x0) or x0 = x0");
    }

    #[test]
    fn test_self_referential_resolution() {
        // This is a bug we ran into. These things should not unify
        let mut set = ActiveSet::new();
        set.activate(ProofStep::mock("g2(x0, x0) = g0"));
        let mut step = ProofStep::mock("g2(g2(g1(c0, x0), x0), g2(x1, x1)) != g0");
        step.truthiness = Truthiness::Counterfactual;
        let mut results = vec![];
        set.find_resolutions(&step, &mut results);
        assert_eq!(results.len(), 0);
    }
    #[test]
    fn binary_resolution_preserves_each_boolean_valuation() {
        let set = ActiveSet::new();
        let positive = ProofStep::mock("c0 or c1");
        let negative = ProofStep::mock("not c0 or c1");
        let pos_index = positive
            .clause
            .literals
            .iter()
            .position(|lit| lit.to_string() == "c0")
            .unwrap();
        let neg_index = negative
            .clause
            .literals
            .iter()
            .position(|lit| lit.to_string() == "not c0")
            .unwrap();
        let result = set
            .try_resolution(0, &positive, pos_index, 1, &negative, neg_index, false)
            .unwrap();
        assert_eq!(result.clause.to_string(), "c1");
        for a in [false, true] {
            for b in [false, true] {
                let premises = (a || b) && (!a || b);
                assert!(!premises || b);
            }
        }
        let different = ProofStep::mock("not c0 or c2");
        let neg_index = different
            .clause
            .literals
            .iter()
            .position(|lit| lit.to_string() == "not c0")
            .unwrap();
        assert!(set
            .try_resolution(0, &positive, pos_index, 1, &different, neg_index, false)
            .is_none());
    }
}
