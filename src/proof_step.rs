// Modified for Venticorn.
use std::cmp::Ordering;
use std::fmt;

use crate::atom::Atom;
use crate::clause::{Clause, ClauseTrace, LiteralTrace};
use crate::proposition::{MonomorphicProposition, Proposition};
use crate::source::{Source, SourceType};
use crate::term::Term;

// The different sorts of proof steps.
#[derive(Debug, Eq, PartialEq, Hash, Clone, Copy)]
pub enum ProofStepId {
    // A proof step that was activated and exists in the active set.
    Active(usize),

    // A proof step that was never activated, but was used to find a contradiction.
    Passive(u32),

    // The final step of a proof.
    // No active id because it never gets inserted into the active set.
    Final,
}

impl ProofStepId {
    pub fn active_id(&self) -> Option<usize> {
        match self {
            ProofStepId::Active(id) => Some(*id),
            _ => None,
        }
    }
}

// The "truthiness" categorizes the different types of true statements, relative to a proof.
#[derive(Debug, Eq, PartialEq, Copy, Clone)]
pub enum Truthiness {
    // A "factual" truth is true globally, regardless of this particular proof.
    Factual,

    // A "hypothetical" truth is something that we are assuming true in the context of this proof.
    // For example, we might assume that a and b are nonzero, and then prove that a * b != 0.
    Hypothetical,

    // When we want to prove a goal G, we tell the prover that !G is true, and search
    // for contradictions.
    // A "counterfactual" truth is this negated goal, or something derived from it, that we expect
    // to lead to a contradiction.
    Counterfactual,
}

impl Truthiness {
    // When combining truthinesses, the result is the "most untruthy" of the two.
    pub fn combine(&self, other: Truthiness) -> Truthiness {
        match (self, other) {
            (Truthiness::Counterfactual, _) => Truthiness::Counterfactual,
            (_, Truthiness::Counterfactual) => Truthiness::Counterfactual,
            (Truthiness::Hypothetical, _) => Truthiness::Hypothetical,
            (_, Truthiness::Hypothetical) => Truthiness::Hypothetical,
            (Truthiness::Factual, Truthiness::Factual) => Truthiness::Factual,
        }
    }
}

// Information about a resolution inference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolutionInfo {
    // Which clauses were used as the sources.
    // The short clause supplies the resolved pivot; any remaining literal also occurs
    // unchanged in the long clause.
    pub short_id: usize,

    // The long clause will usually have more than one literal. It can have just one literal
    // if we're finding a contradiction.
    pub long_id: usize,
}

// A specialization is justified by the pattern; inspiration only guides search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecializationInfo {
    pub pattern_id: usize,
    pub inspiration_id: Option<usize>,
}

// Information about a rewrite inference.
// Rewrites have two parts, the "pattern" that determines what gets rewritten into what,
// and the "target" which contains the subterm that gets rewritten.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteInfo {
    // Which clauses were used as the sources.
    pub pattern_id: usize,
    pub target_id: usize,
    pub target_left: bool,
    pub path: Box<[usize]>,
    // Rebuild the literal even if it disappeared during simplification.
    // The rest of the ground target is already available via target_id.
    pub replacement: Box<Term>,
    /// True for a left-to-right use of the pattern equality.
    pub forwards: bool,
}

// Always a contradiction, found by rewriting one side of an inequality into the other.
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct MultipleRewriteInfo {
    pub inequality_id: usize,
    pub active_ids: Vec<usize>,
    pub passive_ids: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssumptionInfo {
    pub source: Source,

    // If this assumption is the definition of a particular atom, this is the atom.
    pub defined_atom: Option<Atom>,

    // Allocated only if a unit simplifies this assumption before activation.
    pub(crate) original: Option<Box<(Clause, Vec<LiteralTrace>)>>,
}

/// A single active premise, independent of any later simplification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirectInfo {
    pub id: usize,
    pub detail: Option<DirectDetail>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirectDetail {
    Boolean {
        literal: usize,
        left_positive: bool,
    },
    Function {
        literal: usize,
        argument: usize,
    },
    Resolution {
        pivot: usize,
    },
    Factoring {
        second: usize,
        first_forwards: bool,
        second_forwards: bool,
    },
}

impl From<usize> for DirectInfo {
    fn from(id: usize) -> Self {
        Self { id, detail: None }
    }
}

// The rules that can generate new clauses, along with the clause ids used to generate.
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum Rule {
    Assumption(AssumptionInfo),

    // Rules based on multiple source clauses
    Resolution(ResolutionInfo),
    Rewrite(RewriteInfo),

    // Rules with only one source clause
    EqualityFactoring(DirectInfo),
    EqualityResolution(DirectInfo),
    Injectivity(DirectInfo),
    BooleanReduction(DirectInfo),
    Extensionality(DirectInfo),
    Specialization(SpecializationInfo),

    // A contradiction found by repeatedly rewriting identical terms.
    MultipleRewrite(MultipleRewriteInfo),

    // A contradiction between a number of passive clauses.
    PassiveContradiction(u32),
}

impl Rule {
    /// The input whose literal positions a trace follows.
    pub(crate) fn trace_source(&self) -> Option<usize> {
        match self {
            Rule::Resolution(info) => Some(info.long_id),
            Rule::Specialization(info) => Some(info.pattern_id),
            Rule::Rewrite(info) => Some(info.target_id),
            Rule::Extensionality(info)
            | Rule::BooleanReduction(info)
            | Rule::Injectivity(info)
            | Rule::EqualityResolution(info)
            | Rule::EqualityFactoring(info) => Some(info.id),
            _ => None,
        }
    }

    // The ids of the clauses that this rule directly depends on.
    pub fn premises(&self) -> Vec<ProofStepId> {
        match self {
            Rule::Assumption(_) => vec![],
            Rule::Resolution(info) => vec![
                ProofStepId::Active(info.short_id),
                ProofStepId::Active(info.long_id),
            ],
            Rule::Rewrite(info) => vec![
                ProofStepId::Active(info.pattern_id),
                ProofStepId::Active(info.target_id),
            ],
            Rule::EqualityFactoring(rewritten)
            | Rule::EqualityResolution(rewritten)
            | Rule::Extensionality(rewritten)
            | Rule::BooleanReduction(rewritten)
            | Rule::Injectivity(rewritten) => vec![ProofStepId::Active(rewritten.id)],
            Rule::Specialization(info) => vec![ProofStepId::Active(info.pattern_id)],
            Rule::MultipleRewrite(multi_rewrite_info) => {
                let mut answer = vec![ProofStepId::Active(multi_rewrite_info.inequality_id)];
                for id in &multi_rewrite_info.active_ids {
                    answer.push(ProofStepId::Active(*id));
                }
                for id in &multi_rewrite_info.passive_ids {
                    answer.push(ProofStepId::Passive(*id));
                }
                answer
            }
            Rule::PassiveContradiction(n) => (0..*n).map(|id| ProofStepId::Passive(id)).collect(),
        }
    }

    // Human-readable.
    pub fn name(&self) -> &str {
        match self {
            Rule::Assumption(_) => "Assumption",
            Rule::Resolution(_) => "Resolution",
            Rule::Rewrite(_) => "Rewrite",
            Rule::EqualityFactoring(_) => "Equality Factoring",
            Rule::EqualityResolution(_) => "Equality Resolution",
            Rule::Extensionality(_) => "Extensionality",
            Rule::Injectivity(_) => "Injectivity",
            Rule::BooleanReduction(_) => "Boolean Reduction",
            Rule::Specialization(_) => "Specialization",
            Rule::MultipleRewrite(..) => "Multiple Rewrite",
            Rule::PassiveContradiction(..) => "Passive Contradiction",
        }
    }

    pub fn is_rewrite(&self) -> bool {
        match self {
            Rule::Rewrite(_) => true,
            _ => false,
        }
    }

    pub fn is_assumption(&self) -> bool {
        match self {
            Rule::Assumption(_) => true,
            _ => false,
        }
    }

    pub fn is_negated_goal(&self) -> bool {
        match self {
            Rule::Assumption(info) => matches!(info.source.source_type, SourceType::NegatedGoal),
            _ => false,
        }
    }
}

// A proof is made up of ProofSteps.
// Each ProofStep contains an output clause, plus a bunch of information we track about it.
#[derive(Debug, Eq, PartialEq, Clone)]
pub struct ProofStep {
    // The proof step is primarily defined by a clause that it proves.
    // Semantically, this clause is implied by the input clauses (activated and existing).
    pub clause: Clause,

    // Whether this clause is the normal sort of true, or just something we're hypothesizing for
    // the sake of the proof.
    pub truthiness: Truthiness,

    // How this clause was generated.
    pub rule: Rule,

    // Clauses that we used for additional simplification.
    pub simplification_rules: Vec<usize>,

    // The number of proof steps that this proof step depends on.
    // The size includes this proof step itself, but does not count assumptions and definitions.
    // Boolean reduction just selects a clause of the same proposition and
    // carries the size of its premise. Assumptions and definitions start at zero.
    // This does not deduplicate among different branches, so it may be an overestimate.
    pub proof_size: u32,

    // Not every proof step counts toward depth.
    // When we use a new long clause to resolve against, that counts toward depth, because
    // it roughly corresponds to "using a theorem".
    // When we use a rewrite backwards, increasing KBO, that also counts toward depth.
    pub depth: u32,

    // A printable proof step is one that we are willing to turn into a line of code in a proof.
    // Unprintable proof steps are things like halfway resolved theorems, or expressions
    // that use anonymous skolem variables.
    pub printable: bool,
    /// Source literal positions for inferences that record them.
    pub trace: Option<Vec<LiteralTrace>>,
}

impl fmt::Display for ProofStep {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{} ; rule = {:?}", self.clause, self.rule)
    }
}

impl ProofStep {
    /// Recover the premise before simplification. A reduced output alone
    /// cannot justify treating that output as an original assumption.
    pub(crate) fn initial_assumption(&self) -> Option<&Clause> {
        let Rule::Assumption(info) = &self.rule else {
            return None;
        };
        match &info.original {
            Some(original) => Some(&original.0),
            None if self.simplification_rules.is_empty() => Some(&self.clause),
            None => None,
        }
    }

    /// Capture an assumption only on its first reduction. An unchanged
    /// premise already has its original clause and an implicit identity map.
    pub(crate) fn trace_assumption(&mut self) {
        if self.trace.is_some() {
            return;
        }
        if let Rule::Assumption(info) = &mut self.rule {
            info.original.get_or_insert_with(|| {
                let positions = (0..self.clause.len())
                    .map(|index| LiteralTrace::Output {
                        index,
                        flipped: false,
                    })
                    .collect();
                Box::new((self.clause.clone(), positions))
            });
        }
    }

    /// Compose reductions against the first statement, including
    /// reductions split across the active and passive sets.
    pub(crate) fn reduce_literals(
        &mut self,
        output: Vec<crate::literal::Literal>,
        changes: &[LiteralTrace],
    ) -> (Clause, Option<Vec<LiteralTrace>>) {
        if let Rule::Assumption(info) = &mut self.rule {
            if let Some(original) = &mut info.original {
                ClauseTrace::compose_entries(&mut original.1, changes);
                return (Clause::update_trace(output, &mut original.1), None);
            }
        }
        Clause::new_composing_traces(output, self.trace.take(), changes)
    }

    /// Iterate the recorded positions without allocating on an untraced step.
    pub fn literal_trace(&self) -> &[LiteralTrace] {
        self.trace.as_deref().unwrap_or_default()
    }

    /// Build an assumption from a checked fixed proposition, preserving its contextual role.
    pub fn assumption_from_monomorphic(
        proposition: &MonomorphicProposition,
        clause: Clause,
        defined_atom: Option<Atom>,
    ) -> Self {
        Self::assumption_from_proposition(proposition.proposition(), clause, defined_atom)
    }

    // Build an assumption from the proposition's effective role and exact source.
    pub fn assumption_from_proposition(
        proposition: &Proposition,
        clause: Clause,
        defined_atom: Option<Atom>,
    ) -> Self {
        Self::assumption(
            clause,
            proposition.truthiness(),
            &proposition.source,
            defined_atom,
        )
    }

    // Construct a new assumption ProofStep that is not dependent on any other steps.
    // Assumptions are always depth zero, but eventually we may have to revisit that.
    pub fn assumption(
        clause: Clause,
        truthiness: Truthiness,
        source: &Source,
        defined_atom: Option<Atom>,
    ) -> ProofStep {
        let source = source.clone();
        let rule = Rule::Assumption(AssumptionInfo {
            original: None,
            source,
            defined_atom,
        });
        ProofStep {
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size: 0,
            depth: 0,
            printable: false,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_assumption(
        clause: Clause,
        truthiness: Truthiness,
        source: &Source,
        defined_atom: Option<Atom>,
    ) -> ProofStep {
        Self::assumption(clause, truthiness, source, defined_atom)
    }

    // Construct a new ProofStep that is a direct implication of a single activated step,
    // not requiring any other clauses.
    pub fn direct(activated_step: &ProofStep, rule: Rule, clause: Clause) -> ProofStep {
        // Direct implication does not add to depth.
        let depth = activated_step.depth;
        let proof_size =
            activated_step.proof_size + u32::from(!matches!(rule, Rule::BooleanReduction(_)));
        let printable = clause.is_printable();
        ProofStep {
            clause,
            truthiness: activated_step.truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_direct(activated_step: &ProofStep, rule: Rule, clause: Clause) -> ProofStep {
        Self::direct(activated_step, rule, clause)
    }

    // Construct a ProofStep that is a specialization of a general pattern.
    pub fn specialization(
        pattern_id: usize,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::specialization_with_inspiration(pattern_id, None, pattern_step, clause)
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_specialization(
        pattern_id: usize,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::specialization(pattern_id, pattern_step, clause)
    }

    pub fn specialization_with_inspiration(
        pattern_id: usize,
        inspiration_id: Option<usize>,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        ProofStep {
            clause,
            truthiness: pattern_step.truthiness,
            rule: Rule::Specialization(SpecializationInfo {
                pattern_id,
                inspiration_id,
            }),
            simplification_rules: vec![],
            proof_size: pattern_step.proof_size + 1,
            depth: pattern_step.depth,
            printable: true,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_specialization_with_inspiration(
        pattern_id: usize,
        inspiration_id: Option<usize>,
        pattern_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::specialization_with_inspiration(pattern_id, inspiration_id, pattern_step, clause)
    }

    // Construct a new ProofStep via resolution.
    pub fn resolution(
        long_id: usize,
        long_step: &ProofStep,
        short_id: usize,
        short_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        let rule = Rule::Resolution(ResolutionInfo { short_id, long_id });

        let truthiness = short_step.truthiness.combine(long_step.truthiness);
        let proof_size = short_step.proof_size + long_step.proof_size + 1;

        let depth = if long_step.depth <= short_step.depth {
            if long_step.clause.contains(&clause) {
                // This is just a simplification
                short_step.depth
            } else {
                // This resolution is a new "theorem" that we are using.
                // So we need to add one to depth.
                short_step.depth + 1
            }
        } else {
            // This resolution is essentially continuing to resolve a theorem
            // statement that we have already fetched.
            long_step.depth
        };

        let printable = clause.is_printable();

        ProofStep {
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_resolution(
        long_id: usize,
        long_step: &ProofStep,
        short_id: usize,
        short_step: &ProofStep,
        clause: Clause,
    ) -> ProofStep {
        Self::resolution(long_id, long_step, short_id, short_step, clause)
    }

    // Create a replacement for this clause that has extra simplification rules.
    // The long step doesn't have an id because it isn't activated.
    pub fn simplified(
        long_step: ProofStep,
        short_steps: &[(usize, &ProofStep)],
        clause: Clause,
    ) -> ProofStep {
        let mut truthiness = long_step.truthiness;
        let mut simplification_rules = long_step.simplification_rules;
        let mut proof_size = long_step.proof_size;
        let mut depth = long_step.depth;
        for (short_id, short_step) in short_steps {
            truthiness = truthiness.combine(short_step.truthiness);
            simplification_rules.push(*short_id);
            proof_size += short_step.proof_size;
            depth = u32::max(depth, short_step.depth);
        }

        let printable = clause.is_printable();

        ProofStep {
            clause,
            truthiness,
            rule: long_step.rule,
            simplification_rules,
            proof_size,
            depth,
            printable,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_simplified(
        long_step: ProofStep,
        short_steps: &[(usize, &ProofStep)],
        clause: Clause,
    ) -> ProofStep {
        Self::simplified(long_step, short_steps, clause)
    }

    // Construct a new ProofStep via rewriting.
    // A ground unit is the target. The equality and its replacement can still have variables.
    pub fn rewrite(
        pattern_id: usize,
        pattern_step: &ProofStep,
        target_id: usize,
        target_step: &ProofStep,
        target_left: bool,
        path: &[usize],
        new_subterm: &Term,
    ) -> ProofStep {
        // Older callers do not supply the orientation. Search already knows it.
        let target = &target_step.clause.literals[0];
        let side = if target_left {
            &target.left
        } else {
            &target.right
        };
        let source = side.get_term_at_path(path).expect("rewrite position");
        let pattern = &pattern_step.clause.literals[0];
        let mut bindings = crate::variable_map::VariableMap::new();
        let forwards = bindings.match_terms(&pattern.left, source)
            && bindings.match_terms(&pattern.right, new_subterm);
        Self::directed_rewrite(
            pattern_id,
            pattern_step,
            target_id,
            target_step,
            target_left,
            path,
            forwards,
            new_subterm,
        )
    }

    pub(crate) fn directed_rewrite(
        pattern_id: usize,
        pattern_step: &ProofStep,
        target_id: usize,
        target_step: &ProofStep,
        target_left: bool,
        path: &[usize],
        forwards: bool,
        new_subterm: &Term,
    ) -> ProofStep {
        assert_eq!(target_step.clause.literals.len(), 1);
        let target_literal = &target_step.clause.literals[0];
        let (new_literal, _) =
            target_literal.replace_at_path(target_left, path, new_subterm.clone());
        let simplifying = new_literal.extended_kbo_cmp(&target_literal) == Ordering::Less;
        let (clause, trace) = Clause::from_traced_literal(new_literal, false);

        let truthiness = pattern_step.truthiness.combine(target_step.truthiness);

        let rule = Rule::Rewrite(RewriteInfo {
            pattern_id,
            target_id,
            target_left,
            path: path.into(),
            replacement: Box::new(new_subterm.clone()),
            forwards,
        });

        let proof_size = pattern_step.proof_size + target_step.proof_size + 1;

        let dependency_depth = std::cmp::max(pattern_step.depth, target_step.depth);
        let depth = if simplifying {
            dependency_depth
        } else {
            dependency_depth + 1
        };

        let printable = clause.is_printable();

        ProofStep {
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable,
            trace: Some(trace),
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_rewrite(
        pattern_id: usize,
        pattern_step: &ProofStep,
        target_id: usize,
        target_step: &ProofStep,
        target_left: bool,
        path: &[usize],
        new_subterm: &Term,
    ) -> ProofStep {
        Self::rewrite(
            pattern_id,
            pattern_step,
            target_id,
            target_step,
            target_left,
            path,
            new_subterm,
        )
    }

    // A proof step for finding a contradiction via a series of rewrites.
    pub fn multiple_rewrite(
        inequality_id: usize,
        active_ids: Vec<usize>,
        passive_ids: Vec<u32>,
        truthiness: Truthiness,
        depth: u32,
    ) -> ProofStep {
        let rule = Rule::MultipleRewrite(MultipleRewriteInfo {
            inequality_id,
            active_ids,
            passive_ids,
        });

        // proof size is wrong but we don't use it for a contradiction.
        ProofStep {
            clause: Clause::impossible(),
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size: 0,
            depth,
            printable: true,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_multiple_rewrite(
        inequality_id: usize,
        active_ids: Vec<usize>,
        passive_ids: Vec<u32>,
        truthiness: Truthiness,
        depth: u32,
    ) -> ProofStep {
        Self::multiple_rewrite(inequality_id, active_ids, passive_ids, truthiness, depth)
    }

    // Assumes the provided steps are indexed by passive id, and that we use all of them.
    pub fn passive_contradiction(passive_steps: &[ProofStep]) -> ProofStep {
        let rule = Rule::PassiveContradiction(passive_steps.len() as u32);
        let mut truthiness = Truthiness::Factual;
        let mut depth = 0;
        let mut proof_size = 0;
        for step in passive_steps {
            truthiness = truthiness.combine(step.truthiness);
            depth = std::cmp::max(depth, step.depth);
            proof_size += step.proof_size;
        }

        ProofStep {
            clause: Clause::impossible(),
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size,
            depth,
            printable: true,
            trace: None,
        }
    }

    // Compatibility entry point for callers using the original constructor name.
    pub fn new_passive_contradiction(passive_steps: &[ProofStep]) -> ProofStep {
        Self::passive_contradiction(passive_steps)
    }

    // Construct a ProofStep with fake heuristic data for testing
    pub fn mock(s: &str) -> ProofStep {
        let clause = Clause::parse(s);
        let truthiness = Truthiness::Factual;
        let rule = Rule::Assumption(AssumptionInfo {
            original: None,
            source: Source::mock(),
            defined_atom: None,
        });
        ProofStep {
            clause,
            truthiness,
            rule,
            simplification_rules: vec![],
            proof_size: 0,
            depth: 0,
            printable: true,
            trace: None,
        }
    }

    // The ids of the other clauses that this clause depends on.
    pub fn dependencies(&self) -> Vec<ProofStepId> {
        let mut answer = self.rule.premises();
        for rule in &self.simplification_rules {
            answer.push(ProofStepId::Active(*rule));
        }
        answer
    }

    pub fn active_dependencies(&self) -> Vec<usize> {
        self.active_dependencies_with_inspiration(false)
    }

    /// Select the dependency policy for proof extraction or search advice.
    /// Inspiration is advice, never an additional mathematical premise.
    pub fn active_dependencies_with_inspiration(&self, include_inspiration: bool) -> Vec<usize> {
        let mut dependencies: Vec<_> = self
            .dependencies()
            .iter()
            .filter_map(|id| match id {
                ProofStepId::Active(id) => Some(*id),
                _ => None,
            })
            .collect();
        if include_inspiration {
            if let Rule::Specialization(info) = &self.rule {
                dependencies.extend(info.inspiration_id);
            }
        }
        dependencies
    }

    pub fn depends_on_active(&self, id: usize) -> bool {
        self.dependencies()
            .iter()
            .any(|i| *i == ProofStepId::Active(id))
    }

    // Whether this is the last step of the proof
    pub fn finishes_proof(&self) -> bool {
        self.clause.is_impossible()
    }

    pub fn automatic_reject(&self) -> bool {
        // Cut off degenerate chains before they exhaust the prover stack.
        // Independently limit deductions made solely from library facts.
        self.depth >= 30 || (self.truthiness == Truthiness::Factual && self.proof_size > 2)
    }
}
