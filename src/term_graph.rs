// Modified for Venticorn.
use fxhash::FxHashMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::fmt;
use std::hash::Hash;

use crate::atom::Atom;
use crate::clause::Clause;
use crate::literal::Literal;
use crate::term::Term;

use crate::clause_set::{ClauseId, GroundClauseSet, LiteralId, Normalization};
pub use crate::clause_set::{GroupId, TermId};

/// Every time we set two terms equal or not equal, that action is tagged with a StepId.
/// The term graph uses it to provide a history of the reasoning that led to a conclusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StepId(pub usize);

impl StepId {
    pub fn get(&self) -> usize {
        self.0
    }
}

impl fmt::Display for StepId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.get())
    }
}

/// Why an equality holds, independent of how a proof traverses its edge.
#[derive(Debug, Eq, PartialEq, Copy, Clone, Ord, PartialOrd)]
pub struct RewriteSource {
    /// The id of the rule used for this rewrite.
    /// We know this rewrite is true based on the pattern step alone.
    pub pattern_id: StepId,

    /// The id of the rule containing the subterm that inspired this rewrite.
    /// If it was just the rewrite pattern that inspired this step, this is None.
    /// This isn't mathematically necessary to prove the step, but it is necessary to recreate this rule.
    pub inspiration_id: Option<StepId>,
    /// Depth supplied by callers without a concrete inspiration step.
    pub subterm_depth: Option<u32>,
    // Endpoint order belongs to the pattern, independent of graph traversal.
    left: TermId,
    right: TermId,
}

impl RewriteSource {
    fn direction(self, start: TermId, end: TermId) -> Option<bool> {
        match (start, end) {
            p if p == (self.left, self.right) => Some(true),
            p if p == (self.right, self.left) => Some(false),
            _ => None,
        }
    }
}

/// One concrete use of an equality along a path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteStep {
    pub source: RewriteSource,
    pub input_term: Term,
    pub output_term: Term,
    pub forwards: bool,
}

impl RewriteStep {
    /// Return the terms in the order of the source equality, independent
    /// of which way this edge was traversed.
    pub(crate) fn into_pattern_terms(self) -> (Term, Term) {
        if self.forwards {
            (self.input_term, self.output_term)
        } else {
            (self.output_term, self.input_term)
        }
    }

    fn from_edge(
        graph: &TermGraph,
        source: RewriteSource,
        start: TermId,
        end: TermId,
    ) -> Option<Self> {
        Some(Self {
            source,
            forwards: source.direction(start, end)?,
            input_term: graph.get_term(start).clone(),
            output_term: graph.get_term(end).clone(),
        })
    }
}

/// The goal of the TermGraph is to find a contradiction.
/// When we do, we need to explain to the outside world why this is actually a contradiction.
/// The TermGraphContradiction encodes this.
#[derive(Debug, Eq, PartialEq)]
pub struct TermGraphContradiction {
    /// Every contradiction is based on one inequality, plus a set of rewrites that turn
    /// one side of the inequality into the other.
    pub inequality_id: usize,

    /// The rewrites that turn one side of the inequality into the other.
    pub rewrite_chain: Vec<RewriteStep>,
}

// Each term has a Decomposition that describes how it is created.
#[derive(Debug, Eq, Hash, PartialEq, Clone)]
enum Decomposition {
    // The term is just equal to an atom
    Atomic(Atom),

    // Head and args
    Compound(TermId, Vec<TermId>),
}

#[derive(Clone)]
struct TermInfo {
    term: Term,
    group: GroupId,
    decomp: Decomposition,

    // The terms that this one can be directly turned into.
    // When the step id is not provided, we concluded it from composition.
    adjacent: Vec<(TermId, Option<RewriteSource>)>,
}

/// Terms always point directly to a live group. A saved group identifier
/// can outlive its representative, so keep the destination after a merge.
#[derive(Clone)]
enum GroupSlot {
    Live(GroupInfo),
    Remapped(GroupId),
}

impl GroupSlot {
    fn live(&self) -> &GroupInfo {
        match self {
            Self::Live(info) => info,
            Self::Remapped(to) => panic!("expected live group, redirected to {to}"),
        }
    }
    fn live_mut(&mut self) -> &mut GroupInfo {
        match self {
            Self::Live(info) => info,
            Self::Remapped(to) => panic!("expected live group, redirected to {to}"),
        }
    }
}
#[derive(Clone)]
struct GroupInfo {
    // All of the terms that belong to this group, in the order they were added.
    terms: Vec<TermId>,

    // Each way to create a term of this group by composing subterms from other groups.
    // This might include references to deleted compounds. They are only cleaned up lazily.
    compounds: Vec<CompoundId>,

    // The other groups that we know are not equal to this one.
    // For each inequality, we store the two terms that we know are not equal,
    // along with the step that we know it from.
    inequalities: HashMap<GroupId, (TermId, TermId, StepId)>,
}

impl GroupInfo {
    fn heuristic_size(&self) -> usize {
        self.terms.len() + self.compounds.len()
    }
}

// Each composition relation between terms implies a composition relation between groups.
// The composition relations between groups each get their own id, so we can update them when
// we combine groups.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct CompoundId(u32);
impl CompoundId {
    fn get(self) -> u32 {
        self.0
    }
}

impl fmt::Display for CompoundId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.get())
    }
}

#[derive(Debug, Eq, Hash, PartialEq, Clone)]
struct CompoundKey {
    head: GroupId,
    args: Vec<GroupId>,
}

impl CompoundKey {
    fn remap_group(&mut self, small_group: GroupId, large_group: GroupId) {
        if self.head == small_group {
            self.head = large_group;
        }
        for arg in &mut self.args {
            if *arg == small_group {
                *arg = large_group;
            }
        }
    }

    fn groups(&self) -> Vec<GroupId> {
        let mut answer = vec![self.head];
        answer.extend(self.args.iter().copied());
        answer.sort();
        answer.dedup();
        answer
    }

    fn touches_group(&self, group: GroupId) -> bool {
        if self.head == group {
            return true;
        }
        self.args.contains(&group)
    }
}

impl fmt::Display for CompoundKey {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.head)?;
        if !self.args.is_empty() {
            write!(f, "(")?;
            for (i, arg) in self.args.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", arg)?;
            }
            write!(f, ")")?;
        }
        Ok(())
    }
}

#[derive(Clone)]
struct CompoundInfo {
    key: CompoundKey,
    result_term: TermId,
}

impl fmt::Display for CompoundInfo {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "key {} -> term {}", self.key, self.result_term)
    }
}

#[derive(Clone, Copy)]
struct LiteralInfo {
    positive: bool,
    left: TermId,
    right: TermId,
}

// Finish index repairs before processing any new logical consequences.
#[derive(Clone)]
enum SemanticOperation {
    Recheck(ClauseId, StepId),
    Inequality(TermId, TermId, StepId),
    Identify(TermId, TermId, Option<RewriteSource>),
}

/// The TermGraph stores concrete terms, along with relationships between them that represent
/// equality, inequality, and subterm relationships.
#[derive(Clone)]
pub struct TermGraph {
    // terms maps TermId to TermInfo.
    terms: Vec<TermInfo>,

    // groups maps GroupId to GroupInfo.
    groups: Vec<GroupSlot>,

    // compounds maps CompoundId to CompoundInfo.
    // When a compound is deleted, we replace it with None.
    compounds: Vec<Option<CompoundInfo>>,

    clauses: GroundClauseSet,
    // Keep the originating premise when moving a clause. This alone
    // is not a complete rewrite justification for a derived unit.
    origins: HashMap<ClauseId, StepId>,

    // Keying the compounds so that we can check if a composition belongs to an existing group.
    compound_map: FxHashMap<CompoundKey, TermId>,

    // Each term has its decomposition stored so that we can look it back up again
    decompositions: FxHashMap<Decomposition, TermId>,

    // Drain newly discovered relations only after group indexes are consistent.
    pending: Vec<SemanticOperation>,
    // Only the independent checker needs to resolve shortened clauses
    // against other premises. Search does not retain these notifications.
    shortened: Option<Vec<ClauseId>>,

    // Set when we discover a contradiction.
    // The provided step sets these terms to be unequal. However, the term graph also
    // knows that they are equal. This is a contradiction.
    contradiction: Option<(TermId, TermId, StepId)>,
    empty_clause: bool,
    // A reduced disjunction needs all its falsified alternatives to justify
    // a unit. A rewrite-only explanation cannot represent that dependency.
    used_reduction: bool,
}

impl TermGraph {
    pub fn new() -> TermGraph {
        TermGraph {
            terms: Vec::new(),
            groups: Vec::new(),
            compounds: Vec::new(),
            clauses: GroundClauseSet::new(),
            origins: HashMap::new(),
            compound_map: FxHashMap::default(),
            decompositions: FxHashMap::default(),
            pending: Vec::new(),
            shortened: None,
            contradiction: None,
            empty_clause: false,
            used_reduction: false,
        }
    }

    pub(crate) fn for_checker() -> Self {
        Self {
            shortened: Some(Vec::new()),
            ..Self::new()
        }
    }

    /// Propagation can reduce a clause again or retire it before the
    /// checker resumes. Read just the final surviving literals.
    pub(crate) fn take_shortened(&mut self) -> Vec<Clause> {
        let Some(ids) = &mut self.shortened else {
            return vec![];
        };
        if ids.is_empty() {
            return vec![];
        }
        let mut ids = std::mem::take(ids);
        ids.sort_unstable();
        ids.dedup();
        ids.into_iter()
            .filter_map(|id| {
                if !self.clauses.contains(&id) {
                    return None;
                }
                let literals = id
                    .literals()
                    .iter()
                    .map(|l| {
                        let [a, b] = l.groups();
                        Literal::new(
                            l.positive(),
                            self.get_term(self.representative(a)).clone(),
                            self.get_term(self.representative(b)).clone(),
                        )
                    })
                    .collect();
                Some(Clause::new(literals))
            })
            .collect()
    }

    /// Compatibility constructor. Graph operations no longer print diagnostics.
    pub fn new_verbose() -> Self {
        Self::new()
    }

    /// Returns None if this term isn't in the graph.
    pub fn get_term_id(&self, term: &Term) -> Option<TermId> {
        // Look up the head
        let head_key = Decomposition::Atomic(term.head.clone());
        let head_id = *self.decompositions.get(&head_key)?;

        if term.args.is_empty() {
            return Some(head_id);
        }

        // Look up the args
        let mut arg_ids = Vec::new();
        for arg in &term.args {
            arg_ids.push(self.get_term_id(arg)?);
        }

        let compound_key = Decomposition::Compound(head_id, arg_ids);
        self.decompositions.get(&compound_key).copied()
    }

    pub fn get_term(&self, term_id: TermId) -> &Term {
        &self.terms[term_id.get() as usize].term
    }

    pub fn get_group_id(&self, term_id: TermId) -> GroupId {
        self.terms[term_id.get() as usize].group
    }

    /// Bring a saved group identifier up to date. A second pass compresses
    /// the path without allocating a vector, even for a long chain.
    pub fn update_group_id(&mut self, group: GroupId) -> GroupId {
        let mut root = group;
        while let GroupSlot::Remapped(next) = self.groups[root.get() as usize] {
            root = next;
        }
        let mut current = group;
        while let GroupSlot::Remapped(next) = self.groups[current.get() as usize] {
            if next == root {
                break;
            }
            self.groups[current.get() as usize] = GroupSlot::Remapped(root);
            current = next;
        }
        root
    }

    /// Resolve retired groups before canonicalizing a saved clause again.
    pub fn normalize(&mut self, clause: ClauseId) -> Normalization {
        let updated = clause
            .literals()
            .iter()
            .map(|l| {
                let [a, b] = l.groups();
                LiteralId::new(
                    self.update_group_id(a),
                    self.update_group_id(b),
                    l.positive(),
                )
            })
            .collect();
        ClauseId::new(updated)
    }

    pub fn has_contradiction(&self) -> bool {
        self.empty_clause || self.contradiction.is_some()
    }

    /// A reduced disjunction cannot be represented by a rewrite chain alone.
    pub fn has_contradiction_trace(&self) -> bool {
        !self.used_reduction && self.contradiction.is_some()
    }

    pub fn get_contradiction(&self) -> Option<TermGraphContradiction> {
        self.get_contradiction_trace()
    }

    /// Only expose contradictions whose premises can be replayed as rewrites.
    pub fn get_contradiction_trace(&self) -> Option<TermGraphContradiction> {
        if !self.has_contradiction_trace() {
            return None;
        }
        let (term1, term2, inequality_id) = self.contradiction?;
        let mut rewrite_chain = vec![];
        self.expand_steps(term1, term2, &mut rewrite_chain);
        Some(TermGraphContradiction {
            inequality_id: inequality_id.get(),
            rewrite_chain,
        })
    }

    fn get_group_info(&self, group_id: GroupId) -> &GroupInfo {
        self.groups[group_id.get() as usize].live()
    }

    // Inserts the head of the provided term as an atom.
    // If it's already in the graph, return the existing term id.
    // Otherwise, make a new term id and give it a new group.
    fn insert_head(&mut self, term: &Term) -> TermId {
        let key = Decomposition::Atomic(term.head.clone());
        if let Some(&id) = self.decompositions.get(&key) {
            return id;
        }

        // Make a new term and group
        let term_id = TermId(u32::try_from(self.terms.len()).expect("graph ID capacity"));
        let group_id = GroupId(u32::try_from(self.groups.len()).expect("graph ID capacity"));

        let head = Term {
            term_type: term.head_type,
            head_type: term.head_type,
            head: term.head.clone(),
            args: vec![],
        };
        let term_info = TermInfo {
            term: head,
            group: group_id,
            decomp: key.clone(),
            adjacent: vec![],
        };
        self.terms.push(term_info);
        let group_info = GroupSlot::Live(GroupInfo {
            terms: vec![term_id],
            compounds: vec![],
            inequalities: HashMap::new(),
        });
        self.groups.push(group_info);
        self.decompositions.insert(key, term_id);
        term_id
    }

    // Inserts a term composition relationship.
    // If it's already in the graph, return the existing term id.
    // Otherwise, make a new term and group.
    fn insert_term_compound(&mut self, term: &Term, head: TermId, args: Vec<TermId>) -> TermId {
        let key = Decomposition::Compound(head, args);
        if let Some(&id) = self.decompositions.get(&key) {
            return id;
        }

        // Make a new term and group
        let term_id = TermId(u32::try_from(self.terms.len()).expect("graph ID capacity"));
        let group_id = GroupId(u32::try_from(self.groups.len()).expect("graph ID capacity"));
        let term_info = TermInfo {
            term: term.clone(),
            group: group_id,
            decomp: key.clone(),
            adjacent: vec![],
        };
        self.terms.push(term_info);
        let group_info = GroupSlot::Live(GroupInfo {
            terms: vec![term_id],
            compounds: vec![],
            inequalities: HashMap::new(),
        });
        self.groups.push(group_info);
        self.decompositions.insert(key, term_id);
        term_id
    }

    // Adds a group composition relationship.
    // If we should combine groups, add them to the pending list.
    fn insert_group_compound(&mut self, head: GroupId, args: Vec<GroupId>, result_term: TermId) {
        let result_group = self.get_group_id(result_term);
        let key = CompoundKey { head, args };
        if let Some(&existing_result_term) = self.compound_map.get(&key) {
            let existing_result_group = self.get_group_id(existing_result_term);
            if existing_result_group != result_group {
                self.pending.push(SemanticOperation::Identify(
                    existing_result_term,
                    result_term,
                    None,
                ));
            }
            return;
        }

        // We need to make a new relatinoship
        let compound_info = CompoundInfo {
            key: key.clone(),
            result_term,
        };
        for group in key.groups() {
            self.groups[group.get() as usize]
                .live_mut()
                .compounds
                .push(CompoundId(
                    u32::try_from(self.compounds.len()).expect("graph ID capacity"),
                ));
        }
        self.compounds.push(Some(compound_info));
        self.compound_map.insert(key, result_term);
        return;
    }

    /// Inserts a term.
    /// Makes a new term, group, and compound if necessary.
    pub fn insert_term(&mut self, term: &Term) -> TermId {
        let head_term_id = self.insert_head(term);
        if term.args.is_empty() {
            return head_term_id;
        }
        // Inserting a later argument can trigger congruence closure. Resolve
        // representatives after all recursive insertions have finished.
        let arg_term_ids: Vec<_> = term.args.iter().map(|arg| self.insert_term(arg)).collect();
        let head_group_id = self.get_group_id(head_term_id);
        let arg_group_ids = arg_term_ids
            .iter()
            .map(|&id| self.get_group_id(id))
            .collect();
        let result_term_id = self.insert_term_compound(term, head_term_id, arg_term_ids);
        self.insert_group_compound(head_group_id, arg_group_ids, result_term_id);
        self.process_pending();
        result_term_id
    }

    fn representative(&self, group: GroupId) -> TermId {
        // Keep Boolean literals in predicate form when another member
        // of this class happened to be interned before true.
        if let Some(&truth) = self.decompositions.get(&Decomposition::Atomic(Atom::True)) {
            if self.get_group_id(truth) == group {
                return truth;
            }
        }
        self.get_group_info(group).terms[0]
    }
    fn requeue(&mut self, detached: BTreeSet<ClauseId>) {
        for c in detached {
            let step = self.origins.remove(&c).expect("missing clause origin");
            self.pending.push(SemanticOperation::Recheck(c, step));
        }
    }
    fn revisit_inequality(&mut self, a: GroupId, b: GroupId) {
        for sign in [true, false] {
            let affected = self.clauses.remove_literal(&LiteralId::new(a, b, sign));
            self.requeue(affected);
        }
    }
    /// Record a ground disjunction. Intern every term before indexing its
    /// current group because interning can trigger a congruence merge.
    pub fn insert_clause(&mut self, clause: &Clause, step: StepId) {
        assert!(
            !clause.has_any_variable(),
            "the term graph accepts only concrete clauses"
        );
        match clause.literals.as_slice() {
            [] => {
                self.empty_clause = true;
                return;
            }
            [l] => {
                let a = self.insert_term(&l.left);
                let b = self.insert_term(&l.right);
                if l.positive {
                    self.set_terms_equal(a, b, step, None)
                } else {
                    self.set_terms_not_equal(a, b, step)
                }
                return;
            }
            _ => (),
        }
        let terms: Vec<_> = clause
            .literals
            .iter()
            .map(|l| {
                (
                    self.insert_term(&l.left),
                    self.insert_term(&l.right),
                    l.positive,
                )
            })
            .collect();
        let literals = terms
            .into_iter()
            .map(|(a, b, sign)| LiteralId::new(self.get_group_id(a), self.get_group_id(b), sign))
            .collect();
        let normalized = ClauseId::new(literals);
        // A reflexive disequality can vanish in the first normalization,
        // before the lookup of known disequalities below.
        let shortened =
            matches!(&normalized, Normalization::Clause(id) if id.literals().len()<clause.len());
        self.accept_clause(normalized, step, shortened);
        self.process_pending();
    }

    // Merge the small group into the large group.
    fn remap_group(
        &mut self,
        old_term: TermId,
        old_group: GroupId,
        new_term: TermId,
        new_group: GroupId,
        step: Option<RewriteSource>,
    ) {
        let GroupSlot::Live(old_info) = std::mem::replace(
            &mut self.groups[old_group.get() as usize],
            GroupSlot::Remapped(new_group),
        ) else {
            unreachable!("group already merged")
        };
        for &term_id in &old_info.terms {
            self.terms[term_id.get() as usize].group = new_group;
        }

        let mut keep_compounds = vec![];
        for compound_id in old_info.compounds {
            {
                let compound = match &mut self.compounds[compound_id.get() as usize] {
                    Some(compound) => compound,
                    None => {
                        // This compound has already been deleted.
                        // Time to lazily delete the reference to it.
                        continue;
                    }
                };
                self.compound_map.remove(&compound.key);
                compound.key.remap_group(old_group, new_group);
            }
            let compound = self.compounds[compound_id.get() as usize]
                .as_ref()
                .expect("how does this happen?");

            if let Some(&existing_result_term) = self.compound_map.get(&compound.key) {
                // An compound for the new relationship already exists.
                // Instead of inserting compound.result, we need to delete this compound, and merge the
                // intended result with result_group.
                self.pending.push(SemanticOperation::Identify(
                    compound.result_term,
                    existing_result_term,
                    None,
                ));
                self.compounds[compound_id.get() as usize] = None;
            } else {
                self.compound_map
                    .insert(compound.key.clone(), compound.result_term);
                keep_compounds.push(compound_id);
            }
        }

        // A transferred disequality can also shorten a clause mentioning
        // only the destination group. Revisit the two signed buckets.
        let affected = self.clauses.remove_group(old_group);
        self.requeue(affected);
        for (other, evidence) in old_info.inequalities {
            let reverse = &mut self.groups[other.get() as usize].live_mut().inequalities;
            reverse
                .remove(&old_group)
                .expect("missing reverse inequality");
            if other == new_group {
                self.contradiction = Some(evidence);
                continue;
            }
            if let std::collections::hash_map::Entry::Vacant(entry) = reverse.entry(new_group) {
                entry.insert(evidence);
                self.groups[new_group.get() as usize]
                    .live_mut()
                    .inequalities
                    .insert(other, evidence);
                self.revisit_inequality(new_group, other);
            }
        }
        let new_info = self.groups[new_group.get() as usize].live_mut();
        new_info.terms.extend(old_info.terms);
        new_info.compounds.extend(keep_compounds);

        self.terms[old_term.get() as usize]
            .adjacent
            .push((new_term, step));
        self.terms[new_term.get() as usize]
            .adjacent
            .push((old_term, step));
    }

    /// A queried spelling can be new even when its arguments already
    /// belong to a known compound. Follow equivalence classes recursively
    /// without assigning a new term or changing the graph's proof history.
    fn congruent_term_id(&self, term: &Term) -> Option<TermId> {
        let head = *self.decompositions.get(&Decomposition::Atomic(term.head))?;
        if term.args.is_empty() {
            return Some(head);
        }
        let args = term
            .args
            .iter()
            .map(|arg| self.congruent_term_id(arg).map(|id| self.get_group_id(id)))
            .collect::<Option<Vec<_>>>()?;
        self.compound_map
            .get(&CompoundKey {
                head: self.get_group_id(head),
                args,
            })
            .copied()
    }

    /// Evaluate a relation using known term identities, without extending the graph.
    pub fn evaluate_literal(&self, literal: &Literal) -> Option<bool> {
        self.literal_truth(&self.resolve_literal(literal)?)
    }

    fn resolve_literal(&self, literal: &Literal) -> Option<LiteralInfo> {
        Some(LiteralInfo {
            positive: literal.positive,
            left: self.congruent_term_id(&literal.left)?,
            right: self.congruent_term_id(&literal.right)?,
        })
    }

    // Require the entire canonical disjunction, modulo known false literals.
    pub(crate) fn contains_disjunction(&self, clause: &Clause) -> bool {
        if clause.len() < 2 || clause.has_any_variable() {
            return false;
        }
        let key = |positive, left, right| {
            let a = self.get_group_id(left);
            let b = self.get_group_id(right);
            LiteralId::new(a, b, positive)
        };
        let mut query = Vec::with_capacity(clause.len());
        for literal in &clause.literals {
            let Some(relation) = self.resolve_literal(literal) else {
                return false;
            };
            // Only refuted alternatives disappear. Unknowns must still
            // match, even when all the other terms are already interned.
            if self.literal_truth(&relation) != Some(false) {
                query.push(key(relation.positive, relation.left, relation.right));
            }
        }
        matches!(ClauseId::new(query),Normalization::Clause(key) if self.clauses.contains(&key))
    }

    /// Entailment includes explosion. Evaluation keeps the actual truth
    /// value separate so callers can still demand independent evidence.
    pub fn check_clause(&self, clause: &Clause) -> bool {
        self.has_contradiction()
            || self.evaluate_clause(clause) == Some(true)
            || self.contains_disjunction(clause)
    }

    /// A true alternative decides a disjunction even after an unknown one.
    /// False requires every alternative to be refuted.
    pub fn evaluate_clause(&self, clause: &Clause) -> Option<bool> {
        let mut answer = Some(false);
        for l in &clause.literals {
            match self.evaluate_literal(l) {
                Some(true) => return Some(true),
                Some(false) => (),
                None => answer = None,
            }
        }
        answer
    }

    fn literal_truth(&self, l: &LiteralInfo) -> Option<bool> {
        let a = self.get_group_id(l.left);
        let b = self.get_group_id(l.right);
        if a == b {
            Some(l.positive)
        } else if self.get_group_info(a).inequalities.contains_key(&b) {
            Some(!l.positive)
        } else {
            None
        }
    }

    fn accept_clause(&mut self, normalized: Normalization, step: StepId, changed: bool) {
        let clause = match normalized {
            Normalization::True => return,
            Normalization::False => {
                self.empty_clause = true;
                return;
            }
            Normalization::Clause(id) => id,
        };
        // Allocate a new buffer only if an equality is actually refuted.
        let mut reduced = None;
        for (i, &l) in clause.literals().iter().enumerate() {
            let [a, b] = l.groups();
            if self.get_group_info(a).inequalities.contains_key(&b) {
                if !l.positive() {
                    return;
                }
                reduced.get_or_insert_with(|| clause.literals()[..i].to_vec());
            } else if let Some(kept) = &mut reduced {
                kept.push(l);
            }
        }
        let remaining = reduced.as_deref().unwrap_or_else(|| clause.literals());
        match remaining {
            [] => self.empty_clause = true,
            [unit] => {
                let [a, b] = unit.groups().map(|id| self.representative(id));
                self.used_reduction = true;
                let op = if unit.positive() {
                    SemanticOperation::Identify(
                        a,
                        b,
                        Some(RewriteSource {
                            pattern_id: step,
                            inspiration_id: None,
                            subterm_depth: None,
                            left: a,
                            right: b,
                        }),
                    )
                } else {
                    SemanticOperation::Inequality(a, b, step)
                };
                self.pending.push(op);
            }
            _ => {
                let changed = changed || reduced.is_some();
                let key = if let Some(kept) = reduced {
                    ClauseId::from_subset(kept)
                } else {
                    clause
                };
                if self.clauses.insert(key.clone()) {
                    self.origins.insert(key.clone(), step);
                    // Revisit each resolvent after queued merges. Any unit
                    // obtained here is a reduction, never a direct rewrite.
                    self.clauses.resolve(&key, |c| {
                        self.pending.push(SemanticOperation::Recheck(c, step))
                    });
                    if changed {
                        if let Some(ids) = &mut self.shortened {
                            ids.push(key);
                        }
                    }
                }
            }
        }
    }
    fn process_pending(&mut self) {
        while let Some(op) = self.pending.pop() {
            if self.has_contradiction() {
                self.pending.clear();
                break;
            }
            match op {
                SemanticOperation::Inequality(a, b, step) => {
                    self.set_terms_not_equal_once(a, b, step)
                }
                SemanticOperation::Recheck(id, step) => {
                    let current = self.normalize(id);
                    self.accept_clause(current, step, true);
                }
                SemanticOperation::Identify(a, b, step) => self.set_terms_equal_once(a, b, step),
            }
        }
    }

    // Set two terms to be equal.
    // Doesn't repeat to find the logical closure.
    // For that, use identify_terms.
    fn set_terms_equal_once(&mut self, term1: TermId, term2: TermId, step: Option<RewriteSource>) {
        let group1 = self.get_group_id(term1);
        let group2 = self.get_group_id(term2);
        if group1 == group2 {
            // They already are equal
            return;
        }
        let info1 = self.get_group_info(group1);
        let info2 = self.get_group_info(group2);

        // Keep around the smaller number, as a tiebreak
        if (info1.heuristic_size(), group2) < (info2.heuristic_size(), group1) {
            self.remap_group(term1, group1, term2, group2, step)
        } else {
            self.remap_group(term2, group2, term1, group1, step)
        };
    }

    /// Assert equality with optional legacy depth metadata.
    pub fn set_terms_equal(&mut self, a: TermId, b: TermId, pattern: StepId, depth: Option<u32>) {
        self.set_terms_equal_with_inspiration(a, b, pattern, None, depth)
    }
    /// Record a rewrite and the optional step that supplied its concrete terms.
    pub fn set_terms_equal_with_inspiration(
        &mut self,
        term1: TermId,
        term2: TermId,
        pattern_id: StepId,
        inspiration_id: Option<StepId>,
        subterm_depth: Option<u32>,
    ) {
        let step = RewriteSource {
            pattern_id,
            inspiration_id,
            subterm_depth,
            left: term1,
            right: term2,
        };
        self.pending
            .push(SemanticOperation::Identify(term1, term2, Some(step)));
        self.process_pending();
    }

    pub fn set_terms_not_equal(&mut self, term1: TermId, term2: TermId, step: StepId) {
        self.pending
            .push(SemanticOperation::Inequality(term1, term2, step));
        self.process_pending();
    }
    fn set_terms_not_equal_once(&mut self, term1: TermId, term2: TermId, step: StepId) {
        let group1 = self.get_group_id(term1);
        let group2 = self.get_group_id(term2);
        if group1 == group2 {
            self.contradiction = Some((term1, term2, step));
            return;
        }

        let info1 = &mut self.groups[group1.get() as usize].live_mut();
        if info1.inequalities.contains_key(&group2) {
            return;
        }
        info1.inequalities.insert(group2, (term1, term2, step));
        let info2 = &mut self.groups[group2.get() as usize].live_mut();
        let prev = info2.inequalities.insert(group1, (term1, term2, step));
        if prev.is_some() {
            panic!("asymmetry in group inequalities");
        }
        self.revisit_inequality(group1, group2);
    }

    fn as_compound(&self, term: TermId) -> (TermId, &Vec<TermId>) {
        match &self.terms[term.get() as usize].decomp {
            Decomposition::Compound(head, args) => (*head, args),
            _ => panic!("not a compound"),
        }
    }

    // Gets a step of edges that demonstrate that term1 and term2 are equal.
    // The step is None if the edge is composite.
    // Panics if there is no path.
    fn get_path(
        &self,
        term1: TermId,
        term2: TermId,
    ) -> Vec<(TermId, TermId, Option<RewriteSource>)> {
        if term1 == term2 {
            return vec![];
        }

        // Find paths that lead to term2 from everywhere.
        // predecessor maps term_a -> (term_b, step) where the edge
        //   (term_a, term_b, step)
        // is the first edge to get to term2 from term_a.
        let mut next_edge = HashMap::new();

        let mut queue = vec![term2];
        'outer: loop {
            let term_b = queue.pop().expect("no path between terms");
            for (term_a, step) in &self.terms[term_b.get() as usize].adjacent {
                if next_edge.contains_key(term_a) {
                    // We already have a way to get from term_a to term2
                    continue;
                }
                next_edge.insert(*term_a, (term_b, *step));
                if *term_a == term1 {
                    break 'outer;
                }
                queue.push(*term_a);
            }
        }

        let mut answer = vec![];
        let mut term_a = term1;
        while term_a != term2 {
            let (term_b, step) = next_edge[&term_a];
            answer.push((term_a, term_b, step));
            term_a = term_b;
        }
        answer
    }

    // For every step from term1 to term2, show the rewritten subterms, as well as the
    // id of the rule that enabled it, if there is one.
    // This is "postorder" in the sense that we show a rewritten compound term after showing
    // the rewrites for the subterms.
    // The compound rewrites have a step id of None.
    // The rewritten subterms have a step id with the rule that they are based on.
    fn expand_steps(&self, term1: TermId, term2: TermId, output: &mut Vec<RewriteStep>) {
        if term1 == term2 {
            return;
        }
        let path = self.get_path(term1, term2);
        for (a_id, b_id, step) in path {
            if step.is_none() {
                // We have a compound relationship between a_id and b_id
                let (head_a, args_a) = self.as_compound(a_id);
                let (head_b, args_b) = self.as_compound(b_id);
                assert_eq!(args_a.len(), args_b.len());
                self.expand_steps(head_a, head_b, output);
                for (arg_a, arg_b) in args_a.iter().zip(args_b.iter()) {
                    self.expand_steps(*arg_a, *arg_b, output);
                }
            }

            if let Some(source) = step {
                let usage = RewriteStep::from_edge(self, source, a_id, b_id)
                    .expect("edge must join its recorded endpoints");
                output.push(usage);
            }
        }
    }

    fn get_step_ids_helper(&self, term1: TermId, term2: TermId, output: &mut BTreeSet<StepId>) {
        if term1 == term2 {
            return;
        }
        let path = self.get_path(term1, term2);
        for (term_a, term_b, step) in path {
            match step {
                Some(step) => {
                    output.insert(step.pattern_id);
                }
                None => {
                    let (head_a, args_a) = self.as_compound(term_a);
                    let (head_b, args_b) = self.as_compound(term_b);
                    assert_eq!(args_a.len(), args_b.len());
                    self.get_step_ids_helper(head_a, head_b, output);
                    for (arg_a, arg_b) in args_a.iter().zip(args_b.iter()) {
                        self.get_step_ids_helper(*arg_a, *arg_b, output);
                    }
                }
            }
        }
    }

    /// Extract a list of steps ids that we used to prove that these two terms are equal.
    /// This does deduplicate.
    pub fn get_step_ids(&self, term1: TermId, term2: TermId) -> Vec<usize> {
        assert!(
            !self.used_reduction,
            "a rewrite path cannot certify clause reduction"
        );
        let mut answer = BTreeSet::new();
        self.get_step_ids_helper(term1, term2, &mut answer);
        answer.into_iter().map(|id| id.get()).collect()
    }

    pub fn show_graph(&self) {
        println!("terms:");
        for (i, term_info) in self.terms.iter().enumerate() {
            println!("term {}, group {}: {}", i, term_info.group, term_info.term);
        }
        println!("compounds:");
        for compound in &self.compounds {
            if let Some(compound) = compound {
                println!("{}", compound);
            }
        }
    }

    // Checks that the group id has not been remapped
    fn validate_group_id(&self, group_id: GroupId) -> &GroupInfo {
        assert!(group_id < GroupId(u32::try_from(self.groups.len()).expect("graph ID capacity")));
        self.get_group_info(group_id)
    }

    /// Count live disjunctions mentioning the equivalence class of this term.
    pub fn clause_count(&self, term: TermId) -> usize {
        self.clauses.group_count(self.get_group_id(term))
    }

    /// Panics if it finds a consistency problem.
    pub fn validate(&self) {
        assert!(self.pending.is_empty(), "unfinished graph updates");
        for (term_id, term_info) in self.terms.iter().enumerate() {
            let info = self.validate_group_id(term_info.group);
            assert!(info.terms.contains(&TermId(term_id as u32)));
        }

        for (group_id, group_info) in self.groups.iter().enumerate() {
            let group_info = match group_info {
                GroupSlot::Live(info) => info,
                GroupSlot::Remapped(to) => {
                    assert_ne!(to.get() as usize, group_id);
                    assert!((to.get() as usize) < self.groups.len());
                    continue;
                }
            };
            for (other, evidence) in &group_info.inequalities {
                let id = GroupId(group_id as u32);
                assert_ne!(id, *other);
                assert_eq!(
                    self.validate_group_id(*other).inequalities.get(&id),
                    Some(evidence)
                );
                let (a, b, _) = *evidence;
                assert_eq!(
                    LiteralId::new(self.get_group_id(a), self.get_group_id(b), false),
                    LiteralId::new(id, *other, false)
                );
            }
            for term_id in &group_info.terms {
                let term_group = self.terms[term_id.get() as usize].group;
                assert_eq!(term_group, GroupId(group_id as u32));
            }
            for compound_id in &group_info.compounds {
                let compound = &self.compounds[compound_id.get() as usize];
                let compound = match compound {
                    Some(compound) => compound,
                    None => continue,
                };
                assert!(compound.key.touches_group(GroupId(group_id as u32)));
            }
        }

        self.clauses.validate();
        assert_eq!(self.origins.len(), self.clauses.len());
        for clause in self.origins.keys() {
            assert!(self.clauses.contains(clause));
            assert!(clause.literals().len() >= 2);
            for lit in clause.literals() {
                let [a, b] = lit.groups();
                self.validate_group_id(b);
                assert!(!self.validate_group_id(a).inequalities.contains_key(&b));
            }
        }
        for (compound_id, compound) in self.compounds.iter().enumerate() {
            let compound = match compound {
                Some(compound) => compound,
                None => continue,
            };
            let groups = compound.key.groups();
            for group in groups {
                let info = self.validate_group_id(group);
                assert!(info.compounds.contains(&CompoundId(compound_id as u32)));
            }
        }
    }

    #[cfg(test)]
    fn with_clauses(clauses: &[&str]) -> Self {
        let mut graph = Self::new();
        for (i, clause) in clauses.iter().enumerate() {
            graph.insert_clause_str(clause, StepId(i));
        }
        graph
    }

    #[cfg(test)]
    fn insert_clause_str(&mut self, text: &str, step: StepId) {
        self.insert_clause(&Clause::parse(text), step);
        self.validate();
    }

    #[cfg(test)]
    fn insert_str(&mut self, s: &str) -> TermId {
        let id = self.insert_term(&Term::parse(s));
        self.validate();
        id
    }

    #[cfg(test)]
    fn assert_eq(&self, t1: TermId, t2: TermId) {
        assert_eq!(self.get_group_id(t1), self.get_group_id(t2));
    }

    #[cfg(test)]
    fn set_eq(&mut self, t1: TermId, t2: TermId, pattern_id: StepId) {
        self.set_terms_equal(t1, t2, pattern_id, None);
        self.validate();
        self.assert_eq(t1, t2);
    }

    #[cfg(test)]
    fn assert_ne(&self, t1: TermId, t2: TermId) {
        assert_ne!(self.get_group_id(t1), self.get_group_id(t2));
    }

    #[cfg(test)]
    fn get_str(&self, s: &str) -> TermId {
        self.get_term_id(&Term::parse(s)).unwrap()
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn transferred_inequality_reduces_both_signs_at_the_destination() {
        for equality in ["c0 = c1", "c1 = c0"] {
            let mut g = TermGraph::with_clauses(&[
                "c0 = c4",
                "c0 = c2 or c5",
                "c0 != c2 or c6",
                "c1 != c2",
            ]);
            assert_eq!(g.clause_count(g.get_str("c0")), 2);
            g.insert_clause_str(equality, StepId(4));
            assert_eq!(g.evaluate_clause(&Clause::parse("c5")), Some(true));
            assert_eq!(g.evaluate_clause(&Clause::parse("c6")), None);
            assert_eq!(g.clause_count(g.get_str("c2")), 0);
            assert!(!g.has_contradiction());
            g.validate();
        }
    }
    #[test]
    fn five_ground_facts_isolate_transferred_disequality() {
        let facts = [
            "m4(c0,c1) = c1",
            "not m3(m4(c0,c1),c0)",
            "m1(c1,c0) or m1(c0,c1)",
            "m3(m4(c0,c1),c0) = m1(c0,m4(c0,c1))",
            "not m1(c0,c1)",
        ];
        let q = Clause::parse("m1(c1,c0)");
        for order in [[0, 1, 2, 3], [2, 1, 3, 0], [2, 3, 1, 0], [0, 2, 3, 1]] {
            let mut g = TermGraph::with_clauses(&order.map(|i| facts[i]));
            assert!(!g.has_contradiction());
            assert_eq!(g.evaluate_clause(&q), Some(true));
            g.insert_clause_str(facts[4], StepId(4));
            assert_eq!(g.evaluate_clause(&q), Some(true));
        }
        let g = TermGraph::with_clauses(&facts[..3]);
        assert_eq!(g.evaluate_clause(&q), None);
    }
    #[test]
    fn resolve_only_one_opposite_relation_after_a_merge() {
        let mut g = TermGraph::with_clauses(&["c0 = c1 or c2 != c3", "c4 != c1 or c2 != c3"]);
        let query = Clause::parse("c2 != c3");
        assert!(!g.check_clause(&query));
        g.insert_clause_str("c4 = c0", StepId(2));
        assert!(g.check_clause(&query));
        assert!(!g.has_contradiction());
        let other = TermGraph::with_clauses(&["c0 = c1 or c2 != c3", "c0 != c1 or c2 = c3"]);
        assert!(!other.check_clause(&query));
        assert!(!other.check_clause(&Clause::parse("c2 = c3")));
    }
    #[test]
    fn resolve_all_eight_rows_in_the_graph() {
        for reverse in [false, true] {
            let mut graph = TermGraph::new();
            for index in 0..8 {
                let bits = if reverse { 7 - index } else { index };
                let row = (0..3)
                    .map(|i| format!("{}g{i}", if bits & (1 << i) == 0 { "" } else { "not " }))
                    .collect::<Vec<_>>()
                    .join(" or ");
                assert!(!graph.has_contradiction());
                graph.insert_clause_str(&row, StepId(index));
            }
            assert!(graph.has_contradiction());
            assert!(graph.get_contradiction_trace().is_none());
        }
    }
    #[test]
    fn signed_units_use_live_representatives_and_the_actual_source() {
        for op in ["=", "!="] {
            let mut g = TermGraph::with_clauses(&["c0 = c1", "c2 = c3", "c4 != c5"]);
            let fact = format!("c4 = c5 or c1 {op} c3");
            g.insert_clause_str(&fact, StepId(42));
            assert_eq!(
                g.evaluate_clause(&Clause::parse(&format!("c0 {op} c2"))),
                Some(true)
            );
            let a = g.get_group_id(g.get_str("c0"));
            let b = g.get_group_id(g.get_str("c2"));
            if op == "!=" {
                assert_eq!(g.get_group_info(a).inequalities[&b].2, StepId(42));
            }
            assert_eq!(g.clauses.len(), 0);
            assert!(!g.has_contradiction());
        }
    }
    #[test]
    fn predicate_implications_close_only_with_both_endpoints() {
        let facts = [
            "not g3(g1) or g3(g0)",
            "not g3(g0) or g3(g2)",
            "g3(g1)",
            "not g3(g2)",
        ];
        for last in 0..facts.len() {
            let mut g = TermGraph::new();
            for (i, f) in facts.iter().enumerate() {
                if i != last {
                    g.insert_clause_str(f, StepId(i));
                }
            }
            assert!(!g.has_contradiction());
            g.insert_clause_str(facts[last], StepId(last));
            assert!(g.has_contradiction());
            assert!(!g.has_contradiction_trace());
        }
    }
    #[test]
    fn prefer_truth_for_the_boolean_group() {
        let mut g = TermGraph::with_clauses(&["c1"]);
        let a = g.get_str("c1");
        let group = g.get_group_id(a);
        assert!(g.get_term(g.representative(group)).is_true());
        g.insert_clause_str("not c3 or c4", StepId(2));
        assert!(!g.has_contradiction());
    }
    #[test]
    fn equivalent_clauses_share_the_first_origin() {
        let g = TermGraph::with_clauses(&["c0 = c1 or c2 != c3", "c2 != c3 or c4 = c1", "c0 = c4"]);
        assert_eq!(g.clauses.len(), 1);
        assert!(g.contains_disjunction(&Clause::parse("c1 = c4 or c3 != c2")));
        assert_eq!(g.origins.values().next(), Some(&StepId(0)));
    }
    #[test]
    fn normalize_revisits_both_endpoints_after_group_merges() {
        let mut graph = TermGraph::new();
        let [a, b, c] = ["c0", "c1", "c2"].map(|s| graph.insert_str(s));
        let [x, y, z] = [a, b, c].map(|t| graph.get_group_id(t));
        let resolve = |l| match ClauseId::new(l) {
            Normalization::Clause(c) => c,
            _ => panic!(),
        };
        let eq = LiteralId::new(x, y, true);
        let neq = LiteralId::new(y, x, false);
        let ac = LiteralId::new(x, z, true);
        let bc = LiteralId::new(z, y, true);
        let pair = resolve(vec![ac, bc]);
        assert_eq!(
            graph.normalize(pair.clone()),
            Normalization::Clause(pair.clone())
        );
        graph.set_eq(a, b, StepId(1));
        assert_eq!(graph.normalize(resolve(vec![eq])), Normalization::True);
        assert_eq!(graph.normalize(resolve(vec![neq])), Normalization::False);
        assert_eq!(
            graph.normalize(pair),
            ClauseId::new(vec![LiteralId::new(graph.get_group_id(a), z, true)])
        );
        assert_eq!(
            graph.normalize(resolve(vec![ac, LiteralId::new(z, y, false)])),
            Normalization::True
        );
    }
    #[test]
    fn resolve_saved_groups_and_compress_paths_without_changing_other_branches() {
        let mut g = TermGraph::new();
        let terms = ["c0", "c1", "c2", "c3", "c4"].map(|s| g.insert_str(s));
        let saved = terms.map(|t| g.get_group_id(t));
        for id in saved {
            assert_eq!(g.update_group_id(id), id);
        }
        g.set_eq(terms[0], terms[1], StepId(0));
        g.set_eq(terms[2], terms[3], StepId(1));
        let mut branch = g.clone();
        let former = branch.update_group_id(saved[3]);
        g.set_eq(terms[0], terms[2], StepId(2));
        let root = g.get_group_id(terms[0]);
        assert_ne!(former, root);
        assert!(matches!(g.groups[saved[3].get() as usize],GroupSlot::Remapped(id) if id==former));
        for id in &saved[..4] {
            assert_eq!(g.update_group_id(*id), root);
            if *id != root {
                assert!(matches!(g.groups[id.get() as usize],GroupSlot::Remapped(to) if to==root));
            }
        }
        assert_eq!(g.update_group_id(saved[4]), saved[4]);
        assert_eq!(branch.update_group_id(saved[3]), former);
        g.validate();
        branch.validate();
    }
    #[test]
    fn retired_groups_record_the_live_destination() {
        let mut graph = TermGraph::new();
        let a = graph.insert_str("c0");
        let b = graph.insert_str("c1");
        let before = [graph.get_group_id(a), graph.get_group_id(b)];
        graph.set_eq(a, b, StepId(0));
        let live = graph.get_group_id(a);
        let old = before.into_iter().find(|g| *g != live).unwrap();
        assert!(matches!(graph.groups[old.get() as usize],GroupSlot::Remapped(id) if id==live));
        assert_eq!(graph.get_group_id(b), live);
    }
    #[test]
    fn reducible_queries_keep_unknowns_and_drop_only_refuted_signs() {
        for fact in ["c3 = c4", "c3 != c4"] {
            let g = TermGraph::with_clauses(&["c0 or c1", fact, "c5 or c6"]);
            let rejected = if fact == "c3 = c4" {
                "c3 != c4"
            } else {
                "c3 = c4"
            };
            let q = |s: &str| Clause::parse(&format!("c0 or c1 or {s}"));
            assert!(g.contains_disjunction(&q(rejected)));
            assert!(!g.contains_disjunction(&q("c5")));
            assert!(!g.contains_disjunction(&q("c7")));
            assert!(!g.contains_disjunction(&Clause::parse(&format!("c0 or {rejected}"))));
            assert!(!g.contains_disjunction(&Clause::parse(&format!("not c0 or c1 or {rejected}"))));
        }
    }
    #[test]
    fn watch_only_live_endpoints_after_successive_reductions() {
        let mut g = TermGraph::with_clauses(&[
            "c0 = c1 or c1 = c2 or c2 = c3 or c3 = c4",
            "c0 = c5 or c2 = c4",
        ]);
        g.insert_clause_str("c0 != c1", StepId(2));
        assert_eq!(g.clause_count(g.get_str("c0")), 1);
        assert_eq!(g.clause_count(g.get_str("c1")), 1);
        g.insert_clause_str("c2 != c1", StepId(3));
        assert_eq!(g.clause_count(g.get_str("c1")), 0);
        assert_eq!(g.clause_count(g.get_str("c2")), 2);
        g.insert_clause_str("c1 = c5", StepId(4));
        // c0 != c5 now forces c2 = c4. The remaining alternatives
        // coincide, so the other disjunction also becomes a unit.
        assert!(g.check_clause(&Clause::parse("c2 = c3 or c3 = c4")));
        g.assert_eq(g.get_str("c2"), g.get_str("c4"));
        g.assert_eq(g.get_str("c2"), g.get_str("c3"));
        assert_eq!(g.clause_count(g.get_str("c2")), 0);
        assert!(!g.has_contradiction());
        g.validate();
    }
    #[test]
    fn eliminating_a_literal_survives_a_related_group_merge() {
        let graph = TermGraph::with_clauses(&[
            "m4(c4, c5) = c3",
            "c4 != c0",
            "m4(c4, c5) != c3 or m4(c4, m1(c5, c0)) = m1(c3, c0) or c4 = c0",
            "not m0(m1(c5, c0), c1)",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ]);
        graph.validate();
        assert!(!graph.has_contradiction());
        assert!(graph.check_clause(&Clause::parse(
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1"
        )));
    }
    #[test]
    fn a_shortened_clause_replays_in_either_insertion_order() {
        let denial = "not g0(c2,c3)";
        let premise = "not g1(c2,c3) or g0(c2,c3) or c3 = c2";
        let query = Clause::parse("not g1(c2,c3) or c3 = c2");
        for facts in [[denial, premise], [premise, denial]] {
            let g = TermGraph::with_clauses(&facts);
            assert!(g.check_clause(&query));
            assert!(!g.check_clause(&Clause::parse("not g1(c2,c3)")));
            assert!(!g.check_clause(&Clause::parse("c3 = c2")));
            let mut checker = crate::checker::Checker::new();
            for fact in facts {
                checker.insert_clause(&Clause::parse(fact));
            }
            checker.check_line(std::slice::from_ref(&query)).unwrap();
            assert!(checker.check_line(&[Clause::parse("g1(c2,c3)")]).is_err());
        }
    }
    #[test]
    fn disjunction_lookup_respects_congruence_sign_and_all_alternatives() {
        let graph = TermGraph::with_clauses(&["g0 = g1 or g2 != g3", "g4 = g0"]);
        let old_len = graph.terms.len();
        for (text, expected) in [
            ("g0 = g1 or g2 != g3", true),
            ("g3 != g2 or g1 = g4", true),
            ("g4 = g1", false),
            ("g4 = g1 or g2 = g3", false),
            ("g4 = g1 or g2 != g5", false),
            ("g4 = g1 or g0 = g1", false),
        ] {
            assert_eq!(graph.check_clause(&Clause::parse(text)), expected, "{text}");
        }
        assert_eq!(graph.terms.len(), old_len);
    }
    #[test]
    fn shortening_a_disjunction_removes_only_the_refuted_watch() {
        let g =
            TermGraph::with_clauses(&["not g0(c2,c3)", "not g1(c2,c3) or g0(c2,c3) or c3 = c2"]);
        assert_eq!(g.clause_count(g.get_str("g0(c2,c3)")), 0);
        for term in ["g1(c2,c3)", "c2", "c3"] {
            assert_eq!(g.clause_count(g.get_str(term)), 1, "{term}");
        }
        assert_eq!(g.origins.keys().next().unwrap().literals().len(), 2);
    }
    #[test]
    fn recheck_both_directions_when_an_inequality_moves() {
        for swap in [false, true] {
            for reversed in [false, true] {
                let mut g = TermGraph::new();
                let disjunction = if reversed {
                    "c1 = c2 or c4"
                } else {
                    "c2 = c1 or c4"
                };
                for (i, s) in [
                    disjunction,
                    "c3 != c2",
                    if swap { "c3 = c1" } else { "c1 = c3" },
                ]
                .iter()
                .enumerate()
                {
                    assert!(!g.check_clause(&Clause::parse("c4")));
                    g.insert_clause_str(s, StepId(i));
                }
                assert!(g.check_clause(&Clause::parse("c4")));
                assert!(!g.has_contradiction());
                assert!(g.clauses.len() == 0);
            }
        }
    }
    #[test]
    fn a_compound_equality_alone_triggers_opposing_units() {
        let mut g = TermGraph::new();
        for (i, s) in [
            "not g4(g6,g5(c1,g0))",
            "g4(g6,g6) or g3(g6,g6)",
            "not g3(g6,g6) or g4(g6,g6)",
            "g5(c1,g0) = g6",
        ]
        .iter()
        .enumerate()
        {
            g.insert_clause_str(s, StepId(i));
            assert_eq!(g.has_contradiction(), i == 3, "after {s}");
        }
    }
    #[test]
    fn entailment_distinguishes_an_unresolved_clause_from_a_closed_branch() {
        let mut graph = TermGraph::new();
        let clause = Clause::parse("c1 or c2");
        assert!(!graph.check_clause(&clause));
        graph.insert_clause_str("c3", StepId(0));
        graph.insert_clause_str("not c3", StepId(1));
        assert!(graph.check_clause(&clause));
        assert_eq!(graph.evaluate_clause(&clause), None);
    }
    #[test]
    fn opposing_alternatives_close_after_a_compound_merge() {
        let strs = [
            "c1 != g0",
            "not c2(g0)",
            "g4(g6, g5(c1, g0)) = c2(g0)",
            "not g4(g6, g5(c1, g0))",
            "g4(g6, g6) or g3(g6, g6)",
            "g4(g6, g6) != g3(g6, g6) or g3(g6, g6)",
            "not g3(g6, g6) or g4(g6, g6)",
            "g5(c1, g0) = g6",
            "not g4(g6, g6)",
        ];

        // The graph stops at a conflict. Check each polarity in a consistent
        // subset so the test does not depend on which unit propagates first.
        let query = Clause::parse("g3(g6, g6)");
        for expected in [Some(true), Some(false), None] {
            let mut g = TermGraph::new();
            for (i, s) in strs.iter().enumerate() {
                match (expected, i) {
                    (Some(true), 6) | (Some(false), 4 | 5) => continue,
                    _ => (),
                }
                g.insert_clause_str(s, StepId(i));
                if i < 7 {
                    assert!(!g.has_contradiction());
                } else if let Some(value) = expected {
                    assert!(!g.has_contradiction());
                    assert_eq!(g.evaluate_clause(&query), Some(value));
                } else {
                    assert!(g.has_contradiction());
                }
            }
        }
    }
    #[test]
    fn a_refuted_alternative_propagates_the_remaining_application() {
        for reverse in [false, true] {
            let mut g = TermGraph::new();
            let mut premises = ["g1(c1, c1) or g2(c1, c1)", "not g1(c1, c1)"];
            if reverse {
                premises.reverse();
            }
            for (i, s) in premises.into_iter().enumerate() {
                g.insert_clause_str(s, StepId(i));
            }
            assert_eq!(g.evaluate_clause(&Clause::parse("g2(c1, c1)")), Some(true));
            assert!(!g.has_contradiction());
        }
    }
    #[test]
    fn evaluate_an_unseen_congruent_application_without_interning_it() {
        for relation in ["=", "!="] {
            let g = TermGraph::with_clauses(&[
                &format!("g1(c1, g2(c2, c3)) {relation} c4"),
                "g2(c2, c3) = g2(c3, c2)",
            ]);
            let count = g.terms.len();
            let query = Clause::parse(&format!("g1(c1, g2(c3, c2)) {relation} c4"));
            assert_eq!(g.evaluate_clause(&query), Some(true));
            assert_eq!(
                g.evaluate_clause(&Clause::parse("g1(c1, g2(c3, c3)) = c4")),
                None
            );
            assert_eq!(g.terms.len(), count);
            g.validate();
        }
    }
    #[test]
    fn checking_a_rewritten_argument_preserves_the_relation() {
        use crate::checker::Checker;
        for (relation, opposite) in [("=", "!="), ("!=", "=")] {
            let mut checker = Checker::new();
            checker.insert_clause(&Clause::parse(&format!("g1(c1, g2(c2, c3)) {relation} c4")));
            checker.insert_clause(&Clause::parse("g2(c2, c3) = g2(c3, c2)"));
            let other = Clause::parse(&format!("g1(c1, g2(c3, c2)) {opposite} c4"));
            assert!(checker.check_line(&[other]).is_err());
            let wanted = Clause::parse(&format!("g1(c1, g2(c3, c2)) {relation} c4"));
            checker.check_line(&[wanted]).unwrap();
        }
    }
    #[test]
    fn two_hypotheses_close_an_implication_in_every_order() {
        let facts = ["c1(c0)", "c2(c0)", "not c1(c0) or not c2(c0) or c3(c0)"];
        for order in [
            [0, 1, 2],
            [1, 0, 2],
            [2, 0, 1],
            [2, 1, 0],
            [0, 2, 1],
            [1, 2, 0],
        ] {
            let mut g = TermGraph::new();
            let goal = Clause::parse("c3(c0)");
            for i in order {
                assert_eq!(g.evaluate_clause(&goal), None);
                g.insert_clause_str(facts[i], StepId(i));
            }
            assert_eq!(g.evaluate_clause(&goal), Some(true));
            assert!(g.pending.is_empty());
        }
    }
    #[test]
    fn path_reversal_preserves_pattern_endpoints() {
        let mut graph = TermGraph::new();
        let a = graph.insert_str("c3");
        let b = graph.insert_str("c1");
        graph.set_eq(a, b, StepId(7));
        for (start, end) in [(a, b), (b, a)] {
            let path = graph.get_path(start, end);
            let source = path[0].2.unwrap();
            assert_eq!((source.left, source.right), (a, b));
            assert_eq!(source.direction(start, end), Some(start == a));
            assert_eq!(source.direction(a, a), None);
            let usage = RewriteStep::from_edge(&graph, source, start, end).unwrap();
            assert_eq!(usage.forwards, start == a);
            assert_eq!(&usage.input_term, graph.get_term(start));
            assert_eq!(&usage.output_term, graph.get_term(end));
            let (left, right) = usage.into_pattern_terms();
            assert_eq!(&left, graph.get_term(a));
            assert_eq!(&right, graph.get_term(b));
        }
    }
    #[test]
    fn clause_evaluation_preserves_unknowns_without_interning() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c0 = c1", StepId(0));
        g.insert_clause_str("c1 != c2", StepId(1));
        let count = g.terms.len();
        for (text, expected) in [
            ("c2 = c0 or c3 = c4", None),
            ("c0 != c1 or c2 = c0", Some(false)),
            ("c3 = c4 or c2 != c0", Some(true)),
            ("c0 = c1", Some(true)),
        ] {
            assert_eq!(g.evaluate_clause(&Clause::parse(text)), expected);
        }
        assert_eq!(g.evaluate_clause(&Clause::impossible()), Some(false));
        assert_eq!(count, g.terms.len());
    }
    #[test]
    fn subterm_congruence_refutes_both_disequalities() {
        let mut g = TermGraph::with_clauses(&["c1(c2) != c1(c3) or c4(c2) != c4(c3)"]);
        assert!(!g.has_contradiction());
        g.insert_clause_str("c2 = c3", StepId(1));
        assert!(g.has_contradiction());
        assert!(g.get_contradiction_trace().is_none());
    }
    #[test]
    fn retiring_one_clause_preserves_shared_group_membership() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c1 = c2 or c1 = c3", StepId(0));
        g.insert_clause_str("c1 = c4 or c1 = c5", StepId(1));
        g.insert_clause_str("c1 = c2", StepId(2));
        assert_eq!(g.clause_count(g.get_str("c1")), 1);
        g.insert_clause_str("c2 != c4", StepId(3));
        g.assert_eq(g.get_str("c1"), g.get_str("c5"));
    }
    #[test]
    fn a_single_disequality_refutes_two_merged_alternatives() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c1 = c2 or c1 = c3", StepId(0));
        g.insert_clause_str("c2 = c4", StepId(1));
        g.insert_clause_str("c3 = c4", StepId(2));
        assert!(!g.has_contradiction());
        g.insert_clause_str("c1 != c4", StepId(3));
        assert!(g.has_contradiction());
        assert!(!g.has_contradiction_trace());
        assert_eq!(g.clause_count(g.get_str("c1")), 0);
    }
    #[test]
    fn unit_consequences_propagate_without_recursive_dispatch() {
        let mut g = TermGraph::new();
        for i in 0..256 {
            let c = Clause::parse(&format!("c0 != c{} or c0 = c{}", i + 1, i + 2));
            g.insert_clause(&c, StepId(i));
        }
        g.insert_clause_str("c0 = c1", StepId(256));
        g.assert_eq(g.get_str("c0"), g.get_str("c257"));
        assert!(!g.has_contradiction());
        assert!(g.clauses.len() == 0);
    }
    #[test]
    fn preexisting_facts_reduce_a_new_clause_immediately() {
        let g = TermGraph::with_clauses(&["c1 != c2", "c1 = c2 or c3 = c4"]);
        g.assert_eq(g.get_str("c3"), g.get_str("c4"));
        assert!(g.pending.is_empty());
    }
    #[test]
    fn coalescing_watched_endpoints_removes_the_retired_group() {
        for equation in ["c1 = c2", "c2 = c1"] {
            let mut g = TermGraph::new();
            g.insert_clause_str("c1 = c2 or c2 = c3", StepId(0));
            g.insert_clause_str(equation, StepId(1));
            assert_eq!(g.clause_count(g.get_str("c1")), 0);
            assert_eq!(g.clause_count(g.get_str("c3")), 0);
        }
    }
    #[test]
    fn partial_reduction_retires_watches_before_reusing_groups() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c1 = c2 or c3 != c4 or c5 != c6", StepId(0));
        g.insert_clause_str("c1 != c2", StepId(1));
        assert_eq!(g.clause_count(g.get_str("c1")), 0);
        g.insert_clause_str("c3 = c4", StepId(2));
        assert!(!g.has_contradiction());
        assert_eq!(g.clause_count(g.get_str("c5")), 0);
        assert!(g.clauses.len() == 0);
        g.insert_clause_str("c5 = c6", StepId(3));
        assert!(g.has_contradiction());
        assert!(!g.has_contradiction_trace());
    }
    #[test]
    fn singletons_keep_direct_evidence_and_empty_clauses_have_none() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c1 = c2", StepId(1));
        g.insert_clause_str("c1 != c2", StepId(2));
        assert_eq!(g.get_contradiction_trace().unwrap().inequality_id, 2);
        assert!(g.clauses.len() == 0);
        let mut empty = TermGraph::new();
        empty.insert_clause(&Clause::impossible(), StepId(0));
        assert!(empty.has_contradiction());
        assert!(!empty.has_contradiction_trace());
    }
    #[test]
    #[should_panic(expected = "missing clause origin")]
    fn a_missing_origin_is_detected() {
        let mut g = TermGraph::with_clauses(&["c1 = c2 or c3 = c4"]);
        g.origins.clear();
        g.insert_clause_str("c1 != c2", StepId(1));
    }
    #[test]
    fn validate_after_reducing_a_disjunction() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c1 = c2 or c3 = c4 or c1 != c5", StepId(0));
        g.set_terms_not_equal(g.get_str("c1"), g.get_str("c2"), StepId(1));
        g.validate();
        assert_eq!(g.clause_count(g.get_str("c2")), 0);
        assert_eq!(g.clause_count(g.get_str("c1")), 1);
    }
    #[test]
    fn record_an_unresolved_disjunction() {
        let mut g = TermGraph::new();
        g.insert_clause_str("c1 = c2 or c3 = c4", StepId(0));
        for term in ["c1", "c2", "c3", "c4"] {
            assert_eq!(g.clause_count(g.get_str(term)), 1);
        }
        assert!(!g.has_contradiction());
    }
    #[test]
    fn a_derived_unit_cannot_certify_a_rewrite_chain() {
        let mut g = TermGraph::new();
        g.insert_clause(&Clause::parse("c0 = c2 or c1 != c3"), StepId(0));
        g.set_eq(g.get_str("c1"), g.get_str("c3"), StepId(1));
        let a = g.get_str("c0");
        let b = g.get_str("c2");
        g.assert_eq(a, b);
        g.set_terms_not_equal(a, b, StepId(2));
        assert!(g.has_contradiction());
        assert!(!g.has_contradiction_trace());
        assert!(g.get_contradiction().is_none());
    }
    #[test]
    fn a_known_disequality_discharges_a_negative_literal() {
        let mut g = TermGraph::new();
        g.insert_clause(&Clause::parse("c0 = c2 or c1 != c3"), StepId(0));
        g.set_terms_not_equal(g.get_str("c1"), g.get_str("c3"), StepId(1));
        assert_eq!(g.clause_count(g.get_str("c0")), 0);
    }
    #[test]
    fn satisfaction_retires_the_other_watches_after_a_merge() {
        let mut g = TermGraph::new();
        g.insert_clause(&Clause::parse("c0 = c2 or c1 != c3"), StepId(0));
        g.set_eq(g.get_str("c0"), g.get_str("c2"), StepId(1));
        assert_eq!(g.clause_count(g.get_str("c3")), 0);
    }
    #[test]
    fn group_merges_preserve_one_watch_per_disjunction() {
        let mut g = TermGraph::new();
        g.insert_clause(&Clause::parse("c0 = c2 or c1 != c3"), StepId(0));
        let a = g.get_str("c0");
        let b = g.get_str("c1");
        g.set_eq(a, b, StepId(1));
        assert_eq!(g.clause_count(a), 1);
        assert_eq!(g.clause_count(b), 1);
        assert_eq!(*g.origins.values().next().unwrap(), StepId(0));
    }
    #[test]
    fn clause_records_preserve_term_identity_and_sign() {
        let mut g = TermGraph::new();
        let a = g.insert_str("c0");
        let b = g.insert_str("c1");
        let l = LiteralId::new(g.get_group_id(a), g.get_group_id(b), false);
        assert_eq!(l.groups().map(|id| g.representative(id)), [a, b]);
        assert!(!l.positive());
        assert_eq!(g.clause_count(a), 0);
        assert!(g.clauses.len() == 0);
    }
    use super::*;

    #[test]
    fn test_identifying_atomic_subterms() {
        let mut g = TermGraph::new();
        let id1 = g.insert_str("c1(c2, c3)");
        let id2 = g.insert_str("c1(c4, c3)");
        g.assert_ne(id1, id2);
        let c2id = g.get_str("c2");
        let c4id = g.get_str("c4");
        g.assert_ne(c2id, c4id);
        g.set_eq(c2id, c4id, StepId(0));
        g.assert_eq(id1, id2);
        assert_eq!(g.get_step_ids(id1, id2), vec![0]);
    }

    #[test]
    fn test_multilevel_cascade() {
        let mut g = TermGraph::new();
        let term1 = g.insert_str("c1(c2(c3, c4), c2(c4, c3))");
        let term2 = g.insert_str("c1(c5, c5)");
        g.assert_ne(term1, term2);
        let sub1 = g.insert_str("c2(c3, c3)");
        let sub2 = g.get_str("c5");
        g.assert_ne(sub1, sub2);
        g.set_eq(sub1, sub2, StepId(0));
        let c3 = g.get_str("c3");
        let c4 = g.get_str("c4");
        g.assert_ne(c3, c4);
        g.set_eq(c3, c4, StepId(1));
        g.assert_eq(term1, term2);
        assert_eq!(g.get_step_ids(term1, term2), vec![0, 1]);
    }

    #[test]
    fn test_identifying_heads() {
        let mut g = TermGraph::new();
        let id1 = g.insert_str("c1(c2, c3)");
        let id2 = g.insert_str("c4(c2, c3)");
        g.assert_ne(id1, id2);
        let c1 = g.get_str("c1");
        let c4 = g.get_str("c4");
        g.set_eq(c1, c4, StepId(0));
        g.assert_eq(id1, id2);
        assert_eq!(g.get_step_ids(id1, id2), vec![0]);
    }

    #[test]
    fn test_skipping_unneeded_steps() {
        let mut g = TermGraph::new();
        let c0 = g.insert_str("c0");
        let c1 = g.insert_str("c1");
        let c2 = g.insert_str("c2");
        let c3 = g.insert_str("c3");
        let c4 = g.insert_str("c4");
        let c5 = g.insert_str("c5");
        g.set_eq(c1, c2, StepId(0));
        g.set_eq(c4, c5, StepId(1));
        g.set_eq(c0, c1, StepId(2));
        g.set_eq(c3, c4, StepId(3));
        g.set_eq(c0, c3, StepId(4));
        g.show_graph();
        assert_eq!(g.get_step_ids(c0, c3), vec![4]);
    }

    #[test]
    fn test_finding_contradiction() {
        let mut g = TermGraph::new();
        let term1 = g.insert_str("c1(c2, c3)");
        let term2 = g.insert_str("c4(c5, c6)");
        g.set_terms_not_equal(term1, term2, StepId(0));
        assert!(!g.has_contradiction());
        let c1 = g.get_str("c1");
        let c4 = g.get_str("c4");
        g.set_eq(c1, c4, StepId(1));
        assert!(!g.has_contradiction());
        let c2 = g.get_str("c2");
        let c5 = g.get_str("c5");
        g.set_eq(c2, c5, StepId(2));
        assert!(!g.has_contradiction());
        let c3 = g.get_str("c3");
        let c6 = g.get_str("c6");
        g.set_eq(c3, c6, StepId(3));
        assert!(g.has_contradiction_trace());
        assert!(g.has_contradiction());
    }
}

#[test]
fn compatibility_constructor_preserves_graph_verdicts() {
    let mut quiet = TermGraph::new();
    let mut verbose = TermGraph::new_verbose();
    for graph in [&mut quiet, &mut verbose] {
        graph.insert_clause(&Clause::parse("c0 = c1"), StepId(0));
        graph.insert_clause(&Clause::parse("c1 = c2"), StepId(1));
        assert_eq!(graph.evaluate_clause(&Clause::parse("c0 = c2")), Some(true));
    }
}
