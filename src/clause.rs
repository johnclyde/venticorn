// Modified for Venticorn.
use std::fmt;

use crate::atom::{Atom, AtomId};
use crate::literal::Literal;

/// A clause is a disjunction (an "or") of literals, universally quantified over some variables.
/// We include the types of the universal variables it is quantified over.
/// It cannot contain existential quantifiers.
#[derive(Debug, Eq, PartialEq, Hash, Clone, serde::Serialize, serde::Deserialize)]
pub struct Clause {
    pub literals: Vec<Literal>,
}

impl fmt::Display for Clause {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.literals.is_empty() {
            return write!(f, "<empty>");
        }
        for (i, literal) in self.literals.iter().enumerate() {
            if i > 0 {
                write!(f, " or ")?;
            }
            write!(f, "{}", literal)?;
        }
        Ok(())
    }
}

impl Clause {
    /// Replace one Boolean comparison by one of its two consequences. Keep
    /// the original variable IDs and order until the inference trace is built.
    pub(crate) fn boolean_reduction(
        &self,
        index: usize,
        left_positive: bool,
    ) -> Option<Vec<Literal>> {
        let pivot = self.literals.get(index)?;
        if pivot.left.term_type != crate::term::BOOL
            || pivot.right.term_type != crate::term::BOOL
            || pivot.left.is_true()
            || pivot.right.is_true()
            || pivot.left == pivot.right
        {
            return None;
        }
        let mut out = Vec::with_capacity(self.len() + 1);
        out.extend_from_slice(&self.literals[..index]);
        out.push(Literal::new(
            left_positive,
            pivot.left.clone(),
            crate::term::Term::new_true(),
        ));
        out.push(Literal::new(
            left_positive ^ pivot.positive,
            pivot.right.clone(),
            crate::term::Term::new_true(),
        ));
        out.extend_from_slice(&self.literals[index + 1..]);
        Some(out)
    }

    pub(crate) fn visit_boolean_reductions(&self, mut emit: impl FnMut(usize, bool, Vec<Literal>)) {
        for i in 0..self.len() {
            for positive in [true, false] {
                if let Some(row) = self.boolean_reduction(i, positive) {
                    emit(i, positive, row);
                } else {
                    break;
                }
            }
        }
    }

    /// Strip a shared suffix of independent universal inputs from a
    /// positive unit. At least one head must supply the residual type.
    pub(crate) fn extensionality(&self) -> Option<Literal> {
        use crate::term::Term;
        let [unit] = self.literals.as_slice() else {
            return None;
        };
        let (a, b) = (&unit.left, &unit.right);
        if !unit.positive
            || a.head == b.head
            || a.head.is_variable()
            || b.head.is_variable()
            || a.term_type != b.term_type
        {
            return None;
        }
        let (long, short) = if a.args.len() >= b.args.len() {
            (a, b)
        } else {
            (b, a)
        };
        let (fixed, inputs) = long.args.split_at(long.args.len() - short.args.len());
        if inputs.is_empty()
            || inputs != short.args
            || (fixed.is_empty() && long.head_type != short.head_type)
            || fixed.iter().any(Term::has_any_variable)
        {
            return None;
        }
        for (index, arg) in inputs.iter().enumerate() {
            if usize::from(arg.atomic_variable()?) != index {
                return None;
            }
        }
        // The shorter side is applied to exactly the bound inputs.
        let ty = short.head_type;
        Some(Literal::equals(
            Term::new(ty, long.head_type, long.head, fixed.to_vec()),
            Term::atom(ty, short.head),
        ))
    }

    /// The injectivity rule uses the contrapositive of congruence. It
    /// assumes no function is injective. A disequality of applications
    /// forces the only differing argument
    /// to differ as well. Retain the location and orientation for traces.
    pub(crate) fn visit_injectivities(
        &self,
        mut emit: impl FnMut(usize, usize, Vec<Literal>, bool),
    ) {
        for (i, target) in self.literals.iter().enumerate() {
            // Check if we can eliminate the functions from the ith literal.
            if target.positive {
                continue;
            }
            if target.left.head != target.right.head
                || target.left.head_type != target.right.head_type
            {
                continue;
            }
            if target.left.num_args() != target.right.num_args() {
                continue;
            }

            // We can do injectivity inference when precisely one of the arguments is different.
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
                let mut literals = self.literals.clone();
                let (literal, flipped) = Literal::new_with_flip(
                    false,
                    target.left.args[j].clone(),
                    target.right.args[j].clone(),
                );
                literals[i] = literal;
                emit(i, j, literals, flipped);
            }
        }
    }

    pub fn injectivities(&self) -> Vec<Clause> {
        let mut results = vec![];
        self.visit_injectivities(|_, _, literals, _| {
            let clause = Clause::new(literals);
            if !clause.is_tautology() {
                results.push(clause);
            }
        });
        results
    }

    /// Factor the leading equality against a later equality in either direction.
    /// Positions refer to the unreduced pair and the remaining literals.
    pub(crate) fn visit_equality_factorings(
        &self,
        mut emit: impl FnMut(usize, bool, bool, Vec<Literal>, Vec<LiteralTrace>),
    ) {
        use crate::unifier::{Scope, Unifier};
        let Some(st_literal) = self.literals.first() else {
            return;
        };
        if !st_literal.positive {
            return;
        }
        for (first_forwards, s, t) in st_literal.both_term_pairs() {
            for i in 1..self.literals.len() {
                let uv_literal = &self.literals[i];
                if !uv_literal.positive {
                    continue;
                }

                for (second_forwards, u, v) in uv_literal.both_term_pairs() {
                    // The variables are all in the same scope, which we will call "left".
                    let mut unifier = Unifier::new();
                    if !unifier.unify(Scope::LEFT, s, Scope::LEFT, u) {
                        continue;
                    }
                    let mut literals = Vec::with_capacity(self.len());
                    let mut positions = Vec::with_capacity(self.len());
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
                    for (j, lit) in self.literals.iter().enumerate().skip(1) {
                        if j != i {
                            push(unifier.apply_with_direction(Scope::LEFT, lit));
                        }
                    }
                    emit(i, first_forwards, second_forwards, literals, positions);
                }
            }
        }
    }

    /// Return just the normalized, non-tautological consequences for checking.
    pub fn equality_factorings(&self) -> Vec<Clause> {
        let mut results = Vec::new();
        self.visit_equality_factorings(|_, _, _, literals, _| {
            let clause = Clause::new(literals);
            if !clause.is_tautology() && !results.contains(&clause) {
                results.push(clause);
            }
        });
        results
    }

    /// Resolve one negative equality at a time, preserving the position
    /// and orientation of each surviving literal before normalization.
    pub(crate) fn visit_equality_resolutions(
        &self,
        mut emit: impl FnMut(usize, Vec<Literal>, Vec<LiteralTrace>),
    ) {
        use crate::unifier::{Scope, Unifier};
        for i in 0..self.literals.len() {
            // See if we can eliminate the ith literal.
            let literal = &self.literals[i];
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
            let mut literals = Vec::with_capacity(self.len() - 1);
            let mut positions = Vec::with_capacity(self.len());
            for (j, lit) in self.literals.iter().enumerate() {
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

            emit(i, literals, positions);
        }
    }

    pub fn equality_resolutions(&self) -> Vec<Clause> {
        let mut output = vec![];
        self.visit_equality_resolutions(|_, literals, _| {
            let clause = Clause::new(literals);
            if !clause.is_tautology() {
                output.push(clause);
            }
        });
        output
    }

    /// Preserve the variable slots shared across a group of clauses.
    /// Only a stand-alone clause can safely renumber its own variables.
    pub fn new_without_normalizing_ids(literals: Vec<Literal>) -> Self {
        let mut clause = Self { literals };
        clause.clean_literals();
        clause
    }

    pub fn iter_atoms(&self) -> impl Iterator<Item = &Atom> {
        self.literals.iter().flat_map(Literal::iter_atoms)
    }

    /// Check a normalized clause, not an intermediate proof row.
    pub fn validate(&self) {
        for literal in &self.literals {
            assert!(
                literal.is_normalized(),
                "reversed literal {literal} in clause {self}"
            );
            literal.validate_type();
            assert!(
                !literal.is_impossible() && !literal.is_tautology(),
                "redundant literal in {self}"
            );
        }
        let mut next = 0usize;
        for atom in self.iter_atoms() {
            if let Atom::Variable(id) = atom {
                let id = usize::from(*id);
                assert!(id <= next, "skipped variable in {self}");
                if id == next {
                    next += 1;
                }
            }
        }
        assert!(
            self.literals.windows(2).all(|p| p[0] < p[1]),
            "unsorted clause {self}"
        );
    }

    fn clean_literals(&mut self) {
        self.literals.retain(|l| !l.is_impossible());
        self.literals.sort();
        self.literals.dedup();
    }

    /// Canonicalize a standalone clause after traces have consumed the raw positions.
    pub fn normalize(&mut self) {
        self.clean_literals();
        self.finish_normalization(None);
    }

    pub fn new(literals: Vec<Literal>) -> Clause {
        let mut clause = Self { literals };
        clause.normalize();
        clause
    }

    /// Normalize the output and return the corresponding original positions.
    pub fn new_with_trace(
        literals: Vec<Literal>,
        trace: Vec<LiteralTrace>,
    ) -> (Self, Vec<LiteralTrace>) {
        let mut positions = ClauseTrace::new(trace);
        let clause = Self::apply_trace(literals, &mut positions);
        (clause, positions.into_inner())
    }

    /// Advance a trace through simplification if the inference supplied one.
    pub fn new_composing_traces(
        literals: Vec<Literal>,
        trace: Option<Vec<LiteralTrace>>,
        updates: &[LiteralTrace],
    ) -> (Self, Option<Vec<LiteralTrace>>) {
        let Some(mut trace) = trace else {
            return (Self::new(literals), None);
        };
        ClauseTrace::compose_entries(&mut trace, updates);
        let (clause, trace) = Self::new_with_trace(literals, trace);
        (clause, Some(trace))
    }

    /// Normalize the output of a reduction and advance the caller's original
    /// positions through sorting, deduplication and orientation changes.
    pub fn apply_trace(literals: Vec<Literal>, trace: &mut ClauseTrace) -> Self {
        let (clause, normalized) = Self::normalize_with_trace(literals);
        trace.compose(&normalized);
        clause
    }

    /// Forward the surviving positions through another normalization.
    pub fn update_trace(literals: Vec<Literal>, trace: &mut [LiteralTrace]) -> Clause {
        let (clause, normalized) = Self::normalize_with_trace(literals);
        ClauseTrace::compose_entries(trace, &normalized);
        clause
    }

    /// Preserve input positions through sorting, duplicate removal, and
    /// variable renumbering. The input literals already have their directions.
    pub fn with_trace(literals: Vec<Literal>) -> (Clause, Vec<LiteralTrace>) {
        let (clause, trace) = Self::normalize_with_trace(literals);
        (clause, trace.into_inner())
    }

    pub fn normalize_with_trace(literals: Vec<Literal>) -> (Self, ClauseTrace) {
        let mut trace = vec![LiteralTrace::Impossible; literals.len()];

        // Pair each literal with its initial index.
        let mut indexed_literals: Vec<(Literal, usize)> = literals
            .into_iter()
            .enumerate()
            .filter_map(|(i, lit)| {
                if lit.is_impossible() {
                    None
                } else {
                    Some((lit, i))
                }
            })
            .collect();
        indexed_literals.sort_unstable();

        let mut output_literals = Vec::with_capacity(indexed_literals.len());
        for (literal, input_index) in indexed_literals {
            if !output_literals.is_empty() {
                let last_index = output_literals.len() - 1;
                if literal == output_literals[last_index] {
                    // This literal is a duplicate, but it is in the output.
                    trace[input_index] = LiteralTrace::Output {
                        index: last_index,
                        flipped: false,
                    };
                    continue;
                }
            }
            let output_index = output_literals.len();
            output_literals.push(literal);
            trace[input_index] = LiteralTrace::Output {
                index: output_index,
                flipped: false,
            };
        }
        let mut c = Clause {
            literals: output_literals,
        };
        c.finish_normalization(Some(&mut trace));
        (c, ClauseTrace::new(trace))
    }

    /// Renaming can reverse an equality or change the order of two
    /// otherwise identical shapes. Only a changed order needs another pass.
    /// Each pass decreases the lexicographic sequence of literals: first-use
    /// numbering minimizes the variable names, then orientation and sorting
    /// choose the smaller representation from a finite set of permutations.
    fn finish_normalization(&mut self, mut trace: Option<&mut [LiteralTrace]>) {
        let mut ids = Vec::new();
        loop {
            ids.clear();
            let mut flips = Vec::new();
            for (i, lit) in self.literals.iter_mut().enumerate() {
                if lit.normalize_var_ids(&mut ids) && trace.is_some() {
                    flips.resize(i + 1, false);
                    flips[i] = true;
                }
            }
            if !flips.is_empty() {
                for entry in trace.as_deref_mut().unwrap() {
                    if let LiteralTrace::Output { index, flipped } = entry {
                        *flipped ^= flips.get(*index).copied().unwrap_or(false);
                    }
                }
            }
            if self.literals.windows(2).all(|p| p[0] <= p[1]) {
                break;
            }
            if let Some(entries) = trace.as_deref_mut() {
                let mut indexed: Vec<_> = self.literals.drain(..).enumerate().collect();
                indexed.sort_unstable_by(|a, b| a.1.cmp(&b.1));
                let mut positions = vec![0; indexed.len()];
                for (old, lit) in indexed {
                    positions[old] = self.literals.len();
                    self.literals.push(lit);
                }
                for entry in entries {
                    if let LiteralTrace::Output { index, .. } = entry {
                        *index = positions[*index];
                    }
                }
            } else {
                self.literals.sort_unstable();
            }
        }
    }

    /// Number variables by first occurrence and orient each literal.
    pub fn normalize_var_ids(&mut self) {
        let mut ids = Vec::new();
        for literal in &mut self.literals {
            literal.normalize_var_ids(&mut ids);
        }
    }

    /// Pattern keys have already chosen a direction for each equality.
    pub fn normalize_var_ids_no_flip(&mut self) {
        let mut var_ids = Vec::new();
        for literal in &mut self.literals {
            literal.left.normalize_var_ids(&mut var_ids);
            literal.right.normalize_var_ids(&mut var_ids);
        }
    }

    /// An unsatisfiable clause. Like a lone "false".
    pub fn impossible() -> Clause {
        Clause::new(vec![])
    }

    pub fn parse(s: &str) -> Clause {
        Clause::new(
            s.split(" or ")
                .map(|x| Literal::parse(x))
                .collect::<Vec<_>>(),
        )
    }

    /// Sort by the unsigned relations while carrying each original sign.
    /// Do not normalize again here. Equalities on the same terms with
    /// opposite signs must retain their two distinct positions.
    pub fn extract_polarity(&self) -> (Clause, Vec<bool>) {
        let mut pairs: Vec<_> = self
            .literals
            .iter()
            .map(Literal::extract_polarity)
            .collect();
        pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let (literals, signs) = pairs.into_iter().unzip();
        (Clause { literals }, signs)
    }
    pub fn num_quantifiers(&self) -> AtomId {
        let mut answer = 0;
        for literal in &self.literals {
            answer = answer.max(literal.num_quantifiers());
        }
        answer
    }

    pub fn is_tautology(&self) -> bool {
        // Find the index of the first positive literal
        if let Some(first_pos) = self.literals.iter().position(|x| x.positive) {
            // Check for (!p, p) pairs which cause a tautology
            for neg_literal in &self.literals[0..first_pos] {
                for pos_literal in &self.literals[first_pos..] {
                    if neg_literal.left == pos_literal.left
                        && neg_literal.right == pos_literal.right
                    {
                        return true;
                    }
                }
            }
        }

        self.literals.iter().any(|x| x.is_tautology())
    }

    pub fn is_impossible(&self) -> bool {
        self.literals.is_empty()
    }

    pub fn atom_count(&self) -> u32 {
        self.literals.iter().map(|x| x.atom_count()).sum()
    }

    pub fn len(&self) -> usize {
        self.literals.len()
    }

    /// Does a variable occur as the head of a nonempty application?
    pub fn has_any_applied_variable(&self) -> bool {
        self.literals.iter().any(Literal::has_any_applied_variable)
    }

    pub fn has_any_variable(&self) -> bool {
        self.literals.iter().any(|x| x.has_any_variable())
    }

    /// Witnesses in first-use order, including function heads and arguments.
    pub fn find_synthetics(&self) -> Vec<AtomId> {
        fn visit(term: &crate::term::Term, ids: &mut Vec<AtomId>) {
            if let Atom::Synthetic(id) = term.get_head() {
                if !ids.contains(id) {
                    ids.push(*id);
                }
            }
            for arg in term.iter_args() {
                visit(arg, ids);
            }
        }
        let mut ids = Vec::new();
        for lit in &self.literals {
            visit(&lit.left, &mut ids);
            visit(&lit.right, &mut ids);
        }
        ids
    }

    pub fn has_synthetic(&self) -> bool {
        self.literals.iter().any(|x| x.has_synthetic())
    }

    pub fn has_local_constant(&self) -> bool {
        self.literals.iter().any(|x| x.has_local_constant())
    }

    pub fn num_positive_literals(&self) -> usize {
        self.literals.iter().filter(|x| x.positive).count()
    }

    /// Whether this clause contains every literal of the other clause exactly.
    pub fn contains(&self, other: &Clause) -> bool {
        for literal in &other.literals {
            if !self.literals.iter().any(|x| x == literal) {
                return false;
            }
        }
        true
    }

    /// Whether any top level term has the given atom as its head.
    pub fn has_head(&self, atom: &Atom) -> bool {
        self.literals.iter().any(|x| x.has_head(atom))
    }

    /// Whether we are willing to turn this clause into a line of code in a proof.
    pub fn is_printable(&self) -> bool {
        if self.len() > 1 {
            return false;
        }
        if self.has_synthetic() {
            return false;
        }
        true
    }
}

/// The fate of one source literal under inference and normalization.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum LiteralTrace {
    Output { index: usize, flipped: bool },
    Eliminated { step: usize, flipped: bool },
    Impossible,
}

/// One entry for each input position, even when several inputs merge.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct ClauseTrace(Vec<LiteralTrace>);

impl ClauseTrace {
    pub fn new(entries: Vec<LiteralTrace>) -> Self {
        Self(entries)
    }
    pub fn identity(count: usize) -> Self {
        Self(
            (0..count)
                .map(|index| LiteralTrace::Output {
                    index,
                    flipped: false,
                })
                .collect(),
        )
    }
    pub fn as_slice(&self) -> &[LiteralTrace] {
        &self.0
    }
    pub fn into_inner(self) -> Vec<LiteralTrace> {
        self.0
    }
    /// Validate a normalization trace. Simplification traces may additionally
    /// remove literals using evidence and must be checked during replay.
    pub fn validate(&self, inputs: &[Literal], result: &Clause) {
        use crate::term::Term;
        use std::collections::HashMap;
        fn compare(
            a: &Term,
            b: &Term,
            vars: &mut HashMap<AtomId, AtomId>,
            reverse: &mut HashMap<AtomId, AtomId>,
        ) {
            assert_eq!(
                (a.term_type, a.head_type, a.args.len()),
                (b.term_type, b.head_type, b.args.len())
            );
            match (a.head, b.head) {
                (Atom::Variable(x), Atom::Variable(y)) => {
                    assert_eq!(*vars.entry(x).or_insert(y), y);
                    assert_eq!(*reverse.entry(y).or_insert(x), x);
                }
                _ => assert_eq!(a.head, b.head),
            }
            for (x, y) in a.args.iter().zip(&b.args) {
                compare(x, y, vars, reverse);
            }
        }
        assert_eq!(self.len(), inputs.len());
        let mut covered = vec![false; result.len()];
        let (mut vars, mut reverse) = (HashMap::new(), HashMap::new());
        for (entry, lit) in self.iter().zip(inputs) {
            match *entry {
                LiteralTrace::Output { index, flipped } => {
                    let target = &result.literals[index];
                    assert_eq!(lit.positive, target.positive);
                    let (left, right) = lit.oriented_terms(!flipped);
                    compare(left, &target.left, &mut vars, &mut reverse);
                    compare(right, &target.right, &mut vars, &mut reverse);
                    covered[index] = true;
                }
                LiteralTrace::Impossible => assert!(lit.is_impossible()),
                LiteralTrace::Eliminated { .. } => panic!("elimination requires proof evidence"),
            }
        }
        assert!(
            covered.into_iter().all(|b| b),
            "unaccounted output in {result}"
        );
    }

    pub(crate) fn advance(&mut self, changes: &[LiteralTrace]) {
        Self::compose_entries(&mut self.0, changes)
    }
    pub fn compose(&mut self, next: &Self) {
        self.advance(next.as_slice());
    }
}

impl std::ops::Deref for ClauseTrace {
    type Target = [LiteralTrace];
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

#[cfg(test)]
mod trace_tests {
    #[test]
    fn pattern_numbering_keeps_the_selected_direction() {
        let mut pattern = Clause {
            literals: vec![Literal::parse("not x0(x2)"), Literal::parse("x1 = x2")],
        };
        let mut ordinary = pattern.clone();
        pattern.normalize_var_ids_no_flip();
        ordinary.normalize_var_ids();
        assert_eq!(pattern.literals[0], ordinary.literals[0]);
        assert!(!pattern.literals[1].is_normalized());
        pattern.literals[1].flip();
        assert_eq!(pattern, ordinary);
    }

    #[test]
    fn every_duplicate_follows_reorientation_and_sorting() {
        let row = |s: &str| s.split(" or ").map(Literal::parse).collect::<Vec<_>>();
        let inputs = row("not x0(x2) or c0(x0,x1,x2) or x1 = x2 or x1 = x2");
        let (clause, trace) = Clause::normalize_with_trace(inputs.clone());
        assert_eq!(trace[2], trace[3]);
        assert!(matches!(
            trace[2],
            LiteralTrace::Output { flipped: true, .. }
        ));
        trace.validate(&inputs, &clause);
        assert_eq!(clause, Clause::new(inputs));
        assert_eq!(clause, Clause::new(clause.literals.clone()));

        let inputs = row("not c3(x2) or c1(x0) or c1(x2) or c1(x1)");
        let (clause, trace) = Clause::normalize_with_trace(inputs.clone());
        trace.validate(&inputs, &clause);
        assert_eq!(clause, Clause::new(inputs));
        assert_eq!(clause, Clause::new(clause.literals.clone()));
        assert_eq!(
            trace[2],
            LiteralTrace::Output {
                index: 1,
                flipped: false
            }
        );
    }

    #[test]
    fn earlier_literals_can_reverse_a_later_variable_equality() {
        let mut ids = Vec::new();
        let mut first = Literal::parse("not x0(x2)");
        let mut next = Literal::parse("c0(x0, x1, x2)");
        let mut last = Literal::parse("x1 = x2");
        assert!(!first.normalize_var_ids(&mut ids));
        assert!(!next.normalize_var_ids(&mut ids));
        assert!(last.normalize_var_ids(&mut ids));
        assert_eq!(last, Literal::parse("x1 = x2"));
        assert_eq!(ids, [0, 2, 1]);
    }

    #[test]
    fn normalization_traces_cover_every_output_and_preserve_sign() {
        let inputs = vec![
            Literal::parse("c1 = c2"),
            Literal::parse("x0 != x0"),
            Literal::parse("c3 != c4"),
            Literal::parse("c1 = c2"),
        ];
        let (clause, trace) = Clause::normalize_with_trace(inputs.clone());
        assert_eq!(clause, Clause::new(inputs.clone()));
        clause.validate();
        trace.validate(&inputs, &clause);
        let mut wrong = clause.clone();
        wrong.literals[0].positive ^= true;
        assert!(std::panic::catch_unwind(|| trace.validate(&inputs, &wrong)).is_err());
        wrong = clause;
        wrong.literals.push(Literal::parse("c5 = c6"));
        assert!(std::panic::catch_unwind(|| trace.validate(&inputs, &wrong)).is_err());
    }

    #[test]
    fn atom_order_includes_nested_heads_and_both_sides() {
        let clause = Clause::parse("c1(x4,c2(x3)) = x3");
        let atoms: Vec<_> = clause.iter_atoms().map(ToString::to_string).collect();
        assert_eq!(atoms, ["c1", "x0", "c2", "x1", "x1"]);
        clause.validate();
        let gap = Clause {
            literals: vec![Literal::parse("c1(x1) = x1")],
        };
        assert!(std::panic::catch_unwind(|| gap.validate()).is_err());
    }

    #[test]
    fn composing_traces_accumulates_each_reversal_once() {
        use LiteralTrace::*;
        let mut trace = ClauseTrace::new(vec![
            Output {
                index: 1,
                flipped: true,
            },
            Output {
                index: 0,
                flipped: true,
            },
            Impossible,
            Eliminated {
                step: 8,
                flipped: false,
            },
        ]);
        trace.compose(&ClauseTrace::new(vec![
            Eliminated {
                step: 1,
                flipped: false,
            },
            Output {
                index: 0,
                flipped: true,
            },
        ]));
        assert_eq!(
            trace.as_slice(),
            &[
                Output {
                    index: 0,
                    flipped: false
                },
                Eliminated {
                    step: 1,
                    flipped: true
                },
                Impossible,
                Eliminated {
                    step: 8,
                    flipped: false
                }
            ]
        );
    }

    #[test]
    fn boolean_reduction_preserves_truth_and_bystanders() {
        use crate::term::{Term, BOOL};
        let var = |i| Term::atom(BOOL, Atom::Variable(i));
        let guard = Literal::positive(var(2));
        for equal in [true, false] {
            let pivot = Literal::new(equal, var(0), var(1));
            let c = Clause {
                literals: vec![guard.clone(), pivot.clone(), guard.clone()],
            };
            let rows = [
                c.boolean_reduction(1, true).unwrap(),
                c.boolean_reduction(1, false).unwrap(),
            ];
            for row in &rows {
                assert_eq!(row.len(), 4);
                assert_eq!(row[0], guard);
                assert_eq!(row[3], guard);
                assert!(row[1].right.is_true() && row[2].right.is_true());
                assert_eq!(row[1].left, pivot.left);
                assert_eq!(row[2].left, pivot.right);
            }
            for a in [false, true] {
                for b in [false, true] {
                    for g in [false, true] {
                        let actual = rows
                            .iter()
                            .all(|row| g || row[1].positive == a || row[2].positive == b);
                        assert_eq!(actual, g || ((a == b) == equal));
                    }
                }
            }
            assert!(c.boolean_reduction(0, false).is_none());
            assert!(c.boolean_reduction(3, false).is_none());
        }
        assert!(Clause::parse("c0 = c1")
            .boolean_reduction(0, true)
            .is_none());
    }
    #[test]
    fn ordinary_clauses_compact_variables_after_cleaning() {
        let input = ["c1(x3)", "c1(x3)", "x3 != x3"]
            .map(Literal::parse)
            .to_vec();
        let raw = Clause::new_without_normalizing_ids(input.clone());
        assert_eq!(raw.literals, [Literal::parse("c1(x3)")]);
        assert_eq!(Clause::new(input), Clause::parse("c1(x0)"));
    }

    #[test]
    fn factoring_specializes_other_literals_in_the_same_scope() {
        let original = Clause::parse("c3(x0) = c1 or c3(c2) = c0 or c4(x0)");
        let consequences = original.equality_factorings();
        assert!(consequences
            .iter()
            .any(|c| c.literals.contains(&Literal::parse("c4(c2)")) && !c.has_any_variable()));
        assert!(Clause::parse("c2 = c1 or c2 != c0")
            .equality_factorings()
            .is_empty());
    }

    #[test]
    fn resolution_shares_a_substitution_across_surviving_literals() {
        let clause = Clause::parse("c0(x0) != c0(x1) or c1(x0) or c2(x1)");
        assert_eq!(
            clause.equality_resolutions(),
            [Clause::parse("c1(x0) or c2(x0)")]
        );
        assert!(Clause::parse("x0 != c1(x0) or c2(x0)")
            .equality_resolutions()
            .is_empty());
    }

    use super::*;
    #[test]
    fn a_single_position_retains_its_orientation_unless_impossible() {
        let (_, trace) = Clause::from_traced_literal(Literal::parse("c3 = c1"), true);
        assert_eq!(
            trace,
            [LiteralTrace::Output {
                index: 0,
                flipped: true
            }]
        );
        let (clause, trace) = Clause::from_traced_literal(Literal::parse("c1 != c1"), true);
        assert!(clause.is_impossible());
        assert_eq!(trace, [LiteralTrace::Impossible]);
    }

    #[test]
    fn traced_normalization_agrees_with_the_plain_constructor() {
        let inputs = vec![
            Literal::parse("c3(x7)"),
            Literal::parse("x1 != x1"),
            Literal::parse("c2(x8)"),
            Literal::parse("c3(x7)"),
        ];
        let plain = Clause::new(inputs.clone());
        let (traced, map) = Clause::with_trace(inputs);
        assert_eq!(plain, traced);
        assert_eq!(map[1], LiteralTrace::Impossible);
        assert_eq!(map[0], map[3]);
        assert_ne!(map[0], map[2]);
        assert_eq!(plain.len(), 2);
    }
}

impl ClauseTrace {
    pub(crate) fn compose_entries(trace: &mut [LiteralTrace], next: &[LiteralTrace]) {
        for entry in trace {
            let LiteralTrace::Output { index, flipped } = *entry else {
                continue;
            };
            *entry = next[index];
            if flipped {
                match entry {
                    LiteralTrace::Output { flipped, .. }
                    | LiteralTrace::Eliminated { flipped, .. } => *flipped = !*flipped,
                    LiteralTrace::Impossible => (),
                }
            }
        }
    }
}

impl LiteralTrace {
    pub fn step_id(&self) -> Option<usize> {
        match *self {
            Self::Eliminated { step, .. } => Some(step),
            _ => None,
        }
    }
}

impl Clause {
    /// Normalize a single inference result in its premise's orientation.
    pub fn from_traced_literal(literal: Literal, flipped: bool) -> (Self, Vec<LiteralTrace>) {
        Self::new_with_trace(
            vec![literal],
            vec![LiteralTrace::Output { index: 0, flipped }],
        )
    }

    /// Preserve shared variable positions across the entire witness group.
    /// Ordinary clause normalization would renumber each clause separately.
    pub fn with_variable_prefix(
        &self,
        prefix: &crate::atom::VariablePrefix,
    ) -> Result<Self, &'static str> {
        Ok(Self {
            literals: self
                .literals
                .iter()
                .map(|lit| lit.with_variable_prefix(prefix))
                .collect::<Result<_, _>>()?,
        })
    }
}

#[test]
fn variable_prefix_preserves_function_types_and_nested_sharing() {
    use crate::term::Term;
    let symbol = Atom::Synthetic(8);
    let prefix = crate::atom::VariablePrefix::new(&[Atom::Synthetic(9), symbol]).unwrap();
    let function = Term::new(3, 7, symbol, vec![Term::atom(2, Atom::Variable(0))]);
    let result = Term::new(
        3,
        7,
        Atom::Variable(1),
        vec![Term::atom(2, Atom::Variable(2))],
    );
    let literal = Literal::new(false, function.clone(), function);
    let clause = Clause {
        literals: vec![literal],
    };
    let rewritten = clause.with_variable_prefix(&prefix).unwrap();
    assert_eq!(
        rewritten.literals,
        vec![Literal::new(false, result.clone(), result)]
    );
    assert!(clause.has_synthetic());
    assert_eq!(clause.find_synthetics(), vec![8]);
    assert!(rewritten.find_synthetics().is_empty());
}

#[test]
fn typed_clauses_round_trip_through_json() {
    let mut clause = Clause::parse("g1(x0, s2) != c0 or g3(x0)");
    clause.literals[0].left.head_type = 7;
    let json = serde_json::to_string(&clause).unwrap();
    assert_eq!(serde_json::from_str::<Clause>(&json).unwrap(), clause);
    assert!(serde_json::from_str::<Clause>(r#"{"literals":[{}]}"#).is_err());
}

#[test]
fn in_place_normalization_matches_construction() {
    let mut clause = Clause {
        literals: vec![
            Literal::parse("c0(x4)"),
            Literal::parse("x4 != x4"),
            Literal::parse("c0(x4)"),
        ],
    };
    let expected = Clause::new(clause.literals.clone());
    clause.normalize();
    assert_eq!(clause, expected);
    assert_eq!(clause, Clause::parse("c0(x0)"));
    clause.normalize();
    assert_eq!(clause, expected);
}

#[test]
fn signed_relations_round_trip_after_sorting() {
    let original = Clause::parse("c0 or not c2 or c3 != c4");
    let (key, signs) = original.extract_polarity();
    assert!(key.literals.iter().all(|l| l.positive));
    let recovered = Clause::new(
        key.literals
            .into_iter()
            .zip(signs)
            .map(|(mut l, p)| {
                l.positive = p;
                l
            })
            .collect(),
    );
    assert_eq!(original, recovered);
    assert_eq!(
        Clause::parse("not c0 or c2 or c3 = c4")
            .extract_polarity()
            .0,
        original.extract_polarity().0
    );
}

#[test]
fn extensionality_requires_independent_inputs() {
    let yes = Clause::parse("c1(x0, x1) = c2(x0, x1)");
    assert_eq!(yes.extensionality(), Some(Literal::parse("c1 = c2")));
    for no in [
        "c1(x0) != c2(x0)",
        "c1(c0) = c2(c0)",
        "c1(x0, x0) = c2(x0, x0)",
        "c1(x0) = c2(x1)",
        "c1(x0) = c2(x0) or c3",
        "c1(x0(c0)) = c2(x0(c0))",
        "x0(x0) = c2(x0)",
        "c1(x0, x1) = c2(x1, x0)",
    ] {
        assert_eq!(Clause::parse(no).extensionality(), None, "{no}");
    }
}

#[test]
fn extensionality_requires_a_closed_prefix() {
    for no in [
        "c2(x0, x0) = c1(x0)",
        "c2(c3(x0), x0) = c1(x0)",
        "c2(c3(x1), x0) = c1(x0)",
        "c2(c3, x0) = c1(c4, x0)",
    ] {
        assert_eq!(Clause::parse(no).extensionality(), None, "{no}");
    }
    let mut clause = Clause::parse("c2(c3, x0) = c1(x0)");
    let got = clause.extensionality().unwrap();
    assert_eq!(got, Literal::parse("c2(c3) = c1"));
    let unit = &mut clause.literals[0];
    std::mem::swap(&mut unit.left, &mut unit.right);
    assert_eq!(clause.extensionality(), Some(got));
}
