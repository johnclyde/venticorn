// Modified for Venticorn.
use crate::clause::Clause;
use crate::literal::Literal;
use crate::pattern_tree::PatternTree;
use crate::term::Term;
use std::cmp::Ordering;

/// An index of whole clauses, with one substitution shared by all literals.
pub struct ClauseSet {
    tree: PatternTree<usize>,
}
impl Default for ClauseSet {
    fn default() -> Self {
        Self::new()
    }
}
impl ClauseSet {
    pub fn new() -> Self {
        Self {
            tree: PatternTree::new(),
        }
    }
    /// Index every orientation that a specialization could require.
    /// The caller supplies literal order.
    pub fn insert(&mut self, mut clause: Clause, id: usize) {
        orientations(&mut clause, 0, &mut |form| {
            self.tree.insert_clause(form.clone(), id)
        });
    }
    /// Look up a ground instance. A variable query has no canonical direction.
    pub fn find_generalization(&self, mut clause: Clause) -> Option<usize> {
        if clause.has_any_variable() {
            return None;
        }
        for literal in &mut clause.literals {
            if direction(literal)? == Ordering::Less {
                literal.flip();
            }
        }
        self.tree.find_clause(&clause).copied()
    }
}

fn direction(l: &Literal) -> Option<Ordering> {
    sub_invariant_term_cmp(&l.left, false, &l.right, false)
}

fn orientations(clause: &mut Clause, i: usize, visit: &mut impl FnMut(&Clause)) {
    if i == clause.len() {
        visit(clause);
        return;
    }
    let cmp = direction(&clause.literals[i]);
    if cmp != Some(Ordering::Less) {
        orientations(clause, i + 1, visit);
    }
    if cmp.is_none() || cmp == Some(Ordering::Less) {
        clause.literals[i].flip();
        orientations(clause, i + 1, visit);
        clause.literals[i].flip();
    }
}
/// Order signed terms only when specialization cannot change the decision.
/// A bare variable can acquire a compound head of a different type.
pub fn sub_invariant_term_cmp(
    left: &Term,
    left_neg: bool,
    right: &Term,
    right_neg: bool,
) -> Option<Ordering> {
    let fixed = left
        .term_type
        .cmp(&right.term_type)
        .then(left_neg.cmp(&right_neg));
    if fixed != Ordering::Equal {
        return Some(fixed);
    }
    if left == right {
        return Some(Ordering::Equal);
    }
    if left.head.is_variable() || right.head.is_variable() {
        return None;
    }
    let heads = left
        .head_type
        .cmp(&right.head_type)
        .then(left.head.cmp(&right.head))
        .then(left.args.len().cmp(&right.args.len()));
    if heads != Ordering::Equal {
        return Some(heads);
    }
    for (a, b) in left.args.iter().zip(&right.args) {
        match sub_invariant_term_cmp(a, false, b, false)? {
            Ordering::Equal => (),
            order => return Some(order),
        }
    }
    Some(Ordering::Equal)
}

#[cfg(test)]
mod order_tests {
    #[test]
    fn directions_are_selected_after_substitution() {
        let mut set = ClauseSet::new();
        set.insert(Clause::parse("c2 = x8"), 4);
        for query in ["c1 = c2", "c3 = c2", "c2 = c3(c5)"] {
            assert_eq!(set.find_generalization(Clause::parse(query)), Some(4));
        }
        assert_eq!(set.find_generalization(Clause::parse("x0 = c2")), None);
    }

    use super::*;
    #[test]
    fn a_bare_variable_can_acquire_a_new_head_type() {
        let x = Term::parse("x7");
        let mut f = Term::parse("c1(c0)");
        f.head_type = 4;
        assert_eq!(sub_invariant_term_cmp(&x, false, &f, false), None);
        assert_eq!(
            sub_invariant_term_cmp(&x, true, &f, false),
            Some(Ordering::Greater)
        );
        assert_eq!(
            sub_invariant_term_cmp(&x, false, &x, false),
            Some(Ordering::Equal)
        );
        assert_eq!(
            sub_invariant_term_cmp(&Term::parse("c2"), false, &Term::parse("c1"), false),
            Some(Ordering::Greater)
        );
    }
}
