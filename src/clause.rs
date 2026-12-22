// Modified for Venticorn.
use crate::term::Term;
use std::cmp::Ordering;
use std::fmt;

use crate::atom::{Atom, AtomId};
use crate::literal::Literal;

/// A clause is a disjunction (an "or") of literals, universally quantified over some variables.
/// We include the types of the universal variables it is quantified over.
/// It cannot contain existential quantifiers.
#[derive(Debug, Eq, PartialEq, Hash, Clone)]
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
    /// Sorts literals.
    /// Removes any duplicate or impossible literals.
    /// An empty clause indicates an impossible clause.
    pub fn new(literals: Vec<Literal>) -> Clause {
        let mut literals = literals
            .into_iter()
            .filter(|x| !x.is_impossible())
            .collect::<Vec<_>>();
        literals.sort();
        literals.dedup();

        let mut clause = Clause { literals };
        clause.normalize_var_ids();
        clause
    }

    /// Number variables by first occurrence across both sides of every literal.
    /// Retain literal order and orientation after a caller has selected them.
    pub(crate) fn normalize_var_ids(&mut self) {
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

    pub fn has_any_variable(&self) -> bool {
        self.literals.iter().any(|x| x.has_any_variable())
    }

    pub fn has_skolem(&self) -> bool {
        self.literals.iter().any(|x| x.has_skolem())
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
        if self.has_skolem() {
            return false;
        }
        true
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
    if heads == Ordering::Equal {
        None
    } else {
        Some(heads)
    }
}

#[cfg(test)]
mod order_tests {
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
