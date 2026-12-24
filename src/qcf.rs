// Modified for Venticorn.
use crate::acorn_type::AcornType;
use crate::acorn_value::{AcornValue, BinaryOp};
use crate::literal::Literal;
use crate::normalizer::{NewConstantType, Normalizer};

/// A quantified formula over clauses: a tree of and/or/forall/exists whose leaves are clauses
/// (disjunctions of literals), with negations only at literals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QCF {
    /// Universal quantification over variables with their types
    ForAll(Vec<AcornType>, Box<QCF>),

    /// Existential quantification over variables with their types
    Exists(Vec<AcornType>, Box<QCF>),

    /// Conjunction of two formulas
    And(Box<QCF>, Box<QCF>),

    /// Disjunction of two formulas
    Or(Box<QCF>, Box<QCF>),

    /// Conjunctive Normal Form - a conjunction of clauses (leaf node)
    /// An empty list represents true. Delay clause normalization so that
    /// variables keep their binder positions across sibling leaves.
    /// Each inner Vec<Literal> is a disjunction, like a Clause that is not normalized.
    CNF(Vec<Vec<Literal>>),

    /// False literal (leaf node)
    False,
}

impl QCF {
    /// Build a formula from a lowered expression in negation normal form.
    /// All named constants must already be registered in the normalizer.
    pub fn from_value(value: &AcornValue, n: &mut Normalizer) -> Result<Self, String> {
        Ok(match value {
            AcornValue::ForAll(t, v) => Self::forall(t.clone(), Self::from_value(v, n)?),
            AcornValue::Exists(t, v) => Self::exists(t.clone(), Self::from_value(v, n)?),
            AcornValue::Binary(BinaryOp::And, l, r) => {
                Self::and(Self::from_value(l, n)?, Self::from_value(r, n)?)
            }
            AcornValue::Binary(BinaryOp::Or, l, r) => {
                Self::or(Self::from_value(l, n)?, Self::from_value(r, n)?)
            }
            AcornValue::Bool(true) => Self::cnf(vec![]),
            AcornValue::Bool(false) => Self::False,
            _ => {
                let literal = n.literal_from_value(value, NewConstantType::Disallowed)?;
                if literal.is_tautology() {
                    Self::cnf(vec![])
                } else if literal.is_impossible() {
                    Self::False
                } else {
                    Self::cnf(vec![vec![literal]])
                }
            }
        })
    }

    /// Create a new universal quantification
    pub fn forall(types: Vec<AcornType>, body: QCF) -> Self {
        QCF::ForAll(types, Box::new(body))
    }

    /// Create a new existential quantification
    pub fn exists(types: Vec<AcornType>, body: QCF) -> Self {
        QCF::Exists(types, Box::new(body))
    }

    /// Create a conjunction of two formulas
    pub fn and(left: QCF, right: QCF) -> Self {
        QCF::And(Box::new(left), Box::new(right))
    }

    /// Create a disjunction of two formulas
    pub fn or(left: QCF, right: QCF) -> Self {
        QCF::Or(Box::new(left), Box::new(right))
    }

    /// Create a CNF leaf node
    pub fn cnf(clauses: Vec<Vec<Literal>>) -> Self {
        QCF::CNF(clauses)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_literals_cannot_register_their_own_constants() {
        let c = AcornValue::constant(
            crate::module::ModuleId(2),
            "flag".into(),
            vec![],
            AcornType::Bool,
        );
        let value = AcornValue::and(
            AcornValue::Bool(true),
            AcornValue::forall(vec![AcornType::Bool], c),
        );
        let mut n = Normalizer::new();
        assert!(QCF::from_value(&value, &mut n).is_err());
        assert!(n
            .add_constants(&value, NewConstantType::Disallowed)
            .is_err());
        n.add_constants(&value, NewConstantType::Local).unwrap();
        let first = QCF::from_value(&value, &mut n).unwrap();
        assert_eq!(first, QCF::from_value(&value, &mut n).unwrap());
    }

    #[test]
    fn boolean_leaves_preserve_truth() {
        let mut n = Normalizer::new();
        for b in [true, false] {
            let leaf = QCF::from_value(&AcornValue::Bool(b), &mut n).unwrap();
            assert_eq!(leaf, if b { QCF::cnf(vec![]) } else { QCF::False });
        }
    }

    #[test]
    fn truth_falsehood_and_bound_leaves_remain_distinct() {
        let truth = QCF::cnf(vec![]);
        let falsehood = QCF::False;
        assert_ne!(truth, falsehood);
        let leaf = QCF::cnf(vec![vec![Literal::parse("x1")]]);
        let types = vec![AcornType::Bool; 2];
        assert_ne!(
            QCF::forall(types.clone(), leaf.clone()),
            QCF::exists(types, leaf)
        );
    }
}
