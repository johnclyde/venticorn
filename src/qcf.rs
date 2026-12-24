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
    pub fn from_value(value: &AcornValue, n: &mut Normalizer) -> Result<Self, String> {
        Self::from_value_with_policy(value, n, NewConstantType::Disallowed)
    }

    fn from_value_with_policy(
        value: &AcornValue,
        n: &mut Normalizer,
        policy: NewConstantType,
    ) -> Result<Self, String> {
        let visit = |v: &AcornValue, n: &mut Normalizer| Self::from_value_with_policy(v, n, policy);
        Ok(match value {
            AcornValue::ForAll(t, v) => Self::forall(t.clone(), visit(v, n)?),
            AcornValue::Exists(t, v) => Self::exists(t.clone(), visit(v, n)?),
            AcornValue::Binary(BinaryOp::And, l, r) => Self::and(visit(l, n)?, visit(r, n)?),
            AcornValue::Binary(BinaryOp::Or, l, r) => Self::or(visit(l, n)?, visit(r, n)?),
            AcornValue::Bool(true) => Self::cnf(vec![]),
            AcornValue::Bool(false) => Self::False,
            _ => {
                let literal = n.literal_from_value(value, policy)?;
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
    #[test]
    fn substitution_preserves_nested_function_arguments() {
        let ty = AcornType::Bool;
        let predicate = AcornType::functional(vec![ty.clone()], ty.clone());
        let application = AcornValue::apply(
            AcornValue::Variable(1, predicate.clone()),
            vec![AcornValue::Variable(2, ty.clone())],
        );
        let value = AcornValue::forall(
            vec![ty.clone()],
            AcornValue::exists(
                vec![predicate.clone()],
                AcornValue::forall(vec![ty.clone()], application),
            ),
        );
        let mut n = Normalizer::new();
        let q = QCF::from_value(&value, &mut n)
            .unwrap()
            .skolemize(&mut n)
            .unwrap();
        let clauses = q.into_clauses().unwrap();
        let head = &clauses[0].literals[0].left;
        assert_eq!(head.head, crate::atom::Atom::Synthetic(0));
        assert_eq!(head.args.len(), 2);
        assert_eq!(head.args[0].atomic_variable(), Some(0));
        assert_eq!(head.args[1].atomic_variable(), Some(1));
        assert_eq!(
            n.get_synthetic_type(0),
            Some(&AcornType::functional(vec![ty], predicate))
        );
    }

    #[test]
    fn registration_policy_reaches_nested_literals() {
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
        let first = QCF::from_value_with_policy(&value, &mut n, NewConstantType::Local).unwrap();
        assert_eq!(first, QCF::from_value(&value, &mut n).unwrap());
    }

    #[test]
    fn compare_formula_and_value_clausification() {
        let var = |i| AcornValue::Variable(i, AcornType::Bool);
        let ty = vec![AcornType::Bool];
        let value = AcornValue::forall(
            ty.clone(),
            AcornValue::exists(ty, AcornValue::or(var(0).negate(), var(1))),
        );
        let direct = Normalizer::new().normalize_value(&value, false).unwrap();
        let mut n = Normalizer::new();
        let formula = QCF::from_value(&value, &mut n).unwrap();
        assert_eq!(
            formula.skolemize(&mut n).unwrap().into_clauses().unwrap(),
            direct
        );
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
    fn existential_uses_only_enclosing_universals() {
        use crate::atom::Atom;
        use crate::term::{Term, BOOL};
        let leaf = QCF::cnf(vec![vec![Literal::positive(Term::atom(
            BOOL,
            Atom::Variable(1),
        ))]]);
        let ty = vec![AcornType::Bool];
        let q = QCF::forall(
            ty.clone(),
            QCF::exists(ty.clone(), QCF::forall(ty.clone(), leaf)),
        );
        let mut n = crate::normalizer::Normalizer::new();
        let clauses = q.skolemize(&mut n).unwrap().into_clauses().unwrap();
        assert_eq!(
            n.get_synthetic_type(0),
            Some(&AcornType::functional(ty, AcornType::Bool))
        );
        assert_eq!(clauses[0].num_quantifiers(), 1);
        assert!(clauses[0].has_synthetic());
    }

    #[test]
    fn clausification_separates_sibling_binders() {
        let leaf = QCF::cnf(vec![vec![Literal::parse("x0")]]);
        let side = QCF::forall(vec![AcornType::Bool], leaf.clone());
        assert!(leaf.clone().into_clauses().is_err());
        assert!(QCF::exists(vec![AcornType::Bool], leaf)
            .into_clauses()
            .is_err());
        let clauses = QCF::or(side.clone(), side.clone()).into_clauses().unwrap();
        assert_eq!(clauses, vec![crate::clause::Clause::parse("x0 or x1")]);
        assert!(QCF::or(side.clone(), QCF::cnf(vec![]))
            .into_clauses()
            .unwrap()
            .is_empty());
        assert_eq!(
            QCF::and(side, QCF::False).into_clauses().unwrap(),
            vec![crate::clause::Clause::impossible()]
        );
    }

    use super::*;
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

// This alternative conversion is exercised only against the production normalizer.
#[cfg(test)]
mod conversion {
    use super::*;
    use crate::atom::{Atom, AtomId};
    use crate::clause::Clause;
    use crate::term::Term;

    fn remap(term: &mut Term, slots: &[AtomId]) -> Result<(), String> {
        if let Atom::Variable(i) = term.head {
            term.head = Atom::Variable(
                *slots
                    .get(usize::from(i))
                    .ok_or("unbound formula variable")?,
            );
        }
        for arg in &mut term.args {
            remap(arg, slots)?;
        }
        Ok(())
    }

    impl QCF {
        pub(super) fn into_clauses(self) -> Result<Vec<Clause>, String> {
            Ok(self
                .lists(&mut vec![], &mut 0)?
                .into_iter()
                .map(|row| {
                    if row.is_empty() {
                        Clause::impossible()
                    } else {
                        Clause::new(row)
                    }
                })
                .collect())
        }
        // Sibling branches share the outer scope, but allocate fresh inner slots.
        fn lists(
            self,
            slots: &mut Vec<AtomId>,
            next: &mut usize,
        ) -> Result<Vec<Vec<Literal>>, String> {
            Ok(match self {
                QCF::ForAll(types, body) => {
                    let base = slots.len();
                    for _ in types {
                        slots.push(
                            AtomId::try_from(*next).map_err(|_| "too many formula variables")?,
                        );
                        *next += 1;
                    }
                    let rows = body.lists(slots, next)?;
                    slots.truncate(base);
                    rows
                }
                QCF::Exists(..) => return Err("unresolved existential".into()),
                QCF::False => vec![vec![]],
                QCF::CNF(mut rows) => {
                    for lit in rows.iter_mut().flatten() {
                        remap(&mut lit.left, slots)?;
                        remap(&mut lit.right, slots)?;
                    }
                    rows
                }
                QCF::And(a, b) => {
                    let mut left = a.lists(slots, next)?;
                    left.extend(b.lists(slots, next)?);
                    if left.iter().any(Vec::is_empty) {
                        vec![vec![]]
                    } else {
                        left
                    }
                }
                QCF::Or(a, b) => {
                    let left = a.lists(slots, next)?;
                    let right = b.lists(slots, next)?;
                    let mut rows = vec![];
                    for l in &left {
                        for r in &right {
                            rows.push(l.iter().chain(r).cloned().collect());
                        }
                    }
                    rows
                }
            })
        }
    }
}

#[cfg(test)]
mod substitution {
    use super::*;
    use crate::atom::{Atom, AtomId};

    use crate::term::Term;
    // A slot points either to a surviving universal or to a fully scoped
    // witness. A replacement is already in the target context.
    fn bind(t: &mut Term, slots: &[Term]) -> Result<(), String> {
        for arg in &mut t.args {
            bind(arg, slots)?;
        }
        if let Atom::Variable(i) = t.head {
            let replacement = slots.get(usize::from(i)).ok_or("unknown binder")?;
            if t.head_type != replacement.term_type {
                return Err("binder type mismatch".into());
            }
            t.head = replacement.head;
            t.head_type = replacement.head_type;
            if !replacement.args.is_empty() {
                let mut args = replacement.args.clone();
                args.append(&mut t.args);
                t.args = args;
            }
        }
        Ok(())
    }

    impl QCF {
        pub(super) fn skolemize(self, n: &mut Normalizer) -> Result<Self, String> {
            self.resolve(n, &mut vec![], &mut vec![])
        }
        fn resolve(
            self,
            n: &mut Normalizer,
            stack: &mut Vec<AcornType>,
            slots: &mut Vec<Term>,
        ) -> Result<Self, String> {
            let outer = (stack.len(), slots.len());
            let result = match self {
                QCF::ForAll(types, body) => {
                    for ty in &types {
                        let id =
                            AtomId::try_from(stack.len()).map_err(|_| "too many quantifiers")?;
                        slots.push(n.term_from_value(
                            &crate::acorn_value::AcornValue::Variable(id, ty.clone()),
                            crate::normalizer::NewConstantType::Disallowed,
                        )?);
                        stack.push(ty.clone());
                    }
                    QCF::forall(types, body.resolve(n, stack, slots)?)
                }
                QCF::Exists(types, body) => {
                    for ty in types {
                        slots.push(n.formula_witness(stack, ty)?);
                    }
                    body.resolve(n, stack, slots)?
                }
                QCF::And(a, b) => {
                    QCF::and(a.resolve(n, stack, slots)?, b.resolve(n, stack, slots)?)
                }
                QCF::Or(a, b) => QCF::or(a.resolve(n, stack, slots)?, b.resolve(n, stack, slots)?),
                QCF::CNF(mut lists) => {
                    for lit in lists.iter_mut().flatten() {
                        bind(&mut lit.left, slots)?;
                        bind(&mut lit.right, slots)?;
                    }
                    QCF::cnf(lists)
                }
                QCF::False => QCF::False,
            };
            stack.truncate(outer.0);
            slots.truncate(outer.1);
            Ok(result)
        }
    }
}
