// Modified for Venticorn.
use super::*;

use crate::cnf::Cnf;

/// Only the fact path can reserve existential identities.
enum Symbols<'a> {
    Facts(&'a mut Normalizer),
    Proof(&'a Normalizer),
}

impl Symbols<'_> {
    fn get(&self) -> &Normalizer {
        match self {
            Self::Facts(n) => n,
            Self::Proof(n) => n,
        }
    }
    fn declare(&mut self, ty: AcornType) -> Result<AtomId, String> {
        match self {
            Self::Facts(n) => n.declare_synthetic_atom(ty),
            Self::Proof(_) => Err("a proof claim cannot create a witness".into()),
        }
    }
}

/// One stack slot per source binder. Variable IDs remain fresh across sibling
/// branches because distribution may put both branches in the same clause.
pub(super) struct Conversion<'a> {
    symbols: Symbols<'a>,
    stack: Vec<Term>,
    next_variable: usize,
}

impl<'a> Conversion<'a> {
    pub(super) fn new(symbols: &'a mut Normalizer) -> Self {
        Self {
            symbols: Symbols::Facts(symbols),
            stack: vec![],
            next_variable: 0,
        }
    }

    pub(super) fn proof(symbols: &'a Normalizer) -> Self {
        Self {
            symbols: Symbols::Proof(symbols),
            stack: vec![],
            next_variable: 0,
        }
    }

    pub(super) fn clauses(&mut self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        Ok(self
            .cnf(value)?
            .into_iter()
            .filter(|ls| !ls.iter().any(Literal::is_tautology))
            .map(Clause::new)
            .collect())
    }

    pub(super) fn cnf(&mut self, value: &AcornValue) -> Result<Cnf, String> {
        self.signed_cnf(value, false)
    }
    fn signed_cnf(&mut self, value: &AcornValue, negate: bool) -> Result<Cnf, String> {
        match value {
            AcornValue::Binary(op @ (BinaryOp::Equals | BinaryOp::NotEquals), left, right) => {
                self.comparison(left, right, negate ^ matches!(op, BinaryOp::NotEquals))
            }
            AcornValue::Binary(op, left, right) => {
                let a = self.signed_cnf(left, negate ^ matches!(op, BinaryOp::Implies))?;
                let b = self.signed_cnf(right, negate)?;
                Ok(if matches!(op, BinaryOp::And) ^ negate {
                    a.and(b)
                } else {
                    a.or(b)
                })
            }
            AcornValue::Not(body) => self.signed_cnf(body, !negate),
            AcornValue::ForAll(types, body) => self.quantified(types, body, !negate, negate),
            AcornValue::Exists(types, body) => self.quantified(types, body, negate, negate),
            AcornValue::Bool(b) => {
                if *b ^ negate {
                    Ok(Cnf::true_value())
                } else {
                    Ok(Cnf::false_value())
                }
            }
            _ => {
                let literal = self.symbols.get().bound_literal(value, Some(&self.stack))?;
                Ok(Cnf::signed_literal(literal, negate))
            }
        }
    }

    fn quantified(
        &mut self,
        types: &[AcornType],
        body: &AcornValue,
        universal: bool,
        negate: bool,
    ) -> Result<Cnf, String> {
        let start = self.stack.len();
        let pushed = if universal {
            self.push_universals(types)
        } else {
            self.push_witnesses(types)
        };
        let result = pushed.and_then(|()| self.signed_cnf(body, negate));
        self.stack.truncate(start);
        result
    }

    fn comparison(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        different: bool,
    ) -> Result<Cnf, String> {
        let n = self.symbols.get();
        if let Some((a, na)) = n.try_comparison_term(left, Some(&self.stack))? {
            if let Some((b, nb)) = n.try_comparison_term(right, Some(&self.stack))? {
                let positive = !(different ^ na ^ nb);
                return Ok(Cnf::from_literal(Literal::new(positive, a, b)));
            }
        }

        if !left.is_bool_type() || !right.is_bool_type() {
            return Err("expected terms in a non-Boolean comparison".into());
        }

        // Each occurrence gets an independent binder scope and witness set.
        let forward = Cnf::or(
            self.signed_cnf(left, true)?,
            self.signed_cnf(right, different)?,
        );
        let backward = Cnf::or(
            self.signed_cnf(left, false)?,
            self.signed_cnf(right, !different)?,
        );
        Ok(Cnf::and(forward, backward))
    }

    fn push_universals(&mut self, types: &[AcornType]) -> Result<(), String> {
        for ty in types {
            let id =
                AtomId::try_from(self.next_variable).map_err(|_| "too many bound variables")?;
            self.next_variable += 1;
            self.stack.push(Term::atom(
                self.symbols.get().map.get_type_id(ty)?,
                Atom::Variable(id),
            ));
        }

        Ok(())
    }

    fn push_witnesses(&mut self, types: &[AcornType]) -> Result<(), String> {
        // A witness depends only on the universal variables in scope.
        let args: Vec<_> = self
            .stack
            .iter()
            .filter(|t| t.is_variable())
            .cloned()
            .collect();
        let params: Vec<_> = args
            .iter()
            .map(|arg| self.symbols.get().map.get_type(arg.term_type).clone())
            .collect();
        for ty in types {
            let signature = AcornType::functional(params.clone(), ty.clone());
            let atom = self.symbols.declare(signature.clone())?;
            let head = self.symbols.get().map.get_type_id(&signature)?;
            let result = self.symbols.get().map.get_type_id(ty)?;
            self.stack
                .push(Term::new(result, head, Atom::Synthetic(atom), args.clone()));
        }

        Ok(())
    }
}

#[cfg(test)]
#[test]
fn failed_quantifiers_restore_the_binding_stack() {
    let n = Normalizer::new();
    let mut cv = Conversion::proof(&n);
    let invalid = AcornValue::Variable(1, AcornType::Bool);
    assert!(cv
        .quantified(&[AcornType::Bool], &invalid, true, false)
        .is_err());
    assert!(cv.stack.is_empty());
}
