// Modified for Venticorn.
use super::*;

type Lists = Vec<Vec<Literal>>;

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
            .lists(value)?
            .into_iter()
            .filter(|ls| !ls.iter().any(Literal::is_tautology))
            .map(Clause::new)
            .collect())
    }

    pub(super) fn lists(&mut self, value: &AcornValue) -> Result<Lists, String> {
        self.signed_lists(value, false)
    }
    fn signed_lists(&mut self, value: &AcornValue, negate: bool) -> Result<Lists, String> {
        match value {
            AcornValue::Binary(op @ (BinaryOp::Equals | BinaryOp::NotEquals), left, right)
                if left.get_type() == AcornType::Bool =>
            {
                self.boolean_comparison(left, right, negate ^ matches!(op, BinaryOp::NotEquals))
            }
            AcornValue::Binary(BinaryOp::Implies, left, right) => {
                let a = self.signed_lists(left, !negate)?;
                let b = self.signed_lists(right, negate)?;
                Ok(if negate {
                    Self::and(a, b)
                } else {
                    Self::or(a, b)
                })
            }
            AcornValue::Not(body) => self.signed_lists(body, !negate),
            AcornValue::ForAll(types, body) | AcornValue::Exists(types, body) => {
                let start = self.stack.len();
                if matches!(value, AcornValue::ForAll(..)) ^ negate {
                    self.push_universals(types)?;
                } else {
                    self.push_witnesses(types)?;
                }
                let result = self.signed_lists(body, negate);
                self.stack.truncate(start);
                result
            }
            AcornValue::Binary(op @ (BinaryOp::And | BinaryOp::Or), left, right) => {
                let a = self.signed_lists(left, negate)?;
                let b = self.signed_lists(right, negate)?;
                if matches!(op, BinaryOp::And) ^ negate {
                    Ok(Self::and(a, b))
                } else {
                    Ok(Self::or(a, b))
                }
            }
            AcornValue::Bool(b) => {
                if *b ^ negate {
                    Ok(vec![])
                } else {
                    Ok(vec![vec![]])
                }
            }
            _ => {
                let mut literal = self.symbols.get().bound_literal(value, Some(&self.stack))?;
                literal.positive ^= negate;
                if literal.left.is_true() && literal.right.is_true() {
                    return Ok(if literal.positive {
                        vec![]
                    } else {
                        vec![vec![]]
                    });
                }
                Ok(vec![vec![literal]])
            }
        }
    }

    fn boolean_comparison(
        &mut self,
        left: &AcornValue,
        right: &AcornValue,
        different: bool,
    ) -> Result<Lists, String> {
        let n = self.symbols.get();
        if let Some((a, na)) = n.try_comparison_term(left, Some(&self.stack))? {
            if let Some((b, nb)) = n.try_comparison_term(right, Some(&self.stack))? {
                let positive = !(different ^ na ^ nb);
                if a.is_true() && b.is_true() {
                    return Ok(if positive { vec![] } else { vec![vec![]] });
                }
                return Ok(vec![vec![Literal::new(positive, a, b)]]);
            }
        }

        // Each occurrence gets an independent binder scope and witness set.
        let forward = Self::or(
            self.signed_lists(left, true)?,
            self.signed_lists(right, different)?,
        );
        let backward = Self::or(
            self.signed_lists(left, false)?,
            self.signed_lists(right, !different)?,
        );
        Ok(Self::and(forward, backward))
    }

    fn and(mut a: Lists, b: Lists) -> Lists {
        a.extend(b);
        a
    }

    fn or(mut a: Lists, mut b: Lists) -> Lists {
        if a.is_empty() || b.is_empty() {
            return vec![];
        }
        if a.len() == 1 && b.len() == 1 {
            a[0].append(&mut b[0]);
            return a;
        }
        let mut out = vec![];
        for row in &a {
            for other in &b {
                let mut merged = Vec::with_capacity(row.len() + other.len());
                merged.extend_from_slice(row);
                merged.extend_from_slice(other);
                out.push(merged);
            }
        }
        out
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
