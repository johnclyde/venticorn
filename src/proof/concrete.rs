// Modified for Venticorn.
use super::*;
use crate::clause::LiteralTrace;
use crate::unifier::{Scope, Unifier};
use crate::variable_map::VariableMap;

fn invalid(message: &str) -> CodeGenError {
    CodeGenError::InternalError(message.into())
}

impl Proof<'_> {
    fn input_clause(&self, id: ProofStepId) -> Result<&Clause, CodeGenError> {
        let node = self
            .id_map
            .get(&id)
            .and_then(|n| self.nodes.get(*n as usize));
        match node.map(|n| &n.value) {
            Some(NodeValue::Clause(c)) => Ok(c),
            _ => Err(invalid("missing input clause")),
        }
    }

    /// Recover one ground substitution per use of a resolution premise.
    /// Repeated uses of a universal premise are independently quantified.
    pub fn reconstruct_step(
        &self,
        step: &ProofStep,
        output: VariableMap,
    ) -> Result<Vec<(ProofStepId, VariableMap)>, CodeGenError> {
        let trace = step
            .trace
            .as_ref()
            .ok_or_else(|| invalid("missing resolution trace"))?;
        let Rule::Resolution(rule) = &step.rule else {
            return Err(invalid("unexpected trace on a non-resolution step"));
        };
        if trace.base_id != rule.long_id {
            return Err(invalid("trace base disagrees with resolution"));
        }
        let base_id = ProofStepId::Active(trace.base_id);
        let base = self.input_clause(base_id)?;
        if base.len() != trace.literals.len() {
            return Err(invalid("incomplete literal trace"));
        }
        // Trace positions and orientations refer to the original output.
        // Substitute before unification without sorting or normalizing it.
        let mut inputs = vec![base_id];
        let mut u = Unifier::with_scopes(1);
        let scope = u.add_scope();
        let mut used = vec![false; step.clause.len()];
        let mut pivot = false;
        for (original, entry) in base.literals.iter().zip(&trace.literals) {
            let matched = match *entry {
                LiteralTrace::Eliminated { step: id, flipped } => {
                    if id != rule.short_id && !step.simplification_rules.contains(&id) {
                        return Err(invalid("unrelated elimination premise"));
                    }
                    pivot |= id == rule.short_id;
                    let premise = ProofStepId::Active(id);
                    let [lit] = self.input_clause(premise)?.literals.as_slice() else {
                        return Err(CodeGenError::UnhandledValue(
                            "resolution against a non-unit clause".into(),
                        ));
                    };
                    inputs.push(premise);
                    let other = u.add_scope();
                    lit.positive != original.positive
                        && u.unify_literals(scope, original, other, lit, flipped)
                }
                LiteralTrace::Output { index, flipped } => {
                    let lit = step
                        .clause
                        .literals
                        .get(index)
                        .ok_or_else(|| invalid("invalid trace output index"))?;
                    let lit = crate::literal::Literal {
                        positive: lit.positive,
                        left: output
                            .ground_term(&lit.left)
                            .ok_or_else(|| invalid("nonground left term"))?,
                        right: output
                            .ground_term(&lit.right)
                            .ok_or_else(|| invalid("nonground right term"))?,
                    };
                    used[index] = true;
                    lit.positive == original.positive
                        && u.unify_literals(scope, original, Scope::OUTPUT, &lit, flipped)
                }
                LiteralTrace::Impossible => {
                    !original.positive && u.unify(scope, &original.left, scope, &original.right)
                }
            };
            if !matched {
                return Err(invalid(
                    "literal does not match its recorded orientation or sign",
                ));
            }
        }
        if !pivot || used.contains(&false) {
            return Err(invalid("trace omits a pivot or output"));
        }
        let mut result = vec![];
        for (id, (_, map)) in inputs.into_iter().zip(u.into_maps().skip(1)) {
            if map.specialize_clause(self.input_clause(id)?).is_none() {
                return Err(CodeGenError::UnhandledValue(
                    "resolution input is not ground".into(),
                ));
            }
            result.push((id, map));
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clause::ClauseTrace;
    #[test]
    fn ground_survivors_before_unifying_the_pivot() {
        let n = Normalizer::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("c0(x0) or c1");
        let unit = ProofStep::mock("not c1");
        proof.add_step(ProofStepId::Active(0), &base);
        proof.add_step(ProofStepId::Active(1), &unit);
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::parse("c0(x0)"));
        step.trace = Some(ClauseTrace {
            base_id: 0,
            literals: base
                .clause
                .literals
                .iter()
                .map(|l| {
                    if l.left.has_any_variable() {
                        LiteralTrace::Output {
                            index: 0,
                            flipped: false,
                        }
                    } else {
                        LiteralTrace::Eliminated {
                            step: 1,
                            flipped: false,
                        }
                    }
                })
                .collect(),
        });
        assert!(proof.reconstruct_step(&step, VariableMap::new()).is_err());
        let mut map = VariableMap::new();
        map.set(0, crate::term::Term::parse("c2"));
        let inputs = proof.reconstruct_step(&step, map).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&base.clause),
            Some(Clause::parse("c0(c2) or c1"))
        );
    }

    #[test]
    fn recover_bound_input_and_reject_invalid_trace() {
        let n = Normalizer::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        let base = ProofStep::mock("c0(x0)");
        let unit = ProofStep::mock("not c0(c1)");
        proof.add_step(ProofStepId::Active(0), &base);
        proof.add_step(ProofStepId::Active(1), &unit);
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::impossible());
        step.trace = Some(ClauseTrace {
            base_id: 0,
            literals: vec![LiteralTrace::Eliminated {
                step: 1,
                flipped: false,
            }],
        });
        let inputs = proof.reconstruct_step(&step, VariableMap::new()).unwrap();
        assert_eq!(
            inputs[0].1.specialize_clause(&base.clause),
            Some(Clause::parse("c0(c1)"))
        );
        for item in [
            LiteralTrace::Impossible,
            LiteralTrace::Output {
                index: 5,
                flipped: false,
            },
            LiteralTrace::Eliminated {
                step: 1,
                flipped: true,
            },
            LiteralTrace::Eliminated {
                step: 0,
                flipped: false,
            },
        ] {
            step.trace.as_mut().unwrap().literals[0] = item;
            assert!(proof.reconstruct_step(&step, VariableMap::new()).is_err());
        }
    }
}
