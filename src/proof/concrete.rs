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
            .ok_or_else(|| invalid(&format!("missing resolution trace for {}", step.clause)))?;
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

/// One ground use of a proof step. Premises index earlier entries in the same result.
#[derive(Debug, PartialEq, Eq)]
pub struct GroundStep {
    pub id: ProofStepId,
    pub clause: Clause,
    pub premises: Vec<usize>,
}

impl Proof<'_> {
    // If the universal unit activates first, passive simplification can
    // erase the entire negated goal before resolution records a trace.
    // Recover this single use only when the original ground goal matches.
    fn simplified_goal_input(&self, premise: ProofStepId) -> Result<VariableMap, CodeGenError> {
        let [unit] = self.input_clause(premise)?.literals.as_slice() else {
            return Err(invalid("expected a unit simplifier"));
        };
        if !unit.left.has_any_variable() && !unit.right.has_any_variable() {
            return Ok(VariableMap::new());
        }
        let NodeValue::NegatedGoal(goal) = &self.nodes[0].value else {
            return Err(invalid("missing original goal"));
        };
        let unsupported = || {
            CodeGenError::UnhandledValue(
                "cannot recover a ground unit for the simplified goal".into(),
            )
        };
        let crate::normalizer::Normalization::Clauses(clauses) =
            self.normalizer.clone().normalize(goal, true)
        else {
            return Err(unsupported());
        };
        let [clause] = clauses.as_slice() else {
            return Err(unsupported());
        };
        let [target] = clause.literals.as_slice() else {
            return Err(unsupported());
        };
        if clause.has_any_variable() || clause.has_skolem() || unit.positive == target.positive {
            return Err(unsupported());
        }
        for (left, right) in [(&target.left, &target.right), (&target.right, &target.left)] {
            let mut map = VariableMap::new();
            if map.match_terms(&unit.left, left) && map.match_terms(&unit.right, right) {
                return Ok(map);
            }
        }
        Err(unsupported())
    }

    /// Follow only the substitutions required by the final contradiction.
    /// Keep this separate from the presentation graph, which can be condensed.
    pub fn reconstruct_instances(&self) -> Result<Vec<GroundStep>, CodeGenError> {
        if !matches!(self.all_steps.last(), Some((ProofStepId::Final, s)) if s.finishes_proof()) {
            return Err(CodeGenError::NoProof);
        }
        let mut needed = HashMap::from([(ProofStepId::Final, vec![VariableMap::new()])]);
        let mut pending = Vec::new();
        for &(id, step) in self.all_steps.iter().rev() {
            let Some(maps) = needed.remove(&id) else {
                continue;
            };
            for map in maps {
                let clause = map.specialize_clause(&step.clause).ok_or_else(|| {
                    CodeGenError::UnhandledValue(format!(
                        "missing ground substitution for {id:?} ({})",
                        step.clause
                    ))
                })?;
                let inputs = if step.trace.is_some() {
                    let inputs = self.reconstruct_step(step, map.clone())?;
                    if step
                        .dependencies()
                        .iter()
                        .any(|dep| !inputs.iter().any(|(p, _)| p == dep))
                    {
                        return Err(invalid("trace omits a dependency"));
                    }
                    inputs
                } else if id == ProofStepId::Final
                    && step.rule.is_negated_goal()
                    && step.simplification_rules.len() == 1
                {
                    let premise = ProofStepId::Active(step.simplification_rules[0]);
                    vec![(premise, self.simplified_goal_input(premise)?)]
                } else {
                    if step.clause.has_any_variable() && !step.rule.is_assumption() {
                        return Err(CodeGenError::UnhandledValue(format!(
                            "generic deduction without a trace for {id:?} ({})",
                            step.clause
                        )));
                    }
                    // Already-ground deductions need no substitution. An unmet
                    // demand on a universal premise will fail at specialization.
                    step.dependencies()
                        .into_iter()
                        .map(|p| (p, VariableMap::new()))
                        .collect()
                };
                for (p, binding) in &inputs {
                    let uses = needed.entry(*p).or_default();
                    if !uses.contains(binding) {
                        uses.push(binding.clone());
                    }
                }
                pending.push(((id, map), clause, inputs));
            }
        }
        if !needed.is_empty() {
            return Err(invalid("missing or out-of-order proof premise"));
        }

        let mut indices = HashMap::new();
        let mut instances = Vec::with_capacity(pending.len());
        for (key, clause, inputs) in pending.into_iter().rev() {
            let mut premises = Vec::new();
            for input in inputs {
                let index = *indices
                    .get(&input)
                    .ok_or_else(|| invalid("missing input instance"))?;
                if !premises.contains(&index) {
                    premises.push(index);
                }
            }
            let id = key.0;
            indices.insert(key, instances.len());
            instances.push(GroundStep {
                id,
                clause,
                premises,
            });
        }
        Ok(instances)
    }
}

/// Ground statements for independent checking in the current environment.
/// Indirect statements additionally assume the negation of the goal.
#[derive(Debug, PartialEq, Eq)]
pub struct ConcreteProof {
    pub direct: Vec<String>,
    pub indirect: Vec<String>,
}

fn first_use(emitted: &mut HashSet<String>, line: &Result<String, CodeGenError>) -> bool {
    match line {
        Ok(code) => emitted.insert(code.clone()),
        Err(_) => true,
    }
}

// Process the ground graph in dependency order. After forward propagation,
// a false conclusion with one unresolved input forces that input to be false.
// New negative facts can only travel backwards, so two passes suffice.
fn classify(steps: &[GroundStep], is_goal: &[bool]) -> (Vec<(usize, bool)>, Vec<usize>) {
    let mut known = vec![None; steps.len()];
    let mut direct = Vec::new();
    for (i, step) in steps.iter().enumerate() {
        if step.clause.is_impossible() {
            known[i] = Some(false);
        } else if !is_goal[i] && step.premises.iter().all(|&p| known[p] == Some(true)) {
            known[i] = Some(true);
            direct.push((i, true));
        }
    }
    for (i, step) in steps.iter().enumerate().rev() {
        if is_goal[i] || known[i] != Some(false) {
            continue;
        }
        let mut missing = step
            .premises
            .iter()
            .copied()
            .filter(|&p| known[p] != Some(true));
        if let Some(p) = missing.next() {
            if missing.next().is_none() && known[p].is_none() && !is_goal[p] {
                known[p] = Some(false);
                direct.push((p, false));
            }
        }
    }
    let indirect = (0..steps.len())
        .filter(|&i| known[i].is_none() && !is_goal[i])
        .collect();
    (direct, indirect)
}

impl Proof<'_> {
    /// Generate candidate lines from the instantiated clauses. The verifier
    /// remains responsible for checking the generated statements.
    pub fn make_concrete(&self, bindings: &BindingMap) -> Result<ConcreteProof, CodeGenError> {
        let steps = self.reconstruct_instances()?;
        let goals: HashSet<_> = self
            .all_steps
            .iter()
            .filter_map(|(id, step)| step.rule.is_negated_goal().then_some(*id))
            .collect();
        let is_goal: Vec<_> = steps.iter().map(|s| goals.contains(&s.id)).collect();
        let (direct, indirect) = classify(&steps, &is_goal);
        // Existing ground assumptions are already available to the checker.
        // Still include specializations of universally quantified assumptions.
        let implicit: HashSet<_> = self
            .all_steps
            .iter()
            .filter_map(|(id, s)| {
                (s.rule.is_assumption()
                    && !s.clause.has_any_variable()
                    && s.simplification_rules.is_empty())
                .then_some(*id)
            })
            .collect();
        let render = |i: usize, positive: bool| {
            let clause = &steps[i].clause;
            if clause.has_skolem() {
                return Err(CodeGenError::Skolem(
                    "concrete clause contains a Skolem term".into(),
                ));
            }
            let value = self.normalizer.denormalize(clause);
            let value = if positive {
                value
            } else {
                value.pretty_negate()
            };
            bindings.value_to_code(&value)
        };
        let mut emitted = HashSet::new();
        Ok(ConcreteProof {
            direct: direct
                .into_iter()
                .filter(|(i, positive)| !positive || !implicit.contains(&steps[*i].id))
                .map(|(i, positive)| render(i, positive))
                .filter(|line| first_use(&mut emitted, line))
                .collect::<Result<_, _>>()?,
            indirect: indirect
                .into_iter()
                .map(|i| render(i, true))
                .filter(|line| first_use(&mut emitted, line))
                .collect::<Result<_, _>>()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clause::ClauseTrace;
    #[test]
    fn deduplicate_lines_without_swallowing_rendering_errors() {
        let mut seen = HashSet::new();
        for (line, expected) in [("f(y)", true), ("g(y)", true), ("f(y)", false)] {
            assert_eq!(first_use(&mut seen, &Ok(line.into())), expected);
        }
        assert!(first_use(&mut seen, &Err(CodeGenError::NoProof)));
    }

    #[test]
    fn only_invert_a_deduction_with_one_unresolved_premise() {
        let mut steps: Vec<_> = [vec![], vec![], vec![0, 1], vec![0, 2], vec![0, 3]]
            .into_iter()
            .enumerate()
            .map(|(i, premises)| GroundStep {
                id: ProofStepId::Active(i),
                clause: Clause::parse("c0"),
                premises,
            })
            .collect();
        steps[4].id = ProofStepId::Final;
        steps[4].clause = Clause::impossible();
        let goals = [false, true, false, false, false];
        assert_eq!(
            classify(&steps, &goals),
            (vec![(0, true), (3, false), (2, false)], vec![])
        );
        steps[4].premises.push(2);
        assert_eq!(classify(&steps, &goals), (vec![(0, true)], vec![2, 3]));
    }

    #[test]
    fn keep_distinct_instantiations_of_one_universal_unit() {
        let n = Normalizer::new();
        let mut proof = Proof::new(&n, &AcornValue::Bool(false), Difficulty::Simple);
        assert!(matches!(
            proof.reconstruct_instances(),
            Err(CodeGenError::NoProof)
        ));
        let base = ProofStep::mock("not c0(c1) or not c0(c2)");
        let unit = ProofStep::mock("c0(x0)");
        let mut step = ProofStep::resolution(0, &base, 1, &unit, Clause::impossible());
        step.trace = Some(ClauseTrace {
            base_id: 0,
            literals: vec![
                LiteralTrace::Eliminated {
                    step: 1,
                    flipped: false
                };
                2
            ],
        });
        proof.add_step(ProofStepId::Active(0), &base);
        proof.add_step(ProofStepId::Active(1), &unit);
        proof.add_step(ProofStepId::Final, &step);
        let steps = proof.reconstruct_instances().unwrap();
        assert_eq!(steps.len(), 4);
        let units: HashSet<_> = steps
            .iter()
            .filter(|s| s.id == ProofStepId::Active(1))
            .map(|s| s.clause.clone())
            .collect();
        assert_eq!(
            units,
            HashSet::from([Clause::parse("c0(c1)"), Clause::parse("c0(c2)")])
        );
        assert_eq!(
            steps[3].premises.iter().copied().collect::<HashSet<_>>(),
            HashSet::from([0, 1, 2])
        );
        proof.all_steps.remove(1);
        assert!(proof.reconstruct_instances().is_err());
    }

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
