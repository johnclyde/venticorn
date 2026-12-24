//! One-way type matching shared by call inference and proof specialization.
use std::collections::HashMap;

use crate::acorn_type::{AcornType, Datatype, Typeclass};
use crate::acorn_value::AcornValue;
use crate::compilation::{self, ErrorSource};
use crate::expression::Expression;
use crate::potential_value::PotentialValue;
use crate::proof_scope::ProofScope;
use crate::unresolved_constant::UnresolvedConstant;

/// Read-only evidence available to a single attempt at specialization.
pub(crate) trait TypeclassRegistry {
    fn is_instance_of(&self, data: &Datatype, bound: &Typeclass) -> bool;
    fn extends(&self, child: &Typeclass, base: &Typeclass) -> bool;
}

impl TypeclassRegistry for ProofScope {
    fn extends(&self, child: &Typeclass, base: &Typeclass) -> bool {
        self.ancestors
            .get(child)
            .is_some_and(|parents| parents.contains(base))
    }

    fn is_instance_of(&self, data: &Datatype, bound: &Typeclass) -> bool {
        self.has_class_membership(data, bound)
    }
}

/// Borrow the exact failed relation so speculative matches do not copy class names.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum UnificationError<'t> {
    MissingInstance(&'t Datatype, &'t Typeclass),
    IncompatibleBounds(&'t Typeclass, &'t Typeclass),
    ConflictingBinding,
    Mismatch,
}

impl std::fmt::Display for UnificationError<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingInstance(data, bound) => write!(
                f,
                ". {} has no visible instance of {}",
                data.name, bound.name
            ),
            Self::IncompatibleBounds(found, required) => write!(
                f,
                ". The bound {} does not satisfy {}",
                found.name, required.name
            ),
            Self::ConflictingBinding => write!(
                f,
                ". An earlier use fixed this parameter to a different type"
            ),
            Self::Mismatch => Ok(()),
        }
    }
}

/// Accumulate bindings for one candidate under a fixed lexical scope.
/// Drop the unifier on the first failure, including a failure in a nested type.
pub(crate) struct TypeUnifier<'a> {
    registry: &'a dyn TypeclassRegistry,
    mapping: HashMap<String, AcornType>,
}

impl<'a> TypeUnifier<'a> {
    pub(crate) fn new(registry: &'a dyn TypeclassRegistry) -> Self {
        Self {
            registry,
            mapping: HashMap::new(),
        }
    }

    pub(crate) fn match_instance<'t>(
        &mut self,
        generic: &'t AcornType,
        actual: &'t AcornType,
    ) -> Result<(), UnificationError<'t>> {
        match_instance(generic, actual, &mut self.mapping, self.registry)
    }

    /// The argument is supplied by the caller, but the result is supplied
    /// by the callee. Keep that distinction in the direction of diagnostics.
    pub(crate) fn match_argument(
        &mut self,
        expected: &AcornType,
        actual: &AcornType,
        ordinal: usize,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        self.match_instance(expected, actual).map_err(|reason| {
            source.error(&format!(
                "argument {} expected type {}, but got {}{}",
                ordinal,
                expected.diagnostic_name(),
                actual,
                reason
            ))
        })
    }

    pub(crate) fn match_result(
        &mut self,
        remaining: &AcornType,
        target: &AcornType,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        self.match_instance(remaining, target).map_err(|reason| {
            source.error(&format!(
                "return value expected type {}, but got {}{}",
                target,
                remaining.diagnostic_name(),
                reason
            ))
        })
    }

    /// Infer all type arguments together from the original signature. A bound
    /// receiver supplies the first argument, leaving the remaining parameter
    /// positions and their source ranges in declaration order.
    pub(crate) fn resolve_with_inference(
        mut self,
        mut unresolved: UnresolvedConstant,
        mut args: Vec<AcornValue>,
        arg_sources: &[&Expression],
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        let offset = usize::from(unresolved.receiver.is_some());
        if let Some(receiver) = unresolved.receiver.take() {
            args.insert(0, *receiver);
        }
        if unresolved.generic_type.has_arbitrary() {
            return Err(source.error("generic function cannot capture arbitrary types"));
        }
        if !args.is_empty() {
            let AcornType::Function(ft) = &unresolved.generic_type else {
                return Err(source.error("expected a function"));
            };
            if args.len() > ft.arg_types.len() {
                return Err(source.error(&format!(
                    "expected <= {} arguments, but got {}",
                    ft.arg_types.len(),
                    args.len()
                )));
            }
            for (i, (arg, expected)) in args.iter().zip(&ft.arg_types).enumerate() {
                let arg_source: &dyn ErrorSource = i
                    .checked_sub(offset)
                    .and_then(|j| arg_sources.get(j))
                    .map_or(source, |expr| *expr);
                self.match_argument(expected, &arg.get_type(), i + 1, arg_source)?;
            }
        }
        // Infer missing formals from the remaining signature of a partial call.
        // Fully inferred calls still receive the normal result type check below.
        if let Some(target) = expected_type.filter(|_| self.len() < unresolved.params.len()) {
            let applied;
            let remaining = match &unresolved.generic_type {
                AcornType::Function(ft) if !args.is_empty() => {
                    applied = ft.applied_type(args.len());
                    &applied
                }
                ty => ty,
            };
            self.match_result(remaining, target, source)?;
        }
        self.apply_inferred(unresolved, args, expected_type, source)
    }

    /// Retain the receiver for a later call only when it leaves formals open.
    /// A fully determined method reuses the receiver match for specialization.
    pub(crate) fn bind_receiver(
        mut self,
        mut method: UnresolvedConstant,
        receiver: AcornValue,
        source: &dyn ErrorSource,
    ) -> compilation::Result<PotentialValue> {
        let AcornType::Function(signature) = &method.generic_type else {
            return Err(source.error("expected a method"));
        };
        let first = signature
            .arg_types
            .first()
            .ok_or_else(|| source.error("expected a receiver"))?;
        if method.generic_type.has_arbitrary() {
            return Err(source.error("generic function cannot capture arbitrary types"));
        }
        self.match_argument(first, &receiver.get_type(), 1, source)?;
        if self.len() < method.params.len() {
            method.receiver = Some(Box::new(receiver));
            return Ok(PotentialValue::Unresolved(method));
        }
        self.apply_inferred(method, vec![receiver], None, source)
            .map(PotentialValue::Resolved)
    }

    fn apply_inferred(
        self,
        unresolved: UnresolvedConstant,
        args: Vec<AcornValue>,
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        let actuals = unresolved
            .params
            .iter()
            .map(|formal| {
                self.get(&formal.name).cloned().ok_or_else(|| {
                    source.error(&format!(
                        "parameter {} could not be inferred. Specify the type arguments explicitly",
                        formal.name
                    ))
                })
            })
            .collect::<compilation::Result<Vec<_>>>()?;
        let instance = unresolved.resolve(source, actuals, self.registry)?;
        instance.check_apply(args, expected_type, source)
    }

    /// A standalone function can use its expected signature to determine
    /// pending formals. Leave unresolved heads alone until a type is known.
    pub(crate) fn maybe_resolve_value(
        self,
        potential: PotentialValue,
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<PotentialValue> {
        match (potential, expected) {
            (PotentialValue::Unresolved(declaration), Some(target)) => self
                .resolve_with_inference(declaration, vec![], &[], Some(target), source)
                .map(PotentialValue::Resolved),
            (other, _) => Ok(other),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.mapping.len()
    }

    pub(crate) fn get(&self, name: &str) -> Option<&AcornType> {
        self.mapping.get(name)
    }

    pub(crate) fn into_mapping(self) -> HashMap<String, AcornType> {
        self.mapping
    }
}

/// Extend one substitution. The caller must discard it after a failed match.
pub(crate) fn match_instance<'t>(
    generic: &'t AcornType,
    actual: &'t AcornType,
    mapping: &mut HashMap<String, AcornType>,
    registry: &dyn TypeclassRegistry,
) -> Result<(), UnificationError<'t>> {
    use UnificationError::*;
    let (expected_args, actual_args) = match (generic, actual) {
        (AcornType::Variable(param), _) => {
            if !param.accepts_using(actual, registry) {
                return Err(match (&param.typeclass, actual) {
                    (Some(required), AcornType::Data(data, args)) if args.is_empty() => {
                        MissingInstance(data, required)
                    }
                    (Some(required), _) => match actual.as_typeclass_representative() {
                        Some(found) => IncompatibleBounds(found, required),
                        None => Mismatch,
                    },
                    _ => Mismatch,
                });
            }
            if let Some(previous) = mapping.get(&param.name) {
                return if previous == actual {
                    Ok(())
                } else {
                    Err(ConflictingBinding)
                };
            }
            mapping.insert(param.name.clone(), actual.clone());
            return Ok(());
        }
        (AcornType::Data(a, xs), AcornType::Data(b, ys)) if a == b && xs.len() == ys.len() => {
            (xs, ys)
        }
        (AcornType::Function(f), AcornType::Function(g))
            if f.arg_types.len() == g.arg_types.len() =>
        {
            match_instance(&f.return_type, &g.return_type, mapping, registry)?;
            (&f.arg_types, &g.arg_types)
        }
        (AcornType::Data(..), _) | (AcornType::Function(_), _) => return Err(Mismatch),
        _ if generic == actual => return Ok(()),
        _ => return Err(Mismatch),
    };
    for (x, y) in expected_args.iter().zip(actual_args) {
        match_instance(x, y, mapping, registry)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::acorn_type::TypeParam;

    #[test]
    fn distinguish_incompatible_bounds_from_missing_instances() {
        let bound = Typeclass {
            module_id: crate::module::ModuleId(1),
            name: "Ordered".into(),
        };
        let other = Typeclass {
            module_id: crate::module::ModuleId(2),
            ..bound.clone()
        };
        let var = AcornType::Variable(TypeParam {
            name: "T".into(),
            typeclass: Some(bound.clone()),
        });
        let arbitrary = AcornType::Arbitrary(TypeParam {
            name: "U".into(),
            typeclass: Some(other.clone()),
        });
        let scope = ProofScope::default();
        let check = |actual| TypeUnifier::new(&scope).match_instance(&var, actual);
        assert_eq!(
            check(&arbitrary),
            Err(UnificationError::IncompatibleBounds(&other, &bound))
        );
        let family = AcornType::Data(
            Datatype::new(crate::module::ModuleId(3), "Box".into()),
            vec![AcornType::Bool],
        );
        assert_eq!(check(&family), Err(UnificationError::Mismatch));
    }

    #[test]
    fn a_function_and_its_nested_result_share_one_binding() {
        let var = AcornType::Variable(TypeParam::unconstrained("T"));
        let wrap = |module, args| AcornType::Data(Datatype::new(module, "Box".into()), args);
        let pattern = AcornType::new_functional(
            vec![var.clone()],
            wrap(crate::module::ModuleId(1), vec![var]),
        );
        let matches = |args, result| {
            pattern.match_instance(
                &AcornType::new_functional(args, result),
                &mut HashMap::new(),
            )
        };
        assert!(matches(
            vec![AcornType::Bool],
            wrap(crate::module::ModuleId(1), vec![AcornType::Bool])
        ));
        assert!(!matches(
            vec![AcornType::Empty],
            wrap(crate::module::ModuleId(1), vec![AcornType::Bool])
        ));
        assert!(!matches(
            vec![AcornType::Bool],
            wrap(crate::module::ModuleId(2), vec![AcornType::Bool])
        ));
        assert!(!matches(
            vec![AcornType::Bool],
            wrap(crate::module::ModuleId(1), vec![])
        ));
        assert!(!matches(
            vec![AcornType::Bool; 2],
            wrap(crate::module::ModuleId(1), vec![AcornType::Bool])
        ));
    }

    #[test]
    fn prebound_variables_still_need_authority_in_the_current_scope() {
        let class = Typeclass {
            module_id: crate::module::ModuleId(1),
            name: "Ordered".into(),
        };
        let var = AcornType::Variable(TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        });
        let data = AcornType::Data(
            Datatype::new(crate::module::ModuleId(2), "Nat".into()),
            vec![],
        );
        let mut scope = ProofScope::default();
        scope.record_instance(crate::module::ModuleId(2), "Nat", &class);
        let mut mapping = HashMap::new();
        assert!(var.match_instance_in_scope(&data, &mut mapping, &scope));
        scope.deny_instance(crate::module::ModuleId(2), "Nat", &class);
        assert!(!var.match_instance_in_scope(&data, &mut mapping, &scope));
    }
}
