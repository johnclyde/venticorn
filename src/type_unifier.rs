//! One-way type matching shared by call inference and proof specialization.
use std::collections::HashMap;

use crate::acorn_type::AcornType;
use crate::proof_scope::ProofScope;

/// Accumulate bindings for one candidate under a fixed lexical scope.
/// Drop the unifier on the first failure, including a failure in a nested type.
pub(crate) struct TypeUnifier<'a> {
    scope: &'a ProofScope,
    mapping: HashMap<String, AcornType>,
}

impl<'a> TypeUnifier<'a> {
    pub(crate) fn new(scope: &'a ProofScope) -> Self {
        Self {
            scope,
            mapping: HashMap::new(),
        }
    }

    pub(crate) fn match_instance(&mut self, generic: &AcornType, actual: &AcornType) -> bool {
        match_instance(generic, actual, &mut self.mapping, self.scope)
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
pub(crate) fn match_instance(
    generic: &AcornType,
    actual: &AcornType,
    mapping: &mut HashMap<String, AcornType>,
    scope: &ProofScope,
) -> bool {
    match (generic, actual) {
        (AcornType::Variable(param), _) => {
            if !param.accepts_in_scope(actual, scope) {
                return false;
            }
            if let Some(previous) = mapping.get(&param.name) {
                return previous == actual;
            }
            mapping.insert(param.name.clone(), actual.clone());
            true
        }
        (AcornType::Data(a, xs), AcornType::Data(b, ys)) => {
            a == b
                && xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| match_instance(x, y, mapping, scope))
        }
        (AcornType::Function(f), AcornType::Function(g)) => {
            f.arg_types.len() == g.arg_types.len()
                && match_instance(&f.return_type, &g.return_type, mapping, scope)
                && f.arg_types
                    .iter()
                    .zip(&g.arg_types)
                    .all(|(x, y)| match_instance(x, y, mapping, scope))
        }
        _ => generic == actual,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::acorn_type::{Class, TypeParam, Typeclass};

    #[test]
    fn a_function_and_its_nested_result_share_one_binding() {
        let var = AcornType::Variable(TypeParam::unconstrained("T"));
        let wrap = |module, args| AcornType::Data(Class::new(module, "Box".into()), args);
        let pattern = AcornType::new_functional(vec![var.clone()], wrap(1, vec![var]));
        let matches = |args, result| {
            pattern.match_instance(
                &AcornType::new_functional(args, result),
                &mut HashMap::new(),
            )
        };
        assert!(matches(
            vec![AcornType::Bool],
            wrap(1, vec![AcornType::Bool])
        ));
        assert!(!matches(
            vec![AcornType::Empty],
            wrap(1, vec![AcornType::Bool])
        ));
        assert!(!matches(
            vec![AcornType::Bool],
            wrap(2, vec![AcornType::Bool])
        ));
        assert!(!matches(vec![AcornType::Bool], wrap(1, vec![])));
        assert!(!matches(
            vec![AcornType::Bool; 2],
            wrap(1, vec![AcornType::Bool])
        ));
    }

    #[test]
    fn prebound_variables_still_need_authority_in_the_current_scope() {
        let class = Typeclass {
            module_id: 1,
            name: "Ordered".into(),
        };
        let var = AcornType::Variable(TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        });
        let data = AcornType::Data(Class::new(2, "Nat".into()), vec![]);
        let mut scope = ProofScope::default();
        scope.record_instance(2, "Nat", &class);
        let mut mapping = HashMap::new();
        assert!(var.match_instance_in_scope(&data, &mut mapping, &scope));
        scope.deny_instance(2, "Nat", &class);
        assert!(!var.match_instance_in_scope(&data, &mut mapping, &scope));
    }
}
