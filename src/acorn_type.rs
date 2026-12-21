use std::{collections::HashMap, fmt};

use crate::compilation::{self, ErrorSource};
use crate::module::ModuleId;
use crate::proof_scope::ProofScope;

/// Canonical identity of a data type or generic family.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Class {
    pub module_id: ModuleId,
    pub name: String,
}

impl Class {
    pub fn new(module_id: ModuleId, name: String) -> Self {
        Self { module_id, name }
    }
}

/// A data family waiting for its ordered type arguments.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct UnresolvedType {
    pub class: Class,
    pub params: Vec<TypeParam>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum PotentialType {
    /// A complete type that takes no further arguments.
    Resolved(AcornType),
    /// A family whose arguments still need to be supplied.
    Unresolved(UnresolvedType),
}

impl PotentialType {
    /// The defining module and family name survive specialization and aliases.
    pub fn base_class(&self) -> Option<&Class> {
        match self {
            Self::Resolved(AcornType::Data(class, _)) => Some(class),
            Self::Unresolved(family) => Some(&family.class),
            _ => None,
        }
    }

    /// Resolve a family in the default proof scope.
    pub fn resolve(
        self,
        params: Vec<AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornType> {
        self.resolve_in_scope(params, source, &ProofScope::default())
    }

    /// Check arity and every class bound using the supplied proof scope.
    pub fn resolve_in_scope(
        self,
        params: Vec<AcornType>,
        source: &dyn ErrorSource,
        scope: &ProofScope,
    ) -> compilation::Result<AcornType> {
        match self {
            Self::Resolved(t) if params.is_empty() => Ok(t),
            Self::Resolved(_) => Err(source.error("resolved type cannot take parameters")),
            Self::Unresolved(t) if params.len() == t.params.len() => {
                for (formal, actual) in t.params.iter().zip(&params) {
                    if !formal.accepts_in_scope(actual, scope) {
                        return Err(source.error(&format!(
                            "type argument {} does not satisfy the class bound on {}",
                            actual, formal.name
                        )));
                    }
                }
                Ok(AcornType::Data(
                    Class::new(t.class.module_id, t.class.name),
                    params,
                ))
            }
            Self::Unresolved(t) => Err(source.error(&format!(
                "type {} expects {} parameters, but got {}",
                t.class.name,
                t.params.len(),
                params.len()
            ))),
        }
    }
}

/// An uncurried signature with at least one parameter.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct FunctionType {
    pub arg_types: Vec<AcornType>,
    pub return_type: Box<AcornType>,
}

impl fmt::Display for FunctionType {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let lhs = if self.arg_types.len() == 1 {
            let argument = &self.arg_types[0];
            if argument.is_functional() {
                format!("({})", argument)
            } else {
                argument.to_string()
            }
        } else {
            format!("({})", AcornType::types_to_str(&self.arg_types))
        };
        write!(f, "{} -> {}", lhs, self.return_type)
    }
}

impl FunctionType {
    /// Flatten any function result into the argument list.
    fn new(arg_types: Vec<AcornType>, return_type: AcornType) -> FunctionType {
        assert!(arg_types.len() > 0);
        if let AcornType::Function(ftype) = return_type {
            // Normalize function types by un-currying.
            let combined_args = arg_types
                .into_iter()
                .chain(ftype.arg_types.into_iter())
                .collect();
            FunctionType {
                arg_types: combined_args,
                return_type: ftype.return_type,
            }
        } else {
            FunctionType {
                arg_types,
                return_type: Box::new(return_type),
            }
        }
    }

    /// Drop a prefix, leaving at least one argument.
    fn remove_args(&self, remove_args: usize) -> FunctionType {
        assert!(remove_args < self.arg_types.len());
        FunctionType {
            arg_types: self.arg_types[remove_args..].to_vec(),
            return_type: self.return_type.clone(),
        }
    }

    /// The type after applying this function to a certain number of arguments.
    /// Panics if the application is invalid.
    pub fn applied_type(&self, num_args: usize) -> AcornType {
        if num_args > self.arg_types.len() {
            panic!(
                "Can't apply function type {:?} taking {} args to {} args",
                self,
                self.arg_types.len(),
                num_args
            );
        }
        if num_args == self.arg_types.len() {
            *self.return_type.clone()
        } else {
            AcornType::Function(self.remove_args(num_args))
        }
    }
}

/// A typeclass is identified by its defining module and name.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Typeclass {
    pub module_id: ModuleId,
    pub name: String,
}

/// Compatibility spelling for callers using the original public type name.
pub type TypeClass = Typeclass;

/// A complete formal parameter keeps its canonical class even when it is phantom.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct TypeParam {
    pub name: String,
    pub typeclass: Option<Typeclass>,
}

impl fmt::Display for TypeParam {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.typeclass {
            Some(class) => write!(f, "{}: {}", self.name, class.name),
            None => write!(f, "{}", self.name),
        }
    }
}

impl TypeParam {
    /// Display the parameters and their bounds in declaration order.
    pub fn params_to_str(params: &[TypeParam]) -> String {
        use std::fmt::Write;
        let mut result = String::from("<");
        for (index, param) in params.iter().enumerate() {
            if index > 0 {
                result.push_str(", ");
            }
            write!(result, "{}", param).expect("writing to a String cannot fail");
        }
        result.push('>');
        result
    }

    pub fn unconstrained(name: &str) -> Self {
        Self {
            name: name.to_string(),
            typeclass: None,
        }
    }

    pub fn accepts(&self, actual: &AcornType) -> bool {
        self.accepts_in_scope(actual, &ProofScope::default())
    }

    /// Check a parameter bound using the visible concrete instances and canonical class identities.
    pub fn accepts_in_scope(&self, actual: &AcornType, scope: &ProofScope) -> bool {
        match &self.typeclass {
            None => true,
            Some(class) => match actual {
                AcornType::Variable(param) | AcornType::Arbitrary(param) => {
                    param.typeclass.as_ref() == Some(class)
                }
                AcornType::Data(data, actuals) if actuals.is_empty() => {
                    scope.has_class_membership(data, class)
                }
                _ => false,
            },
        }
    }
}

/// Every AcornValue has an AcornType.
/// This is the "richer" form of a type. The environment uses these types; the prover uses ids.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum AcornType {
    /// Nothing can ever be the empty type.
    Empty,

    /// Booleans are special
    Bool,

    /// Data identity includes its defining module, name, and ordered type arguments.
    Data(Class, Vec<AcornType>),

    /// Function types are defined by their inputs and output.
    Function(FunctionType),

    /// A parameter in a generic signature. For instance, callers of
    /// `reverse_twice<T>(list: List<T>)` can choose a type for `T`.
    Variable(TypeParam),

    /// A parameter held fixed in a proof. Inside `reverse_twice`, the proof
    /// may use only the properties guaranteed by the declared bound on `T`.
    Arbitrary(TypeParam),
}

impl AcornType {
    /// A bound authorizes attribute syntax on a formal or a fixed proof type.
    pub fn as_typeclass_representative(&self) -> Option<&Typeclass> {
        match self {
            Self::Variable(p) | Self::Arbitrary(p) => p.typeclass.as_ref(),
            _ => None,
        }
    }

    /// Exact equality only: generic substitution and bound checking happen separately.
    pub fn check_eq(
        &self,
        expected: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<()> {
        if let Some(expected) = expected {
            if expected != self {
                return Err(
                    source.error(&format!("expected type {}, but this is {}", expected, self))
                );
            }
        }
        Ok(())
    }

    /// Create the type, in non-curried form, for a function with the given arguments and return type.
    /// arg_types can be empty.
    pub fn functional(arg_types: Vec<AcornType>, return_type: AcornType) -> AcornType {
        if arg_types.is_empty() {
            return_type
        } else {
            AcornType::Function(FunctionType::new(arg_types, return_type))
        }
    }

    /// Compatibility entry point for callers using the original constructor name.
    pub fn new_functional(arg_types: Vec<AcornType>, return_type: AcornType) -> AcornType {
        Self::functional(arg_types, return_type)
    }

    /// Whether this type contains the named generic variable.

    /// Visit substitutable parameters, including nested function and family arguments.
    pub fn all_type_variables(&self, check: &impl Fn(&TypeParam) -> bool) -> bool {
        match self {
            Self::Variable(param) => check(param),
            Self::Data(_, actuals) => actuals.iter().all(|ty| ty.all_type_variables(check)),
            Self::Function(f) => {
                f.arg_types.iter().all(|ty| ty.all_type_variables(check))
                    && f.return_type.all_type_variables(check)
            }
            Self::Empty | Self::Bool | Self::Arbitrary(_) => true,
        }
    }

    pub fn has_type_variable(&self, name: &str) -> bool {
        !self.all_type_variables(&|param| param.name != name)
    }

    /// Whether this type refers to the other type.
    /// For example, `(Nat, Int) -> Rat` refers to all three types.
    pub fn refers_to(&self, module_id: ModuleId, name: &str) -> bool {
        if self.equals_data_type(module_id, name) {
            return true;
        }
        match self {
            AcornType::Data(_, actuals) => actuals.iter().any(|t| t.refers_to(module_id, name)),
            AcornType::Function(function_type) => {
                for arg_type in &function_type.arg_types {
                    if arg_type.refers_to(module_id, name) {
                        return true;
                    }
                }
                function_type.return_type.refers_to(module_id, name)
            }
            _ => false,
        }
    }

    /// Create the type you get when you apply this type to the given type.
    /// Panics if the application is invalid.
    /// Does partial application.
    pub fn apply(&self, arg_type: &AcornType) -> AcornType {
        if let AcornType::Function(function_type) = self {
            assert_eq!(function_type.arg_types[0], *arg_type);
            function_type.applied_type(1)
        } else {
            panic!("Can't apply {:?} to {:?}", self, arg_type);
        }
    }

    /// A normalized type is something the theorem prover can use.
    pub fn is_normalized(&self) -> bool {
        match self {
            AcornType::Function(function_type) => {
                if function_type.arg_types.len() == 0 {
                    // A function type with no arguments, not normal
                    return false;
                }
                for arg_type in &function_type.arg_types {
                    if !arg_type.is_normalized() {
                        return false;
                    }
                }
                if function_type.return_type.is_functional() {
                    // A function type with a function return type, not normal
                    return false;
                }
                function_type.return_type.is_normalized()
            }
            AcornType::Bool => true,
            AcornType::Data(_, actuals) => actuals.iter().all(AcornType::is_normalized),
            AcornType::Variable(..) => {
                // Type variables should be monomorphized before passing them the prover
                false
            }
            AcornType::Empty => true,
            AcornType::Arbitrary(..) => true,
        }
    }

    pub fn equals_data_type(&self, data_type_module_id: ModuleId, data_type_name: &str) -> bool {
        match self {
            AcornType::Data(Class { module_id, name }, _) => {
                *module_id == data_type_module_id && name == data_type_name
            }
            _ => false,
        }
    }

    /// Format a comma-separated list of types.
    pub fn types_to_str(types: &[AcornType]) -> String {
        let mut result = String::new();
        for (i, acorn_type) in types.iter().enumerate() {
            if i > 0 {
                result.push_str(", ");
            }
            result.push_str(&format!("{}", acorn_type));
        }
        result
    }

    /// Format binder names and types with indices starting at the current stack size.
    pub fn decs_to_str(dec_types: &Vec<AcornType>, stack_size: usize) -> String {
        let mut result = String::new();
        for (i, dec_type) in dec_types.iter().enumerate() {
            if i > 0 {
                result.push_str(", ");
            }
            result.push_str(&format!("x{}: {}", i + stack_size, dec_type));
        }
        result
    }

    /// parametrize should only be called on concrete types.
    /// It replaces only the named local data types or arbitrary parameters.
    /// Enclosing arbitrary types stay fixed when exporting an inner proof scope.
    pub fn parametrize(&self, module_id: ModuleId, type_names: &[String]) -> AcornType {
        match self {
            AcornType::Arbitrary(param) if type_names.contains(&param.name) => {
                AcornType::Variable(param.clone())
            }
            AcornType::Function(function_type) => AcornType::functional(
                function_type
                    .arg_types
                    .iter()
                    .map(|t| t.parametrize(module_id, type_names))
                    .collect(),
                function_type.return_type.parametrize(module_id, type_names),
            ),
            AcornType::Data(
                Class {
                    module_id: ns,
                    name,
                },
                actuals,
            ) => {
                if *ns == module_id && actuals.is_empty() && type_names.contains(name) {
                    AcornType::Variable(crate::acorn_type::TypeParam {
                        name: name.clone(),
                        typeclass: None,
                    })
                } else {
                    AcornType::Data(
                        Class::new(*ns, name.clone()),
                        actuals
                            .iter()
                            .map(|t| t.parametrize(module_id, type_names))
                            .collect(),
                    )
                }
            }
            _ => self.clone(),
        }
    }

    /// Substitute by name. Check bounds before calling this method, while they are still visible.
    pub fn instantiate(&self, params: &[(String, AcornType)]) -> AcornType {
        match self {
            AcornType::Data(
                Class {
                    module_id: module,
                    name,
                },
                actuals,
            ) => AcornType::Data(
                Class::new(*module, name.clone()),
                actuals.iter().map(|t| t.instantiate(params)).collect(),
            ),
            AcornType::Variable(param) => {
                for (param_name, param_type) in params {
                    if &param.name == param_name {
                        return param_type.clone();
                    }
                }
                self.clone()
            }
            AcornType::Function(function_type) => AcornType::functional(
                function_type
                    .arg_types
                    .iter()
                    .map(|t| t.instantiate(params))
                    .collect(),
                function_type.return_type.instantiate(params),
            ),
            _ => self.clone(),
        }
    }

    /// Match against a specialization without assuming any concrete memberships.
    /// Discard the partial mapping on failure.
    pub fn match_instance(
        &self,
        specialized: &AcornType,
        mapping: &mut HashMap<String, AcornType>,
    ) -> bool {
        self.match_instance_in_scope(specialized, mapping, &ProofScope::default())
    }

    /// Extend the mapping while checking bounds and repeated variables against the same scope.
    pub fn match_instance_in_scope(
        &self,
        specialized: &AcornType,
        mapping: &mut HashMap<String, AcornType>,
        scope: &ProofScope,
    ) -> bool {
        match (self, specialized) {
            (
                AcornType::Data(
                    Class {
                        module_id: module,
                        name,
                    },
                    actuals,
                ),
                AcornType::Data(
                    Class {
                        module_id: other_module,
                        name: other_name,
                    },
                    other_actuals,
                ),
            ) => {
                module == other_module
                    && name == other_name
                    && actuals.len() == other_actuals.len()
                    && actuals
                        .iter()
                        .zip(other_actuals)
                        .all(|(a, b)| a.match_instance_in_scope(b, mapping, scope))
            }
            (AcornType::Variable(param), _) => {
                if !param.accepts_in_scope(specialized, scope) {
                    return false;
                }
                if let Some(t) = mapping.get(&param.name) {
                    // This parametric type is already mapped
                    return t == specialized;
                }
                mapping.insert(param.name.clone(), specialized.clone());
                true
            }
            (AcornType::Function(f), AcornType::Function(g)) => {
                if f.arg_types.len() != g.arg_types.len() {
                    return false;
                }
                if !f
                    .return_type
                    .match_instance_in_scope(&g.return_type, mapping, scope)
                {
                    return false;
                }
                for (f_arg_type, g_arg_type) in f.arg_types.iter().zip(&g.arg_types) {
                    if !f_arg_type.match_instance_in_scope(g_arg_type, mapping, scope) {
                        return false;
                    }
                }
                true
            }
            _ => self == specialized,
        }
    }

    /// Show the required interface instead of a hidden inference variable.
    /// Keep Display unchanged for source rendering and named parameters.
    pub(crate) fn diagnostic_name(&self) -> String {
        match self {
            Self::Variable(param) => param
                .typeclass
                .as_ref()
                .map_or_else(|| "*".to_owned(), |class| class.name.clone()),
            _ => self.to_string(),
        }
    }

    /// A type is generic if it has any type variables within it.
    pub fn is_generic(&self) -> bool {
        match self {
            AcornType::Bool | AcornType::Empty | AcornType::Arbitrary(..) => false,
            AcornType::Data(_, actuals) => actuals.iter().any(AcornType::is_generic),
            AcornType::Variable(..) => true,
            AcornType::Function(ftype) => {
                for arg_type in &ftype.arg_types {
                    if arg_type.is_generic() {
                        return true;
                    }
                }
                ftype.return_type.is_generic()
            }
        }
    }

    /// Converts all type variables to arbitrary types.
    pub fn to_arbitrary(&self) -> AcornType {
        match self {
            AcornType::Data(
                Class {
                    module_id: module,
                    name,
                },
                actuals,
            ) => AcornType::Data(
                Class::new(*module, name.clone()),
                actuals.iter().map(AcornType::to_arbitrary).collect(),
            ),
            AcornType::Variable(param) => AcornType::Arbitrary(param.clone()),
            AcornType::Function(ftype) => AcornType::functional(
                ftype.arg_types.iter().map(|t| t.to_arbitrary()).collect(),
                ftype.return_type.to_arbitrary(),
            ),
            _ => self.clone(),
        }
    }

    /// Make only the selected complete arbitrary descriptors generic.
    /// A same-spelled parameter with another canonical bound remains fixed.
    pub fn genericize(&self, params: &[TypeParam]) -> AcornType {
        self.genericize_selected(Some(params))
    }

    /// Converts arbitrary types back to generic parameters.
    pub fn to_generic(&self) -> AcornType {
        self.genericize_selected(None)
    }

    pub(crate) fn genericize_selected(&self, params: Option<&[TypeParam]>) -> AcornType {
        match self {
            AcornType::Arbitrary(param)
                if params.is_none_or(|selection| selection.contains(param)) =>
            {
                AcornType::Variable(param.clone())
            }
            AcornType::Data(class, actuals) => AcornType::Data(
                class.clone(),
                actuals
                    .iter()
                    .map(|t| t.genericize_selected(params))
                    .collect(),
            ),
            AcornType::Function(ftype) => AcornType::functional(
                ftype
                    .arg_types
                    .iter()
                    .map(|t| t.genericize_selected(params))
                    .collect(),
                ftype.return_type.genericize_selected(params),
            ),
            _ => self.clone(),
        }
    }

    /// Check before substitution can erase the original class requirements.
    pub fn accepts_substitution(&self, substitutions: &HashMap<String, AcornType>) -> bool {
        self.accepts_substitution_in_scope(substitutions, &ProofScope::default())
    }

    pub fn accepts_substitution_in_scope(
        &self,
        substitutions: &HashMap<String, AcornType>,
        scope: &ProofScope,
    ) -> bool {
        match self {
            Self::Variable(param) => substitutions
                .get(&param.name)
                .is_none_or(|actual| param.accepts_in_scope(actual, scope)),
            Self::Data(_, actuals) => actuals
                .iter()
                .all(|t| t.accepts_substitution_in_scope(substitutions, scope)),
            Self::Function(function) => {
                function
                    .arg_types
                    .iter()
                    .all(|t| t.accepts_substitution_in_scope(substitutions, scope))
                    && function
                        .return_type
                        .accepts_substitution_in_scope(substitutions, scope)
            }
            _ => true,
        }
    }

    pub fn has_typeclass_bound(&self) -> bool {
        match self {
            AcornType::Variable(param) | AcornType::Arbitrary(param) => param.typeclass.is_some(),
            AcornType::Data(_, actuals) => actuals.iter().any(Self::has_typeclass_bound),
            AcornType::Function(function) => {
                function.arg_types.iter().any(Self::has_typeclass_bound)
                    || function.return_type.has_typeclass_bound()
            }
            _ => false,
        }
    }

    /// Check for fixed parameters anywhere in the type.
    pub fn has_arbitrary(&self) -> bool {
        match self {
            AcornType::Arbitrary(..) => true,
            AcornType::Function(f) => {
                f.arg_types.iter().any(AcornType::has_arbitrary) || f.return_type.has_arbitrary()
            }
            AcornType::Data(_, actuals) => actuals.iter().any(AcornType::has_arbitrary),
            _ => false,
        }
    }

    pub fn has_generic(&self) -> bool {
        self.is_generic()
    }

    /// Return whether this type takes arguments.
    pub fn is_functional(&self) -> bool {
        match self {
            AcornType::Function(_) => true,
            _ => false,
        }
    }
}

impl fmt::Display for AcornType {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            AcornType::Bool => write!(f, "Bool"),
            AcornType::Data(Class { module_id: _, name }, actuals) => {
                write!(f, "{}", name)?;
                if !actuals.is_empty() {
                    write!(f, "<{}>", AcornType::types_to_str(actuals))?;
                }
                Ok(())
            }
            AcornType::Function(function_type) => write!(f, "{}", function_type),
            AcornType::Empty => write!(f, "empty"),
            AcornType::Variable(param) | AcornType::Arbitrary(param) => {
                write!(f, "{}", param.name)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generic_variables_become_fixed_arbitrary_types_for_proofs() {
        let generic = AcornType::Variable(crate::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: None,
        });
        let signature = AcornType::new_functional(vec![generic.clone()], generic.clone());
        assert!(!signature.is_normalized());
        assert!(signature.is_generic());
        let fixed = signature.to_arbitrary();
        assert!(fixed.is_normalized());
        assert!(!fixed.is_generic());
        assert_eq!(fixed.instantiate(&[("T".into(), AcornType::Bool)]), fixed);
        assert_eq!(
            signature.instantiate(&[("T".into(), AcornType::Bool)]),
            AcornType::new_functional(vec![AcornType::Bool], AcornType::Bool)
        );
    }

    #[test]
    fn typeclass_identity_and_arbitrary_conversion_preserve_the_module() {
        let class = TypeClass {
            module_id: 2,
            name: "Ordered".into(),
        };
        let other_class = TypeClass {
            module_id: 3,
            name: "Ordered".into(),
        };
        let variable = AcornType::Variable(crate::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        });
        assert_ne!(
            variable,
            AcornType::Variable(crate::acorn_type::TypeParam {
                name: "T".into(),
                typeclass: Some(other_class)
            })
        );
        assert_eq!(
            variable.to_arbitrary(),
            AcornType::Arbitrary(crate::acorn_type::TypeParam {
                name: "T".into(),
                typeclass: Some(class)
            })
        );
        let AcornType::Variable(param) = &variable else {
            unreachable!()
        };
        assert_eq!(param.to_string(), "T: Ordered");
        assert_eq!(variable.to_string(), "T");
        assert_eq!(variable.to_arbitrary().to_string(), "T");
    }
}
