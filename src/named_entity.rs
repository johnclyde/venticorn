use crate::acorn_type::{AcornType, PotentialType, Typeclass, UnresolvedType};
use crate::acorn_value::AcornValue;
use crate::compilation::{self, ErrorSource};
use crate::module::ModuleId;
use crate::potential_value::PotentialValue;
use crate::unresolved_constant::UnresolvedConstant;

// A name can refer to any of these things.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum NamedEntity {
    Value(AcornValue),
    Type(AcornType),
    Module(ModuleId),
    Typeclass(Typeclass),
    Instance(ModuleId, String),
    Unresolved(UnresolvedConstant),
    UnresolvedType(UnresolvedType),
}

impl From<PotentialType> for NamedEntity {
    fn from(ty: PotentialType) -> Self {
        match ty {
            PotentialType::Resolved(ty) => Self::Type(ty),
            PotentialType::Unresolved(ty) => Self::UnresolvedType(ty),
        }
    }
}

impl NamedEntity {
    pub(crate) fn new(value: PotentialValue) -> Self {
        match value {
            PotentialValue::Unresolved(unresolved) => NamedEntity::Unresolved(unresolved),
            PotentialValue::Resolved(value) => NamedEntity::Value(value),
        }
    }

    pub(crate) fn expect_potential_value(
        self,
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<PotentialValue> {
        match self {
            NamedEntity::Unresolved(unresolved) => Ok(PotentialValue::Unresolved(unresolved)),
            entity => Ok(PotentialValue::Resolved(
                entity.expect_value(expected_type, source)?,
            )),
        }
    }

    pub(crate) fn expect_value(
        self,
        expected_type: Option<&AcornType>,
        source: &dyn ErrorSource,
    ) -> compilation::Result<AcornValue> {
        match self {
            NamedEntity::Unresolved(unresolved) => Err(source.error(&format!(
                "value {} requires type arguments",
                unresolved.global_name().local_name
            ))),
            NamedEntity::Value(value) => {
                value.check_type(expected_type, source)?;
                Ok(value)
            }
            NamedEntity::Type(_) | NamedEntity::UnresolvedType(_) => {
                Err(source.error("name refers to a type but we expected a value"))
            }
            NamedEntity::Module(_) => {
                Err(source.error("name refers to a module but we expected a value"))
            }
            NamedEntity::Typeclass(_) => {
                Err(source.error("name refers to a typeclass but we expected a value"))
            }
            NamedEntity::Instance(..) => Err(source.error("instance namespace is not a value")),
        }
    }

    pub(crate) fn expect_type(self, source: &dyn ErrorSource) -> compilation::Result<AcornType> {
        match self {
            NamedEntity::Unresolved(unresolved) => Err(source.error(&format!(
                "value {} requires type arguments",
                unresolved.global_name().local_name
            ))),
            NamedEntity::Value(_) => {
                Err(source.error("name refers to a value but we expected a type"))
            }
            NamedEntity::Type(t) => Ok(t),
            NamedEntity::UnresolvedType(t) => Err(source.error(&format!(
                "type {} requires {} type parameters",
                t.datatype.name,
                t.params.len()
            ))),
            NamedEntity::Module(_) => {
                Err(source.error("name refers to a module but we expected a type"))
            }
            NamedEntity::Typeclass(_) => {
                Err(source.error("name refers to a typeclass but we expected a type"))
            }
            NamedEntity::Instance(..) => Err(source.error("instance namespace is not a type")),
        }
    }
}

impl std::fmt::Display for NamedEntity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Value(value) => write!(f, "{value}: {}", value.get_type()),
            Self::Type(ty) => write!(f, "type {ty}"),
            Self::Module(_) => f.write_str("module"),
            Self::Typeclass(class) => write!(f, "typeclass {}", class.name),
            Self::Instance(_, scope) => write!(f, "instance {scope}"),
            Self::Unresolved(decl) => write!(f, "{}: {}", decl.global_name(), decl.generic_type),
            Self::UnresolvedType(ty) => write!(f, "type {}", ty.datatype.name),
        }
    }
}
