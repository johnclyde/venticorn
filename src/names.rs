// Modified for Venticorn.
use std::fmt;

use crate::acorn_type::{Datatype, Typeclass};
use crate::module::ModuleId;

/// How a constant is named in its defining module.
///
/// Instance identity includes the canonical class, even when its displayed name
/// is also used by a different imported class.
#[derive(Hash, Debug, Eq, PartialEq, Clone, PartialOrd, Ord)]
pub enum LocalName {
    /// Private witness allocated during normalization. Its spelling is diagnostic.
    Synthetic(crate::atom::AtomId),
    Unqualified(String),
    /// An attribute of a local data type or typeclass.
    Attribute(String, String),
    /// A member of one closed receiver type, including all module identities.
    Specialized(Box<crate::acorn_type::AcornType>, String),
    /// Canonical typeclass, attribute, and local concrete target name.
    Instance(Typeclass, String, String),
}

// Borrowed compatibility inputs retain the exact structured identity.
impl From<&LocalName> for LocalName {
    fn from(name: &LocalName) -> Self {
        name.clone()
    }
}

impl fmt::Display for LocalName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LocalName::Synthetic(id) => write!(f, "s{id}"),
            LocalName::Unqualified(name) => write!(f, "{}", name),
            LocalName::Attribute(class, attr) => write!(f, "{}.{}", class, attr),
            LocalName::Specialized(ty, member) => write!(f, "{ty}.{member}"),
            LocalName::Instance(class, attr, target) => {
                write!(f, "{}.{}.{}", target, class.name, attr)
            }
        }
    }
}

impl LocalName {
    // Compatibility for old raw constructors: only an exact one-dot member is classified.
    // A multi-part spelling cannot establish a canonical instance class owner.
    pub(crate) fn from_legacy(name: &str) -> Self {
        if let Some((owner, member)) = name.split_once('.') {
            if !owner.is_empty() && !member.is_empty() && !member.contains('.') {
                return Self::attribute(owner, member);
            }
        }
        Self::unqualified(name)
    }

    pub fn unqualified(name: &str) -> Self {
        Self::Unqualified(name.to_string())
    }

    pub fn attribute(class: &str, attr: &str) -> Self {
        Self::Attribute(class.to_string(), attr.to_string())
    }

    pub fn instance(class: &Typeclass, attr: &str, target: &str) -> Self {
        Self::Instance(class.clone(), attr.to_string(), target.to_string())
    }

    /// Return syntax components for a simple name without guessing an instance owner.
    /// Instance names require the caller to validate their registered canonical scope.
    pub fn name_chain(&self) -> Option<Vec<&str>> {
        match self {
            Self::Unqualified(name) if !name.contains('.') => Some(vec![name]),
            Self::Attribute(owner, member) if !owner.contains('.') && !member.contains('.') => {
                Some(vec![owner, member])
            }
            _ => None,
        }
    }

    pub fn is_qualified(&self) -> bool {
        !matches!(self, Self::Unqualified(_))
    }

    /// Borrow a simple owner and member. An instance has a separate class identity.
    pub fn as_attribute(&self) -> Option<(&str, &str)> {
        match self {
            Self::Attribute(class, attr) => Some((class, attr)),
            _ => None,
        }
    }
}

/// A constant's defining module together with its structured local identity.
#[derive(Hash, Debug, Eq, PartialEq, Clone, PartialOrd, Ord)]
pub struct GlobalName {
    pub module_id: ModuleId,
    pub local_name: LocalName,
}

impl fmt::Display for GlobalName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.local_name.fmt(f)
    }
}

impl GlobalName {
    pub(crate) fn synthetic_id(&self) -> Option<crate::atom::AtomId> {
        match self.local_name {
            LocalName::Synthetic(id) if self.module_id == ModuleId::UNUSED => Some(id),
            _ => None,
        }
    }

    pub(crate) fn synthetic(id: crate::atom::AtomId) -> Self {
        Self::new(ModuleId::UNUSED, LocalName::Synthetic(id))
    }

    /// Reject both malformed reserved names and witnesses with a forged owner
    /// at any boundary accepting ordinary declarations.
    pub(crate) fn is_internal(&self) -> bool {
        self.module_id == ModuleId::UNUSED || matches!(self.local_name, LocalName::Synthetic(_))
    }

    /// The module that declared the constant, including an extension's own module.
    pub(crate) fn declaring_module(&self) -> ModuleId {
        self.module_id
    }

    /// Name an ordinary declaration without interpreting its spelling as a path.
    pub(crate) fn unqualified(module_id: ModuleId, name: String) -> Self {
        Self::new(module_id, LocalName::Unqualified(name))
    }

    /// The declaring module of a data member may differ from its receiver's module.
    pub(crate) fn datatype_attribute(module: ModuleId, datatype: &Datatype, member: &str) -> Self {
        Self::new(module, LocalName::attribute(&datatype.name, member))
    }

    pub(crate) fn typeclass_attribute(class: &Typeclass, member: &str) -> Self {
        Self::owned_typeclass_attribute(class.clone(), member.to_owned())
    }

    /// Move the owner and member into a specialization without cloning either string.
    pub(crate) fn owned_typeclass_attribute(class: Typeclass, member: String) -> Self {
        Self::new(class.module_id, LocalName::Attribute(class.name, member))
    }

    /// Borrow the full identity without constructing a second qualified name.
    pub(crate) fn attribute_parts(&self) -> Option<(ModuleId, &str, &str)> {
        let (owner, member) = self.local_name.as_attribute()?;
        Some((self.module_id, owner, member))
    }

    /// A constructor can only take its arguments from the family that owns it.
    pub fn is_attribute_of(&self, datatype: &Datatype) -> bool {
        matches!(self.attribute_parts(), Some((module, owner, _))
            if module == datatype.module_id && owner == datatype.name)
    }

    /// Match both parts of a typeclass identity before borrowing its member.
    pub fn as_typeclass_attribute(&self, class: &Typeclass) -> Option<&str> {
        let (module, owner, member) = self.attribute_parts()?;
        (module == class.module_id && owner == class.name).then_some(member)
    }

    /// Compatibility constructor for callers of the former ConstantKey adapter.
    pub fn from_name(name: Self) -> Self {
        name
    }

    pub fn new(module_id: ModuleId, local_name: LocalName) -> Self {
        Self {
            module_id,
            local_name,
        }
    }
}

/// Complete identity of an implementation relationship's member.
/// For `Ring.add<Int>`, retain the canonical owners of both `Ring` and `Int`.
#[derive(Hash, Debug, Eq, PartialEq, Clone, PartialOrd, Ord)]
pub struct InstanceName {
    /// The canonical typeclass, such as `Ring`.
    pub typeclass: Typeclass,
    /// The implemented member, such as `add`.
    pub attribute: String,
    /// The canonical concrete type, such as `Int`.
    pub datatype: Datatype,
}

impl fmt::Display for InstanceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}.{}.{}",
            self.datatype.name, self.typeclass.name, self.attribute
        )
    }
}

/// The declaration form that introduces a name into an environment.
/// Converting it to a value identity does not grant instance membership.
#[derive(Hash, Debug, Eq, PartialEq, Clone, PartialOrd, Ord)]
pub enum DefinedName {
    /// A source declaration with an explicit defining module.
    Constant(GlobalName),
    /// A relative name supplied by a caller in the current scope.
    Local(LocalName),
    Instance(InstanceName),
}

impl From<GlobalName> for DefinedName {
    fn from(name: GlobalName) -> Self {
        Self::Constant(name)
    }
}

impl DefinedName {
    pub fn unqualified(name: &str) -> Self {
        Self::Local(LocalName::unqualified(name))
    }

    pub fn attribute(owner: &str, member: &str) -> Self {
        Self::Local(LocalName::attribute(owner, member))
    }

    pub fn instance(class: &Typeclass, member: &str, target: Datatype) -> Self {
        Self::Instance(InstanceName {
            typeclass: class.clone(),
            attribute: member.to_owned(),
            datatype: target,
        })
    }

    fn is_witness(&self) -> bool {
        matches!(
            self,
            Self::Local(LocalName::Synthetic(_))
                | Self::Constant(GlobalName {
                    local_name: LocalName::Synthetic(_),
                    ..
                })
        )
    }

    pub fn is_instance(&self) -> bool {
        matches!(
            self,
            Self::Instance(..)
                | Self::Local(LocalName::Instance(..))
                | Self::Constant(GlobalName {
                    local_name: LocalName::Instance(..),
                    ..
                })
        )
    }

    /// Borrow an ordinary declaration name without treating an instance as one.
    pub fn as_local(&self) -> Option<&LocalName> {
        if self.is_instance() || self.is_witness() {
            return None;
        }
        match self {
            Self::Local(name)
            | Self::Constant(GlobalName {
                local_name: name, ..
            }) => Some(name),
            Self::Instance(..) => None,
        }
    }

    /// Return an ordinary declaration name without treating an instance as one.
    pub fn to_local(self) -> Option<LocalName> {
        if self.is_instance() || self.is_witness() {
            return None;
        }
        match self {
            Self::Local(name)
            | Self::Constant(GlobalName {
                local_name: name, ..
            }) => Some(name),
            Self::Instance(..) => None,
        }
    }

    /// Consume a declaration only in its canonical target's defining module.
    pub fn into_identity_in(self, module: ModuleId) -> Result<LocalName, &'static str> {
        if self.is_witness() {
            return Err("a witness is not a declaration");
        }
        if let Self::Constant(name) = &self {
            if name.declaring_module() != module {
                return Err("constant declaration belongs to a different module");
            }
        }
        if let Self::Instance(name) = &self {
            if name.datatype.module_id != module {
                return Err("instance declaration target belongs to a different module");
            }
        }
        Ok(self.into_identity())
    }

    /// Extract the local identity; declaration admission uses `into_identity_in`
    /// to check the target owner before attaching the containing module.
    pub fn into_identity(self) -> LocalName {
        match self {
            Self::Local(name)
            | Self::Constant(GlobalName {
                local_name: name, ..
            }) => name,
            Self::Instance(name) => {
                LocalName::Instance(name.typeclass, name.attribute, name.datatype.name)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn witness_identity_cannot_be_recovered_from_user_spelling() {
        let generated = LocalName::Synthetic(0);
        let user = LocalName::unqualified("s0");
        assert_eq!(generated.to_string(), user.to_string());
        assert_ne!(generated, user);
        let global = GlobalName::synthetic(0);
        let defined = DefinedName::from(global.clone());
        assert_eq!(defined, DefinedName::Constant(global));
        assert!(defined.to_local().is_none());
        assert!(generated.name_chain().is_none());
        let declaration = DefinedName::Local(generated);
        assert!(declaration.as_local().is_none());
        assert!(declaration
            .into_identity_in(ModuleId::FIRST_NORMAL)
            .is_err());
    }

    #[test]
    fn member_constructors_preserve_the_declaration_module() {
        let data = Datatype::new(ModuleId(12), "Thing".into());
        let bound = Typeclass {
            module_id: ModuleId(14),
            name: "Thing".into(),
        };
        let extension = GlobalName::datatype_attribute(ModuleId(13), &data, "step");
        assert_eq!(
            extension.attribute_parts(),
            Some((ModuleId(13), "Thing", "step"))
        );
        assert_ne!(extension, GlobalName::typeclass_attribute(&bound, "step"));
        assert_ne!(
            extension,
            GlobalName::unqualified(ModuleId(13), "Thing.step".into())
        );
    }

    #[test]
    fn conversion_preserves_extension_ownership_and_instance_boundaries() {
        let receiver = Datatype::new(ModuleId(3), "State".into());
        let name = GlobalName::datatype_attribute(ModuleId(4), &receiver, "flag");
        let declaration = DefinedName::from(name.clone());
        assert_eq!(declaration.as_local(), Some(&name.local_name));
        assert!(declaration.clone().into_identity_in(ModuleId(3)).is_err());
        assert_eq!(
            declaration.into_identity_in(ModuleId(4)),
            Ok(name.local_name)
        );
        let bound = Typeclass {
            module_id: ModuleId(7),
            name: "Marked".into(),
        };
        let implementation =
            GlobalName::new(ModuleId(4), LocalName::instance(&bound, "flag", "State"));
        let implementation = DefinedName::from(implementation);
        assert!(implementation.is_instance());
        assert!(implementation.as_local().is_none());
        assert!(implementation.to_local().is_none());
    }

    #[test]
    fn same_spelling_in_two_modules_cannot_rebind_a_declaration() {
        let local = DefinedName::Constant(GlobalName::unqualified(ModuleId(3), "flag".into()));
        let imported = DefinedName::Constant(GlobalName::unqualified(ModuleId(4), "flag".into()));
        assert_ne!(local, imported);
        assert_eq!(
            local.into_identity_in(ModuleId(3)),
            Ok(LocalName::unqualified("flag"))
        );
        assert!(imported.into_identity_in(ModuleId(3)).is_err());
    }

    #[test]
    fn declaration_forms_preserve_exact_value_identities() {
        assert_eq!(
            DefinedName::unqualified("value").into_identity(),
            LocalName::unqualified("value")
        );
        assert_eq!(
            DefinedName::attribute("Item", "value").into_identity(),
            LocalName::attribute("Item", "value")
        );
        let first = Typeclass {
            module_id: ModuleId(3),
            name: "Marked".into(),
        };
        let other = Typeclass {
            module_id: ModuleId(4),
            name: "Marked".into(),
        };
        let implementation =
            DefinedName::instance(&first, "flag", Datatype::new(ModuleId(5), "State".into()))
                .into_identity();
        assert_eq!(implementation, LocalName::instance(&first, "flag", "State"));
        assert_ne!(
            implementation,
            DefinedName::instance(&other, "flag", Datatype::new(ModuleId(5), "State".into()))
                .into_identity()
        );
        assert_ne!(implementation, LocalName::attribute("Marked", "flag"));
        assert_ne!(implementation, LocalName::unqualified("State.Marked.flag"));
    }

    #[test]
    fn ordinary_declaration_projection_excludes_instances() {
        assert_eq!(
            DefinedName::unqualified("value").to_local(),
            Some(LocalName::unqualified("value"))
        );
        assert_eq!(
            DefinedName::attribute("Item", "value").to_local(),
            Some(LocalName::attribute("Item", "value"))
        );
        let class = Typeclass {
            module_id: ModuleId(3),
            name: "Marked".into(),
        };
        assert_eq!(
            DefinedName::instance(&class, "flag", Datatype::new(ModuleId(5), "State".into()))
                .to_local(),
            None
        );
    }

    #[test]
    fn wrapped_instance_names_do_not_become_ordinary_declarations() {
        let class = Typeclass {
            module_id: ModuleId(3),
            name: "Marked".into(),
        };
        let name = LocalName::instance(&class, "flag", "State");
        let declaration = DefinedName::Local(name.clone());
        assert!(declaration.is_instance());
        assert_eq!(declaration.clone().to_local(), None);
        assert_eq!(declaration.into_identity(), name);
        let ordinary = DefinedName::Local(LocalName::attribute("State", "flag"));
        assert!(!ordinary.is_instance());
        assert_eq!(
            ordinary.to_local(),
            Some(LocalName::attribute("State", "flag"))
        );
    }

    #[test]
    fn instance_declarations_check_canonical_target_ownership() {
        let class = Typeclass {
            module_id: ModuleId(3),
            name: "Marked".into(),
        };
        let local =
            DefinedName::instance(&class, "flag", Datatype::new(ModuleId(5), "State".into()));
        let foreign =
            DefinedName::instance(&class, "flag", Datatype::new(ModuleId(6), "State".into()));
        assert_ne!(local, foreign);
        assert_eq!(
            local.into_identity_in(ModuleId(5)),
            Ok(LocalName::instance(&class, "flag", "State"))
        );
        assert_eq!(
            foreign.into_identity_in(ModuleId(5)),
            Err("instance declaration target belongs to a different module")
        );
        let wrapped = DefinedName::Local(LocalName::instance(&class, "flag", "State"));
        assert_eq!(
            wrapped.into_identity_in(ModuleId(5)),
            Ok(LocalName::instance(&class, "flag", "State"))
        );
    }
}

#[cfg(test)]
mod borrowed_declaration_tests {
    use super::*;

    #[test]
    fn borrowed_projection_retains_ordinary_identity_and_excludes_both_instance_forms() {
        for name in [
            LocalName::unqualified("value"),
            LocalName::attribute("State", "value"),
        ] {
            let declaration = DefinedName::Local(name.clone());
            assert_eq!(declaration.as_local(), Some(&name));
            assert_eq!(declaration.clone().to_local(), Some(name.clone()));
            assert_eq!(declaration.into_identity(), name);
        }
        let class = Typeclass {
            module_id: ModuleId(3),
            name: "Marked".into(),
        };
        let local = LocalName::instance(&class, "flag", "State");
        for declaration in [
            DefinedName::Local(local.clone()),
            DefinedName::instance(&class, "flag", Datatype::new(ModuleId(5), "State".into())),
        ] {
            assert!(declaration.as_local().is_none());
            assert!(declaration.is_instance());
            assert_eq!(declaration.into_identity_in(ModuleId(5)), Ok(local.clone()));
        }
    }
}
