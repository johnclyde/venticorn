//! Immutable lexical authority for proof search and verification reuse.
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::acorn_type::{Datatype, Typeclass};
use crate::module::ModuleId;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MembershipKey {
    pub(crate) data: Datatype,
    pub(crate) class: Typeclass,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofScope {
    /// The module declaring the implementation, independent of the data owner.
    pub(crate) implementations: Arc<BTreeMap<MembershipKey, ModuleId>>,
    pub(crate) memberships: Arc<BTreeSet<MembershipKey>>,
    pub(crate) denied_memberships: Arc<BTreeSet<MembershipKey>>,
    /// Canonical transitive bases of each visible interface, including imports.
    pub(crate) ancestors: Arc<BTreeMap<Typeclass, BTreeSet<Typeclass>>>,
    pub(crate) imports: Arc<Vec<ModuleId>>,
}

impl ProofScope {
    // These records describe visible declarations, not proof certificates.
    pub fn has_membership(&self, module: ModuleId, name: &str, class: &Typeclass) -> bool {
        let key = MembershipKey {
            data: Datatype::new(module, name.to_string()),
            class: class.clone(),
        };
        self.memberships.contains(&key) && !self.denied_memberships.contains(&key)
    }

    pub fn has_class_membership(&self, data: &Datatype, class: &Typeclass) -> bool {
        self.has_membership(data.module_id, &data.name, class)
    }

    pub(crate) fn record_bases(&mut self, class: &Typeclass, bases: &BTreeSet<Typeclass>) {
        if !bases.is_empty() {
            Arc::make_mut(&mut self.ancestors).insert(class.clone(), bases.clone());
        }
    }

    /// Check strict ancestry by canonical class identity in this snapshot.
    pub fn extends(&self, child: &Typeclass, base: &Typeclass) -> bool {
        crate::type_unifier::TypeclassRegistry::extends(self, child, base)
    }

    pub fn imports(&self) -> &[ModuleId] {
        &self.imports
    }

    #[cfg(test)]
    pub(crate) fn record_instance(&mut self, module: ModuleId, name: &str, class: &Typeclass) {
        self.record_implementation(Datatype::new(module, name.to_owned()), class, module);
    }

    pub(crate) fn record_implementation(
        &mut self,
        data: Datatype,
        class: &Typeclass,
        owner: ModuleId,
    ) {
        let key = MembershipKey {
            data,
            class: class.clone(),
        };
        Arc::make_mut(&mut self.memberships).insert(key.clone());
        Arc::make_mut(&mut self.implementations).insert(key, owner);
    }

    pub(crate) fn implementation(&self, data: &Datatype, class: &Typeclass) -> Option<ModuleId> {
        let key = MembershipKey {
            data: data.clone(),
            class: class.clone(),
        };
        self.implementations.get(&key).copied()
    }

    pub(crate) fn deny_instance(&mut self, module: ModuleId, name: &str, class: &Typeclass) {
        Arc::make_mut(&mut self.denied_memberships).insert(MembershipKey {
            data: Datatype::new(module, name.to_string()),
            class: class.clone(),
        });
    }

    pub(crate) fn import(&mut self, module: ModuleId) {
        if !self.imports.contains(&module) {
            Arc::make_mut(&mut self.imports).push(module);
        }
    }

    pub(crate) fn include_memberships(&mut self, imported: &ProofScope) {
        if !imported.ancestors.is_empty() {
            let visible = Arc::make_mut(&mut self.ancestors);
            for (class, bases) in imported.ancestors.iter() {
                visible
                    .entry(class.clone())
                    .or_insert_with(|| bases.clone());
            }
        }
        if !imported.implementations.is_empty() {
            let owners = Arc::make_mut(&mut self.implementations);
            for (key, owner) in imported.implementations.iter() {
                owners.entry(key.clone()).or_insert(*owner);
            }
        }
        if !imported.memberships.is_subset(&self.memberships) {
            Arc::make_mut(&mut self.memberships).extend(imported.memberships.iter().cloned());
        }
    }
}
