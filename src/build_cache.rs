// Modified for Venticorn.
//! Build products. Keep the original snapshot API available to callers.
pub use crate::module_cache_set::{CachedModule, ModuleCacheSet as BuildCache, PremiseSet};

use crate::certificate::CertificateSet;
use crate::module::ModuleRef;
use std::collections::BTreeMap;

/// Portable proofs by module. Membership alone never establishes a goal.
#[derive(Clone, Debug, Default)]
pub struct CertificateCache {
    modules: BTreeMap<ModuleRef, CertificateSet>,
}

impl CertificateCache {
    pub fn insert(&mut self, module: ModuleRef, entries: CertificateSet) {
        self.modules.insert(module, entries);
    }

    pub fn get(&self, module: &ModuleRef) -> Option<&CertificateSet> {
        self.modules.get(module)
    }
}
