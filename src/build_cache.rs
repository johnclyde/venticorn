// Modified for Venticorn.
//! Build products. Keep the original snapshot API available to callers.
pub use crate::module_cache_set::{CachedModule, ModuleCacheSet as BuildCache, PremiseSet};

use crate::certificate::CertificateStore;
use crate::module::ModuleRef;
use std::collections::BTreeMap;

/// Portable proofs by module. Membership alone never establishes a goal.
#[derive(Clone, Debug, Default)]
pub struct CertificateCache {
    modules: BTreeMap<ModuleRef, CertificateStore>,
}

impl CertificateCache {
    pub fn insert(&mut self, module: ModuleRef, entries: CertificateStore) {
        self.modules.insert(module, entries);
    }

    pub fn get(&self, module: &ModuleRef) -> Option<&CertificateStore> {
        self.modules.get(module)
    }
}

use std::io;
use std::path::{Path, PathBuf};

fn ensure_directory(path: &Path) -> io::Result<()> {
    match std::fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && path.symlink_metadata()?.is_dir() => {
            Ok(())
        }
        Err(e) => Err(e),
    }
}

impl CertificateCache {
    fn module_path(root: &Path, name: &str) -> io::Result<PathBuf> {
        let mut path = root.to_path_buf();
        for part in name.split('.') {
            crate::project::check_valid_module_part(part, name).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidInput, "invalid certificate module")
            })?;
            path.push(part);
        }
        Ok(path.with_extension("jsonl"))
    }

    // Standalone files have no import name. Keep them in a separate
    // namespace that no legal module name can address. Never overwrite
    // a user's JSONL file beside the source.
    fn location(root: &Path, module: &ModuleRef) -> Option<(PathBuf, String)> {
        match module {
            ModuleRef::Name(name) => Some((root.to_owned(), name.clone())),
            ModuleRef::File(path) if path.extension()?.to_str()? == "ac" => {
                let path = path.canonicalize().ok()?;
                let id = blake3::hash(path.as_os_str().as_encoded_bytes());
                Some((root.join(".external"), format!("file_{id}")))
            }
            _ => None,
        }
    }

    /// Load only the requested file. Treat oversized or malformed input as a miss.
    pub fn load_module(root: &Path, module: &ModuleRef) -> Option<CertificateStore> {
        if !root.symlink_metadata().ok()?.is_dir() {
            return None;
        }
        let (dir, name) = Self::location(root, module)?;
        let path = Self::module_path(&dir, &name).ok()?;
        let (key, store) = CertificateStore::load_relative(&dir, &path)?;
        (key == ModuleRef::Name(name)).then_some(store)
    }

    /// Replace complete JSONL files for selected named modules only.
    pub fn save(&self, root: &Path) -> io::Result<()> {
        self.save_selected(root, |_| true)
    }

    pub(crate) fn save_selected(
        &self,
        root: &Path,
        selected: impl Fn(&ModuleRef) -> bool,
    ) -> io::Result<()> {
        for (module, entries) in &self.modules {
            if !selected(module) {
                continue;
            }
            if let ModuleRef::Name(name) = module {
                Self::save_module(root, name, entries)?;
            }
        }
        Ok(())
    }

    /// Keep incomplete builds out of both the manifest and strict replay.
    /// Save only newly checked candidates and leave the last good files alone.
    pub(crate) fn save_partial(
        &self,
        root: &Path,
        selected: impl Fn(&ModuleRef) -> bool,
    ) -> io::Result<()> {
        let partial = root.join(".partial");
        for (module, entries) in &self.modules {
            if entries.certs.is_empty() || !selected(module) {
                continue;
            }
            let Some((dir, key)) = Self::location(&partial, module) else {
                continue;
            };
            ensure_directory(root)?;
            ensure_directory(&partial)?;
            if Self::load_module(&partial, module).as_ref() != Some(entries) {
                Self::save_module(&dir, &key, entries)?;
            }
        }
        Ok(())
    }

    /// Publish the advisory inventory last, after the selected proof files.
    pub(crate) fn save_with_sources(
        &self,
        root: &Path,
        source: impl Fn(&ModuleRef) -> Option<blake3::Hash>,
        complete: bool,
    ) -> io::Result<()> {
        ensure_directory(root)?;
        let saved = crate::manifest::Manifest::load(root).unwrap_or_default();
        let mut manifest = if complete {
            crate::manifest::Manifest::new()
        } else {
            saved.clone()
        };
        for (module, entries) in &self.modules {
            let Some(hash) = source(module) else { continue };
            let Some((dir, key)) = Self::location(root, module) else {
                continue;
            };
            // Match the actual stored proofs, including order and duplicates.
            // A digest alone cannot tell us whether the file needs repair.
            if Self::load_module(root, module).as_ref() != Some(entries) {
                Self::save_module(&dir, &key, entries)?;
            }
            let ModuleRef::Name(name) = module else {
                continue;
            };
            manifest.insert(name, hash)?;
        }
        if manifest != saved {
            manifest.save(root)?;
        }
        // Clear only our staged records for successfully published modules.
        // Other modules may still have pending work.
        let partial = root.join(".partial");
        if partial.symlink_metadata().is_ok_and(|m| m.is_dir()) {
            for module in self.modules.keys() {
                if source(module).is_none() || Self::load_module(&partial, module).is_none() {
                    continue;
                }
                if let Some((dir, key)) = Self::location(&partial, module) {
                    std::fs::remove_file(Self::module_path(&dir, &key)?)?;
                }
            }
        }
        Ok(())
    }

    fn save_module(root: &Path, name: &str, entries: &CertificateStore) -> io::Result<()> {
        let path = Self::module_path(root, name)?;
        let mut dir = root.to_path_buf();
        ensure_directory(&dir)?;
        for part in path
            .strip_prefix(root)
            .unwrap()
            .parent()
            .unwrap()
            .components()
        {
            dir.push(part);
            ensure_directory(&dir)?;
        }
        if path.symlink_metadata().is_ok_and(|m| !m.is_file()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a certificate file",
            ));
        }
        entries.save(&path)
    }
}
