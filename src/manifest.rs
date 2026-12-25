//! An inventory of source files used to produce saved certificates.
//! A matching entry is never evidence that a proof is valid.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::Path;

// Covers the arrangement of saved proof obligations as well as the file inventory.
const VERSION: u32 = 2;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    version: u32,
    modules: BTreeMap<String, String>,
}

impl Default for Manifest {
    fn default() -> Self {
        Self {
            version: VERSION,
            modules: BTreeMap::new(),
        }
    }
}

impl Manifest {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn insert(&mut self, name: &str, hash: blake3::Hash) -> io::Result<()> {
        validate_name(name)?;
        self.modules
            .insert(name.to_owned(), hash.to_hex().to_string());
        Ok(())
    }

    pub fn contains(&self, name: &str) -> bool {
        self.modules.contains_key(name)
    }

    pub fn matches_entry(&self, name: &str, hash: blake3::Hash) -> bool {
        self.modules
            .get(name)
            .is_some_and(|stored| blake3::Hash::from_hex(stored).ok() == Some(hash))
    }

    /// Read an advisory inventory, treating a missing file as an empty one.
    pub fn load(directory: &Path) -> io::Result<Self> {
        let path = directory.join("manifest.json");
        let metadata = match path.symlink_metadata() {
            Ok(m) => m,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Self::new()),
            Err(e) => return Err(e),
        };
        if !metadata.is_file() || metadata.len() > 16 * 1024 * 1024 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid manifest file",
            ));
        }
        Self::from_bytes(&std::fs::read(path)?)
    }

    /// Publish the inventory beside this directory's certificates.
    pub fn save(&self, directory: &Path) -> io::Result<()> {
        let path = directory.join("manifest.json");
        if path.symlink_metadata().is_ok_and(|m| !m.is_file()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a manifest file",
            ));
        }
        let bytes = self.to_bytes()?;
        crate::certificate::write_atomic(&path, |w| w.write_all(&bytes))
    }

    pub fn from_bytes(bytes: &[u8]) -> io::Result<Self> {
        let mut value: Self = serde_json::from_slice(bytes)?;
        if !(1..=VERSION).contains(&value.version) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "unsupported manifest version {} (supported versions 1 through {VERSION})",
                    value.version
                ),
            ));
        }
        for (name, hash) in &value.modules {
            validate_name(name)?;
            blake3::Hash::from_hex(hash)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid source hash"))?;
        }
        // Older inventories still describe source files. Every certificate
        // must independently match and replay against the current goals.
        value.version = VERSION;
        Ok(value)
    }

    pub fn to_bytes(&self) -> io::Result<Vec<u8>> {
        let mut data = serde_json::to_vec_pretty(self)?;
        data.push(b'\n');
        Ok(data)
    }
}

fn validate_name(name: &str) -> io::Result<()> {
    for part in name.split('.') {
        crate::project::check_valid_module_part(part, name).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid module name in manifest",
            )
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sorted_entries_round_trip_and_invalid_names_are_rejected() {
        let mut first = Manifest::new();
        let mut second = Manifest::new();
        let hash = blake3::hash(b"source");
        first.insert("z", hash).unwrap();
        first.insert("a.child", hash).unwrap();
        second.insert("a.child", hash).unwrap();
        second.insert("z", hash).unwrap();
        assert!(first.insert("a..x", hash).is_err());
        assert!(first.insert("../name", hash).is_err());
        let bytes = first.to_bytes().unwrap();
        assert_eq!(bytes, second.to_bytes().unwrap());
        assert_eq!(Manifest::from_bytes(&bytes).unwrap(), first);
        assert!(Manifest::from_bytes(br#"{"version":1,"modules":{"a":"xyz"}}"#).is_err());
    }
}

#[cfg(test)]
#[test]
fn replacing_a_module_invalidates_only_its_old_digest() {
    let mut m = Manifest::default();
    let a = blake3::hash(b"before");
    let b = blake3::hash(b"after");
    m.insert("a.b", a).unwrap();
    assert!(m.contains("a.b"));
    assert!(!m.contains("a"));
    assert!(!m.matches_entry("b", a));
    m.insert("a.b", b).unwrap();
    assert!(!m.matches_entry("a.b", a));
    assert!(m.matches_entry("a.b", b));
}

#[cfg(test)]
#[test]
fn loading_an_absent_inventory_does_not_create_build_products() {
    let dir = std::env::temp_dir().join(format!("venticorn_inventory_{}", std::process::id()));
    assert_eq!(Manifest::load(&dir).unwrap(), Manifest::new());
    assert!(!dir.exists());
    std::fs::create_dir(&dir).unwrap();
    let mut m = Manifest::new();
    m.insert("parent.child", blake3::hash(b"contents")).unwrap();
    m.save(&dir).unwrap();
    assert_eq!(Manifest::load(&dir).unwrap(), m);
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[cfg(test)]
#[test]
fn a_future_inventory_cannot_be_accepted_as_a_current_one() {
    let err = Manifest::from_bytes(br#"{"version":3,"modules":{}}"#).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("version 3"));
}

#[cfg(test)]
#[test]
fn upgrade_only_known_inventory_formats() {
    assert!(Manifest::from_bytes(br#"{"version":0,"modules":{}}"#).is_err());
    let old = Manifest::from_bytes(br#"{"version":1,"modules":{}}"#).unwrap();
    assert_eq!(old, Manifest::new());
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&old.to_bytes().unwrap()).unwrap()["version"],
        2
    );
}
