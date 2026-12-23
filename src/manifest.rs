//! An inventory of source files used to produce saved certificates.
//! A matching entry is never evidence that a proof is valid.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::Path;

const VERSION: u32 = 1;

#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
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

    pub fn save_file(&self, path: &Path) -> io::Result<()> {
        let bytes = self.to_bytes()?;
        crate::certificate::write_atomic(path, |w| w.write_all(&bytes))
    }

    pub fn from_bytes(bytes: &[u8]) -> io::Result<Self> {
        let value: Self = serde_json::from_slice(bytes)?;
        for (name, hash) in &value.modules {
            validate_name(name)?;
            blake3::Hash::from_hex(hash)
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid source hash"))?;
        }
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
