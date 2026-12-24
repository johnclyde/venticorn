// Modified for Venticorn.
//! Portable proof lines for independent replay under the negated goal.
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Certificate {
    /// Display name only. Replay must always use the selected source context.
    pub goal: String,
    /// None is an unproved entry. Some(empty) still requires successful replay.
    pub proof: Option<Vec<String>>,
}
impl Certificate {
    /// Write the proof to a writer in flat format.
    /// Uses @P as a marker followed by the proof lines.
    /// If the proof is None, nothing is written.
    pub fn write_proof_to<W: Write>(&self, mut w: W) -> io::Result<()> {
        if let Some(proof_lines) = &self.proof {
            writeln!(w, "@P")?;
            for line in proof_lines {
                writeln!(w, "{}", line)?;
            }
        }
        Ok(())
    }

    /// Record the goal without claiming that it has been proved.
    pub fn placeholder(goal: String) -> Self {
        Self::new(goal, None)
    }

    /// Extract lines without treating an absent proof as an empty proof.
    pub(crate) fn into_proof(self) -> Result<Vec<String>, crate::checker::CheckError> {
        self.proof
            .ok_or_else(|| crate::checker::CheckError::Unproved("certificate has no proof".into()))
    }

    /// A present proof still needs independent checking against its source.
    pub fn has_proof(&self) -> bool {
        self.proof.is_some()
    }

    pub fn new(goal: String, proof: Option<Vec<String>>) -> Self {
        Self { goal, proof }
    }
}

/// Certificates in file order. Repeated goal names are preserved.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CertificateStore {
    pub certs: Vec<Certificate>,
}

/// Compatibility name for a JSONL file in source order.
pub type CertificateSet = CertificateStore;

impl CertificateStore {
    /// Resolve a JSONL path to a named module beneath the certificate root.
    /// Nested directories correspond to import components.
    pub fn load_relative(root: &Path, path: &Path) -> Option<(crate::module::ModuleRef, Self)> {
        if !root.symlink_metadata().ok()?.is_dir() {
            return None;
        }
        let relative = path.strip_prefix(root).ok()?;
        if relative.extension()? != "jsonl" {
            return None;
        }
        let stem = relative.with_extension("");
        let mut name = Vec::new();
        for part in stem.components() {
            let std::path::Component::Normal(part) = part else {
                return None;
            };
            let text = part.to_str()?;
            crate::project::check_valid_module_part(text, text).ok()?;
            name.push(text);
        }
        let mut current = root.to_path_buf();
        for part in relative.components() {
            current.push(part);
            if current.symlink_metadata().ok()?.is_symlink() {
                return None;
            }
        }
        let metadata = current.symlink_metadata().ok()?;
        if !metadata.is_file() || metadata.len() > 16 * 1024 * 1024 {
            return None;
        }
        Some((
            crate::module::ModuleRef::Name(name.join(".")),
            Self::load(path).ok()?,
        ))
    }

    /// Move unmatched candidates in original file order. These entries
    /// still require checking before they can count as verified proofs.
    pub fn append(&mut self, worklist: CertificateWorklist) {
        let CertificateWorklist { store, remaining } = worklist;
        self.certs
            .extend(store.certs.into_iter().enumerate().filter_map(|(i, cert)| {
                remaining
                    .get(&cert.goal)
                    .is_some_and(|indices| indices.binary_search(&i).is_ok())
                    .then_some(cert)
            }));
    }

    /// Transfer ownership to a replay pass without duplicating proof strings.
    pub fn into_worklist(self) -> CertificateWorklist {
        CertificateWorklist::new(self)
    }

    /// Read one certificate per nonblank line. Parsing does not verify a proof.
    pub fn load(path: &Path) -> io::Result<Self> {
        let mut certs = Vec::new();
        for (i, line) in BufReader::new(File::open(path)?).lines().enumerate() {
            let line = line?;
            if line.trim().is_empty() {
                continue;
            }
            let cert = serde_json::from_str(&line).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}:{}: {e}", path.display(), i + 1),
                )
            })?;
            certs.push(cert);
        }
        Ok(Self { certs })
    }

    /// Flush a complete JSONL file beside the destination before replacing it.
    pub fn save(&self, path: &Path) -> io::Result<()> {
        write_atomic(path, |writer| {
            for cert in &self.certs {
                serde_json::to_writer(&mut *writer, cert)?;
                writer.write_all(b"\n")?;
            }
            Ok(())
        })
    }
}

/// Keep the old output intact if encoding or flushing the new file fails.
pub(crate) fn write_atomic(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
) -> io::Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let parent = path.parent().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a build output filename",
        )
    })?;
    let (temp, file) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let temp = parent.join(format!(".venticorn-cert-{}-{id}.tmp", std::process::id()));
        if temp == path {
            continue;
        }
        match File::options().create_new(true).write(true).open(&temp) {
            Ok(file) => break (temp, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    };
    let result = (|| {
        let mut writer = BufWriter::new(file);
        write(&mut writer)?;
        writer.flush()?;
        drop(writer);
        fs::rename(&temp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result
}

/// One pass over a module's candidate proofs. Names are lookup hints only.
#[derive(Debug, Default)]
pub struct CertificateWorklist {
    store: CertificateStore,
    remaining: std::collections::HashMap<String, Vec<usize>>,
}

impl CertificateWorklist {
    pub fn new(store: CertificateStore) -> Self {
        let mut remaining = std::collections::HashMap::<String, Vec<usize>>::new();
        for (index, cert) in store.certs.iter().enumerate() {
            remaining.entry(cert.goal.clone()).or_default().push(index);
        }
        Self { store, remaining }
    }

    /// Count unmatched records, including placeholders and rejected duplicates.
    pub fn unused(&self) -> usize {
        self.remaining.values().map(Vec::len).sum()
    }

    /// Iterate without exposing consumed entries or reordering repeated names.
    pub fn iter_unused(&self) -> impl Iterator<Item = &Certificate> {
        (0..self.store.certs.len()).filter_map(|i| self.get_cert(i))
    }

    pub fn get_indexes(&self, goal: &str) -> &[usize] {
        self.remaining
            .get(goal)
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    pub fn get_cert(&self, index: usize) -> Option<&Certificate> {
        let cert = self.store.certs.get(index)?;
        self.get_indexes(&cert.goal).binary_search(&index).ok()?;
        Some(cert)
    }

    /// Advance only the selected name when starting in the middle of a module.
    pub(crate) fn skip_occurrences(&mut self, goal: &str, count: usize) {
        if let Some(indices) = self.remaining.get_mut(goal) {
            indices.drain(..count.min(indices.len()));
        }
    }

    /// In verification-only mode a damaged occurrence is an error even if a
    /// later entry with the same display name has a proof.
    pub(crate) fn check_next<E>(
        &mut self,
        goal: &str,
        check: impl FnOnce(&Certificate) -> Result<(), E>,
    ) -> Result<Option<Certificate>, E> {
        let Some(&index) = self.get_indexes(goal).first() else {
            return Ok(None);
        };
        check(&self.store.certs[index])?;
        Ok(Some(self.take_index(goal, index)))
    }

    fn take_index(&mut self, goal: &str, index: usize) -> Certificate {
        self.remove(goal, index);
        std::mem::replace(
            &mut self.store.certs[index],
            Certificate::placeholder(String::new()),
        )
    }

    /// Try same-name proofs in order. Only an accepted entry leaves the queue.
    pub fn take_matching(
        &mut self,
        goal: &str,
        mut accepts: impl FnMut(&Certificate) -> bool,
    ) -> Option<Certificate> {
        let index = self.get_indexes(goal).iter().copied().find(|&i| {
            let candidate = &self.store.certs[i];
            candidate.has_proof() && accepts(candidate)
        })?;
        Some(self.take_index(goal, index))
    }

    /// Remove only the occurrence accepted for this goal.
    pub fn remove(&mut self, goal: &str, index: usize) -> bool {
        let Some(indices) = self.remaining.get_mut(goal) else {
            return false;
        };
        let Ok(position) = indices.binary_search(&index) else {
            return false;
        };
        indices.remove(position);
        if indices.is_empty() {
            self.remaining.remove(goal);
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn append_preserves_unused_occurrences_in_file_order() {
        let proof = |name: &str, line: &str| Certificate::new(name.into(), Some(vec![line.into()]));
        let mut work = CertificateStore {
            certs: vec![
                proof("a", "first"),
                proof("b", "keep"),
                Certificate::placeholder("a".into()),
                proof("a", "used"),
                proof("c", "removed"),
                proof("b", "last"),
            ],
        }
        .into_worklist();
        work.skip_occurrences("a", 1);
        assert_eq!(work.take_matching("a", |_| true), Some(proof("a", "used")));
        assert!(work.remove("c", 4));
        let expected = vec![
            proof("b", "keep"),
            Certificate::placeholder("a".into()),
            proof("b", "last"),
        ];
        assert_eq!(work.iter_unused().cloned().collect::<Vec<_>>(), expected);
        assert_eq!(work.unused(), expected.len());
        let mut out = CertificateStore {
            certs: vec![proof("first", "new")],
        };
        out.append(work);
        out.append(CertificateWorklist::default());
        assert_eq!(out.certs[0], proof("first", "new"));
        assert_eq!(out.certs[1..], expected);
    }

    #[test]
    fn take_matching_keeps_a_rejected_duplicate_for_another_context() {
        let mut pending = CertificateStore {
            certs: vec![
                Certificate::placeholder("x".into()),
                Certificate::new("x".into(), Some(vec!["later".into()])),
                Certificate::new("x".into(), Some(vec![])),
            ],
        }
        .into_worklist();
        assert_eq!(
            pending
                .take_matching("x", |c| c.proof.as_ref().unwrap().is_empty())
                .unwrap()
                .proof,
            Some(vec![])
        );
        assert!(pending.get_cert(2).is_none());
        assert_eq!(pending.get_indexes("x"), &[0, 1]);
        assert!(pending.take_matching("x", |_| true).is_some());
        assert!(pending.take_matching("x", |_| true).is_none());
    }

    #[test]
    fn worklists_consume_duplicate_names_one_occurrence_at_a_time() {
        let mut pending = CertificateWorklist::new(CertificateStore {
            certs: ["x", "y", "x"]
                .map(|name| Certificate::placeholder(name.into()))
                .to_vec(),
        });
        assert_eq!(pending.get_indexes("x"), &[0, 2]);
        assert!(!pending.remove("y", 2));
        assert!(pending.remove("x", 2));
        assert!(!pending.remove("x", 2));
        assert_eq!(pending.get_indexes("x"), &[0]);
        assert!(pending.get_cert(3).is_none());
        assert!(pending.remove("x", 0));
        assert!(pending.get_indexes("x").is_empty());
        assert_eq!(pending.get_indexes("y"), &[1]);
    }

    #[test]
    fn ordered_json_lines_round_trip_and_reject_partial_records() {
        let root = std::env::temp_dir().join(format!(
            "venticorn_certs_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&root).unwrap();
        let path = root.join("proofs.jsonl");
        let set = CertificateSet {
            certs: vec![
                Certificate::new("same".into(), Some(vec!["first\nsecond".into()])),
                Certificate::new("same".into(), Some(vec![])),
                Certificate::placeholder("unproved".into()),
            ],
        };
        assert!(set.certs[1].has_proof());
        assert!(!set.certs[2].has_proof());
        set.save(&path).unwrap();
        let text = fs::read_to_string(&path).unwrap();
        assert_eq!(text.lines().count(), 3);
        assert!(text.lines().last().unwrap().contains(r#""proof":null"#));
        fs::write(&path, format!("\n {text} \r\n")).unwrap();
        assert_eq!(CertificateSet::load(&path).unwrap(), set);
        fs::write(&path, format!("{text}{{")).unwrap();
        let err = CertificateSet::load(&path).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("proofs.jsonl:4:"));
        CertificateSet::default().save(&path).unwrap();
        assert!(CertificateSet::load(&path).unwrap().certs.is_empty());
        assert!(set.save(&root).is_err());
        fs::remove_file(path).unwrap();
        fs::remove_dir(root).unwrap();
    }
    #[test]
    fn serialize_named_proof_lines_without_reinterpreting_them() {
        let cert = Certificate::new("∀ n".into(), Some(vec!["x = y".into(), "quote \\".into()]));
        let value = serde_json::to_value(&cert).unwrap();
        assert_eq!(value["goal"], "∀ n");
        assert_eq!(value["proof"][0], "x = y");
        assert_eq!(serde_json::from_value::<Certificate>(value).unwrap(), cert);
        assert!(serde_json::from_str::<Certificate>(r#"{"proof":[]}"#).is_err());
    }
}

#[cfg(test)]
#[test]
fn failed_output_preserves_the_previous_file_and_cleans_up() {
    let root = std::env::temp_dir().join(format!("venticorn_failed_output_{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let path = root.join("manifest.json");
    fs::write(&path, b"previous").unwrap();
    let err = write_atomic(&path, |out| {
        out.write_all(b"partial")?;
        Err(io::Error::other("incomplete"))
    });
    assert!(err.is_err());
    assert_eq!(fs::read(&path).unwrap(), b"previous");
    assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
    fs::remove_dir_all(root).unwrap();
}
