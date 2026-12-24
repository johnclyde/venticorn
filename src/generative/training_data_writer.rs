// Modified for Venticorn.
//! One checked training record per file. Existing output is never replaced.
use super::goal_context::GoalContext;
use crate::certificate::Certificate;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

pub struct TrainingDataWriter {
    dir: PathBuf,
    next: u64,
}

impl TrainingDataWriter {
    pub fn new(dir: impl AsRef<Path>) -> io::Result<Self> {
        let dir = dir.as_ref().to_owned();
        std::fs::create_dir_all(&dir)?;
        Ok(Self { dir, next: 0 })
    }

    pub fn count(&self) -> u64 {
        self.next
    }

    /// The caller must have replayed this certificate against its goal.
    pub fn write_proof(
        &mut self,
        context: &GoalContext,
        cert: &Certificate,
    ) -> io::Result<PathBuf> {
        if !cert.has_proof() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "missing proof"));
        }
        let path = self.dir.join(format!("proof_{:05}.txt", self.next));
        let mut record = Vec::new();
        context.write_to(&mut record)?;
        cert.write_proof_to(&mut record)?;
        let mut file = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&path)
            .map_err(|e| io::Error::new(e.kind(), format!("{}: {e}", path.display())))?;
        if let Err(err) = file.write_all(&record).and_then(|_| file.flush()) {
            drop(file);
            let _ = std::fs::remove_file(&path);
            return Err(err);
        }
        self.next += 1;
        Ok(path)
    }
}
