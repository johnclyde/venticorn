// Modified for Venticorn.

use std::{fmt, path::PathBuf, sync::Arc};

use sha2::{Digest, Sha256};

use crate::compilation;
use crate::environment::Environment;

// Fingerprints identify loaded source snapshots, not proof certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ModuleFingerprint(pub(crate) [u8; 32]);

// Separate source and dependency identity while retaining the complete fingerprint
// used by established callers. Prefix storage is shared across build snapshots.
#[derive(Debug, Clone, Eq)]
pub struct ModuleHash {
    fingerprint: ModuleFingerprint,
    dependencies: ModuleFingerprint,
    prefixes: Arc<[ModuleFingerprint]>,
}

impl PartialEq for ModuleHash {
    fn eq(&self, other: &Self) -> bool {
        self.dependencies == other.dependencies && self.prefixes.last() == other.prefixes.last()
    }
}

impl ModuleHash {
    pub(crate) fn new(
        fingerprint: ModuleFingerprint,
        prefixes: Arc<[ModuleFingerprint]>,
        dependencies: ModuleFingerprint,
    ) -> Self {
        Self {
            fingerprint,
            dependencies,
            prefixes,
        }
    }

    // Inclusive, zero-based complete-line boundary. Missing lines never match.
    pub fn matches_through_line(&self, other: &Self, line: u32) -> bool {
        self.dependencies == other.dependencies
            && self
                .prefixes
                .get(line as usize)
                .is_some_and(|prefix| other.prefixes.get(line as usize) == Some(prefix))
    }

    pub fn fingerprint(&self) -> ModuleFingerprint {
        self.fingerprint
    }
    pub fn dependency_fingerprint(&self) -> ModuleFingerprint {
        self.dependencies
    }
}

// One construction path provides deterministic source and dependency identity.
// All dependency references are sorted before framing, independent of load IDs.
pub(crate) struct ModuleHasher {
    source: Sha256,
    prefixes: Arc<[ModuleFingerprint]>,
    dependencies: Vec<(ModuleRef, ModuleFingerprint)>,
}

impl ModuleHasher {
    pub fn new(text: &str) -> Self {
        let mut source = Sha256::new();
        source.update(b"venticorn:module-logic:v1\0");
        Self::framed(&mut source, text.as_bytes());
        // Preserve raw bytes, including CRLF and final newlines. Hashing framed
        // segments incrementally avoids rescanning each preceding source prefix.
        let mut prefix = Sha256::new();
        prefix.update(b"venticorn:line-prefix:v1\0");
        let prefixes = text
            .split_inclusive('\n')
            .map(|line| {
                Self::framed(&mut prefix, line.as_bytes());
                ModuleFingerprint(prefix.clone().finalize().into())
            })
            .collect::<Vec<_>>()
            .into();
        Self {
            source,
            prefixes,
            dependencies: Vec::new(),
        }
    }

    pub fn add_dependency(&mut self, descriptor: &ModuleRef, fingerprint: ModuleFingerprint) {
        self.dependencies.push((descriptor.clone(), fingerprint));
    }

    fn framed(digest: &mut Sha256, bytes: &[u8]) {
        digest.update((bytes.len() as u64).to_le_bytes());
        digest.update(bytes);
    }

    fn finish_digest(
        mut digest: Sha256,
        dependencies: &[(ModuleRef, ModuleFingerprint)],
    ) -> ModuleFingerprint {
        digest.update((dependencies.len() as u64).to_le_bytes());
        for (descriptor, fingerprint) in dependencies {
            match descriptor {
                ModuleRef::Anonymous => digest.update([0]),
                ModuleRef::Name(name) => {
                    digest.update([1]);
                    Self::framed(&mut digest, name.as_bytes());
                }
                ModuleRef::File(path) => {
                    digest.update([2]);
                    Self::framed(&mut digest, path.as_os_str().as_encoded_bytes());
                }
            }
            digest.update(fingerprint.0);
        }
        ModuleFingerprint(digest.finalize().into())
    }

    pub fn finish(mut self) -> ModuleHash {
        self.dependencies
            .sort_by(|(left, _), (right, _)| left.cmp(right));
        self.dependencies
            .dedup_by(|(left, _), (right, _)| left == right);
        let dependencies = Self::finish_digest(Self::new("").source, &self.dependencies);
        let fingerprint = Self::finish_digest(self.source, &self.dependencies);
        ModuleHash::new(fingerprint, self.prefixes, dependencies)
    }
}

// Loaded state and its fingerprint are kept together without changing public
// module identity or lookup APIs.
pub(crate) struct ModuleRecord {
    pub descriptor: ModuleRef,
    pub state: Module,
    /// Fingerprint of this module and the full transitive import graph.
    pub module_hash: Option<ModuleHash>,
    /// Raw source bytes only. Never sufficient for accepting a proof.
    pub content_hash: Option<blake3::Hash>,
    pub source: Option<String>,
}

impl ModuleRecord {
    pub fn anonymous() -> Self {
        Self {
            descriptor: ModuleRef::Anonymous,
            state: Module::None,
            module_hash: None,
            content_hash: None,
            source: None,
        }
    }

    pub fn loading(descriptor: ModuleRef) -> Self {
        Self {
            descriptor,
            state: Module::Loading,
            module_hash: None,
            content_hash: None,
            source: None,
        }
    }

    pub fn finish_loading(&mut self, state: Module, hash: Option<ModuleHash>, text: String) {
        self.content_hash = matches!(state, Module::Ok(_)).then(|| blake3::hash(text.as_bytes()));
        self.module_hash = if matches!(state, Module::Ok(_)) {
            hash
        } else {
            None
        };
        self.source = self.content_hash.map(|_| text);
        self.state = state;
    }
}

/// A project-local module identity. Zero is reserved for generated Skolem terms.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ModuleId(pub u16);

impl ModuleId {
    pub const MAX: Self = Self(u16::MAX);
    /// Reserved slot for identities with no declaring module.
    pub const UNUSED: Self = Self(0);
    /// Compatibility spelling. The local name determines witness identity.
    pub const SKOLEM: Self = Self::UNUSED;
    pub const FIRST_NORMAL: Self = Self(1);

    pub const fn get(self) -> u16 {
        self.0
    }

    pub(crate) fn index(self) -> usize {
        usize::from(self.0)
    }

    pub(crate) fn from_index(index: usize) -> Option<Self> {
        u16::try_from(index).ok().map(Self)
    }
}

impl fmt::Display for ModuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

pub const SKOLEM: ModuleId = ModuleId::SKOLEM;
pub const FIRST_NORMAL: ModuleId = ModuleId::FIRST_NORMAL;

// The Module represents a module that can be in different states of being loaded.
pub enum Module {
    // There is no such module, not even an id for it
    None,

    // The module is in the process of being loaded.
    // A back edge produces an error as the import stack unwinds.
    Loading,

    // The module has been loaded, but there is an error in its code
    Error(compilation::CompilationError),

    // The module has been loaded successfully and we have its environment
    Ok(Environment),
}

// ModuleRef enumerates the different ways a module user can specify a module.
#[derive(Debug, PartialEq, Eq, Hash, Clone, PartialOrd, Ord)]
pub enum ModuleRef {
    // Anything that can't be referred to
    Anonymous,

    // An import chain like foo.bar.baz
    // This sort of module can be either loaded by a project, or referred to in code.
    Name(String),

    // A filename.
    // This sort of module can be loaded by a project, but not referred to in code.
    File(PathBuf),
}

impl ModuleRef {
    pub(crate) fn named(name: &str) -> Self {
        Self::Name(name.to_owned())
    }

    /// File-only targets have no path that can appear in a source import.
    pub(crate) fn import_name(&self) -> Option<&str> {
        match self {
            Self::Name(name) => Some(name),
            Self::Anonymous | Self::File(_) => None,
        }
    }

    /// A public entry point can collect declarations from nested modules.
    pub fn is_authoritative_name(&self, name: &str) -> bool {
        matches!(self, Self::Name(module) if module.replace(['_', '.'], "") == name.to_lowercase())
    }

    /// A public import with a single name component.
    pub fn is_top_level(&self) -> bool {
        matches!(self, Self::Name(name) if !name.is_empty() && !name.contains('.'))
    }
}

impl fmt::Display for ModuleRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self {
            ModuleRef::Anonymous => write!(f, "<anonymous>"),
            ModuleRef::Name(name) => write!(f, "{}", name),
            ModuleRef::File(path) => write!(f, "{}", path.display()),
        }
    }
}

#[cfg(test)]
mod fingerprint_tests {
    use super::*;

    fn logical_fingerprint(
        text: &str,
        dependencies: Vec<(&ModuleRef, ModuleFingerprint)>,
    ) -> ModuleFingerprint {
        let mut hasher = ModuleHasher::new(text);
        for (descriptor, fingerprint) in dependencies {
            hasher.add_dependency(descriptor, fingerprint);
        }
        hasher.finish().fingerprint()
    }

    fn hash(text: &str) -> ModuleHash {
        ModuleHasher::new(text).finish()
    }

    #[test]
    fn prefix_boundaries_preserve_exact_source_bytes() {
        let original = hash("α😀\nsecond\nthird\n");
        let changed = hash("α😀\nchanged\nthird\n");
        assert!(original.matches_through_line(&changed, 0));
        assert!(!original.matches_through_line(&changed, 1));
        assert!(!original.matches_through_line(&changed, 2));
        assert!(!original.matches_through_line(&original, 3));
        assert!(!original.matches_through_line(&hash("β😀\nsecond\nthird\n"), 0));
        assert!(!original.matches_through_line(&hash("α😀\r\nsecond\r\nthird\r\n"), 0));
        assert!(original.matches_through_line(&hash("α😀\nsecond\nthird\nextra"), 2));
    }

    #[test]
    fn empty_and_final_line_boundaries_are_conservative() {
        assert_eq!(hash(""), hash(""));
        assert!(!hash("").matches_through_line(&hash(""), 0));
        assert!(!hash("a").matches_through_line(&hash("a\n"), 0));
        assert_ne!(hash("a"), hash("a\n"));
        assert!(hash("a\n").matches_through_line(&hash("a\n\n"), 0));
        assert!(!hash("a\n").matches_through_line(&hash("a\n\n"), 1));
        assert!(hash("\n").matches_through_line(&hash("\n"), 0));
        assert!(!hash("\n").matches_through_line(&hash(""), 0));
        assert!(!hash("a").matches_through_line(&hash("a"), u32::MAX));
    }

    #[test]
    fn import_paths_preserve_segments_and_exclude_file_only_targets() {
        assert_eq!(ModuleRef::Anonymous.import_name(), None);
        let named = ModuleRef::named("foo.bar_baz");
        assert_eq!(named.import_name(), Some("foo.bar_baz"));
        assert!(named.is_authoritative_name("FooBarBaz"));
        assert!(!named.is_top_level());
        assert_eq!(ModuleRef::File("foo/bar_baz.ac".into()).import_name(), None);
    }

    #[test]
    fn dependency_identity_is_framed_and_ordered_independently_of_ids() {
        let a = ModuleRef::Name("a".into());
        let b = ModuleRef::Name("b".into());
        let file_a = ModuleRef::File(PathBuf::from("a"));
        let leaf = logical_fingerprint("same source", vec![]);
        let first = logical_fingerprint("parent", vec![(&a, leaf), (&b, leaf)]);
        assert_eq!(
            first,
            logical_fingerprint("parent", vec![(&b, leaf), (&a, leaf)])
        );
        assert_eq!(
            first,
            logical_fingerprint("parent", vec![(&a, leaf), (&a, leaf), (&b, leaf)])
        );
        assert_ne!(
            logical_fingerprint("parent", vec![(&a, leaf)]),
            logical_fingerprint("parent", vec![(&b, leaf)])
        );
        assert_ne!(
            logical_fingerprint("parent", vec![(&a, leaf)]),
            logical_fingerprint("parent", vec![(&file_a, leaf)])
        );
    }
    #[test]
    fn module_ids_do_not_wrap_into_generated_terms() {
        assert_eq!(ModuleId::UNUSED.index(), 0);
        assert_eq!(ModuleId::SKOLEM, ModuleId::UNUSED);
        assert!(ModuleId::UNUSED < ModuleId::FIRST_NORMAL);
        assert_eq!(ModuleId::FIRST_NORMAL.index(), 1);
        let max = usize::from(u16::MAX);
        assert_eq!(ModuleId::from_index(max), Some(ModuleId::MAX));
        assert_eq!(ModuleId::from_index(max + 1), None);
        assert_eq!(ModuleId::MAX.to_string(), "65535");
    }
}
