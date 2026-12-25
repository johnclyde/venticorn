// Modified for Venticorn.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::{fmt, io};
use tokio_util::sync::CancellationToken;

use tower_lsp::lsp_types::{
    CompletionItem, Hover, HoverContents, LanguageString, MarkedString, Position, Url,
};
use walkdir::WalkDir;

use crate::acorn_type::AcornType;
use crate::binding_map::BindingMap;
use crate::block::{Node, NodeCursor};
use crate::builder::{BuildError, BuildEvent, BuildStatus, Builder};
use crate::certificate::{CertificateStore, CertificateWorklist};
use crate::code_generator::CodeGenerator;
use crate::compilation;
use crate::environment::Environment;
use crate::fact::Fact;
use crate::goal::Goal;
use crate::module::{
    Module, ModuleHash, ModuleHasher, ModuleId, ModuleRecord, ModuleRef, FIRST_NORMAL,
};
use crate::module_cache_set::ModuleCacheSet;
use crate::module_cache_set::{CachedGoal, PremiseSet};
use crate::named_entity::NamedEntity;
use crate::names::LocalName;
use crate::persistent_cache::{CachePolicy, HintModule, PersistentCache};
use crate::processor::Processor;
use crate::prover::{Outcome, Prover};
use crate::token::{Token, TokenType};
use crate::token_map::TokenInfo;
use crate::verifier::VerifierMode;

mod guidance;
mod selection;
pub use selection::SelectedGoal;
mod verification;

#[derive(Default)]
struct ModuleCertificates {
    candidates: CertificateWorklist,
    output: CertificateStore,
}

// Per-module build state is separate from compatibility traversal callbacks.
struct ModuleVerification<'a> {
    target: &'a ModuleRef,
    hash: Option<&'a ModuleHash>,
    reuse_enabled: bool,
    hints_enabled: bool,
    goal_index: usize,
    goals: &'a [Goal],
    certificates: Option<&'a mut ModuleCertificates>,
}

// One final attempt; recoverable hint misses are accounted before returning this.
struct GoalSearch {
    processor: Processor,
    outcome: Outcome,
    elapsed: std::time::Duration,
    hinted: bool,
}

// A synchronous build's actual proof counts and completed metadata. The cache is
// absent if the build was interrupted or had a fatal error, even if a final event
// displayed complete progress. Only finalized records can seed subsequent verification.
pub struct BuildReport {
    pub status: BuildStatus,
    pub events: Vec<BuildEvent>,
    pub num_success: i32,
    pub num_cached: i32,
    pub goals_done: i32,
    pub goals_total: i32,
    pub cache: Option<ModuleCacheSet>,
}

// Stable source names selected independently for each defining module. Missing
// modules contribute no imported facts; local facts are never filtered.
pub type ImportFilter = HashMap<ModuleRef, HashSet<String>>;

/// Select the evidence a filesystem project may reuse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjectConfig {
    pub cache_policy: CachePolicy,
    pub use_certs: bool,
    /// Require saved proofs for every goal. Never fall back to search.
    pub verify: bool,
    pub check_hashes: bool,
}

impl Default for ProjectConfig {
    fn default() -> Self {
        Self {
            cache_policy: CachePolicy::ReadWrite,
            check_hashes: true,
            use_certs: true,
            verify: false,
        }
    }
}

impl ProjectConfig {
    /// A piped target has no durable identity. Preserve the proof policy only.
    pub(crate) fn for_stdin(self) -> Self {
        Self {
            cache_policy: CachePolicy::Disabled,
            check_hashes: false,
            ..self
        }
    }

    pub(crate) fn uses_hints_only(self) -> bool {
        !self.use_certs && !self.check_hashes && self.cache_policy != CachePolicy::Disabled
    }

    pub fn fresh() -> Self {
        Self {
            cache_policy: CachePolicy::Disabled,
            use_certs: false,
            verify: false,
            check_hashes: false,
        }
    }
}

// The Project is responsible for importing different files and assigning them module ids.
pub struct Project {
    // The selected source directory for resolving imports and editor paths.
    // This may differ from the workspace being edited.
    // Set to "/mock" for mock projects.
    src_dir: PathBuf,

    // Whether we permit loading files from the filesystem
    use_filesystem: bool,

    // For "open" files, we use the content we are storing rather than the content on disk.
    // This can store either test data that doesn't exist on the filesystem at all, or
    // work in progress whose state is "owned" by an IDE via the language server protocol.
    //
    // Maps filename -> (contents, version number).
    // The version number can mean whatever the caller wants it to mean.
    // From vscode, it'll be the vscode version number.
    open_files: HashMap<PathBuf, (String, i32)>,

    // Failed or loading modules have no fingerprint. IDs may change after a reload.
    modules: Vec<ModuleRecord>,
    // Shared ID interpretation for cache-facing goals; reset with module reloads.
    cache_modules: Arc<Vec<ModuleRef>>,

    // module_map maps from a module ref to its id
    module_map: HashMap<ModuleRef, ModuleId>,

    // The module references that we want to build.
    targets: HashSet<ModuleRef>,
    // Only a complete source walk can replace the certificate inventory.
    scanned_library: bool,
    // Named targets owned by the workspace survive closing an editor tab.
    workspace_targets: HashSet<ModuleRef>,

    // Completed builds publish their staged entries atomically. Searches and callbacks
    // never run with this lock held.
    module_caches: Arc<Mutex<ModuleCacheSet>>,
    cache_policy: CachePolicy,
    persistent_cache: Option<PersistentCache>,

    /// All searches in the current build generation observe this token.
    pub build_stopped: Arc<CancellationToken>,

    /// Reuse verified goals whose complete cache identity matches. When false,
    /// every goal is searched again; cached premise advice remains available.
    pub check_hashes: bool,

    /// Reprove each goal and require an independently checked refutation.
    pub use_certs: bool,
    pub(crate) reject_axioms: bool,
    verify: bool,
}

// An error found while importing a module.
// Not an error in the code of the module itself.
#[derive(Debug)]
pub struct LoadError(pub String);

impl From<LoadError> for String {
    fn from(error: LoadError) -> Self {
        error.0
    }
}

impl From<io::Error> for LoadError {
    fn from(error: io::Error) -> Self {
        LoadError(format!("{}", error))
    }
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// An import can fail before there is a compiled module to inspect.
#[derive(Debug)]
pub enum ImportError {
    Unavailable(LoadError),
    Circular(ModuleId),
}

impl From<ImportError> for String {
    fn from(error: ImportError) -> Self {
        match error {
            ImportError::Unavailable(error) => error.into(),
            ImportError::Circular(_) => error.to_string(),
        }
    }
}

impl From<LoadError> for ImportError {
    fn from(error: LoadError) -> Self {
        Self::Unavailable(error)
    }
}

impl fmt::Display for ImportError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Unavailable(error) => error.fmt(f),
            Self::Circular(id) => write!(f, "circular import of module {id}"),
        }
    }
}

// Preserve the established public fingerprint path.
pub use crate::module::ModuleFingerprint;

fn new_modules() -> Vec<ModuleRecord> {
    let mut modules = vec![];
    while modules.len() < FIRST_NORMAL.index() {
        modules.push(ModuleRecord::anonymous());
    }
    modules
}

pub(crate) fn check_valid_module_part(s: &str, error_name: &str) -> Result<(), LoadError> {
    if s.is_empty() {
        return Err(LoadError(format!("empty module part: {}", error_name)));
    }
    if !s.chars().next().unwrap().is_ascii_lowercase() {
        return Err(LoadError(format!(
            "module parts must start with a lowercase letter: {}",
            error_name
        )));
    }
    for char in s.chars() {
        if !char.is_ascii_alphanumeric() && char != '_' {
            return Err(LoadError(format!(
                "invalid character in module name: '{}' in {}",
                char, error_name
            )));
        }
    }
    Ok(())
}

// A manifest opts the checkout into the src layout. A plain src directory
// remains a normal module namespace in a flat library.
fn source_directory(root: &Path) -> PathBuf {
    let src = root.join("src");
    if root.join("acorn.toml").is_file() && src.is_dir() {
        src
    } else {
        root.to_path_buf()
    }
}

// Search the working directory and its ancestors, preferring Venticorn's name
// while accepting existing libraries that use the same source format.
fn find_library(start: &Path) -> Option<PathBuf> {
    const NAMES: [&str; 3] = ["venticorn-library", "acornlib", "acorn-library"];
    for directory in start.ancestors() {
        if directory.join("acorn.toml").is_file()
            || NAMES
                .iter()
                .any(|name| directory.file_name() == Some(std::ffi::OsStr::new(name)))
        {
            return Some(directory.to_path_buf());
        }
        for name in NAMES {
            let candidate = directory.join(name);
            if candidate.is_dir() {
                return Some(candidate);
            }
        }
    }
    None
}

impl Project {
    // A Project where files are imported from the real filesystem.
    pub fn new(root: &str) -> Project {
        let root = if root.starts_with('/') {
            PathBuf::from(root)
        } else {
            let mut d = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            d.push(root);
            d
        };
        Self::with_source_directory(root)
    }

    pub(crate) fn with_source_directory(src_dir: PathBuf) -> Project {
        Project {
            src_dir,
            use_filesystem: true,
            open_files: HashMap::new(),
            modules: new_modules(),
            cache_modules: Arc::new(vec![ModuleRef::Anonymous; FIRST_NORMAL.index()]),
            module_map: HashMap::new(),
            targets: HashSet::new(),
            scanned_library: false,
            workspace_targets: HashSet::new(),
            module_caches: Arc::new(Mutex::new(ModuleCacheSet::default())),
            cache_policy: CachePolicy::MemoryOnly,
            reject_axioms: false,
            persistent_cache: None,
            build_stopped: Arc::new(CancellationToken::new()),
            check_hashes: true,
            use_certs: false,
            verify: false,
        }
    }

    // Resolve a configured library without searching any workspace or working directory.
    pub fn library_override() -> Result<Option<PathBuf>, LoadError> {
        let Some(path) = std::env::var_os("VENTICORN_LIBRARY") else {
            return Ok(None);
        };
        if path.is_empty() {
            return Err(LoadError("VENTICORN_LIBRARY must not be empty".to_string()));
        }
        let path = PathBuf::from(path);
        if !path.is_dir() {
            return Err(LoadError(format!(
                "VENTICORN_LIBRARY is not a directory: {}",
                path.display()
            )));
        }
        Ok(Some(source_directory(&path).canonicalize()?))
    }

    // Discover a library near a real directory without considering process environment.
    pub fn find_local_library(start: &Path) -> Result<Option<PathBuf>, LoadError> {
        let start = start.canonicalize().map_err(|error| {
            LoadError(format!(
                "cannot resolve library search directory {}: {error}",
                start.display()
            ))
        })?;
        if !start.is_dir() {
            return Err(LoadError(format!("not a directory: {}", start.display())));
        }
        find_library(&start)
            .map(|path| {
                source_directory(&path)
                    .canonicalize()
                    .map_err(LoadError::from)
            })
            .transpose()
    }

    // Construct a filesystem project from an independently selected library root.
    pub fn from_library_root(root: PathBuf) -> Result<Project, LoadError> {
        if !root.is_dir() {
            return Err(LoadError(format!(
                "library is not a directory: {}",
                root.display()
            )));
        }
        Ok(Self::with_source_directory(
            source_directory(&root).canonicalize()?,
        ))
    }

    /// Discover a library and apply the verification settings before loading targets.
    pub fn local_with_config(start: &Path, config: ProjectConfig) -> Result<Self, LoadError> {
        Self::with_library(start, None, config)
    }

    pub(crate) fn with_library(
        start: &Path,
        library: Option<&Path>,
        config: ProjectConfig,
    ) -> Result<Self, LoadError> {
        if config.verify
            && (!config.use_certs
                || !matches!(
                    config.cache_policy,
                    CachePolicy::ReadOnly | CachePolicy::ReadWrite
                ))
        {
            return Err(LoadError("verification requires saved certificates".into()));
        }
        if config.check_hashes && config.verify {
            return Err(LoadError(
                "certificate replay cannot skip goals by hash".into(),
            ));
        }
        let mut project = match library {
            Some(path) => Self::from_library_root(start.join(path))?,
            None => Self::new_from_directory_search(start)?,
        };
        project.configure(config);
        Ok(project)
    }

    pub fn local_for_certificates(start: &Path, policy: CachePolicy) -> Result<Self, LoadError> {
        Self::local_with_config(
            start,
            ProjectConfig {
                cache_policy: policy,
                check_hashes: false,
                use_certs: true,
                verify: false,
            },
        )
    }

    pub fn local_with_mode(start: &Path, mode: VerifierMode) -> Result<Self, LoadError> {
        Self::local_with_config(start, mode.config())
    }

    // An explicit library takes precedence. Relative overrides use the process directory.
    pub fn new_from_directory_search(start: &Path) -> Result<Project, LoadError> {
        let root = match Self::library_override()? {
            Some(root) => root,
            None => Self::find_local_library(start)?.ok_or_else(|| {
                LoadError(format!(
                    "no library found from {}. Run inside a project containing venticorn-library or acornlib, or set VENTICORN_LIBRARY to your library directory.",
                    start.display()
                ))
            })?,
        };
        // Both discovery paths already selected and canonicalized the source tree.
        Ok(Self::with_source_directory(root))
    }

    /// Compatibility entry point for callers that want process-based discovery.
    /// Use new_from_directory_search to specify a starting directory.
    pub fn new_local() -> Result<Project, LoadError> {
        Self::new_from_directory_search(&std::env::current_dir()?)
    }

    // A Project where nothing can be imported.
    /// In-memory sources with the same proof policy as a configured project.
    /// Neither input files nor saved proofs are read from disk.
    pub fn mock_with_config(config: ProjectConfig) -> Project {
        let mut project = Self::new_mock();
        project.configure(config);
        project
    }

    pub fn new_mock() -> Project {
        let mut p = Project::new("/mock");
        p.use_filesystem = false;
        p
    }

    // Dropping existing modules lets you update the project for new data.
    // TODO: do this incrementally instead of dropping everything.
    fn drop_modules(&mut self) {
        self.modules = new_modules();
        self.cache_modules = Arc::new(vec![ModuleRef::Anonymous; FIRST_NORMAL.index()]);
        self.module_map = HashMap::new();
    }

    /// Signal every build in this generation while holding only a read lock.
    pub fn stop_builds(&self) {
        self.build_stopped.cancel();
    }

    /// Start a new generation under the project write lock. Processors that
    /// captured the old token continue to see cancellation after the restart.
    pub fn allow_builds(&mut self) {
        self.build_stopped = Arc::new(CancellationToken::new());
    }

    pub fn stop_build(&self) {
        self.stop_builds();
    }

    pub fn allow_build(&mut self) {
        self.allow_builds();
    }

    fn try_add_target(&mut self, module: &ModuleRef) -> Result<(), ImportError> {
        let result = self.load_module_by_ref(module);
        // Keep the failed target so a later build cannot silently succeed.
        self.targets.insert(module.clone());
        result.map(|_| ())
    }

    fn add_target_by_ref(&mut self, module_ref: &ModuleRef) -> bool {
        self.try_add_target(module_ref).is_ok()
    }

    /// Register a named target and retain the cause of a failed load.
    pub fn try_add_target_by_name(&mut self, name: &str) -> Result<(), ImportError> {
        self.try_add_target(&ModuleRef::named(name))
    }

    pub fn add_target_by_name(&mut self, module_name: &str) -> bool {
        self.add_target_by_ref(&ModuleRef::named(module_name))
    }

    /// Add a single in-memory file to a fresh verifier project. Use a file
    /// identity so imports cannot resolve to this target by module name.
    pub(crate) fn add_stdin_target(&mut self, text: String) -> Result<(), ImportError> {
        let path = PathBuf::from("<stdin>");
        self.open_files.insert(path.clone(), (text, 0));
        self.try_add_target(&ModuleRef::File(path))
    }

    // Resolve real files before deciding whether they belong to the library. This
    // keeps relative paths and symlinks identical to imports of the same module.
    pub fn add_target_by_path(&mut self, path: &Path) -> Result<(), LoadError> {
        let canonical;
        let path = if self.use_filesystem {
            canonical = path.canonicalize()?;
            if !canonical.is_file() {
                return Err(LoadError(format!("not a file: {}", path.display())));
            }
            canonical.as_path()
        } else {
            path
        };
        // Legacy projects keep lexical roots and editor overlay keys. Reconcile
        // canonical file targets here without changing editor path identities.
        let canonical_root = if self.use_filesystem && !path.starts_with(&self.src_dir) {
            self.src_dir.canonicalize().ok()
        } else {
            None
        };
        let root = canonical_root.as_deref().unwrap_or(&self.src_dir);
        let module_ref = Self::module_ref_from_path_in_root(path, root)?;
        self.try_add_target(&module_ref)
            .map_err(|error| LoadError(error.to_string()))
    }

    pub(crate) fn builds_workspace(&self) -> bool {
        self.use_filesystem
            && self.cache_policy == CachePolicy::ReadWrite
            && (self.src_dir.join("acorn.toml").is_file()
                || self.src_dir.ends_with("src")
                    && self
                        .src_dir
                        .parent()
                        .is_some_and(|root| root.join("acorn.toml").is_file()))
    }

    /// A manifest selects a workspace. A fallback library may be shared
    /// by many unrelated editor sessions and is only an import source.
    pub(crate) fn load_workspace_targets(&mut self) -> Result<(), LoadError> {
        if self.builds_workspace() {
            let result = self.add_src_targets();
            self.workspace_targets = self
                .targets
                .iter()
                .filter(|m| matches!(m, ModuleRef::Name(_)))
                .cloned()
                .collect();
            result?;
        }
        Ok(())
    }

    /// Compatibility entry point for callers that register the full source tree.
    pub fn add_all_targets(&mut self) -> Result<(), LoadError> {
        self.add_src_targets()
    }

    /// Register source modules below the selected library, excluding exercises.
    pub fn add_src_targets(&mut self) -> Result<(), LoadError> {
        self.scanned_library = false;
        if !self.use_filesystem {
            panic!("cannot add all targets without filesystem access")
        }
        // Leave exercises under a problems directory out of verification for now.
        // The project root itself may have any name.
        let entries = WalkDir::new(&self.src_dir)
            .into_iter()
            .filter_entry(|entry| {
                entry.depth() == 0 || !entry.file_type().is_dir() || entry.file_name() != "problems"
            });
        for entry in entries {
            let entry = entry.map_err(|error| LoadError(error.to_string()))?;
            if entry.file_type().is_file() {
                let path = entry.path();
                if path.extension() == Some(std::ffi::OsStr::new("ac")) {
                    self.add_target_by_path(path)?;
                }
            }
        }
        self.scanned_library = true;
        Ok(())
    }

    // Whether we currently have this version of a file.
    pub fn has_version(&self, path: &PathBuf, version: i32) -> bool {
        if let Some((_, v)) = self.open_files.get(path) {
            &version == v
        } else {
            false
        }
    }

    // Returns None if we don't have this file at all.
    pub fn get_version(&self, path: &PathBuf) -> Option<i32> {
        self.open_files.get(path).map(|(_, version)| *version)
    }

    // Updating a file makes us treat it as "open". When a file is open, we use the
    // content in memory for it, rather than the content on disk.
    // Updated files are also added as build targets.
    pub fn update_file(
        &mut self,
        path: PathBuf,
        content: &str,
        version: i32,
    ) -> Result<(), LoadError> {
        if self.has_version(&path, version) {
            // No need to do anything
            return Ok(());
        }
        let module_ref = self.module_ref_from_path(&path)?;
        // Cached modules may depend on this file, even if its earlier load failed
        // or it is being opened in the editor for the first time.
        // For now, drop everything and reload the targets.
        self.drop_modules();
        self.open_files.insert(path, (content.to_string(), version));
        // Load the changed source first, then each remaining target once.
        self.targets.remove(&module_ref);
        let mut reload_modules: Vec<_> = self.targets.iter().cloned().collect();
        reload_modules.sort();
        self.add_target_by_ref(&module_ref);
        for module_ref in &reload_modules {
            self.add_target_by_ref(module_ref);
        }
        Ok(())
    }

    pub fn close_file(&mut self, path: PathBuf) -> Result<(), LoadError> {
        if !self.open_files.contains_key(&path) {
            // No need to do anything
            return Ok(());
        }
        let module_ref = self.module_ref_from_path(&path)?;
        self.open_files.remove(&path);
        self.drop_modules();
        if !self.workspace_targets.contains(&module_ref) {
            self.targets.remove(&module_ref);
        }
        let targets = self.targets.clone();
        for target in targets {
            self.add_target_by_ref(&target);
        }
        Ok(())
    }

    pub(crate) fn uses_hints_only(&self) -> bool {
        !self.use_certs && !self.check_hashes && self.cache_policy != CachePolicy::Disabled
    }

    pub(crate) fn configure(&mut self, config: ProjectConfig) {
        self.verify = config.verify;
        self.use_certs = config.use_certs;
        self.check_hashes = config.check_hashes;
        self.set_cache_policy(if config.verify {
            CachePolicy::ReadOnly
        } else {
            config.cache_policy
        });
    }

    // Set explicit persistence policy without changing library selection. Disabling
    // caches also bypasses in-process reuse, including externally supplied builders.
    pub fn set_cache_policy(&mut self, policy: CachePolicy) {
        self.cache_policy = policy;
        self.persistent_cache = if self.use_filesystem
            && matches!(policy, CachePolicy::ReadOnly | CachePolicy::ReadWrite)
        {
            PersistentCache::new(&self.src_dir, policy == CachePolicy::ReadWrite)
        } else {
            None
        };
    }

    /// Directory against which named modules are resolved.
    pub fn src_dir(&self) -> &Path {
        &self.src_dir
    }

    /// The configured persistent cache location. Inspecting it does not create it.
    pub fn build_dir(&self) -> Option<&Path> {
        self.persistent_cache
            .as_ref()
            .map(PersistentCache::directory)
    }

    // A read-only snapshot of successful entries from completed builds.
    pub fn cached_build(&self) -> ModuleCacheSet {
        if self.cache_policy == CachePolicy::Disabled {
            return ModuleCacheSet::default();
        }
        let mut cache = self.module_caches.lock().unwrap().clone();
        if let Some(storage) = &self.persistent_cache {
            for (id, hash) in self.current_disk_hashes() {
                let module = &self.modules[id.index()].descriptor;
                let env = self.get_env_by_id(id).unwrap();
                let goals = env
                    .iter_goals()
                    .map(|node| self.cache_goal_context(&node))
                    .collect::<Vec<_>>();
                let Some(record) = storage.record(module, &hash, &goals, |id| {
                    self.modules
                        .get(id.index())
                        .map(|module| module.descriptor.clone())
                }) else {
                    continue;
                };
                if !storage.matches(&record) {
                    continue;
                }
                let mut dependencies = env
                    .proof_dependencies()
                    .into_iter()
                    .map(|id| self.modules[id.index()].descriptor.clone())
                    .collect::<Vec<_>>();
                dependencies.sort();
                dependencies.dedup();
                // A disk result promotes current obligations, but must not erase
                // advisory hints learned earlier in this process.
                let premises = cache
                    .get(module)
                    .map(|entry| entry.theorem_premises().clone())
                    .unwrap_or_default();
                cache.insert_completed(
                    module.clone(),
                    hash,
                    dependencies,
                    goals
                        .iter()
                        .map(|goal| (goal.first_line, goal.last_line))
                        .collect(),
                    goals.iter().map(CachedGoal::new).collect(),
                    premises,
                );
            }
        }
        cache
    }

    fn module_ids(&self) -> impl Iterator<Item = ModuleId> {
        // Checked allocation keeps every occupied index representable, even
        // when the exclusive upper bound itself no longer fits in u16.
        (FIRST_NORMAL.index()..self.modules.len())
            .map(|i| ModuleId::from_index(i).expect("allocated module id"))
    }

    // Read all source bytes again before disk reuse/publication. An open editor
    // snapshot or a dependency changed on disk must not become a saved success.
    fn current_disk_hashes(&self) -> HashMap<ModuleId, ModuleHash> {
        fn visit(
            project: &Project,
            id: ModuleId,
            hashes: &mut HashMap<ModuleId, ModuleHash>,
            visiting: &mut HashSet<ModuleId>,
            stale: &mut HashSet<ModuleId>,
            unsaved: &HashSet<PathBuf>,
        ) -> Option<ModuleHash> {
            if let Some(hash) = hashes.get(&id) {
                return Some(hash.clone());
            }
            if stale.contains(&id) || !visiting.insert(id) {
                return None;
            }
            let result = (|| {
                let env = project.get_env_by_id(id)?;
                let path = project.path_from_module_id(id)?.canonicalize().ok()?;
                if unsaved.contains(&path) {
                    return None;
                }
                let text = std::fs::read_to_string(path).ok()?;
                let mut hash = ModuleHasher::new(&text);
                for dependency in env.proof_dependencies() {
                    let dependency_hash =
                        visit(project, dependency, hashes, visiting, stale, unsaved)?;
                    hash.add_dependency(
                        &project.modules[dependency.index()].descriptor,
                        dependency_hash.fingerprint(),
                    );
                }
                let hash = hash.finish();
                (project.get_module_hash(id) == Some(&hash)).then_some(hash)
            })();
            visiting.remove(&id);
            if let Some(hash) = &result {
                hashes.insert(id, hash.clone());
            } else {
                stale.insert(id);
            }
            result
        }
        let mut hashes = HashMap::new();
        let mut visiting = HashSet::new();
        let mut stale = HashSet::new();
        if self.use_filesystem {
            // Editor keys retain their original URI paths. An unsaved overlay
            // reached through a symlink or lexical alias must also exclude the
            // canonical named module and every importer from persistence.
            let unsaved = self
                .open_files
                .iter()
                .filter_map(|(path, (text, _))| {
                    let canonical = path.canonicalize().ok()?;
                    (std::fs::read_to_string(&canonical).ok().as_deref() != Some(text.as_str()))
                        .then_some(canonical)
                })
                .collect::<HashSet<_>>();
            for id in self.module_ids() {
                visit(self, id, &mut hashes, &mut visiting, &mut stale, &unsaved);
            }
        }
        hashes
    }

    fn certificate_manifest(&self) -> Option<crate::manifest::Manifest> {
        let root = self.persistent_cache.as_ref()?.certificate_root(false)?;
        crate::manifest::Manifest::load(&root).ok()
    }

    fn sources_match(&self, id: ModuleId, manifest: &crate::manifest::Manifest) -> bool {
        let matches = |id: ModuleId| {
            let record = &self.modules[id.index()];
            matches!((&record.descriptor,record.content_hash),
                (ModuleRef::Name(name),Some(hash)) if manifest.matches_entry(name,hash))
        };
        matches(id) && self.all_proof_dependencies(id).into_iter().all(matches)
    }

    /// Load previous proof candidates for one module without scanning the library.
    pub fn saved_certificates(&self, module: &ModuleRef) -> Option<CertificateStore> {
        if !self.use_certs {
            return None;
        }
        let root = self.persistent_cache.as_ref()?.certificate_root(false)?;
        crate::build_cache::CertificateCache::load_module(&root, module)
    }

    /// Candidates from unfinished work are never authoritative. Strict
    /// verification only reads the last complete certificate store.
    fn selection_candidates(&self, module: &ModuleRef) -> Option<CertificateStore> {
        let mut saved = self.saved_certificates(module);
        if self.use_certs && !self.verify {
            if let Some(root) = self
                .persistent_cache
                .as_ref()
                .and_then(|p| p.certificate_root(false))
            {
                if root.symlink_metadata().is_ok_and(|meta| meta.is_dir()) {
                    if let Some(mut partial) = crate::build_cache::CertificateCache::load_module(
                        &root.join(".partial"),
                        module,
                    ) {
                        saved
                            .get_or_insert_with(Default::default)
                            .certs
                            .append(&mut partial.certs);
                    }
                }
            }
        }
        saved
    }

    /// Start a fresh replay pass for the selected module.
    pub fn certificate_worklist(&self, module: &ModuleRef) -> Option<CertificateWorklist> {
        self.saved_certificates(module)
            .map(CertificateStore::into_worklist)
    }

    fn persist_certificates(&self, builder: &mut Builder) {
        if self.verify || self.cache_policy != CachePolicy::ReadWrite {
            return;
        }
        let Some(cache) = builder
            .certificates()
            .or_else(|| builder.partial_certificates())
        else {
            return;
        };
        let Some(storage) = &self.persistent_cache else {
            return;
        };
        let current = self.current_disk_hashes();
        let verified_source = |module: &ModuleRef| {
            let id = *self.module_map.get(module)?;
            current.get(&id)?;
            self.get_module_content_hash(id)
        };
        if !self
            .targets
            .iter()
            .any(|m| !matches!(m, ModuleRef::Anonymous) && verified_source(m).is_some())
        {
            return;
        }
        let Some(root) = storage.certificate_root(true) else {
            builder.log_global("could not open certificate cache directory".into());
            return;
        };
        let result = if builder.status.is_good() {
            let complete = self.scanned_library
                && builder.single_goal.is_none()
                && self.open_files.is_empty()
                && self
                    .targets
                    .iter()
                    .all(|m| verified_source(m).is_some() && cache.get(m).is_some());
            cache.save_with_sources(&root, verified_source, complete)
        } else {
            cache.save_partial(&root, |module| verified_source(module).is_some())
        };
        if let Err(error) = result {
            builder.log_global(format!("could not save certificates: {error}"));
        }
    }

    fn persist_completed(&self, completed: &ModuleCacheSet) {
        let Some(storage) = &self.persistent_cache else {
            return;
        };
        if self.cache_policy != CachePolicy::ReadWrite {
            return;
        }
        for (id, hash) in self.current_disk_hashes() {
            let module = &self.modules[id.index()].descriptor;
            let Some(cached) = completed.get(module) else {
                continue;
            };
            let env = self.get_env_by_id(id).unwrap();
            let goals = env
                .iter_goals()
                .map(|node| self.cache_goal_context(&node))
                .collect::<Vec<_>>();
            if cached.module_hash() != &hash || !cached.matches_goals(&goals) {
                continue;
            }
            if let Some(record) = storage.record(module, &hash, &goals, |id| {
                self.modules
                    .get(id.index())
                    .map(|module| module.descriptor.clone())
            }) {
                storage.save(&record.with_premises(cached.theorem_premises()));
            }
        }
    }

    // Resolve disk advice only after the build policy is known. This never creates
    // successful goal metadata or loads a module named by a cache payload.
    fn seed_persistent_advice(&self, builder: &mut Builder) {
        if self.cache_policy == CachePolicy::Disabled || builder.dataset.is_some() {
            return;
        }
        let Some(storage) = &self.persistent_cache else {
            return;
        };
        let loaded = self
            .module_ids()
            .filter(|id| self.get_env_by_id(*id).is_some())
            .filter_map(|id| {
                let module = &self.modules[id.index()].descriptor;
                Some((HintModule::from_loaded(module)?, module.clone()))
            })
            .collect::<BTreeMap<_, _>>();
        for (id, _) in self.current_disk_hashes() {
            let module = &self.modules[id.index()].descriptor;
            if !self.targets.contains(module) {
                continue;
            }
            if let Some(premises) =
                storage.advisory_premises(module, |identity| loaded.get(identity).cloned())
            {
                builder.seed_advisory_premises(module.clone(), premises);
            }
        }
    }

    pub(crate) fn target_names(&self) -> Vec<String> {
        self.targets
            .iter()
            .filter_map(|m| m.import_name().map(str::to_owned))
            .collect()
    }

    /// Use the resolved identity, including canonical file and import aliases.
    pub(crate) fn only_target(&self) -> Result<&ModuleRef, String> {
        if self.targets.len() != 1 {
            return Err("--line requires exactly one target".into());
        }
        self.targets
            .iter()
            .next()
            .ok_or_else(|| "--line requires a target".into())
    }

    /// Convenience constructor for clients that keep a builder across callbacks.
    pub fn builder<'a>(&self, event_handler: impl FnMut(BuildEvent) + 'a) -> Builder<'a> {
        Builder::for_project(self, event_handler)
    }

    /// Run an existing builder against this project.
    pub fn build(&self, builder: &mut Builder) {
        builder.bind(self).run();
        self.update_build_cache(builder);
    }

    // Publish a completed build once. A strict run can consume certificates
    // but must never update them even on a writable project.
    fn update_build_cache(&self, builder: &mut Builder) {
        // An editor mutation can retire the view between traversal and publication.
        // Keep the read guard through this check and the cache update.
        if self.build_stopped.is_cancelled() {
            return;
        }
        if self.use_certs {
            if !self.verify && !builder.reverify {
                self.persist_certificates(builder);
            }
        } else if self.cache_policy != CachePolicy::Disabled {
            if let Some(completed) = builder.cache() {
                self.module_caches
                    .lock()
                    .unwrap()
                    .merge_completed(completed);
                if builder.status.is_good() && builder.dataset.is_none() {
                    self.persist_completed(completed);
                }
            }
        }
    }

    pub(crate) fn cache_goal_context(&self, node: &NodeCursor) -> Goal {
        let mut goal = node.goal().expect("parsed goal");
        if !self.use_certs {
            goal.cache_modules = Some(self.cache_modules.clone());
        }
        goal
    }

    // Create a prover for each goal in this environment, and call the callback on it.
    // An error status makes us stop early.
    // Return the combined build status.
    // Slow version that is more simple, for debugging.
    pub fn for_each_prover_slow(
        &self,
        env: &Environment,
        callback: &mut impl FnMut(Prover, Goal) -> bool,
    ) {
        for node in env.iter_goals() {
            let goal_context = self.cache_goal_context(&node);
            let mut prover = self.prover_for_node(&node, false);
            prover.set_goal(&goal_context);
            if !callback(prover, goal_context) {
                return;
            }
        }
    }

    // Create a prover for each goal in this environment, and call the callback on it.
    // An error status makes us stop early.
    // Return the combined build status.
    // Fast version that tries to clone prover state rather than rebuilding.
    pub fn for_each_prover_fast(
        &self,
        env: &Environment,
        callback: &mut impl FnMut(Prover, Goal) -> bool,
    ) {
        self.for_each_prover_fast_filtered(env, None, callback);
    }

    // Apply an optional module-qualified filter only to imported facts.
    pub fn for_each_prover_fast_filtered(
        &self,
        env: &Environment,
        filter: Option<&ImportFilter>,
        callback: &mut impl FnMut(Prover, Goal) -> bool,
    ) {
        if env.nodes.is_empty() {
            // Nothing to prove
            return;
        }
        let mut node = NodeCursor::new(&env, 0);
        let mut prover = self.prover_at_scope(&node, node.entry_scope(), filter, false);

        loop {
            if prover.proof_scope() != node.entry_scope() {
                prover = self.prover_at_scope(&node, node.entry_scope(), filter, false);
            }
            if !self.for_each_prover_fast_helper(&prover, &mut node, filter, callback) {
                break;
            }
            if !node.has_next() {
                break;
            }
            if let Some(fact) = node.get_fact() {
                prover.add_fact(fact);
            }
            node.next();
        }
    }

    // Create a prover for every goal within this node, and call the callback on it.
    // Returns true if we should keep building, false if we should stop.
    // Prover should have all facts loaded before node, but nothing for node itself.
    // This should leave node the same way it found it, although it can mutate it
    // mid-operation.
    // If we return false, node can be left in some unusable state.
    fn for_each_prover_fast_helper(
        &self,
        prover: &Prover,
        node: &mut NodeCursor,
        filter: Option<&ImportFilter>,
        callback: &mut impl FnMut(Prover, Goal) -> bool,
    ) -> bool {
        if !node.requires_verification() {
            // There's nothing to do here
            return true;
        }

        let mut prover = if prover.proof_scope() == node.entry_scope() {
            prover.clone()
        } else {
            self.prover_at_scope(node, node.entry_scope(), filter, false)
        };
        if node.num_children() > 0 {
            // We need to recurse into children
            node.descend(0);
            loop {
                if !self.for_each_prover_fast_helper(&prover, node, filter, callback) {
                    return false;
                }

                if let Some(fact) = node.get_fact() {
                    prover.add_fact(fact);
                }
                if node.has_next() {
                    node.next();
                } else {
                    break;
                }
            }
            node.ascend();
        }

        let mut goals = node.terminal_goals().peekable();
        while let Some(cursor) = goals.next() {
            let goal_context = self.cache_goal_context(&cursor);
            if prover.proof_scope() != &goal_context.proof_scope {
                prover = self.prover_at_scope(&cursor, &goal_context.proof_scope, filter, true);
            }
            if goals.peek().is_none() {
                prover.set_goal(&goal_context);
                return callback(prover, goal_context);
            }
            let mut attempt = prover.clone();
            attempt.set_goal(&goal_context);
            if !callback(attempt, goal_context) {
                return false;
            }
        }

        true
    }

    // Does the build and returns all events when it's done, rather than asynchronously.
    pub fn sync_build(&self) -> (BuildStatus, Vec<BuildEvent>) {
        let report = self.sync_build_report();
        (report.status, report.events)
    }

    pub fn sync_build_report(&self) -> BuildReport {
        let mut events = vec![];
        let (status, metrics, cache) = {
            let mut builder = Builder::for_project(self, |event| events.push(event));
            self.build(&mut builder);
            (builder.status, builder.metrics, builder.take_cache())
        };
        BuildReport {
            status,
            events,
            num_success: metrics.num_success,
            num_cached: metrics.num_cached,
            goals_done: metrics.goals_done,
            goals_total: metrics.goals_total,
            cache,
        }
    }

    // Set the file content. This has priority over the actual filesystem.
    pub fn mock(&mut self, filename: &str, content: &str) {
        assert!(!self.use_filesystem);
        // Keep virtual module paths rooted in the project, including on
        // platforms where a leading slash alone has no drive.
        let path = Path::new(filename);
        let path = match path.strip_prefix("/mock") {
            Ok(relative) => self.src_dir.join(relative),
            Err(_) => path.to_owned(),
        };
        let version = self.get_version(&path).map_or(0, |version| {
            version.checked_add(1).expect("mock file version overflow")
        });
        self.update_file(path, content, version)
            .expect("mock file update failed");
    }

    /// Combined fingerprint, including transitive proof dependencies.
    pub fn get_hash(&self, module_id: ModuleId) -> Option<ModuleFingerprint> {
        Some(self.get_module_hash(module_id)?.fingerprint())
    }

    /// Source snapshot used for parsing, including unsaved editor changes.
    pub fn module_source(&self, id: ModuleId) -> Option<&str> {
        self.modules.get(id.index())?.source.as_deref()
    }

    /// Digest of the loaded source before normalization, excluding imports.
    pub fn get_module_content_hash(&self, module_id: ModuleId) -> Option<blake3::Hash> {
        self.modules.get(module_id.index())?.content_hash
    }

    pub fn get_module_hash(&self, module_id: ModuleId) -> Option<&ModuleHash> {
        self.modules.get(module_id.index())?.module_hash.as_ref()
    }

    pub fn get_module_by_id(&self, module_id: ModuleId) -> &Module {
        match self.modules.get(module_id.index()) {
            Some(module) => &module.state,
            None => &Module::None,
        }
    }

    // Loading a file for another editor tab must not grant access to its names.
    pub(crate) fn library_module(
        &self,
        name: &str,
        scope: &crate::proof_scope::ProofScope,
    ) -> Option<ModuleId> {
        let id = *self.module_map.get(&ModuleRef::named(name))?;
        (scope.imports().contains(&id) || self.dependencies_in_scope(scope).contains(&id))
            .then_some(id)
    }

    pub fn get_module_by_ref(&self, module_ref: &ModuleRef) -> &Module {
        match self.module_map.get(module_ref) {
            Some(id) => self.get_module_by_id(*id),
            None => &Module::None,
        }
    }

    fn hover_label(
        &self,
        env: &Environment,
        info: &TokenInfo,
    ) -> Result<String, crate::code_generator::Error> {
        let generator = CodeGenerator::new(&env.bindings);
        let label = match &info.entity {
            NamedEntity::Value(value) => generator.hover_value(value, &info.text)?,
            NamedEntity::Unresolved(value) => {
                generator.hover_value(&value.clone().to_generic_value(), &info.text)?
            }
            NamedEntity::Type(ty) => format!("type {}", generator.hover_type(ty)?),
            NamedEntity::UnresolvedType(ty) => {
                let params = ty.params.iter().cloned().map(AcornType::Variable).collect();
                let display = AcornType::Data(ty.datatype.clone(), params);
                format!("type {}", generator.hover_type(&display)?)
            }
            NamedEntity::Module(id) => match self.modules.get(id.index()).map(|m| &m.descriptor) {
                Some(ModuleRef::Name(name)) => format!("module {name}"),
                _ => info.to_string(),
            },
            NamedEntity::Typeclass(class) => format!(
                "typeclass {}",
                env.bindings
                    .get_name_for_typeclass(class)
                    .unwrap_or(&info.text)
            ),
            NamedEntity::Instance(..) => info.to_string(),
        };
        Ok(label)
    }

    /// Retrieve a datatype declaration through its canonical module, even after re-export.
    pub fn datatype_declaration(&self, data: &crate::acorn_type::Datatype) -> Option<&str> {
        self.get_bindings(data.module_id)?
            .declaration_text(&LocalName::unqualified(&data.name))
    }

    /// Keep nested bindings when a reference belongs to the current module.
    /// Foreign names already carry the declaring module, including extensions.
    fn declaration_env<'a>(
        &'a self,
        scope: &'a Environment,
        module: ModuleId,
    ) -> Option<&'a Environment> {
        if module == scope.module_id {
            Some(scope)
        } else {
            self.get_env_by_id(module)
        }
    }

    fn definition_site(
        &self,
        module: ModuleId,
        name: &LocalName,
        bindings: &BindingMap,
    ) -> Option<tower_lsp::lsp_types::Location> {
        let range = *bindings.get_definition_range(name)?;
        let uri = self.document_url(&self.path_from_module_id(module)?)?;
        Some(tower_lsp::lsp_types::Location { uri, range })
    }

    /// Resolve a reference to the original declaration, including through imports.
    pub fn definition_location(
        &self,
        env: &Environment,
        line: u32,
        character: u32,
    ) -> Option<tower_lsp::lsp_types::Location> {
        let (scope, _, info) = env.find_token(Position::new(line, character))?;
        let (module, name) = info.documentation_key()?;
        let bindings = &self.declaration_env(scope, module)?.bindings;
        self.definition_site(module, &name, bindings)
    }

    fn definition_link(
        &self,
        module: ModuleId,
        name: &LocalName,
        bindings: &BindingMap,
    ) -> Option<MarkedString> {
        let site = self.definition_site(module, name, bindings)?;
        let start = site.range.start;
        // Only checked names and local file URIs can create active Markdown.
        let url = site.uri;
        let path = url.as_str().replace('(', "%28").replace(')', "%29");
        Some(MarkedString::String(format!(
            "[Go to {}]({}#{},{})",
            name,
            path,
            start.line + 1,
            start.character + 1
        )))
    }

    /// Resolve an exact hover span in a checked module.
    pub fn hover(&self, env: &Environment, line: u32, character: u32) -> Option<Hover> {
        let (scope, range, info) = env.find_token(Position::new(line, character))?;
        // Some checked terms cannot be expressed in the current namespace.
        // Keep their semantic display and range without exposing generator errors.
        let label = self
            .hover_label(scope, info)
            .unwrap_or_else(|_| info.to_string());
        let signature = MarkedString::LanguageString(LanguageString {
            language: "acorn".to_owned(),
            value: label,
        });
        let (docs, declaration, link) = match &info.entity {
            NamedEntity::Module(module) => (
                self.get_env_by_id(*module)
                    .and_then(|env| env.module_docs()),
                None,
                None,
            ),
            _ => info
                .documentation_key()
                .and_then(|(module, name)| {
                    let bindings = &self.declaration_env(scope, module)?.bindings;
                    Some((
                        bindings.documentation(&name),
                        bindings.declaration_text(&name),
                        self.definition_link(module, &name, bindings),
                    ))
                })
                .unwrap_or_default(),
        };
        let declaration = declaration.filter(
            |text| !matches!(&signature,MarkedString::LanguageString(sig) if sig.value==*text),
        );
        let contents = if docs.is_none() && link.is_none() && declaration.is_none() {
            HoverContents::Scalar(signature)
        } else {
            let mut parts = vec![signature];
            // Source comments always stay literal, even next to a generated link.
            if let Some(text) = docs {
                parts.push(MarkedString::LanguageString(LanguageString {
                    language: "plaintext".to_owned(),
                    value: text.to_owned(),
                }));
            }
            if let Some(text) = declaration {
                parts.push(MarkedString::LanguageString(LanguageString {
                    language: "acorn".to_owned(),
                    value: text.to_owned(),
                }));
            }
            parts.extend(link);
            HoverContents::Array(parts)
        };
        Some(Hover {
            contents,
            range: Some(range),
        })
    }

    /// The set of known module identities, including dependencies, in unspecified order.
    pub fn iter_modules(&self) -> impl Iterator<Item = (&ModuleRef, ModuleId)> {
        self.module_map.iter().map(|(key, &id)| (key, id))
    }

    pub fn get_env_by_id(&self, module_id: ModuleId) -> Option<&Environment> {
        if let Module::Ok(env) = self.get_module_by_id(module_id) {
            Some(env)
        } else {
            None
        }
    }

    pub fn get_env_by_ref(&self, module_ref: &ModuleRef) -> Option<&Environment> {
        if let Some(module_id) = self.module_map.get(&module_ref) {
            self.get_env_by_id(*module_id)
        } else {
            None
        }
    }

    // A targeted load can finish with a secondary error several imports away
    // from the actual cycle. Keep the location of the closing edge.
    pub(crate) fn circular_import(&self) -> Option<(&ModuleRef, &compilation::CompilationError)> {
        self.modules.iter().find_map(|module| match &module.state {
            Module::Error(error) if error.circular.is_some() => Some((&module.descriptor, error)),
            _ => None,
        })
    }

    pub fn errors(&self) -> Vec<(ModuleId, &compilation::CompilationError)> {
        let mut errors = vec![];
        for (module_id, module) in self.modules.iter().enumerate() {
            if let Module::Error(e) = &module.state {
                errors.push((
                    ModuleId::from_index(module_id).expect("allocated module id"),
                    e,
                ));
            }
        }
        errors
    }

    fn read_file(&mut self, path: &PathBuf) -> Result<String, LoadError> {
        if let Some((content, _)) = self.open_files.get(path) {
            return Ok(content.clone());
        }
        if !self.use_filesystem {
            return Err(LoadError(format!("no mocked file for: {}", path.display())));
        }
        match std::fs::read_to_string(&path) {
            Ok(s) => Ok(s),
            Err(e) => Err(LoadError(format!(
                "error loading {}: {}",
                path.display(),
                e
            ))),
        }
    }

    // Returns a load error if this isn't a valid path for an acorn file.
    pub fn module_ref_from_path(&self, path: &Path) -> Result<ModuleRef, LoadError> {
        Self::module_ref_from_path_in_root(path, &self.src_dir)
    }

    fn module_ref_from_path_in_root(path: &Path, root: &Path) -> Result<ModuleRef, LoadError> {
        if path.extension() != Some(std::ffi::OsStr::new("ac")) {
            return Err(LoadError(format!(
                "path {} does not end with .ac",
                path.display()
            )));
        }
        let relative = match path.strip_prefix(root) {
            Ok(relative) => relative,
            Err(_) => return Ok(ModuleRef::File(path.to_path_buf())),
        };
        let components: Vec<_> = relative
            .components()
            .map(|comp| comp.as_os_str().to_string_lossy())
            .collect();
        let mut name = String::new();
        for (i, component) in components.iter().enumerate() {
            let part = if i + 1 == components.len() {
                if i > 0 && component == "default.ac" {
                    break;
                }
                if !component.ends_with(".ac") {
                    return Err(LoadError(format!(
                        "path {} does not end with .ac",
                        path.display()
                    )));
                }
                component[..component.len() - 3].to_string()
            } else {
                component.to_string()
            };
            if i > 0 {
                name.push('.');
            }
            name.push_str(&part);
            check_valid_module_part(&part, &name)?;
        }

        Ok(ModuleRef::Name(name))
    }

    pub fn path_from_module_name(&self, module_name: &str) -> Result<PathBuf, LoadError> {
        let mut path = self.src_dir.clone();
        for part in module_name.split('.') {
            check_valid_module_part(part, module_name)?;
            path.push(part);
        }
        let file = path.with_extension("ac");
        let default = path.join("default.ac");
        let present = |path: &Path| {
            self.open_files.contains_key(path) || (self.use_filesystem && path.is_file())
        };
        // A nested default.ac belongs to its parent. Loading it again by
        // the file stem would create a second module ID for the same types.
        if let Some(parent) = module_name.strip_suffix(".default") {
            if present(&file) {
                return Err(LoadError(format!(
                    "{} is the entry point of '{parent}', import '{parent}' instead of '{module_name}'",
                    file.display()
                )));
            }
        }
        match (present(&file), present(&default)) {
            (true, true) => Err(LoadError(format!(
                "ambiguous module '{module_name}': both {} and {} exist",
                file.display(),
                default.display()
            ))),
            (false, true) => Ok(default),
            _ => Ok(file),
        }
    }

    fn resolve_module_path(&self, module_ref: &ModuleRef) -> Result<PathBuf, LoadError> {
        match module_ref {
            ModuleRef::Name(name) => self.path_from_module_name(name),
            ModuleRef::File(path) => Ok(path.clone()),
            ModuleRef::Anonymous => Err(LoadError("anonymous module has no source file".into())),
        }
    }

    /// Use library-relative filenames in diagnostics while retaining external paths.
    pub fn display_path(&self, module: &ModuleRef) -> String {
        let Some(path) = self.path_from_module_ref(module) else {
            return module.to_string();
        };
        path.strip_prefix(&self.src_dir)
            .unwrap_or(&path)
            .display()
            .to_string()
    }

    pub fn path_from_module_ref(&self, module_ref: &ModuleRef) -> Option<PathBuf> {
        self.resolve_module_path(module_ref).ok()
    }

    // Mock paths are lexical keys, so keep the drive out of lookup and
    // add it only when the file URL format requires an absolute path.
    pub(crate) fn document_url(&self, path: &Path) -> Option<Url> {
        #[cfg(windows)]
        if !self.use_filesystem && path.has_root() && !path.is_absolute() {
            return Url::from_file_path(Path::new(r"C:\").join(path)).ok();
        }
        Url::from_file_path(path).ok()
    }

    pub fn url_from_module_ref(&self, module_ref: &ModuleRef) -> Option<Url> {
        self.document_url(&self.path_from_module_ref(module_ref)?)
    }

    pub fn open_urls(&self) -> impl Iterator<Item = (Url, i32)> + '_ {
        self.open_files
            .iter()
            .filter_map(|(path, (_, version))| self.document_url(path).map(|url| (url, *version)))
    }

    /// Only a checkout of the bundled library has a known public source tree.
    pub(crate) fn bundled_source_base(&self) -> Option<&'static str> {
        let root = &self.src_dir;
        (root.ends_with("vscode/extension/acornlib")
            && root
                .ancestors()
                .nth(3)?
                .join("venticornlib.lock.json")
                .is_file())
        .then_some("https://github.com/johnclyde/venticorn/blob/main/vscode/extension/acornlib")
    }

    pub(crate) fn module_source_path(&self, id: ModuleId) -> Option<String> {
        let name = self.modules.get(id.index())?.descriptor.import_name()?;
        let path = self.path_from_module_name(name).ok()?;
        Some(
            path.strip_prefix(&self.src_dir)
                .ok()?
                .to_str()?
                .replace('\\', "/"),
        )
    }

    pub fn path_from_module_id(&self, module_id: ModuleId) -> Option<PathBuf> {
        self.path_from_module_ref(&self.modules.get(module_id.index())?.descriptor)
    }

    // Treat a present prelude as an ordinary proof dependency. Its own
    // dependencies must load without inheriting the unfinished prelude.
    fn prelude(&mut self) -> compilation::Result<Option<ModuleId>> {
        use crate::compilation::ErrorSource;
        let descriptor = ModuleRef::named("prelude");
        if self
            .module_map
            .get(&descriptor)
            .is_some_and(|id| matches!(self.get_module_by_id(*id), Module::Loading))
        {
            return Ok(None);
        }
        let token = Token::empty();
        if !self.module_map.contains_key(&descriptor) {
            let path = self
                .resolve_module_path(&descriptor)
                .map_err(|e| token.error(&e.to_string()))?;
            if !self.open_files.contains_key(&path) && !(self.use_filesystem && path.is_file()) {
                return Ok(None);
            }
        }
        let id = self
            .load_module_by_ref(&descriptor)
            .map_err(|e| token.error(&format!("could not load prelude: {e:?}")))?;
        self.get_bindings(id)
            .ok_or_else(|| token.error("error in 'prelude' module"))?;
        Ok(Some(id))
    }

    // Loads a module from cache if possible, or else from the filesystem.
    // Module names are a .-separated list where each one must be [a-z_].
    // The last component can be a source file or a directory with a default.ac entry.
    // load returns an error if the module-loading process itself has an error.
    // For example, we might have an invalid name, the file might not exist, or this
    // might be a circular import.
    // If there is an error in the file, the load will return a module id, but the module
    // for the id will have an error.
    // If "open" is passed, then we cache this file's content in open files.
    fn load_module_by_ref(&mut self, module_ref: &ModuleRef) -> Result<ModuleId, ImportError> {
        if let Some(module_id) = self.module_map.get(&module_ref) {
            if *module_id < FIRST_NORMAL {
                panic!("module {} should not be loadable", module_id);
            }
            if let Module::Loading = self.get_module_by_id(*module_id) {
                return Err(ImportError::Circular(*module_id));
            }
            return Ok(*module_id);
        }

        let path = self.resolve_module_path(module_ref)?;
        let text = self.read_file(&path)?;

        // Load first so the prelude may explicitly depend on this module
        // regardless of the order in which targets were discovered.
        let prelude = if module_ref.import_name() == Some("prelude") {
            Ok(None)
        } else {
            self.prelude()
        };
        if let Some(id) = self.module_map.get(module_ref) {
            return Ok(*id);
        }

        // Give this module an id before parsing it, so that we can catch circular imports.
        let module_id = ModuleId::from_index(self.modules.len())
            .ok_or_else(|| LoadError("too many modules in project".into()))?;
        self.modules.push(ModuleRecord::loading(module_ref.clone()));
        Arc::make_mut(&mut self.cache_modules).push(module_ref.clone());
        self.module_map.insert(module_ref.clone(), module_id);

        let mut env = Environment::new(module_id);
        let tokens = Token::scan(&text);
        // Enforce the source policy before admitting cached evidence. The
        // lexer distinguishes a keyword from comments and identifiers.
        let forbidden = if self.reject_axioms {
            tokens.iter().find(|t| t.token_type == TokenType::Axiom)
        } else {
            None
        };
        let module = if let Some(token) = forbidden {
            use crate::compilation::ErrorSource;
            Module::Error(token.error("axiom keyword is not allowed in strict mode"))
        } else if let Err(e) = prelude.and_then(|id| {
            if let Some(id) = id {
                let owner = self.get_bindings(id).expect("loaded prelude");
                env.bindings.import_prelude(self, owner)?;
            }
            env.add_tokens(self, tokens)
        }) {
            Module::Error(e)
        } else {
            Module::Ok(env)
        };
        let fingerprint = if let Module::Ok(env) = &module {
            // Imports local to nested proofs also contribute transitive identity.
            env.proof_dependencies()
                .into_iter()
                .map(|id| {
                    Some((
                        &self.modules.get(id.index())?.descriptor,
                        self.get_hash(id)?,
                    ))
                })
                .collect::<Option<Vec<_>>>()
                .map(|dependencies| {
                    let mut hasher = ModuleHasher::new(&text);
                    for (descriptor, fingerprint) in dependencies {
                        hasher.add_dependency(descriptor, fingerprint);
                    }
                    hasher.finish()
                })
        } else {
            None
        };
        self.modules[module_id.index()].finish_loading(module, fingerprint, text);

        Ok(module_id)
    }

    pub fn load_module_by_name(&mut self, module_name: &str) -> Result<ModuleId, ImportError> {
        let module_ref = ModuleRef::named(module_name);
        self.load_module_by_ref(&module_ref)
    }

    // Verification identity includes imports from nested proof scopes. Keep this
    // separate from all_dependencies, whose exported-fact visibility is narrower.
    fn all_proof_dependencies(&self, original_module_id: ModuleId) -> Vec<ModuleId> {
        fn append(
            project: &Project,
            module_id: ModuleId,
            seen: &mut HashSet<ModuleId>,
            output: &mut Vec<ModuleId>,
        ) {
            let Some(env) = project.get_env_by_id(module_id) else {
                return;
            };
            for dependency in env.proof_dependencies() {
                if seen.insert(dependency) {
                    append(project, dependency, seen, output);
                    output.push(dependency);
                }
            }
        }
        let mut output = vec![];
        let mut seen = HashSet::from([original_module_id]);
        append(self, original_module_id, &mut seen, &mut output);
        output
    }

    // Appends all dependencies, including chains of direct dependencies.
    // Ie, if A imports B and B imports C, then A depends on B and C.
    // The order will be the "pop order", so that each module is added only
    // after all of its dependencies are added.
    pub fn all_dependencies(&self, original_module_id: ModuleId) -> Vec<ModuleId> {
        let mut answer = vec![];
        let mut seen = HashSet::new();
        self.append_dependencies(&mut seen, &mut answer, original_module_id);
        answer
    }

    // Helper function for all_dependencies.
    // Returns "false" if we have already seen this dependency.
    // Does not append module_id itself. If we want it, add that in last.
    fn append_dependencies(
        &self,
        seen: &mut HashSet<ModuleId>,
        output: &mut Vec<ModuleId>,
        module_id: ModuleId,
    ) -> bool {
        if !seen.insert(module_id) {
            return false;
        }
        if let Module::Ok(env) = self.get_module_by_id(module_id) {
            for dep in env.bindings.direct_dependencies() {
                if self.append_dependencies(seen, output, dep) {
                    output.push(dep);
                }
            }
        }
        true
    }

    fn dependencies_in_scope(&self, scope: &crate::proof_scope::ProofScope) -> Vec<ModuleId> {
        let mut output = vec![];
        let mut seen = HashSet::new();
        for &module in scope.imports() {
            if self.append_dependencies(&mut seen, &mut output, module) {
                output.push(module);
            }
        }
        output
    }

    // An absent module in a supplied filter contributes no propositions.
    // Only the absence of the entire filter requests every exported fact.
    fn facts_from_dependencies(
        &self,
        dependencies: impl IntoIterator<Item = ModuleId>,
        filter: Option<&ImportFilter>,
    ) -> Vec<Fact> {
        let mut facts = Vec::new();
        for dependency in dependencies {
            let selected = match filter {
                None => None,
                Some(filter) => match filter.get(&self.modules[dependency.index()].descriptor) {
                    Some(names) => Some(names),
                    None => continue,
                },
            };
            if let Some(env) = self.get_env_by_id(dependency) {
                facts.extend(env.importable_facts_filtered(selected));
            }
        }
        facts
    }

    pub(crate) fn imported_facts_in_scope(
        &self,
        scope: &crate::proof_scope::ProofScope,
        filter: Option<&ImportFilter>,
    ) -> Vec<Fact> {
        self.facts_from_dependencies(self.dependencies_in_scope(scope), filter)
    }

    // Fresh authority is installed before any fact can trigger specialization.
    pub fn prover_for_node(&self, node: &NodeCursor, _verbose: bool) -> Prover {
        self.prover_at_scope(node, node.goal_scope(), None, true)
    }

    fn prover_at_scope(
        &self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        filter: Option<&ImportFilter>,
        include_children: bool,
    ) -> Prover {
        self.try_prover_at_scope(node, scope, filter, include_children)
            .unwrap_or_else(|error| Processor::failed_setup(self, scope.clone(), error))
    }

    /// Build a prover only after all visible facts normalize in the selected scope.
    pub fn try_prover_for_node(
        &self,
        node: &NodeCursor,
        _verbose: bool,
    ) -> Result<Prover, BuildError> {
        self.try_prover_at_scope(node, node.goal_scope(), None, true)
    }

    fn try_prover_at_scope(
        &self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        filter: Option<&ImportFilter>,
        include_children: bool,
    ) -> Result<Processor, BuildError> {
        let mut prover = Processor::in_scope(self, scope);
        for fact in node.facts_in_scope(self, scope, filter, include_children) {
            prover.ingest_fact(fact)?;
        }
        Ok(prover)
    }

    pub fn get_bindings(&self, module_id: ModuleId) -> Option<&BindingMap> {
        if let Module::Ok(env) = self.get_module_by_id(module_id) {
            Some(&env.bindings)
        } else {
            None
        }
    }

    // All facts that the given module imports.
    pub fn imported_facts(&self, module_id: ModuleId) -> Vec<Fact> {
        self.imported_facts_filtered(module_id, None)
    }

    pub fn imported_facts_filtered(
        &self,
        module_id: ModuleId,
        filter: Option<&ImportFilter>,
    ) -> Vec<Fact> {
        self.facts_from_dependencies(self.all_dependencies(module_id), filter)
    }

    // Complete against an already evaluated module. Unknown modules have no invented symbols.
    pub fn get_completions(
        &self,
        path: Option<&Path>,
        env_line: u32,
        prefix: &str,
    ) -> Option<Vec<CompletionItem>> {
        // Complete only the token at the cursor, never an earlier word or comment text.
        if prefix.contains("//") || prefix.ends_with(char::is_whitespace) {
            return None;
        }
        let word_start = prefix
            .char_indices()
            .rev()
            .find(|(_, ch)| !Token::identifierish(*ch) && *ch != '.')
            .map_or(0, |(index, ch)| index + ch.len_utf8());
        let word = &prefix[word_start..];
        if word.is_empty() {
            return None;
        }
        let parts: Vec<_> = prefix.split_whitespace().collect();
        if parts.first() == Some(&"from") {
            // Parse the import prefix without loading paths or accepting punctuation as names.
            let tokens = Token::scan(prefix);
            let mut index = 1;
            let mut components = vec![];
            loop {
                let token = tokens.get(index)?;
                if token.token_type != TokenType::Identifier {
                    return None;
                }
                components.push(token.text());
                index += 1;
                match tokens.get(index)?.token_type {
                    TokenType::Dot => index += 1,
                    TokenType::Import => {
                        index += 1;
                        break;
                    }
                    _ => return None,
                }
            }
            loop {
                if tokens.get(index)?.token_type != TokenType::Identifier {
                    return None;
                }
                index += 1;
                match tokens.get(index)?.token_type {
                    TokenType::Comma => index += 1,
                    TokenType::NewLine if index + 1 == tokens.len() => break,
                    _ => return None,
                }
            }
            let module_ref = ModuleRef::Name(components.join("."));
            let env = self.get_env_by_ref(&module_ref)?;
            return env.bindings.get_completions(word, true, self);
        }
        if parts.first() == Some(&"import") {
            // Module-path discovery is separate from completing names within a loaded module.
            return None;
        }
        let module_ref = self.module_ref_from_path(path?).ok()?;
        let env = self.get_env_by_ref(&module_ref)?.env_for_line(env_line);
        env.get_completions(self, env_line, word)
    }

    // Expects the module to load successfully and for there to be no errors in the loaded module.
    // Only for testing.
    pub fn expect_ok(&mut self, module_name: &str) -> ModuleId {
        let module_id = self.load_module_by_name(module_name).expect("load failed");
        match self.get_module_by_id(module_id) {
            Module::Ok(_) => module_id,
            Module::Error(e) => panic!("error in {}: {}", module_name, e),
            _ => panic!("logic error"),
        }
    }

    // This expects there to be an error during loading itself.
    #[cfg(test)]
    fn expect_load_err(&mut self, module_name: &str) {
        assert!(matches!(
            self.load_module_by_name(module_name),
            Err(ImportError::Unavailable(_))
        ));
    }

    // This expects the module to load, but for there to be an error in the loaded module.
    #[cfg(test)]
    fn expect_module_err(&mut self, module_name: &str) {
        let module_id = self.load_module_by_name(module_name).expect("load failed");
        if let Module::Error(_) = self.get_module_by_id(module_id) {
            // What we expected
        } else {
            panic!("expected error");
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod theorem_hint_tests;

#[cfg(test)]
mod scope_cache_tests;

#[cfg(test)]
mod source_visibility_tests;

#[cfg(test)]
mod reference_tests;

#[test]
fn prelude_is_a_hashed_dependency_and_bad_preludes_are_errors() {
    fn hash(value: &str) -> ModuleFingerprint {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/prelude.ac",
            &format!("type Item: axiom\nlet item: Item = axiom\nlet flag: Bool = {value}"),
        );
        project.mock(
            "/mock/main.ac",
            "let other: Item = item\nlet bar: Bool = not flag",
        );
        let module = project.expect_ok("main");
        project.get_hash(module).unwrap()
    }
    let mut dep = Project::new_mock();
    dep.mock("/mock/base.ac", "let flag: Bool = true");
    dep.mock("/mock/prelude.ac", "from base import flag");
    dep.mock("/mock/client.ac", "let bar: Bool = flag");
    dep.expect_ok("base");
    dep.expect_ok("client");
    assert_ne!(hash("true"), hash("false"));
    let mut project = Project::new_mock();
    project.mock("/mock/prelude.ac", "let flag: Bool = unknown");
    project.mock("/mock/main.ac", "theorem easy { true }");
    let id = project.load_module_by_name("main").unwrap();
    assert!(project.get_env_by_id(id).is_none());
}
