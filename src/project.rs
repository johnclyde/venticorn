// Modified for Venticorn.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};
use std::{fmt, io};

use tower_lsp::lsp_types::{
    CompletionItem, Hover, HoverContents, LanguageString, MarkedString, Position, Url,
};
use walkdir::WalkDir;

use crate::acorn_type::AcornType;
use crate::binding_map::BindingMap;
use crate::block::{Node, NodeCursor};
use crate::builder::{BuildEvent, BuildStatus, Builder};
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
use crate::prover::{Outcome, Prover};
use crate::token::{Token, TokenType};
use crate::token_map::TokenInfo;
use crate::verifier::VerifierMode;

struct ModuleCertificates {
    candidates: Option<CertificateWorklist>,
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
    certificates: &'a mut Option<ModuleCertificates>,
}

// One final attempt; recoverable hint misses are accounted before returning this.
struct GoalSearch {
    prover: Prover,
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
            use_certs: false,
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
    // The root directory of the library, used to resolve imports.
    // This may differ from the workspace being edited.
    // Set to "/mock" for mock projects.
    library_root: PathBuf,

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

    // Completed builds publish their staged entries atomically. Searches and callbacks
    // never run with this lock held.
    module_caches: Arc<Mutex<ModuleCacheSet>>,
    cache_policy: CachePolicy,
    persistent_cache: Option<PersistentCache>,

    // Used as a flag to stop a build in progress.
    pub build_stopped: Arc<AtomicBool>,

    /// Reuse verified goals whose complete cache identity matches. When false,
    /// every goal is searched again; cached premise advice remains available.
    pub check_hashes: bool,

    /// Reprove each goal and require an independently checked refutation.
    pub use_certs: bool,
    verify: bool,
}

// An error found while importing a module.
// Not an error in the code of the module itself.
#[derive(Debug)]
pub struct LoadError(pub String);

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
        Self::with_library_root(root)
    }

    pub(crate) fn with_library_root(library_root: PathBuf) -> Project {
        Project {
            library_root,
            use_filesystem: true,
            open_files: HashMap::new(),
            modules: new_modules(),
            cache_modules: Arc::new(vec![ModuleRef::Anonymous; FIRST_NORMAL.index()]),
            module_map: HashMap::new(),
            targets: HashSet::new(),
            module_caches: Arc::new(Mutex::new(ModuleCacheSet::default())),
            cache_policy: CachePolicy::MemoryOnly,
            persistent_cache: None,
            build_stopped: Arc::new(AtomicBool::new(false)),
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
        Ok(Self::with_library_root(
            source_directory(&root).canonicalize()?,
        ))
    }

    /// Discover a library and apply the verification settings before loading targets.
    pub fn local_with_config(start: &Path, config: ProjectConfig) -> Result<Self, LoadError> {
        if config.verify
            && (!config.use_certs
                || !matches!(
                    config.cache_policy,
                    CachePolicy::ReadOnly | CachePolicy::ReadWrite
                ))
        {
            return Err(LoadError("verification requires saved certificates".into()));
        }
        if config.check_hashes && config.use_certs {
            return Err(LoadError(
                "certificate replay cannot skip goals by hash".into(),
            ));
        }
        let mut project = Self::new_from_directory_search(start)?;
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
        Ok(Self::with_library_root(root))
    }

    /// Compatibility entry point for callers that want process-based discovery.
    /// Use new_from_directory_search to specify a starting directory.
    pub fn new_local() -> Result<Project, LoadError> {
        Self::new_from_directory_search(&std::env::current_dir()?)
    }

    // A Project where nothing can be imported.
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

    // You only need read access to an RwLock<Project> to stop the build.
    // When the build is stopped, threads that didn't stop the build themselves should
    // finish any long-running process with an "interrupted" behavior, and give up their
    // locks on the project.
    pub fn stop_build(&self) {
        self.build_stopped
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }

    // You need to have write access to a RwLock<Project> to re-allow the build.
    //
    // To change the project, acquire a read lock, stop the build, acquire a write lock, mess
    // around with the project state however you wanted, then re-allow the build.
    //
    // This asymmetry ensures that when we quickly stop and re-allow the build, any build in
    // progress will in fact stop.
    pub fn allow_build(&mut self) {
        self.build_stopped = Arc::new(AtomicBool::new(false));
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
        let canonical_root = if self.use_filesystem && !path.starts_with(&self.library_root) {
            self.library_root.canonicalize().ok()
        } else {
            None
        };
        let root = canonical_root.as_deref().unwrap_or(&self.library_root);
        let module_ref = Self::module_ref_from_path_in_root(path, root)?;
        self.try_add_target(&module_ref)
            .map_err(|error| LoadError(error.to_string()))
    }

    // Adds a target for all files in this directory.
    pub fn add_all_targets(&mut self) -> Result<(), LoadError> {
        if !self.use_filesystem {
            panic!("cannot add all targets without filesystem access")
        }
        // Leave exercises under a problems directory out of verification for now.
        // The project root itself may have any name.
        let entries = WalkDir::new(&self.library_root)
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
        let mut reload_modules = vec![module_ref.clone()];
        // Cached modules may depend on this file, even if its earlier load failed
        // or it is being opened in the editor for the first time.
        // For now, drop everything and reload the targets.
        // TODO: figure out precisely which ones are invalidated.
        self.drop_modules();
        for target in &self.targets {
            reload_modules.push(target.clone());
        }
        self.open_files.insert(path, (content.to_string(), version));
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
        self.targets.remove(&module_ref);
        let targets = self.targets.clone();
        for target in targets {
            self.add_target_by_ref(&target);
        }
        Ok(())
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
            PersistentCache::new(&self.library_root, policy == CachePolicy::ReadWrite)
        } else {
            None
        };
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

    /// Load previous proof candidates for one module without scanning the library.
    pub fn saved_certificates(&self, module: &ModuleRef) -> Option<CertificateStore> {
        if !self.use_certs {
            return None;
        }
        let root = self.persistent_cache.as_ref()?.certificate_root(false)?;
        crate::build_cache::CertificateCache::load_module(&root, module)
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
        let Some(cache) = builder.certificates() else {
            return;
        };
        let Some(storage) = &self.persistent_cache else {
            return;
        };
        let current = self.current_disk_hashes();
        let selected = |module: &ModuleRef| {
            self.module_map
                .get(module)
                .is_some_and(|id| current.contains_key(id))
        };
        if !self
            .targets
            .iter()
            .any(|m| matches!(m, ModuleRef::Name(_)) && selected(m))
        {
            return;
        }
        let Some(root) = storage.certificate_root(true) else {
            builder.log_info("could not open certificate cache directory".into());
            return;
        };
        if let Err(error) = cache.save_selected(&root, selected) {
            builder.log_info(format!("could not save certificates: {error}"));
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

    // Create a single-build handler using the last completed cache snapshot.
    // The builder does not borrow the project, so callers retain their existing ownership model.
    pub fn builder<'a>(&self, event_handler: impl FnMut(BuildEvent) + 'a) -> Builder<'a> {
        if self.use_certs {
            Builder::new(event_handler)
        } else {
            Builder::with_cache(self.cached_build(), event_handler)
        }
    }

    // Builds all open modules, logging build events.
    // Returns the build status.
    pub fn build(&self, builder: &mut Builder) {
        if (self.verify && !self.use_certs) || (self.use_certs && builder.dataset.is_some()) {
            builder.log_info("certificate verification cannot collect training data".into());
            builder.status = BuildStatus::Error;
            builder.finish_build(false);
            return;
        }
        if let Some((module, line)) = builder.single_goal.clone() {
            if let Err(error) = self.build_selected_goal(&module, line, builder) {
                builder.log_info(error);
                builder.status = BuildStatus::Error;
            }
            builder.finish_build(true);
            return;
        }
        // Build in alphabetical order by module name for consistency.
        let mut targets = self.targets.iter().collect::<Vec<_>>();
        targets.sort();

        builder.log_info(format!(
            "verifying modules: {}",
            targets
                .iter()
                .map(|target| target.to_string())
                .collect::<Vec<_>>()
                .join(", ")
        ));

        // The first phase is the "loading phase". We load modules and look for errors.
        // If there are errors, we won't try to do proving.
        let mut envs = vec![];
        for target in &targets {
            let module = self.get_module_by_ref(target);
            match module {
                Module::Ok(env) => {
                    builder.module_loaded(&env);
                    envs.push((target, env));
                }
                Module::Error(e) => {
                    if e.secondary {
                        if builder.log_secondary_errors {
                            builder.log_info(format!("import error: {}", e));
                        }
                        builder.status = BuildStatus::Error;
                    } else {
                        builder.log_loading_error(target, e);
                    }
                }
                Module::None => {
                    // Targets are supposed to be loaded already.
                    builder.log_info(format!("error: module {} is not loaded", target));
                    builder.status = BuildStatus::Error;
                }
                Module::Loading => {
                    // Happens if there's a circular import. A more localized error should
                    // show up elsewhere, so let's just log.
                    builder.log_info(format!("error: module {} stuck in loading", target));
                    builder.status = BuildStatus::Error;
                }
            }
        }

        if builder.status.is_error() {
            builder.finish_build(false);
            return;
        }

        if self.use_certs {
            builder.start_certificates();
        } else {
            self.seed_persistent_advice(builder);
        }
        builder.loading_phase_complete();

        // The second pass is the "proving phase".
        for (target, env) in envs {
            self.verify_target(target, env, builder);
            if builder.status.is_error() {
                builder.finish_build(false);
                return;
            }
        }
        builder.finish_build(
            !self
                .build_stopped
                .load(std::sync::atomic::Ordering::Relaxed)
                && builder.goals_done == builder.goals_total,
        );
        if self.use_certs {
            self.persist_certificates(builder);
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

    /// Resolve the selected source line on this build. Earlier and later goals
    /// are not visited, so the result cannot stand in for a completed module.
    fn build_selected_goal(
        &self,
        target: &ModuleRef,
        line: u32,
        builder: &mut Builder,
    ) -> Result<(), String> {
        let env = self
            .get_env_by_ref(target)
            .ok_or_else(|| format!("cannot load {target}"))?;
        let path = env.path_for_line(line).map_err(|error| {
            format!("no proposition for line {} in {target}: {error}", line + 1)
        })?;
        let node = NodeCursor::from_path(env, &path);
        let mut goal = node.goal()?;
        goal.cache_modules = Some(self.cache_modules.clone());
        builder.goals_total = 1;
        builder.loading_phase_complete();
        if builder.stop_if_requested(&self.build_stopped) {
            return Ok(());
        }
        let mut certificates = self.use_certs.then(|| ModuleCertificates {
            candidates: self.certificate_worklist(target),
            output: CertificateStore::default(),
        });
        if self.verify {
            if let Some(pending) = certificates.as_mut().and_then(|c| c.candidates.as_mut()) {
                // Repeated display names are ordered by the same postorder traversal
                // as a full build. Skip earlier entries without checking unrelated goals.
                let mut occurrence = 0;
                for earlier in env.iter_goals() {
                    if earlier.path() == path {
                        break;
                    }
                    if earlier.goal()?.name == goal.name {
                        occurrence += 1;
                    }
                }
                pending.skip_occurrences(&goal.name, occurrence);
            }
            builder.module_proving_started(target);
            self.require_certificate(
                &node,
                &goal,
                certificates
                    .as_mut()
                    .expect("certificate mode checked at build start"),
                builder,
            );
            builder.module_proving_complete(target);
            return Ok(());
        }
        let mut context = ModuleVerification {
            target,
            hash: None,
            reuse_enabled: false,
            hints_enabled: false,
            goal_index: 0,
            goals: &[],
            certificates: &mut certificates,
        };
        let prover = if !self.use_certs
            && !self.check_hashes
            && self.cache_policy != CachePolicy::Disabled
        {
            self.filtered_prover_for_node(target,&node).ok_or_else(||format!("no usable cached premises for {target} at line {}. Run verification with --cache first.",line+1))?
        } else {
            self.prover_for_node(&node, false)
        };
        builder.module_proving_started(target);
        if builder.verbose {
            builder.log_info(format!("proving {} ...", goal.name));
        }
        self.prove(prover, None, &node, goal, &mut context, builder);
        builder.module_proving_complete(target);
        Ok(())
    }

    pub(crate) fn cache_goal_context(&self, node: &NodeCursor) -> Goal {
        let mut goal = node.goal().expect("parsed goal");
        goal.cache_modules = Some(self.cache_modules.clone());
        goal
    }

    // Verifies all goals within this target.
    // Returns the status for this file alone.
    fn verify_target(&self, target: &ModuleRef, env: &Environment, builder: &mut Builder) {
        let dependencies = env
            .proof_dependencies()
            .into_iter()
            .map(|id| self.modules[id.index()].descriptor.clone())
            .collect();
        let goals = env
            .iter_goals()
            .map(|node| self.cache_goal_context(&node))
            .collect::<Vec<_>>();
        let ranges = goals
            .iter()
            .map(|goal| (goal.first_line, goal.last_line))
            .collect::<Vec<_>>();
        let hash = self.get_module_hash(env.module_id);
        builder.module_proving_started_with_metadata(
            target,
            dependencies,
            hash.cloned(),
            Some(ranges.len()),
        );
        let mut certificates = self.use_certs.then(|| ModuleCertificates {
            candidates: self.certificate_worklist(target),
            output: CertificateStore::default(),
        });
        let reuse_requested = !self.use_certs
            && self.check_hashes
            && self.cache_policy != CachePolicy::Disabled
            && builder.dataset.is_none();
        let dependencies_verified = reuse_requested
            && self
                .all_proof_dependencies(env.module_id)
                .into_iter()
                .all(|id| {
                    let Some(dependency) = self.get_env_by_id(id) else {
                        return false;
                    };
                    builder.previous_cache().matches(
                        &self.modules[id.index()].descriptor,
                        self.get_module_hash(id),
                        &dependency
                            .iter_goals()
                            .map(|node| self.cache_goal_context(&node))
                            .collect::<Vec<_>>(),
                    )
                });
        // Reuse policy belongs with the parsed module graph. The builder only records
        // outcomes and retains compatible snapshots of completed evidence.
        let reuse_enabled = dependencies_verified;
        if builder.stop_if_requested(&self.build_stopped) {
            builder.module_proving_complete(target);
            return;
        }
        // Declaration ranges come from this parse, independently of proof reuse.
        if builder.include_declarations {
            for node in &env.nodes {
                if node.is_structural() {
                    builder.log_verified(node.first_line(), node.last_line());
                    if builder.stop_if_requested(&self.build_stopped) {
                        builder.module_proving_complete(target);
                        return;
                    }
                }
            }
        }
        if self.verify {
            // In read-only mode the checker reconstructs all facts from the
            // selected cursor. Never prepare a search graph or a hint fallback.
            let proofs = certificates
                .as_mut()
                .expect("certificate mode checked at build start");
            for (node, goal) in env.iter_goals().zip(&goals) {
                if builder.stop_if_requested(&self.build_stopped) {
                    break;
                }
                self.require_certificate(&node, goal, proofs, builder);
                if builder.status.is_error() {
                    break;
                }
            }
        } else if reuse_enabled && builder.previous_cache().matches(target, hash, &goals) {
            // Retain one complete hint per theorem, not one clone per nested goal.
            for node in &env.nodes {
                if node.num_goals() > 0 {
                    self.retain_theorem_premises(target, Some(&node.block_name()), builder);
                }
            }
            for goal in &goals {
                if builder.stop_if_requested(&self.build_stopped) {
                    break;
                }
                builder.cached_goal_finished(goal);
            }
        } else if !env.nodes.is_empty() {
            let mut context = ModuleVerification {
                target,
                hash,
                reuse_enabled,
                hints_enabled: !self.use_certs
                    && self.cache_policy != CachePolicy::Disabled
                    && builder.dataset.is_none(),
                goal_index: 0,
                goals: &goals,
                certificates: &mut certificates,
            };
            let mut node = NodeCursor::new(env, 0);
            let mut prover = self.prover_at_scope(&node, node.entry_scope(), None, false, false);
            loop {
                if prover.proof_scope() != node.entry_scope() {
                    prover = self.prover_at_scope(&node, node.entry_scope(), None, false, false);
                }
                let keep_going = match self.reuse_verified_block(&node, &mut context, builder) {
                    Some(keep_going) => keep_going,
                    None => {
                        let guided = if context.hints_enabled && node.node().num_goals() > 0 {
                            Self::cached_premises(builder, target, &node)
                                .and_then(|premises| self.make_guided_prover(env, &node, premises))
                        } else {
                            None
                        };
                        self.verify_build_node(
                            &prover,
                            guided.as_ref(),
                            &mut node,
                            &mut context,
                            builder,
                        )
                    }
                };
                if !keep_going {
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

        builder.module_proving_complete(target);
        if let Some(entries) = certificates {
            if let Some(pending) = entries.candidates {
                builder.unused_certs += pending.unused();
            }
            builder.finish_certificates(target, entries.output);
        }
    }

    // Skip prover construction only if every current obligation in the block
    // matches completed typed evidence, including its complete enclosing scope.
    fn reuse_verified_block(
        &self,
        node: &NodeCursor,
        context: &mut ModuleVerification,
        builder: &mut Builder,
    ) -> Option<bool> {
        if builder.stop_if_requested(&self.build_stopped) {
            return Some(false);
        }
        if !context.reuse_enabled {
            return None;
        }
        let hash = context.hash?;
        let end = context.goal_index + node.node().num_goals();
        let goals = &context.goals[context.goal_index..end];
        if !goals.iter().enumerate().all(|(offset, goal)| {
            builder.previous_cache().matches_prefix(
                context.target,
                hash,
                goal,
                context.goal_index + offset,
            )
        }) {
            return None;
        }
        if !goals.is_empty() {
            self.retain_theorem_premises(context.target, Some(&node.top_block_name()), builder);
        }
        for goal in goals {
            if builder.stop_if_requested(&self.build_stopped) {
                return Some(false);
            }
            builder.cached_goal_finished(goal);
            context.goal_index += 1;
        }
        Some(true)
    }

    // Children are checked before their containing goal. Only earlier siblings
    // enter the prover, so neither future declarations nor the goal itself leak in.
    fn verify_build_node(
        &self,
        prover: &Prover,
        guided: Option<&Prover>,
        node: &mut NodeCursor,
        context: &mut ModuleVerification,
        builder: &mut Builder,
    ) -> bool {
        if builder.stop_if_requested(&self.build_stopped) {
            return false;
        }
        if !node.requires_verification() {
            return true;
        }
        let changed = prover.proof_scope() != node.entry_scope();
        let mut prover = if changed {
            self.prover_at_scope(node, node.entry_scope(), None, false, false)
        } else {
            prover.clone()
        };
        let mut guided = if changed {
            self.guided_at_scope(node, node.entry_scope(), false, context, builder)
        } else {
            guided.cloned()
        };
        if node.num_children() > 0 {
            node.descend(0);
            loop {
                if !self.verify_build_node(&prover, guided.as_ref(), node, context, builder) {
                    return false;
                }
                if let Some(fact) = node.get_fact() {
                    if let Some(guided) = &mut guided {
                        guided.add_fact(fact.clone());
                    }
                    prover.add_fact(fact);
                }
                if !node.has_next() {
                    break;
                }
                node.next();
            }
            node.ascend();
        }
        if node.node().has_goal() {
            // A child completion callback can cancel before its parent is reached.
            if builder.stop_if_requested(&self.build_stopped) {
                return false;
            }
            let goal = self.cache_goal_context(&node);
            let reused = context.reuse_enabled
                && context.hash.is_some_and(|hash| {
                    builder.previous_cache().matches_prefix(
                        context.target,
                        hash,
                        &goal,
                        context.goal_index,
                    )
                });
            context.goal_index += 1;
            if reused {
                let theorem = context.hints_enabled.then(|| node.top_block_name());
                self.retain_theorem_premises(context.target, theorem.as_deref(), builder);
                builder.cached_goal_finished(&goal);
            } else {
                if prover.proof_scope() != &goal.proof_scope {
                    prover = self.prover_at_scope(node, &goal.proof_scope, None, true, false);
                    guided = self.guided_at_scope(node, &goal.proof_scope, true, context, builder);
                }
                if !self.prove(prover, guided, node, goal, context, builder) {
                    return false;
                }
            }
        }
        true
    }

    // Resolve advisory names against current facts only. Body sources are recognized
    // as metadata here, then admitted in their ordinary lexical order by traversal.
    // The public ImportFilter continues to affect imports only.
    // Nested goals share the enclosing theorem's recommendation, while
    // their own proof scope determines which of those facts may be used.
    fn cached_premises<'a>(
        builder: &'a Builder,
        target: &ModuleRef,
        node: &NodeCursor,
    ) -> Option<&'a PremiseSet> {
        builder
            .previous_cache()
            .theorem_premises(target, &node.top_block_name())
    }

    fn guided_at_scope(
        &self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        include_children: bool,
        context: &ModuleVerification,
        builder: &Builder,
    ) -> Option<Prover> {
        if !context.hints_enabled {
            return None;
        }
        let premises = Self::cached_premises(builder, context.target, node)?;
        self.make_guided_prover_in_scope(node, premises, scope, include_children)
    }

    /// Only consult hints for the selected theorem. Never treat a cached
    /// success as evidence for the interactive goal.
    pub(crate) fn filtered_prover_for_node(
        &self,
        target: &ModuleRef,
        node: &NodeCursor,
    ) -> Option<Prover> {
        let mut builder = Builder::with_cache(ModuleCacheSet::default(), |_| {});
        self.seed_persistent_advice(&mut builder);
        let premises = Self::cached_premises(&builder, target, node)?;
        self.make_guided_prover_in_scope(node, premises, node.goal_scope(), true)
    }

    fn make_guided_prover(
        &self,
        _env: &Environment,
        node: &NodeCursor,
        premises: &PremiseSet,
    ) -> Option<Prover> {
        self.make_guided_prover_in_scope(node, premises, node.entry_scope(), false)
    }

    fn make_guided_prover_in_scope(
        &self,
        node: &NodeCursor,
        premises: &PremiseSet,
        scope: &crate::proof_scope::ProofScope,
        include_children: bool,
    ) -> Option<Prover> {
        let mut remaining = premises.clone();
        let mut prover = Prover::with_scope(self, false, scope.clone());
        let imported = self.dependencies_in_scope(scope);
        let selected = imported
            .iter()
            .filter_map(|id| self.get_env_by_id(*id))
            .flat_map(|dependency| {
                dependency
                    .nodes
                    .iter()
                    .filter(|node| node.importable())
                    .map(|n| (n, crate::proof_step::Truthiness::Factual, false))
            })
            .chain(
                node.local_nodes(include_children)
                    .into_iter()
                    .map(|(node, truthiness)| (node, truthiness, true)),
            );
        for (selected_node, truthiness, local) in selected {
            let selected = selected_node
                .source()
                .and_then(|source| source.qualified_name())
                .and_then(|(id, name)| {
                    let module = &self.modules.get(id.index())?.descriptor;
                    if premises
                        .get(module)
                        .is_some_and(|names| names.contains(&name))
                    {
                        if let Some(names) = remaining.get_mut(module) {
                            names.remove(&name);
                        }
                        Some(())
                    } else {
                        None
                    }
                })
                .is_some();
            if selected
                || truthiness == crate::proof_step::Truthiness::Hypothetical
                || selected_node.supplies_alias(scope)
                || (local && !selected_node.importable())
            {
                if let Some(fact) = selected_node.get_fact_with_truthiness(truthiness) {
                    prover.add_fact(fact);
                }
            }
        }
        fn recognize_body(project: &Project, node: &Node, remaining: &mut PremiseSet) {
            if let Some(block) = node.get_block() {
                for child in block.proof_nodes() {
                    if let Some((id, name)) =
                        child.source().and_then(|source| source.qualified_name())
                    {
                        if let Some(module) = project.modules.get(id.index()) {
                            if let Some(names) = remaining.get_mut(&module.descriptor) {
                                names.remove(&name);
                            }
                        }
                    }
                    recognize_body(project, child, remaining);
                }
            }
        }
        // Recognition is metadata only; future body facts are never ingested here.
        let root = node.root_node();
        recognize_body(self, root, &mut remaining);
        remaining
            .values()
            .all(|names| names.is_empty())
            .then_some(prover)
    }

    fn retain_theorem_premises(
        &self,
        target: &ModuleRef,
        theorem: Option<&str>,
        builder: &mut Builder,
    ) {
        if let Some(theorem) = theorem {
            let premises = builder
                .previous_cache()
                .theorem_premises(target, theorem)
                .cloned();
            builder.record_theorem_premises(theorem, premises);
        }
    }

    fn collect_theorem_premises(&self, prover: &Prover) -> Option<PremiseSet> {
        let mut premises = PremiseSet::new();
        for (module_id, name) in prover.get_useful_source_names()? {
            let module = self.modules.get(module_id.index())?.descriptor.clone();
            if module == ModuleRef::Anonymous {
                return None;
            }
            premises.entry(module).or_default().insert(name);
        }
        Some(premises)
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
        let mut prover = self.prover_at_scope(&node, node.entry_scope(), filter, false, false);

        loop {
            if prover.proof_scope() != node.entry_scope() {
                prover = self.prover_at_scope(&node, node.entry_scope(), filter, false, false);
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
            self.prover_at_scope(node, node.entry_scope(), filter, false, false)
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

        if node.node().has_goal() {
            let goal_context = self.cache_goal_context(&node);
            if prover.proof_scope() != &goal_context.proof_scope {
                prover = self.prover_at_scope(node, &goal_context.proof_scope, filter, true, false);
            }
            prover.set_goal(&goal_context);
            if !callback(prover, goal_context) {
                return false;
            }
        }

        true
    }

    // A short hinted attempt never mutates the full prover. Only bounded search
    // misses retry; errors, cancellation, inconsistency and unusable successes
    // remain terminal and are reported by the normal proof-acceptance path.
    fn search_goal(
        &self,
        mut prover: Prover,
        guided: Option<Prover>,
        builder: &mut Builder,
    ) -> Option<GoalSearch> {
        let mut fallback = false;
        if !prover.has_immediate_outcome() {
            if let Some(mut guided) = guided {
                if builder.stop_if_requested(&self.build_stopped) {
                    return None;
                }
                builder.hinted_searches += 1;
                let start = std::time::Instant::now();
                let outcome = guided.search_for_contradiction(500, 0.1, false);
                let elapsed = start.elapsed();
                if builder.stop_if_requested(&self.build_stopped) {
                    builder.search_attempt_finished(&guided, elapsed);
                    return None;
                }
                if matches!(
                    outcome,
                    Outcome::Exhausted | Outcome::Constrained | Outcome::Timeout
                ) {
                    builder.search_attempt_finished(&guided, elapsed);
                    fallback = true;
                } else {
                    return Some(GoalSearch {
                        prover: guided,
                        outcome,
                        elapsed,
                        hinted: true,
                    });
                }
            }
        }
        if builder.stop_if_requested(&self.build_stopped) {
            return None;
        }
        if fallback {
            builder.hint_fallbacks += 1;
        }
        let start = std::time::Instant::now();
        let outcome = prover.verification_search();
        let elapsed = start.elapsed();
        if builder.stop_if_requested(&self.build_stopped) {
            builder.search_attempt_finished(&prover, elapsed);
            return None;
        }
        Some(GoalSearch {
            prover,
            outcome,
            elapsed,
            hinted: false,
        })
    }

    fn require_certificate(
        &self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
        builder: &mut Builder,
    ) {
        if !self.replay_certificate(node, goal, proofs, builder) {
            builder.log_proving_error(goal, "no valid saved certificate");
        }
    }

    // A miss may fall back to search only in generation mode.
    // Returns true when the goal was handled or verification was interrupted.
    fn replay_certificate(
        &self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
        builder: &mut Builder,
    ) -> bool {
        let Some(candidates) = &mut proofs.candidates else {
            return false;
        };
        let checked = if self.verify {
            match candidates.check_next(&goal.name, |cert| {
                crate::checker::Checker::check_cert(self, node, cert)
            }) {
                Ok(cert) => cert,
                Err(error) => {
                    builder.log_proving_error(
                        goal,
                        &format!("saved certificate failed to verify: {error}"),
                    );
                    return true;
                }
            }
        } else {
            candidates.take_matching(&goal.name, |cert| {
                !self
                    .build_stopped
                    .load(std::sync::atomic::Ordering::Relaxed)
                    && crate::checker::Checker::check_cert(self, node, cert).is_ok()
            })
        };
        if builder.stop_if_requested(&self.build_stopped) {
            return true;
        }
        let Some(cert) = checked else { return false };
        builder.log_certificate(&cert);
        proofs.output.certs.push(cert);
        builder.certificate_finished(goal);
        true
    }

    fn prove(
        &self,
        mut prover: Prover,
        mut guided: Option<Prover>,
        node: &NodeCursor,
        goal_context: Goal,
        context: &mut ModuleVerification,
        builder: &mut Builder,
    ) -> bool {
        let target = context.target;
        if let Some(proofs) = context.certificates.as_mut() {
            if self.replay_certificate(node, &goal_context, proofs, builder) {
                return !builder.status.is_error();
            }
        }
        debug_assert!(!self.verify);
        prover.set_goal(&goal_context);
        if let Some(guided) = &mut guided {
            guided.set_goal(&goal_context);
        }
        let previous_fallbacks = builder.hint_fallbacks;
        let Some(search) = self.search_goal(prover, guided, builder) else {
            return false;
        };
        if builder.hint_fallbacks != previous_fallbacks {
            // A retry is not evidence that either attempt proved the goal.
            // This belongs in the log, never in the editor's diagnostic list.
            builder.log_info(format!(
                "{}, line {}: filtered search required full search",
                self.display_path(target),
                goal_context.first_line + 1
            ));
        }
        if builder.verbose && matches!(search.outcome, Outcome::Exhausted) {
            builder.log_info("search exhausted".into());
        }
        let accepted = if let Some(proofs) = context.certificates.as_mut() {
            let output = &mut proofs.output;
            builder.finish_search_with(
                &search.prover,
                &goal_context,
                search.outcome,
                search.elapsed,
                Some(&mut |prover| {
                    output.certs.push(prover.checked_certificate(self, node)?);
                    Ok(())
                }),
            )
        } else {
            builder.finish_search(
                &search.prover,
                &goal_context,
                search.outcome,
                search.elapsed,
            )
        };
        if accepted && builder.verbose && !self.use_certs {
            if let Some(proof) = search.prover.get_proof() {
                match proof.to_code(&node.bindings_for_codegen()) {
                    Ok(code) => builder
                        .log_info(format!("Success!\n\ngenerated code:\n{}", code.join("\n"))),
                    Err(error) => {
                        builder.log_proving_error(
                            &goal_context,
                            &format!("error generating code: {error}"),
                        );
                        return false;
                    }
                }
                match search.prover.check_concrete(self, node) {
                    Ok(lines) => {
                        builder.log_info(format!("checked refutation:\n{}", lines.join("\n")))
                    }
                    Err(error) => builder.log_info(format!("independent replay failed: {error}")),
                }
            }
        }
        if accepted && builder.verbose {
            if let Some(cert) = context
                .certificates
                .as_ref()
                .and_then(|proofs| proofs.output.certs.last())
            {
                builder.log_certificate(cert);
            }
        }
        if accepted && search.hinted {
            builder.hinted_successes += 1;
        }
        if context.hints_enabled {
            let theorem_name = node.top_block_name();
            let theorem: &str = &theorem_name;
            let mut premises = if accepted {
                self.collect_theorem_premises(&search.prover)
            } else {
                None
            };
            if let Some(premises) = &mut premises {
                if let Some(names) = premises.get_mut(target) {
                    // The current block admits its own definition while proving it.
                    // That name cannot select an earlier fact for a future search.
                    names.remove(theorem);
                    if names.is_empty() {
                        premises.remove(target);
                    }
                }
            }
            builder.record_theorem_premises(theorem, premises);
        }
        !builder.status.is_error()
    }

    // Does the build and returns all events when it's done, rather than asynchronously.
    pub fn sync_build(&self) -> (BuildStatus, Vec<BuildEvent>) {
        let report = self.sync_build_report();
        (report.status, report.events)
    }

    pub fn sync_build_report(&self) -> BuildReport {
        let mut events = vec![];
        let (status, metrics, cache) = {
            let mut builder = self.builder(|event| events.push(event));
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
        let path = PathBuf::from(filename);
        let version = self.get_version(&path).map_or(0, |version| {
            version.checked_add(1).expect("mock file version overflow")
        });
        self.update_file(path, content, version)
            .expect("mock file update failed");
    }

    pub fn get_hash(&self, module_id: ModuleId) -> Option<ModuleFingerprint> {
        Some(self.get_module_hash(module_id)?.fingerprint())
    }

    pub fn get_module_hash(&self, module_id: ModuleId) -> Option<&ModuleHash> {
        self.modules.get(module_id.index())?.hash.as_ref()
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

    fn definition_link(
        &self,
        module: ModuleId,
        name: &LocalName,
        bindings: &BindingMap,
    ) -> Option<MarkedString> {
        let start = bindings.get_definition_range(name)?.start;
        // Only checked names and local file URIs can create active Markdown.
        let url = Url::from_file_path(self.path_from_module_id(module)?).ok()?;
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
    pub(crate) fn circular_import(&self) -> Option<(&ModuleRef, &compilation::Error)> {
        self.modules.iter().find_map(|module| match &module.state {
            Module::Error(error) if error.circular.is_some() => Some((&module.descriptor, error)),
            _ => None,
        })
    }

    pub fn errors(&self) -> Vec<(ModuleId, &compilation::Error)> {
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
        Self::module_ref_from_path_in_root(path, &self.library_root)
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
        let mut path = self.library_root.clone();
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
        path.strip_prefix(&self.library_root)
            .unwrap_or(&path)
            .display()
            .to_string()
    }

    pub fn path_from_module_ref(&self, module_ref: &ModuleRef) -> Option<PathBuf> {
        self.resolve_module_path(module_ref).ok()
    }

    pub fn url_from_module_ref(&self, module_ref: &ModuleRef) -> Option<Url> {
        Url::from_file_path(self.path_from_module_ref(module_ref)?).ok()
    }

    pub fn open_urls(&self) -> impl Iterator<Item = (Url, i32)> + '_ {
        self.open_files.iter().filter_map(|(path, (_, version))| {
            Url::from_file_path(path).ok().map(|url| (url, *version))
        })
    }

    /// Only a checkout of the bundled library has a known public source tree.
    pub(crate) fn bundled_source_base(&self) -> Option<&'static str> {
        let root = &self.library_root;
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
            path.strip_prefix(&self.library_root)
                .ok()?
                .to_str()?
                .replace('\\', "/"),
        )
    }

    pub fn path_from_module_id(&self, module_id: ModuleId) -> Option<PathBuf> {
        self.path_from_module_ref(&self.modules.get(module_id.index())?.descriptor)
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

        // Give this module an id before parsing it, so that we can catch circular imports.
        let module_id = ModuleId::from_index(self.modules.len())
            .ok_or_else(|| LoadError("too many modules in project".into()))?;
        self.modules.push(ModuleRecord::loading(module_ref.clone()));
        Arc::make_mut(&mut self.cache_modules).push(module_ref.clone());
        self.module_map.insert(module_ref.clone(), module_id);

        let mut env = Environment::new(module_id);
        let tokens = Token::scan(&text);
        let module = if let Err(e) = env.add_tokens(self, tokens) {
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
        self.modules[module_id.index()].finish_loading(module, fingerprint);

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
    pub fn prover_for_node(&self, node: &NodeCursor, verbose: bool) -> Prover {
        self.prover_at_scope(node, node.goal_scope(), None, true, verbose)
    }

    fn prover_at_scope(
        &self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        filter: Option<&ImportFilter>,
        include_children: bool,
        verbose: bool,
    ) -> Prover {
        let mut prover = Prover::with_scope(self, verbose, scope.clone());
        for fact in node.facts_in_scope(self, scope, filter, include_children) {
            if prover.try_add_fact(fact).is_err() {
                break;
            }
        }
        prover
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

    #[cfg(test)]
    fn expect_build_ok(&mut self) {
        let (status, events) = self.sync_build();
        assert_eq!(status, BuildStatus::Good);
        assert!(!events.is_empty());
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
