//! Verification entry point shared by the command-line tools.
use crate::builder::{BuildEvent, BuildMetrics, BuildStatus};
use crate::maybe_owned::MaybeOwned;
use crate::persistent_cache::CachePolicy;
use crate::project::{Project, ProjectConfig};
use std::path::Path;
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifierMode {
    /// Bypass cached proofs and hints.
    Full,
    /// Reuse completed builds and save verified results.
    Standard,
    /// Reprove every goal with any available premise hints.
    Filtered,
}

impl VerifierMode {
    pub fn config(self) -> ProjectConfig {
        match self {
            Self::Full => ProjectConfig::fresh(),
            Self::Standard | Self::Filtered => ProjectConfig {
                check_hashes: self == Self::Standard,
                use_certs: false,
                ..ProjectConfig::default()
            },
        }
    }
}

/// A successful verification with source ranges in delivery order.
#[derive(Debug)]
pub struct VerifierOutput {
    pub status: BuildStatus,
    pub metrics: BuildMetrics,
    pub events: Vec<BuildEvent>,
}

impl VerifierOutput {
    /// Count reported ranges independently of the number of searches.
    pub fn num_verified(&self) -> usize {
        self.events
            .iter()
            .filter(|event| event.verified.is_some())
            .count()
    }
}

#[derive(Clone, Default)]
struct RunOptions {
    #[cfg(feature = "onnx")]
    generation: Option<std::path::PathBuf>,
    strict: bool,
    training_dir: Option<std::path::PathBuf>,
    line: Option<u32>,
    verbose: bool,
    dataset: bool,
}

/// Configuration for one verification run. Each invocation discovers its
/// project afresh and keeps the resulting evidence local to that run.
pub struct Verifier {
    config: ProjectConfig,
    target: Option<String>,
    named_module: bool,
    library: Option<std::path::PathBuf>,
    append_to: Option<std::path::PathBuf>,
    options: RunOptions,
}

/// Targets are registered before the builder borrows the project. Retain
/// load failures so full builds can still emit localized compilation diagnostics.
/// Execution consumes the run. The event handler borrows the project only
/// until the builder returns, so owned projects are released on every exit.
struct PreparedVerification<'p> {
    project: MaybeOwned<'p, Project>,
    options: RunOptions,
    targeted: bool,
    filtered: bool,
    load_failure: Option<String>,
}

impl Verifier {
    /// A target may be a module or file. An absent target selects the entire library.
    pub fn new(mode: VerifierMode, target: Option<String>, dataset: bool) -> Self {
        Self::with_config(mode.config(), target, dataset)
    }

    pub fn with_config(config: ProjectConfig, target: Option<String>, dataset: bool) -> Self {
        Self {
            config,
            target,
            named_module: false,
            library: None,
            append_to: None,
            options: RunOptions {
                dataset,
                ..Default::default()
            },
        }
    }

    /// Select model-guided proof generation with fresh certificate checks.
    #[cfg(feature = "onnx")]
    pub fn with_generation(mut self, dir: std::path::PathBuf) -> Self {
        self.options.generation = Some(dir);
        self
    }

    /// Reject explicit axioms throughout the selected dependency closure.
    pub fn with_strict(mut self, enabled: bool) -> Self {
        self.options.strict = enabled;
        self
    }

    /// Deliver proof output through the same handler as other build messages.
    pub fn with_verbose(mut self, enabled: bool) -> Self {
        self.options.verbose = enabled;
        self
    }

    /// Check only the goal at a one-based source line in the selected target.
    pub fn with_line(mut self, line: u32) -> Self {
        self.options.line = Some(line);
        self
    }

    /// Enable training data collection for the standalone verification tool.
    pub fn with_dataset(mut self, enabled: bool) -> Self {
        self.options.dataset = enabled;
        self
    }

    /// Interpret the target as a module even if its last component is named ac.
    pub fn for_module(mode: VerifierMode, module: String, dataset: bool) -> Self {
        Self {
            named_module: true,
            ..Self::new(mode, Some(module), dataset)
        }
    }

    /// Consume the command configuration when executing the CLI.
    pub fn run(self) -> ExitCode {
        match std::env::current_dir() {
            Ok(start) => self.run_from(&start),
            Err(error) => {
                eprintln!("error loading library: {}", error);
                ExitCode::FAILURE
            }
        }
    }

    /// Start discovery and resolve relative file arguments at the supplied directory.
    pub fn run_from(self, start: &Path) -> ExitCode {
        match self.verify_from(start) {
            Ok(_) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("{}", message);
                ExitCode::FAILURE
            }
        }
    }

    /// Run a verification from an explicit directory without terminating the process.
    pub fn verify_from(&self, start: &Path) -> Result<(BuildStatus, BuildMetrics), String> {
        self.prepare(start)?.execute(
            |project, event| {
                if let Some(message) = event.formatted_log(project) {
                    println!("{message}");
                }
            },
            true,
        )
    }

    /// Capture events instead of printing progress or aggregate statistics.
    pub fn verify_with_events(&self, start: &Path) -> Result<VerifierOutput, String> {
        self.prepare(start)?.capture()
    }

    /// Verify all registered targets of a loaded project using its existing policy.
    /// This does not discover a library, register new targets or take ownership.
    pub fn verify_loaded(project: &Project) -> Result<VerifierOutput, String> {
        PreparedVerification {
            project: MaybeOwned::Borrowed(project),
            options: RunOptions::default(),
            targeted: false,
            filtered: project.uses_hints_only(),
            load_failure: None,
        }
        .capture()
    }

    /// Validate input policy before discovery or any reads from standard input.
    fn prepare(&self, start: &Path) -> Result<PreparedVerification<'static>, String> {
        #[cfg(feature = "onnx")]
        if self.options.generation.is_some()
            && (self.config.cache_policy != CachePolicy::Disabled
                || !self.config.use_certs
                || self.config.verify
                || self.options.dataset
                || self.options.training_dir.is_some())
        {
            return Err("generation requires fresh certificate search".into());
        }
        let from_stdin = !self.named_module && self.target.as_deref() == Some("-");
        if let Some(line) = self.options.line {
            crate::builder::Builder::editor_line(line)?;
            if self.target.is_none() || from_stdin || self.options.dataset {
                return Err(
                    "--line requires a target module or file without data collection".into(),
                );
            }
        }
        if self.config.verify && from_stdin {
            return Err("--verify needs a named source with saved certificates".into());
        }
        if self.append_to.is_some() && !from_stdin {
            return Err("--append-to requires '-' as the target".into());
        }
        let config = if from_stdin {
            self.config.for_stdin()
        } else {
            self.config
        };
        let filtered = config.uses_hints_only();
        let mut project = Project::with_library(start, self.library.as_deref(), config)
            .map_err(|error| format!("error loading library: {}", error))?;
        project.reject_axioms = self.options.strict;
        if self.options.strict {
            project.check_hashes = false;
        }
        let targeted = self.target.is_some();
        let mut load_failure = None;
        if let Some(target) = &self.target {
            if from_stdin {
                let text = self.read_stdin(start)?;
                if let Err(error) = project.add_stdin_target(text) {
                    load_failure = Some(format!("error loading standard input: {error}"));
                }
            } else if !self.named_module && target.ends_with(".ac") {
                project
                    .add_target_by_path(&start.join(target))
                    .map_err(|error| format!("error loading file: {}", error))?;
            } else if let Err(error) = project.try_add_target_by_name(target) {
                load_failure = Some(format!("error loading module {target}: {error}"));
            }
        } else {
            project
                .add_src_targets()
                .map_err(|error| format!("error loading project: {}", error))?;
        }

        if targeted {
            if let Some((module, error)) = project.circular_import() {
                return Err(format!(
                    "{}, line {}: {error}Compilation failed.",
                    project.display_path(module),
                    error.range().start.line + 1
                ));
            }
        }

        Ok(PreparedVerification {
            project: MaybeOwned::Owned(Box::new(project)),
            options: self.options.clone(),
            targeted,
            filtered,
            load_failure,
        })
    }

    fn read_stdin(&self, start: &Path) -> Result<String, String> {
        use std::io::{IsTerminal, Read};
        let mut input = std::io::stdin().lock();
        if input.is_terminal() {
            return Err("pipe source into verify - to read standard input".into());
        }
        let mut text = match &self.append_to {
            Some(path) => {
                let mut base = std::fs::read_to_string(start.join(path)).map_err(|e| {
                    format!("error reading --append-to file {}: {e}", path.display())
                })?;
                if !base.is_empty() && !base.ends_with('\n') {
                    base.push('\n');
                }
                base
            }
            None => String::new(),
        };
        input
            .read_to_string(&mut text)
            .map_err(|e| format!("error reading standard input: {e}"))?;
        Ok(text)
    }
}

impl PreparedVerification<'_> {
    fn capture(self) -> Result<VerifierOutput, String> {
        let mut events = Vec::new();
        let (status, metrics) = self.execute(|_, event| events.push(event), false)?;
        Ok(VerifierOutput {
            status,
            metrics,
            events,
        })
    }

    fn execute(
        mut self,
        mut handler: impl FnMut(&Project, BuildEvent),
        print_stats: bool,
    ) -> Result<(BuildStatus, BuildMetrics), String> {
        let project = self.project.as_ref();
        let mut builder =
            crate::builder::Builder::for_project(project, |event| handler(project, event));
        #[cfg(feature = "onnx")]
        if let Some(dir) = self.options.generation.as_ref() {
            builder.generator = Some(
                crate::generative::generative_prover::GenerativeProver::load(
                    dir,
                    Default::default(),
                )
                .map_err(|e| format!("cannot load generation model: {e}"))?,
            );
        }
        builder.include_declarations = !print_stats;
        builder.log_when_slow = self.filtered;
        builder.verbose = self.options.verbose;
        builder.log_secondary_errors = self.targeted;
        if let Some(line) = self.options.line {
            if let Some(error) = self.load_failure.take() {
                return Err(error);
            }
            builder.select_target_line(line, project)?;
        }
        if let Some(dir) = self.options.training_dir.as_ref() {
            builder
                .set_training_output_dir(dir)
                .map_err(|err| format!("cannot open training output {}: {err}", dir.display()))?;
        }
        if self.options.dataset {
            builder.create_dataset();
        }

        project.build(&mut builder);
        if print_stats {
            builder.metrics.print_stats(builder.status);
        }
        let succeeded = builder.status.is_good();
        let fell_back = self.filtered && builder.metrics.hint_fallbacks > 0;
        if let Some(dataset) = builder.dataset {
            dataset.save();
        }
        if !succeeded {
            return Err(self
                .load_failure
                .unwrap_or_else(|| "verification failed".into()));
        }
        if print_stats && fell_back {
            eprintln!(
                "Warning: {} filtered searches required full search.",
                builder.metrics.hint_fallbacks
            );
        }
        Ok((builder.status, builder.metrics))
    }
}

#[derive(Default, clap::Args)]
pub struct VerificationArgs {
    /// Reject explicit axioms, including those in imported modules.
    #[clap(long)]
    strict: bool,

    /// Replay saved certificates read-only and export each checked proof to a new file.
    #[clap(long,value_name="DIR",conflicts_with_all=["cache","filtered","no_cache","append_to"])]
    generate_training: Option<std::path::PathBuf>,

    /// Select the library root or source directory, overriding VENTICORN_LIBRARY.
    #[clap(long = "lib", value_name = "DIR", global = true)]
    library: Option<std::path::PathBuf>,

    /// Verify a module, an .ac file or piped source (-). Omit to verify the library.
    /// Piped source is verified without caching.
    target: Option<String>,

    /// Verify piped input after the contents of FILE in memory. Requires target -.
    #[clap(
        long,
        value_name = "FILE",
        requires = "target",
        conflicts_with = "module"
    )]
    append_to: Option<std::path::PathBuf>,

    /// Verify one module (compatible with the positional module argument).
    #[clap(long, conflicts_with = "target")]
    module: Option<String>,

    /// Reuse validated proof results and save completed builds for future runs.
    #[clap(long, conflicts_with = "no_cache")]
    cache: bool,

    /// Reprove every goal using saved premise hints. Warn if full search was needed.
    #[clap(long, visible_alias="nohash", conflicts_with_all = ["cache", "no_cache"])]
    filtered: bool,

    /// Search afresh without loading or saving proofs.
    #[clap(long, visible_alias = "full")]
    no_cache: bool,

    /// Check proofs individually without the whole-module replay shortcut.
    #[clap(long, visible_alias = "concrete", conflicts_with_all = ["cache", "filtered"])]
    certs: bool,

    /// Check saved certificates without searching for or writing proofs.
    #[clap(long="reverify", visible_alias="verify",conflicts_with_all=["cache","filtered","no_cache","append_to"])]
    verify: bool,
}

impl VerificationArgs {
    pub fn library(&self) -> Option<&std::path::Path> {
        self.library.as_deref()
    }

    /// Inspect one saved proof using the same target resolution as verification.
    pub fn select(
        self,
        start: &Path,
        target: String,
        line: u32,
    ) -> Result<Vec<crate::project::SelectedGoal>, String> {
        if target == "-" {
            return Err("selection requires a module or file".into());
        }
        let index = crate::builder::Builder::editor_line(line)?;
        let mut verifier = Self {
            target: Some(target),
            library: self.library,
            ..Self::default()
        }
        .verifier();
        verifier.config.cache_policy = CachePolicy::ReadOnly;
        let prepared = verifier.prepare(start)?;
        if let Some(error) = prepared.load_failure {
            return Err(error);
        }
        let project = prepared.project.as_ref();
        let goals = project.select_goals(project.only_target()?, index)?;
        if goals.is_empty() {
            return Err(format!("no goal at line {line}"));
        }
        Ok(goals)
    }

    /// Force proof discovery and checking with no saved evidence or cache writes.
    pub fn reprove(self, target: Option<String>) -> Verifier {
        let mut config = ProjectConfig::fresh();
        config.use_certs = true;
        let mut verifier = Verifier::with_config(config, target, false);
        verifier.library = self.library;
        verifier
    }

    /// Construct a read-only replay without inheriting any search flags.
    pub fn replay(self, target: Option<String>, training_dir: Option<std::path::PathBuf>) -> Self {
        Self {
            library: self.library,
            target,
            generate_training: training_dir,
            verify: true,
            ..Self::default()
        }
    }

    pub fn verifier(self) -> Verifier {
        self.verifier_for_run(false)
    }

    /// Line searches and dataset collection need actual search output.
    pub fn verifier_for_run(self, search_output: bool) -> Verifier {
        let replay = self.verify || self.generate_training.is_some();
        let fresh = search_output
            || self.target.as_deref() == Some("-")
            || self.cache
            || self.filtered
            || self.no_cache
            || replay;
        let mut config = if fresh {
            ProjectConfig::fresh()
        } else {
            ProjectConfig::default()
        };
        config.use_certs |= self.certs || replay;
        if self.filtered || self.cache || (self.certs && !self.no_cache) {
            config.cache_policy = CachePolicy::ReadWrite;
            config.check_hashes = self.cache;
        }
        if replay {
            config.verify = true;
            config.cache_policy = CachePolicy::ReadOnly;
        }
        let named_module = self.module.is_some();
        let mut verifier = Verifier::with_config(config, self.module.or(self.target), false);
        verifier.named_module = named_module;
        verifier.library = self.library;
        verifier.options.strict = self.strict;
        verifier.options.training_dir = self.generate_training;
        verifier.append_to = self.append_to;
        verifier
    }
}
