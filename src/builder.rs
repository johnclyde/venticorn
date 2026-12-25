// Modified for Venticorn: bounded build identity and explicit diagnostic events.

use std::collections::BTreeMap;
use std::sync::atomic::AtomicU32;
use std::time::Duration;
use tokio_util::sync::CancellationToken;

use tower_lsp::lsp_types::{Diagnostic, DiagnosticSeverity, Range};

use crate::compilation::CompilationError;
use crate::dataset::Dataset;
use crate::environment::Environment;
use crate::features::Features;
use crate::goal::Goal;
use crate::module::{ModuleHash, ModuleRef};
use crate::module_cache_set::{CachedGoal, PremiseSet};
use crate::saturation::{Outcome, Prover};

static NEXT_BUILD_ID: AtomicU32 = AtomicU32::new(1);

/// A terminal diagnostic keeps only the location and text needed by the editor.
#[derive(Debug)]
pub struct BuildError {
    pub range: Range,
    pub message: String,
}

impl From<BuildError> for String {
    fn from(error: BuildError) -> Self {
        error.message
    }
}

impl BuildError {
    /// A failure associated with a source range, including facts outside a proof.
    pub fn new(range: Range, message: impl Into<String>) -> Self {
        Self {
            range,
            message: message.into(),
        }
    }

    /// Preserve the exact proposition range and its display name.
    pub(crate) fn goal(goal: &Goal, message: impl Into<String>) -> Self {
        Self::new(goal.range(), format!("{} {}", goal.name, message.into()))
    }
}

/// Mutable state for one verification run. Concurrent builds can read the same
/// project while keeping their events, evidence and metrics separate.
pub struct Builder<'a> {
    event_handler: Box<dyn FnMut(BuildEvent) + 'a>,

    pub status: BuildStatus,

    // A unique id for each build.
    pub id: u32,

    /// Counts both successful and unsuccessful work, independent of event delivery.
    pub metrics: BuildMetrics,

    // When this flag is set, we emit build events when a goal is slow.
    pub log_when_slow: bool,

    /// Emit checked proof lines as build events when requested by the caller.
    pub verbose: bool,

    /// Require saved certificates for this run, even on a writable project.
    pub reverify: bool,
    /// Minimize saved and new proofs during certificate generation.
    pub clean_certs: bool,
    #[cfg(feature = "onnx")]
    pub(crate) generator: Option<crate::generative::generative_prover::GenerativeProver>,
    /// Stop a speculative build when a proof fails. Never publish partial results.
    pub(crate) exit_on_warning: bool,

    /// Allow this run to reuse matching proof results when the project permits it.
    pub check_hashes: bool,

    /// A selected module and zero-based editor line. Partial builds publish no cache.
    pub(crate) single_goal: Option<(ModuleRef, u32)>,

    /// Also report top-level declarations without a proof obligation.
    pub(crate) include_declarations: bool,

    /// Report import sites whose dependencies have compilation errors.
    pub log_secondary_errors: bool,

    // The current module we are proving. Not set when we are loading.
    current_module: Option<ModuleInfo>,

    old_cache: BuildCache,
    new_cache: Option<BuildCache>,
    cache_ready: bool,
    certificates: Option<crate::build_cache::CertificateCache>,

    // If dataset is not None, we are gathering data for training.
    pub dataset: Option<Dataset>,
    pub(crate) training_output: Option<TrainingSink<'a>>,
}

/// One update from loading or verifying a project.
#[derive(Debug, Clone)]
pub struct BuildEvent {
    // Which build this is an event for.
    pub build_id: u32,

    // Current progress is done / total.
    // This is across all modules.
    pub progress: Option<(i32, i32)>,

    // Human-readable
    pub log_message: Option<String>,

    // The module that the build event is coming from.
    pub module: ModuleRef,

    // Whenever we run into a problem, report a diagnostic.
    pub diagnostic: Option<Diagnostic>,

    // Whenever we verify a goal, report the range of the goal.
    pub verified: Option<(u32, u32)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildStatus {
    // No problems of any kind
    Good,

    // Warnings indicate code that parses okay but can't be verified
    Warning,

    // Errors indicate either the user entered bad code, or we ran into a bug in the build process
    Error,
}

impl BuildStatus {
    pub fn verb(&self) -> &str {
        match self {
            BuildStatus::Good => "succeeded",
            BuildStatus::Warning => "warned",
            BuildStatus::Error => "errored",
        }
    }

    pub fn warn(&mut self) {
        if *self == BuildStatus::Good {
            *self = BuildStatus::Warning;
        }
    }

    pub fn is_error(&self) -> bool {
        match self {
            BuildStatus::Error => true,
            _ => false,
        }
    }

    pub fn is_good(&self) -> bool {
        match self {
            BuildStatus::Good => true,
            _ => false,
        }
    }
}

// State belongs to a module reference, not a numeric ID that can change after reload.
struct ModuleInfo {
    module_ref: ModuleRef,
    direct_dependencies: Vec<ModuleRef>,
    hash: Option<ModuleHash>,
    good: bool,
    expected_goals: Option<usize>,
    goals_started_at: i32,
    verified: Vec<(u32, u32)>,
    goals: Vec<CachedGoal>,
    // None taints the whole theorem when a reused goal has no recorded premises.
    theorem_premises: BTreeMap<String, Option<PremiseSet>>,
}

// Preserve the existing metadata paths while storage lives in its own module.
pub use crate::module_cache_set::{CachedModule, ModuleCacheSet as BuildCache};

impl BuildEvent {
    /// Render a location for log readers without repeating it inside editor diagnostics.
    pub fn formatted_log(
        &self,
        project: &crate::project::Project,
    ) -> Option<std::borrow::Cow<'_, str>> {
        let message = self.log_message.as_deref()?.trim_end_matches('\n');
        Some(match &self.diagnostic {
            Some(diagnostic) => format!(
                "{}, line {}: {}",
                project.display_path(&self.module),
                diagnostic.range.start.line + 1,
                message
            )
            .into(),
            None => message.into(),
        })
    }
}

type TrainingSink<'a> = Box<
    dyn FnMut(
            &crate::goal_context::GoalContext,
            &crate::certificate::Certificate,
        ) -> std::io::Result<()>
        + Send
        + 'a,
>;

impl<'a> Builder<'a> {
    /// Seed a single verification from the project's completed evidence.
    pub fn for_project(
        project: &crate::project::Project,
        event_handler: impl FnMut(BuildEvent) + 'a,
    ) -> Self {
        if project.use_certs {
            Self::new(event_handler)
        } else {
            Self::with_cache(project.cached_build(), event_handler)
        }
    }

    pub fn new(event_handler: impl FnMut(BuildEvent) + 'a) -> Self {
        Self::with_cache(BuildCache::default(), event_handler)
    }

    pub fn with_cache(cache: BuildCache, event_handler: impl FnMut(BuildEvent) + 'a) -> Self {
        let event_handler = Box::new(event_handler);
        Builder {
            event_handler,
            status: BuildStatus::Good,
            id: NEXT_BUILD_ID
                .fetch_update(
                    std::sync::atomic::Ordering::SeqCst,
                    std::sync::atomic::Ordering::SeqCst,
                    |id| id.checked_add(1),
                )
                .expect("build id exhausted"),
            metrics: BuildMetrics::default(),
            log_when_slow: false,
            verbose: false,
            reverify: false,
            clean_certs: false,
            #[cfg(feature = "onnx")]
            generator: None,
            exit_on_warning: false,
            check_hashes: true,
            single_goal: None,
            include_declarations: false,
            log_secondary_errors: true,
            current_module: None,
            old_cache: cache,
            new_cache: Some(BuildCache::default()),
            cache_ready: false,
            certificates: None,
            dataset: None,
            training_output: None,
        }
    }

    fn default_event(&self) -> BuildEvent {
        BuildEvent {
            build_id: self.id,
            progress: None,
            log_message: None,
            module: self.module().clone(),
            diagnostic: None,
            verified: None,
        }
    }

    // Returns Anonymous while loading
    fn module(&self) -> &ModuleRef {
        match self.current_module {
            None => &ModuleRef::Anonymous,
            Some(ref m) => &m.module_ref,
        }
    }

    // Called when a single module is loaded successfully.
    pub fn module_loaded(&mut self, env: &Environment) {
        self.metrics.modules_total += 1;
        self.metrics.goals_total += env.iter_goals().count() as i32;
    }

    // When create_dataset is called, that tells the Builder to gather data for training.
    // Only call this before the build starts.
    pub fn create_dataset(&mut self) {
        assert_eq!(self.metrics.goals_done, 0);
        self.dataset = Some(Dataset::new());
    }

    // Called when the entire loading phase is done.
    pub fn loading_phase_complete(&mut self) {
        let event = BuildEvent {
            progress: Some((0, self.metrics.goals_total)),
            ..self.default_event()
        };
        (self.event_handler)(event);
    }

    /// Command-line positions start at one. The environment indexes lines from zero.
    pub(crate) fn editor_line(source_line: u32) -> Result<u32, String> {
        source_line
            .checked_sub(1)
            .ok_or_else(|| "line numbers start at 1".into())
    }

    /// Emit records only after successful replay. This disables whole-module shortcuts.
    pub fn set_training_output(&mut self, mut writer: impl std::io::Write + Send + 'a) {
        self.training_output = Some(Box::new(move |context, cert| {
            context.write_to(&mut writer)?;
            cert.write_proof_to(&mut writer)?;
            writer.flush()
        }));
        self.reverify = true;
        self.check_hashes = false;
    }

    /// Write each checked proof to a new file in the selected directory.
    pub fn set_training_output_dir(
        &mut self,
        dir: impl AsRef<std::path::Path>,
    ) -> std::io::Result<()> {
        let mut output = crate::training_data_writer::TrainingDataWriter::new(dir)?;
        self.training_output = Some(Box::new(move |context, cert| {
            output.write_proof(context, cert).map(|_| ())
        }));
        self.reverify = true;
        self.check_hashes = false;
        Ok(())
    }

    pub(crate) fn log_certificate(&mut self, certificate: &crate::certificate::Certificate) {
        if self.verbose {
            if let Some(lines) = &certificate.proof {
                self.log_global(format!(
                    "{} checked refutation:\n{}",
                    certificate.goal,
                    lines.join("\n")
                ));
            }
        }
    }

    /// Select a loaded module and a one-based source line. Validate the actual
    /// proposition against the current source when the build starts.
    pub fn set_single_goal(
        &mut self,
        target: &str,
        line: u32,
        project: &crate::project::Project,
    ) -> Result<(), String> {
        self.select_goal(ModuleRef::named(target), line, project)
    }

    /// Resolve a single registered target without loading or changing modules.
    pub fn select_target_line(
        &mut self,
        line: u32,
        project: &crate::project::Project,
    ) -> Result<(), String> {
        self.select_goal(project.only_target()?.clone(), line, project)
    }

    fn select_goal(
        &mut self,
        target: ModuleRef,
        line: u32,
        project: &crate::project::Project,
    ) -> Result<(), String> {
        let line = Self::editor_line(line)?;
        if project.get_env_by_ref(&target).is_none() {
            return Err(format!("cannot load {target}"));
        }
        self.single_goal = Some((target, line));
        Ok(())
    }

    /// A global message goes to the log without marking a source range or changing status.
    pub fn log_global(&mut self, message: String) {
        let event = BuildEvent {
            log_message: Some(message),
            ..self.default_event()
        };
        (self.event_handler)(event);
    }

    // Logs an error during the loading phase, that can be localized to a particular place.
    pub fn log_loading_error(&mut self, module_ref: &ModuleRef, error: &CompilationError) {
        self.log_loading_error_at(module_ref, &module_ref.to_string(), error);
    }

    pub(crate) fn log_loading_error_at(
        &mut self,
        module_ref: &ModuleRef,
        path: &str,
        error: &CompilationError,
    ) {
        let diagnostic = Diagnostic {
            range: error.range(),
            severity: Some(DiagnosticSeverity::ERROR),
            message: error.to_string(),
            ..Diagnostic::default()
        };
        let event = BuildEvent {
            log_message: Some(format!(
                "{path}, line {}: compilation error: {error}",
                diagnostic.range.start.line + 1
            )),
            module: module_ref.clone(),
            diagnostic: Some(diagnostic),
            ..self.default_event()
        };
        (self.event_handler)(event);
        self.status = BuildStatus::Error;
    }

    // Called when we start proving a module.
    pub fn module_proving_started(&mut self, module: &ModuleRef) {
        self.module_proving_started_with_metadata(module, Vec::new(), None, None);
    }

    pub(crate) fn module_proving_started_with_metadata(
        &mut self,
        module: &ModuleRef,
        mut direct_dependencies: Vec<ModuleRef>,
        hash: Option<ModuleHash>,
        expected_goals: Option<usize>,
    ) {
        direct_dependencies.sort();
        direct_dependencies.dedup();
        self.current_module = Some(ModuleInfo {
            module_ref: module.clone(),
            direct_dependencies,
            hash,
            good: true,
            expected_goals,
            goals_started_at: self.metrics.goals_done,
            verified: Vec::new(),
            goals: Vec::new(),
            theorem_premises: BTreeMap::new(),
        });
    }

    // Preserve explicit snapshot builders without assigning reuse policy to the reporter.
    pub(crate) fn previous_cache(&self) -> &BuildCache {
        &self.old_cache
    }

    pub(crate) fn seed_advisory_premises(
        &mut self,
        module: ModuleRef,
        premises: BTreeMap<String, PremiseSet>,
    ) {
        self.old_cache.seed_advisory_premises(module, premises);
    }

    // Union all accepted/reused goals of a theorem. Missing metadata cannot be
    // repaired by a later goal: publishing that partial union would lose premises.
    pub(crate) fn record_theorem_premises(&mut self, theorem: &str, premises: Option<PremiseSet>) {
        let Some(module) = &mut self.current_module else {
            return;
        };
        use std::collections::btree_map::Entry;
        match module.theorem_premises.entry(theorem.to_string()) {
            Entry::Vacant(entry) => {
                entry.insert(premises);
            }
            Entry::Occupied(mut entry) => match (entry.get_mut(), premises) {
                (Some(existing), Some(new)) => {
                    for (module, names) in new {
                        existing.entry(module).or_default().extend(names);
                    }
                }
                (existing, _) => *existing = None,
            },
        }
    }

    // Project checks this before reporting a reused result or starting a search.
    pub(crate) fn stop_if_requested(&mut self, stopped: &CancellationToken) -> bool {
        if stopped.is_cancelled() {
            self.interrupted();
            true
        } else {
            false
        }
    }

    // Project has checked the completed evidence against the current goal and dependencies.
    pub(crate) fn cached_goal_finished(&mut self, goal: &Goal) {
        self.metrics.goals_done += 1;
        self.metrics.num_cached += 1;
        self.record_verified_goal(goal);
        self.log_verified(goal.first_line, goal.last_line);
    }

    pub(crate) fn certificate_finished(&mut self, goal: &Goal) {
        self.metrics.cached_certs += 1;
        self.cached_goal_finished(goal);
    }

    #[cfg(feature = "onnx")]
    pub(crate) fn generation_finished(&mut self, goal: &Goal, elapsed: Duration, success: bool) {
        self.metrics.goals_done += 1;
        self.metrics.searches_total += 1;
        self.metrics.search_time += elapsed.as_secs_f64();
        if success {
            self.metrics.num_success += 1;
            self.metrics.certs_created += 1;
            self.record_verified_goal(goal);
            self.log_verified(goal.first_line, goal.last_line);
        } else {
            self.log_goal_warning(goal, "could not be verified by generation");
        }
    }

    fn record_verified_goal(&mut self, goal: &Goal) {
        if self.new_cache.is_none() {
            return;
        }
        if let Some(module) = &mut self.current_module {
            module.verified.push((goal.first_line, goal.last_line));
            module.goals.push(CachedGoal::new(goal));
        }
    }

    fn interrupted(&mut self) {
        self.status = BuildStatus::Error;
        if let Some(module) = &mut self.current_module {
            module.good = false;
        }
        let event = BuildEvent {
            progress: Some((self.metrics.goals_total, self.metrics.goals_total)),
            log_message: Some("verification was interrupted".into()),
            ..self.default_event()
        };
        (self.event_handler)(event);
    }

    pub fn module_proving_complete(&mut self, module: &ModuleRef) {
        assert_eq!(self.module(), module);
        let info = self.current_module.take().expect("no current module");
        let completed = (self.metrics.goals_done - info.goals_started_at) as usize;
        let (Some(hash), Some(cache)) = (info.hash, self.new_cache.as_mut()) else {
            return;
        };
        if !info.good
            || info.expected_goals != Some(completed)
            || info.verified.len() != completed
            || info.goals.len() != completed
        {
            return;
        }
        cache.insert_completed(
            info.module_ref,
            hash,
            info.direct_dependencies,
            info.verified,
            info.goals,
            info.theorem_premises
                .into_iter()
                .filter_map(|(name, premises)| premises.map(|premises| (name, premises)))
                .collect(),
        );
    }

    // Cache metadata is only exposed after every target finishes. In particular, a
    // fatal event's display progress is not evidence that proof searches completed.
    pub(crate) fn finish_build(&mut self, completed: bool) {
        self.cache_ready = completed
            && self.single_goal.is_none()
            && !self.status.is_error()
            && self.current_module.is_none();
        if !self.cache_ready {
            self.certificates = None;
            self.new_cache = None;
        }
    }

    pub(crate) fn start_certificates(&mut self) {
        // A checked build produces certificates exclusively. Never expose
        // a parallel result snapshot that another builder could reuse.
        self.new_cache = None;
        self.certificates = Some(crate::build_cache::CertificateCache::default());
    }

    pub(crate) fn finish_certificates(
        &mut self,
        target: &ModuleRef,
        entries: crate::certificate::CertificateStore,
    ) {
        self.certificates
            .as_mut()
            .expect("certificate build started")
            .insert(target.clone(), entries);
    }

    /// A completed traversal can contain useful checked steps even when
    /// other goals remain open. Never expose these as a complete build.
    pub(crate) fn partial_certificates(&self) -> Option<&crate::build_cache::CertificateCache> {
        self.certificates
            .as_ref()
            .filter(|_| self.cache_ready && self.status == BuildStatus::Warning)
    }

    /// Checked certificates are available only after a complete successful build.
    pub fn certificates(&self) -> Option<&crate::build_cache::CertificateCache> {
        self.certificates
            .as_ref()
            .filter(|_| self.cache_ready && self.status.is_good())
    }

    pub fn cache(&self) -> Option<&BuildCache> {
        if self.cache_ready {
            self.new_cache.as_ref()
        } else {
            None
        }
    }

    // Transfer completed metadata once, while keeping statistics available.
    // Calling this during a build does not consume its unfinished state.
    pub fn take_cache(&mut self) -> Option<BuildCache> {
        if self.cache_ready {
            self.new_cache.take()
        } else {
            None
        }
    }

    pub fn into_cache(mut self) -> Option<BuildCache> {
        self.take_cache()
    }

    // Record a completed attempt that will be retried, without completing its goal.
    // Do not also pass this same attempt to search_finished, which counts its own work.
    pub fn search_attempt_finished(&mut self, prover: &Prover, elapsed: Duration) {
        self.metrics.searches_total += 1;
        self.metrics.search_time += elapsed.as_secs_f64();
        let num_activated = prover.num_activated() as i32;
        self.metrics.num_activated += num_activated;
        self.metrics.num_clauses += num_activated + prover.num_passive() as i32;
        self.metrics.sum_square_activated += (num_activated as u64).pow(2);
    }

    fn check_presentation(&mut self, prover: &Prover) -> Result<(), &'static str> {
        let Some(proof) = prover.get_proof() else {
            return Err("had a missing proof");
        };
        // Retain training examples even when the proof is too complex to present.
        if let Some(ref mut dataset) = self.dataset {
            for (id, step) in prover.iter_active_steps() {
                dataset.add(Features::new(step), proof.has_active_id(id));
            }
        }
        if proof.needs_simplification() {
            return Err("needs simplification");
        }
        Ok(())
    }

    // Called when a single proof search completes.
    // Statistics are tracked here.
    pub fn search_finished(
        &mut self,
        prover: &Prover,
        goal_context: &Goal,
        outcome: Outcome,
        elapsed: Duration,
    ) {
        self.finish_search(prover, goal_context, outcome, elapsed);
    }

    // Return the same accepted-proof decision used for verified events and cache
    // publication, without requiring the caller to reconstruct a condensed proof.
    pub(crate) fn finish_search(
        &mut self,
        prover: &Prover,
        goal_context: &Goal,
        outcome: Outcome,
        elapsed: Duration,
    ) -> bool {
        self.finish_search_with(prover, goal_context, outcome, elapsed, None)
    }

    /// A failed independent check is a verification error. Never downgrade
    /// it to a presentation warning or record the goal as a success.
    pub(crate) fn finish_search_with(
        &mut self,
        prover: &Prover,
        goal_context: &Goal,
        outcome: Outcome,
        elapsed: Duration,
        replay: Option<&mut dyn FnMut(&Prover) -> Result<(), crate::checker::CheckError>>,
    ) -> bool {
        self.metrics.goals_done += 1;
        self.search_attempt_finished(prover, elapsed);
        match outcome {
            Outcome::Success => {
                if let Some(check) = replay {
                    if let Err(error) = check(prover) {
                        self.log_build_error(BuildError::goal(
                            goal_context,
                            format!("proof certificate check failed: {error}"),
                        ));
                        return false;
                    }
                } else if let Err(message) = self.check_presentation(prover) {
                    self.log_goal_warning(goal_context, message);
                    return false;
                }
                self.metrics.num_success += 1;
                self.record_verified_goal(goal_context);
                if self.log_when_slow && elapsed.as_secs_f64() > 0.1 {
                    self.log_goal_info(
                        goal_context,
                        &format!("took {:.3}s", elapsed.as_secs_f64()),
                    );
                } else {
                    self.log_verified(goal_context.first_line, goal_context.last_line);
                }
                return true;
            }
            Outcome::Exhausted => {
                self.log_goal_warning(&goal_context, "could not be verified (exhaustion)")
            }
            Outcome::Inconsistent => {
                self.log_goal_warning(&goal_context, "- prover found an inconsistency")
            }
            Outcome::Timeout => self.log_goal_warning(
                &goal_context,
                &format!(
                    "could not be verified (timeout after {:.3}s)",
                    elapsed.as_secs_f64()
                ),
            ),
            Outcome::Interrupted => {
                self.log_build_error(BuildError::goal(goal_context, "was interrupted"));
            }
            Outcome::Error(error) => {
                self.log_build_error(BuildError::goal(
                    goal_context,
                    format!("had an error: {}", error),
                ));
            }
            Outcome::Constrained => {
                self.log_goal_warning(&goal_context, "could not be verified (constraints)")
            }
        }
        false
    }

    // A range event never changes the goal counters or the proof cache.
    pub(crate) fn log_verified(&mut self, first_line: u32, last_line: u32) {
        let event = BuildEvent {
            progress: Some((self.metrics.goals_done, self.metrics.goals_total)),
            verified: Some((first_line, last_line)),
            ..self.default_event()
        };
        (self.event_handler)(event);
    }

    // A log entry need not create a visible diagnostic.
    fn make_event(
        &self,
        range: Range,
        full_message: String,
        sev: Option<DiagnosticSeverity>,
    ) -> BuildEvent {
        let diagnostic = sev.map(|sev| Diagnostic {
            range,
            severity: Some(sev),
            message: full_message.clone(),
            ..Diagnostic::default()
        });
        BuildEvent {
            progress: Some((self.metrics.goals_done, self.metrics.goals_total)),
            log_message: Some(full_message),
            diagnostic,
            ..self.default_event()
        }
    }

    /// Report an informational message and mark the goal range as verified.
    /// Call only after the prover has established the goal.
    pub fn log_goal_info(&mut self, goal_context: &Goal, message: &str) {
        let mut event = self.make_event(
            goal_context.range(),
            format!("{} {}", goal_context.name, message),
            Some(DiagnosticSeverity::INFORMATION),
        );
        event.verified = Some((goal_context.first_line, goal_context.last_line));
        (self.event_handler)(event);
    }

    // Logs a warning. Warnings can only happen during the proving phase.
    fn log_goal_warning(&mut self, goal_context: &Goal, message: &str) {
        let event = self.make_event(
            goal_context.range(),
            format!("{} {}", goal_context.name, message),
            Some(DiagnosticSeverity::WARNING),
        );
        (self.event_handler)(event);
        if let Some(module) = &mut self.current_module {
            module.good = false;
        }
        self.status.warn();
    }

    /// A terminal goal error stops the build, including failed certificate replay.
    pub(crate) fn log_build_error(&mut self, error: BuildError) {
        let mut event =
            self.make_event(error.range, error.message, Some(DiagnosticSeverity::ERROR));

        // Set progress as complete, because an error will halt the build
        event.progress = Some((self.metrics.goals_total, self.metrics.goals_total));
        (self.event_handler)(event);
        if let Some(module) = &mut self.current_module {
            module.good = false;
        }
        self.status = BuildStatus::Error;
    }

    pub fn print_stats(&self) {
        self.metrics.print_stats(self.status);
    }
}

// Keep field access available to existing users of the builder.
impl std::ops::Deref for Builder<'_> {
    type Target = BuildMetrics;
    fn deref(&self) -> &BuildMetrics {
        &self.metrics
    }
}

impl std::ops::DerefMut for Builder<'_> {
    fn deref_mut(&mut self) -> &mut BuildMetrics {
        &mut self.metrics
    }
}

/// Counters for one build. Retries add searches without completing another goal.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BuildMetrics {
    /// Loaded targets and complete modules that avoided search setup.
    pub modules_total: usize,
    pub modules_cached: usize,
    /// The total number of goals to be verified.
    /// Counted up during the loading phase.
    pub goals_total: i32,

    /// The number of goals handled by a completed search or verified cache entry.
    /// This includes both successful and unsuccessful searches.
    pub goals_done: i32,

    /// Search work includes failed attempts and retries, but excludes cache hits.
    pub searches_total: i32,

    /// Actual advisory attempts, accepted hinted proofs and full-search retries.
    /// No counter increases for an attempt cancelled before it starts.
    pub hinted_searches: i32,
    pub hinted_successes: i32,
    pub hint_fallbacks: i32,

    /// Number of goals successfully proven by a fresh search.
    pub num_success: i32,

    /// Number of successful goals reused from a completed build.
    pub num_cached: i32,

    /// Replayed proofs included in num_cached. Other hits are module results.
    pub cached_certs: i32,

    /// New proofs that passed independent checking during this build.
    pub certs_created: i32,

    /// Prior records left over in the modules visited during this build.
    pub unused_certs: usize,

    /// The total number of clauses activated.
    pub num_activated: i32,

    /// Total sum of square num_activated.
    pub sum_square_activated: u64,

    /// Total number of clauses scored, both active and passive.
    pub num_clauses: i32,

    /// Time in proof searches, including retries and excluding certificate replay, in seconds.
    pub search_time: f64,
}

impl BuildMetrics {
    /// Completed full-context attempts, including retries after a bounded hint miss.
    /// searches_total counts actual work, so both attempts of a fallback are counted.
    pub fn full_searches(&self) -> i32 {
        self.searches_total - self.hinted_searches
    }

    pub fn print_stats(&self, status: BuildStatus) {
        self.write_stats(status, &mut std::io::stdout().lock())
            .expect("could not print build statistics");
    }

    /// Use the CLI counters in server logs without writing to the protocol stream.
    pub(crate) fn summary(&self, status: BuildStatus) -> String {
        let mut output = Vec::new();
        self.write_stats(status, &mut output)
            .expect("writing to memory");
        String::from_utf8(output)
            .expect("formatted metrics are UTF-8")
            .lines()
            .filter(|line| !line.is_empty())
            .collect::<Vec<_>>()
            .join(" · ")
    }

    fn write_stats(
        &self,
        status: BuildStatus,
        writer: &mut impl std::io::Write,
    ) -> std::io::Result<()> {
        writeln!(writer)?;
        if status.is_error() {
            return writeln!(writer, "Compilation failed.");
        }
        self.write_search_stats(writer)?;
        if status.is_good() {
            writeln!(writer, "Verification succeeded.")
        } else {
            writeln!(writer, "Verification failed.")
        }
    }

    fn write_search_stats(&self, writer: &mut impl std::io::Write) -> std::io::Result<()> {
        let verified = self.num_success + self.num_cached;
        let success_percent = if self.goals_total == 0 {
            100.0
        } else {
            100.0 * verified as f64 / self.goals_total as f64
        };
        writeln!(writer, "{:.2}% success rate", success_percent)?;
        if self.modules_cached > 0 {
            writeln!(
                writer,
                "{}/{} modules cached",
                self.modules_cached, self.modules_total
            )?;
        }
        if self.certs_created > 0 {
            writeln!(writer, "{} certificates created", self.certs_created)?;
        }
        if self.cached_certs > 0 {
            writeln!(writer, "{} cached certificates", self.cached_certs)?;
        }
        if self.unused_certs > 0 {
            writeln!(writer, "{} unused certificates", self.unused_certs)?;
        }
        let module_hits = self.num_cached - self.cached_certs;
        if module_hits > 0 {
            writeln!(writer, "{} goals reused from completed builds", module_hits)?;
        }
        writeln!(writer, "{} searches performed", self.searches_total)?;
        writeln!(
            writer,
            "{} full searches, {} filtered searches",
            self.full_searches(),
            self.hinted_searches
        )?;
        writeln!(
            writer,
            "{} filtered searches fell back to full search",
            self.hint_fallbacks
        )?;
        if self.searches_total == 0 {
            return writeln!(writer, "{}/{} OK", verified, self.goals_total);
        }
        let num_activated = self.num_activated as f64 / self.searches_total as f64;
        writeln!(writer, "{:.2} average activations", num_activated)?;
        let mean_square_activated = self.sum_square_activated as f64 / self.searches_total as f64;
        writeln!(
            writer,
            "{:.1} mean square activations",
            mean_square_activated
        )?;
        let num_clauses = self.num_clauses as f64 / self.searches_total as f64;
        writeln!(writer, "{:.2} average clauses", num_clauses)?;
        let search_time_ms = 1000.0 * self.search_time / self.searches_total as f64;
        writeln!(writer, "{:.1} ms average search time", search_time_ms)?;
        writeln!(writer, "{}/{} OK", verified, self.goals_total)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::Project;

    fn simulate_result(outcome: Outcome, expected_goals: usize) -> Builder<'static> {
        simulate_result_with_retry(outcome, expected_goals, false)
    }

    fn simulate_result_with_retry(
        outcome: Outcome,
        expected_goals: usize,
        retry: bool,
    ) -> Builder<'static> {
        simulate_checked_result(outcome, expected_goals, retry, None)
    }

    fn simulate_checked_result(
        outcome: Outcome,
        expected_goals: usize,
        retry: bool,
        replay: Option<&mut dyn FnMut(&Prover) -> Result<(), crate::checker::CheckError>>,
    ) -> Builder<'static> {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem identity { true }");
        let module = ModuleRef::Name("main".into());
        let env = project.get_env_by_ref(&module).unwrap();
        let node = env.iter_goals().next().unwrap();
        let goal = node.goal().unwrap();
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            prover.add_fact(fact);
        }
        prover.set_goal(&goal);
        assert_eq!(prover.quick_search(), Outcome::Success);
        let mut builder = Builder::new(|_| {});
        builder.log_when_slow = true;
        builder.module_loaded(env);
        builder.module_proving_started_with_metadata(
            &module,
            Vec::new(),
            project.get_module_hash(env.module_id).cloned(),
            Some(expected_goals),
        );
        if retry {
            builder.search_attempt_finished(&prover, Duration::from_millis(250));
            assert_eq!(builder.goals_done, 0);
            assert_eq!(builder.status, BuildStatus::Good);
        }
        builder.finish_search_with(&prover, &goal, outcome, Duration::from_secs(1), replay);
        builder.module_proving_complete(&module);
        builder.finish_build(true);
        builder
    }

    #[test]
    fn rejected_replay_never_counts_or_caches_a_verified_goal() {
        let builder = simulate_checked_result(
            Outcome::Success,
            1,
            false,
            Some(&mut |_| {
                Err(crate::checker::CheckError::Unproved(
                    "missing premise".into(),
                ))
            }),
        );
        assert!(builder.status.is_error());
        assert_eq!(
            (
                builder.goals_done,
                builder.searches_total,
                builder.num_success
            ),
            (1, 1, 0)
        );
        assert!(builder.cache().is_none());
    }

    #[test]
    fn slow_success_keeps_cache_ranges_as_well_as_events() {
        let builder = simulate_result(Outcome::Success, 1);
        let cached = builder
            .cache()
            .unwrap()
            .get(&ModuleRef::Name("main".into()))
            .unwrap();
        assert_eq!(cached.verified(), &[(0, 0)]);
    }

    #[test]
    fn interrupted_or_incomplete_modules_never_enter_the_cache() {
        let interrupted = simulate_result(Outcome::Interrupted, 1);
        assert!(interrupted.cache().is_none());
        assert_eq!(interrupted.searches_total, 1);
        let incomplete = simulate_result(Outcome::Success, 2);
        assert_eq!(incomplete.cache().unwrap().num_modules(), 0);
    }

    #[test]
    fn log_summary_includes_retries_and_the_final_result_on_one_line() {
        let b = simulate_result_with_retry(Outcome::Success, 1, true);
        let line = b.metrics.summary(b.status);
        assert!(!line.contains('\n'));
        assert!(line.contains("2 searches performed"));
        assert!(line.contains("1/1 OK"));
    }

    fn statistics(builder: &Builder) -> String {
        let mut output = Vec::new();
        builder
            .metrics
            .write_stats(builder.status, &mut output)
            .unwrap();
        String::from_utf8(output).unwrap()
    }

    #[test]
    fn retried_searches_count_work_without_completing_the_goal_twice() {
        let builder = simulate_result_with_retry(Outcome::Success, 1, true);
        assert_eq!(builder.searches_total, 2);
        assert_eq!(builder.goals_done, 1);
        assert_eq!(builder.num_success, 1);
        assert_eq!(builder.search_time, 1.25);
        assert_eq!(builder.status, BuildStatus::Good);
        assert!(statistics(&builder).contains("2 searches performed"));
    }

    #[test]
    fn proof_replay_counts_are_distinct_from_module_hits() {
        let mut builder = Builder::new(|_| {});
        builder.goals_total = 1;
        builder.goals_done = 1;
        builder.num_cached = 1;
        builder.cached_certs = 1;
        builder.unused_certs = 2;
        let report = statistics(&builder);
        for expected in [
            "1 cached certificates",
            "2 unused certificates",
            "0 searches performed",
            "1/1 OK",
        ] {
            assert!(report.contains(expected), "{report}");
        }
        assert!(!report.contains("goals reused from completed builds"));
    }

    #[test]
    fn statistics_use_all_searches_and_keep_cached_successes_separate() {
        let mut builder = Builder::new(|_| {});
        builder.goals_total = 5;
        builder.goals_done = 5;
        builder.num_success = 1;
        builder.num_cached = 3;
        builder.searches_total = 2;
        builder.hinted_searches = 1;
        builder.hint_fallbacks = 1;
        builder.num_activated = 6;
        builder.sum_square_activated = 20;
        builder.num_clauses = 14;
        builder.search_time = 0.8;
        builder.status = BuildStatus::Warning;
        let text = statistics(&builder);
        for expected in [
            "4/5 OK",
            "80.00% success rate",
            "3 goals reused",
            "2 searches performed",
            "1 full searches, 1 filtered searches",
            "1 filtered searches fell back to full search",
            "3.00 average activations",
            "10.0 mean square activations",
            "7.00 average clauses",
            "400.0 ms average search time",
        ] {
            assert!(text.contains(expected), "{text}");
        }
    }

    #[test]
    fn finish_with_goal_count_and_final_status_even_without_searches() {
        assert!(statistics(&Builder::new(|_| {})).ends_with("0/0 OK\nVerification succeeded.\n"));
        let failed = simulate_result(Outcome::Exhausted, 1);
        assert!(statistics(&failed).ends_with("0/1 OK\nVerification failed.\n"));
    }

    #[test]
    fn failed_searches_and_zero_search_builds_have_finite_statistics() {
        for outcome in [Outcome::Timeout, Outcome::Constrained, Outcome::Exhausted] {
            let builder = simulate_result(outcome, 1);
            assert_eq!(builder.searches_total, 1);
            assert_eq!(builder.num_success, 0);
            let text = statistics(&builder);
            assert!(text.contains("1 searches performed"), "{text}");
            assert!(text.contains("average search time"), "{text}");
            assert!(!text.contains("NaN") && !text.contains("inf"));
        }
        for cached in [0, 2] {
            let mut builder = Builder::new(|_| {});
            builder.num_cached = cached;
            builder.goals_total = cached;
            builder.goals_done = cached;
            let text = statistics(&builder);
            assert!(text.contains("100.00% success rate"), "{text}");
            assert!(text.contains("0 searches performed"), "{text}");
            assert!(
                text.contains("0 full searches, 0 filtered searches"),
                "{text}"
            );
            assert!(!text.contains("average") && !text.contains("NaN") && !text.contains("inf"));
        }
    }
}

#[cfg(test)]
mod error_payload_tests {
    use super::*;
    use crate::project::Project;

    #[test]
    fn builder_reports_the_outcome_diagnostic_without_reading_prover_state() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem goal { true }");
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let goal = env.get_node_by_name("goal").goal().unwrap();
        let prover = Prover::new(&project, false);
        assert!(prover.error().is_none());
        let mut events = vec![];
        {
            let mut builder = Builder::new(|event| events.push(event));
            builder.module_loaded(env);
            builder.search_finished(
                &prover,
                &goal,
                Outcome::Error("specific diagnostic".into()),
                Duration::ZERO,
            );
            assert_eq!(builder.status, BuildStatus::Error);
            assert_eq!(builder.goals_done, 1);
            assert_eq!(builder.num_success, 0);
        }
        let diagnostics = events
            .iter()
            .filter_map(|event| event.diagnostic.as_ref())
            .collect::<Vec<_>>();
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].severity, Some(DiagnosticSeverity::ERROR));
        assert_eq!(
            diagnostics[0].message,
            "goal had an error: specific diagnostic"
        );
    }
}
