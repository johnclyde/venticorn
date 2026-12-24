// Modified for Venticorn.
//! Saturation uses the given-clause algorithm. Each iteration selects a
//! passive clause, moves it into the active set and generates consequences
//! against active clauses. Scoring controls selection order. Only inference
//! rules contribute evidence for a contradiction.

use std::collections::{BTreeSet, HashSet};
use std::fmt;
use tokio_util::sync::CancellationToken;

use tower_lsp::lsp_types::Url;

use super::active_set::ActiveSet;
use super::passive_set::PassiveSet;
use super::proof::{Difficulty, Proof};
#[cfg(test)]
use crate::acorn_value::AcornValue;
use crate::binding_map::BindingMap;
use crate::builder::BuildError;
use crate::clause::Clause;
use crate::code_gen_error::CodeGenError;
use crate::fact::Fact;
use crate::goal::Goal;
use crate::interfaces::{ClauseInfo, InfoResult, Location, ProofStepInfo};
use crate::literal::Literal;
use crate::module::ModuleId;
use crate::normalizer::{NormalizedGoal, Normalizer};
use crate::project::Project;
use crate::proof_step::{ProofStep, ProofStepId, Rule, Truthiness};
use crate::prover::ProverMode;
use crate::term_graph::TermGraphContradiction;

/// Coordinate normalization, clause search and proof extraction for one scope.
#[derive(Clone)]
pub struct Processor {
    explicit_scope: bool,
    // The normalizer is used when we are turning the facts and goals from the environment into
    // clauses that we can use internally.
    normalizer: Normalizer,

    search: SearchState,
}

/// Saturate normalized clauses using superposition and search for a contradiction.
#[derive(Clone)]
struct SearchState {
    /// Either project shutdown or request cancellation stops the next iteration.
    cancellation_tokens: Vec<CancellationToken>,
    // The "active" clauses are the ones we use for reasoning.
    active_set: ActiveSet,

    // The "passive" clauses are a queue of pending clauses that
    // we will add to the active clauses in the future.
    passive_set: PassiveSet,

    // The last step of the proof search that leads to a contradiction.
    // If we haven't finished the search, this is None.
    final_step: Option<ProofStep>,

    // Clauses that we never activated, but we did use to find a contradiction.
    useful_passive: Vec<ProofStep>,

    // Number of proof steps activated, not counting Factual ones.
    nonfactual_activations: i32,

    // A failed setup invalidates any previous goal, even if a prefix already
    // produced a contradiction. Compatibility callers can still inspect the error.
    setup: Result<Option<NormalizedGoal>, String>,
}

/// Bounds for one search attempt. Activation counts exclude factual steps.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ProverParams {
    pub activation_limit: i32,
    pub seconds: f32,
    pub shallow_only: bool,
}

impl From<ProverMode> for ProverParams {
    fn from(mode: ProverMode) -> Self {
        match mode {
            ProverMode::Interactive => Self::INTERACTIVE,
            ProverMode::Verification => Self::VERIFICATION,
            ProverMode::Guided => Self::GUIDED,
            ProverMode::EditorSlice => Self::EDITOR_SLICE,
            ProverMode::Test => Self::TEST,
        }
    }
}

impl ProverParams {
    /// A request for one proof should yield control sooner than a batch build.
    pub const INTERACTIVE: Self = Self {
        activation_limit: 2000,
        seconds: 5.0,
        shallow_only: false,
    };
    pub const VERIFICATION: Self = Self {
        activation_limit: 5000,
        seconds: 10.0,
        shallow_only: false,
    };
    /// One cancellable slice of an explicit editor search.
    pub const EDITOR_SLICE: Self = Self {
        activation_limit: 5000,
        seconds: 0.1,
        shallow_only: false,
    };
    /// Compatibility name for a resumable search slice.
    pub const PARTIAL: Self = Self::EDITOR_SLICE;
    pub const QUICK: Self = Self {
        activation_limit: 500,
        seconds: 0.3,
        shallow_only: false,
    };
    pub const TEST: Self = Self {
        shallow_only: true,
        ..Self::QUICK
    };
    pub const SHALLOW: Self = Self::TEST;
    pub const GUIDED: Self = Self {
        seconds: 0.1,
        ..Self::QUICK
    };
}

/// Result of one search. Only success establishes the requested goal.
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum Outcome {
    /// The prover established the goal under the current assumptions.
    Success,
    /// No further eligible clauses remain in this search.
    Exhausted,
    /// The assumptions alone produced an unexpected contradiction.
    Inconsistent,
    /// An external stop request ended the search.
    Interrupted,
    /// The elapsed time budget expired.
    Timeout,
    /// A deterministic search limit was reached.
    Constrained,
    /// Legacy setup diagnostic for callers using the infallible setup methods.
    Error(String),
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Outcome::Success => write!(f, "Success"),
            Outcome::Exhausted => write!(f, "Exhausted"),
            Outcome::Inconsistent => write!(f, "Inconsistent"),
            Outcome::Interrupted => write!(f, "Interrupted"),
            Outcome::Timeout => write!(f, "Timeout"),
            Outcome::Constrained => write!(f, "Constrained"),
            Outcome::Error(error) => write!(f, "Error: {}", error),
        }
    }
}

impl SearchState {
    fn new(tokens: impl IntoIterator<Item = CancellationToken>) -> Self {
        Self {
            cancellation_tokens: tokens.into_iter().collect(),
            active_set: ActiveSet::new(),
            passive_set: PassiveSet::new(),
            final_step: None,
            useful_passive: vec![],
            nonfactual_activations: 0,
            setup: Ok(None),
        }
    }
    fn add_steps(&mut self, mut steps: Vec<ProofStep>) {
        // An empty clause is already a known outcome, before search or subset selection.
        // Preserve the last impossible fact's truthiness and source, as sequential
        // fact ingestion did. Impossible clauses from one fact share that metadata.
        if let Some(index) = steps.iter().rposition(|step| step.clause.is_impossible()) {
            self.final_step = Some(steps.swap_remove(index));
            return;
        }
        self.passive_set.push_batch(steps);
    }

    fn report_term_graph_contradiction(&mut self, contradiction: TermGraphContradiction) {
        let mut active_ids = vec![];
        let mut passive_ids = vec![];
        let mut new_clauses = HashSet::new();
        let mut max_depth = 0;
        let inequality_step = self.active_set.get_step(contradiction.inequality_id);
        let mut truthiness = inequality_step.truthiness;
        for usage in contradiction.rewrite_chain {
            let rewrite_info = usage.source;
            let rewrite_step = self.active_set.get_step(rewrite_info.pattern_id.get());
            truthiness = truthiness.combine(rewrite_step.truthiness);

            // Check whether we need to explicitly add a specialized clause to the proof.
            // Concrete inspirations need explicit specialization even at depth zero.
            // Retain the old depth-only behavior for legacy term-graph callers.
            if rewrite_info.inspiration_id.is_none()
                && !rewrite_info.subterm_depth.is_some_and(|depth| depth > 0)
            {
                active_ids.push(rewrite_info.pattern_id.get());
                max_depth = max_depth.max(rewrite_step.depth);
                continue;
            }

            // Create a new proof step, without activating it, to express the
            // specific equality used by this rewrite.
            let pattern_id = rewrite_info.pattern_id.get();
            // The trace starts at the pattern. Undo a backwards traversal
            // before accounting for the ordering of the concrete equation.
            let (left, right) = usage.into_pattern_terms();
            let (literal, flipped) = Literal::new_with_flip(true, left, right);
            let (clause, trace) = Clause::from_traced_literal(literal, flipped);
            // One specialization can justify repeated uses of the same equality.
            if !new_clauses.insert(clause.clone()) {
                continue;
            }
            let mut step = ProofStep::specialization_with_inspiration(
                pattern_id,
                rewrite_info.inspiration_id.map(|id| id.get()),
                rewrite_step,
                clause,
            );
            step.trace = Some(trace);
            max_depth = max_depth.max(step.depth);
            let passive_id = self.useful_passive.len() as u32;
            self.useful_passive.push(step);
            passive_ids.push(passive_id);
        }

        active_ids.sort();
        active_ids.dedup();

        self.final_step = Some(ProofStep::multiple_rewrite(
            contradiction.inequality_id,
            active_ids,
            passive_ids,
            truthiness,
            max_depth,
        ));
    }

    fn report_passive_contradiction(&mut self, passive_steps: Vec<ProofStep>) {
        assert!(self.useful_passive.is_empty());
        for mut passive_step in passive_steps {
            passive_step.printable = false;
            self.useful_passive.push(passive_step);
        }
        self.final_step = Some(ProofStep::passive_contradiction(&self.useful_passive));
    }

    // Activates the next clause from the queue, unless we're already done.
    // Returns whether the prover finished.
    fn activate_next(&mut self) -> bool {
        if self.setup.is_err() || self.final_step.is_some() {
            return true;
        }

        if let Some(passive_steps) = self.passive_set.get_contradiction() {
            self.report_passive_contradiction(passive_steps);
            return true;
        }

        let step = match self.passive_set.pop() {
            Some(step) => step,
            None => {
                // We're out of clauses to process, so we can't make any more progress.
                return true;
            }
        };

        if step.truthiness != Truthiness::Factual {
            self.nonfactual_activations += 1;
        }

        if step.clause.is_impossible() {
            self.final_step = Some(step);
            return true;
        }

        self.activate(step)
    }

    // Generates new passive clauses, simplifying appropriately, and adds them to the passive set.
    //
    // This does two forms of simplification. It simplifies all existing passive clauses based on
    // the newly activated clause, and simplifies the new passive clauses based on all
    // existing active clauses.
    //
    // This double simplification ensures that every passive clause is always simplified with
    // respect to every active clause.
    //
    // Returns whether the prover finished.
    fn activate(&mut self, activated_step: ProofStep) -> bool {
        // Use the step for simplification
        let activated_id = self.active_set.next_id();
        if activated_step.clause.literals.len() == 1 {
            self.passive_set.simplify(activated_id, &activated_step);
        }

        // Generate new clauses
        let (alt_activated_id, generated_steps) = self.active_set.activate(activated_step);
        assert_eq!(activated_id, alt_activated_id);

        let mut new_steps = vec![];
        for step in generated_steps {
            if step.finishes_proof() {
                self.final_step = Some(step);
                return true;
            }

            if step.automatic_reject() {
                continue;
            }

            if let Some(simple_step) = self.active_set.simplify(step) {
                if simple_step.clause.is_impossible() {
                    self.final_step = Some(simple_step);
                    return true;
                }
                new_steps.push(simple_step);
            }
        }
        self.passive_set.push_batch(new_steps);

        // Sometimes we find a bunch of contradictions at once.
        // It doesn't really matter what we pick, so we guess which is most likely
        // to be aesthetically pleasing.
        // First regular contradictions (in the loop above), then term graph.

        if let Some(contradiction) = self.active_set.graph.get_contradiction_trace() {
            self.report_term_graph_contradiction(contradiction);
            return true;
        }

        false
    }

    fn search_for_contradiction(&mut self, params: ProverParams) -> Outcome {
        if let Err(error) = &self.setup {
            return Outcome::Error(error.clone());
        }
        let start_time = std::time::Instant::now();
        loop {
            if self
                .cancellation_tokens
                .iter()
                .any(CancellationToken::is_cancelled)
            {
                return Outcome::Interrupted;
            }
            if params.shallow_only && !self.passive_set.all_shallow {
                return Outcome::Exhausted;
            }
            if self.activate_next() {
                // The prover terminated. Determine which outcome that is.
                if let Some(final_step) = &self.final_step {
                    if final_step.truthiness == Truthiness::Counterfactual {
                        // The normal success case
                        return Outcome::Success;
                    }
                    if self
                        .setup
                        .as_ref()
                        .ok()
                        .and_then(Option::as_ref)
                        .is_some_and(|goal| goal.inconsistency_okay)
                    {
                        // We found an inconsistency in our assumptions, but it's okay
                        return Outcome::Success;
                    }
                    // We found an inconsistency and it's not okay
                    return Outcome::Inconsistent;
                }
                return Outcome::Exhausted;
            }
            if self.nonfactual_activations >= params.activation_limit {
                return Outcome::Constrained;
            }
            let elapsed = start_time.elapsed().as_secs_f32();
            if elapsed >= params.seconds {
                return Outcome::Timeout;
            }
        }
    }
}

/// Source-compatible name for clients that construct a prover directly.
pub use Processor as Prover;

impl Processor {
    pub fn new(project: &Project, _verbose: bool) -> Self {
        let mut prover =
            Self::with_scope(project, false, crate::proof_scope::ProofScope::default());
        // Compatibility callers retain empty concrete membership authority forever.
        prover.explicit_scope = false;
        prover
    }

    /// Attach a request-specific stop signal without replacing the project token.
    pub fn with_token(mut self, token: CancellationToken) -> Self {
        self.search.cancellation_tokens.push(token);
        self
    }

    pub fn with_scope(
        project: &Project,
        _verbose: bool,
        scope: crate::proof_scope::ProofScope,
    ) -> Self {
        Self::with_tokens(scope, [project.build_stopped.as_ref().clone()])
    }

    /// Construct a processor with explicit lexical authority and stop signals.
    /// Every signal is independent. Cancelling one never cancels the others.
    pub fn with_tokens(
        scope: crate::proof_scope::ProofScope,
        tokens: impl IntoIterator<Item = CancellationToken>,
    ) -> Self {
        Self {
            explicit_scope: true,
            normalizer: Normalizer::with_scope(scope),
            search: SearchState::new(tokens),
        }
    }

    /// Compatibility traversal still hands its callbacks a prover. Discard partial
    /// input and make every search on a failed setup return the original error.
    pub(crate) fn failed_setup(
        project: &Project,
        scope: crate::proof_scope::ProofScope,
        error: BuildError,
    ) -> Self {
        let mut prover = Self::in_scope(project, &scope);
        prover.search.setup = Err(error.message);
        prover
    }

    // Read-only compatibility access for diagnostic consumers.
    pub fn error(&self) -> Option<&str> {
        self.search.setup.as_ref().err().map(String::as_str)
    }

    #[cfg(test)]
    pub(crate) fn set_error_for_test(&mut self, message: &str) {
        self.search.setup = Err(message.to_owned());
    }

    /// Check a candidate independently using the facts available at the goal.
    /// The checker never imports this prover's learned clauses.
    pub fn check_proof(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        proof: &crate::proof::ConcreteProof,
    ) -> Result<(), crate::checker::CheckError> {
        crate::checker::Checker::check_proof(project, node, proof)
    }

    /// Validate a saved proof against the selected source node. Rebuild the
    /// checker from lexical facts so no search state leaks across candidates.
    pub fn check_cert(
        &self,
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        certificate: &crate::certificate::Certificate,
    ) -> Result<(), crate::checker::CheckError> {
        if self.explicit_scope && self.proof_scope() != node.bindings_for_codegen().proof_scope() {
            return Err(crate::checker::CheckError::Unsupported(
                "certificate scope mismatch".into(),
            ));
        }
        if self
            .search
            .setup
            .as_ref()
            .ok()
            .and_then(Option::as_ref)
            .is_some_and(|goal| goal.name != certificate.goal)
        {
            return Err(crate::checker::CheckError::Unsupported(
                "certificate goal mismatch".into(),
            ));
        }
        crate::checker::Checker::check_cert(project, node, certificate)
    }

    /// Generate and verify a refutation against the original goal environment.
    pub fn check_concrete(
        &self,
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
    ) -> Result<Vec<String>, crate::checker::CheckError> {
        self.checked_certificate(project, node, None)?.into_proof()
    }

    /// Successful searches must produce replayable proof lines, including when
    /// the refutation needs no intermediate steps.
    pub(crate) fn checked_certificate(
        &self,
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        cache: Option<&mut crate::checker::ReplayCache<'_>>,
    ) -> Result<crate::certificate::Certificate, crate::checker::CheckError> {
        let cert = self.make_cert_in(project, node, cache)?;
        if !cert.has_proof() {
            return Err(crate::checker::CheckError::Unproved(
                "certificate has no proof".into(),
            ));
        }
        Ok(cert)
    }

    /// Return a placeholder if search has no proof. Generation, setup and replay
    /// errors remain errors. Call check_concrete when a verified proof is required.
    pub fn make_cert(
        &self,
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
    ) -> Result<crate::certificate::Certificate, crate::checker::CheckError> {
        self.make_cert_in(project, node, None)
    }

    fn make_cert_in(
        &self,
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        cache: Option<&mut crate::checker::ReplayCache<'_>>,
    ) -> Result<crate::certificate::Certificate, crate::checker::CheckError> {
        use crate::checker::CheckError;
        let name = self
            .search
            .setup
            .as_ref()
            .map_err(|e| CheckError::Unsupported(e.clone()))?
            .as_ref()
            .map(|goal| &goal.name)
            .ok_or_else(|| CheckError::Unsupported("no goal set".into()))?;
        let context = node.goal().map_err(CheckError::Unsupported)?;
        if *name != context.name
            || (self.explicit_scope && self.proof_scope() != &context.proof_scope)
        {
            return Err(CheckError::Unsupported("certificate goal mismatch".into()));
        }
        let Some(proof) = self.collect_proof(false, false) else {
            return Ok(crate::certificate::Certificate::placeholder(name.clone()));
        };
        proof.checked_refutation(project, node, context, cache)
    }

    pub fn get_final_step(&self) -> Option<&ProofStep> {
        self.search.setup.as_ref().ok()?;
        self.search.final_step.as_ref()
    }

    /// The symbol table belongs to this search. Rendering must use the same mapping.
    pub fn normalizer(&self) -> &Normalizer {
        &self.normalizer
    }

    pub fn proof_scope(&self) -> &crate::proof_scope::ProofScope {
        self.normalizer.proof_scope()
    }

    // Add a fact to the prover.
    // The fact can be either polymorphic or monomorphic.
    pub fn add_fact(&mut self, fact: Fact) {
        let _ = self.try_add_fact(fact);
    }

    /// Report setup errors before starting a search. A failed normalization
    /// also leaves the prover in a terminal state for compatibility callers.
    pub fn try_add_fact(&mut self, fact: Fact) -> Result<(), String> {
        self.ingest(fact, Normalizer::normalize_fact)
            .map_err(String::from)
    }

    /// A failed batch invalidates any contradiction found in its successful prefix.
    pub(crate) fn ingest_fact(&mut self, fact: Fact) -> Result<(), BuildError> {
        self.ingest(fact, Normalizer::search_fact)
    }

    fn ingest(
        &mut self,
        fact: Fact,
        lower: fn(&mut Normalizer, Fact) -> Result<Vec<ProofStep>, BuildError>,
    ) -> Result<(), BuildError> {
        if let Some(error) = self.error() {
            return Err(BuildError::new(fact.source().range, error));
        }
        let steps = lower(&mut self.normalizer, fact).map_err(|error| {
            self.search.setup = Err(error.message.clone());
            error
        })?;
        self.search.add_steps(steps);
        Ok(())
    }

    #[cfg(test)]
    fn add_normalized_steps(&mut self, steps: Vec<ProofStep>, result: Result<(), String>) {
        // Retain the successful prefix, but an error remains terminal even when
        // that prefix contains a contradiction. Search checks the error first.
        if let Err(error) = result {
            self.search.setup = Err(error);
        }
        self.search.add_steps(steps);
    }

    pub fn set_goal(&mut self, goal: &Goal) {
        let _ = self.try_set_goal(goal);
    }

    /// Report lowering failures to callers that can stop before search.
    pub fn try_set_goal(&mut self, goal: &Goal) -> Result<(), String> {
        if let Err(error) = &self.search.setup {
            return Err(error.clone());
        }
        self.install_goal(goal).map_err(|error| {
            self.search.setup = Err(error.message.clone());
            error.message
        })
    }

    /// Complete goal setup before allowing search or any fallback attempt.
    pub(crate) fn install_goal(&mut self, goal: &Goal) -> Result<(), BuildError> {
        if let Some(error) = self.error() {
            return Err(BuildError::new(goal.range(), error));
        }
        if matches!(self.search.setup, Ok(Some(_))) {
            return Err(BuildError::new(goal.range(), "a goal is already installed"));
        }
        if self.explicit_scope && self.proof_scope() != &goal.proof_scope {
            return Err(BuildError::new(
                goal.range(),
                "proof scope changed after fact ingestion",
            ));
        }
        let (normalized, steps) = self.normalizer.normalize_goal(goal)?;
        self.install_normalized_goal(normalized, steps);
        Ok(())
    }

    // Keep the prepared goal and the steps that establish its counterfactual together.
    fn install_normalized_goal(&mut self, goal: NormalizedGoal, steps: Vec<ProofStep>) {
        self.search.add_steps(steps);
        self.search.setup = Ok(Some(goal));
    }

    pub fn iter_active_steps(&self) -> impl Iterator<Item = (usize, &ProofStep)> {
        self.search.active_set.iter_steps()
    }

    // (description, id) for every clause this rule depends on.
    // Entries with an id are references to clauses we are using.
    // An entry with no id is like a comment, it won't be linked to anything.
    fn descriptive_dependencies(&self, step: &ProofStep) -> Vec<(String, ProofStepId)> {
        let mut answer = vec![];
        match &step.rule {
            Rule::Assumption(_) => {}
            Rule::Resolution(info) => {
                answer.push((
                    "long resolver".to_string(),
                    ProofStepId::Active(info.long_id),
                ));
                answer.push((
                    "short resolver".to_string(),
                    ProofStepId::Active(info.short_id),
                ));
            }
            Rule::Rewrite(info) => {
                answer.push(("target".to_string(), ProofStepId::Active(info.target_id)));
                answer.push(("pattern".to_string(), ProofStepId::Active(info.pattern_id)));
            }
            Rule::EqualityFactoring(source)
            | Rule::EqualityResolution(source)
            | Rule::Extensionality(source)
            | Rule::BooleanReduction(source)
            | Rule::Injectivity(source) => {
                answer.push(("source".to_string(), ProofStepId::Active(source.id)));
            }
            Rule::Specialization(info) => {
                answer.push(("pattern".to_string(), ProofStepId::Active(info.pattern_id)));
            }
            Rule::MultipleRewrite(info) => {
                answer.push((
                    "inequality".to_string(),
                    ProofStepId::Active(info.inequality_id),
                ));
                for &id in &info.active_ids {
                    answer.push(("equality".to_string(), ProofStepId::Active(id)));
                }
                for &id in &info.passive_ids {
                    answer.push(("specialization".to_string(), ProofStepId::Passive(id)));
                }
            }
            Rule::PassiveContradiction(n) => {
                for id in 0..*n {
                    answer.push(("clause".to_string(), ProofStepId::Passive(id)));
                }
            }
        }

        for rule in &step.simplification_rules {
            answer.push(("simplification".to_string(), ProofStepId::Active(*rule)));
        }
        answer
    }

    pub fn num_activated(&self) -> usize {
        self.search.active_set.len()
    }

    pub fn num_passive(&self) -> usize {
        self.search.passive_set.len()
    }

    /// Print a completed proof using the same scoped clauses and premises as the editor.
    pub fn print_proof_in_scope(&self, project: &Project, bindings: &BindingMap) -> Option<Proof> {
        let proof = self.get_proof()?;
        self.print_proof(project, bindings, &proof);
        Some(proof)
    }

    /// Print a previously selected proof without changing its dependency graph.
    pub fn print_proof(&self, project: &Project, bindings: &BindingMap, proof: &Proof) {
        println!(
            "Activated {} steps, including {} non-factual steps.",
            self.num_activated(),
            self.search.nonfactual_activations
        );
        println!("Proof uses {} steps.", proof.all_steps.len());
        for info in self.proof_steps(proof, project, bindings) {
            let display = |c: &ClauseInfo| match c.id {
                Some(id) => format!("clause {id}: {}", c.text.as_deref().unwrap_or("false")),
                None => c.text.as_deref().unwrap_or("false").to_owned(),
            };
            println!(
                "{} (depth {}): {}",
                info.rule,
                info.depth,
                display(&info.clause)
            );
            for (role, premise) in &info.premises {
                println!("  using {role}: {}", display(premise));
            }
        }
    }

    /// Return the proof before presentation changes. Set include_inspiration to
    /// retain clauses that guided specialization when collecting search advice.
    pub fn get_uncondensed_proof(&self, include_inspiration: bool) -> Option<Proof<'_>> {
        self.collect_proof(include_inspiration, true)
    }

    fn collect_proof(&self, include_inspiration: bool, presentation: bool) -> Option<Proof<'_>> {
        let goal = self.search.setup.as_ref().ok()?.as_ref()?;
        let final_step = self.search.final_step.as_ref()?;
        let mut useful_active = HashSet::new();
        self.search.active_set.find_upstream_with_inspiration(
            &final_step,
            include_inspiration,
            &mut useful_active,
        );
        for step in &self.search.useful_passive {
            self.search.active_set.find_upstream_with_inspiration(
                step,
                include_inspiration,
                &mut useful_active,
            );
        }
        let difficulty =
            if self.search.nonfactual_activations > ProverParams::INTERACTIVE.activation_limit {
                // The proof exceeds the interactive activation budget.
                Difficulty::Complicated
            } else if self.search.nonfactual_activations > 500 {
                // Arbitrary heuristic
                Difficulty::Intermediate
            } else {
                Difficulty::Simple
            };

        let mut proof = if presentation {
            Proof::new(self.normalizer(), &goal.counterfactual, difficulty)
        } else {
            Proof::derivation(self.normalizer(), difficulty)
        };
        let mut active_ids: Vec<_> = useful_active.into_iter().collect();
        active_ids.sort_unstable();
        for i in active_ids {
            let step = self.search.active_set.get_step(i);
            proof.add_step(ProofStepId::Active(i), step);
        }
        for (i, step) in self.search.useful_passive.iter().enumerate() {
            proof.add_step(ProofStepId::Passive(i as u32), step);
        }
        proof.add_step(ProofStepId::Final, final_step);
        Some(proof)
    }

    /// Compatibility alias for the editor's proof view.
    pub fn get_condensed_proof(&self) -> Option<Proof<'_>> {
        self.get_proof()
    }

    /// Return a proof condensed for inspection or source generation.
    pub fn get_proof(&self) -> Option<Proof> {
        self.get_uncondensed_proof(false).map(Proof::into_condensed)
    }

    // Named assumptions reachable from the completed proof, before condensation.
    // None means no proof is available; Some(empty) means it uses no named facts.
    // Callers still decide whether the proof meets their acceptance policy.
    pub fn get_useful_source_names(&self) -> Option<BTreeSet<(ModuleId, String)>> {
        let proof = self.collect_proof(true, false)?;
        Some(
            proof
                .all_steps
                .iter()
                // Local hypotheses are admitted by the block traversal, not advice.
                // Simplification can mark a named factual assumption Counterfactual;
                // its original source is still useful for finding the proof again.
                .filter(|(_, step)| step.truthiness != Truthiness::Hypothetical)
                .filter_map(|(_, step)| match &step.rule {
                    Rule::Assumption(info) if info.source.importable => {
                        info.source.qualified_name()
                    }
                    _ => None,
                })
                .collect(),
        )
    }

    // Compatibility name for callers retaining proof premise advice.
    pub fn get_useful_fact_names(&self) -> Option<BTreeSet<(ModuleId, String)>> {
        self.get_useful_source_names()
    }

    // Preserve immediately known full-context outcomes when considering a subset.
    // This performs no search; set_goal can also establish an immediate result.
    pub(crate) fn has_immediate_outcome(&self) -> bool {
        self.search.setup.is_err()
            || self.search.final_step.is_some()
            || self.search.passive_set.has_contradiction()
    }

    /// Use the engine's limits for the requested search policy.
    pub fn search_mode(&mut self, mode: ProverMode) -> Outcome {
        self.search(mode.into())
    }

    /// Run or resume proof search using the specified bounds.
    pub fn search(&mut self, params: ProverParams) -> Outcome {
        self.search.search_for_contradiction(params)
    }

    // Searches with a short duration.
    // Designed to be called multiple times in succession.
    // The time-based limit is set low, so that it feels interactive.
    pub fn partial_search(&mut self) -> Outcome {
        self.search_mode(ProverMode::EditorSlice)
    }

    /// Allow deeper verification attempts with a separate wall-clock backstop.
    pub fn verification_search(&mut self) -> Outcome {
        self.search_mode(ProverMode::Verification)
    }

    // A fast search, for testing.
    pub fn quick_search(&mut self) -> Outcome {
        self.search(ProverParams::QUICK)
    }

    // Compatibility helper: this intentionally remains shallow-only, unlike production verification.
    pub fn quick_verification_search(&mut self) -> Outcome {
        self.quick_shallow_search()
    }

    // A fast search that only uses shallow steps, for testing.
    pub fn quick_shallow_search(&mut self) -> Outcome {
        self.search_mode(ProverMode::Test)
    }

    // Stop at the nonfactual activation budget (Constrained), time limit (Timeout),
    // or the shallow-step boundary (Exhausted when shallow_only is set).
    pub fn search_for_contradiction(
        &mut self,
        activation_limit: i32,
        seconds: f32,
        shallow_only: bool,
    ) -> Outcome {
        self.search(ProverParams {
            activation_limit,
            seconds,
            shallow_only,
        })
    }

    fn get_clause(&self, id: ProofStepId) -> &Clause {
        match id {
            ProofStepId::Active(i) => self.search.active_set.get_clause(i),
            ProofStepId::Passive(i) => &self.search.useful_passive[i as usize].clause,
            ProofStepId::Final => {
                let final_step = self.search.final_step.as_ref().unwrap();
                &final_step.clause
            }
        }
    }

    /// Generate source for a clause without falling back to diagnostic text.
    /// The clause must come from this prover so its internal names can be resolved.
    pub fn try_clause_to_code(
        &self,
        bindings: &BindingMap,
        clause: &Clause,
    ) -> Result<String, CodeGenError> {
        self.normalizer().clause_source(bindings, clause)
    }

    /// Only activated clauses have stable public IDs. A contradiction has no
    /// expression text. Other clauses retain a diagnostic fallback.
    fn to_clause_info(
        normalizer: &Normalizer,
        bindings: &BindingMap,
        id: Option<usize>,
        clause: &Clause,
    ) -> ClauseInfo {
        let text = if clause.is_impossible() {
            None
        } else {
            Some(
                normalizer
                    .clause_source(bindings, clause)
                    .unwrap_or_else(|_| normalizer.display_clause(clause).to_string()),
            )
        };
        ClauseInfo { text, id }
    }

    fn to_proof_step_info(
        &self,
        normalizer: &Normalizer,
        project: &Project,
        bindings: &BindingMap,
        active_id: Option<usize>,
        step: &ProofStep,
    ) -> ProofStepInfo {
        let clause = Self::to_clause_info(normalizer, bindings, active_id, &step.clause);
        let mut premises = vec![];
        for (description, id) in self.descriptive_dependencies(step) {
            let clause = self.get_clause(id);
            let clause_info = Self::to_clause_info(normalizer, bindings, id.active_id(), clause);
            premises.push((description, clause_info));
        }
        let (rule, location) = match &step.rule {
            Rule::Assumption(info) => {
                let location = project
                    .path_from_module_id(info.source.module_id())
                    .and_then(|path| Url::from_file_path(path).ok())
                    .map(|uri| Location {
                        uri,
                        range: info.source.range,
                    });

                (info.source.description(), location)
            }
            _ => (step.rule.name().to_lowercase(), None),
        };
        ProofStepInfo {
            clause,
            premises,
            rule,
            location,
            depth: step.depth,
        }
    }

    /// Render steps and premises using the names visible at the selected goal.
    pub fn to_proof_info(
        &self,
        proof: &Proof,
        project: &Project,
        bindings: &BindingMap,
    ) -> Vec<ProofStepInfo> {
        self.proof_steps(proof, project, bindings).collect()
    }

    fn proof_steps<'a>(
        &'a self,
        proof: &'a Proof<'a>,
        project: &'a Project,
        bindings: &'a BindingMap,
    ) -> impl ExactSizeIterator<Item = ProofStepInfo> + 'a {
        proof.all_steps.iter().map(move |(id, step)| {
            self.to_proof_step_info(proof.normalizer(), project, bindings, id.active_id(), step)
        })
    }

    /// Return an activated clause and up to 100 consequences. Count all
    /// consequences even when only a prefix is sent to the editor.
    pub fn info_result(
        &self,
        id: usize,
        project: &Project,
        bindings: &BindingMap,
    ) -> Option<InfoResult> {
        // Information for the step that proved this clause
        if !self.search.active_set.has_step(id) {
            return None;
        }
        let step = self.to_proof_step_info(
            self.normalizer(),
            project,
            bindings,
            Some(id),
            self.search.active_set.get_step(id),
        );
        let mut consequences = vec![];
        let mut num_consequences = 0;
        let limit = 100;

        // Check if the final step is a consequence of this clause
        if let Some(final_step) = &self.search.final_step {
            if final_step.depends_on_active(id) {
                consequences.push(self.to_proof_step_info(
                    self.normalizer(),
                    project,
                    bindings,
                    None,
                    &final_step,
                ));
                num_consequences += 1;
            }
        }

        // Check the active set for consequences
        for (i, step) in self.search.active_set.find_consequences(id) {
            if consequences.len() < limit {
                consequences.push(self.to_proof_step_info(
                    self.normalizer(),
                    project,
                    bindings,
                    Some(i),
                    step,
                ));
            }
            num_consequences += 1;
        }

        // Check the passive set for consequences
        for step in self.search.passive_set.find_consequences(id) {
            if consequences.len() < limit {
                consequences.push(self.to_proof_step_info(
                    self.normalizer(),
                    project,
                    bindings,
                    None,
                    step,
                ));
            }
            num_consequences += 1;
        }

        Some(InfoResult {
            step,
            consequences,
            num_consequences,
        })
    }
}

#[cfg(test)]
mod inspiration_tests {
    use super::*;
    use crate::builder::BuildStatus;

    #[test]
    fn skolem_witnesses_are_diagnostic_only_even_with_a_matching_user_name() {
        use crate::expression::Expression;
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            "type Item: axiom\nlet p: Item -> Bool = axiom\nlet s0: Item = axiom",
        );
        let main = project.expect_ok("main");
        let bindings = &project.get_env_by_id(main).unwrap().bindings;
        let existential = bindings
            .evaluate_value(
                &Expression::expect_value("exists(x: Item) { p(x) }"),
                None,
                &project,
            )
            .unwrap();
        assert!(bindings.local_name_in_use(&crate::names::LocalName::unqualified("s0")));
        assert!(!bindings.local_name_in_use(&crate::names::LocalName::Synthetic(0)));
        let forged = crate::names::GlobalName::new(main, crate::names::LocalName::Synthetic(0));
        assert!(matches!(
            crate::code_generator::CodeGenerator::new(bindings).name_to_expr(&forged),
            Err(CodeGenError::Synthetic(_))
        ));
        let mut prover = Prover::new(&project, false);
        let clauses = prover
            .normalizer
            .normalize(&existential, false)
            .expect_clauses();
        assert_eq!(clauses.len(), 1);
        assert!(matches!(prover.try_clause_to_code(bindings, &clauses[0]),
            Err(CodeGenError::Synthetic(name)) if name == "s0"));
        assert!(
            Prover::to_clause_info(prover.normalizer(), bindings, None, &clauses[0])
                .text
                .is_some()
        );
        bindings.expect_good_code("p(s0)");
    }

    #[test]
    fn strict_clause_rendering_preserves_the_missing_import_error() {
        let mut project = Project::new_mock();
        project.mock("/mock/hidden.ac", "let flag: Bool = axiom");
        project.mock("/mock/main.ac", "theorem goal { true }");
        let hidden = project.expect_ok("hidden");
        let main = project.expect_ok("main");
        let owner = &project.get_env_by_id(hidden).unwrap().bindings;
        let unrelated = &project.get_env_by_id(main).unwrap().bindings;
        let flag = owner
            .get_constant_value("flag")
            .unwrap()
            .resolved()
            .unwrap();
        let mut prover = Prover::new(&project, false);
        let clauses = prover.normalizer.normalize(&flag, false).expect_clauses();
        assert_eq!(clauses.len(), 1);
        let clause = &clauses[0];
        assert_eq!(prover.try_clause_to_code(owner, clause).unwrap(), "flag");
        assert!(matches!(prover.try_clause_to_code(unrelated, clause),
            Err(CodeGenError::UnimportedModule(id, _)) if id == hidden));
        assert!(
            Prover::to_clause_info(prover.normalizer(), unrelated, None, clause)
                .text
                .is_some()
        );
    }

    #[test]
    fn graph_contradiction_specializes_depth_zero_inspirations() {
        let project = Project::new_mock();
        let mut prover = Prover::new(&project, false);
        let mut target = ProofStep::mock("c1(c2) != c2");
        target.truthiness = Truthiness::Counterfactual;
        let target_id = prover.search.active_set.activate(target).0;
        let pattern_id = prover
            .search
            .active_set
            .activate(ProofStep::mock("c1(x0) = x0"))
            .0;
        let contradiction = prover.search.active_set.graph.get_contradiction().unwrap();
        assert_eq!(prover.search.active_set.get_step(target_id).depth, 0);
        prover.search.report_term_graph_contradiction(contradiction);
        assert!(prover.search.final_step.as_ref().unwrap().finishes_proof());
        assert_eq!(prover.search.useful_passive.len(), 1);
        let step = &prover.search.useful_passive[0];
        let Rule::Specialization(info) = &step.rule else {
            panic!("missing concrete specialization")
        };
        assert_eq!(
            (info.pattern_id, info.inspiration_id),
            (pattern_id, Some(target_id))
        );
        assert_eq!(step.active_dependencies(), vec![pattern_id]);
        assert_eq!(step.rule.trace_source(), Some(pattern_id));
        let mut proof = Proof::new(
            &prover.normalizer,
            &AcornValue::Bool(false),
            crate::proof::Difficulty::Simple,
        );
        proof.add_step(
            ProofStepId::Active(pattern_id),
            prover.search.active_set.get_step(pattern_id),
        );
        let inputs = proof
            .reconstruct_step(step, crate::variable_map::VariableMap::new())
            .unwrap();
        assert_eq!(inputs.len(), 1);
        assert_eq!(
            inputs[0]
                .1
                .specialize_clause(&prover.search.active_set.get_step(pattern_id).clause),
            Some(step.clause.clone())
        );
        assert_eq!(
            step.active_dependencies_with_inspiration(true),
            vec![pattern_id, target_id]
        );
        assert_eq!(step.depth, 0);
        assert_eq!(step.truthiness, Truthiness::Factual);
    }

    #[test]
    fn concrete_rewrite_proofs_replay_generated_output() {
        let source = "type Foo: axiom\n\
            let f: Foo -> Foo = axiom\n\
            let p: Foo -> Bool = axiom\n\
            let c: Foo = axiom\n\
            axiom identity(x: Foo) { f(x) = x }\n\
            axiom witness { p(f(c)) }\n\
            theorem goal { p(c) }";
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", source);
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let node = env.get_node_by_name("goal");
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            prover.add_fact(fact);
        }
        prover.set_goal(&node.goal().unwrap());
        assert_eq!(prover.verification_search(), Outcome::Success);
        let bindings = node.bindings_for_codegen();
        let code = prover
            .print_proof_in_scope(&project, &bindings)
            .unwrap()
            .to_code(&bindings)
            .unwrap();
        println!("concrete rewrite emitted {} proof lines", code.len());
        for (body, expected) in [
            (code.join("\n"), BuildStatus::Good),
            ("exists(x: Foo) { x != x }".into(), BuildStatus::Warning),
        ] {
            let mut replay = Project::new_mock();
            replay.mock("/mock/main.ac", &format!("{source} by {{\n{body}\n}}"));
            assert_eq!(replay.sync_build_report().status, expected);
        }
    }
}

#[cfg(test)]
mod equality_provenance_tests {
    use super::*;
    use crate::acorn_type::AcornType;
    use crate::module::FIRST_NORMAL;
    use crate::proposition::{Source, SourceType};

    #[test]
    fn equality_assumptions_keep_their_source_truthiness_and_distinct_atoms() {
        let typ = AcornType::Data(
            crate::acorn_type::Datatype::new(FIRST_NORMAL, "Value".into()),
            vec![],
        );
        let left = AcornValue::new_constant(FIRST_NORMAL, "left".into(), vec![], typ.clone());
        let right = AcornValue::new_constant(FIRST_NORMAL, "right".into(), vec![], typ);
        for truthiness in [
            Truthiness::Factual,
            Truthiness::Hypothetical,
            Truthiness::Counterfactual,
        ] {
            let project = Project::new_mock();
            let mut prover = Prover::new(&project, false);
            let local = truthiness != Truthiness::Factual;
            let right_term = prover.normalizer.term_from_value(&right, local).unwrap();
            let source = Source {
                module: FIRST_NORMAL,
                source_type: SourceType::Axiom(Some("same".into())),
                ..Source::mock()
            };
            prover.add_fact(Fact::new(
                crate::proposition::Proposition::new(
                    AcornValue::new_equals(left.clone(), right.clone()),
                    source.clone(),
                ),
                truthiness,
            ));
            assert!(prover.error().is_none(), "{:?}", prover.error());
            let steps = prover.search.passive_set.iter_steps().collect::<Vec<_>>();
            assert_eq!(steps.len(), 1);
            let step = steps[0];
            assert_eq!(step.truthiness, truthiness);
            let Rule::Assumption(info) = &step.rule else {
                panic!("equality must retain its assumption rule")
            };
            assert_eq!(info.source, source);
            assert_eq!(step.clause.literals.len(), 1);
            assert!(step.clause.literals[0].positive);
            assert_ne!(step.clause.literals[0].left, step.clause.literals[0].right);
            assert_ne!(
                prover.normalizer.term_from_value(&left, local).unwrap(),
                right_term
            );
        }
    }
}

#[cfg(test)]
mod normalization_boundary_tests {
    use super::*;
    use crate::proposition::Source;

    #[test]
    fn false_assumptions_are_immediate_and_retain_inconsistency_policy() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "let p: Bool = axiom\ntheorem goal { p }");
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        let node = env.get_node_by_name("goal");
        let source = Source::mock();
        for truthiness in [Truthiness::Factual, Truthiness::Hypothetical] {
            for okay in [false, true] {
                let mut goal = node.goal().unwrap();
                goal.inconsistency_okay = okay;
                let mut prover = Prover::with_scope(&project, false, goal.proof_scope.clone());
                prover.add_fact(Fact::new(
                    crate::proposition::Proposition::new(AcornValue::Bool(false), source.clone()),
                    truthiness,
                ));
                assert!(prover.has_immediate_outcome());
                let step = prover.search.final_step.as_ref().unwrap();
                assert!(step.clause.is_impossible());
                assert_eq!(step.truthiness, truthiness);
                let Rule::Assumption(info) = &step.rule else {
                    panic!("missing false source")
                };
                assert_eq!(info.source, source);
                prover.set_goal(&goal);
                assert!(prover.has_immediate_outcome());
                assert_eq!(
                    prover.verification_search(),
                    if okay {
                        Outcome::Success
                    } else {
                        Outcome::Inconsistent
                    }
                );
                assert_eq!(prover.iter_active_steps().count(), 0);
            }
        }
    }

    #[test]
    fn a_true_goal_keeps_its_immediate_counterfactual_success() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem goal { true }");
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        let node = env.get_node_by_name("goal");
        let mut prover = project.prover_for_node(&node, false);
        assert!(!prover.has_immediate_outcome());
        prover.set_goal(&node.goal().unwrap());
        assert!(prover.has_immediate_outcome());
        assert_eq!(
            prover.search.final_step.as_ref().unwrap().truthiness,
            Truthiness::Counterfactual
        );
        assert_eq!(prover.verification_search(), Outcome::Success);
        assert_eq!(prover.iter_active_steps().count(), 0);
    }

    #[test]
    fn normalization_errors_remain_immediate_terminal_errors() {
        let project = Project::new_mock();
        let mut prover = Prover::new(&project, false);
        let value = AcornValue::constant(
            ModuleId(2),
            "item".into(),
            vec![],
            crate::acorn_type::AcornType::Data(
                crate::acorn_type::Datatype::new(ModuleId(2), "Item".into()),
                vec![],
            ),
        );
        let mut source = Source::mock();
        source.range.start.line = 8;
        source.range.end.line = 9;
        let range = source.range;
        let fact = Fact::new(
            crate::proposition::Proposition::new(value, source),
            Truthiness::Factual,
        );
        let failure = crate::normalizer::Normalizer::new()
            .normalize_fact(fact.clone())
            .err()
            .unwrap();
        assert_eq!(failure.range, range);
        assert_eq!(
            failure.message,
            "normalization requires a Boolean value, got Item"
        );
        prover.add_fact(fact);
        assert!(prover.has_immediate_outcome());
        assert_eq!(
            prover.error(),
            Some("normalization requires a Boolean value, got Item")
        );
        assert_eq!(
            prover.verification_search(),
            Outcome::Error("normalization requires a Boolean value, got Item".into())
        );
    }
}

#[cfg(test)]
mod goal_fact_demand_tests {
    use super::*;

    #[test]
    fn rejected_goal_replacement_is_a_terminal_setup_error() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem example { true }");
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let node = env.get_node_by_name("example");
        let goal = node.goal().unwrap();
        let mut prover = project.prover_for_node(&node, false);
        prover.try_set_goal(&goal).unwrap();
        let rejected = prover.install_goal(&goal).unwrap_err();
        assert_eq!(rejected.range, goal.range());
        assert_eq!(rejected.message, "a goal is already installed");
        let error = prover.try_set_goal(&goal).unwrap_err();
        assert_eq!(prover.verification_search(), Outcome::Error(error));
    }

    #[test]
    fn negating_a_goal_requests_generic_facts() {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            "define identity<T>(x: T) -> T { x }\ntheorem goal { identity(true) = true }",
        );
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let node = env.get_node_by_name("goal");
        let goal = node.goal().unwrap();
        let mut prover = Prover::new(&project, false);
        let definitions = node
            .usable_facts(&project)
            .into_iter()
            .filter(|fact| {
                fact.as_proposition().unwrap().source.name().as_deref() == Some("identity")
            })
            .collect::<Vec<_>>();
        assert_eq!(definitions.len(), 1);
        assert!(definitions[0].as_proposition().unwrap().value.is_generic());
        for fact in definitions {
            prover.add_fact(fact);
        }
        assert_eq!(prover.search.passive_set.iter_steps().count(), 0);
        prover.set_goal(&goal);
        assert!(prover.error().is_none(), "{:?}", prover.error());
        assert!(matches!(prover.search.setup, Ok(Some(_))));
        let steps = prover.search.passive_set.iter_steps().collect::<Vec<_>>();
        assert!(!steps.is_empty());
        assert!(steps
            .iter()
            .any(|step| step.truthiness == Truthiness::Counterfactual));
        assert!(steps.iter().any(|step| matches!(
            &step.rule,
            Rule::Assumption(info) if info.source.name().as_deref() == Some("identity")
        )));
    }
}

#[cfg(test)]
mod fact_batch_tests {
    use super::*;
    use crate::acorn_type::AcornType;
    use crate::proposition::Source;

    #[test]
    fn batch_errors_preserve_only_the_successful_prefix_and_remain_terminal() {
        for false_first in [true, false] {
            for truthiness in [Truthiness::Factual, Truthiness::Counterfactual] {
                let mut source = Source::mock();
                source.range.start.line = 17;
                let impossible = Fact::new(
                    crate::proposition::Proposition::new(AcornValue::Bool(false), source.clone()),
                    truthiness,
                );
                let invalid = Fact::new(
                    crate::proposition::Proposition::new(
                        AcornValue::constant(
                            ModuleId(2),
                            "item".into(),
                            vec![],
                            AcornType::Data(
                                crate::acorn_type::Datatype::new(ModuleId(2), "Item".into()),
                                vec![],
                            ),
                        ),
                        Source::mock(),
                    ),
                    Truthiness::Factual,
                );
                let facts = if false_first {
                    vec![impossible, invalid]
                } else {
                    vec![invalid, impossible]
                };
                let project = Project::new_mock();
                let mut prover = Prover::new(&project, false);
                let mut steps = vec![];
                let result = prover.normalizer.append_facts(facts, &mut steps);
                let diagnostic = "normalization requires a Boolean value, got Item";
                assert_eq!(result, Err(diagnostic.into()));
                assert_eq!(steps.len(), usize::from(false_first));
                prover.add_normalized_steps(steps, result);
                assert!(prover.has_immediate_outcome());
                assert_eq!(prover.error(), Some(diagnostic));
                assert!(prover.get_final_step().is_none());
                assert!(prover.get_proof().is_none());
                assert!(prover.get_useful_source_names().is_none());
                assert_eq!(
                    prover.verification_search(),
                    Outcome::Error(diagnostic.into())
                );
                assert_eq!(prover.iter_active_steps().count(), 0);
                if false_first {
                    let step = prover.search.final_step.as_ref().unwrap();
                    assert!(step.clause.is_impossible());
                    assert_eq!(step.truthiness, truthiness);
                    let Rule::Assumption(info) = &step.rule else {
                        panic!("expected original assumption")
                    };
                    assert_eq!(info.source, source);
                    assert_eq!(info.defined_atom, None);
                } else {
                    assert!(prover.search.final_step.is_none());
                }
            }
        }
    }

    #[test]
    fn demanded_false_fact_does_not_replace_the_later_counterfactual_outcome() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "define mark<T>(x: T) -> Bool { true }\naxiom impossible<T>(x: T) { false and mark(x) }\ntheorem goal { mark(true) or true }");
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let node = env.get_node_by_name("goal");
        let facts = node
            .usable_facts(&project)
            .into_iter()
            .filter(|fact| {
                fact.as_proposition().unwrap().source.name().as_deref() == Some("impossible")
            })
            .collect::<Vec<_>>();
        assert_eq!(facts.len(), 1);
        assert!(facts[0].as_proposition().unwrap().value.is_generic());
        let mut prover = Prover::new(&project, false);
        prover.add_fact(facts[0].clone());
        assert!(!prover.has_immediate_outcome());
        let goal = node.goal().unwrap();
        prover.set_goal(&goal);
        assert!(prover.error().is_none());
        let step = prover.search.final_step.as_ref().unwrap();
        assert!(step.clause.is_impossible());
        assert_eq!(step.truthiness, Truthiness::Counterfactual);
        let Rule::Assumption(info) = &step.rule else {
            panic!("expected assumption")
        };
        assert_ne!(info.source, facts[0].as_proposition().unwrap().source);
        assert_eq!(info.source.range, goal.range());
        assert_eq!(info.defined_atom, None);
        assert_eq!(prover.verification_search(), Outcome::Success);
    }
}

#[cfg(test)]
mod contextual_goal_role_tests {
    use super::*;
    use crate::module::ModuleRef;

    #[test]
    fn goal_metadata_does_not_change_forced_assumption_roles_or_cache_policy() {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            "let p: Bool = axiom\nlet q: Bool = axiom\ntheorem goal { p -> q }",
        );
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        let node = env.get_node_by_name("goal");
        let resolve = |id| (id == module).then(|| ModuleRef::Name("main".into()));
        let mut baseline = node.goal().unwrap();
        // The theorem block has already split its premise. Exercise the direct
        // goal API with the complete admitted implication instead.
        baseline.proposition = node.current().proposition().unwrap().clone();
        assert!(matches!(
            baseline.value(),
            AcornValue::Binary(crate::acorn_value::BinaryOp::Implies, _, _)
        ));
        let expected_policy =
            crate::persistent_cache::goal_policy(std::slice::from_ref(&baseline), &resolve)
                .unwrap();
        for depth in [0, 4] {
            for role in [
                Truthiness::Factual,
                Truthiness::Hypothetical,
                Truthiness::Counterfactual,
            ] {
                let mut context = node.goal().unwrap();
                context.proposition = baseline.proposition.clone();
                let prop = &mut context.proposition;

                *prop = prop.clone().with_depth(depth).with_truthiness(role);
                assert_eq!(
                    crate::persistent_cache::goal_policy(std::slice::from_ref(&context), &resolve)
                        .unwrap(),
                    expected_policy
                );
                let mut prover = Prover::with_scope(&project, false, context.proof_scope.clone());
                prover.set_goal(&context);
                assert!(prover.error().is_none());
                let steps: Vec<_> = prover.search.passive_set.iter_steps().collect();
                assert_eq!(steps.len(), 2);
                assert_eq!(
                    steps
                        .iter()
                        .filter(|step| step.truthiness == Truthiness::Hypothetical)
                        .count(),
                    1
                );
                assert_eq!(
                    steps
                        .iter()
                        .filter(|step| step.truthiness == Truthiness::Counterfactual)
                        .count(),
                    1
                );
                assert_eq!(prover.quick_verification_search(), Outcome::Exhausted);
            }
        }
    }
}
