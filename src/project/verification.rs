// Modified for Venticorn.
// Builder methods live beside the project so the module graph and cache stay private.
use super::*;
use crate::builder::BuildError;
use crate::prover::{ProofEngine, ProverMode};
use std::rc::Rc;

/// Bind one build to its project without extending the lifetime of the handler.
pub(crate) struct ProjectBuild<'p, 'b, 'a> {
    project: &'p Project,
    replay: crate::checker::ReplayCache<'p>,
    reverify: bool,
    check_hashes: bool,
    builder: &'b mut Builder<'a>,
}

impl<'a> Builder<'a> {
    pub(crate) fn bind<'p, 'b>(&'b mut self, project: &'p Project) -> ProjectBuild<'p, 'b, 'a> {
        ProjectBuild {
            project,
            replay: crate::checker::ReplayCache::new(project),
            reverify: project.verify || self.reverify || self.training_output.is_some(),
            check_hashes: project.check_hashes
                && self.check_hashes
                && !self.clean_certs
                && self.training_output.is_none(),
            builder: self,
        }
    }

    /// Verify the selected goal or all registered targets.
    pub fn build(&mut self, project: &Project) {
        project.build(self);
    }
}

impl ProjectBuild<'_, '_, '_> {
    /// Verify the selected goal or all targets, recording status and evidence on this builder.
    pub(super) fn run(&mut self) {
        let project = self.project;
        if self.builder.clean_certs && (!project.use_certs || self.reverify) {
            self.builder
                .log_global("cleaning requires certificate generation".into());
            self.builder.status = BuildStatus::Error;
            self.builder.finish_build(false);
            return;
        }
        if self.reverify && !project.use_certs {
            self.builder
                .log_global("reverification requires certificate mode".into());
            self.builder.status = BuildStatus::Error;
            self.builder.finish_build(false);
            return;
        }
        if project.use_certs && self.builder.dataset.is_some() {
            self.builder
                .log_global("certificate verification cannot collect training data".into());
            self.builder.status = BuildStatus::Error;
            self.builder.finish_build(false);
            return;
        }
        if let Some((module, line)) = self.builder.single_goal.clone() {
            if let Err(error) = self.build_selected_goal(&module, line) {
                self.builder.log_global(error);
                self.builder.status = BuildStatus::Error;
            }
            self.builder.finish_build(true);
            return;
        }
        // Build in alphabetical order by module name for consistency.
        let mut targets = project.targets.iter().collect::<Vec<_>>();
        targets.sort();

        let summary = if targets.len() > 5 {
            format!("verifying {} modules...", targets.len())
        } else {
            format!(
                "verifying modules: {}",
                targets
                    .iter()
                    .map(|target| target.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        self.builder.log_global(summary);

        // The first phase is the "loading phase". We load modules and look for errors.
        // If there are errors, we won't try to do proving.
        let mut envs = vec![];
        if project.reject_axioms {
            // A selected target may report only a secondary import error.
            // Include the primary source diagnostic from its dependency.
            for (id, error) in project.errors() {
                let module = &project.modules[id.index()].descriptor;
                if !error.secondary && !project.targets.contains(module) {
                    self.builder
                        .log_loading_error_at(module, &project.display_path(module), error);
                }
            }
        }
        for target in &targets {
            let module = project.get_module_by_ref(target);
            match module {
                Module::Ok(env) => {
                    self.builder.module_loaded(&env);
                    envs.push((target, env));
                }
                Module::Error(e) => {
                    if e.secondary {
                        if self.builder.log_secondary_errors {
                            self.builder.log_global(format!("import error: {}", e));
                        }
                        self.builder.status = BuildStatus::Error;
                    } else {
                        self.builder
                            .log_loading_error_at(target, &project.display_path(target), e);
                    }
                }
                Module::None => {
                    // Targets are supposed to be loaded already.
                    self.builder
                        .log_global(format!("error: module {} is not loaded", target));
                    self.builder.status = BuildStatus::Error;
                }
                Module::Loading => {
                    // Happens if there's a circular import. A more localized error should
                    // show up elsewhere, so let's just log.
                    self.builder
                        .log_global(format!("error: module {} stuck in loading", target));
                    self.builder.status = BuildStatus::Error;
                }
            }
        }

        if self.builder.status.is_error() {
            self.builder.finish_build(false);
            return;
        }

        if project.use_certs {
            self.builder.start_certificates();
        } else {
            project.seed_persistent_advice(self.builder);
        }
        self.builder.loading_phase_complete();

        let manifest = if project.use_certs && self.check_hashes && !self.reverify {
            project.certificate_manifest()
        } else {
            None
        };

        // The second pass is the "proving phase".
        for (target, env) in envs {
            if let Err(error) = self.verify_target(target, env, manifest.as_ref()) {
                self.builder.log_build_error(error);
                self.builder.module_proving_complete(target);
            }
            if self.builder.status.is_error()
                || (self.builder.exit_on_warning && !self.builder.status.is_good())
            {
                self.builder.finish_build(false);
                return;
            }
        }
        self.builder.finish_build(
            !project.build_stopped.is_cancelled()
                && self.builder.goals_done == self.builder.goals_total,
        );
    }

    /// Resolve the selected source line on this build. Earlier and later goals
    /// are not visited, so the result cannot stand in for a completed module.
    #[cfg(feature = "onnx")]
    fn generate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        output: &mut CertificateStore,
    ) -> Result<(), BuildError> {
        let start = std::time::Instant::now();
        let request = crate::goal_context::GenerationGoal::new(self.project, node)
            .map_err(|e| BuildError::goal(goal, e))?;
        let generator = self
            .builder
            .generator
            .as_ref()
            .ok_or_else(|| BuildError::goal(goal, "missing generator"))?;
        let attempt = generator
            .search(request)
            .map_err(|e| BuildError::goal(goal, e.to_string()))?;
        if self.builder.stop_if_requested(&self.project.build_stopped) {
            return Ok(());
        }
        let cert = attempt
            .certificate()
            .map_err(|e| BuildError::goal(goal, e.to_string()))?;
        self.builder
            .generation_finished(goal, start.elapsed(), cert.is_some());
        if let Some(cert) = cert {
            if self.builder.verbose {
                self.builder.log_certificate(&cert);
            }
            output.certs.push(cert);
        }
        Ok(())
    }

    fn build_selected_goal(&mut self, target: &ModuleRef, line: u32) -> Result<(), String> {
        let project = self.project;
        let env = project
            .get_env_by_ref(target)
            .ok_or_else(|| format!("cannot load {target}"))?;
        let path = env.path_for_line(line).map_err(|error| {
            format!("no proposition for line {} in {target}: {error}", line + 1)
        })?;
        let node = NodeCursor::from_path(env, &path);
        let count = node.node().terminal_count();
        if count == 0 {
            return Err(format!("no proof obligation for line {}", line + 1));
        }
        self.builder.goals_total =
            i32::try_from(count).map_err(|_| "too many obligations on one line")?;
        self.builder.loading_phase_complete();
        for (index, cursor) in node.terminal_goals().enumerate() {
            if self.builder.stop_if_requested(&project.build_stopped) {
                break;
            }
            let mut goal = cursor.goal()?;
            if !project.use_certs {
                goal.cache_modules = Some(project.cache_modules.clone());
            }
            self.build_line_obligation(target, line, cursor, goal, index)?;
            if self.builder.status.is_error()
                || (self.builder.exit_on_warning && !self.builder.status.is_good())
            {
                break;
            }
        }
        Ok(())
    }

    fn build_line_obligation(
        &mut self,
        target: &ModuleRef,
        line: u32,
        node: NodeCursor,
        goal: Goal,
        index: usize,
    ) -> Result<(), String> {
        let project = self.project;
        #[cfg(feature = "onnx")]
        if self.builder.generator.is_some() {
            self.builder.module_proving_started(target);
            if let Err(e) = self.generate(&node, &goal, &mut CertificateStore::default()) {
                self.builder.log_build_error(e);
            }
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        let mut certificates = project.use_certs.then(|| ModuleCertificates {
            candidates: project.certificate_worklist(target).unwrap_or_default(),
            output: CertificateStore::default(),
        });
        if self.reverify {
            if let Some(proofs) = certificates.as_mut() {
                let pending = &mut proofs.candidates;
                // Repeated display names are ordered by the same postorder traversal
                // as a full build. Skip earlier entries without checking unrelated goals.
                let env = project
                    .get_env_by_ref(target)
                    .ok_or_else(|| format!("cannot load {target}"))?;
                let path = node.path();
                let mut occurrence = 0;
                let mut siblings = 0;
                for earlier in env.iter_goals() {
                    if earlier.path() == path {
                        if siblings == index {
                            break;
                        }
                        siblings += 1;
                    }
                    if earlier.goal()?.name == goal.name {
                        occurrence += 1;
                    }
                }
                pending.skip_occurrences(&goal.name, occurrence);
            }
            self.builder.module_proving_started(target);
            if let Err(error) = self.require_certificate(
                &node,
                &goal,
                certificates
                    .as_mut()
                    .expect("certificate mode checked at build start"),
            ) {
                self.builder.log_build_error(error);
            }
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        let mut context = ModuleVerification {
            target,
            hash: None,
            reuse_enabled: false,
            hints_enabled: false,
            goal_index: 0,
            goals: &[],
            certificates: certificates.as_mut(),
        };
        let prover = if !project.use_certs
            && !self.check_hashes
            && project.cache_policy != CachePolicy::Disabled
        {
            project.filtered_processor_for_node(target,&node)?.ok_or_else(||format!("no usable cached premises for {target} at line {}. Run verification with --cache first.",line+1))?
        } else {
            project.try_prover_for_node(&node, false)?
        };
        self.builder.module_proving_started(target);
        if self.builder.verbose {
            self.builder
                .log_global(format!("proving {} ...", goal.name));
        }
        if let Err(error) = self.prove(Rc::new(prover), None, &node, goal, &mut context) {
            self.builder.log_build_error(error);
        }
        self.builder.module_proving_complete(target);
        Ok(())
    }

    // A short hinted attempt never mutates the full prover. Only bounded search
    // misses retry; errors, cancellation, inconsistency and unusable successes
    // remain terminal and are reported by the normal proof-acceptance path.
    pub(super) fn search_goal(
        &mut self,
        mut prover: Processor,
        guided: Option<Processor>,
        goal: &Goal,
    ) -> Result<Option<GoalSearch>, BuildError> {
        let project = self.project;
        // Check both setups before choosing a subset or accepting an immediate result.
        if let Some(message) = prover
            .error()
            .or_else(|| guided.as_ref().and_then(Processor::error))
        {
            return Err(BuildError::goal(goal, message));
        }
        let mut fallback = false;
        if !prover.has_immediate_outcome() {
            if let Some(mut guided) = guided {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    return Ok(None);
                }
                self.builder.hinted_searches += 1;
                let start = std::time::Instant::now();
                let outcome = ProofEngine::search(&mut guided, ProverMode::Guided);
                let elapsed = start.elapsed();
                if self.builder.stop_if_requested(&project.build_stopped) {
                    self.builder.search_attempt_finished(&guided, elapsed);
                    return Ok(None);
                }
                if outcome.allows_full_retry() {
                    self.builder.search_attempt_finished(&guided, elapsed);
                    fallback = true;
                } else {
                    return Ok(Some(GoalSearch {
                        processor: guided,
                        outcome,
                        elapsed,
                        hinted: true,
                    }));
                }
            }
        }
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(None);
        }
        if fallback {
            self.builder.hint_fallbacks += 1;
        }
        let start = std::time::Instant::now();
        let params = if self.builder.single_goal.is_some() {
            ProverMode::Interactive
        } else {
            ProverMode::Verification
        };
        let outcome = ProofEngine::search(&mut prover, params);
        let elapsed = start.elapsed();
        if self.builder.stop_if_requested(&project.build_stopped) {
            self.builder.search_attempt_finished(&prover, elapsed);
            return Ok(None);
        }
        Ok(Some(GoalSearch {
            processor: prover,
            outcome,
            elapsed,
            hinted: false,
        }))
    }

    fn require_certificate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
    ) -> Result<(), BuildError> {
        if !self.replay_certificate(node, goal, proofs)? {
            return Err(BuildError::goal(goal, "no valid saved certificate"));
        }
        Ok(())
    }

    // A miss may fall back to search only in generation mode.
    // Returns true when the goal was handled or verification was interrupted.
    fn replay_certificate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
    ) -> Result<bool, BuildError> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(true);
        }
        let candidates = &mut proofs.candidates;
        let replay = crate::processor::CertificateReplay::new(project, node);
        let checked = if self.reverify {
            candidates
                .check_next(&goal.name, |cert| {
                    replay.check_cached(cert, &mut self.replay)
                })
                .map_err(|error| {
                    BuildError::goal(goal, format!("saved certificate failed to verify: {error}"))
                })?
        } else {
            candidates.take_matching(&goal.name, |cert| {
                !project.build_stopped.is_cancelled()
                    && replay.check_cached(cert, &mut self.replay).is_ok()
            })
        };
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(true);
        }
        let Some(mut cert) = checked else {
            return Ok(false);
        };
        if self.builder.clean_certs {
            cert = crate::checker::Checker::clean_cert(project, node, cert).map_err(|error| {
                BuildError::goal(goal, format!("certificate cleaning failed: {error}"))
            })?;
        }
        if let Some(writer) = self.builder.training_output.as_mut() {
            let context = crate::goal_context::GoalContext::from_project_and_goal(project, goal)
                .ok_or_else(|| BuildError::goal(goal, "cannot render training context"))?;
            writer(&context, &cert).map_err(|e| {
                BuildError::goal(goal, format!("cannot write training record: {e}"))
            })?;
        }
        self.builder.log_certificate(&cert);
        proofs.output.certs.push(cert);
        self.builder.certificate_finished(goal);
        Ok(true)
    }

    fn prove(
        &mut self,
        prover: Rc<Processor>,
        guided: Option<Rc<Processor>>,
        node: &NodeCursor,
        goal_context: Goal,
        context: &mut ModuleVerification,
    ) -> Result<bool, BuildError> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(false);
        }
        let target = context.target;
        if let Some(proofs) = context.certificates.as_deref_mut() {
            if self.replay_certificate(node, &goal_context, proofs)? {
                return Ok(!self.builder.status.is_error());
            }
        }
        debug_assert!(!self.reverify);
        // A block can change scope after its children. Rebuild the goal's
        // search inputs only after independent replay has missed.
        let (prover, guided) = if prover.proof_scope() != &goal_context.proof_scope {
            (
                project.try_prover_at_scope(node, &goal_context.proof_scope, None, true)?,
                if context.hints_enabled {
                    self.guided_at_scope(node, &goal_context.proof_scope, true, context)?
                } else {
                    None
                },
            )
        } else {
            (Rc::unwrap_or_clone(prover), guided.map(Rc::unwrap_or_clone))
        };
        if self.builder.verbose {
            self.builder.log_global(format!(
                "Goal {} — {}",
                goal_context.name, goal_context.proposition.value
            ));
        }
        let prover = prover.with_goal(&goal_context)?;
        let guided = guided.map(|p| p.with_goal(&goal_context)).transpose()?;
        let previous_fallbacks = self.builder.hint_fallbacks;
        let Some(search) = self.search_goal(prover, guided, &goal_context)? else {
            return Ok(false);
        };
        if self.builder.hint_fallbacks != previous_fallbacks {
            // A retry is not evidence that either attempt proved the goal.
            // This belongs in the log, never in the editor's diagnostic list.
            self.builder.log_global(format!(
                "{}, line {}: filtered search required full search",
                project.display_path(target),
                goal_context.first_line + 1
            ));
        }
        if self.builder.verbose && matches!(search.outcome, Outcome::Exhausted) {
            self.builder.log_global("search exhausted".into());
        }
        let accepted = if let Some(proofs) = context.certificates.as_deref_mut() {
            let output = &mut proofs.output;
            let verbose = self.builder.verbose;
            let clean = self.builder.clean_certs;
            self.builder.finish_search_with(
                &search.processor,
                &goal_context,
                search.outcome,
                search.elapsed,
                Some(&mut |prover| {
                    let mut cert =
                        prover.checked_certificate(project, node, Some(&mut self.replay))?;
                    if clean {
                        cert = crate::checker::Checker::clean_cert(project, node, cert)?;
                    }
                    if verbose {
                        // Check the exact exported sequence as an external certificate.
                        prover.check_cert(project, node, &cert)?;
                    }
                    output.certs.push(cert);
                    Ok(())
                }),
            )
        } else {
            self.builder.finish_search(
                &search.processor,
                &goal_context,
                search.outcome,
                search.elapsed,
            )
        };
        if accepted && context.certificates.is_some() {
            self.builder.certs_created += 1;
        }
        if accepted && self.builder.verbose && !project.use_certs {
            if let Some(proof) = search.processor.get_proof() {
                match proof.to_code(&node.bindings_for_codegen()) {
                    Ok(code) => self
                        .builder
                        .log_global(format!("Success!\n\ngenerated code:\n{}", code.join("\n"))),
                    Err(error) => {
                        return Err(BuildError::goal(
                            &goal_context,
                            format!("error generating code: {error}"),
                        ))
                    }
                }
                match search.processor.check_concrete(project, node) {
                    Ok(lines) => self
                        .builder
                        .log_global(format!("checked refutation:\n{}", lines.join("\n"))),
                    Err(error) => self
                        .builder
                        .log_global(format!("independent replay failed: {error}")),
                }
            }
        }
        if accepted && self.builder.verbose {
            if let Some(cert) = context
                .certificates
                .as_ref()
                .and_then(|proofs| proofs.output.certs.last())
            {
                self.builder.log_certificate(cert);
            }
        }
        if accepted && search.hinted {
            self.builder.hinted_successes += 1;
        }
        if context.hints_enabled {
            let theorem_name = node.top_block_name();
            let theorem: &str = &theorem_name;
            let mut premises = if accepted {
                project.collect_theorem_premises(&search.processor)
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
            self.builder.record_theorem_premises(theorem, premises);
        }
        Ok(!self.builder.status.is_error()
            && (!self.builder.exit_on_warning || self.builder.status.is_good()))
    }
    // Skip prover construction only if every current obligation in the block
    // matches completed typed evidence, including its complete enclosing scope.
    fn reuse_verified_block(
        &mut self,
        node: &NodeCursor,
        context: &mut ModuleVerification,
    ) -> Option<bool> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Some(false);
        }
        if !context.reuse_enabled {
            return None;
        }
        let hash = context.hash?;
        let end = context.goal_index + node.node().num_goals();
        let goals = &context.goals[context.goal_index..end];
        if !goals.iter().enumerate().all(|(offset, goal)| {
            self.builder.previous_cache().matches_prefix(
                context.target,
                hash,
                goal,
                context.goal_index + offset,
            )
        }) {
            return None;
        }
        if !goals.is_empty() {
            project.retain_theorem_premises(
                context.target,
                Some(&node.top_block_name()),
                self.builder,
            );
        }
        for goal in goals {
            if self.builder.stop_if_requested(&project.build_stopped) {
                return Some(false);
            }
            self.builder.cached_goal_finished(goal);
            context.goal_index += 1;
        }
        Some(true)
    }

    fn guided_at_scope(
        &self,
        node: &NodeCursor,
        scope: &crate::proof_scope::ProofScope,
        include_children: bool,
        context: &ModuleVerification,
    ) -> Result<Option<Processor>, BuildError> {
        debug_assert!(context.hints_enabled);
        let Some(premises) = Project::cached_premises(self.builder, context.target, node) else {
            return Ok(None);
        };
        self.project
            .make_filtered_processor(node, premises, scope, include_children)
    }

    // Check children before the containing goal. Only earlier siblings
    // are in scope at the point a child is visited.
    fn verify_build_node(
        &mut self,
        prover: Rc<Processor>,
        guided: Option<Rc<Processor>>,
        node: &mut NodeCursor,
        context: &mut ModuleVerification,
    ) -> Result<bool, BuildError> {
        let project = self.project;
        if self.builder.stop_if_requested(&project.build_stopped) {
            return Ok(false);
        }
        if !node.requires_verification() {
            return Ok(true);
        }
        // Descendants share a stable prefix. Only extending that prefix
        // with a sibling fact or starting a search requires a private copy.
        let changed = prover.proof_scope() != node.entry_scope();
        let mut prover = if changed {
            Rc::new(project.try_prover_at_scope(node, node.entry_scope(), None, false)?)
        } else {
            prover
        };
        let mut guided = if !context.hints_enabled {
            None
        } else if changed {
            self.guided_at_scope(node, node.entry_scope(), false, context)?
                .map(Rc::new)
        } else {
            guided
        };
        if node.num_children() > 0 {
            node.descend(0);
            loop {
                if !self.verify_build_node(Rc::clone(&prover), guided.clone(), node, context)? {
                    return Ok(false);
                }
                if let Some(fact) = node.get_fact() {
                    if let Some(guided) = &mut guided {
                        Rc::make_mut(guided).ingest_fact(fact.clone())?;
                    }
                    Rc::make_mut(&mut prover).ingest_fact(fact)?;
                }
                if !node.has_next() {
                    break;
                }
                node.next();
            }
            node.ascend();
        }
        let mut goals = node.terminal_goals().peekable();
        while let Some(cursor) = goals.next() {
            let node = &cursor;
            // A child completion callback can cancel before its parent is reached.
            if self.builder.stop_if_requested(&project.build_stopped) {
                return Ok(false);
            }
            let goal = project.cache_goal_context(&node);
            let reused = context.reuse_enabled
                && context.hash.is_some_and(|hash| {
                    self.builder.previous_cache().matches_prefix(
                        context.target,
                        hash,
                        &goal,
                        context.goal_index,
                    )
                });
            context.goal_index += 1;
            if reused {
                let theorem = context.hints_enabled.then(|| node.top_block_name());
                project.retain_theorem_premises(context.target, theorem.as_deref(), self.builder);
                self.builder.cached_goal_finished(&goal);
            } else {
                if goals.peek().is_none() {
                    return self.prove(prover, guided, node, goal, context);
                }
                if !self.prove(Rc::clone(&prover), guided.clone(), node, goal, context)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    // On failure the caller reports the diagnostic while the module is still active.
    fn verify_target(
        &mut self,
        target: &ModuleRef,
        env: &Environment,
        manifest: Option<&crate::manifest::Manifest>,
    ) -> Result<(), BuildError> {
        let project = self.project;
        let dependencies = if project.use_certs {
            Vec::new()
        } else {
            env.proof_dependencies()
                .into_iter()
                .map(|id| project.modules[id.index()].descriptor.clone())
                .collect()
        };
        let goals = env
            .iter_goals()
            .map(|node| project.cache_goal_context(&node))
            .collect::<Vec<_>>();
        let hash = if project.use_certs {
            None
        } else {
            project.get_module_hash(env.module_id)
        };
        self.builder.module_proving_started_with_metadata(
            target,
            dependencies,
            hash.cloned(),
            Some(goals.len()),
        );
        if self.builder.stop_if_requested(&project.build_stopped) {
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        #[cfg(feature = "onnx")]
        if self.builder.generator.is_some() {
            let mut output = CertificateStore::default();
            for (node, goal) in env.iter_goals().zip(&goals) {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    break;
                }
                self.generate(&node, goal, &mut output)?;
                if self.builder.status.is_error()
                    || (self.builder.exit_on_warning && !self.builder.status.is_good())
                {
                    break;
                }
            }
            self.builder.module_proving_complete(target);
            self.builder.finish_certificates(target, output);
            return Ok(());
        }
        let saved = project.saved_certificates(target);
        let mut certificates = project.use_certs.then(ModuleCertificates::default);
        let reuse_requested = !project.use_certs
            && self.check_hashes
            && project.cache_policy != CachePolicy::Disabled
            && self.builder.dataset.is_none();
        let dependencies_verified = reuse_requested
            && project
                .all_proof_dependencies(env.module_id)
                .into_iter()
                .all(|id| {
                    let Some(dependency) = project.get_env_by_id(id) else {
                        return false;
                    };
                    self.builder.previous_cache().matches(
                        &project.modules[id.index()].descriptor,
                        project.get_module_hash(id),
                        &dependency
                            .iter_goals()
                            .map(|node| project.cache_goal_context(&node))
                            .collect::<Vec<_>>(),
                    )
                });
        let reuse_enabled = dependencies_verified;
        if self.builder.stop_if_requested(&project.build_stopped) {
            self.builder.module_proving_complete(target);
            return Ok(());
        }
        // Declaration ranges come from this parse, independently of proof reuse.
        if self.builder.include_declarations {
            for node in &env.nodes {
                if node.is_structural() {
                    self.builder
                        .log_verified(node.first_line(), node.last_line());
                    if self.builder.stop_if_requested(&project.build_stopped) {
                        self.builder.module_proving_complete(target);
                        return Ok(());
                    }
                }
            }
        }
        // A matching manifest is a scheduling hint. Even on an exact hit
        // every proof must replay in the current environment. Keep the store
        // intact until the entire pass succeeds so repair can retry duplicates.
        if let Some(store) = saved.as_ref() {
            if store.certs.len() == goals.len()
                && manifest.is_some_and(|m| project.sources_match(env.module_id, m))
                && env.iter_goals().zip(&store.certs).all(|(node, cert)| {
                    !project.build_stopped.is_cancelled()
                        && crate::processor::CertificateReplay::new(project, &node)
                            .check_cached(cert, &mut self.replay)
                            .is_ok()
                })
            {
                for (goal, cert) in goals.iter().zip(&store.certs) {
                    if self.builder.stop_if_requested(&project.build_stopped) {
                        self.builder.module_proving_complete(target);
                        return Ok(());
                    }
                    self.builder.log_certificate(cert);
                    self.builder.certificate_finished(goal);
                }
                self.builder.module_proving_complete(target);
                self.builder.modules_cached += 1;
                self.builder.finish_certificates(target, saved.unwrap());
                return Ok(());
            }
        }
        if let Some(proofs) = &mut certificates {
            proofs.candidates = saved
                .map(CertificateStore::into_worklist)
                .unwrap_or_default();
        }
        if self.reverify {
            // In read-only mode the checker reconstructs all facts from the
            // selected cursor. Never prepare a search graph or a hint fallback.
            let proofs = certificates
                .as_mut()
                .expect("certificate mode checked at build start");
            for (node, goal) in env.iter_goals().zip(&goals) {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    break;
                }
                self.require_certificate(&node, goal, proofs)?;
                if self.builder.status.is_error() {
                    break;
                }
            }
        } else if reuse_enabled && self.builder.previous_cache().matches(target, hash, &goals) {
            self.builder.modules_cached += 1;
            // Retain one complete hint per theorem, not one clone per nested goal.
            for node in &env.nodes {
                if node.num_goals() > 0 {
                    project.retain_theorem_premises(target, Some(&node.block_name()), self.builder);
                }
            }
            for goal in &goals {
                if self.builder.stop_if_requested(&project.build_stopped) {
                    break;
                }
                self.builder.cached_goal_finished(goal);
            }
        } else if !env.nodes.is_empty() {
            let mut context = ModuleVerification {
                target,
                hash,
                reuse_enabled,
                hints_enabled: !project.use_certs
                    && project.cache_policy != CachePolicy::Disabled
                    && self.builder.dataset.is_none(),
                goal_index: 0,
                goals: &goals,
                certificates: certificates.as_mut(),
            };
            let mut node = NodeCursor::new(env, 0);
            let mut prover =
                Rc::new(project.try_prover_at_scope(&node, node.entry_scope(), None, false)?);
            loop {
                if prover.proof_scope() != node.entry_scope() {
                    prover = Rc::new(project.try_prover_at_scope(
                        &node,
                        node.entry_scope(),
                        None,
                        false,
                    )?);
                }
                let keep_going = match self.reuse_verified_block(&node, &mut context) {
                    Some(keep_going) => keep_going,
                    None => {
                        let guided = if context.hints_enabled && node.node().num_goals() > 0 {
                            self.guided_at_scope(&node, node.entry_scope(), false, &context)?
                        } else {
                            None
                        };
                        self.verify_build_node(
                            Rc::clone(&prover),
                            guided.map(Rc::new),
                            &mut node,
                            &mut context,
                        )?
                    }
                };
                if !keep_going {
                    break;
                }
                if !node.has_next() {
                    break;
                }
                if let Some(fact) = node.get_fact() {
                    Rc::make_mut(&mut prover).ingest_fact(fact)?;
                }
                node.next();
            }
        }

        self.builder.module_proving_complete(target);
        if let Some(entries) = certificates {
            self.builder.unused_certs += entries.candidates.unused();
            self.builder.finish_certificates(target, entries.output);
        }
        Ok(())
    }
}
