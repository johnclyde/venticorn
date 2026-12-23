// Modified for Venticorn.
// Builder methods live beside the project so the module graph and cache stay private.
use super::*;
use crate::builder::BuildError;

/// Bind one build to its project without extending the lifetime of the handler.
pub(crate) struct ProjectBuild<'p, 'b, 'a> {
    project: &'p Project,
    builder: &'b mut Builder<'a>,
}

impl ProjectBuild<'_, '_, '_> {
    pub(crate) fn run(self) {
        self.builder.build(self.project);
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn bind<'p, 'b>(&'b mut self, project: &'p Project) -> ProjectBuild<'p, 'b, 'a> {
        ProjectBuild {
            project,
            builder: self,
        }
    }

    /// Verify the selected goal or all targets, recording status and evidence on this builder.
    pub fn build(&mut self, project: &Project) {
        if (project.verify && !project.use_certs) || (project.use_certs && self.dataset.is_some()) {
            self.log_global("certificate verification cannot collect training data".into());
            self.status = BuildStatus::Error;
            self.finish_build(false);
            return;
        }
        if let Some((module, line)) = self.single_goal.clone() {
            if let Err(error) = self.build_selected_goal(&module, line, project) {
                self.log_global(error);
                self.status = BuildStatus::Error;
            }
            self.finish_build(true);
            return;
        }
        // Build in alphabetical order by module name for consistency.
        let mut targets = project.targets.iter().collect::<Vec<_>>();
        targets.sort();

        self.log_global(format!(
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
            let module = project.get_module_by_ref(target);
            match module {
                Module::Ok(env) => {
                    self.module_loaded(&env);
                    envs.push((target, env));
                }
                Module::Error(e) => {
                    if e.secondary {
                        if self.log_secondary_errors {
                            self.log_global(format!("import error: {}", e));
                        }
                        self.status = BuildStatus::Error;
                    } else {
                        self.log_loading_error(target, e);
                    }
                }
                Module::None => {
                    // Targets are supposed to be loaded already.
                    self.log_global(format!("error: module {} is not loaded", target));
                    self.status = BuildStatus::Error;
                }
                Module::Loading => {
                    // Happens if there's a circular import. A more localized error should
                    // show up elsewhere, so let's just log.
                    self.log_global(format!("error: module {} stuck in loading", target));
                    self.status = BuildStatus::Error;
                }
            }
        }

        if self.status.is_error() {
            self.finish_build(false);
            return;
        }

        if project.use_certs {
            self.start_certificates();
        } else {
            project.seed_persistent_advice(self);
        }
        self.loading_phase_complete();

        // The second pass is the "proving phase".
        for (target, env) in envs {
            if let Err(error) = self.verify_target(target, env, project) {
                self.log_build_error(error);
                self.module_proving_complete(target);
            }
            if self.status.is_error() {
                self.finish_build(false);
                return;
            }
        }
        self.finish_build(
            !project
                .build_stopped
                .load(std::sync::atomic::Ordering::Relaxed)
                && self.goals_done == self.goals_total,
        );
        if project.use_certs {
            project.persist_certificates(self);
        } else if project.cache_policy != CachePolicy::Disabled {
            if let Some(completed) = self.cache() {
                project
                    .module_caches
                    .lock()
                    .unwrap()
                    .merge_completed(completed);
                if self.status.is_good() && self.dataset.is_none() {
                    project.persist_completed(completed);
                }
            }
        }
    }

    /// Resolve the selected source line on this build. Earlier and later goals
    /// are not visited, so the result cannot stand in for a completed module.
    fn build_selected_goal(
        &mut self,
        target: &ModuleRef,
        line: u32,
        project: &Project,
    ) -> Result<(), String> {
        let env = project
            .get_env_by_ref(target)
            .ok_or_else(|| format!("cannot load {target}"))?;
        let path = env.path_for_line(line).map_err(|error| {
            format!("no proposition for line {} in {target}: {error}", line + 1)
        })?;
        let node = NodeCursor::from_path(env, &path);
        let mut goal = node.goal()?;
        goal.cache_modules = Some(project.cache_modules.clone());
        self.goals_total = 1;
        self.loading_phase_complete();
        if self.stop_if_requested(&project.build_stopped) {
            return Ok(());
        }
        let mut certificates = project.use_certs.then(|| ModuleCertificates {
            candidates: project.certificate_worklist(target),
            output: CertificateStore::default(),
        });
        if project.verify {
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
            self.module_proving_started(target);
            if let Err(error) = self.require_certificate(
                &node,
                &goal,
                certificates
                    .as_mut()
                    .expect("certificate mode checked at build start"),
                project,
            ) {
                self.log_build_error(error);
            }
            self.module_proving_complete(target);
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
        let prover = if !project.use_certs
            && !project.check_hashes
            && project.cache_policy != CachePolicy::Disabled
        {
            project.filtered_prover_for_node(target,&node)?.ok_or_else(||format!("no usable cached premises for {target} at line {}. Run verification with --cache first.",line+1))?
        } else {
            project.try_prover_for_node(&node, false)?
        };
        self.module_proving_started(target);
        if self.verbose {
            self.log_global(format!("proving {} ...", goal.name));
        }
        if let Err(error) = self.prove(prover, None, &node, goal, &mut context, project) {
            self.log_build_error(error);
        }
        self.module_proving_complete(target);
        Ok(())
    }

    // A short hinted attempt never mutates the full prover. Only bounded search
    // misses retry; errors, cancellation, inconsistency and unusable successes
    // remain terminal and are reported by the normal proof-acceptance path.
    pub(super) fn search_goal(
        &mut self,
        mut prover: Prover,
        guided: Option<Prover>,
        goal: &Goal,
        project: &Project,
    ) -> Result<Option<GoalSearch>, BuildError> {
        // Check both setups before choosing a subset or accepting an immediate result.
        if let Some(message) = prover
            .error()
            .or_else(|| guided.as_ref().and_then(Prover::error))
        {
            return Err(BuildError::goal(goal, message));
        }
        let mut fallback = false;
        if !prover.has_immediate_outcome() {
            if let Some(mut guided) = guided {
                if self.stop_if_requested(&project.build_stopped) {
                    return Ok(None);
                }
                self.hinted_searches += 1;
                let start = std::time::Instant::now();
                let outcome = guided.search_for_contradiction(500, 0.1, false);
                let elapsed = start.elapsed();
                if self.stop_if_requested(&project.build_stopped) {
                    self.search_attempt_finished(&guided, elapsed);
                    return Ok(None);
                }
                if matches!(
                    outcome,
                    Outcome::Exhausted | Outcome::Constrained | Outcome::Timeout
                ) {
                    self.search_attempt_finished(&guided, elapsed);
                    fallback = true;
                } else {
                    return Ok(Some(GoalSearch {
                        prover: guided,
                        outcome,
                        elapsed,
                        hinted: true,
                    }));
                }
            }
        }
        if self.stop_if_requested(&project.build_stopped) {
            return Ok(None);
        }
        if fallback {
            self.hint_fallbacks += 1;
        }
        let start = std::time::Instant::now();
        let outcome = prover.verification_search();
        let elapsed = start.elapsed();
        if self.stop_if_requested(&project.build_stopped) {
            self.search_attempt_finished(&prover, elapsed);
            return Ok(None);
        }
        Ok(Some(GoalSearch {
            prover,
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
        project: &Project,
    ) -> Result<(), BuildError> {
        if !self.replay_certificate(node, goal, proofs, project)? {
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
        project: &Project,
    ) -> Result<bool, BuildError> {
        let Some(candidates) = &mut proofs.candidates else {
            return Ok(false);
        };
        let checked = if project.verify {
            candidates
                .check_next(&goal.name, |cert| {
                    crate::checker::Checker::check_cert(project, node, cert)
                })
                .map_err(|error| {
                    BuildError::goal(goal, format!("saved certificate failed to verify: {error}"))
                })?
        } else {
            candidates.take_matching(&goal.name, |cert| {
                !project
                    .build_stopped
                    .load(std::sync::atomic::Ordering::Relaxed)
                    && crate::checker::Checker::check_cert(project, node, cert).is_ok()
            })
        };
        if self.stop_if_requested(&project.build_stopped) {
            return Ok(true);
        }
        let Some(cert) = checked else {
            return Ok(false);
        };
        self.log_certificate(&cert);
        proofs.output.certs.push(cert);
        self.certificate_finished(goal);
        Ok(true)
    }

    fn prove(
        &mut self,
        mut prover: Prover,
        mut guided: Option<Prover>,
        node: &NodeCursor,
        goal_context: Goal,
        context: &mut ModuleVerification,
        project: &Project,
    ) -> Result<bool, BuildError> {
        let target = context.target;
        if let Some(proofs) = context.certificates.as_mut() {
            if self.replay_certificate(node, &goal_context, proofs, project)? {
                return Ok(!self.status.is_error());
            }
        }
        debug_assert!(!project.verify);
        prover.install_goal(&goal_context)?;
        if let Some(guided) = &mut guided {
            guided.install_goal(&goal_context)?;
        }
        let previous_fallbacks = self.hint_fallbacks;
        let Some(search) = self.search_goal(prover, guided, &goal_context, project)? else {
            return Ok(false);
        };
        if self.hint_fallbacks != previous_fallbacks {
            // A retry is not evidence that either attempt proved the goal.
            // This belongs in the log, never in the editor's diagnostic list.
            self.log_global(format!(
                "{}, line {}: filtered search required full search",
                project.display_path(target),
                goal_context.first_line + 1
            ));
        }
        if self.verbose && matches!(search.outcome, Outcome::Exhausted) {
            self.log_global("search exhausted".into());
        }
        let accepted = if let Some(proofs) = context.certificates.as_mut() {
            let output = &mut proofs.output;
            self.finish_search_with(
                &search.prover,
                &goal_context,
                search.outcome,
                search.elapsed,
                Some(&mut |prover| {
                    output
                        .certs
                        .push(prover.checked_certificate(project, node)?);
                    Ok(())
                }),
            )
        } else {
            self.finish_search(
                &search.prover,
                &goal_context,
                search.outcome,
                search.elapsed,
            )
        };
        if accepted && self.verbose && !project.use_certs {
            if let Some(proof) = search.prover.get_proof() {
                match proof.to_code(&node.bindings_for_codegen()) {
                    Ok(code) => {
                        self.log_global(format!("Success!\n\ngenerated code:\n{}", code.join("\n")))
                    }
                    Err(error) => {
                        return Err(BuildError::goal(
                            &goal_context,
                            format!("error generating code: {error}"),
                        ))
                    }
                }
                match search.prover.check_concrete(project, node) {
                    Ok(lines) => {
                        self.log_global(format!("checked refutation:\n{}", lines.join("\n")))
                    }
                    Err(error) => self.log_global(format!("independent replay failed: {error}")),
                }
            }
        }
        if accepted && self.verbose {
            if let Some(cert) = context
                .certificates
                .as_ref()
                .and_then(|proofs| proofs.output.certs.last())
            {
                self.log_certificate(cert);
            }
        }
        if accepted && search.hinted {
            self.hinted_successes += 1;
        }
        if context.hints_enabled {
            let theorem_name = node.top_block_name();
            let theorem: &str = &theorem_name;
            let mut premises = if accepted {
                project.collect_theorem_premises(&search.prover)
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
            self.record_theorem_premises(theorem, premises);
        }
        Ok(!self.status.is_error())
    }
    // Skip prover construction only if every current obligation in the block
    // matches completed typed evidence, including its complete enclosing scope.
    fn reuse_verified_block(
        &mut self,
        node: &NodeCursor,
        context: &mut ModuleVerification,
        project: &Project,
    ) -> Option<bool> {
        if self.stop_if_requested(&project.build_stopped) {
            return Some(false);
        }
        if !context.reuse_enabled {
            return None;
        }
        let hash = context.hash?;
        let end = context.goal_index + node.node().num_goals();
        let goals = &context.goals[context.goal_index..end];
        if !goals.iter().enumerate().all(|(offset, goal)| {
            self.previous_cache().matches_prefix(
                context.target,
                hash,
                goal,
                context.goal_index + offset,
            )
        }) {
            return None;
        }
        if !goals.is_empty() {
            project.retain_theorem_premises(context.target, Some(&node.top_block_name()), self);
        }
        for goal in goals {
            if self.stop_if_requested(&project.build_stopped) {
                return Some(false);
            }
            self.cached_goal_finished(goal);
            context.goal_index += 1;
        }
        Some(true)
    }

    // Children are checked before their containing goal. Only earlier siblings
    // enter the prover, so neither future declarations nor the goal itself leak in.
    fn verify_build_node(
        &mut self,
        prover: &Prover,
        guided: Option<&Prover>,
        node: &mut NodeCursor,
        context: &mut ModuleVerification,
        project: &Project,
    ) -> Result<bool, BuildError> {
        if self.stop_if_requested(&project.build_stopped) {
            return Ok(false);
        }
        if !node.requires_verification() {
            return Ok(true);
        }
        let changed = prover.proof_scope() != node.entry_scope();
        let mut prover = if changed {
            project.try_prover_at_scope(node, node.entry_scope(), None, false, false)?
        } else {
            prover.clone()
        };
        let mut guided = if changed {
            project.guided_at_scope(node, node.entry_scope(), false, context, self)?
        } else {
            guided.cloned()
        };
        if node.num_children() > 0 {
            node.descend(0);
            loop {
                if !self.verify_build_node(&prover, guided.as_ref(), node, context, project)? {
                    return Ok(false);
                }
                if let Some(fact) = node.get_fact() {
                    if let Some(guided) = &mut guided {
                        guided.ingest_fact(fact.clone())?;
                    }
                    prover.ingest_fact(fact)?;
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
            if self.stop_if_requested(&project.build_stopped) {
                return Ok(false);
            }
            let goal = project.cache_goal_context(&node);
            let reused = context.reuse_enabled
                && context.hash.is_some_and(|hash| {
                    self.previous_cache().matches_prefix(
                        context.target,
                        hash,
                        &goal,
                        context.goal_index,
                    )
                });
            context.goal_index += 1;
            if reused {
                let theorem = context.hints_enabled.then(|| node.top_block_name());
                project.retain_theorem_premises(context.target, theorem.as_deref(), self);
                self.cached_goal_finished(&goal);
            } else {
                if prover.proof_scope() != &goal.proof_scope {
                    prover =
                        project.try_prover_at_scope(node, &goal.proof_scope, None, true, false)?;
                    guided =
                        project.guided_at_scope(node, &goal.proof_scope, true, context, self)?;
                }
                if !self.prove(prover, guided, node, goal, context, project)? {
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
        project: &Project,
    ) -> Result<(), BuildError> {
        let dependencies = env
            .proof_dependencies()
            .into_iter()
            .map(|id| project.modules[id.index()].descriptor.clone())
            .collect();
        let goals = env
            .iter_goals()
            .map(|node| project.cache_goal_context(&node))
            .collect::<Vec<_>>();
        let hash = project.get_module_hash(env.module_id);
        self.module_proving_started_with_metadata(
            target,
            dependencies,
            hash.cloned(),
            Some(goals.len()),
        );
        let mut certificates = project.use_certs.then(|| ModuleCertificates {
            candidates: project.certificate_worklist(target),
            output: CertificateStore::default(),
        });
        let reuse_requested = !project.use_certs
            && project.check_hashes
            && project.cache_policy != CachePolicy::Disabled
            && self.dataset.is_none();
        let dependencies_verified = reuse_requested
            && project
                .all_proof_dependencies(env.module_id)
                .into_iter()
                .all(|id| {
                    let Some(dependency) = project.get_env_by_id(id) else {
                        return false;
                    };
                    self.previous_cache().matches(
                        &project.modules[id.index()].descriptor,
                        project.get_module_hash(id),
                        &dependency
                            .iter_goals()
                            .map(|node| project.cache_goal_context(&node))
                            .collect::<Vec<_>>(),
                    )
                });
        let reuse_enabled = dependencies_verified;
        if self.stop_if_requested(&project.build_stopped) {
            self.module_proving_complete(target);
            return Ok(());
        }
        // Declaration ranges come from this parse, independently of proof reuse.
        if self.include_declarations {
            for node in &env.nodes {
                if node.is_structural() {
                    self.log_verified(node.first_line(), node.last_line());
                    if self.stop_if_requested(&project.build_stopped) {
                        self.module_proving_complete(target);
                        return Ok(());
                    }
                }
            }
        }
        if project.verify {
            // In read-only mode the checker reconstructs all facts from the
            // selected cursor. Never prepare a search graph or a hint fallback.
            let proofs = certificates
                .as_mut()
                .expect("certificate mode checked at build start");
            for (node, goal) in env.iter_goals().zip(&goals) {
                if self.stop_if_requested(&project.build_stopped) {
                    break;
                }
                self.require_certificate(&node, goal, proofs, project)?;
                if self.status.is_error() {
                    break;
                }
            }
        } else if reuse_enabled && self.previous_cache().matches(target, hash, &goals) {
            // Retain one complete hint per theorem, not one clone per nested goal.
            for node in &env.nodes {
                if node.num_goals() > 0 {
                    project.retain_theorem_premises(target, Some(&node.block_name()), self);
                }
            }
            for goal in &goals {
                if self.stop_if_requested(&project.build_stopped) {
                    break;
                }
                self.cached_goal_finished(goal);
            }
        } else if !env.nodes.is_empty() {
            let mut context = ModuleVerification {
                target,
                hash,
                reuse_enabled,
                hints_enabled: !project.use_certs
                    && project.cache_policy != CachePolicy::Disabled
                    && self.dataset.is_none(),
                goal_index: 0,
                goals: &goals,
                certificates: &mut certificates,
            };
            let mut node = NodeCursor::new(env, 0);
            let mut prover =
                project.try_prover_at_scope(&node, node.entry_scope(), None, false, false)?;
            loop {
                if prover.proof_scope() != node.entry_scope() {
                    prover = project.try_prover_at_scope(
                        &node,
                        node.entry_scope(),
                        None,
                        false,
                        false,
                    )?;
                }
                let keep_going = match self.reuse_verified_block(&node, &mut context, project) {
                    Some(keep_going) => keep_going,
                    None => {
                        let guided = if context.hints_enabled && node.node().num_goals() > 0 {
                            match Project::cached_premises(self, target, &node) {
                                Some(premises) => {
                                    project.make_guided_prover(env, &node, premises)?
                                }
                                None => None,
                            }
                        } else {
                            None
                        };
                        self.verify_build_node(
                            &prover,
                            guided.as_ref(),
                            &mut node,
                            &mut context,
                            project,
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
                    prover.ingest_fact(fact)?;
                }
                node.next();
            }
        }

        self.module_proving_complete(target);
        if let Some(entries) = certificates {
            if let Some(pending) = entries.candidates {
                self.unused_certs += pending.unused();
            }
            self.finish_certificates(target, entries.output);
        }
        Ok(())
    }
}
