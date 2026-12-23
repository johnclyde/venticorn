// Modified for Venticorn.
// Builder methods live beside the project so the module graph and cache stay private.
use super::*;

impl Builder<'_> {
    // A short hinted attempt never mutates the full prover. Only bounded search
    // misses retry; errors, cancellation, inconsistency and unusable successes
    // remain terminal and are reported by the normal proof-acceptance path.
    pub(super) fn search_goal(
        &mut self,
        mut prover: Prover,
        guided: Option<Prover>,
        project: &Project,
    ) -> Option<GoalSearch> {
        let mut fallback = false;
        if !prover.has_immediate_outcome() {
            if let Some(mut guided) = guided {
                if self.stop_if_requested(&project.build_stopped) {
                    return None;
                }
                self.hinted_searches += 1;
                let start = std::time::Instant::now();
                let outcome = guided.search_for_contradiction(500, 0.1, false);
                let elapsed = start.elapsed();
                if self.stop_if_requested(&project.build_stopped) {
                    self.search_attempt_finished(&guided, elapsed);
                    return None;
                }
                if matches!(
                    outcome,
                    Outcome::Exhausted | Outcome::Constrained | Outcome::Timeout
                ) {
                    self.search_attempt_finished(&guided, elapsed);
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
        if self.stop_if_requested(&project.build_stopped) {
            return None;
        }
        if fallback {
            self.hint_fallbacks += 1;
        }
        let start = std::time::Instant::now();
        let outcome = prover.verification_search();
        let elapsed = start.elapsed();
        if self.stop_if_requested(&project.build_stopped) {
            self.search_attempt_finished(&prover, elapsed);
            return None;
        }
        Some(GoalSearch {
            prover,
            outcome,
            elapsed,
            hinted: false,
        })
    }

    pub(super) fn require_certificate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
        project: &Project,
    ) {
        if !self.replay_certificate(node, goal, proofs, project) {
            self.log_goal_error(goal.error("no valid saved certificate"));
        }
    }

    // A miss may fall back to search only in generation mode.
    // Returns true when the goal was handled or verification was interrupted.
    fn replay_certificate(
        &mut self,
        node: &NodeCursor,
        goal: &Goal,
        proofs: &mut ModuleCertificates,
        project: &Project,
    ) -> bool {
        let Some(candidates) = &mut proofs.candidates else {
            return false;
        };
        let checked = if project.verify {
            match candidates.check_next(&goal.name, |cert| {
                crate::checker::Checker::check_cert(project, node, cert)
            }) {
                Ok(cert) => cert,
                Err(error) => {
                    self.log_goal_error(
                        goal.error(&format!("saved certificate failed to verify: {error}")),
                    );
                    return true;
                }
            }
        } else {
            candidates.take_matching(&goal.name, |cert| {
                !project
                    .build_stopped
                    .load(std::sync::atomic::Ordering::Relaxed)
                    && crate::checker::Checker::check_cert(project, node, cert).is_ok()
            })
        };
        if self.stop_if_requested(&project.build_stopped) {
            return true;
        }
        let Some(cert) = checked else { return false };
        self.log_certificate(&cert);
        proofs.output.certs.push(cert);
        self.certificate_finished(goal);
        true
    }

    pub(super) fn prove(
        &mut self,
        mut prover: Prover,
        mut guided: Option<Prover>,
        node: &NodeCursor,
        goal_context: Goal,
        context: &mut ModuleVerification,
        project: &Project,
    ) -> bool {
        let target = context.target;
        if let Some(proofs) = context.certificates.as_mut() {
            if self.replay_certificate(node, &goal_context, proofs, project) {
                return !self.status.is_error();
            }
        }
        debug_assert!(!project.verify);
        prover.set_goal(&goal_context);
        if let Some(guided) = &mut guided {
            guided.set_goal(&goal_context);
        }
        let previous_fallbacks = self.hint_fallbacks;
        let Some(search) = self.search_goal(prover, guided, project) else {
            return false;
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
                        self.log_goal_error(
                            goal_context.error(&format!("error generating code: {error}")),
                        );
                        return false;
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
        !self.status.is_error()
    }
}
