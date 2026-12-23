//! Search jobs and clause inspection for one workspace.
use super::*;

/// One editor proof search. Polls of the same saved goal reuse its original
/// request ID, even if the cursor moves within that goal.
pub(super) struct SearchJob {
    project: ProjectManager,
    url: Url,
    version: i32,

    // Release the processor between bounded searches for clause inspection.
    processor: RwLock<Processor>,

    // The module that we're searching for a proof in
    module_ref: ModuleRef,

    // The line in the document the user selected to kick off this task.
    selected_line: u32,

    // The path to the goal
    path: Vec<usize>,

    // A displayable name for the goal
    goal_name: String,

    // The range of the goal in the document
    goal_range: Range,

    // The worker publishes a new status after each bounded search.
    // It can indicate either partial progress or completion.
    status: RwLock<SearchStatus>,

    // Cancel only this request when a subsequent search replaces it.
    superseded: CancellationToken,

    // Zero-based line where we would insert a proof for this goal
    proof_insertion_line: u32,

    // Whether we need to also insert a block, if we do insert a proof.
    insert_block: bool,

    // The first request owns the ID for all polls of this goal.
    id: i32,
}

impl SearchJob {
    // Snapshot the published status without waiting for the processor.
    async fn response(&self) -> SearchResponse {
        let status = self.status.read().await.clone();
        SearchResponse {
            uri: self.url.clone(),
            version: self.version,
            failure: None,
            loading: false,
            goal_name: Some(self.goal_name.clone()),
            goal_range: Some(self.goal_range.clone()),
            status,
            proof_insertion_line: self.proof_insertion_line,
            insert_block: self.insert_block,
            id: self.id,
        }
    }

    // Runs the search job.
    async fn run(&self) {
        // This holds a read lock on the project the whole time.
        // It seems like we should be able to avoid this, but maybe it's just fine.
        let project = self.project.read().await;
        if self.superseded.is_cancelled() || project.build_stopped.is_cancelled() {
            return;
        }
        let env = match project.get_env_by_ref(&self.module_ref) {
            Some(env) => env,
            None => {
                log(&format!("no environment for {:?}", self.module_ref));
                return;
            }
        };

        let cursor = NodeCursor::from_path(env, &self.path);
        let bindings = cursor.bindings_for_codegen();
        log(&format!("running search job for {}", self.goal_name));

        loop {
            // Each iteration through the loop reacquires the write lock on the prover.
            // This lets other threads access the prover in between iterations.
            let mut prover = self.processor.write().await;
            let outcome = prover.search(ProverParams::PARTIAL);
            let status = match outcome {
                Outcome::Success => {
                    let proof = prover.get_condensed_proof().unwrap();
                    let steps = prover.to_proof_info(&proof, &project, &bindings);

                    let (code, error) = match proof.to_code(&bindings) {
                        Ok(code) => (Some(code), None),
                        Err(e) => (None, Some(e.to_string())),
                    };

                    SearchStatus::success(code, error, steps, proof.needs_simplification(), &prover)
                }

                Outcome::Inconsistent
                | Outcome::Exhausted
                | Outcome::Constrained
                | Outcome::Error(_) => SearchStatus::stopped_ref(&prover, &outcome),

                Outcome::Timeout => SearchStatus::pending(&prover),

                Outcome::Interrupted => {
                    // No point in providing a result for this task, since nobody is listening.
                    log(&format!("goal {} interrupted", self.goal_name));
                    return;
                }
            };

            // Update the status
            let mut locked_status = self.status.write().await;
            *locked_status = status;

            if outcome != Outcome::Timeout {
                // We're done
                log(&format!("search job for {} completed", self.goal_name));
                break;
            }
        }
    }
}

/// All access is serialized with the document lifecycle by the workspace.
#[derive(Default)]
pub(super) struct SearchManager {
    current: RwLock<Option<Arc<SearchJob>>>,
}

impl SearchManager {
    // Cancels any current search job.
    // Runs the new task, if it is not None.
    pub(super) async fn replace(&self, new_job: Option<Arc<SearchJob>>) {
        // Replace the locked singleton task
        {
            let mut locked_job = self.current.write().await;
            if let Some(old_job) = locked_job.as_ref() {
                // Cancel the old task
                old_job.superseded.cancel();
            }
            *locked_job = new_job.clone();
        }

        if let Some(new_job) = new_job {
            tokio::spawn(async move {
                new_job.run().await;
            });
        }
    }

    pub(super) async fn search(
        &self,
        workspace: &Workspace,
        params: SearchParams,
    ) -> jsonrpc::Result<SearchResponse> {
        match self.start_search(workspace, &params).await {
            Ok(response) => Ok(response),
            Err(message) => {
                log(&message);
                Ok(SearchResponse {
                    failure: Some(message),
                    ..SearchResponse::new(params)
                })
            }
        }
    }

    async fn start_search(
        &self,
        workspace: &Workspace,
        params: &SearchParams,
    ) -> Result<SearchResponse, String> {
        if params.uri.scheme() != "file" {
            return Err("save the document to a file before searching for a proof".into());
        }
        let doc = workspace
            .documents
            .get(&params.uri)
            .map(|doc| Arc::clone(doc.value()))
            .ok_or("no text available")?;
        let doc = doc.read().await;
        if params.version != doc.live_version() {
            return Err("requested document version is not current".into());
        }
        if params.version != doc.saved_version() {
            return Ok(SearchResponse {
                loading: true,
                ..SearchResponse::new(params.clone())
            });
        }
        let version = doc.saved_version();
        drop(doc);

        // Check if this request matches our current task, based on the selected line.
        // This is less general than checking the full path, but we don't have the
        // full path until we acquire a lock on the project.
        if let Some(current_job) = self.current.read().await.as_ref() {
            if current_job.url == params.uri
                && current_job.version == params.version
                && current_job.selected_line == params.selected_line
            {
                return Ok(current_job.response().await);
            }
        }

        let project = workspace.project.read().await;
        let path = params
            .uri
            .to_file_path()
            .map_err(|_| "no path available in SearchJob::run")?;
        match project.get_version(&path) {
            Some(project_version) => {
                if params.version < project_version {
                    let message = format!(
                        "user requested version {} but the project has version {}",
                        params.version, project_version
                    );
                    return Err(message);
                }
                if params.version > project_version {
                    // The requested version is not loaded yet.
                    return Ok(SearchResponse {
                        loading: true,
                        ..SearchResponse::new(params.clone())
                    });
                }
            }
            None => {
                return Err(format!("the project has not opened {}", path.display()));
            }
        }
        let module_ref = project
            .module_ref_from_path(&path)
            .map_err(|e| format!("module_ref_from_path failed: {:?}", e))?;
        let Module::Ok(env) = project.get_module_by_ref(&module_ref) else {
            return Err(format!("could not load module from {:?}", module_ref));
        };

        let path = env.path_for_line(params.selected_line)?;

        // Check if this request matches our current task, based on the full path of the goal.
        // This is slower (because we had to acquire the project lock first)
        // but catches more situations than just checking the selected line.
        if let Some(current_job) = self.current.read().await.as_ref() {
            if current_job.url == params.uri
                && current_job.version == params.version
                && current_job.path == path
            {
                return Ok(current_job.response().await);
            }
        }
        let cursor = NodeCursor::from_path(env, &path);
        let goal_context = cursor.goal()?;
        let superseded = CancellationToken::new();
        let prover = project
            .try_prover_for_node(&cursor, false)?
            .with_goal(&goal_context)?
            .with_token(superseded.clone());
        let status = SearchStatus::pending(&prover);

        // Create a new search job
        let new_job = Arc::new(SearchJob {
            project: workspace.project.clone(),
            url: params.uri.clone(),
            version,
            processor: RwLock::new(prover),
            module_ref,
            selected_line: params.selected_line,
            path,
            goal_name: goal_context.name.clone(),
            goal_range: goal_context.range(),
            status: RwLock::new(status),
            superseded,
            proof_insertion_line: goal_context.proof_insertion_line,
            insert_block: goal_context.insert_block,
            id: params.id,
        });

        // A minimal response before any data has been collected
        let mut response = new_job.response().await;
        response.loading = true;

        self.replace(Some(new_job)).await;

        Ok(response)
    }

    fn info_fail(&self, params: InfoParams, message: &str) -> jsonrpc::Result<InfoResponse> {
        log(message);
        Ok(InfoResponse {
            search_id: params.search_id,
            failure: Some(message.to_string()),
            result: None,
        })
    }

    pub(super) async fn info(
        &self,
        workspace: &Workspace,
        params: InfoParams,
    ) -> jsonrpc::Result<InfoResponse> {
        let locked_job = self.current.read().await;

        let task = match locked_job.as_ref() {
            Some(task) => task,
            None => return self.info_fail(params, "no search task available"),
        };
        if task.id != params.search_id {
            let failure = format!(
                "info request has search id {}, task has id {}",
                params.search_id, task.id
            );
            return self.info_fail(params, &failure);
        }
        let project = workspace.project.read().await;
        let prover = task.processor.read().await;
        let env = match project.get_env_by_ref(&task.module_ref) {
            Some(env) => env,
            None => {
                return self.info_fail(params, "no environment available");
            }
        };
        let result = prover.info_result(params.clause_id, &project, &env.bindings);
        let failure = match result {
            Some(_) => None,
            None => Some(format!("no info available for clause {}", params.clause_id)),
        };
        Ok(InfoResponse {
            search_id: params.search_id,
            failure,
            result,
        })
    }
}
