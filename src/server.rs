// Modified for Venticorn.
// The Venticorn language server, normally started by the editor extension.
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;
use tokio_util::sync::CancellationToken;

use crate::block::NodeCursor;
use crate::build_info::BuildInfo;
use crate::interfaces::{
    InfoParams, InfoResponse, ProgressParams, ProgressResponse, SearchParams, SearchResponse,
    SearchStatus, SelectionParams, SelectionResponse,
};
pub mod live_document;
use self::live_document::LiveDocument;
use crate::module::{Module, ModuleRef};
use crate::persistent_cache::CachePolicy;
use crate::processor::Processor;
use crate::project::Project;
use crate::prover::Outcome;
use crate::token::Token;
use chrono;
use clap::Parser;
use dashmap::DashMap;
use tokio::sync::{mpsc, Mutex, RwLock};
use tower_lsp::jsonrpc;
use tower_lsp::lsp_types::*;
use tower_lsp::{Client, LanguageServer, LspService, Server};

#[derive(Clone, Parser)]
#[command(about = "Venticorn language server")]
pub struct ServerArgs {
    /// Workspace directory used for local library discovery.
    #[arg(long)]
    pub workspace_root: Option<PathBuf>,

    /// Installed extension directory containing the bundled acornlib library.
    #[arg(long)]
    pub extension_root: Option<PathBuf>,
}

// Keep selection independent of the server process working directory.
fn select_library(
    args: &ServerArgs,
    workspace_uri: Option<&Url>,
) -> jsonrpc::Result<(PathBuf, CachePolicy)> {
    if let Some(root) = Project::library_override()
        .map_err(|error| jsonrpc::Error::invalid_params(error.to_string()))?
    {
        return Ok((root, CachePolicy::ReadWrite));
    }
    let workspace_root = match &args.workspace_root {
        Some(path) => Some(path.clone()),
        None => workspace_uri
            .map(|uri| {
                uri.to_file_path().map_err(|_| {
                    jsonrpc::Error::invalid_params(format!(
                        "workspace root is not a local file URI: {}",
                        uri
                    ))
                })
            })
            .transpose()?,
    };
    if let Some(path) = &workspace_root {
        if let Some(root) = Project::find_local_library(path)
            .map_err(|error| jsonrpc::Error::invalid_params(error.to_string()))?
        {
            return Ok((root, CachePolicy::ReadWrite));
        }
    }
    if let Some(extension_root) = &args.extension_root {
        if !extension_root.is_dir() {
            return Err(jsonrpc::Error::invalid_params(format!(
                "extension root is not a directory: {}",
                extension_root.display()
            )));
        }
        let bundled = extension_root.join("acornlib");
        if !bundled.is_dir() {
            return Err(jsonrpc::Error::invalid_params(format!(
                "bundled library is not a directory: {}",
                bundled.display()
            )));
        }
        let root = Project::find_local_library(&bundled)
            .map_err(|error| jsonrpc::Error::invalid_params(error.to_string()))?
            .ok_or_else(|| {
                jsonrpc::Error::invalid_params(format!(
                    "cannot locate bundled library at {}",
                    bundled.display()
                ))
            })?;
        return Ok((root, CachePolicy::ReadOnly));
    }
    Err(jsonrpc::Error::invalid_params(match workspace_root {
        Some(path) => format!(
            "no library found from {}; set VENTICORN_LIBRARY to its directory",
            path.display()
        ),
        None => "open a workspace folder or set VENTICORN_LIBRARY to its directory".to_string(),
    }))
}

// Messages appear in the "Venticorn Language Server" output channel.
fn log(message: &str) {
    let timestamp = chrono::Local::now().format("%H:%M:%S%.3f");
    let stamped = format!("[{}] {}", timestamp, message);
    eprintln!("{}", stamped);
}

fn log_with_doc(url: &Url, version: i32, message: &str) {
    let filename = url
        .path_segments()
        .and_then(|parts| parts.last())
        .unwrap_or(url.as_str());
    log(&format!("{} v{}: {}", filename, version, message));
}

mod project_manager;
use project_manager::ProjectManager;
mod search_manager;
use search_manager::SearchManager;

/// The only client operation used by a running build.
#[tower_lsp::async_trait]
trait LspClient: Send + Sync {
    async fn publish_diagnostics(
        &self,
        url: Url,
        diagnostics: Vec<Diagnostic>,
        version: Option<i32>,
    );
}

#[tower_lsp::async_trait]
impl LspClient for Client {
    async fn publish_diagnostics(
        &self,
        url: Url,
        diagnostics: Vec<Diagnostic>,
        version: Option<i32>,
    ) {
        Client::publish_diagnostics(self, url, diagnostics, version).await;
    }
}

/// One initialized workspace for a selected library and its open documents.
struct Workspace {
    client: Arc<dyn LspClient>,

    // The project we're working on
    project: ProjectManager,

    // Publication state is guarded independently of document lifecycle work.
    build: Arc<RwLock<BuildInfo>>,

    // Each open URI has live text and a mapping back to the last saved version.
    documents: DashMap<Url, Arc<RwLock<LiveDocument>>>,

    // Serialize lifecycle transitions and request setup, never long-running proof work.
    lifecycle: Mutex<()>,

    // The current search job, if any
    searches: SearchManager,
}

impl Workspace {
    fn new(client: Arc<dyn LspClient>, project: Project) -> Workspace {
        Workspace {
            project: ProjectManager::new(project),
            client,
            build: Arc::new(RwLock::new(BuildInfo::default())),
            documents: DashMap::new(),
            lifecycle: Mutex::new(()),
            searches: SearchManager::default(),
        }
    }

    // Snapshot Arcs before awaiting document locks: never retain DashMap guards.
    async fn live_versions(&self) -> HashMap<Url, i32> {
        let documents: Vec<_> = self
            .documents
            .iter()
            .map(|entry| (entry.key().clone(), Arc::clone(entry.value())))
            .collect();
        let mut versions = HashMap::new();
        for (url, document) in documents {
            versions.insert(url, document.read().await.live_version());
        }
        versions
    }

    // Called while holding lifecycle, after the document change and before any
    // project wait. Publication holds only BuildInfo, never lifecycle/documents.
    async fn invalidate_build(&self) {
        let versions = self.live_versions().await;
        {
            let mut build = self.build.write().await;
            for update in build.invalidate(versions) {
                self.client
                    .publish_diagnostics(update.url, update.diagnostics, update.version)
                    .await;
            }
        }
        // Drop the publication guard before waiting for any project readers.
    }

    async fn spawn_build(&self) {
        let start_time = chrono::Local::now();
        let versions = self.live_versions().await;
        // Producer and consumer share exactly one immutable project snapshot.
        let project = Arc::new(self.project.read().await);
        let generation;
        {
            let mut build = self.build.write().await;
            for update in build.reset(project.open_urls(), versions) {
                self.client
                    .publish_diagnostics(update.url, update.diagnostics, update.version)
                    .await;
            }
            generation = build.generation();
            log(&format!("starting verification generation {}", generation));
        }
        let (tx, mut rx) = mpsc::unbounded_channel();
        let producer_project = project.clone();
        tokio::spawn(async move {
            tokio::task::block_in_place(move || {
                let mut builder =
                    crate::builder::Builder::for_project(&producer_project, move |event| {
                        // A superseded consumer may already have stopped listening.
                        let _ = tx.send(event);
                    });
                producer_project.build(&mut builder);
                let seconds =
                    (chrono::Local::now() - start_time).num_milliseconds() as f64 / 1000.0;
                log(&format!(
                    "verification generation {} {} after {:.2}s · {}",
                    generation,
                    builder.status.verb(),
                    seconds,
                    builder.metrics.summary(builder.status)
                ));
            });
        });
        let state = self.build.clone();
        let client = self.client.clone();
        tokio::spawn(async move {
            let mut build_id = None;
            while let Some(event) = rx.recv().await {
                let mut build = state.write().await;
                if !build.accepts(generation, event.build_id) {
                    break;
                }
                build_id = Some(event.build_id);
                if let Some(message) = event.formatted_log(&project) {
                    log(&message);
                }
                let url = project.url_from_module_ref(&event.module);
                if let Some(update) = build.handle_event(generation, url, &event) {
                    // Keep the guard through the send so a replacement cannot
                    // begin and then receive a notification from this build.
                    client
                        .publish_diagnostics(update.url, update.diagnostics, update.version)
                        .await;
                }
            }
            if let Some(build_id) = build_id {
                state.write().await.finish(generation, build_id);
            } else {
                state.write().await.finish_empty(generation);
            }
        });
    }

    // The caller holds the lifecycle lock so publication and search
    // invalidation always precede changing the project snapshot.
    async fn install_snapshot(&self, url: Url, path: PathBuf, text: String, version: i32) {
        self.invalidate_build().await;
        self.searches.cancel().await;
        log_with_doc(&url, version, "updating saved text");
        match self
            .project
            .mutate(|p| p.update_file(path, &text, version))
            .await
        {
            Ok(()) => {}
            Err(error) => log(&format!("update failed: {:?}", error)),
        }
        self.spawn_build().await;
    }

    async fn handle_selection_request(
        &self,
        params: SelectionParams,
    ) -> jsonrpc::Result<SelectionResponse> {
        let _lifecycle = self.lifecycle.lock().await;
        Ok(SearchManager::selection(self, params).await)
    }

    async fn handle_progress_request(
        &self,
        _params: ProgressParams,
    ) -> jsonrpc::Result<ProgressResponse> {
        let _lifecycle = self.lifecycle.lock().await;
        Ok(self.build.read().await.progress())
    }

    async fn handle_search_request(&self, params: SearchParams) -> jsonrpc::Result<SearchResponse> {
        let _lifecycle = self.lifecycle.lock().await;
        self.searches.search(self, params).await
    }

    async fn handle_info_request(&self, params: InfoParams) -> jsonrpc::Result<InfoResponse> {
        let _lifecycle = self.lifecycle.lock().await;
        self.searches.info(self, params).await
    }

    /// Save notifications include the complete text but no version. Match
    /// it to the latest live text before promoting that version for proofs.
    async fn did_save(&self, params: DidSaveTextDocumentParams) {
        let uri = params.text_document.uri;
        let text = match params.text {
            Some(text) => text,
            None => {
                log("no text available in did_save");
                return;
            }
        };
        let _lifecycle = self.lifecycle.lock().await;
        let Ok(path) = uri.to_file_path() else {
            log(&format!(
                "document update ignored for non-file URI: {}",
                uri
            ));
            return;
        };
        let Some(doc) = self
            .documents
            .get(&uri)
            .map(|entry| Arc::clone(entry.value()))
        else {
            log(&format!("save ignored for closed document: {}", uri));
            return;
        };
        let installed = self.project.read().await.get_version(&path);
        let version = {
            let mut doc = doc.write().await;
            if doc.text() != text {
                log(&format!(
                    "save ignored for {}: saved text does not match the current document",
                    uri
                ));
                return;
            }
            if doc.live_version() == doc.saved_version() && installed == Some(doc.saved_version()) {
                return;
            }
            match doc.save(&text) {
                Ok(version) => version,
                Err(error) => {
                    log(&format!("save ignored for {}: {}", uri, error));
                    return;
                }
            }
        };
        self.install_snapshot(uri, path, text, version).await;
    }

    /// Opening supplies both a version and its complete source snapshot.
    async fn did_open(&self, params: DidOpenTextDocumentParams) {
        let uri = params.text_document.uri;
        let text = params.text_document.text;
        let version = params.text_document.version;
        let _lifecycle = self.lifecycle.lock().await;
        let path = uri.to_file_path().ok();
        if path.is_none() && uri.scheme() != "untitled" {
            log(&format!(
                "document update ignored for non-file URI: {}",
                uri
            ));
            return;
        }
        if self.documents.contains_key(&uri) {
            log(&format!("duplicate open ignored for {}", uri));
            return;
        }
        self.documents.insert(
            uri.clone(),
            Arc::new(RwLock::new(LiveDocument::new(&text, version))),
        );
        // Untitled buffers have editor services but no proof identity.
        let Some(path) = path else {
            return;
        };
        if !self.project.read().await.builds_workspace() {
            self.install_snapshot(uri, path, text, version).await;
        }
    }

    /// Apply the ordered edits to the live buffer as one version. Retire
    /// stale diagnostics and searches immediately. Rebuild only on save.
    async fn did_change(&self, params: DidChangeTextDocumentParams) {
        let _lifecycle = self.lifecycle.lock().await;
        let url = params.text_document.uri;
        let doc = match self.documents.get(&url) {
            Some(doc) => Arc::clone(doc.value()),
            None => return,
        };
        let result = doc
            .write()
            .await
            .apply_changes(&params.content_changes, params.text_document.version);
        match result {
            Ok(()) if url.scheme() == "file" => {
                self.invalidate_build().await;
                self.searches.cancel().await;
                // Retire canceled readers before giving new searches a fresh stop token.
                self.project.mutate(|_| ()).await;
            }
            Ok(()) => {}
            Err(error) => log(&format!("change ignored for {}: {}", url, error)),
        }
    }

    async fn did_close(&self, params: DidCloseTextDocumentParams) {
        let _lifecycle = self.lifecycle.lock().await;
        let uri = params.text_document.uri;
        if self.documents.remove(&uri).is_none() {
            return;
        }
        let path = match uri.to_file_path() {
            Ok(path) => path,
            Err(_) => return,
        };
        self.invalidate_build().await;
        self.searches.cancel().await;
        match self.project.mutate(|p| p.close_file(path)).await {
            Ok(()) => {}
            Err(error) => log(&format!("close failed: {:?}", error)),
        }
        self.spawn_build().await;
    }

    async fn shutdown(&self) -> jsonrpc::Result<()> {
        log("shutdown");
        Ok(())
    }

    async fn hover(&self, params: HoverParams) -> jsonrpc::Result<Option<Hover>> {
        self.checked_reference(params.text_document_position_params, Project::hover)
            .await
    }

    async fn checked_reference<T>(
        &self,
        request: TextDocumentPositionParams,
        resolve: fn(&Project, &crate::environment::Environment, u32, u32) -> Option<T>,
    ) -> jsonrpc::Result<Option<T>> {
        let _lifecycle = self.lifecycle.lock().await;
        let uri = request.text_document.uri;
        let position = request.position;
        let Ok(path) = uri.to_file_path() else {
            return Ok(None);
        };
        let Some(document) = self.documents.get(&uri).map(|doc| doc.value().clone()) else {
            return Ok(None);
        };
        let version = {
            let document = document.read().await;
            // A changed import can invalidate names even on untouched lines.
            if document.live_version() != document.saved_version()
                || document.byte_offset(position).is_err()
            {
                return Ok(None);
            }
            document.saved_version()
        };
        let project = self.project.read().await;
        if !project.has_version(&path, version) {
            return Ok(None);
        }
        let Ok(module) = project.module_ref_from_path(&path) else {
            return Ok(None);
        };
        Ok(project
            .get_env_by_ref(&module)
            .and_then(|env| resolve(&project, env, position.line, position.character)))
    }

    async fn completion(
        &self,
        params: CompletionParams,
    ) -> jsonrpc::Result<Option<CompletionResponse>> {
        let _lifecycle = self.lifecycle.lock().await;
        let uri = params.text_document_position.text_document.uri;
        let position = params.text_document_position.position;
        let path = uri.to_file_path().ok();
        let document = match self.documents.get(&uri) {
            Some(document) => document.value().clone(),
            None => return Ok(None),
        };
        // Release the document guard before waiting on the project lock.
        let (prefix, env_line) = {
            let document = document.read().await;
            let prefix = match document.get_prefix(position.line, position.character) {
                Some(prefix) => prefix,
                None => return Ok(None),
            };
            let env_line = document.get_env_line(position.line).or_else(|| {
                // Imports need the target module, but do not require a local proof scope.
                (prefix.split_whitespace().next() == Some("from")).then_some(0)
            });
            (prefix, env_line)
        };
        let env_line = match env_line {
            Some(line) => line,
            None => return Ok(None),
        };
        let project = self.project.read().await;
        Ok(project
            .get_completions(path.as_deref(), env_line, &prefix)
            .map(|items| {
                CompletionResponse::List(CompletionList {
                    is_incomplete: false,
                    items,
                })
            }))
    }

    async fn semantic_tokens_full(
        &self,
        params: SemanticTokensParams,
    ) -> jsonrpc::Result<Option<SemanticTokensResult>> {
        let uri = params.text_document.uri;
        let _lifecycle = self.lifecycle.lock().await;
        let doc = match self.documents.get(&uri) {
            Some(doc) => Arc::clone(doc.value()),
            None => return Ok(None),
        };
        let doc = doc.read().await;
        log_with_doc(&uri, doc.saved_version(), "semantic_tokens_full");
        let tokens = Token::scan(doc.text());

        // Convert tokens to LSP semantic tokens
        let mut semantic_tokens: Vec<SemanticToken> = vec![];
        let mut prev_line = 0;
        let mut prev_start = 0;
        for token in tokens {
            let line = token.line_number as u32;
            // The scanner reports byte offsets; LSP positions count UTF-16 code units.
            let start = token.line[..token.start as usize].encode_utf16().count() as u32;
            let length = token.text().encode_utf16().count() as u32;
            let token_type = match token.lsp_type_u32() {
                Some(t) => t,
                None => continue,
            };
            let token_modifiers_bitset = 0;
            let delta_line = line - prev_line;
            let delta_start = if delta_line == 0 {
                start - prev_start
            } else {
                start
            };
            semantic_tokens.push(SemanticToken {
                delta_line,
                delta_start,
                length,
                token_type,
                token_modifiers_bitset,
            });
            prev_line = line;
            prev_start = start;
        }

        let result = SemanticTokensResult::Tokens(SemanticTokens {
            result_id: None,
            data: semantic_tokens,
        });
        Ok(Some(result))
    }
}

/// Protocol connection. Workspace selection waits for the initialize request.
struct VenticornLanguageServer {
    client: Client,
    args: ServerArgs,
    backend: tokio::sync::OnceCell<Workspace>,
}

impl VenticornLanguageServer {
    fn new(client: Client, args: ServerArgs) -> Self {
        Self {
            client,
            args,
            backend: tokio::sync::OnceCell::new(),
        }
    }

    fn initialized_backend(&self) -> jsonrpc::Result<&Workspace> {
        self.backend.get().ok_or_else(|| jsonrpc::Error {
            code: jsonrpc::ErrorCode::ServerError(-32002),
            message: "Server not initialized".into(),
            data: None,
        })
    }

    async fn handle_info_request(&self, params: InfoParams) -> jsonrpc::Result<InfoResponse> {
        self.initialized_backend()?
            .handle_info_request(params)
            .await
    }

    async fn handle_progress_request(
        &self,
        params: ProgressParams,
    ) -> jsonrpc::Result<ProgressResponse> {
        self.initialized_backend()?
            .handle_progress_request(params)
            .await
    }

    async fn handle_selection_request(
        &self,
        params: SelectionParams,
    ) -> jsonrpc::Result<SelectionResponse> {
        self.initialized_backend()?
            .handle_selection_request(params)
            .await
    }

    async fn handle_search_request(&self, params: SearchParams) -> jsonrpc::Result<SearchResponse> {
        self.initialized_backend()?
            .handle_search_request(params)
            .await
    }
}

#[tower_lsp::async_trait]
impl LanguageServer for VenticornLanguageServer {
    async fn initialize(&self, params: InitializeParams) -> jsonrpc::Result<InitializeResult> {
        let root_uri = params
            .workspace_folders
            .as_ref()
            .and_then(|folders| folders.first())
            .map(|folder| &folder.uri)
            .or(params.root_uri.as_ref());
        self.backend
            .get_or_try_init(|| async {
                let (src_dir, cache_policy) = select_library(&self.args, root_uri)?;
                log(&format!("using library at {}", src_dir.display()));
                let mut project = Project::with_source_directory(src_dir);
                project.configure(crate::project::ProjectConfig {
                    cache_policy,
                    ..Default::default()
                });
                Ok::<_, jsonrpc::Error>(Workspace::new(Arc::new(self.client.clone()), project))
            })
            .await?;
        if let Some(path) = &self.args.workspace_root {
            log(&format!(
                "initializing with workspace path {}",
                path.display()
            ));
        } else {
            match root_uri {
                Some(root) => log(&format!("initializing with root {}", root)),
                None => log("initializing with no root"),
            }
        }

        let sync_options = TextDocumentSyncCapability::Options(TextDocumentSyncOptions {
            open_close: Some(true),
            change: Some(TextDocumentSyncKind::INCREMENTAL),
            save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions {
                include_text: Some(true),
            })),
            ..TextDocumentSyncOptions::default()
        });

        let version = env!("CARGO_PKG_VERSION");
        log(&format!("Venticorn language server {version} initialized"));
        Ok(InitializeResult {
            server_info: Some(ServerInfo {
                name: "Venticorn".to_string(),
                version: Some(version.to_string()),
            }),
            capabilities: ServerCapabilities {
                text_document_sync: Some(sync_options),
                hover_provider: Some(HoverProviderCapability::Simple(true)),
                definition_provider: Some(OneOf::Left(true)),
                completion_provider: Some(CompletionOptions {
                    trigger_characters: Some(vec![".".to_string()]),
                    ..CompletionOptions::default()
                }),
                ..ServerCapabilities::default()
            },
        })
    }

    async fn did_save(&self, params: DidSaveTextDocumentParams) {
        if let Some(backend) = self.backend.get() {
            backend.did_save(params).await;
        }
    }

    async fn did_open(&self, params: DidOpenTextDocumentParams) {
        if let Some(backend) = self.backend.get() {
            backend.did_open(params).await;
        }
    }

    async fn did_change(&self, params: DidChangeTextDocumentParams) {
        if let Some(backend) = self.backend.get() {
            backend.did_change(params).await;
        }
    }

    async fn did_close(&self, params: DidCloseTextDocumentParams) {
        if let Some(backend) = self.backend.get() {
            backend.did_close(params).await;
        }
    }

    async fn shutdown(&self) -> jsonrpc::Result<()> {
        match self.backend.get() {
            Some(backend) => backend.shutdown().await,
            None => Ok(()),
        }
    }

    async fn hover(&self, params: HoverParams) -> jsonrpc::Result<Option<Hover>> {
        self.initialized_backend()?.hover(params).await
    }

    async fn goto_definition(
        &self,
        params: GotoDefinitionParams,
    ) -> jsonrpc::Result<Option<GotoDefinitionResponse>> {
        let site = self
            .initialized_backend()?
            .checked_reference(
                params.text_document_position_params,
                Project::definition_location,
            )
            .await?;
        Ok(site.map(GotoDefinitionResponse::Scalar))
    }

    async fn completion(
        &self,
        params: CompletionParams,
    ) -> jsonrpc::Result<Option<CompletionResponse>> {
        self.initialized_backend()?.completion(params).await
    }

    async fn semantic_tokens_full(
        &self,
        params: SemanticTokensParams,
    ) -> jsonrpc::Result<Option<SemanticTokensResult>> {
        match self.backend.get() {
            Some(backend) => backend.semantic_tokens_full(params).await,
            None => Ok(None),
        }
    }
}

/// Serve the language protocol on standard input and output until the client exits.
pub async fn run_server(args: ServerArgs) -> std::process::ExitCode {
    let stdin = tokio::io::stdin();
    let stdout = tokio::io::stdout();

    let (service, socket) =
        LspService::build(move |client| VenticornLanguageServer::new(client, args.clone()))
            .custom_method(
                "acorn/selection",
                VenticornLanguageServer::handle_selection_request,
            )
            .custom_method("acorn/info", VenticornLanguageServer::handle_info_request)
            .custom_method(
                "acorn/progress",
                VenticornLanguageServer::handle_progress_request,
            )
            .custom_method(
                "acorn/search",
                VenticornLanguageServer::handle_search_request,
            )
            .finish();

    Server::new(stdin, stdout, socket).serve(service).await;
    std::process::ExitCode::SUCCESS
}

#[cfg(test)]
mod tests;
