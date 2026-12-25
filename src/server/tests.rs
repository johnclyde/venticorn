use super::*;
use std::fs;

#[derive(Default)]
struct ClientLog {
    published: tokio::sync::Notify,
    events: Mutex<Vec<(Url, Vec<Diagnostic>, Option<i32>)>>,
}

#[tower_lsp::async_trait]
impl LspClient for ClientLog {
    async fn publish_diagnostics(
        &self,
        url: Url,
        diagnostics: Vec<Diagnostic>,
        version: Option<i32>,
    ) {
        self.events.lock().await.push((url, diagnostics, version));
        self.published.notify_one();
    }
}

struct Fixture {
    root: PathBuf,
    workspace: Workspace,
    client: Arc<ClientLog>,
}

impl Fixture {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("venticorn_workspace_{}_{name}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let root = root.canonicalize().unwrap();
        let mut project = Project::from_library_root(root.clone()).unwrap();
        project.configure(crate::project::ProjectConfig {
            cache_policy: CachePolicy::ReadWrite,
            ..Default::default()
        });
        let client = Arc::new(ClientLog::default());
        let workspace = Workspace::new(client.clone(), project);
        Self {
            root,
            workspace,
            client,
        }
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[tokio::test]
async fn a_new_workspace_has_no_build_or_diagnostics() {
    let fx = Fixture::new("empty");
    let progress = fx.workspace.build.read().await.progress();
    assert!(!progress.finished);
    assert!(progress.build_id.is_none());
    assert!(fx.client.events.lock().await.is_empty());
    assert!(!fx.root.join(".venticorn-cache").exists());
}

impl Fixture {
    fn url(&self, file: &str) -> Url {
        Url::from_file_path(self.root.join(file)).unwrap()
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn opening_a_document_installs_the_saved_version_once() {
    let fx = Fixture::new("open");
    let url = fx.url("main.ac");
    let text = "theorem first { true }";
    fx.workspace
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem::new(url.clone(), "acorn".into(), 3, text.into()),
        })
        .await;
    fx.workspace
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem::new(
                url.clone(),
                "acorn".into(),
                4,
                "theorem replacement { false }".into(),
            ),
        })
        .await;
    let state = fx.workspace.documents.get(&url).unwrap().value().clone();
    let doc = state.read().await;
    assert_eq!(doc.text(), text);
    assert_eq!(doc.saved_version(), 3);
    assert_eq!(doc.live_version(), 3);
    drop(doc);
    let result = fx.finished().await;
    assert_eq!(result.docs[&url].version, 3);
    assert_eq!(result.docs[&url].verified, vec![(0, 0)]);
}

impl ClientLog {
    async fn diagnostics(&self, url: &Url, version: i32) -> Vec<Diagnostic> {
        tokio::time::timeout(std::time::Duration::from_secs(10), async {
            loop {
                let notified = self.published.notified();
                if let Some((_, diagnostics, _)) = self
                    .events
                    .lock()
                    .await
                    .iter()
                    .rev()
                    .find(|(u, _, v)| u == url && *v == Some(version))
                {
                    return diagnostics.clone();
                }
                notified.await;
            }
        })
        .await
        .expect("no diagnostics for the requested document version")
    }
}
#[tokio::test]
async fn diagnostics_are_selected_by_both_uri_and_version() {
    let fx = Fixture::new("versions");
    let url = fx.url("main.ac");
    fx.client
        .publish_diagnostics(url.clone(), vec![Diagnostic::default()], Some(2))
        .await;
    fx.client
        .publish_diagnostics(fx.url("other.ac"), vec![], Some(2))
        .await;
    fx.client
        .publish_diagnostics(url.clone(), vec![], Some(3))
        .await;
    assert_eq!(fx.client.diagnostics(&url, 2).await.len(), 1);
    assert!(fx.client.diagnostics(&url, 3).await.is_empty());
}

impl Fixture {
    async fn finished(&self) -> ProgressResponse {
        tokio::time::timeout(std::time::Duration::from_secs(15), async {
            loop {
                let p = self
                    .workspace
                    .handle_progress_request(ProgressParams {})
                    .await
                    .unwrap();
                if p.finished {
                    return p;
                }
                tokio::time::sleep(std::time::Duration::from_millis(5)).await;
            }
        })
        .await
        .expect("workspace build did not finish")
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn progress_proves_that_the_opened_document_was_verified() {
    let fx = Fixture::new("build");
    let url = fx.url("main.ac");
    fx.workspace
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem::new(
                url.clone(),
                "acorn".into(),
                7,
                "theorem fine { true }".into(),
            ),
        })
        .await;
    let p = fx.finished().await;
    assert_eq!((p.done, p.total), (1, 1));
    assert!(p.build_id.is_some());
    assert_eq!(p.docs[&url].version, 7);
    assert_eq!(p.docs[&url].verified, vec![(0, 0)]);
    assert!(fx.client.diagnostics(&url, 7).await.is_empty());
    assert!(!fx.root.join(".venticorn-cache").exists());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn workspace_cache_persists_only_the_source_on_disk() {
    let fx = Fixture::new("persistence");
    let text = "theorem fine { true }";
    let file = fx.root.join("main.ac");
    fs::write(&file, text).unwrap();
    fx.workspace
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem::new(fx.url("main.ac"), "acorn".into(), 1, text.into()),
        })
        .await;
    assert_eq!(fx.finished().await.done, 1);
    let cache = fx.root.join(".venticorn-cache/certificates");
    let file = cache.join("main.jsonl");
    let proofs = crate::certificate::CertificateStore::load(&file).unwrap();
    assert_eq!(proofs.certs.len(), 1);
    assert_eq!(proofs.certs[0].goal, "fine");
    assert!(proofs.certs[0].has_proof());
    let select = || {
        fx.workspace.handle_selection_request(SelectionParams {
            uri: fx.url("main.ac"),
            version: 1,
            id: 7,
            selected_line: 0,
        })
    };
    assert!(select().await.unwrap().goals[0].has_cached_proof);
    let mut edited = proofs;
    let original = edited.certs[0].clone();
    edited.certs[0].proof = Some(vec!["unknown".into()]);
    edited.save(&file).unwrap();
    let rejected = select().await.unwrap();
    assert!(!rejected.goals[0].has_cached_proof);
    assert!(rejected.goals[0].steps.is_none());
    let mut checked = original.clone();
    checked.proof = Some(vec!["true".into()]);
    edited.certs.push(checked);
    edited.save(&file).unwrap();
    let history = select().await.unwrap().goals.remove(0).steps.unwrap();
    assert_eq!(history.len(), 1);
    assert_eq!(history[0].statement, "true");
    assert_eq!(history[0].reason, "simplification");
    assert!(history[0].location.is_none());
    edited.certs.pop();
    edited.certs.push(original.clone());
    edited.save(&file).unwrap();
    assert!(select().await.unwrap().goals[0].has_cached_proof);
    edited.certs = vec![original];
    edited.save(&file).unwrap();
    let mut fresh = Project::from_library_root(fx.root.clone()).unwrap();
    fresh.configure(crate::project::ProjectConfig {
        use_certs: true,
        check_hashes: false,
        verify: true,
        cache_policy: CachePolicy::ReadOnly,
    });
    assert!(fresh.add_target_by_name("main"));
    let mut check = fresh.builder(|_| {});
    fresh.build(&mut check);
    assert!(check.status.is_good());
    assert_eq!((check.cached_certs, check.searches_total), (1, 0));
}

impl Fixture {
    async fn open(&self, name: &str, text: &str, version: i32) {
        self.workspace
            .did_open(DidOpenTextDocumentParams {
                text_document: TextDocumentItem::new(
                    self.url(name),
                    "acorn".into(),
                    version,
                    text.into(),
                ),
            })
            .await;
    }
    async fn change(&self, name: &str, text: &str, version: i32) {
        self.workspace
            .did_change(DidChangeTextDocumentParams {
                text_document: VersionedTextDocumentIdentifier::new(self.url(name), version),
                content_changes: vec![TextDocumentContentChangeEvent {
                    range: None,
                    range_length: None,
                    text: text.into(),
                }],
            })
            .await;
    }
    async fn save(&self, name: &str, text: &str) {
        self.workspace
            .did_save(DidSaveTextDocumentParams {
                text_document: TextDocumentIdentifier::new(self.url(name)),
                text: Some(text.into()),
            })
            .await;
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn only_a_matching_save_publishes_the_edited_version() {
    let fx = Fixture::new("save");
    let file = "main.ac";
    let old = "theorem first { true }";
    let edited = "\ntheorem second { true }";
    fx.open(file, old, 3).await;
    let first = fx.finished().await;
    fx.change(file, edited, 4).await;
    fx.save(file, old).await;
    assert!(fx
        .workspace
        .build
        .read()
        .await
        .progress()
        .build_id
        .is_none());
    fx.save(file, edited).await;
    let second = fx.finished().await;
    assert_ne!(first.build_id, second.build_id);
    assert_eq!(second.docs[&fx.url(file)].version, 4);
    assert_eq!(second.docs[&fx.url(file)].verified, vec![(1, 1)]);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn repeated_searches_keep_the_original_id_until_an_edit() {
    let fx = Fixture::new("poll");
    let file = "main.ac";
    fx.open(file, "theorem fine { true }", 1).await;
    fx.finished().await;
    let query = |id| SearchParams {
        uri: fx.url(file),
        version: 1,
        selected_line: 0,
        id,
    };
    for id in [43, 44] {
        let reply = fx.workspace.handle_search_request(query(id)).await.unwrap();
        assert!(reply.failure.is_none(), "{:?}", reply.failure);
        assert_eq!(reply.id, 43);
    }
    fx.change(file, "theorem other { true }", 2).await;
    let info = fx
        .workspace
        .handle_info_request(InfoParams {
            search_id: 43,
            clause_id: 0,
        })
        .await
        .unwrap();
    assert!(info.failure.is_some());
    assert!(info.result.is_none());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_save_after_cancellation_completes_under_a_fresh_generation() {
    let fx = Fixture::new("cancel_save");
    let file = "main.ac";
    fx.open(file, "theorem old { true }", 1).await;
    let first = fx.finished().await;
    let view = fx.workspace.project.read().await;
    let token = view.build_stopped.clone();
    // Model a slow proof worker by retaining a real reader until it receives
    // cancellation. The edit must interrupt the reader before taking the lock.
    let text = "theorem replacement { true }";
    tokio::time::timeout(std::time::Duration::from_secs(5), async {
        tokio::join!(
            async {
                token.cancelled().await;
                drop(view);
            },
            fx.change(file, text, 2)
        );
    })
    .await
    .expect("edit waited for a reader without cancelling it");
    fs::write(fx.root.join(file), text).unwrap();
    fx.save(file, text).await;
    let saved = fx.finished().await;
    assert_ne!(saved.build_id, first.build_id);
    assert_eq!((saved.done, saved.total), (1, 1));
    assert_eq!(saved.docs[&fx.url(file)].version, 2);
    let cache = fx.root.join(".venticorn-cache/certificates/main.jsonl");
    let proofs = crate::certificate::CertificateStore::load(&cache).unwrap();
    assert_eq!(proofs.certs.len(), 1);
    assert_eq!(proofs.certs[0].goal, "replacement");
    assert!(token.is_cancelled());
    assert!(!fx
        .workspace
        .project
        .read()
        .await
        .build_stopped
        .is_cancelled());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_manifest_workspace_keeps_closed_sources_as_targets() {
    let mut fx = Fixture::new("whole_workspace");
    fs::write(fx.root.join("acorn.toml"), "").unwrap();
    let source = "theorem ok { true }";
    for name in ["first.ac", "second.ac"] {
        fs::write(fx.root.join(name), source).unwrap();
    }
    let mut project = Project::from_library_root(fx.root.clone()).unwrap();
    project.configure(crate::project::ProjectConfig::default());
    fx.workspace = Workspace::new(fx.client.clone(), project);
    fx.open("first.ac", source, 1).await;
    assert!(fx
        .workspace
        .build
        .read()
        .await
        .progress()
        .build_id
        .is_none());
    let response = fx
        .workspace
        .handle_search_request(SearchParams {
            uri: fx.url("first.ac"),
            version: 1,
            selected_line: 0,
            id: 100,
        })
        .await
        .unwrap();
    assert!(response.failure.is_none(), "{:?}", response.failure);
    fx.save("first.ac", source).await;
    let initial = fx.finished().await;
    assert_eq!((initial.done, initial.total), (2, 2));
    assert_eq!(initial.docs.len(), 1);
    fx.workspace
        .did_close(DidCloseTextDocumentParams {
            text_document: TextDocumentIdentifier {
                uri: fx.url("first.ac"),
            },
        })
        .await;
    let closed = fx.finished().await;
    assert_eq!((closed.done, closed.total), (2, 2));
    assert!(closed.docs.is_empty());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn editor_rechecks_the_proof_even_when_the_source_digest_matches() {
    let fx = Fixture::new("proof_repair");
    let text = "theorem kept { true }";
    fs::write(fx.root.join("main.ac"), text).unwrap();
    fx.open("main.ac", text, 1).await;
    assert_eq!(fx.finished().await.done, 1);
    let path = fx.root.join(".venticorn-cache/certificates/main.jsonl");
    let saved = fs::read(&path).unwrap();
    let p = fx.workspace.project.read().await;
    let mut warm = p.builder(|_| {});
    p.build(&mut warm);
    assert_eq!((warm.modules_cached, warm.searches_total), (1, 0));
    fs::write(&path, r#"{"goal":"kept","proof":["false"]}"#).unwrap();
    let mut repair = p.builder(|_| {});
    p.build(&mut repair);
    assert_eq!((repair.modules_cached, repair.searches_total), (0, 1));
    assert_eq!(fs::read(path).unwrap(), saved);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn preloaded_modules_cannot_answer_for_different_editor_text() {
    let mut fx = Fixture::new("stale_preload");
    fs::write(fx.root.join("acorn.toml"), "").unwrap();
    fs::write(fx.root.join("main.ac"), "theorem stale { true }").unwrap();
    let mut project = Project::from_library_root(fx.root.clone()).unwrap();
    project.configure(crate::project::ProjectConfig::default());
    fx.workspace = Workspace::new(fx.client.clone(), project);
    let live = "theorem new { false }";
    fx.open("main.ac", live, 1).await;
    let response = fx
        .workspace
        .handle_search_request(SearchParams {
            uri: fx.url("main.ac"),
            version: 1,
            selected_line: 0,
            id: 101,
        })
        .await
        .unwrap();
    assert!(response
        .failure
        .as_deref()
        .unwrap()
        .contains("save the document"));
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn first_save_invalidates_the_preloaded_import_graph_even_without_an_edit() {
    let mut fx = Fixture::new("first_save");
    fs::write(fx.root.join("acorn.toml"), "").unwrap();
    let initial = "let item: Bool = true";
    fs::write(fx.root.join("base.ac"), initial).unwrap();
    fs::write(
        fx.root.join("main.ac"),
        "import base\ntheorem check { base.item }",
    )
    .unwrap();
    let mut project = Project::from_library_root(fx.root.clone()).unwrap();
    project.configure(crate::project::ProjectConfig::default());
    fx.workspace = Workspace::new(fx.client.clone(), project);
    let changed = "let item: Bool = false";
    fx.open("base.ac", changed, 1).await;
    fs::write(fx.root.join("base.ac"), changed).unwrap();
    fx.save("base.ac", changed).await;
    let first = fx.finished().await;
    assert_eq!(first.total, 1);
    let p = fx.workspace.project.read().await;
    assert_eq!(p.get_version(&fx.root.join("base.ac")), Some(1));
    let report = p.sync_build_report();
    assert!(!report.status.is_good());
    assert_eq!(report.num_success, 0);
    drop(p);
    fx.save("base.ac", changed).await;
    assert_eq!(
        fx.workspace.build.read().await.progress().build_id,
        first.build_id
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn select_a_checked_goal_immediately_after_the_first_build() {
    let fx = Fixture::new("first_selection");
    let text = "theorem identity { true }";
    fs::write(fx.root.join("main.ac"), text).unwrap();
    fx.open("main.ac", text, 1).await;
    let result = fx.finished().await;
    assert_eq!(result.done, 1);
    let response = fx
        .workspace
        .handle_selection_request(SelectionParams {
            uri: fx.url("main.ac"),
            version: 1,
            selected_line: 0,
            id: 13,
        })
        .await
        .unwrap();
    assert_eq!(response.id, 13);
    assert!(!response.building);
    assert!(!response.loading);
    assert_eq!(response.failure, None);
    assert_eq!(response.goals.len(), 1);
    assert_eq!(response.goals[0].goal_name, "identity");
    assert_eq!(response.goal_range.unwrap().start.line, 0);
    assert!(response.goals[0].has_cached_proof && response.goals[0].steps.is_some());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn selection_checks_imported_premises_in_the_goal_environment() {
    let fx = Fixture::new("goal_scope");
    let text = "from base import T, f, g, h\ntheorem chain(x: T) { f(x) implies h(x) }";
    fs::write(fx.root.join("base.ac"), "type T: axiom\nlet f: T -> Bool = axiom\nlet g: T -> Bool = axiom\nlet h: T -> Bool = axiom\naxiom first(x: T) { f(x) implies g(x) }\naxiom second(x: T) { g(x) implies h(x) }").unwrap();
    fs::write(fx.root.join("main.ac"), text).unwrap();
    fx.open("main.ac", text, 1).await;
    assert!(fx.finished().await.done > 0);
    let result = fx
        .workspace
        .handle_selection_request(SelectionParams {
            uri: fx.url("main.ac"),
            version: 1,
            selected_line: 1,
            id: 71,
        })
        .await
        .unwrap();
    assert!(result.goals[0].has_cached_proof);
    let steps = result.goals.into_iter().next().unwrap().steps.unwrap();
    assert!(!steps.is_empty());
    assert!(steps
        .iter()
        .filter_map(|s| s.location.as_ref())
        .any(|loc| loc.uri == fx.url("base.ac")));
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn select_a_checked_step_inside_an_unfinished_proof() {
    let fx = Fixture::new("partial_proof");
    let text = "type T: axiom\ntheorem unfinished(a: T, b: T) {\n a = b\n} by {\n a = a\n}";
    fs::write(fx.root.join("main.ac"), text).unwrap();
    fx.open("main.ac", text, 1).await;
    let report = fx.finished().await;
    assert!(report.done >= 2);
    let select = |selected_line| {
        fx.workspace.handle_selection_request(SelectionParams {
            uri: fx.url("main.ac"),
            version: 1,
            selected_line,
            id: 1,
        })
    };
    let step = select(4).await.unwrap();
    assert!(step.goals[0].has_cached_proof && step.goals[0].steps.is_some());
    assert!(!select(1).await.unwrap().goals[0].has_cached_proof);
    let cache = fx.root.join(".venticorn-cache/certificates");
    assert!(!cache.join("manifest.json").exists());
    assert!(!cache.join("main.jsonl").exists());
}
