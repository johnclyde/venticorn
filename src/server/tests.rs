use super::*;
use std::fs;

#[derive(Default)]
struct ClientLog {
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
        project.set_cache_policy(CachePolicy::ReadWrite);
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
