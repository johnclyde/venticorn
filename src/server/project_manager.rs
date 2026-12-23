//! Keep project readers on one generation while an editor update waits.
use crate::project::Project;
use std::sync::Arc;
use tokio::sync::{OwnedRwLockReadGuard, RwLock};

pub(super) type ProjectView = OwnedRwLockReadGuard<Project>;

#[derive(Clone)]
pub(super) struct ProjectManager(Arc<RwLock<Project>>);

impl ProjectManager {
    pub(super) fn new(project: Project) -> Self {
        Self(Arc::new(RwLock::new(project)))
    }
    pub(super) async fn read(&self) -> ProjectView {
        self.0.clone().read_owned().await
    }

    /// The workspace serializes changes and invalidates publication before
    /// calling this. Signal the current readers before waiting for the writer.
    pub(super) async fn mutate<R>(&self, update: impl FnOnce(&mut Project) -> R) -> R {
        self.0.read().await.stop_builds();
        let mut project = self.0.write().await;
        project.allow_builds();
        update(&mut project)
    }
}
