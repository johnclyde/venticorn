//! Keep project readers on one generation while an editor update waits.
use crate::project::Project;
use std::sync::Arc;
use tokio::sync::{OwnedRwLockReadGuard, RwLock};

pub(super) type ProjectView = OwnedRwLockReadGuard<Project>;

#[derive(Clone)]
pub(super) struct ProjectManager(Arc<RwLock<Project>>);

impl ProjectManager {
    pub(super) fn new(mut project: Project) -> Self {
        if let Err(error) = project.load_workspace_targets() {
            super::log(&format!("workspace target discovery failed: {error}"));
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::processor::Processor;
    use crate::saturation::{Outcome, ProverParams};

    #[tokio::test]
    async fn cancel_precedes_waiting_for_the_writer_and_restarts_get_fresh_tokens() {
        let manager = ProjectManager::new(Project::new_mock());
        let view = manager.read().await;
        let mut search = Processor::new(&view, false);
        let old = view.build_stopped.clone();
        let writer = tokio::spawn({
            let manager = manager.clone();
            async move { manager.mutate(|_| ()).await }
        });
        tokio::time::timeout(std::time::Duration::from_secs(5), old.cancelled())
            .await
            .unwrap();
        assert!(!writer.is_finished());
        drop(view);
        writer.await.unwrap();
        let current = manager.read().await;
        assert!(!current.build_stopped.is_cancelled());
        assert_eq!(search.search(ProverParams::PARTIAL), Outcome::Interrupted);
        assert_eq!(
            Processor::new(&current, false).search(ProverParams::PARTIAL),
            Outcome::Exhausted
        );
    }
}

#[tokio::test]
async fn successive_mutations_retire_only_their_own_project_generation() {
    let manager = ProjectManager::new(Project::new_mock());
    let first = manager.read().await.build_stopped.clone();
    manager.mutate(|_| ()).await;
    let second = manager.read().await.build_stopped.clone();
    assert!(first.is_cancelled());
    assert!(!second.is_cancelled());
    manager.mutate(|_| ()).await;
    let third = manager.read().await.build_stopped.clone();
    assert!(first.is_cancelled() && second.is_cancelled());
    assert!(!third.is_cancelled());
    assert!(!Arc::ptr_eq(&first, &third));
}
