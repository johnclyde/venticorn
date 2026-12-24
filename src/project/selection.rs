// Modified for Venticorn.
use super::*;
use crate::interfaces::Step;
use crate::processor::CertificateReplay;
use tower_lsp::lsp_types::Range;

/// A goal under the cursor. Only a successful replay can produce steps.
/// An empty vector means the goal needed no explicit certificate lines.
pub struct SelectedGoal {
    pub name: String,
    pub range: Range,
    pub steps: Option<Vec<Step>>,
}

impl Project {
    /// Inspect a zero-based source line without starting proof search.
    pub fn select_goal(
        &self,
        module: &ModuleRef,
        line: u32,
    ) -> Result<Option<SelectedGoal>, String> {
        let env = self
            .get_env_by_ref(module)
            .ok_or_else(|| "could not load the selected module".to_owned())?;
        let Ok(path) = env.path_for_line(line) else {
            return Ok(None);
        };
        let cursor = NodeCursor::from_path(env, &path);
        let Ok(goal) = cursor.goal() else {
            return Ok(None);
        };
        let steps = self.selection_candidates(module).and_then(|store| {
            let replay = CertificateReplay::new(self, &cursor);
            store
                .certs
                .iter()
                .filter(|cert| cert.goal == goal.name && cert.has_proof())
                .find_map(|cert| replay.explain(cert).ok())
                .map(|steps| steps.into_iter().map(|s| Step::checked(s, self)).collect())
        });
        Ok(Some(SelectedGoal {
            range: goal.range(),
            name: goal.name,
            steps,
        }))
    }
}
