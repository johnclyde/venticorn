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
        let mut goals = self.select_goals(module, line)?;
        if goals.len() > 1 {
            return Err("multiple proof obligations at this line".into());
        }
        Ok(goals.pop())
    }

    /// Visit all obligations attached to the selected declaration, never its body helpers.
    pub fn select_goals(&self, module: &ModuleRef, line: u32) -> Result<Vec<SelectedGoal>, String> {
        let env = self
            .get_env_by_ref(module)
            .ok_or_else(|| "could not load the selected module".to_owned())?;
        let Ok(path) = env.path_for_line(line) else {
            return Ok(Vec::new());
        };
        let cursor = NodeCursor::from_path(env, &path);
        let candidates = self.selection_candidates(module);
        let selected = cursor
            .terminal_goals()
            .map(|node| {
                let goal = node.goal()?;
                let steps = candidates.as_ref().and_then(|store| {
                    let replay = CertificateReplay::new(self, &node);
                    store
                        .certs
                        .iter()
                        .filter(|cert| cert.goal == goal.name && cert.has_proof())
                        .find_map(|cert| replay.explain(cert).ok())
                        .map(|steps| steps.into_iter().map(|s| Step::checked(s, self)).collect())
                });
                Ok(SelectedGoal {
                    range: goal.range(),
                    name: goal.name,
                    steps,
                })
            })
            .collect::<Result<Vec<_>, String>>();
        selected
    }
}
