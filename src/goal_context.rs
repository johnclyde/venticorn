// Modified for Venticorn.
use crate::code_generator::CodeGenerator;
use crate::goal::Goal;
use crate::project::Project;

/// Context information for an AI to help with theorem proving.
/// Contains relevant code snippets and goal information.
#[derive(Clone, Debug)]
pub struct GoalContext {
    /// Everything before first_line in the document
    pub prefix_lines: String,

    /// Lines from first_line through last_line (the goal itself)
    pub goal_lines: String,

    /// Stringified version of the hypothesis from negate_goal.
    /// Empty string if there is none.
    pub hypothesis: String,

    /// Stringified version of the counterfactual from negate_goal
    pub counterfactual: String,
}

impl GoalContext {
    /// Generate a GoalContext from a Project and Goal.
    /// Returns None if we can't read the file or generate the context.
    pub fn from_project_and_goal(project: &Project, goal: &Goal) -> Option<Self> {
        let source = project.module_source(goal.module_id)?;
        let lines: Vec<_> = source.lines().collect();
        let (first, last) = (goal.first_line as usize, goal.last_line as usize);
        if last < first {
            return None;
        }
        let prefix_lines = lines.get(..first)?.join("\n");
        let goal_lines = lines.get(first..=last)?.join("\n");
        let env = project
            .get_env_by_id(goal.module_id)?
            .env_for_line(goal.first_line);
        let (hypothesis, counterfactual) = goal.proposition.value.clone().negate_goal();
        let render = |v| CodeGenerator::new(&env.bindings).value_to_code(v);
        Some(Self {
            prefix_lines,
            goal_lines,
            hypothesis: hypothesis
                .as_ref()
                .map(render)
                .transpose()
                .ok()?
                .unwrap_or_default(),
            counterfactual: render(&counterfactual).ok()?,
        })
    }
}
