// Modified for Venticorn.
use crate::code_generator::CodeGenerator;
use crate::goal::Goal;
use crate::project::Project;
use std::io::{self, Write};

/// Context information for an AI to help with theorem proving.
/// Contains relevant code snippets and goal information.
#[derive(Clone, Debug)]
pub struct GoalContext {
    /// Source within the enclosing block before the claim, when present.
    pub theorem_prefix_lines: Option<Vec<String>>,
    /// Inclusive source lines of the goal, without line terminators.
    pub goal_lines: Vec<String>,

    /// Stringified version of the hypothesis from negate_goal.
    /// Absent for goals without an antecedent.
    pub hypothesis: Option<String>,

    /// Stringified version of the counterfactual from negate_goal
    pub counterfactual: String,
}

impl GoalContext {
    /// Write the GoalContext to a writer in flat format.
    /// Sections are separated by special marker lines:
    /// @T for theorem prefix lines
    /// @G for goal lines
    /// @H for hypothesis
    /// @C for counterfactual
    pub fn write_to<W: Write>(&self, mut w: W) -> io::Result<()> {
        // Add theorem prefix lines if present
        if let Some(prefix_lines) = &self.theorem_prefix_lines {
            writeln!(w, "@T")?;
            for line in prefix_lines {
                writeln!(w, "{}", line)?;
            }
        }

        // Add goal lines
        writeln!(w, "@G")?;
        for line in &self.goal_lines {
            writeln!(w, "{}", line)?;
        }

        // Add hypothesis if present
        if let Some(hypothesis) = &self.hypothesis {
            writeln!(w, "@H")?;
            writeln!(w, "{}", hypothesis)?;
        }

        // Add counterfactual
        writeln!(w, "@C")?;
        writeln!(w, "{}", self.counterfactual)?;

        Ok(())
    }

    /// Generate a GoalContext from a Project and Goal.
    /// Returns None if we can't read the file or generate the context.
    pub fn from_project_and_goal(project: &Project, goal: &Goal) -> Option<Self> {
        let source = project.module_source(goal.module_id)?;
        let root = project.get_env_by_id(goal.module_id)?;
        let env = root.env_for_line(goal.first_line);
        let start = if std::ptr::eq(root, env) {
            goal.first_line
        } else {
            env.first_line()
        };
        let mut lines = source.lines().skip(start as usize);
        let mut collect = |count: u32| {
            let values: Vec<_> = lines
                .by_ref()
                .take(count as usize)
                .map(str::to_owned)
                .collect();
            (values.len() == count as usize).then_some(values)
        };
        let prefix = collect(goal.first_line.checked_sub(start)?)?;
        let goal_lines = collect(
            goal.last_line
                .checked_sub(goal.first_line)?
                .checked_add(1)?,
        )?;
        let (hypothesis, counterfactual) = goal.proposition.value.clone().negate_goal();
        let render = |v| CodeGenerator::new(&env.bindings).value_to_code(v);
        Some(Self {
            theorem_prefix_lines: (!prefix.is_empty()).then_some(prefix),
            goal_lines,
            hypothesis: hypothesis.as_ref().map(render).transpose().ok()?,
            counterfactual: render(&counterfactual).ok()?,
        })
    }
}

/// A source goal tied to the project that owns its lexical environment.
/// Saturation does not need to materialize prompt text.
pub struct GenerationGoal<'a, 'env> {
    pub(crate) project: &'a Project,
    pub(crate) node: &'a crate::block::NodeCursor<'env>,
    pub(crate) goal: Goal,
}
impl<'a, 'env> GenerationGoal<'a, 'env> {
    pub fn new(
        project: &'a Project,
        node: &'a crate::block::NodeCursor<'env>,
    ) -> Result<Self, String> {
        let (env, _) = node.module_position();
        if !project
            .get_env_by_id(env.module_id)
            .is_some_and(|e| std::ptr::eq(e, env))
        {
            return Err("goal belongs to a different project".into());
        }
        let goal = node.goal()?;
        Ok(Self {
            project,
            node,
            goal,
        })
    }
    pub fn prompt(&self) -> Result<String, String> {
        let context = GoalContext::from_project_and_goal(self.project, &self.goal)
            .ok_or("cannot render generation context")?;
        let mut text = Vec::new();
        context.write_to(&mut text).map_err(|e| e.to_string())?;
        text.extend_from_slice(b"@P\n");
        String::from_utf8(text).map_err(|e| e.to_string())
    }
    pub fn name(&self) -> &str {
        &self.goal.name
    }
    pub fn node(&self) -> &crate::block::NodeCursor<'env> {
        self.node
    }
}
