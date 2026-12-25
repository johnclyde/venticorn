//! Treat a model as a source of speculative lines, never as proof evidence.
use super::goal_context::GenerationGoal;
use crate::checker::{CheckError, Checker};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Attempts {
    pub accepted: usize,
    pub rejected: usize,
    pub rollouts: usize,
}

/// An attempt can retain a prefix only after the checker accepts every line.
pub struct Rollout<'a, 'env> {
    goal: GenerationGoal<'a, 'env>,
    lines: Vec<String>,
    closed: bool,
    pub stats: Attempts,
}
impl<'a, 'env> Rollout<'a, 'env> {
    pub fn new(goal: GenerationGoal<'a, 'env>) -> Result<Self, CheckError> {
        let closed = Checker::check_prefix(goal.project, goal.node(), &[])?;
        Ok(Self {
            goal,
            lines: vec![],
            closed,
            stats: Attempts {
                rollouts: 1,
                ..Default::default()
            },
        })
    }
    pub fn closed(&self) -> bool {
        self.closed
    }
    pub fn lines(&self) -> &[String] {
        &self.lines
    }

    pub fn offer(&mut self, line: String) -> bool {
        if self.closed || line.trim().is_empty() || line.contains(['\n', '\r']) {
            self.stats.rejected += 1;
            return false;
        }
        self.lines.push(line);
        // Each check rebuilds from the source, so a failed line cannot
        // introduce a witness or mutate the next candidate's symbol table.
        match Checker::check_prefix(self.goal.project, self.goal.node(), &self.lines) {
            Ok(closed) => {
                self.closed = closed;
                self.stats.accepted += 1;
                true
            }
            Err(_) => {
                self.lines.pop();
                self.stats.rejected += 1;
                false
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::Project;

    #[test]
    fn rejected_lines_never_close_a_goal_or_become_premises() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac","type T: axiom\nlet a: T = axiom\nlet p: T -> Bool = axiom\naxiom all(x:T) { p(x) }\ntheorem target { p(a) }");
        let id = p.expect_ok("main");
        let node = p.get_env_by_id(id).unwrap().get_node_by_name("target");
        let mut r = Rollout::new(GenerationGoal::new(&p, &node).unwrap()).unwrap();
        for bad in ["", "unknown", "p(a)\nfalse", "false"] {
            assert!(!r.offer(bad.into()));
        }
        assert!(!r.closed() && r.lines().is_empty());
        assert!(r.offer("p(a)".into()));
        assert!(r.closed());
        assert!(!r.offer("unknown".into()));
        assert_eq!(r.lines(), ["p(a)"]);
        assert_eq!(r.stats.rejected, 5);
        Checker::check_refutation(&p, &node, r.lines()).unwrap();
    }

    #[test]
    fn a_checked_prefix_alone_is_not_a_proof() {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/main.ac",
            "let flag: Bool = axiom\ntheorem target { flag }",
        );
        let id = p.expect_ok("main");
        let node = p.get_env_by_id(id).unwrap().get_node_by_name("target");
        let mut r = Rollout::new(GenerationGoal::new(&p, &node).unwrap()).unwrap();
        assert!(r.offer("true".into()));
        assert!(!r.closed());
        assert!(Checker::check_refutation(&p, &node, r.lines()).is_err());
        assert!(!r.offer("flag".into()));
    }
}
