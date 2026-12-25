//! Treat a model as a source of speculative lines, never as proof evidence.
use super::goal_context::GenerationGoal;
use crate::checker::{CheckError, Checker};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Attempts {
    pub accepted: usize,
    pub rejected: usize,
    pub rollouts: usize,
}

#[derive(Clone, Debug)]
pub struct Limits {
    pub steps: usize,
    pub rollouts: usize,
    pub tokens: usize,
    pub temperature: f32,
    pub time: std::time::Duration,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            steps: 10,
            rollouts: 32,
            tokens: 100,
            temperature: 0.8,
            time: std::time::Duration::from_secs(5),
        }
    }
}

/// Share a loaded model across goal processors, never a goal's mutable state.
#[cfg(feature = "onnx")]
#[derive(Clone)]
pub struct GenerativeProver {
    model: std::sync::Arc<super::generative_model::GenerativeModel>,
    pub limits: Limits,
}

#[cfg(feature = "onnx")]
impl GenerativeProver {
    pub fn load(
        path: impl AsRef<std::path::Path>,
        limits: Limits,
    ) -> Result<Self, Box<dyn std::error::Error>> {
        Ok(Self {
            model: std::sync::Arc::new(super::generative_model::GenerativeModel::load(path)?),
            limits,
        })
    }

    pub fn search<'a, 'env>(
        &self,
        goal: GenerationGoal<'a, 'env>,
    ) -> Result<Rollout<'a, 'env>, Box<dyn std::error::Error>> {
        let mut trial = Rollout::new(goal)?;
        trial.search(&self.model, &self.limits)?;
        Ok(trial)
    }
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
    /// Retry from the original goal. Only the counters survive.
    pub fn restart(&mut self) -> Result<(), CheckError> {
        self.closed = Checker::check_prefix(self.goal.project, self.goal.node(), &[])?;
        self.lines.clear();
        self.stats.rollouts += 1;
        Ok(())
    }

    #[cfg(feature = "onnx")]
    pub fn search(
        &mut self,
        model: &super::generative_model::GenerativeModel,
        limits: &Limits,
    ) -> Result<(), Box<dyn std::error::Error>> {
        if limits.rollouts == 0
            || limits.steps == 0
            || limits.tokens == 0
            || !limits.temperature.is_finite()
            || limits.temperature < 0.0
        {
            return Err("invalid generation limits".into());
        }
        if self.closed {
            return Ok(());
        }
        if !self.lines.is_empty() {
            return Err("search requires a fresh rollout".into());
        }
        let start = std::time::Instant::now();
        let stop = self.goal.project.build_stopped.clone();
        let expired = || stop.is_cancelled() || start.elapsed() >= limits.time;
        if expired() {
            return Ok(());
        }
        let prompt = self.goal.prompt()?;
        let Some(initial) = model.start_with_reserve(&prompt, limits.tokens, expired)? else {
            return Ok(());
        };
        for index in 0..limits.rollouts {
            if expired() {
                break;
            }
            if index > 0 {
                self.restart()?;
            }
            let mut state = initial.clone();
            let mut context = prompt.clone();
            for _ in 0..limits.steps {
                if self.closed || expired() {
                    return Ok(());
                }
                let mut branch = state.clone();
                let next = branch.generate(limits.tokens, limits.temperature, true, expired);
                if expired() {
                    return Ok(());
                }
                let line = next?;
                if self.offer(line) && !self.closed {
                    // A token may span a newline. Carry only the checked prefix
                    // into the next step, including the actual line separator.
                    context.push_str(self.lines.last().unwrap());
                    context.push('\n');
                    let Some(next) = model.start_with_reserve(&context, limits.tokens, expired)?
                    else {
                        return Ok(());
                    };
                    state = next;
                }
            }
            if self.closed {
                break;
            }
        }
        Ok(())
    }

    /// Export only a completed attempt and recheck the precise submitted lines.
    pub fn certificate(&self) -> Result<Option<crate::certificate::Certificate>, CheckError> {
        if !self.closed {
            return Ok(None);
        }
        let cert = crate::certificate::Certificate::new(
            self.goal.name().to_owned(),
            Some(self.lines.clone()),
        );
        Checker::check_cert(self.goal.project, self.goal.node(), &cert)?;
        Ok(Some(cert))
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
        let cert = r.certificate().unwrap().unwrap();
        assert_eq!(cert.goal, "target");
        let json = serde_json::to_vec(&cert).unwrap();
        Checker::check_cert(&p, &node, &serde_json::from_slice(&json).unwrap()).unwrap();
        r.restart().unwrap();
        assert!(r.certificate().unwrap().is_none());
        assert!(!r.closed() && r.lines().is_empty());
        assert_eq!(r.stats.rollouts, 2);
        assert_eq!(r.stats.accepted, 1);
        assert!(!r.offer("false".into()));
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
        assert!(r.certificate().unwrap().is_none());
        assert!(!r.offer("flag".into()));
    }
}
