//! Each processor pairs one search with its own normalizer and symbol table.
//! Full and premise-filtered searches can assign different IDs to the same
//! source symbol. Decode a proof with the processor that found it, including
//! after a filtered search falls back to the full set of facts.
pub(crate) use crate::checker::CertificateReplay;
pub use crate::saturation::Processor;

use crate::{builder::BuildError, goal::Goal, project::Project, proof_scope::ProofScope};

impl Processor {
    /// Bind the symbol table before ingesting the first visible fact.
    pub(crate) fn in_scope(project: &Project, scope: &ProofScope) -> Self {
        Self::with_tokens(scope.clone(), [project.build_stopped.as_ref().clone()])
    }

    /// Finish setup before handing a processor to a search. A failed
    /// installation consumes the partial state along with its symbol table.
    pub(crate) fn with_goal(mut self, goal: &Goal) -> Result<Self, BuildError> {
        self.install_goal(goal)?;
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::Certificate;
    use crate::checker::CheckError;

    #[test]
    fn failed_replay_cannot_supply_the_next_candidate_with_a_proof() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem impossible { false }");
        let id = project.expect_ok("main");
        let node = project
            .get_env_by_id(id)
            .unwrap()
            .get_node_by_name("impossible");
        let mut replay = CertificateReplay::new(&project, &node);
        let cert = |lines| Certificate::new("impossible".into(), Some(lines));
        assert!(replay.check(&cert(vec!["false".into()])).is_err());
        assert!(replay.check(&cert(vec![])).is_err());
        assert!(replay
            .check(&Certificate::placeholder("impossible".into()))
            .is_err());
        assert!(matches!(
            replay.check(&Certificate::new("other".into(), Some(vec![]))),
            Err(CheckError::Unsupported(_))
        ));
    }
}

#[cfg(test)]
#[test]
fn request_cancellation_does_not_cancel_a_sibling_or_revive_an_old_build() {
    use crate::saturation::{Outcome, ProverParams};
    use tokio_util::sync::CancellationToken;
    let mut project = Project::new_mock();
    let token = CancellationToken::new();
    let mut sibling = Processor::new(&project, false);
    let mut first = sibling.clone().with_token(token.clone());
    token.cancel();
    assert_eq!(first.search(ProverParams::PARTIAL), Outcome::Interrupted);
    assert_eq!(sibling.search(ProverParams::PARTIAL), Outcome::Exhausted);
    project.stop_builds();
    project.allow_builds();
    assert_eq!(sibling.search(ProverParams::PARTIAL), Outcome::Interrupted);
    assert_eq!(
        Processor::new(&project, false).search(ProverParams::PARTIAL),
        Outcome::Exhausted
    );
}

#[cfg(test)]
#[test]
fn explicit_tokens_interrupt_independently_or_allow_an_unbound_search() {
    use crate::saturation::{Outcome, ProverParams};
    use tokio_util::sync::CancellationToken;
    let mut free = Processor::with_tokens(Default::default(), []);
    assert_eq!(free.search(ProverParams::PARTIAL), Outcome::Exhausted);
    for i in [0, 1] {
        let tokens = [CancellationToken::new(), CancellationToken::new()];
        let mut p = Processor::with_tokens(Default::default(), tokens.clone());
        tokens[i].cancel();
        assert_eq!(p.search(ProverParams::PARTIAL), Outcome::Interrupted);
        assert!(!tokens[1 - i].is_cancelled());
    }
}
