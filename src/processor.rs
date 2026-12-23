//! A proof processor keeps each search paired with its original symbol table.
pub use crate::prover::Processor;

use crate::{
    block::NodeCursor,
    builder::BuildError,
    certificate::Certificate,
    checker::{CheckError, Checker, ReplayContext},
    goal::Goal,
    project::Project,
    proof_scope::ProofScope,
};

impl Processor {
    /// Bind the symbol table before ingesting the first visible fact.
    pub(crate) fn in_scope(project: &Project, scope: &ProofScope) -> Self {
        Self::with_scope(project, false, scope.clone())
    }

    /// Finish setup before handing a processor to a search. A failed
    /// installation consumes the partial state along with its symbol table.
    pub(crate) fn with_goal(mut self, goal: &Goal) -> Result<Self, BuildError> {
        self.install_goal(goal)?;
        Ok(self)
    }
}

/// A single node may have several saved candidates with the same label.
/// Delay preparing its lexical facts until a real proof is available.
pub(crate) struct CertificateReplay<'a, 'env> {
    project: &'a Project,
    node: &'a NodeCursor<'env>,
    prepared: Option<ReplayContext>,
}

impl<'a, 'env> CertificateReplay<'a, 'env> {
    pub(crate) fn new(project: &'a Project, node: &'a NodeCursor<'env>) -> Self {
        Self {
            project,
            node,
            prepared: None,
        }
    }

    pub(crate) fn check(&mut self, certificate: &Certificate) -> Result<(), CheckError> {
        let goal = self.node.goal().map_err(CheckError::Unsupported)?;
        if goal.name != certificate.goal {
            return Err(CheckError::Unsupported("certificate goal mismatch".into()));
        }
        let lines = certificate
            .proof
            .as_deref()
            .ok_or_else(|| CheckError::Unproved("certificate has no proof".into()))?;
        let context = match &mut self.prepared {
            Some(context) => context,
            slot => slot.insert(Checker::prepare_replay(self.project, self.node, goal)?),
        };
        context.check_saved(self.project, lines)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert!(replay.prepared.is_some());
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
