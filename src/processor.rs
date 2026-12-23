//! A proof processor keeps each search paired with its original symbol table.
pub use crate::prover::Processor;

use crate::{builder::BuildError, goal::Goal};

impl Processor {
    /// Finish setup before handing a processor to a search. A failed
    /// installation consumes the partial state along with its symbol table.
    pub(crate) fn with_goal(mut self, goal: &Goal) -> Result<Self, BuildError> {
        self.install_goal(goal)?;
        Ok(self)
    }
}
