//! Shared search policy and compatibility imports for the saturation engine.
pub use crate::saturation::*;
use std::fmt;

/// Select a search budget without exposing engine-specific limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProverMode {
    /// One foreground request.
    Interactive,
    /// Full library verification.
    Verification,
    /// A bounded attempt using premise advice.
    Guided,
    /// A cancellable time slice before returning control to the editor.
    EditorSlice,
    /// Shallow inferences only.
    Test,
}

/// Result of one search. Only success establishes the requested goal.
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum Outcome {
    /// The prover established the goal under the current assumptions.
    Success,
    /// No further eligible clauses remain in this search.
    Exhausted,
    /// The assumptions alone produced an unexpected contradiction.
    Inconsistent,
    /// An external stop request ended the search.
    Interrupted,
    /// The elapsed time budget expired.
    Timeout,
    /// A deterministic search limit was reached.
    Constrained,
    /// Legacy setup diagnostic for callers using the infallible setup methods.
    Error(String),
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Outcome::Success => write!(f, "Success"),
            Outcome::Exhausted => write!(f, "Exhausted"),
            Outcome::Inconsistent => write!(f, "Inconsistent"),
            Outcome::Interrupted => write!(f, "Interrupted"),
            Outcome::Timeout => write!(f, "Timeout"),
            Outcome::Constrained => write!(f, "Constrained"),
            Outcome::Error(error) => write!(f, "Error: {}", error),
        }
    }
}

impl Outcome {
    /// Only bounded misses allow a second attempt with all available premises.
    pub fn allows_full_retry(&self) -> bool {
        matches!(self, Self::Exhausted | Self::Constrained | Self::Timeout)
    }
}

#[test]
fn retry_only_search_misses() {
    for result in [Outcome::Exhausted, Outcome::Constrained, Outcome::Timeout] {
        assert!(result.allows_full_retry());
    }
    for result in [
        Outcome::Error("setup".into()),
        Outcome::Success,
        Outcome::Interrupted,
        Outcome::Inconsistent,
    ] {
        assert!(!result.allows_full_retry());
    }
}

/// A proof engine owns its normalization state. Its certificate is a
/// candidate until replayed in the original project and goal scope.
pub trait ProofEngine: Clone {
    fn add_fact(&mut self, fact: crate::fact::Fact) -> Result<(), String>;
    fn set_goal(&mut self, goal: &crate::goal::Goal) -> Result<(), String>;
    fn search(&mut self, mode: ProverMode) -> Outcome;
    fn make_cert(
        &self,
        project: &crate::project::Project,
        node: &crate::block::NodeCursor<'_>,
    ) -> Result<crate::certificate::Certificate, crate::checker::CheckError>;
}
