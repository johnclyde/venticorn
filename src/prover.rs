//! Shared search policy and compatibility imports for the saturation engine.
pub use crate::saturation::*;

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
