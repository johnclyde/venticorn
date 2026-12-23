// Modified for Venticorn.
//! Portable proof lines for independent replay under the negated goal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Certificate {
    /// Display name only. Replay must always use the selected source context.
    pub goal: String,
    pub proof: Vec<String>,
}
impl Certificate {
    pub fn new(goal: String, proof: Vec<String>) -> Self {
        Self { goal, proof }
    }
}
