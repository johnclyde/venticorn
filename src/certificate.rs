// Modified for Venticorn.
//! Portable proof lines for independent replay under the negated goal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Certificate {
    pub proof: Vec<String>,
}
impl Certificate {
    pub fn new(proof: Vec<String>) -> Self {
        Self { proof }
    }
}
