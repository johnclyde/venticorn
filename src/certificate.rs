// Modified for Venticorn.
//! Portable proof lines for independent replay under the negated goal.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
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

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn serialize_named_proof_lines_without_reinterpreting_them() {
        let cert = Certificate::new("∀ n".into(), vec!["x = y".into(), "quote \\".into()]);
        let value = serde_json::to_value(&cert).unwrap();
        assert_eq!(value["goal"], "∀ n");
        assert_eq!(value["proof"][0], "x = y");
        assert_eq!(serde_json::from_value::<Certificate>(value).unwrap(), cert);
        assert!(serde_json::from_str::<Certificate>(r#"{"proof":[]}"#).is_err());
    }
}
