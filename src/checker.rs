//! Independent checking for concrete statements in a proof.
use crate::clause::Clause;

/// Ground facts for a single proof attempt. No search result or learned
/// clause is admissible as an initial fact.
#[derive(Clone, Default)]
pub struct Checker {
    facts: std::collections::HashSet<Clause>,
}

impl Checker {
    pub fn new() -> Self {
        Self::default()
    }

    /// Only known ground facts belong to the initial context.
    pub fn insert_clause(&mut self, clause: &Clause) -> bool {
        if clause.has_any_variable() {
            return false;
        }
        self.facts.insert(clause.clone());
        true
    }

    pub fn check_clause(&self, clause: &Clause) -> bool {
        self.facts.contains(clause)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn requires_a_known_ground_fact() {
        let mut checker = Checker::new();
        let fact = Clause::parse("c0 = c1");
        assert!(!checker.check_clause(&fact));
        assert!(checker.insert_clause(&fact));
        assert!(checker.check_clause(&fact));
        assert!(!checker.check_clause(&Clause::parse("c0 = c2")));
    }
}
