// Modified for Venticorn.
//! Exact ground relations grouped by their unsigned clause.
use crate::clause::Clause;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Default)]
pub struct TruthTableSet {
    tables: HashMap<Clause, BTreeSet<Vec<bool>>>,
}

impl TruthTableSet {
    pub fn new() -> Self {
        Self::default()
    }

    /// Record the signs in the same order as the unsigned relations.
    pub fn insert(&mut self, clause: &Clause) -> bool {
        if clause.has_any_variable() {
            return false;
        }
        let (key, signs) = clause.extract_polarity();
        self.tables.entry(key).or_default().insert(signs)
    }
    pub fn contains(&self, clause: &Clause) -> bool {
        if clause.has_any_variable() {
            return false;
        }
        let (key, signs) = clause.extract_polarity();
        self.tables
            .get(&key)
            .is_some_and(|rows| rows.contains(&signs))
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn duplicate_rows_are_idempotent_and_distinct_signs_share_the_key() {
        let mut table = TruthTableSet::new();
        for s in [
            "c0 = c1 or c2 = c3",
            "c0 != c1 or c2 = c3",
            "c0 = c1 or c2 != c3",
        ] {
            let clause = Clause::parse(s);
            assert!(table.insert(&clause));
            assert!(!table.insert(&clause));
            assert!(table.contains(&clause));
        }
        assert_eq!(table.tables.len(), 1);
        assert_eq!(table.tables.values().next().unwrap().len(), 3);
    }
    use super::*;
    #[test]
    fn retain_exact_ground_evidence() {
        let mut table = TruthTableSet::new();
        assert!(table.insert(&Clause::parse("c0 or not c1")));
        assert!(table.contains(&Clause::parse("not c1 or c0")));
        assert!(!table.contains(&Clause::parse("c0 or c1")));
        assert!(!table.insert(&Clause::parse("c0 or not c1(x0)")));
        assert!(!table.contains(&Clause::parse("c0 or not c1(x0)")));
    }
}
