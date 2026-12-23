// Modified for Venticorn.
//! Exact ground relations grouped by their unsigned clause.
use crate::clause::Clause;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Default)]
pub struct TruthTableSet {
    tables: HashMap<Clause, BTreeSet<Vec<bool>>>,
}

/// Return the unique pivot of two rows over the same relations.
fn different_bit(a: &[bool], b: &[bool]) -> Option<usize> {
    if a.len() != b.len() {
        return None;
    }
    let mut differences = a.iter().zip(b).enumerate().filter(|(_, (x, y))| x != y);
    let (index, _) = differences.next()?;
    differences.next().is_none().then_some(index)
}

fn eliminate(key: &Clause, signs: &[bool], pivot: usize) -> Clause {
    let literals = key
        .literals
        .iter()
        .zip(signs)
        .enumerate()
        .filter(|(i, _)| *i != pivot)
        .map(|(_, (relation, &positive))| {
            let mut literal = relation.clone();
            literal.positive = positive;
            literal
        })
        .collect();
    Clause::new(literals)
}

impl TruthTableSet {
    pub fn new() -> Self {
        Self::default()
    }

    /// Return deductions only the first time a ground row is inserted.
    pub fn insert(&mut self, clause: &Clause) -> Vec<Clause> {
        if clause.has_any_variable() {
            return vec![];
        }
        let (key, signs) = clause.extract_polarity();
        use std::collections::hash_map::Entry;
        let mut entry = match self.tables.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert(BTreeSet::from([signs]));
                return vec![];
            }
            Entry::Occupied(entry) => entry,
        };
        if entry.get().contains(&signs) {
            return vec![];
        }
        let derived = entry
            .get()
            .iter()
            .filter_map(|row| different_bit(row, &signs))
            .map(|pivot| eliminate(entry.key(), &signs, pivot))
            .collect();
        entry.get_mut().insert(signs);
        derived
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
    fn report_all_new_resolvents_once() {
        let mut table = TruthTableSet::new();
        table.insert(&Clause::parse("c0 or not c1"));
        table.insert(&Clause::parse("not c0 or c1"));
        let both = Clause::parse("c0 or c1");
        let derived = table.insert(&both);
        assert_eq!(derived.len(), 2);
        for goal in ["c0", "c1"] {
            assert!(derived.contains(&Clause::parse(goal)));
        }
        assert!(table.insert(&both).is_empty());
    }
    #[test]
    fn preserve_survivor_signs_after_eliminating_an_equality() {
        let mut table = TruthTableSet::new();
        table.insert(&Clause::parse("c0 or not c1 or c2 = c3"));
        assert_eq!(
            table.insert(&Clause::parse("not c1 or c2 != c3 or c0")),
            vec![Clause::parse("not c1 or c0")]
        );
        assert!(table
            .insert(&Clause::parse("not c0 or c1 or c2 != c3"))
            .is_empty());
    }
    #[test]
    fn only_a_single_changed_sign_is_a_pivot() {
        assert_eq!(different_bit(&[], &[]), None);
        assert_eq!(different_bit(&[true], &[false, true]), None);
        for a in 0u8..16 {
            for b in 0u8..16 {
                let row = |n: u8| (0..4).map(|i| n & (1 << i) != 0).collect::<Vec<_>>();
                let expected =
                    ((a ^ b).count_ones() == 1).then_some((a ^ b).trailing_zeros() as usize);
                assert_eq!(different_bit(&row(a), &row(b)), expected);
            }
        }
    }
    #[test]
    fn duplicate_rows_are_idempotent_and_distinct_signs_share_the_key() {
        let mut table = TruthTableSet::new();
        for s in [
            "c0 = c1 or c2 = c3",
            "c0 != c1 or c2 = c3",
            "c0 = c1 or c2 != c3",
        ] {
            let clause = Clause::parse(s);
            table.insert(&clause);
            assert!(table.insert(&clause).is_empty());
            assert!(table.contains(&clause));
        }
        assert_eq!(table.tables.len(), 1);
        assert_eq!(table.tables.values().next().unwrap().len(), 3);
    }
    use super::*;
    #[test]
    fn retain_exact_ground_evidence() {
        let mut table = TruthTableSet::new();
        assert!(table.insert(&Clause::parse("c0 or not c1")).is_empty());
        assert!(table.contains(&Clause::parse("not c1 or c0")));
        assert!(!table.contains(&Clause::parse("c0 or c1")));
        assert!(table.insert(&Clause::parse("c0 or not c1(x0)")).is_empty());
        assert!(!table.contains(&Clause::parse("c0 or not c1(x0)")));
    }
}
