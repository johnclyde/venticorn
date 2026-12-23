// Modified for Venticorn.
//! Signed relations between graph groups and the clauses that mention them.
use std::collections::{BTreeSet, HashMap};
use std::fmt;
use std::sync::Arc;

// Keep the universal index accessible under its previous import path.
pub use crate::generalization_set::{sub_invariant_term_cmp, GeneralizationSet as ClauseSet};

/// Each term has a unique id.
/// We never invent new terms. We only make copies of terms that the caller created and find
/// relationships between them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TermId(pub(crate) u32);

impl TermId {
    pub fn get(self) -> u32 {
        self.0
    }
}
impl fmt::Display for TermId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.get())
    }
}

// Each term belongs to a group.
// Terms that belong to the same group are equal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GroupId(pub(crate) u32);

impl std::str::FromStr for GroupId {
    type Err = &'static str;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let digits = s.strip_prefix("id").ok_or("missing group prefix")?;
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid group number");
        }
        digits.parse().map(Self).map_err(|_| "invalid group number")
    }
}
impl GroupId {
    pub fn get(self) -> u32 {
        self.0
    }
}
impl fmt::Display for GroupId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "id{}", self.get())
    }
}

/// A signed equality with canonically ordered endpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LiteralId {
    left: GroupId,
    right: GroupId,
    positive: bool,
}
impl LiteralId {
    pub fn new(a: GroupId, b: GroupId, positive: bool) -> Self {
        Self {
            left: a.min(b),
            right: a.max(b),
            positive,
        }
    }
    pub fn groups(self) -> [GroupId; 2] {
        [self.left, self.right]
    }
    pub fn positive(self) -> bool {
        self.positive
    }
}

/// Each group index shares the same immutable literal storage.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ClauseId(Arc<[LiteralId]>);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Normalization {
    True,
    False,
    Clause(ClauseId),
}

impl std::borrow::Borrow<[LiteralId]> for ClauseId {
    fn borrow(&self) -> &[LiteralId] {
        self.literals()
    }
}
impl ClauseId {
    pub fn new(mut literals: Vec<LiteralId>) -> Normalization {
        if literals.iter().any(|l| l.left == l.right && l.positive) {
            return Normalization::True;
        }
        literals.retain(|l| l.left != l.right);
        literals.sort_unstable();
        literals.dedup();
        if literals.is_empty() {
            return Normalization::False;
        }
        // Polarity is the last ordering field. Complementary relations
        // are adjacent after sorting and deduplication.
        if literals.windows(2).any(|p| p[0].groups() == p[1].groups()) {
            return Normalization::True;
        }
        Normalization::Clause(Self(literals.into()))
    }
    /// Deleting alternatives preserves canonical order and consistency.
    pub(crate) fn from_subset(literals: Vec<LiteralId>) -> Self {
        debug_assert!(!literals.is_empty());
        debug_assert!(literals.windows(2).all(|p| p[0].groups() < p[1].groups()));
        debug_assert!(literals.iter().all(|l| l.left < l.right));
        Self(literals.into())
    }
    pub fn literals(&self) -> &[LiteralId] {
        &self.0
    }
    fn groups(&self) -> impl Iterator<Item = GroupId> + '_ {
        self.0.iter().flat_map(|l| l.groups())
    }
}

#[derive(Clone, Default)]
pub struct GroundClauseSet {
    clauses: BTreeSet<ClauseId>,
    by_group: HashMap<GroupId, BTreeSet<ClauseId>>,
    by_literal: HashMap<LiteralId, BTreeSet<ClauseId>>,
}

impl GroundClauseSet {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn insert(&mut self, clause: ClauseId) -> bool {
        if !self.clauses.insert(clause.clone()) {
            return false;
        }
        for &lit in clause.literals() {
            self.by_literal
                .entry(lit)
                .or_default()
                .insert(clause.clone());
        }
        for group in clause.groups() {
            self.by_group
                .entry(group)
                .or_default()
                .insert(clause.clone());
        }
        true
    }
    /// Remove all memberships, including both endpoints of every relation.
    pub fn remove(&mut self, clause: &ClauseId) -> bool {
        if !self.clauses.remove(clause) {
            return false;
        }

        fn discard<K: Eq + std::hash::Hash>(
            index: &mut HashMap<K, BTreeSet<ClauseId>>,
            key: K,
            clause: &ClauseId,
        ) {
            if let std::collections::hash_map::Entry::Occupied(mut e) = index.entry(key) {
                e.get_mut().remove(clause);
                if e.get().is_empty() {
                    e.remove_entry();
                }
            }
        }
        for group in clause.groups() {
            discard(&mut self.by_group, group, clause);
        }
        for &lit in clause.literals() {
            discard(&mut self.by_literal, lit, clause);
        }
        true
    }
    /// Detach only clauses containing this exact signed relation.
    pub fn remove_literal(&mut self, literal: &LiteralId) -> BTreeSet<ClauseId> {
        let removed = self.by_literal.remove(literal).unwrap_or_default();
        self.detach(removed)
    }
    fn detach(&mut self, removed: BTreeSet<ClauseId>) -> BTreeSet<ClauseId> {
        for clause in &removed {
            let present = self.remove(clause);
            debug_assert!(present);
        }
        removed
    }
    /// Detach all clauses mentioning a group before its representative
    /// changes. The detached bucket is also the result, so no copy is needed.
    pub fn remove_group(&mut self, group: GroupId) -> BTreeSet<ClauseId> {
        let removed = self.by_group.remove(&group).unwrap_or_default();
        self.detach(removed)
    }
    /// Check the index in both directions and reject empty buckets.
    pub fn validate(&self) {
        for (lit, clauses) in &self.by_literal {
            assert!(!clauses.is_empty());
            for c in clauses {
                assert!(self.contains(c) && c.literals().contains(lit));
            }
        }
        for clause in &self.clauses {
            for lit in clause.literals() {
                assert!(self.by_literal[lit].contains(clause));
            }
            for group in clause.groups() {
                assert!(self.by_group[&group].contains(clause));
            }
        }
        for (&group, clauses) in &self.by_group {
            assert!(!clauses.is_empty());
            for c in clauses {
                assert!(self.contains(c) && c.groups().any(|g| g == group));
            }
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.clauses.len()
    }
    pub(crate) fn group_count(&self, g: GroupId) -> usize {
        self.by_group.get(&g).map_or(0, BTreeSet::len)
    }
    /// Find clauses differing in exactly one sign. Endpoints precede
    /// polarity in the ordering, so a flip cannot disturb canonical order.
    pub(crate) fn resolve(&self, key: &ClauseId, mut emit: impl FnMut(ClauseId)) {
        let literals = key.literals();
        debug_assert!(literals.len() > 1);
        let mut probe = Vec::new();
        for (i, lit) in literals.iter().enumerate() {
            let mut opposite = *lit;
            opposite.positive = !lit.positive;
            if !self.by_literal.contains_key(&opposite) {
                continue;
            }
            if probe.is_empty() {
                probe.extend_from_slice(literals);
            }
            probe[i] = opposite;
            if self.clauses.contains(probe.as_slice()) {
                let mut result = Vec::with_capacity(literals.len() - 1);
                result.extend_from_slice(&literals[..i]);
                result.extend_from_slice(&literals[i + 1..]);
                if !self.clauses.contains(result.as_slice()) {
                    emit(ClauseId::from_subset(result));
                }
            }
            probe[i] = *lit;
        }
    }
    pub fn contains(&self, clause: &ClauseId) -> bool {
        self.clauses.contains(clause)
    }
}

impl std::str::FromStr for LiteralId {
    type Err = &'static str;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let mut words = s.split_whitespace();
        match (words.next(), words.next(), words.next(), words.next()) {
            (Some(a), Some(op @ ("=" | "!=")), Some(b), None) => {
                Ok(Self::new(a.parse()?, b.parse()?, op == "="))
            }
            _ => Err("invalid relation"),
        }
    }
}
impl fmt::Display for LiteralId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let op = if self.positive { "=" } else { "!=" };
        write!(f, "{} {op} {}", self.left, self.right)
    }
}
impl std::str::FromStr for Normalization {
    type Err = &'static str;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let literals = s
            .split(" or ")
            .map(str::parse)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ClauseId::new(literals))
    }
}
impl fmt::Display for ClauseId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, l) in self.literals().iter().enumerate() {
            if i > 0 {
                write!(f, " or ")?;
            }
            write!(f, "{l}")?;
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    #[test]
    fn every_single_pivot_preserves_the_other_three_signs() {
        let row = |mask: usize| {
            let Normalization::Clause(c) = ClauseId::new(
                (0..4)
                    .map(|i| LiteralId::new(GroupId(0), GroupId(i + 1), mask & (1 << i) != 0))
                    .collect(),
            ) else {
                panic!()
            };
            c
        };
        for i in 0..16 {
            let mut all = GroundClauseSet::new();
            for j in 0..16 {
                let mut set = GroundClauseSet::new();
                assert!(set.insert(row(j)));
                let mut results = vec![];
                set.resolve(&row(i), |c| results.push(c));
                let diff = i ^ j;
                if diff.count_ones() == 1 {
                    let mut expected = row(i).literals().to_vec();
                    expected.remove(diff.trailing_zeros() as usize);
                    assert_eq!(results, vec![ClauseId::from_subset(expected)]);
                } else {
                    assert!(results.is_empty());
                }
                all.insert(row(j));
            }
            let mut derived = BTreeSet::new();
            all.resolve(&row(i), |c| {
                assert!(derived.insert(c));
            });
            assert_eq!(derived.len(), 4);
        }
    }

    #[test]
    #[should_panic]
    fn missing_right_hand_membership_is_detected() {
        let mut set = GroundClauseSet::new();
        set.insert(key("id0 = id1 or id2 = id3"));
        set.by_group.remove(&GroupId(1));
        set.validate();
    }
    #[test]
    fn detach_one_sign_without_losing_shared_groups() {
        let mut set = GroundClauseSet::new();
        let a = key("id1 = id2 or id1 = id3");
        let b = key("id2 = id1 or id1 != id4");
        let c = key("id1 != id2 or id1 = id3");
        for k in [&a, &b, &c] {
            assert!(set.insert(k.clone()));
            assert!(!set.insert(k.clone()));
        }
        set.validate();
        let l = "id2 = id1".parse().unwrap();
        assert_eq!(set.remove_literal(&l), BTreeSet::from([a, b]));
        assert!(set.remove_literal(&l).is_empty());
        assert!(set.contains(&c));
        set.validate();
        assert_eq!(set.remove_group(GroupId(1)), BTreeSet::from([c]));
        set.validate();
        assert!(set.by_literal.is_empty());
    }
    #[test]
    fn detach_every_clause_mentioning_a_group_exactly_once() {
        let mut set = GroundClauseSet::new();
        let a = key("id0 = id1 or id1 = id2");
        let b = key("id1 != id2");
        let c = key("id2 = id3");
        for k in [&a, &b, &c] {
            set.insert(k.clone());
        }
        let snapshot = set.clone();
        assert_eq!(set.remove_group(GroupId(1)), BTreeSet::from([a, b]));
        assert!(set.remove_group(GroupId(1)).is_empty());
        assert!(set.contains(&c));
        assert_eq!(set.clauses.len(), 1);
        assert_eq!(snapshot.clauses.len(), 3);
        snapshot.validate();
        set.validate();
    }
    #[test]
    fn removal_keeps_shared_groups_and_discards_unused_buckets() {
        let mut set = GroundClauseSet::new();
        let a = key("id0 = id1 or id1 != id2");
        let b = key("id2 = id3");
        set.insert(a.clone());
        set.insert(b.clone());
        set.validate();
        assert!(set.remove(&a));
        assert!(!set.remove(&a));
        set.validate();
        assert!(set.contains(&b));
        assert_eq!(set.by_group.len(), 2);
        assert!(set.remove(&b));
        set.validate();
        assert!(set.by_group.is_empty());
    }
    #[test]
    fn reflexive_relations_are_decided_before_indexing() {
        for (text, expected) in [
            ("id0 = id0 or id1 != id2", Normalization::True),
            ("id1 != id1 or id2 != id2", Normalization::False),
            (
                "id0 != id0 or id1 != id2",
                Normalization::Clause(key("id1 != id2")),
            ),
            ("id3 != id3 or id4 = id4", Normalization::True),
        ] {
            assert_eq!(text.parse::<Normalization>().unwrap(), expected);
        }
    }
    fn key(s: &str) -> ClauseId {
        let Normalization::Clause(key) = s.parse().unwrap() else {
            panic!("expected clause for {s}")
        };
        key
    }
    #[test]
    fn detect_complements_and_index_a_permutation_only_once() {
        assert_eq!(
            "id0 = id1 or id2 = id3 or id1 != id0"
                .parse::<Normalization>()
                .unwrap(),
            Normalization::True
        );
        let mut set = GroundClauseSet::new();
        assert!(set.insert(key("id0 = id1 or id2 = id1")));
        assert!(!set.insert(key("id1 = id2 or id1 = id0 or id1 = id0")));
        assert_eq!(set.by_group[&GroupId(1)].len(), 1);
        assert!(!set.contains(&key("id1 = id2 or id1 != id0")));
    }
    #[test]
    fn round_trip_canonical_group_clauses() {
        let Normalization::Clause(key) = "id3 != id1 or id4 = id2".parse().unwrap() else {
            panic!()
        };
        assert_eq!(key.to_string(), "id1 != id3 or id2 = id4");
        assert_eq!(
            key.to_string().parse::<Normalization>().unwrap(),
            Normalization::Clause(key)
        );
        for text in [
            "",
            "id = id1",
            "id+1 = id2",
            "id4294967296 = id1",
            "id1 != id2 or ",
            "id1 = id2 = id3",
        ] {
            assert!(text.parse::<Normalization>().is_err(), "{text}");
        }
    }
    #[test]
    fn reject_empty_and_collapse_repeated_alternatives() {
        let x = LiteralId::new(GroupId(0), GroupId(1), true);
        assert_eq!(ClauseId::new(vec![]), Normalization::False);
        assert_eq!(ClauseId::new(vec![x, x]), ClauseId::new(vec![x]));
    }
    use super::*;
    #[test]
    fn canonical_relations_do_not_lose_polarity() {
        let a = GroupId(3);
        let b = GroupId(2);
        let pos = LiteralId::new(a, b, true);
        assert_eq!(pos, LiteralId::new(b, a, true));
        assert_ne!(pos, LiteralId::new(b, a, false));
        assert_eq!(pos.groups(), [b, a]);
    }
}
