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

impl fmt::Display for TermId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

// Each term belongs to a group.
// Terms that belong to the same group are equal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GroupId(pub(crate) u32);

impl fmt::Display for GroupId {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.0)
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

impl ClauseId {
    pub fn new(mut literals: Vec<LiteralId>) -> Normalization {
        literals.sort_unstable();
        literals.dedup();
        if literals.is_empty() {
            return Normalization::False;
        }
        Normalization::Clause(Self(literals.into()))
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
}

impl GroundClauseSet {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn insert(&mut self, clause: ClauseId) -> bool {
        if !self.clauses.insert(clause.clone()) {
            return false;
        }
        for group in clause.groups() {
            self.by_group
                .entry(group)
                .or_default()
                .insert(clause.clone());
        }
        true
    }
    pub fn contains(&self, clause: &ClauseId) -> bool {
        self.clauses.contains(clause)
    }
}

#[cfg(test)]
mod tests {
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
