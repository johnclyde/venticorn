// Modified for Venticorn.
use crate::literal::Literal;

/// A conjunction of disjunctions with shared variable IDs. Rows are not
/// independently renumbered or sorted until they become prover clauses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cnf(Vec<Vec<Literal>>);

impl Cnf {
    pub fn true_value() -> Self {
        Self(vec![])
    }
    pub fn false_value() -> Self {
        Self(vec![vec![]])
    }
    pub fn from_literal(value: Literal) -> Self {
        Self::signed_literal(value, false)
    }
    pub(crate) fn signed_literal(value: Literal, negate: bool) -> Self {
        Self(value.into_literal_lists(negate))
    }
    pub fn and(mut self, other: Self) -> Self {
        self.0.extend(other.0);
        self
    }
    pub fn or(mut self, mut other: Self) -> Self {
        if self.0.is_empty() || other.0.is_empty() {
            return Self::true_value();
        }
        if self.0.len() == 1 && other.0.len() == 1 {
            self.0[0].append(&mut other.0[0]);
            return self;
        }
        let mut rows = Vec::new();
        for left in &self.0 {
            for right in &other.0 {
                let mut row = Vec::with_capacity(left.len() + right.len());
                row.extend_from_slice(left);
                row.extend_from_slice(right);
                rows.push(row);
            }
        }
        Self(rows)
    }
}

#[cfg(test)]
#[test]
fn distribution_preserves_shared_variables_and_row_order() {
    let lit = |s| Cnf::from_literal(Literal::parse(s));
    let a = lit("c0(x2)").and(lit("c1(x0)"));
    let b = lit("c2(x1)");
    assert_eq!(a.clone().or(Cnf::false_value()), a);
    assert_eq!(a.clone().and(Cnf::true_value()), a);
    assert_eq!(a.clone().or(Cnf::true_value()), Cnf::true_value());
    let actual = a.or(b);
    assert_eq!(
        actual.0,
        vec![
            vec![Literal::parse("c0(x2)"), Literal::parse("c2(x1)")],
            vec![Literal::parse("c1(x0)"), Literal::parse("c2(x1)")]
        ]
    );
}

impl IntoIterator for Cnf {
    type Item = Vec<Literal>;
    type IntoIter = std::vec::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}
