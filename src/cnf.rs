// Modified for Venticorn.
use crate::clause::Clause;
use crate::literal::Literal;

/// A conjunction of disjunctions with shared variable IDs. Rows are not
/// independently renumbered or sorted until they become prover clauses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cnf(Vec<Vec<Literal>>);

impl std::fmt::Display for Cnf {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(b) = self.to_bool() {
            return write!(f, "{b}");
        }
        for (i, row) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(" and ")?;
            }
            for (j, lit) in row.iter().enumerate() {
                if j > 0 {
                    f.write_str(" or ")?;
                }
                write!(f, "{lit}")?;
            }
        }
        Ok(())
    }
}

impl Cnf {
    /// Rows keep source order until conversion to standalone clauses.
    pub fn validate(&self) {
        for (row, literals) in self.0.iter().enumerate() {
            for literal in literals {
                assert!(
                    literal.is_normalized(),
                    "reversed literal {literal} in row {row}"
                );
                literal.validate_type();
            }
        }
    }

    /// Read the compact clause notation used in prover tests. Within each
    /// row, disjunction binds more tightly than the row separator "and".
    #[cfg(test)]
    fn parse(text: &str) -> Self {
        Self::and_all(text.split(" and ").map(|row| {
            Self::or_all(row.split(" or ").map(|s| match s.trim() {
                "true" => Self::true_value(),
                "false" => Self::false_value(),
                lit => Self::from_literal(Literal::parse(lit)),
            }))
        }))
    }

    pub fn true_value() -> Self {
        Self(vec![])
    }
    pub fn false_value() -> Self {
        Self(vec![vec![]])
    }
    pub fn from_literal(value: Literal) -> Self {
        Self::signed_literal(value, false)
    }
    pub(crate) fn signed_literal(mut value: Literal, negate: bool) -> Self {
        value.positive ^= negate;
        if value.is_true_value() {
            Self::true_value()
        } else if value.is_false_value() {
            Self::false_value()
        } else {
            Self(vec![vec![value]])
        }
    }
    /// Both implications share the same literal guard.
    pub fn literal_if(test: Literal, yes: Literal, no: Literal) -> Self {
        Self::cnf_if(test, Self::from_literal(yes), Self::from_literal(no))
    }

    /// The condition is shared. Each branch may itself be a conjunction.
    pub fn cnf_if(test: Literal, yes: Self, no: Self) -> Self {
        if test.is_true_value() {
            return yes;
        }
        if test.is_false_value() {
            return no;
        }
        Self::from_literal(test.negate())
            .or(yes)
            .and(Self::from_literal(test).or(no))
    }

    pub fn to_bool(&self) -> Option<bool> {
        if self.0.is_empty() {
            Some(true)
        } else if self.0.iter().any(Vec::is_empty) {
            Some(false)
        } else {
            None
        }
    }

    pub fn is_literal(&self) -> bool {
        self.0.is_empty() || (self.0.len() == 1 && self.0[0].len() <= 1)
    }

    /// The only stored literal, excluding the empty conjunction and empty clause.
    fn single_literal(&self) -> Option<&Literal> {
        let [row] = self.0.as_slice() else {
            return None;
        };
        let [lit] = row.as_slice() else { return None };
        Some(lit)
    }

    /// A single signed predicate, excluding constants and binary equations.
    pub(crate) fn as_signed_term(&self) -> Option<(&crate::term::Term, bool)> {
        let lit = self.single_literal()?;
        lit.is_boolean().then_some((&lit.left, lit.positive))
    }

    /// Match a single predicate against its exact opposite at the same arguments.
    pub(crate) fn match_negated(&self, other: &Self) -> Option<(&crate::term::Term, bool)> {
        let (term, sign) = self.as_signed_term()?;
        let (other_term, other_sign) = other.as_signed_term()?;
        (sign != other_sign && term == other_term).then_some((term, sign))
    }

    /// Equivalence of formulas under the same fixed assignment.
    pub fn equals(self, other: Self) -> Self {
        self.compare(other, false)
    }

    pub fn not_equals(self, other: Self) -> Self {
        self.compare(other, true)
    }

    fn compare(self, other: Self, different: bool) -> Self {
        if let Some(a) = self.to_bool() {
            return if a ^ different { other } else { other.negate() };
        }
        if let Some(b) = other.to_bool() {
            return if b ^ different { self } else { self.negate() };
        }
        if let (Some((_, a)), Some((_, b))) = (self.as_signed_term(), other.as_signed_term()) {
            let left = self.into_literal().unwrap().left;
            let right = other.into_literal().unwrap().left;
            return Self::from_literal(Literal::new((a == b) ^ different, left, right));
        }
        let (na, nb) = (self.negate(), other.negate());
        if different {
            na.or(nb).and(self.or(other))
        } else {
            na.or(other).and(nb.or(self))
        }
    }

    /// Extract a guard without losing the distinction between true and false.
    pub fn into_literal(self) -> Option<Literal> {
        let mut rows = self.0;
        if rows.is_empty() {
            return Some(Literal::true_value());
        }
        if rows.len() != 1 {
            return None;
        }
        let mut row = rows.pop()?;
        match row.len() {
            0 => Some(Literal::false_value()),
            1 => row.pop(),
            _ => None,
        }
    }

    /// Define a Boolean term using the two independently lowered polarities
    /// of its body. Each implication owns its quantified variables.
    #[cfg(test)]
    pub(crate) fn define_predicate(
        term: crate::term::Term,
        positive: Self,
        negative: Self,
    ) -> Self {
        let on = Self::from_literal(Literal::positive(term.clone()));
        let off = Self::from_literal(Literal::negative(term));
        off.or(positive).and(on.or(negative))
    }

    /// Finish a formula only after all rows have been combined.
    pub(crate) fn into_clauses(self) -> Vec<Clause> {
        self.into_iter()
            .filter(|ls| !ls.iter().any(Literal::is_tautology))
            .map(Clause::new)
            .collect()
    }

    pub fn and_all(forms: impl IntoIterator<Item = Self>) -> Self {
        forms.into_iter().fold(Self::true_value(), Self::and)
    }

    pub fn or_all(forms: impl IntoIterator<Item = Self>) -> Self {
        forms.into_iter().fold(Self::false_value(), Self::or)
    }

    /// Propositional complement under a fixed assignment. Source formulas
    /// with binders require signed conversion before witnesses are allocated.
    pub fn negate(&self) -> Self {
        Self::or_all(
            self.0
                .iter()
                .map(|row| Self::and_all(row.iter().map(|lit| Self::from_literal(lit.negate())))),
        )
    }

    pub fn and(mut self, other: Self) -> Self {
        self.0.extend(other.0);
        self
    }
    pub fn or(mut self, mut other: Self) -> Self {
        if self.0.is_empty() || other.0.is_empty() {
            return Self::true_value();
        }
        // An empty disjunction contributes no literals to any product row.
        if self.0.len() == 1 && self.0[0].is_empty() {
            return other;
        }
        if other.0.len() == 1 && other.0[0].is_empty() {
            return self;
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

#[cfg(test)]
#[test]
fn guard_extraction_distinguishes_constants_from_compounds() {
    let a = Cnf::from_literal(Literal::parse("c0"));
    let b = Cnf::from_literal(Literal::parse("c1"));
    assert!(Cnf::true_value().into_literal().unwrap().is_true_value());
    assert!(Cnf::false_value().into_literal().unwrap().is_false_value());
    assert!(a.clone().and(b.clone()).into_literal().is_none());
    assert!(a.or(b).into_literal().is_none());
}

#[cfg(test)]
#[test]
fn guarded_literals_select_the_enabled_arm() {
    let a = Literal::parse("c0");
    let b = Literal::parse("c1");
    for (test, expected) in [(Literal::true_value(), &a), (Literal::false_value(), &b)] {
        assert_eq!(
            Cnf::literal_if(test, a.clone(), b.clone())
                .into_literal()
                .as_ref(),
            Some(expected)
        );
    }
}

#[cfg(test)]
#[test]
fn constant_guards_preserve_whole_disjunctions() {
    let a = Cnf::from_literal(Literal::parse("c2")).and(Cnf::from_literal(Literal::parse("c1")));
    let b = Cnf::from_literal(Literal::parse("c3")).or(Cnf::from_literal(Literal::parse("c4")));
    assert_eq!(Cnf::cnf_if(Literal::true_value(), a.clone(), b.clone()), a);
    assert_eq!(Cnf::cnf_if(Literal::false_value(), a.clone(), b.clone()), b);
    assert_eq!(Cnf::false_value().or(a.clone()), a);
}

#[cfg(test)]
#[test]
fn validation_distinguishes_ordered_clauses_from_raw_rows() {
    let mut row = vec![Literal::parse("c0 = c2"), Literal::parse("c1 = c2")];
    row.sort();
    let clause = crate::clause::Clause::new(row.clone());
    clause.validate();
    row.reverse();
    Cnf(vec![row.clone()]).validate();
    assert!(
        std::panic::catch_unwind(|| crate::clause::Clause { literals: row }.validate()).is_err()
    );
    let mut lit = Literal::parse("c0 = c1");
    lit.flip();
    assert!(std::panic::catch_unwind(|| lit.validate()).is_err());
}

#[cfg(test)]
#[test]
fn empty_connectives_are_dual_under_negation() {
    assert_eq!(Cnf::and_all([]).negate(), Cnf::false_value());
    assert_eq!(Cnf::or_all([]).negate(), Cnf::true_value());
    let lit = Cnf::from_literal(Literal::parse("not c1"));
    assert_eq!(lit.negate().negate(), lit);
}

#[cfg(test)]
#[test]
fn complement_distributes_over_all_four_pairs() {
    let input = Cnf::parse("x0 or x1 and x2 or x3");
    assert_eq!(
        input.negate(),
        Cnf::parse(
            "not x0 or not x2 and not x0 or not x3 and not x1 or not x2 and not x1 or not x3"
        )
    );
    assert_eq!(Cnf::parse("true and false"), Cnf::false_value());
    assert_eq!(Cnf::parse("false or true"), Cnf::true_value());
}

#[cfg(test)]
#[test]
fn comparison_respects_signs_and_constant_operands() {
    for (left, right) in [("x0", "not x1"), ("not x1", "x0")] {
        assert_eq!(
            Cnf::parse(left).equals(Cnf::parse(right)),
            Cnf::parse("x0 != x1")
        );
        assert_eq!(
            Cnf::parse(left).not_equals(Cnf::parse(right)),
            Cnf::parse("x0 = x1")
        );
    }
    for a in [false, true] {
        for b in [false, true] {
            let value = |v| {
                if v {
                    Cnf::true_value()
                } else {
                    Cnf::false_value()
                }
            };
            assert_eq!(value(a).equals(value(b)).to_bool(), Some(a == b));
            assert_eq!(value(a).not_equals(value(b)).to_bool(), Some(a != b));
        }
    }
    assert_eq!(
        Cnf::parse("x0 = x1").equals(Cnf::false_value()),
        Cnf::parse("x0 != x1")
    );
}

#[cfg(test)]
#[test]
fn comparisons_of_equations_keep_both_sides() {
    let a = Cnf::parse("x0 = x1");
    let b = Cnf::parse("x2 = x3");
    assert_eq!(
        a.clone().equals(b.clone()).to_string(),
        "x0 != x1 or x2 = x3 and x2 != x3 or x0 = x1"
    );
    assert_eq!(
        a.not_equals(b).to_string(),
        "x0 != x1 or x2 != x3 and x0 = x1 or x2 = x3"
    );
    for s in ["true", "false", "not x0 or x1 and x2"] {
        assert_eq!(Cnf::parse(s).to_string(), s);
    }
}

#[cfg(test)]
#[test]
fn signed_predicates_require_exactly_one_boolean_literal() {
    for (text, sign) in [("x0", true), ("not x0", false)] {
        let cnf = Cnf::parse(text);
        let (term, positive) = cnf.as_signed_term().unwrap();
        assert_eq!(term.to_string(), "x0");
        assert_eq!(positive, sign);
    }
    for text in [
        "true",
        "false",
        "x0 = x1",
        "x0 != x1",
        "x0 or x1",
        "x0 and x1",
    ] {
        assert_eq!(Cnf::parse(text).as_signed_term(), None);
    }
}

#[cfg(test)]
#[test]
fn complementary_predicates_require_matching_arguments_and_opposite_signs() {
    let value = Cnf::parse("c0(x0)");
    let other = value.negate();
    assert_eq!(value.match_negated(&other), value.as_signed_term());
    assert_eq!(other.match_negated(&value), other.as_signed_term());
    for wrong in [
        "c0(x0)",
        "not c0(x1)",
        "not c1(x0)",
        "not c0(x0) or c2",
        "not c0(x0) and c2",
        "true",
        "false",
    ] {
        assert!(value.match_negated(&Cnf::parse(wrong)).is_none());
    }
    let equation = Cnf::parse("c0 = c1");
    assert!(equation.match_negated(&equation.negate()).is_none());
}

#[cfg(test)]
#[test]
fn predicate_definition_keeps_both_directions() {
    let p = crate::term::Term::parse("c0");
    let body = Cnf::parse("c1 and c2");
    let def = Cnf::define_predicate(p, body.clone(), body.negate());
    assert_eq!(
        def,
        Cnf::parse("not c0 or c1 and not c0 or c2 and c0 or not c1 or not c2")
    );
}
