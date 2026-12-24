// Modified for Venticorn.
use super::{Literal, Term, TypeId};
use crate::cnf::Cnf;

/// A conditional can occur in either argument of another application.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Branching<T> {
    Plain(T),
    If(Box<(Guard, Self, Self)>),
}
/// A term with its outstanding choices. The same tree holds partially
/// assembled application spines while their arguments are converted.
pub(super) type ExtendedTerm = Branching<Term>;

impl<T> Branching<T> {
    pub(super) fn try_map<U>(
        self,
        f: &impl Fn(T) -> Result<U, String>,
    ) -> Result<Branching<U>, String> {
        Ok(match self {
            Self::Plain(x) => Branching::Plain(f(x)?),
            Self::If(branch) => {
                let (test, a, b) = *branch;
                Branching::If(Box::new((test, a.try_map(f)?, b.try_map(f)?)))
            }
        })
    }
}
impl<T: Clone> Branching<Vec<T>> {
    pub(super) fn append(self, arg: Branching<T>) -> Self {
        match (self, arg) {
            (Self::Plain(mut row), Branching::Plain(x)) => {
                row.push(x);
                Self::Plain(row)
            }
            (Self::Plain(row), Branching::If(branch)) => {
                let (test, a, b) = *branch;
                Self::If(Box::new((
                    test,
                    Self::Plain(row.clone()).append(a),
                    Self::Plain(row).append(b),
                )))
            }
            (Self::If(branch), arg) => {
                let (test, a, b) = *branch;
                Self::If(Box::new((test, a.append(arg.clone()), b.append(arg))))
            }
        }
    }
}
/// A quantified guard must be converted in both polarities before
/// distribution. Complementing a witness would change its meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Guard {
    Literal(Literal),
    Formula { positive: Cnf, negative: Cnf },
}

impl Guard {
    pub(super) fn select(self, yes: Cnf, no: Cnf) -> Cnf {
        match self {
            Self::Literal(test) => Cnf::cnf_if(test, yes, no),
            Self::Formula { positive, negative } => negative.or(yes).and(positive.or(no)),
        }
    }
}

impl ExtendedTerm {
    pub(super) fn into_plain(self) -> Result<Term, String> {
        match self {
            Self::Plain(t) => Ok(t),
            Self::If(_) => Err("expected a plain term, found a conditional".into()),
        }
    }

    /// The caller has resolved a nonempty argument list against the signature.
    pub(super) fn apply(self, args: &[Term], result: TypeId) -> Self {
        debug_assert!(!args.is_empty());
        match self {
            Self::Plain(head) => Self::Plain(head.apply_args(args.iter().cloned(), result)),
            Self::If(branch) => {
                let (guard, yes, no) = *branch;
                Self::If(Box::new((
                    guard,
                    yes.apply(args, result),
                    no.apply(args, result),
                )))
            }
        }
    }

    /// Distribute each argument as it becomes available. Keep the head
    /// first so that nested choices retain their evaluation order.
    pub(super) fn apply_branches(
        self,
        args: impl ExactSizeIterator<Item = Result<Self, String>>,
        ty: TypeId,
    ) -> Result<Self, String> {
        let mut parts = Branching::Plain(Vec::with_capacity(1 + args.len())).append(self);
        for arg in args {
            parts = parts.append(arg?);
        }
        parts.try_map(&|row| Term::from_spine(row, ty))
    }

    pub(super) fn predicate(self, negate: bool) -> Cnf {
        match self {
            Self::Plain(t) => Cnf::from_literal(Literal::from_signed_term(t, !negate)),
            Self::If(branch) => {
                let (guard, yes, no) = *branch;
                guard.select(yes.predicate(negate), no.predicate(negate))
            }
        }
    }

    fn compare_term(self, term: Term, positive: bool) -> Cnf {
        match self {
            Self::Plain(t) => Cnf::from_literal(Literal::new(positive, t, term)),
            Self::If(branch) => {
                let (test, a, b) = *branch;
                test.select(
                    a.compare_term(term.clone(), positive),
                    b.compare_term(term, positive),
                )
            }
        }
    }

    pub(super) fn compare(self, other: Self, positive: bool) -> Cnf {
        match (self, other) {
            (tree, Self::Plain(term)) | (Self::Plain(term), tree) => {
                tree.compare_term(term, positive)
            }
            (Self::If(branch), Self::If(rhs)) => {
                let (test, a, b) = *branch;
                if matches!((&test,&rhs.0),(Guard::Literal(x),Guard::Literal(y)) if x==y) {
                    let (_, c, d) = *rhs;
                    return test.select(a.compare(c, positive), b.compare(d, positive));
                }
                let other = Self::If(rhs);
                test.select(
                    a.compare(other.clone(), positive),
                    b.compare(other, positive),
                )
            }
        }
    }
}
