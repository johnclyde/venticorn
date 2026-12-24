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
    pub(super) fn apply(self, args: &[Term], result: TypeId) -> Result<Self, String> {
        self.try_map(&|head| head.apply_args(args.iter().cloned(), result))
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

    pub(super) fn compare(self, other: Self, positive: bool) -> Cnf {
        match (self, other) {
            (Self::Plain(a), Self::Plain(b)) => Cnf::from_literal(Literal::new(positive, a, b)),
            (Self::If(branch), other) | (other, Self::If(branch)) => {
                let (test, a, b) = *branch;
                match (test, a, b, other) {
                    (Guard::Literal(test), Self::Plain(a), Self::Plain(b), Self::Plain(t)) => {
                        Cnf::literal_if(
                            test,
                            Literal::new(positive, a, t.clone()),
                            Literal::new(positive, b, t),
                        )
                    }
                    (test, a, b, t) => {
                        test.select(a.compare(t.clone(), positive), b.compare(t, positive))
                    }
                }
            }
        }
    }
}
