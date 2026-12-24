// Modified for Venticorn: Boolean-literal normalization soundness regressions.
use crate::acorn_type::AcornType;
use crate::acorn_value::{AcornValue, BinaryOp, FunctionApplication};
use crate::atom::{Atom, AtomId};
use crate::builder::BuildError;
use crate::clause::Clause;
use crate::display::DisplayClause;
#[cfg(test)]
use crate::environment::Environment;
use crate::fact::Fact;
use crate::literal::Literal;
#[cfg(test)]
use crate::module::ModuleId;
use crate::monomorphizer::Monomorphizer;
use crate::names::GlobalName;
#[cfg(test)]
use crate::names::LocalName;
use crate::normalization_map::{check_normalized_type, NormalizationMap};
use crate::proof_scope::ProofScope;
use crate::proof_step::{ProofStep, Truthiness};
use crate::proposition::MonomorphicProposition;
use crate::source::SourceType;
use crate::term::{Term, TypeId};
use std::collections::HashMap;
use std::sync::Arc;

pub use crate::normalization_map::NewConstantType;

mod extended_term;
use extended_term::{Branching, ExtendedTerm, Guard};

/// Negation belongs to the result of the whole predicate. In particular,
/// a negative argument cannot be turned into a negative application.
#[derive(Debug, PartialEq, Eq)]
struct SignedTerm {
    term: Term,
    negated: bool,
}

impl SignedTerm {
    fn compare(self, rhs: Self, different: bool) -> Literal {
        Literal::new(
            !(different ^ self.negated ^ rhs.negated),
            self.term,
            rhs.term,
        )
    }
}

mod conversion;
use conversion::Conversion;

#[derive(Debug)]
pub enum Normalization {
    /// A normalized value is a conjunction of clauses. Each clause is a
    /// disjunction of its literals. True is an empty list; false is one empty clause.
    Clauses(Vec<Clause>),

    // A user-visible error.
    Error(String),
}

impl Normalization {
    #[cfg(test)]
    fn into_result(self) -> Result<Vec<Clause>, String> {
        match self {
            Self::Clauses(clauses) => Ok(clauses),
            Self::Error(error) => Err(error),
        }
    }

    fn from_result(result: Result<Vec<Clause>, String>) -> Self {
        match result {
            Ok(clauses) => Self::Clauses(clauses),
            Err(error) => Self::Error(error),
        }
    }

    pub fn expect_clauses(self) -> Vec<Clause> {
        match self {
            Normalization::Clauses(clauses) => clauses,
            _ => panic!("expected clauses but got: {:?}", self),
        }
    }

    #[cfg(test)]
    fn and(self, other: Normalization) -> Normalization {
        Self::from_result(combine_clauses(self.into_result(), other.into_result()))
    }

    pub fn clauses(&self) -> Vec<&Clause> {
        match self {
            Normalization::Clauses(clauses) => clauses.iter().collect(),
            _ => vec![],
        }
    }
}

// A known false left branch absorbs later conversion errors; an earlier error
// still wins. Keep the same ordering for production and compatibility tests.
#[cfg(test)]
fn combine_clauses(
    left: Result<Vec<Clause>, String>,
    right: Result<Vec<Clause>, String>,
) -> Result<Vec<Clause>, String> {
    let mut clauses = left?;
    if clauses.iter().any(Clause::is_impossible) {
        return Ok(vec![Clause::impossible()]);
    }
    let mut other = right?;
    if other.iter().any(Clause::is_impossible) {
        return Ok(vec![Clause::impossible()]);
    }
    clauses.append(&mut other);
    Ok(clauses)
}

/// Exact normalized shape of a witness group within one normalizer.
/// Types matter even if simplification removed every use of a witness.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SyntheticKey {
    types: Vec<AcornType>,
    clauses: Vec<Clause>,
}

impl SyntheticKey {
    pub fn new(clauses: &[Clause], ids: &[AtomId], types: &[AcornType]) -> Result<Self, String> {
        if ids.is_empty() || ids.len() != types.len() {
            return Err("expected one type per witness".into());
        }
        // Keep the shared binder slots fixed when sorting conjuncts. Never
        // reorder the original clauses, which carry proof-step positions.
        let mut clauses: Vec<_> = Normalizer::generalize_witnesses(clauses, ids)?
            .into_iter()
            .map(|c| {
                let mut clause = Clause::new_without_normalizing_ids(c.literals);
                // Replacing a synthetic head can change the literal order.
                // Witness slots are shared, but the remaining universally
                // quantified variables are local to this conjunct.
                let mut slots: Vec<_> = (0..ids.len()).map(|i| i as AtomId).collect();
                for literal in &mut clause.literals {
                    literal.normalize_var_ids(&mut slots);
                }
                clause
            })
            .collect();
        clauses.sort_unstable_by(|a, b| a.literals.cmp(&b.literals));
        Ok(Self {
            types: types.to_vec(),
            clauses,
        })
    }
}

/// The clauses and symbols introduced together by one normalization.
/// Its concrete symbols remain distinct from the
/// symbols of any later normalization, including an identical statement.
#[derive(Debug)]
pub struct SyntheticDefinition {
    ids: Vec<AtomId>,
    clauses: Vec<Clause>,
}

impl std::fmt::Display for SyntheticDefinition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "witnesses {:?} satisfying ", self.ids)?;
        if self.clauses.is_empty() {
            return f.write_str("true");
        }
        for (i, clause) in self.clauses.iter().enumerate() {
            if i != 0 {
                f.write_str(" and ")?;
            }
            write!(f, "({clause})")?;
        }
        Ok(())
    }
}

impl SyntheticDefinition {
    pub fn ids(&self) -> &[AtomId] {
        &self.ids
    }
    /// One definition may expand into several clauses. They share the
    /// same existential witnesses, with universal variables local to each clause.
    pub fn clauses(&self) -> &[Clause] {
        &self.clauses
    }
}

#[derive(Clone, Default)]
struct WitnessIndex {
    by_id: HashMap<AtomId, Arc<SyntheticDefinition>>,
    by_shape: HashMap<SyntheticKey, Arc<SyntheticDefinition>>,
}

#[derive(Clone)]
pub(crate) struct NormalizedGoal {
    pub(crate) name: String,
    /// The negated conclusion, after splitting off any hypothesis.
    pub(crate) counterfactual: AcornValue,
    /// Whether a contradiction in the assumptions is acceptable.
    pub(crate) inconsistency_okay: bool,
}

#[derive(Clone)]
pub struct Normalizer {
    // Generic demands and facts share the exact immutable authority of this normalizer.
    monomorphizer: Monomorphizer,

    /// Types of the skolem functions produced
    /// Some of them are just constants, so we store an AcornType rather than a FunctionType
    synthetic_types: Vec<AcornType>,
    witnesses: WitnessIndex,
    // Closed functions can recur in a later fact or in the goal itself.
    // Keys and identities never cross this normalizer's lexical scope.
    closed_lambdas: Vec<(AcornValue, Term)>,
    // An abstraction over universal parameters is independent of the
    // clause-local variable numbers used to apply it.
    lifted_lambdas: Vec<(AcornValue, Term)>,

    map: NormalizationMap,
}

impl Normalizer {
    pub fn new() -> Normalizer {
        Self::with_scope(ProofScope::default())
    }

    pub(crate) fn with_scope(scope: ProofScope) -> Self {
        Normalizer {
            monomorphizer: Monomorphizer::with_scope(scope),
            synthetic_types: vec![],
            witnesses: WitnessIndex::default(),
            closed_lambdas: Vec::new(),
            lifted_lambdas: Vec::new(),
            map: NormalizationMap::new(),
        }
    }

    /// The monomorphizer is the authority for the facts available in this scope.
    pub(crate) fn proof_scope(&self) -> &ProofScope {
        self.monomorphizer.proof_scope()
    }

    // Return newly usable monomorphic facts without exposing mutable scope authority.
    #[cfg(test)]
    pub(crate) fn monomorphize_fact(&mut self, fact: Fact) -> Vec<MonomorphicProposition> {
        self.monomorphizer.add_fact(fact);
        self.monomorphizer.take_monomorphic()
    }

    pub(crate) fn monomorphize_for_value(&mut self, value: &AcornValue) -> Vec<Fact> {
        self.monomorphizer.add_monomorphs(value);
        self.monomorphizer.take_facts()
    }

    pub(crate) fn clause_source(
        &self,
        bindings: &crate::binding_map::BindingMap,
        clause: &Clause,
    ) -> std::result::Result<String, crate::code_gen_error::CodeGenError> {
        bindings.value_to_code(&self.denormalize(clause))
    }

    pub(crate) fn display_clause<'a>(&'a self, clause: &'a Clause) -> DisplayClause<'a> {
        DisplayClause {
            clause,
            normalizer: self,
        }
    }

    /// Check every literal and term against this normalizer's type state.
    /// Panics if a clause contains an invalid or inconsistent type ID.
    pub fn check_clause(&self, clause: &Clause) {
        self.map.check_clause(clause);
    }

    fn synthetic_value(index: AtomId, ty: AcornType) -> AcornValue {
        let name = GlobalName::synthetic(index);
        AcornValue::constant_named(name, vec![], ty)
    }

    /// Reserve the typed identity before its defining clauses are available.
    fn declare_synthetic_atom(&mut self, ty: AcornType) -> Result<AtomId, String> {
        let id = AtomId::try_from(self.synthetic_types.len())
            .map_err(|_| "too many skolem constants")?;
        check_normalized_type(&ty)?;
        self.map.add_type(&ty);
        self.synthetic_types.push(ty);
        Ok(id)
    }

    #[cfg(test)]
    fn new_synthetic_value(&mut self, ty: AcornType) -> Result<AcornValue, String> {
        let id = self.declare_synthetic_atom(ty.clone())?;
        Ok(Self::synthetic_value(id, ty))
    }

    /// Number of distinct normalized shapes and recorded witness identities.
    /// Bare skolemization does not provide clauses and creates no index entries.
    pub fn witness_counts(&self) -> (usize, usize) {
        (self.witnesses.by_shape.len(), self.witnesses.by_id.len())
    }

    /// Only use on a private rendering copy. A fresh local choice has a
    /// vacuous defining conjunction and must never enter the search state.
    pub(crate) fn arbitrary_for_proof(&mut self, ty: TypeId) -> Result<Term, String> {
        let signature = self.denormalize_type(ty)?.clone();
        if matches!(signature, AcornType::Empty) {
            return Err("cannot introduce an arbitrary value of the empty type".into());
        }
        let id = self.declare_synthetic_atom(signature)?;
        self.witnesses.by_id.insert(
            id,
            Arc::new(SyntheticDefinition {
                ids: vec![id],
                clauses: vec![],
            }),
        );
        Ok(Term::atom(ty, Atom::Synthetic(id)))
    }

    /// Retrieve a term type without trusting an ID from a proof trace.
    pub fn denormalize_type(&self, ty: TypeId) -> Result<&AcornType, String> {
        self.map
            .try_get_type(ty)
            .ok_or_else(|| format!("unknown type ID {ty}"))
    }

    /// The full signature includes the surrounding universal arguments.
    pub fn get_synthetic_type(&self, id: AtomId) -> Option<&AcornType> {
        self.synthetic_types.get(usize::from(id))
    }

    /// Look up the actual allocation, never another instance of the same shape.
    pub fn get_synthetic_info(&self, id: AtomId) -> Option<&SyntheticDefinition> {
        self.witnesses.by_id.get(&id).map(AsRef::as_ref)
    }

    /// The shape index includes every declared type, even for unused binders.
    /// A malformed query is distinct from a well-formed declaration with no premise.
    pub fn has_synthetic_definition(&self, value: &AcornValue) -> Result<bool, String> {
        Ok(self.find_exact_synthetic_info(value)?.is_some())
    }

    /// Match an existential declaration against a previously recorded group.
    /// Freshen the query on a scratch copy so lookup cannot add its own
    /// evidence or alter the identities of existing constants.
    pub fn find_exact_synthetic_info(
        &self,
        value: &AcornValue,
    ) -> Result<Option<&SyntheticDefinition>, String> {
        let AcornValue::Exists(types, _) = value else {
            return Ok(None);
        };
        if types.is_empty() || types.iter().any(|t| matches!(t, AcornType::Empty)) {
            return Ok(None);
        }
        // The query is already monomorphic. Only the symbol tables are
        // needed to interpret it. Keep the fact queue and witness indexes
        // out of the scratch context so a lookup cannot supply evidence.
        let mut scratch = Self {
            map: self.map.clone(),
            synthetic_types: self.synthetic_types.clone(),
            // The renderer expands existing function symbols in conditions.
            // Reuse their identities without supplying any witness evidence.
            closed_lambdas: self.closed_lambdas.clone(),
            lifted_lambdas: self.lifted_lambdas.clone(),
            ..Self::new()
        };
        // This existential is Boolean by construction. Lower it once without
        // indexing the query as another premise in the temporary context.
        value
            .validate()
            .map_err(|error| format!("validation error: {} while normalizing: {}", error, value))?;
        let (clauses, created) = scratch.lower_value(value, NewConstantType::Local)?;
        let start = created.start;
        if &scratch.synthetic_types[start..] != types.as_slice() {
            return Ok(None);
        }
        let ids = (start..scratch.synthetic_types.len())
            .map(AtomId::try_from)
            .collect::<std::result::Result<Vec<_>, _>>()
            .map_err(|_| "witness index overflow")?;
        let key = SyntheticKey::new(&clauses, &ids, types)?;
        Ok(self.witnesses.by_shape.get(&key).map(AsRef::as_ref))
    }

    /// Cover the requested witnesses once each, in order of first use.
    pub fn find_covering_synthetic_info(
        &self,
        ids: &[AtomId],
    ) -> Result<Vec<&SyntheticDefinition>, String> {
        let mut seen = std::collections::HashSet::new();
        let mut groups = Vec::new();
        for id in ids {
            let info = self
                .get_synthetic_info(*id)
                .ok_or_else(|| format!("no definition for witness {id}"))?;
            if seen.insert(info.ids[0]) {
                groups.push(info);
            }
        }
        Ok(groups)
    }

    /// Compatibility entry point for callers requesting a cover by ID.
    pub fn find_synthetic_info(&self, ids: &[AtomId]) -> Result<Vec<&SyntheticDefinition>, String> {
        self.find_covering_synthetic_info(ids)
    }

    /// Rebuild the defining conjunction while leaving its witness names
    /// internal. Each clause binds its own universal variables.
    pub fn denormalize_synthetics(&self, id: AtomId) -> Result<AcornValue, String> {
        let info = self
            .get_synthetic_info(id)
            .ok_or_else(|| format!("no definition for witness {id}"))?;
        let value = info
            .clauses()
            .iter()
            .map(|clause| self.denormalize(clause))
            .reduce(AcornValue::and)
            .unwrap_or(AcornValue::Bool(true));
        value.validate()?;
        Ok(value)
    }

    /// Recover an anonymous function exactly, without introducing a choice
    /// of another extensionally equal function in a higher-order claim.
    pub(crate) fn closed_lambda(&self, id: AtomId) -> Option<&AcornValue> {
        self.closed_lambdas
            .iter()
            .chain(&self.lifted_lambdas)
            .find_map(|(value, term)| (term.head == Atom::Synthetic(id)).then_some(value))
    }

    pub fn is_synthetic(&self, atom: &Atom) -> bool {
        matches!(atom, Atom::Synthetic(_))
    }

    /// The input should already have negations moved inwards.
    /// The stack must be entirely universal quantifiers.
    ///
    /// The value does *not* need to be in prenex normal form.
    /// I.e., it can still have quantifier nodes, either "exists" or "forall", inside of
    /// logical nodes, like "and" and "or".
    /// All negations must be moved inside quantifiers, though.
    ///
    /// In general I think converting to prenex seems bad. Consider:
    ///   forall(x, f(x)) & exists(y, g(y))
    /// If we convert to prenex, we get:
    ///   forall(x, exists(y, f(x) & g(y)))
    /// which skolemizes to
    ///   forall(x, f(x) & g(skolem(x)))
    /// But there's a redundant arg here. The simpler form is just
    ///   forall(x, f(x) & g(skolem()))
    /// which is what we get if we don't convert to prenex first.
    pub fn skolemize(
        &mut self,
        stack: &Vec<AcornType>,
        value: AcornValue,
    ) -> Result<AcornValue, String> {
        self.skolemize_with_ids(stack, value)
            .map(|(value, _)| value)
    }

    /// The allocation interval also covers witnesses introduced in either branch.
    /// Its exclusive end can be one beyond the maximum representable atom ID.
    fn skolemize_with_ids(
        &mut self,
        stack: &Vec<AcornType>,
        value: AcornValue,
    ) -> Result<(AcornValue, std::ops::Range<usize>), String> {
        let checkpoint = self.synthetic_types.len();
        match self.skolemize_inner(stack, value) {
            Ok(value) => Ok((value, checkpoint..self.synthetic_types.len())),
            Err(error) => {
                self.synthetic_types.truncate(checkpoint);
                Err(error)
            }
        }
    }

    /// Allocate at the binder so all callers use the same checked declaration path.
    fn skolemize_inner(
        &mut self,
        stack: &[AcornType],
        value: AcornValue,
    ) -> Result<AcornValue, String> {
        Ok(match value {
            AcornValue::ForAll(quants, subvalue) => {
                let mut new_stack = stack.to_vec();
                new_stack.extend(quants.clone());
                let new_subvalue = self.skolemize_inner(&new_stack, *subvalue)?;
                AcornValue::ForAll(quants, Box::new(new_subvalue))
            }

            AcornValue::Exists(quants, subvalue) => {
                AtomId::try_from(stack.len() + quants.len())
                    .map_err(|_| "too many bound variables")?;
                // The current stack will be the arguments for the skolem functions
                let mut args = vec![];
                for (i, univ) in stack.iter().enumerate() {
                    args.push(AcornValue::Variable(i as AtomId, univ.clone()));
                }

                // Find a replacement for each of the quantifiers.
                // Each one will be a skolem function applied to the current stack.
                let mut replacements = vec![];
                for quant in quants {
                    let skolem_type = AcornType::functional(stack.to_vec(), quant);
                    let id = self.declare_synthetic_atom(skolem_type.clone())?;
                    let skolem_fn = Self::synthetic_value(id, skolem_type);
                    let replacement = AcornValue::apply(skolem_fn, args.clone());
                    replacements.push(replacement);
                }

                // Replace references to the existential quantifiers
                let stack_size = stack.len() as AtomId;
                return self.skolemize_inner(
                    stack,
                    subvalue.bind_values(stack_size, stack_size, &replacements),
                );
            }

            AcornValue::Binary(BinaryOp::And, left, right) => {
                let left = self.skolemize_inner(stack, *left)?;
                let right = self.skolemize_inner(stack, *right)?;
                AcornValue::Binary(BinaryOp::And, Box::new(left), Box::new(right))
            }

            AcornValue::Binary(BinaryOp::Or, left, right) => {
                let left = self.skolemize_inner(stack, *left)?;
                let right = self.skolemize_inner(stack, *right)?;
                AcornValue::Binary(BinaryOp::Or, Box::new(left), Box::new(right))
            }

            // Acceptable terminal nodes for the skolemization algorithm
            AcornValue::Application(_)
            | AcornValue::Not(_)
            | AcornValue::Binary(_, _, _)
            | AcornValue::Variable(_, _)
            | AcornValue::Bool(_)
            | AcornValue::Constant(_) => value,

            _ => {
                return Err(format!(
                    "moving negation inwards should have eliminated this node: {:?}",
                    value
                ));
            }
        })
    }

    /// Constructs a new term from a function application
    /// Function applications that are nested like f(x)(y) are flattened to f(x, y)
    fn term_from_application(
        &self,
        application: &FunctionApplication,
        bindings: Option<&[Term]>,
    ) -> Result<Term, String> {
        let application_type = application.get_type();
        check_normalized_type(&application_type)?;
        let term_type = self.map.get_type_id(&application_type)?;
        let parts = application
            .iter_spine()
            .map(|part| self.bound_term(part, bindings))
            .collect::<Result<Vec<_>, _>>()?;
        Term::from_spine(parts, term_type)
    }

    /// Constructs a new term from an AcornValue
    /// Returns an error if it's inconvertible.
    /// Existing callers may supply a Boolean locality flag.
    pub fn term_from_value(
        &mut self,
        value: &AcornValue,
        policy: impl Into<NewConstantType>,
    ) -> Result<Term, String> {
        let policy = policy.into();
        self.register_value(value, policy)?;
        self.bound_term(value, None)
    }

    /// Decode a term using only previously registered constant identities.
    fn bound_term(&self, value: &AcornValue, bindings: Option<&[Term]>) -> Result<Term, String> {
        match value {
            AcornValue::Variable(i, var_type) => {
                check_normalized_type(var_type)?;
                let type_id = self.map.get_type_id(var_type)?;
                match bindings {
                    None => Ok(Term::atom(type_id, Atom::Variable(*i))),
                    Some(stack) => {
                        let t = stack.get(usize::from(*i)).ok_or_else(|| {
                            format!("unbound variable {i} at depth {}", stack.len())
                        })?;
                        if t.term_type != type_id {
                            return Err(format!("mistyped variable {i}, expected {var_type}"));
                        }
                        Ok(t.clone())
                    }
                }
            }
            AcornValue::Application(application) => {
                self.term_from_application(application, bindings)
            }
            AcornValue::Constant(c) => self.map.read_constant(&self.synthetic_types, c),
            AcornValue::Bool(true) => Ok(Term::new_true()),
            _ => Err(format!("Cannot convert {} to term", value)),
        }
    }
    pub(crate) fn register_value(
        &mut self,
        value: &AcornValue,
        policy: NewConstantType,
    ) -> Result<(), String> {
        self.map.add_from(&self.synthetic_types, value, policy)
    }

    /// Read a conditional in a term position without declaring symbols.
    /// An ordinary term is distinct from a malformed conditional.
    pub fn try_value_to_if_term(
        &self,
        value: &AcornValue,
        stack: &[Term],
    ) -> Result<Option<(Literal, Term, Term)>, String> {
        if !matches!(value, AcornValue::IfThenElse(..)) {
            return Ok(None);
        }
        let mut conversion = Conversion::proof(self);
        let Branching::If(branch) = conversion.term_with_bindings(value, stack)? else {
            return Ok(None);
        };
        let (Guard::Literal(test), a, b) = *branch else {
            return Err("expected a literal condition".into());
        };
        Ok(Some((test, a.into_plain()?, b.into_plain()?)))
    }

    /// Probe a plain operand without allocating witnesses. Unsupported structure
    /// can be handled by the caller, while ill-typed bindings remain errors.
    fn try_plain_term(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Option<Term>, String> {
        if value.is_term() {
            self.bound_term(value, bindings).map(Some)
        } else {
            Ok(None)
        }
    }

    /// At a Boolean equality boundary a negation flips the sign of
    /// the comparison. A negated term inside an application cannot be
    /// moved out this way.
    fn try_comparison_term(
        &self,
        mut value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Option<SignedTerm>, String> {
        let mut negated = false;
        while let AcornValue::Not(inner) = value {
            negated = !negated;
            value = inner;
        }
        match value {
            AcornValue::Bool(b) => Ok(Some(SignedTerm {
                term: Term::new_true(),
                negated: negated ^ !b,
            })),
            _ => Ok(self
                .try_plain_term(value, bindings)?
                .map(|term| SignedTerm { term, negated })),
        }
    }

    /// An unsupported shape can still be converted as a formula. A missing
    /// binding or malformed term must retain its original diagnostic.
    fn try_bound_literal(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Option<Literal>, String> {
        if let AcornValue::Binary(op @ (BinaryOp::Equals | BinaryOp::NotEquals), left, right) =
            value
        {
            let Some(a) = self.try_comparison_term(left, bindings)? else {
                return Ok(None);
            };
            let Some(b) = self.try_comparison_term(right, bindings)? else {
                return Ok(None);
            };
            return Ok(Some(a.compare(b, matches!(op, BinaryOp::NotEquals))));
        }
        Ok(self
            .try_comparison_term(value, bindings)?
            .map(|v| Literal::from_signed_term(v.term, !v.negated)))
    }

    #[cfg(test)]
    fn bound_literal(
        &self,
        value: &AcornValue,
        bindings: Option<&[Term]>,
    ) -> Result<Literal, String> {
        self.try_bound_literal(value, bindings)?
            .ok_or_else(|| format!("Cannot convert {value} to literal"))
    }

    fn validate_statement(value: &AcornValue) -> Result<(), String> {
        value.validate()?;
        if !value.is_bool_type() {
            return Err("expected a Boolean proof statement".into());
        }
        Ok(())
    }

    /// Decode an evaluated proof condition with no authority to declare symbols.
    pub(crate) fn proof_condition(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        Self::validate_statement(value)?;
        Conversion::proof(self).clauses(value)
    }

    /// Sort for matching, without removing duplicate or reflexive literals.
    pub(crate) fn proof_clauses(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        Self::validate_statement(value)?;
        Ok(Conversion::proof(self)
            .cnf(value)?
            .into_iter()
            .map(|mut literals| {
                literals.sort();
                Clause { literals }
            })
            .collect())
    }

    /// Read a universally quantified disjunction without allocating new names.
    /// Preserve source order, duplicate occurrences and bound variable slots.
    pub fn clause_from_value(&self, value: &AcornValue) -> Result<Clause, String> {
        value.validate()?;
        if !value.is_bool_type() {
            return Err("a clause must be Boolean".into());
        }
        let mut clauses = Conversion::proof(self).cnf(value)?.into_iter();
        if clauses.len() != 1 {
            return Err("expected a single clause".into());
        }
        Ok(Clause {
            literals: clauses.next().unwrap(),
        })
    }

    /// Split a checked conjunction into source clauses without simplifying
    /// their literal positions. Each conjunct may bind its own variables.
    pub fn clauses_from_value(&self, value: &AcornValue) -> Result<Vec<Clause>, String> {
        Self::validate_statement(value)?;
        Ok(Conversion::proof(self)
            .cnf(value)?
            .into_iter()
            .map(|literals| Clause { literals })
            .collect())
    }

    /// Reserve the existential prefix in allocation order. The remaining
    /// variables are universal within their respective clauses.
    pub fn generalize_witnesses(clauses: &[Clause], ids: &[AtomId]) -> Result<Vec<Clause>, String> {
        let symbols: Vec<_> = ids.iter().copied().map(Atom::Synthetic).collect();
        let prefix = crate::atom::VariablePrefix::new(&symbols)?;
        clauses
            .iter()
            .map(|clause| clause.with_variable_prefix(&prefix).map_err(str::to_owned))
            .collect()
    }

    fn rollback_synthetics(&mut self, start: usize) {
        self.synthetic_types.truncate(start);
        self.lifted_lambdas.retain(
            |(_, term)| matches!(term.head, Atom::Synthetic(id) if usize::from(id) < start),
        );
        self.closed_lambdas.retain(
            |(_, term)| matches!(term.head, Atom::Synthetic(id) if usize::from(id) < start),
        );
    }

    /// Use the same lowering and witness allocation order for facts and queries.
    fn lower_value(
        &mut self,
        value: &AcornValue,
        policy: NewConstantType,
    ) -> Result<(Vec<Clause>, std::ops::Range<usize>), String> {
        // Preserve the original names and residual types even when lowering
        // drops an unused argument or expands a partial application.
        self.register_value(value, policy)?;
        // Reduce explicit calls before comparison introduces new arguments.
        // Conversion reduces calls introduced by pointwise comparison in scope.
        let expanded;
        let value = if value.contains_lambda() {
            expanded = value.clone().expand_lambdas(0);
            &expanded
        } else {
            value
        };
        // Lower choices only once their surrounding binders are in scope.
        let start = self.synthetic_types.len();
        let result = Conversion::new(self).fact_clauses(value);
        match result {
            Ok(clauses) => Ok((clauses, start..self.synthetic_types.len())),
            Err(error) => {
                self.rollback_synthetics(start);
                Err(error)
            }
        }
    }

    /// Publish only a complete group of newly declared witnesses. A bare
    /// skolemization may have allocated older identities without definitions.
    fn define_synthetic_atoms(
        &mut self,
        created: std::ops::Range<usize>,
        clauses: &[Clause],
    ) -> Result<(), String> {
        if created.is_empty() || created.end != self.synthetic_types.len() {
            return Err("expected the latest synthetic declarations".into());
        }
        let ids = created
            .clone()
            .map(AtomId::try_from)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| "witness index overflow")?;
        if ids.iter().any(|id| self.witnesses.by_id.contains_key(id)) {
            return Err("synthetic atom already defined".into());
        }
        let key = SyntheticKey::new(clauses, &ids, &self.synthetic_types[created])?;
        let info = Arc::new(SyntheticDefinition {
            ids,
            clauses: clauses.to_vec(),
        });
        for id in info.ids() {
            self.witnesses.by_id.insert(*id, Arc::clone(&info));
        }
        self.witnesses.by_shape.entry(key).or_insert(info);
        Ok(())
    }

    /// Converts a value to CNF, then to clauses.
    /// Does not handle the "definition" sorts of values.
    fn convert_then_normalize(
        &mut self,
        value: &AcornValue,
        policy: NewConstantType,
    ) -> Result<Vec<Clause>, String> {
        let (clauses, created) = self.lower_value(value, policy)?;
        if !created.is_empty() {
            let start = created.start;
            if let Err(error) = self.define_synthetic_atoms(created, &clauses) {
                self.rollback_synthetics(start);
                return Err(error);
            }
        }
        Ok(clauses)
    }

    // Compatibility facade for callers inspecting normalized values directly.
    pub fn normalize(&mut self, value: &AcornValue, local: bool) -> Normalization {
        Normalization::from_result(self.normalize_value(value, local))
    }

    /// Validate a Boolean value before lowering it to clauses. When both
    /// sides of a function equality are terms, retain the equality itself
    /// for higher-order uses as well as its pointwise expansion.
    pub fn normalize_value(
        &mut self,
        value: &AcornValue,
        policy: impl Into<NewConstantType>,
    ) -> Result<Vec<Clause>, String> {
        let policy = policy.into();
        // Validate every value before transformations inspect application or match types.
        if let Err(error) = value.validate() {
            return Err(format!(
                "validation error: {} while normalizing: {}",
                error, value
            ));
        }
        if !value.is_bool_type() {
            return Err(format!(
                "normalization requires a Boolean value, got {}",
                value.get_type()
            ));
        }
        let mut clauses = self.convert_then_normalize(value, policy)?;
        if let AcornValue::Binary(BinaryOp::Equals, left, right) = value {
            // In f(a, x) = g(b, x), neither side records the residual type of
            // f(a) or g(b). Keep the typed equality for higher-order uses.
            if left.get_type().is_functional() && left.is_term() && right.is_term() {
                let literal =
                    Literal::equals(self.bound_term(left, None)?, self.bound_term(right, None)?);
                if !literal.is_tautology() {
                    clauses.push(Clause::new(vec![literal]));
                }
            }
        }
        Ok(clauses)
    }

    /// Lower hypotheses before the negated conclusion so both participate
    /// in the same stream of generic specialization requests.
    pub(crate) fn normalize_goal(
        &mut self,
        goal: &crate::goal::Goal,
    ) -> Result<(NormalizedGoal, Vec<ProofStep>), BuildError> {
        if goal.has_generic() {
            return Err(BuildError::new(
                goal.range(),
                "cannot prove a goal with unresolved generic metadata",
            ));
        }
        let prop = &goal.proposition;
        let (hypothesis, counterfactual) = prop.value.clone().negate_goal();
        let mut steps = Vec::new();
        if let Some(value) = hypothesis {
            self.append_fact(
                Fact::new(prop.with_value(value), Truthiness::Hypothetical),
                &mut steps,
            )?;
        }
        let mut negated = prop.with_value(counterfactual.clone());
        negated.source = prop.source.as_negated_goal();
        self.append_fact(Fact::new(negated, Truthiness::Counterfactual), &mut steps)?;
        Ok((
            NormalizedGoal {
                name: goal.name.clone(),
                counterfactual,
                inconsistency_okay: goal.inconsistency_okay,
            },
            steps,
        ))
    }

    /// Return a complete batch for this fact, including specializations it triggers.
    pub fn normalize_fact(&mut self, fact: Fact) -> Result<Vec<ProofStep>, BuildError> {
        let mut steps = Vec::new();
        self.append_fact(fact, &mut steps)?;
        Ok(steps)
    }

    /// Accumulate in caller-owned storage when lowering a sequence of facts.
    pub(crate) fn append_fact(
        &mut self,
        fact: Fact,
        steps: &mut Vec<ProofStep>,
    ) -> Result<(), BuildError> {
        self.append_with_demand(fact, steps, true)
    }

    /// During project search, register library statements without using
    /// their concrete mentions as seeds. Local hypotheses and goals still
    /// request instances, including transitive dependencies of definitions.
    pub(crate) fn search_fact(&mut self, fact: Fact) -> Result<Vec<ProofStep>, BuildError> {
        let mut steps = Vec::new();
        self.append_search_fact(fact, &mut steps)?;
        Ok(steps)
    }

    pub(crate) fn append_search_fact(
        &mut self,
        fact: Fact,
        steps: &mut Vec<ProofStep>,
    ) -> Result<(), BuildError> {
        let demand = fact.truthiness() != Some(Truthiness::Factual);
        self.append_with_demand(fact, steps, demand)
    }

    fn append_with_demand(
        &mut self,
        fact: Fact,
        steps: &mut Vec<ProofStep>,
        demand: bool,
    ) -> Result<(), BuildError> {
        let range = fact.source().range;
        if let Some(value) = self.register_definition_alias(&fact) {
            // The two terms now have the same atom. The concrete member can
            // still trigger specializations of generic laws already in scope.
            if demand {
                self.monomorphizer.add_monomorphs(value);
            }
        } else {
            self.monomorphizer.insert_fact(fact, demand);
        }
        let propositions = self.monomorphizer.take_monomorphic();
        self.append_propositions(propositions.into_iter().map(Ok), steps)
            .map_err(|message| BuildError::new(range, message))
    }

    // Refused optimizations still lower their original equality with its provenance.
    fn register_definition_alias<'a>(&mut self, fact: &'a Fact) -> Option<&'a AcornValue> {
        let (generic, implementation) =
            fact.normalization_alias(self.monomorphizer.proof_scope())?;
        self.map
            .alias_monomorph_to_constant(generic.clone(), implementation)
            .ok()?;
        Some(&fact.as_proposition()?.value)
    }

    fn append_propositions(
        &mut self,
        propositions: impl IntoIterator<Item = Result<MonomorphicProposition, String>>,
        steps: &mut Vec<ProofStep>,
    ) -> Result<(), String> {
        for proposition in propositions {
            self.normalize_monomorphic_steps(proposition?, steps)?;
        }
        Ok(())
    }

    // Keep the successfully converted prefix, stopping at the first error.
    // Each individual fact still appends atomically after its conversion succeeds.
    #[cfg(test)]
    pub(crate) fn append_facts(
        &mut self,
        facts: impl IntoIterator<Item = Fact>,
        steps: &mut Vec<ProofStep>,
    ) -> Result<(), String> {
        self.append_propositions(
            facts.into_iter().filter_map(|fact| {
                fact.into_proposition().map(|(proposition, _)| {
                    proposition
                        .into_monomorphic()
                        .map_err(|_| "cannot normalize unresolved proposition metadata".to_string())
                })
            }),
            steps,
        )
    }

    // Compatibility wrapper for callers requesting a fresh collection.
    pub fn normalize_monomorphic_fact(&mut self, fact: Fact) -> Result<Vec<ProofStep>, String> {
        let mut steps = vec![];
        self.append_monomorphic_fact(fact, &mut steps)?;
        Ok(steps)
    }

    // A monomorphic fact retains its original source and truthiness on every emitted step.
    // Append only after conversion succeeds, preserving the caller's existing steps on error.
    pub fn append_monomorphic_fact(
        &mut self,
        fact: Fact,
        steps: &mut Vec<ProofStep>,
    ) -> Result<(), String> {
        if self.register_definition_alias(&fact).is_some() {
            return Ok(());
        }
        // Membership statements have no Boolean clause and cannot grant authority.
        let Some((proposition, _)) = fact.into_proposition() else {
            return Ok(());
        };
        let proposition = proposition
            .into_monomorphic()
            .map_err(|_| "cannot normalize unresolved proposition metadata".to_string())?;
        self.normalize_monomorphic_steps(proposition, steps)
    }

    fn normalize_monomorphic_steps(
        &mut self,
        proposition: MonomorphicProposition,
        steps: &mut Vec<ProofStep>,
    ) -> Result<(), String> {
        let truthiness = proposition.truthiness();
        let local = truthiness != Truthiness::Factual;
        let clauses = self.normalize_value(proposition.value(), local)?;
        let defined = match &proposition.source().source_type {
            _ if clauses.iter().all(Clause::is_impossible) => None,
            SourceType::ConstantDefinition(value, _) => {
                Some(self.bound_term(value, None)?.get_head().clone())
            }
            _ => None,
        };
        steps.extend(clauses.into_iter().map(|clause| {
            // A false definition supplies no defined-atom shortcut, as before.
            let defined = if clause.is_impossible() {
                None
            } else {
                defined
            };
            ProofStep::assumption_from_monomorphic(&proposition, clause, defined)
        }));
        Ok(())
    }

    /// Collect free variable types in first-use order. Proof choices are
    /// already named Skolem constants and never take up a binder slot.
    fn denormalize_atom(
        &self,
        atom_type: TypeId,
        atom: &Atom,
        var_types: &mut Vec<AcornType>,
    ) -> AcornValue {
        let acorn_type = self.map.get_type(atom_type).clone();
        match atom {
            Atom::True => AcornValue::Bool(true),
            Atom::GlobalConstant(i) => {
                let name = self.map.name_for_global_id(*i).clone();
                AcornValue::constant_named(name, vec![], acorn_type)
            }
            Atom::LocalConstant(i) => {
                let name = self.map.name_for_local_id(*i).clone();
                AcornValue::constant_named(name, vec![], acorn_type)
            }
            Atom::Monomorph(i) => AcornValue::Constant(self.map.get_monomorph(*i).clone()),
            Atom::Variable(i) => {
                let index = *i as usize;
                if index < var_types.len() {
                    assert_eq!(var_types[index], acorn_type);
                } else if index == var_types.len() {
                    var_types.push(acorn_type.clone());
                } else {
                    panic!("variable index out of order");
                }
                AcornValue::Variable(*i, acorn_type)
            }
            Atom::Synthetic(i) => {
                let acorn_type = self.synthetic_types[*i as usize].clone();
                Self::synthetic_value(*i, acorn_type)
            }
        }
    }

    fn denormalize_term(&self, term: &Term, var_types: &mut Vec<AcornType>) -> AcornValue {
        let head = self.denormalize_atom(term.head_type, &term.head, var_types);
        let args: Vec<_> = term
            .args
            .iter()
            .map(|t| self.denormalize_term(t, var_types))
            .collect();
        AcornValue::apply(head, args)
    }

    fn denormalize_literal(&self, literal: &Literal, var_types: &mut Vec<AcornType>) -> AcornValue {
        let left = self.denormalize_term(&literal.left, var_types);
        if literal.right.is_true() {
            if literal.positive {
                return left;
            } else {
                return AcornValue::Not(Box::new(left));
            }
        }
        let right = self.denormalize_term(&literal.right, var_types);
        if literal.positive {
            AcornValue::equals(left, right)
        } else {
            AcornValue::not_equals(left, right)
        }
    }

    /// Converts backwards, from a clause to a value.
    /// Bind all remaining free variables with one universal quantifier.
    /// Skolem witnesses retain their reserved module for diagnostic rendering.
    pub fn denormalize(&self, clause: &Clause) -> AcornValue {
        if clause.is_impossible() {
            return AcornValue::Bool(false);
        }
        let mut var_types = vec![];
        let disjunction = clause
            .literals
            .iter()
            .map(|literal| self.denormalize_literal(literal, &mut var_types))
            .reduce(AcornValue::or)
            .expect("nonempty clause");
        AcornValue::forall(var_types, disjunction)
    }

    pub fn atom_str(&self, atom: &Atom) -> String {
        match atom {
            Atom::True => "true".to_string(),
            Atom::GlobalConstant(i) => self.map.name_for_global_id(*i).to_string(),
            Atom::LocalConstant(i) => self.map.name_for_local_id(*i).to_string(),
            Atom::Monomorph(i) => self.map.get_monomorph(*i).to_string(),
            Atom::Variable(i) => format!("x{}", i),
            Atom::Synthetic(i) => format!("s{}", i),
        }
    }

    /// When you denormalize and renormalize a clause, you should get the same thing.
    #[cfg(test)]
    fn check_denormalize_renormalize(&mut self, clause: &Clause) {
        let denormalized = self.denormalize(clause);
        denormalized
            .validate()
            .expect("denormalized clause should validate");
        let renormalized = self.normalize(&denormalized, true).expect_clauses();
        if let AcornValue::Binary(BinaryOp::Equals, left, right) = &denormalized {
            if left.get_type().is_functional() && left.is_term() && right.is_term() {
                // The typed equality supplements the pointwise clauses. Require
                // the original literal as well as its independent expansion.
                let expanded = denormalized.replace_function_equality(0);
                let mut expected = self.normalize(&expanded, true).expect_clauses();
                expected.push(clause.clone());
                assert_eq!(renormalized, expected, "after converting {denormalized}");
                return;
            }
        }
        if renormalized.len() != 1 {
            println!("original clause: {}", clause);
            println!("denormalized: {}", denormalized);
            for (i, clause) in renormalized.iter().enumerate() {
                println!("renormalized[{}]: {}", i, clause);
            }
            panic!("expected 1 clause, got {}", renormalized.len());
        }
        assert_eq!(clause, &renormalized[0], "after converting {denormalized}");
    }

    #[cfg(test)]
    fn check_value(&mut self, value: &AcornValue, expected: &[&str]) {
        let actual = self.normalize(value, true).expect_clauses();
        if actual.len() != expected.len() {
            panic!(
                "expected {} clauses, got {}:\n{}",
                expected.len(),
                actual.len(),
                actual
                    .iter()
                    .map(|c| format!("{}", c))
                    .collect::<Vec<String>>()
                    .join("\n")
            );
        }
        for (i, clause) in actual.iter().enumerate() {
            self.check_denormalize_renormalize(clause);
            let c = DisplayClause {
                clause,
                normalizer: self,
            };
            let a = c.to_string();
            if a != expected[i] {
                panic!("expected clause {} to be:\n{}\ngot:\n{}", i, expected[i], a);
            }
        }
    }

    // Checks a theorem
    #[cfg(test)]
    pub fn check(&mut self, env: &Environment, name: &str, expected: &[&str]) {
        let val = match env.nodes.iter().find_map(|node| {
            let (theorem_name, value) = node.as_theorem()?;
            (theorem_name == name).then_some(value)
        }) {
            Some(val) => val,
            None => panic!("no value named {}", name),
        };
        self.check_value(val, expected);
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod ownership_tests {
    use super::*;
    use crate::acorn_type::{TypeParam, Typeclass};
    use crate::proof_step::Truthiness;
    use crate::proposition::Source;

    #[test]
    fn cloned_pending_facts_retain_exact_membership_and_denial_authority() {
        let class = Typeclass {
            module_id: crate::module::ModuleId(2),
            name: "Marked".into(),
        };
        let formal = AcornType::Variable(TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        });
        let data = AcornType::Data(
            crate::acorn_type::Datatype::new(crate::module::ModuleId(3), "Item".into()),
            vec![],
        );
        let generic = AcornValue::constant(
            crate::module::ModuleId(2),
            "choose".into(),
            vec![formal.clone()],
            AcornType::functional(vec![formal.clone()], formal.clone()),
        );
        let argument = AcornValue::Variable(0, formal.clone());
        let law = AcornValue::forall(
            vec![formal],
            AcornValue::equals(AcornValue::apply(generic, vec![argument.clone()]), argument),
        );
        let fact = Fact::new(
            crate::proposition::Proposition::new(law, Source::mock()),
            Truthiness::Factual,
        );
        let demand = AcornValue::constant(
            crate::module::ModuleId(2),
            "choose".into(),
            vec![data.clone()],
            AcornType::functional(vec![data.clone()], data),
        );
        let mut scope = ProofScope::default();
        scope.record_instance(crate::module::ModuleId(3), "Item", &class);
        let mut denied = scope.clone();
        denied.deny_instance(crate::module::ModuleId(3), "Item", &class);
        let mut allowed = Normalizer::with_scope(scope);
        assert!(allowed.monomorphize_fact(fact.clone()).is_empty());
        let mut copied = allowed.clone();
        for normalizer in [&mut allowed, &mut copied] {
            let facts = normalizer.monomorphize_for_value(&demand);
            assert_eq!(facts.len(), 1);
            assert!(!facts[0].as_proposition().unwrap().value.is_generic());
            assert!(normalizer.monomorphize_for_value(&demand).is_empty());
        }
        for mut normalizer in [Normalizer::with_scope(denied), Normalizer::new()] {
            assert!(normalizer.monomorphize_fact(fact.clone()).is_empty());
            assert!(normalizer.monomorphize_for_value(&demand).is_empty());
        }
    }
}

#[cfg(test)]
mod fact_step_tests {
    use super::*;
    use crate::proof_step::{Rule, Truthiness};
    use crate::proposition::Source;

    #[test]
    fn normalized_fact_steps_retain_source_locality_and_defined_atom() {
        for truthiness in [
            Truthiness::Factual,
            Truthiness::Hypothetical,
            Truthiness::Counterfactual,
        ] {
            let value = AcornValue::constant(
                crate::module::ModuleId(2),
                "flag".into(),
                vec![],
                AcornType::Bool,
            );
            let mut source = Source::mock();
            source.module = crate::module::ModuleId(2);
            source.range.start.line = 7;
            source.range.end.line = 9;
            source.source_type = SourceType::ConstantDefinition(value.clone(), "flag".into());
            let mut normalizer = Normalizer::new();
            let steps = normalizer
                .normalize_monomorphic_fact(Fact::new(
                    crate::proposition::Proposition::new(value.clone(), source.clone()),
                    truthiness,
                ))
                .unwrap();
            assert_eq!(steps.len(), 1);
            let step = &steps[0];
            assert_eq!(step.truthiness, truthiness);
            let Rule::Assumption(info) = &step.rule else {
                panic!("expected original assumption")
            };
            assert_eq!(info.source, source);
            assert!(
                matches!(info.defined_atom, Some(Atom::GlobalConstant(_)))
                    == (truthiness == Truthiness::Factual)
            );
            assert!(
                matches!(info.defined_atom, Some(Atom::LocalConstant(_)))
                    == (truthiness != Truthiness::Factual)
            );
            assert_eq!(normalizer.denormalize(&step.clause), value);
        }
    }

    #[test]
    fn false_fact_remains_one_impossible_assumption_with_original_provenance() {
        let mut source = Source::mock();
        source.range.start.line = 12;
        for truthiness in [
            Truthiness::Factual,
            Truthiness::Hypothetical,
            Truthiness::Counterfactual,
        ] {
            let steps = Normalizer::new()
                .normalize_monomorphic_fact(Fact::new(
                    crate::proposition::Proposition::new(AcornValue::Bool(false), source.clone()),
                    truthiness,
                ))
                .unwrap();
            assert_eq!(steps.len(), 1);
            assert!(steps[0].clause.is_impossible());
            assert_eq!(steps[0].truthiness, truthiness);
            let Rule::Assumption(info) = &steps[0].rule else {
                panic!("expected original assumption")
            };
            assert_eq!(info.source, source);
            assert_eq!(info.defined_atom, None);
        }
    }
}

#[cfg(test)]
mod empty_clause_tests {
    use super::*;
    use crate::proof_step::{Rule, Truthiness};
    use crate::proposition::Source;

    #[test]
    fn true_and_false_have_distinct_clause_representations() {
        let mut normalizer = Normalizer::new();
        assert!(normalizer
            .normalize(&AcornValue::Bool(true), false)
            .expect_clauses()
            .is_empty());
        let clauses = normalizer
            .normalize(&AcornValue::Bool(false), false)
            .expect_clauses();
        assert_eq!(clauses.len(), 1);
        assert!(clauses[0].is_impossible());
        assert_eq!(normalizer.denormalize(&clauses[0]), AcornValue::Bool(false));
    }

    #[test]
    fn conjunction_preserves_terminal_false_and_error_order() {
        let impossible = || Normalization::Clauses(vec![Clause::impossible()]);
        let truth = || Normalization::Clauses(vec![]);
        for result in [
            impossible().and(Normalization::Error("later".into())),
            truth().and(impossible()),
            impossible().and(truth()),
        ] {
            let clauses = result.expect_clauses();
            assert_eq!(clauses.len(), 1);
            assert!(clauses[0].is_impossible());
        }
        for result in [
            Normalization::Error("first".into()).and(impossible()),
            truth().and(Normalization::Error("first".into())),
        ] {
            match result {
                Normalization::Error(error) => assert_eq!(error, "first"),
                result => panic!("error precedence changed: {result:?}"),
            }
        }
    }

    #[test]
    fn a_false_definition_does_not_acquire_a_defined_atom_shortcut() {
        let mut source = Source::mock();
        source.source_type = SourceType::ConstantDefinition(
            AcornValue::constant(
                crate::module::ModuleId(2),
                "flag".into(),
                vec![],
                AcornType::Bool,
            ),
            "flag".into(),
        );
        let steps = Normalizer::new()
            .normalize_monomorphic_fact(Fact::new(
                crate::proposition::Proposition::new(AcornValue::Bool(false), source.clone()),
                Truthiness::Factual,
            ))
            .unwrap();
        assert_eq!(steps.len(), 1);
        assert!(steps[0].clause.is_impossible());
        let Rule::Assumption(info) = &steps[0].rule else {
            panic!("expected original definition")
        };
        assert_eq!(info.source, source);
        assert_eq!(info.defined_atom, None);
    }
}

#[cfg(test)]
mod append_fact_tests {
    use super::*;
    use crate::proof_step::{Rule, Truthiness};
    use crate::proposition::Source;

    #[test]
    fn appended_facts_preserve_prefix_order_and_leave_it_intact_on_error() {
        let mut normalizer = Normalizer::new();
        let mut steps = vec![];
        for line in [3, 8] {
            let mut source = Source::mock();
            source.range.start.line = line;
            normalizer
                .append_monomorphic_fact(
                    Fact::new(
                        crate::proposition::Proposition::new(AcornValue::Bool(false), source),
                        Truthiness::Factual,
                    ),
                    &mut steps,
                )
                .unwrap();
        }
        let source_lines = |steps: &[ProofStep]| {
            steps
                .iter()
                .map(|step| {
                    let Rule::Assumption(info) = &step.rule else {
                        panic!("expected assumption")
                    };
                    assert!(step.clause.is_impossible());
                    assert_eq!(info.defined_atom, None);
                    info.source.range.start.line
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(source_lines(&steps), vec![3, 8]);
        let invalid = AcornValue::lambda(vec![AcornType::Bool], AcornValue::Bool(true));
        let error = normalizer
            .append_monomorphic_fact(
                Fact::new(
                    crate::proposition::Proposition::new(invalid, Source::mock()),
                    Truthiness::Factual,
                ),
                &mut steps,
            )
            .unwrap_err();
        assert_eq!(
            error,
            "normalization requires a Boolean value, got Bool -> Bool"
        );
        assert_eq!(source_lines(&steps), vec![3, 8]);
    }
}

#[cfg(test)]
mod checked_instance_alias_tests {
    use super::*;
    use crate::acorn_type::{Datatype, Typeclass};
    use crate::fact::DefinitionFact;
    use crate::project::Project;
    use crate::proof_step::Rule;

    fn fixture() -> (DefinitionFact, ProofScope, Datatype, Typeclass) {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "typeclass M: Marked {\n flag: Bool\n}\ninductive Item {\n only\n}\nlet selected: Bool = axiom\ninstance Item: Marked {\n let flag: Bool = selected\n}\ntheorem goal { true }\n");
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        let scope = env.get_node_by_name("goal").goal_scope().clone();
        let definition = env
            .nodes
            .iter()
            .find_map(|node| match node.get_fact() {
                Some(Fact::Definition(definition))
                    if definition.instance_alias_in_scope(&scope).is_some() =>
                {
                    Some(definition)
                }
                _ => None,
            })
            .expect("checked bridge carries the private eligibility");
        (
            definition,
            scope,
            Datatype::new(module, "Item".into()),
            env.bindings
                .get_typeclass_for_name("Marked")
                .unwrap()
                .clone(),
        )
    }

    fn explicit(fact: Fact, scope: ProofScope, definition: &DefinitionFact, role: Truthiness) {
        let source = fact.source().clone();
        let mut normalizer = Normalizer::with_scope(scope);
        let mut steps = vec![];
        normalizer.append_fact(fact, &mut steps).unwrap();
        assert!(!steps.is_empty());
        for step in &steps {
            assert_eq!(step.truthiness, role);
            let Rule::Assumption(info) = &step.rule else {
                panic!("defining equality must retain its source");
            };
            assert_eq!(info.source, source);
        }
        let local = role != Truthiness::Factual;
        assert_ne!(
            normalizer
                .term_from_value(&definition.potential().clone().to_generic_value(), local)
                .unwrap(),
            normalizer
                .term_from_value(definition.definition(), local)
                .unwrap()
        );
    }

    #[test]
    fn checked_alias_requires_the_current_canonical_membership() {
        let (definition, scope, data, class) = fixture();
        let mut normalizer = Normalizer::with_scope(scope.clone());
        let mut steps = vec![];
        normalizer
            .append_fact(Fact::Definition(definition.clone()), &mut steps)
            .unwrap();
        assert!(
            steps.is_empty(),
            "a registered alias needs no equality clause"
        );
        assert!(normalizer
            .normalize_monomorphic_fact(Fact::Definition(definition.clone()))
            .unwrap()
            .is_empty());
        assert_eq!(
            normalizer
                .term_from_value(&definition.potential().clone().to_generic_value(), false)
                .unwrap(),
            normalizer
                .term_from_value(definition.definition(), false)
                .unwrap()
        );
        explicit(
            Fact::Definition(definition.clone()),
            ProofScope::default(),
            &definition,
            Truthiness::Factual,
        );
        let mut denied = scope;
        denied.deny_instance(data.module_id, &data.name, &class);
        explicit(
            Fact::Definition(definition.clone()),
            denied,
            &definition,
            Truthiness::Factual,
        );
        let foreign = Typeclass {
            module_id: crate::module::ModuleId(class.module_id.get() + 1),
            name: class.name.clone(),
        };
        let mut foreign_scope = ProofScope::default();
        foreign_scope.record_instance(data.module_id, &data.name, &foreign);
        explicit(
            Fact::Definition(definition.clone()),
            foreign_scope.clone(),
            &definition,
            Truthiness::Factual,
        );
        assert!(DefinitionFact::checked_instance_alias(
            definition.potential().clone(),
            definition.definition().clone(),
            definition.proposition().source.clone(),
            data,
            foreign,
            "flag",
            &foreign_scope
        )
        .is_err());
    }

    #[test]
    fn reconstruction_source_role_and_instantiation_cannot_recover_alias_eligibility() {
        let (definition, scope, _, _) = fixture();
        let public = DefinitionFact::new(
            definition.potential().clone(),
            definition.definition().clone(),
            definition.proposition().source.clone(),
        )
        .unwrap();
        explicit(
            Fact::Definition(public),
            scope.clone(),
            &definition,
            Truthiness::Factual,
        );
        for role in [Truthiness::Hypothetical, Truthiness::Counterfactual] {
            let changed = definition.clone().with_truthiness(role);
            explicit(
                Fact::Definition(changed.clone()),
                scope.clone(),
                &definition,
                role,
            );
            explicit(
                Fact::Definition(changed.with_truthiness(Truthiness::Factual)),
                scope.clone(),
                &definition,
                Truthiness::Factual,
            );
        }
        let changed_source = definition.clone().prepare(|mut proposition| {
            proposition.source.range.start.line += 1;
            proposition
        });
        assert!(matches!(changed_source, Fact::Definition(_)));
        explicit(
            changed_source,
            scope.clone(),
            &definition,
            Truthiness::Factual,
        );
        let substituted =
            Fact::Definition(definition.clone()).instantiate(&[("Unused".into(), AcornType::Bool)]);
        assert!(matches!(substituted, Fact::Proposition(_)));
        explicit(substituted, scope, &definition, Truthiness::Factual);
    }

    #[test]
    fn emitted_atom_conflict_preserves_the_existing_atom_and_explicit_equality() {
        let (definition, scope, _, _) = fixture();
        let (generic, implementation) = definition.instance_alias_in_scope(&scope).unwrap();
        let mut normalizer = Normalizer::with_scope(scope);
        let value = definition.potential().clone().to_generic_value();
        let before = normalizer.term_from_value(&value, false).unwrap();
        assert!(!normalizer.map.has_constant_named(&implementation.name));
        assert!(normalizer
            .map
            .alias_monomorph_to_constant(generic.clone(), implementation)
            .is_err());
        assert!(!normalizer.map.has_constant_named(&implementation.name));
        assert_eq!(normalizer.term_from_value(&value, false).unwrap(), before);
        let mut steps = vec![];
        normalizer
            .append_fact(Fact::Definition(definition.clone()), &mut steps)
            .unwrap();
        assert!(!steps.is_empty());
        assert_eq!(normalizer.term_from_value(&value, false).unwrap(), before);
        assert_ne!(
            before,
            normalizer
                .term_from_value(definition.definition(), false)
                .unwrap()
        );
        for step in steps {
            assert_eq!(step.truthiness, Truthiness::Factual);
            let Rule::Assumption(info) = step.rule else {
                panic!("definition source must survive conflict fallback");
            };
            assert_eq!(info.source, definition.proposition().source);
        }
    }
}

#[cfg(test)]
mod prepared_instance_normalization_tests {
    use super::*;
    use crate::project::Project;

    #[test]
    fn scoped_instance_definition_preparation_preserves_the_canonical_literal_and_tautology_result()
    {
        let text = r#"
            typeclass M: Magma {
                mul: (M, M) -> M
            }

            inductive Foo {
                foo
            }

            class Foo {
                define mul(self, other: Foo) -> Foo {
                    Foo.foo
                }
            }

            instance Foo: Magma {
                let mul: (Foo, Foo) -> Foo = Foo.mul
            }

            theorem goal(a: Foo) {
                Magma.mul(a, a) = a * a
            }
            "#;
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", text);
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        let node = env.get_node_by_name("goal");
        let mut normalizer = Normalizer::with_scope(node.goal_scope().clone());
        let mut steps = vec![];
        for fact in node.usable_facts(&project) {
            normalizer.append_fact(fact, &mut steps).unwrap();
        }
        let (_, value) = node.node().as_theorem().unwrap();
        // Inspect canonical identity before the normalizer eliminates tautologies.
        let AcornValue::ForAll(quantifiers, body) = value else {
            panic!("expected a universal premise")
        };
        normalizer
            .register_value(body, NewConstantType::Local)
            .unwrap();
        let literal = normalizer.bound_literal(body, None).unwrap();
        assert!(literal.is_tautology());
        let clause = Clause::new(vec![literal]);
        assert_eq!(
            format!(
                "{}",
                DisplayClause {
                    clause: &clause,
                    normalizer: &normalizer
                }
            ),
            "Foo.mul(x0, x0) = Foo.mul(x0, x0)"
        );
        let denormalized = normalizer.denormalize(&clause);
        denormalized.validate().unwrap();
        let AcornValue::ForAll(roundtrip_quantifiers, roundtrip_body) = &denormalized else {
            panic!("expected a universal result")
        };
        assert_eq!(roundtrip_quantifiers, quantifiers);
        let roundtrip = normalizer.bound_literal(roundtrip_body, None).unwrap();
        assert_eq!(Clause::new(vec![roundtrip]), clause);
        assert!(normalizer
            .normalize(value, true)
            .expect_clauses()
            .is_empty());
    }
}

#[cfg(test)]
mod skolemization_error_tests {
    use super::*;
    use crate::acorn_type::TypeParam;

    #[test]
    fn only_allocated_canonical_witnesses_of_the_right_type_round_trip() {
        let mut n = Normalizer::new();
        let valid = n.new_synthetic_value(AcornType::Bool).unwrap();
        let token = crate::token_map::TokenInfo {
            text: "s0".into(),
            entity: crate::named_entity::NamedEntity::Value(valid.clone()),
        };
        assert!(token.documentation_key().is_none());
        let forged = AcornValue::constant_named(
            GlobalName::new(
                crate::module::ModuleId::FIRST_NORMAL,
                LocalName::Synthetic(0),
            ),
            vec![],
            AcornType::Bool,
        );
        assert!(n.term_from_value(&forged, false).is_err());
        for raw in [
            "", "s", "s0", "x0", "s00", "s+0", "s-1", "s65536", "λ", "s1",
        ] {
            let value = AcornValue::constant_named(
                GlobalName::unqualified(ModuleId::UNUSED, raw.to_owned()),
                vec![],
                AcornType::Bool,
            );
            assert!(n.term_from_value(&value, false).is_err(), "{raw}");
        }
        let wrong = Normalizer::synthetic_value(
            0,
            AcornType::functional(vec![AcornType::Bool], AcornType::Bool),
        );
        assert!(n.term_from_value(&wrong, false).is_err());
        let parameterized = AcornValue::constant_named(
            valid.constant_name().unwrap().clone(),
            vec![AcornType::Bool],
            AcornType::Bool,
        );
        assert!(n.term_from_value(&parameterized, false).is_err());
        let term = n.term_from_value(&valid, false).unwrap();
        assert_eq!(term.head, Atom::Synthetic(0));
        assert_eq!(n.denormalize_term(&term, &mut vec![]), valid);
    }

    #[test]
    fn witness_ranges_only_include_new_allocations() {
        let mut normalizer = Normalizer::new();
        normalizer.new_synthetic_value(AcornType::Bool).unwrap();
        let pair = AcornValue::Exists(
            vec![AcornType::Bool, AcornType::Bool],
            Box::new(AcornValue::Variable(0, AcornType::Bool)),
        );
        let (_, created) = normalizer.skolemize_with_ids(&vec![], pair).unwrap();
        assert_eq!(created, 1..3);
        assert_eq!(normalizer.witness_counts(), (0, 0));
        let (_, none) = normalizer
            .skolemize_with_ids(&vec![], AcornValue::Bool(true))
            .unwrap();
        assert_eq!(none, 3..3);
    }

    #[test]
    fn running_out_of_witness_ids_rolls_back_the_whole_quantifier() {
        let mut n = Normalizer::new();
        n.synthetic_types
            .resize(usize::from(AtomId::MAX), AcornType::Bool);
        let source = AcornValue::Exists(
            vec![AcornType::Bool, AcornType::Bool],
            Box::new(AcornValue::Variable(0, AcornType::Bool)),
        );
        assert_eq!(
            n.skolemize(&vec![], source).unwrap_err(),
            "too many skolem constants"
        );
        assert_eq!(n.synthetic_types.len(), usize::from(AtomId::MAX));
        let last = n.new_synthetic_value(AcornType::Bool).unwrap();
        assert_eq!(last.to_string(), format!("s{}", AtomId::MAX));
    }

    #[test]
    fn failed_skolemization_rolls_back_allocations_after_a_valid_left_branch() {
        for operator in [BinaryOp::And, BinaryOp::Or] {
            let mut normalizer = Normalizer::new();
            let prior = normalizer.new_synthetic_value(AcornType::Bool).unwrap();
            let before = normalizer.synthetic_types.clone();
            let witness = AcornValue::Exists(
                vec![AcornType::Bool],
                Box::new(AcornValue::Variable(0, AcornType::Bool)),
            );
            let unsupported = AcornValue::IfThenElse(
                Box::new(AcornValue::Bool(true)),
                Box::new(AcornValue::Bool(false)),
                Box::new(AcornValue::Bool(true)),
            );
            let expected_error = format!(
                "moving negation inwards should have eliminated this node: {:?}",
                unsupported
            );
            let value =
                AcornValue::Binary(operator, Box::new(witness.clone()), Box::new(unsupported));
            value.validate().unwrap();
            assert_eq!(value.get_type(), AcornType::Bool);
            assert_eq!(normalizer.skolemize(&vec![], value), Err(expected_error));
            assert_eq!(normalizer.synthetic_types, before);

            let mut control = Normalizer::new();
            assert_eq!(control.new_synthetic_value(AcornType::Bool).unwrap(), prior);
            let expected = control.skolemize(&vec![], witness.clone()).unwrap();
            assert_eq!(control.synthetic_types.len(), before.len() + 1);
            let actual = normalizer.skolemize(&vec![], witness).unwrap();
            assert_eq!(actual, expected);
            assert_eq!(normalizer.synthetic_types, control.synthetic_types);
            actual.validate().unwrap();
        }
    }

    #[test]
    fn checked_skolemization_preserves_parameterized_term_validation() {
        let concrete = AcornValue::constant_named(
            GlobalName::new(crate::module::ModuleId(5), LocalName::unqualified("flag")),
            vec![AcornType::Bool],
            AcornType::Bool,
        );
        let mut normalizer = Normalizer::new();
        assert_eq!(
            normalizer.skolemize(&vec![], concrete.clone()).unwrap(),
            concrete
        );
        assert!(normalizer.synthetic_types.is_empty());
        assert!(!normalizer
            .normalize(&concrete, false)
            .expect_clauses()
            .is_empty());
        let generic = AcornValue::constant_named(
            GlobalName::new(crate::module::ModuleId(5), LocalName::unqualified("flag")),
            vec![AcornType::Variable(TypeParam::unconstrained("Phantom"))],
            AcornType::Bool,
        );
        // This transform does not replace the complete type boundary at normalization.
        assert_eq!(
            normalizer.skolemize(&vec![], generic.clone()).unwrap(),
            generic
        );
        let Normalization::Error(error) = normalizer.normalize(&generic, false) else {
            panic!("generic actual must not enter fixed normalization")
        };
        assert!(error.contains("must be instantiated"), "{error}");
    }
}

#[cfg(test)]
#[test]
fn project_search_defers_global_demand_until_a_local_use() {
    use crate::acorn_type::TypeParam;
    use crate::proposition::Proposition;
    use crate::source::Source;
    let claim = |ty: AcornType, role| {
        let pred = AcornValue::constant(
            ModuleId(2),
            "p".into(),
            vec![ty.clone()],
            AcornType::functional(vec![ty.clone()], AcornType::Bool),
        );
        let value = AcornValue::forall(
            vec![ty.clone()],
            AcornValue::apply(pred, vec![AcornValue::Variable(0, ty)]),
        );
        Fact::new(Proposition::new(value, Source::mock()), role)
    };
    for generic_first in [true, false] {
        let mut n = Normalizer::new();
        let mut facts = [
            claim(
                AcornType::Variable(TypeParam::unconstrained("T")),
                Truthiness::Factual,
            ),
            claim(AcornType::Bool, Truthiness::Factual),
        ];
        if !generic_first {
            facts.reverse();
        }
        let mut steps = vec![];
        for f in facts {
            steps.extend(n.search_fact(f).unwrap());
        }
        assert_eq!(steps.len(), 1);
        let mut local = || {
            n.search_fact(claim(AcornType::Bool, Truthiness::Hypothetical))
                .unwrap()
        };
        let demanded = local();
        assert_eq!(demanded.len(), 2);
        assert_eq!(demanded[0].truthiness, Truthiness::Factual);
        assert_eq!(demanded[1].truthiness, Truthiness::Hypothetical);
        assert_eq!(local().len(), 1);
    }
}
