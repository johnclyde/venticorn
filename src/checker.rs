// Modified for Venticorn.
//! Independent checking for concrete statements in a proof.
use crate::acorn_type::AcornType;
use crate::acorn_value::AcornValue;
use crate::binding_map::BindingMap;
use crate::block::NodeCursor;
use crate::certificate::Certificate;
use crate::clause::Clause;
use crate::generalization_set::GeneralizationSet;
use crate::project::Project;
use std::borrow::Cow;
use std::sync::Arc;

/// An unsuccessful check carries its stage and, when applicable, a source line.
#[derive(Debug, PartialEq, Eq)]
pub enum CheckError {
    Source(String),
    Normalization(String),
    Unsupported(String),
    Unproved(String),
}
impl From<crate::compilation::CompilationError> for CheckError {
    fn from(err: crate::compilation::CompilationError) -> Self {
        Self::Source(err.to_string())
    }
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (stage, message) = match self {
            Self::Source(s) => ("source", s),
            Self::Normalization(s) => ("normalization", s),
            Self::Unsupported(s) => ("unsupported proof", s),
            Self::Unproved(s) => ("unproved", s),
        };
        write!(f, "{stage}: {message}")
    }
}
impl std::error::Error for CheckError {}
use crate::term_graph::{StepId, TermGraph};

/// Borrow generated lines without copying their strings. Only a presentation
/// proof may finish by directly establishing the goal.
struct Replay<'a> {
    direct: Option<&'a [String]>,
    indirect: &'a [String],
    // Only a generator may ask how many candidate lines it needs.
    // Public validation always consumes the complete submission.
    generated: bool,
}

impl<'a> From<&'a crate::proof::ConcreteProof> for Replay<'a> {
    fn from(proof: &'a crate::proof::ConcreteProof) -> Self {
        Self {
            direct: Some(&proof.direct),
            indirect: &proof.indirect,
            generated: false,
        }
    }
}

mod prefix;
pub(crate) use prefix::ReplayCache;

/// Each candidate consumes fresh lexical inputs. A failed candidate cannot
/// leave graph edges, declarations or counterexamples for the next one.
pub(crate) struct CertificateReplay<'a, 'env> {
    project: &'a Project,
    node: &'a NodeCursor<'env>,
}

impl<'a, 'env> CertificateReplay<'a, 'env> {
    pub(crate) fn new(project: &'a Project, node: &'a NodeCursor<'env>) -> Self {
        Self { project, node }
    }

    pub(crate) fn check(&mut self, certificate: &Certificate) -> Result<(), CheckError> {
        self.run(certificate, None, None)
    }

    pub(crate) fn check_cached(
        &self,
        certificate: &Certificate,
        cache: &mut ReplayCache<'_>,
    ) -> Result<(), CheckError> {
        self.run(certificate, None, Some(cache))
    }

    pub(crate) fn explain(
        &self,
        certificate: &Certificate,
    ) -> Result<Vec<CertificateStep>, CheckError> {
        let mut steps = Vec::new();
        self.run(certificate, Some(&mut steps), None)?;
        Ok(steps)
    }

    fn run(
        &self,
        certificate: &Certificate,
        trace: Option<&mut Vec<CertificateStep>>,
        cache: Option<&mut ReplayCache<'_>>,
    ) -> Result<(), CheckError> {
        let goal = self.node.goal().map_err(CheckError::Unsupported)?;
        if goal.name != certificate.goal {
            return Err(CheckError::Unsupported("certificate goal mismatch".into()));
        }
        let lines = certificate
            .proof
            .as_deref()
            .ok_or_else(|| CheckError::Unproved("certificate has no proof".into()))?;
        Checker::prepare_replay(self.project, self.node, goal, trace.is_some(), cache)?
            .check(
                self.project,
                Replay {
                    direct: None,
                    indirect: lines,
                    generated: false,
                },
                trace,
            )
            .map(|_| ())
    }
}

/// The evidence checked for one submitted line. Mixed clauses share no
/// single source, so only report a location for an unambiguous instance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepReason {
    Extensionality(usize),
    EqualityFactoring(usize),
    Injectivity(usize),
    BooleanReduction(usize),
    EqualityResolution(usize),
    Simplification,
    PreviousClaim,
    /// The source of the normalized assumption, including a demanded instance.
    Assumption(crate::source::Source),
    Witness,
    Skolemization(crate::source::Source),
}

impl StepReason {
    fn dependency(&self) -> Option<usize> {
        match self {
            Self::EqualityResolution(id)
            | Self::Extensionality(id)
            | Self::EqualityFactoring(id)
            | Self::Injectivity(id)
            | Self::BooleanReduction(id) => Some(*id),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertificateStep {
    pub statement: String,
    pub reason: StepReason,
}

/// Delay building the filtered lexical scope until a step needs parsing.
/// The checker and symbol tables still belong to a single attempt.
struct ReplayContext<'a, 'env> {
    checker: Checker,
    node: &'a NodeCursor<'env>,
    symbols: crate::normalizer::Normalizer,
    negated: AcornValue,
    explicit_false: bool,
}

enum Progress {
    Open,
    Closed(usize),
}
impl Progress {
    fn require_closed(self) -> Result<usize, CheckError> {
        match self {
            Self::Closed(n) => Ok(n),
            Self::Open => Err(CheckError::Unproved(
                "no contradiction found under the negated goal".into(),
            )),
        }
    }
}
impl ReplayContext<'_, '_> {
    fn check(
        self,
        project: &Project,
        proof: Replay<'_>,
        trace: Option<&mut Vec<CertificateStep>>,
    ) -> Result<usize, CheckError> {
        self.check_prefix(project, proof, trace)?.require_closed()
    }

    fn check_prefix(
        self,
        project: &Project,
        proof: Replay<'_>,
        trace: Option<&mut Vec<CertificateStep>>,
    ) -> Result<Progress, CheckError> {
        // A nested assumption can conflict with a claim proved outside
        // the branch. Reiteration needs no inference from the conflict.
        // Never let a submitted proof hide extra lines behind this rule.
        if !self.explicit_false
            && self.checker.has_contradiction()
            && (proof.generated
                || (proof.indirect.is_empty() && proof.direct.is_none_or(|lines| lines.is_empty())))
            && self.node.repeats_enclosing_claim()
        {
            return Ok(Progress::Closed(0));
        }
        self.checker.replay(
            proof,
            project,
            || Cow::Owned(self.node.bindings_for_codegen()),
            self.symbols,
            &self.negated,
            self.explicit_false,
            trace,
        )
    }
}

/// Premises for a single proof attempt. No search result or learned
/// clause is admissible as an initial fact.
///
/// GeneralizationSet checks instances of known clauses. TermGraph handles
/// congruence and propagation of ground disjunctions. Witness declarations
/// require matching existential evidence in the current phase, including
/// the negated goal only while checking a refutation.
#[derive(Clone)]
pub struct Checker {
    graph: TermGraph,
    generalizations: Arc<GeneralizationSet>,
    indexed: Arc<std::collections::HashSet<Clause>>,
    // A replay branch reads inherited patterns without copying the whole
    // trie on the first goal-specific specialization.
    inherited: Option<(
        Arc<GeneralizationSet>,
        Arc<std::collections::HashSet<Clause>>,
    )>,
    // A graph retires a disjunction after a reduction. Keep its original
    // literals so both sides of a final conflict can still be justified.
    disjunctions: std::collections::HashSet<Clause>,
    // A graph stores only one verdict for a pair. Preserve explicit
    // signed facts as well when a later assertion closes the branch.
    units: std::collections::HashSet<crate::literal::Literal>,
    // Explicit diagnostic mode preserves input order and duplicates. Format only on failure.
    insertions: Option<Vec<Clause>>,
    // Only interactive explanations need source copies or a line history.
    reasons: Option<Vec<StepReason>>,
    // The same dense index as reasons. Only requested for explanations.
    clauses: Option<Vec<Clause>>,
    last_reason: Option<StepReason>,
    witness_sources: std::collections::HashMap<crate::atom::AtomId, crate::source::Source>,
    next: usize,
}

impl Default for Checker {
    fn default() -> Self {
        Self {
            graph: TermGraph::for_checker(),
            generalizations: Arc::new(GeneralizationSet::new()),
            indexed: Default::default(),
            inherited: None,
            disjunctions: std::collections::HashSet::new(),
            units: Default::default(),
            insertions: None,
            reasons: None,
            clauses: None,
            last_reason: None,
            witness_sources: Default::default(),
            next: 0,
        }
    }
}

impl Checker {
    pub fn new() -> Self {
        Self::default()
    }

    /// Include the original input sequence in missing-evidence diagnostics.
    pub fn new_verbose() -> Self {
        Self {
            insertions: Some(Vec::new()),
            ..Self::default()
        }
    }
    /// Interpret a candidate as a Boolean proposition, never as a declaration.
    pub fn evaluate_source(
        code: &str,
        project: &Project,
        bindings: &BindingMap,
    ) -> Result<AcornValue, CheckError> {
        let expr = crate::expression::Expression::parse_value_string(code)?;
        Ok(bindings.evaluate_value(&expr, Some(&AcornType::Bool), project)?)
    }

    /// Use the same type and constant tables as the checked premises.
    pub fn normalize_line(
        code: &str,
        project: &Project,
        bindings: &BindingMap,
        normalizer: &mut crate::normalizer::Normalizer,
    ) -> Result<Vec<Clause>, CheckError> {
        let value = Self::evaluate_source(code, project, bindings)?;
        normalizer
            .normalize_value(&value, true)
            .map_err(CheckError::Normalization)
    }

    /// Validate every part of a line against prior evidence. Interning a
    /// ground term makes congruence visible without asserting the relation.
    pub fn check_line(&mut self, clauses: &[Clause]) -> Result<(), CheckError> {
        self.check_line_with(clauses, |clause| format!("no ground evidence for {clause}"))
    }

    fn check_line_with(
        &mut self,
        clauses: &[Clause],
        describe: impl Fn(&Clause) -> String,
    ) -> Result<(), CheckError> {
        self.last_reason = None;
        if clauses.iter().any(Clause::has_any_variable) {
            return Err(CheckError::Unsupported(
                "expected a ground statement".into(),
            ));
        }
        for clause in clauses {
            self.prepare_terms(clause);
            // A counterexample may entail the opposite of an instance
            // of a universal premise. The instance is still justified.
            // Insert it below so the graph detects that contradiction.
            if self.graph.evaluate_clause(clause) == Some(true) {
                continue;
            }
            if let Some(id) = self.generalization(clause) {
                if clauses.len() == 1 {
                    self.last_reason = self
                        .reasons
                        .as_ref()
                        .and_then(|reasons| reasons.get(id))
                        .cloned();
                }
                continue;
            }
            if !self.disjunctions.contains(clause)
                && !self.graph.contains_disjunction(clause)
                && !self.reduced_disjunct(clause)
            {
                let mut why = describe(clause);
                if let Some(history) = &self.insertions {
                    let lines: Vec<_> = history.iter().map(ToString::to_string).collect();
                    why.push_str(&format!(" after {lines:?}"));
                }
                return Err(CheckError::Unproved(why));
            }
        }
        for clause in clauses {
            // Matching needs the original multiplicity. Once justified,
            // repeated alternatives are a single fact for propagation.
            if clause.len() > 1 || clause.literals.first().is_some_and(|l| l.is_impossible()) {
                let mut normalized = clause.clone();
                normalized.normalize();
                self.insert_with_reason(&normalized, Some(StepReason::PreviousClaim));
            } else {
                self.insert_with_reason(clause, Some(StepReason::PreviousClaim));
            }
        }
        Ok(())
    }

    /// The remaining alternatives are justified when every omitted
    /// alternative of a known disjunction has been refuted.
    fn reduced_disjunct(&self, clause: &Clause) -> bool {
        if clause.is_impossible() {
            return false;
        }
        if let [unit] = clause.literals.as_slice() {
            if self.units.contains(unit) {
                return true;
            }
        }
        self.disjunctions.iter().any(|premise| {
            clause.len() < premise.len()
                && clause
                    .literals
                    .iter()
                    .all(|lit| premise.literals.contains(lit))
                && premise.literals.iter().all(|lit| {
                    clause.literals.contains(lit)
                        || self.graph.evaluate_literal(lit) == Some(false)
                        || self.units.contains(&lit.negate())
                })
        })
    }

    fn prepare_terms(&mut self, clause: &Clause) {
        for literal in &clause.literals {
            self.graph.insert_term(&literal.left);
            self.graph.insert_term(&literal.right);
        }
    }

    /// A direct proof closes a goal by refuting at least one clause of
    /// its negation. Never assume that an unknown proposition is false.
    pub fn check_negated_goal(&mut self, clauses: &[Clause]) -> Result<(), CheckError> {
        for clause in clauses {
            if clause.has_any_variable() {
                continue;
            }
            self.prepare_terms(clause);
            if self.evaluate_clause(clause) == Some(false) {
                return Ok(());
            }
        }
        Err(CheckError::Unproved(
            "no clause of the negated goal was refuted".into(),
        ))
    }

    /// Check a speculative prefix with the same lexical restrictions as a
    /// submitted refutation. An open branch is never a completed proof.
    pub(crate) fn check_prefix(
        project: &Project,
        node: &NodeCursor<'_>,
        lines: &[String],
    ) -> Result<bool, CheckError> {
        let goal = node.goal().map_err(CheckError::Unsupported)?;
        let prepared = Self::prepare_replay(project, node, goal, false, None)?;
        Ok(matches!(
            prepared.check_prefix(
                project,
                Replay {
                    direct: None,
                    indirect: lines,
                    generated: false
                },
                None
            )?,
            Progress::Closed(_)
        ))
    }

    /// Rebuild the proof context from the selected goal. Do not copy the
    /// prover graph, which may already contain the negated goal and learned facts.
    pub fn check_proof(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        proof: &crate::proof::ConcreteProof,
    ) -> Result<(), CheckError> {
        Self::check_at_goal(project, node, proof.into()).map(|_| ())
    }

    /// Replay an external certificate without trusting its goal label or a search result.
    pub fn check_cert(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        certificate: &crate::certificate::Certificate,
    ) -> Result<(), CheckError> {
        CertificateReplay::new(project, node).check(certificate)
    }

    /// Minimize a fully checked proof. Each tentative deletion uses fresh
    /// proof state and may only share the immutable prefix of the module.
    pub fn clean_cert(
        project: &Project,
        node: &NodeCursor<'_>,
        mut cert: Certificate,
    ) -> Result<Certificate, CheckError> {
        let mut replay = CertificateReplay::new(project, node);
        let mut cache = ReplayCache::new(project);
        replay.check_cached(&cert, &mut cache)?;
        let mut index = 0;
        while index < cert.proof.as_ref().unwrap().len() {
            let line = cert.proof.as_mut().unwrap().remove(index);
            if replay.check_cached(&cert, &mut cache).is_err() {
                cert.proof.as_mut().unwrap().insert(index, line);
                index += 1;
            }
        }
        // Check the exact result again without any prefix cache.
        replay.check(&cert)?;
        Ok(cert)
    }

    /// Return explanations only after successful replay of the entire proof.
    pub fn explain_certificate(
        project: &Project,
        node: &NodeCursor<'_>,
        certificate: &Certificate,
    ) -> Result<Vec<CertificateStep>, CheckError> {
        CertificateReplay::new(project, node).explain(certificate)
    }

    /// Replay only under the negated goal, even for an empty sequence.
    pub fn check_refutation(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        lines: &[String],
    ) -> Result<(), CheckError> {
        Self::check_at_goal(
            project,
            node,
            Replay {
                direct: None,
                indirect: lines,
                generated: false,
            },
        )
        .map(|_| ())
    }

    /// Construct a complete refutation from a generated sequence of candidates.
    /// Discard the unused suffix before exposing the proof to the caller.
    pub(crate) fn finish_certificate(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        goal: crate::goal::Goal,
        mut candidates: Vec<String>,
        cache: Option<&mut ReplayCache<'_>>,
    ) -> Result<crate::certificate::Certificate, CheckError> {
        let name = goal.name.clone();
        let used = Self::prepare_replay(project, node, goal, false, cache)?.check(
            project,
            Replay {
                direct: None,
                indirect: &candidates,
                generated: true,
            },
            None,
        )?;
        candidates.truncate(used);
        Ok(crate::certificate::Certificate::new(name, Some(candidates)))
    }

    fn check_at_goal(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        proof: Replay<'_>,
    ) -> Result<usize, CheckError> {
        let context = node.goal().map_err(CheckError::Unsupported)?;
        Self::check_in_context(project, node, context, proof)
    }

    fn check_in_context(
        project: &Project,
        node: &crate::block::NodeCursor<'_>,
        context: crate::goal::Goal,
        proof: Replay<'_>,
    ) -> Result<usize, CheckError> {
        Self::prepare_replay(project, node, context, false, None)?.check(project, proof, None)
    }

    fn prepare_replay<'a, 'env>(
        project: &Project,
        node: &'a NodeCursor<'env>,
        context: crate::goal::Goal,
        explain: bool,
        cache: Option<&mut ReplayCache<'_>>,
    ) -> Result<ReplayContext<'a, 'env>, CheckError> {
        use crate::{normalizer::Normalizer, source::SourceType};
        if context.has_generic() {
            return Err(CheckError::Unsupported("unresolved generic goal".into()));
        }
        let prop = context.proposition;
        let env = node.goal_env().map_err(CheckError::Unsupported)?;
        if env.bindings.module_id() != node.env().bindings.module_id()
            || node.goal_scope() != &context.proof_scope
        {
            return Err(CheckError::Unsupported("wrong goal scope".into()));
        }
        let prepared = match cache {
            Some(cache) if !explain => {
                cache.prepare(project, node, &context.proof_scope, &prop.source)?
            }
            _ => None,
        };
        let (mut symbols, mut checker, facts) = match prepared {
            Some((symbols, checker, end)) => {
                // local_nodes starts with the module prefix, one entry per
                // node, including declarations that produce no logical fact.
                let rest = node
                    .local_nodes(true)
                    .into_iter()
                    .skip(end)
                    .filter_map(|(node, role)| node.get_fact_with_truthiness(role))
                    .collect();
                (symbols, checker, rest)
            }
            None => (
                Normalizer::with_scope(context.proof_scope),
                Self::seed(&[], explain),
                node.usable_facts(project),
            ),
        };
        let mut steps = Vec::new();
        for fact in facts {
            let source = fact.source();
            if matches!(source.source_type, SourceType::NegatedGoal) {
                continue;
            }
            if let SourceType::ConstantDefinition(value, name) = &source.source_type {
                if source.module == prop.source.module && source.range == prop.source.range {
                    // Induction can use the local predicate's defining equation.
                    // Its truth for any argument still needs independent evidence.
                    if !matches!(&fact, crate::fact::Fact::Definition(_))
                        || !value.get_type().is_functional()
                        || !matches!(&prop.source.source_type, SourceType::Theorem(Some(goal)) if goal == name)
                    {
                        continue;
                    }
                }
            }
            // Rebuild from the lexical facts alone. Resolve checked aliases before
            // asking for specializations, just as when lowering the original goal.
            symbols
                .append_search_fact(fact, &mut steps)
                .map_err(|error| CheckError::Normalization(error.message))?;
        }
        // The goal can be the first use of a concrete instance. Request
        // the relevant premises without admitting the goal as a fact.
        for fact in symbols.monomorphize_for_value(&prop.value) {
            symbols
                .append_monomorphic_fact(fact, &mut steps)
                .map_err(CheckError::Normalization)?;
        }
        let (hypothesis, negated) = prop.value.negate_goal();
        checker.seed_more(&steps);
        if let Some(value) = hypothesis {
            let clauses = symbols
                .normalize_value(&value, true)
                .map_err(CheckError::Normalization)?;
            for clause in clauses {
                checker.insert_clause(&clause);
            }
        }
        Ok(ReplayContext {
            checker,
            node,
            symbols,
            negated,
            explicit_false: context.inconsistency_okay,
        })
    }

    /// Replay a direct proof in a private context. Only known premises
    /// can justify the first statement. Failed attempts are never reused.
    pub fn check_direct(
        &self,
        proof: &crate::proof::ConcreteProof,
        project: &Project,
        bindings: &BindingMap,
        normalizer: &crate::normalizer::Normalizer,
        negated: &AcornValue,
    ) -> Result<(), CheckError> {
        if !proof.indirect.is_empty() {
            return Err(CheckError::Unsupported(
                "indirect proof steps require a separate branch".into(),
            ));
        }
        self.clone()
            .replay(
                proof.into(),
                project,
                || Cow::Borrowed(bindings),
                normalizer.clone(),
                negated,
                false,
                None,
            )
            .and_then(Progress::require_closed)
            .map(|_| ())
    }

    fn witness_declaration(
        declaration: &crate::statement::VariableSatisfyStatement,
        project: &Project,
        bindings: &BindingMap,
        premises: &crate::normalizer::Normalizer,
    ) -> Result<(Vec<(String, AcornType)>, Option<Vec<crate::atom::AtomId>>), CheckError> {
        let evaluator = crate::evaluator::Evaluator::for_scope(project, bindings, None);
        let mut stack = crate::stack::Stack::new();
        let (names, types) = evaluator.bind_args(&mut stack, &declaration.declarations, None)?;
        if names.is_empty() || names.iter().any(|name| bindings.hidden_at_goal(name)) {
            return Err(CheckError::Unsupported(
                "expected fresh witness names".into(),
            ));
        }
        let condition = evaluator.evaluate_value_with_stack(
            &mut stack,
            &declaration.condition,
            Some(&AcornType::Bool),
        )?;
        // A fresh name with no condition needs only an inhabited type.
        // Do not generalize this exception to an arbitrary predicate.
        if condition == AcornValue::Bool(true)
            && types
                .iter()
                .all(|t| !matches!(t, AcornType::Empty) && !t.is_generic())
        {
            return Ok((names.into_iter().zip(types).collect(), None));
        }
        let exists = AcornValue::exists(types.clone(), condition);
        let group = premises
            .find_exact_synthetic_info(&exists)
            .map_err(CheckError::Normalization)?
            .ok_or_else(|| CheckError::Unproved("no matching existential premise".into()))?;
        Ok((
            names.into_iter().zip(types).collect(),
            Some(group.ids().to_vec()),
        ))
    }

    #[cfg(test)]
    fn check_code(
        &mut self,
        code: &str,
        project: &Project,
        bindings: &mut Cow<'_, BindingMap>,
        premises: &crate::normalizer::Normalizer,
        symbols: &mut crate::normalizer::Normalizer,
    ) -> Result<(), CheckError> {
        self.check_statement(code, project, bindings, Some(premises), symbols)
    }

    fn check_statement(
        &mut self,
        code: &str,
        project: &Project,
        bindings: &mut Cow<'_, BindingMap>,
        premises: Option<&crate::normalizer::Normalizer>,
        symbols: &mut crate::normalizer::Normalizer,
    ) -> Result<(), CheckError> {
        use crate::statement::{Statement, StatementInfo};
        let statement = Statement::parse_str_with_options(code, true)?;
        let claim = match statement.statement {
            StatementInfo::Claim(line) => line.claim,
            StatementInfo::VariableSatisfy(decl) => {
                let (names, witness) = Self::witness_declaration(
                    &decl,
                    project,
                    bindings,
                    premises.unwrap_or(symbols),
                )
                .map_err(|error| match error {
                    CheckError::Unproved(reason) => {
                        CheckError::Unproved(format!("{reason} for declaration {code:?}"))
                    }
                    other => other,
                })?;
                if let Some(ids) = &witness {
                    // The query matches all typed slots, including unused binders.
                    // Reuse the existing symbols so later lines refer to the same
                    // objects as every other clause in the existential premise.
                    if ids.len() != names.len()
                        || ids
                            .iter()
                            .zip(&names)
                            .any(|(id, (_, ty))| symbols.get_synthetic_type(*id) != Some(ty))
                    {
                        return Err(CheckError::Normalization(
                            "inconsistent witness group".into(),
                        ));
                    }
                    for ((name, ty), &id) in names.into_iter().zip(ids) {
                        let canonical = crate::names::GlobalName::synthetic(id);
                        let value = AcornValue::constant_named(canonical.clone(), vec![], ty);
                        bindings.to_mut().add_alias_named(
                            &crate::names::LocalName::Unqualified(name),
                            canonical,
                            crate::potential_value::PotentialValue::Resolved(value),
                        );
                    }
                } else {
                    for (name, ty) in names {
                        let witness = AcornValue::constant_named(
                            crate::names::GlobalName::unqualified(
                                bindings.module_id(),
                                name.clone(),
                            ),
                            vec![],
                            ty.clone(),
                        );
                        symbols
                            .term_from_value(&witness, crate::normalizer::NewConstantType::Local)
                            .map_err(CheckError::Normalization)?;
                        bindings.to_mut().add_unqualified_constant(
                            &name,
                            vec![],
                            ty,
                            None,
                            code.to_owned(),
                        );
                    }
                }
                // Only premises in this phase may authorize a witness.
                // Scratch symbols from earlier queries are never evidence.
                let value = Self::evaluate_claim(&decl.condition, project, bindings)?;
                let clauses = symbols
                    .proof_condition(&value)
                    .map_err(CheckError::Normalization)?;
                for clause in &clauses {
                    self.insert_with_reason(clause, Some(StepReason::Witness));
                }
                self.last_reason = Some(
                    witness
                        .and_then(|ids| self.witness_sources.get(ids.first()?).cloned())
                        .map(StepReason::Skolemization)
                        .unwrap_or(StepReason::Witness),
                );
                return Ok(());
            }
            _ => return Err(CheckError::Unsupported("expected a proof claim".into())),
        };
        let value = Self::evaluate_claim(&claim, project, bindings)?;
        let clauses = symbols
            .proof_clauses(&value)
            .map_err(CheckError::Normalization)?;
        self.check_line_with(&clauses, |clause| {
            if clauses.len() == 1 {
                return format!("no ground evidence for claim {code:?}");
            }
            let value = symbols.denormalize(clause);
            let rendered = crate::code_generator::CodeGenerator::new(bindings)
                .value_to_code(&value)
                .unwrap_or_else(|_| format!("{clause} (internal)"));
            format!("no ground evidence for {rendered:?} in claim {code:?}")
        })
    }

    fn evaluate_claim(
        expr: &crate::expression::Expression,
        project: &Project,
        bindings: &BindingMap,
    ) -> Result<AcornValue, CheckError> {
        let evaluator = crate::evaluator::Evaluator::for_scope(project, bindings, None);
        Ok(evaluator.evaluate_value(expr, Some(&AcornType::Bool))?)
    }

    fn replay<'a>(
        self,
        proof: Replay<'_>,
        project: &Project,
        make_scope: impl FnOnce() -> Cow<'a, BindingMap>,
        normalizer: crate::normalizer::Normalizer,
        negated: &AcornValue,
        explicit_false: bool,
        mut trace: Option<&mut Vec<CertificateStep>>,
    ) -> Result<Progress, CheckError> {
        // A branch that ends in explicit false can already be closed
        // at an intermediate claim. Use the same lexical rule as search.
        // Still check every submitted line, even in a closed branch.
        if self.has_contradiction() && !explicit_false && !matches!(negated, AcornValue::Bool(true))
        {
            return Err(CheckError::Unsupported(
                "inconsistent starting premises".into(),
            ));
        }
        // A direct proof may only reuse witnesses supported by the original
        // premises. Freeze that evidence before inserting any direct lines.
        let original = if proof.direct.is_some() && proof.indirect.is_empty() {
            let goal = negated.clone().pretty_negate();
            normalizer
                .find_exact_synthetic_info(&goal)
                .map_err(CheckError::Normalization)?
                .is_some_and(|group| {
                    group.clauses().iter().all(|clause| {
                        if clause.has_any_variable() {
                            self.indexed.contains(clause)
                                || self
                                    .inherited
                                    .as_ref()
                                    .is_some_and(|(_, index)| index.contains(clause))
                        } else if let [unit] = clause.literals.as_slice() {
                            self.units.contains(unit)
                        } else {
                            self.disjunctions.contains(clause)
                        }
                    })
                })
        } else {
            false
        };
        let mut graph = self;
        let mut symbols = normalizer;
        // A direct step may mention a parameter that occurs only in the
        // goal. Make its identity available without assuming its truth or
        // allocating any of the goal's existential witnesses.
        let mut constants = vec![];
        negated.find_constants(&|_| true, &mut constants);
        for constant in constants {
            symbols
                .term_from_value(
                    &AcornValue::Constant(constant),
                    crate::normalizer::NewConstantType::Local,
                )
                .map_err(CheckError::Normalization)?;
        }
        let mut make_scope = Some(make_scope);
        let mut lexical_scope = None;
        let mut submitted = std::collections::HashSet::new();
        let mut replay_lines = |graph: &mut Checker,
                                symbols: &mut crate::normalizer::Normalizer,
                                premises: Option<&crate::normalizer::Normalizer>,
                                lines: &[String],
                                phase: &str|
         -> Result<usize, CheckError> {
            for (i, code) in lines.iter().enumerate() {
                if proof.generated && graph.has_contradiction() {
                    return Ok(i);
                }
                let scope = lexical_scope.get_or_insert_with(|| {
                    let init = make_scope.take().expect("initialize lexical scope once");
                    init()
                });
                graph
                    .check_statement(code, project, scope, premises, symbols)
                    .map_err(|err| match err {
                        CheckError::Unproved(msg) => {
                            CheckError::Unproved(format!("{phase} line {}: {msg}", i + 1))
                        }
                        other => other,
                    })?;
                if let Some(history) = trace.as_deref_mut() {
                    // This is presentation only. Even repeated lines must have
                    // passed the checker in the current phase.
                    let reason = if !submitted.insert(code.clone()) {
                        StepReason::PreviousClaim
                    } else {
                        graph
                            .last_reason
                            .take()
                            .unwrap_or(StepReason::Simplification)
                    };
                    graph.append_explanation(history, code, reason, symbols, scope);
                }
            }
            Ok(lines.len())
        };
        if let Some(lines) = proof.direct {
            replay_lines(&mut graph, &mut symbols, None, lines, "direct")?;
        }
        if proof.direct.is_some() && proof.indirect.is_empty() {
            let goal = negated.clone().pretty_negate();
            if original {
                return Ok(Progress::Closed(0));
            }
            let clauses = symbols
                .clone()
                .normalize_value(&goal, true)
                .map_err(CheckError::Normalization)?;
            if graph.check_line(&clauses).is_ok() {
                return Ok(Progress::Closed(0));
            }
        }
        // This invocation owns the graph and symbols. Nothing learned after
        // assuming the negation can affect the direct phase or the caller.
        let counterexample = symbols
            .normalize_value(negated, true)
            .map_err(CheckError::Normalization)?;
        for clause in counterexample {
            graph.insert_clause(&clause);
        }
        // Only the premise and counterexample lowering above can allocate
        // synthetic definitions. Checking a line uses read-only proof lowering.
        let used = replay_lines(&mut graph, &mut symbols, None, proof.indirect, "indirect")?;
        Ok(if graph.has_contradiction() {
            Progress::Closed(used)
        } else {
            Progress::Open
        })
    }

    /// Construct an isolated branch. Its assumptions must never become
    /// evidence for a direct line or for a future proof.
    pub fn with_counterexample(&self, clauses: &[Clause]) -> Self {
        let mut branch = self.clone();
        for clause in clauses {
            branch.insert_clause(clause);
        }
        branch
    }

    /// Seed from normalized inputs before search. Counterfactual statements
    /// belong to the goal, and derived steps cannot justify themselves.
    pub fn from_assumptions(steps: &[crate::proof_step::ProofStep]) -> Self {
        Self::seed(steps, false)
    }

    fn seed(steps: &[crate::proof_step::ProofStep], explain: bool) -> Self {
        let mut checker = Self::new();
        checker.reasons = explain.then(Default::default);
        checker.clauses = explain.then(Default::default);
        checker.seed_more(steps);
        checker
    }

    fn seed_more(&mut self, steps: &[crate::proof_step::ProofStep]) {
        use crate::proof_step::Truthiness;
        for step in steps {
            if step.rule.is_assumption()
                && !step.rule.is_negated_goal()
                && step.truthiness != Truthiness::Counterfactual
                && step.simplification_rules.is_empty()
            {
                let reason = if let (true, crate::proof_step::Rule::Assumption(info)) =
                    (self.reasons.is_some(), &step.rule)
                {
                    for atom in step.clause.find_synthetics() {
                        self.witness_sources
                            .entry(atom)
                            .or_insert_with(|| info.source.clone());
                    }
                    Some(StepReason::Assumption(info.source.clone()))
                } else {
                    None
                };
                self.insert_with_reason(&step.clause, reason);
            }
        }
    }

    /// Keep patterns out of the ground congruence graph. Both indexes use
    /// the same sequence of premise identifiers.
    pub fn insert_clause(&mut self, clause: &Clause) -> bool {
        self.insert_with_reason(clause, None);
        true
    }

    /// Append a checked claim or witness and its premises to the same trace.
    /// Follow only recorded one-premise inferences. The chain is strictly
    /// decreasing in admission order, so rendering never needs recursion.
    fn append_explanation(
        &self,
        history: &mut Vec<CertificateStep>,
        statement: &str,
        reason: StepReason,
        symbols: &crate::normalizer::Normalizer,
        bindings: &BindingMap,
    ) {
        let first = history.len();
        let mut next = reason.dependency();
        if let (Some(clauses), Some(reasons)) = (&self.clauses, &self.reasons) {
            let mut limit = clauses.len();
            while let Some(id) = next {
                if id >= limit {
                    break;
                }
                let Some(parent) = reasons.get(id) else { break };
                let clause = &clauses[id];
                let text = symbols
                    .clause_source(bindings, clause)
                    .unwrap_or_else(|_| format!("{clause} (internal)"));
                history.push(CertificateStep {
                    statement: text,
                    reason: parent.clone(),
                });
                next = parent.dependency();
                limit = id;
            }
            history[first..].reverse();
        }
        history.push(CertificateStep {
            statement: statement.to_owned(),
            reason,
        });
    }

    fn record_clause(&mut self, clause: &Clause) {
        if let Some(clauses) = &mut self.clauses {
            debug_assert_eq!(clauses.len(), self.next);
            clauses.push(clause.clone());
        }
    }

    fn insert_with_reason(&mut self, clause: &Clause, reason: Option<StepReason>) {
        // Keep the work list compact even when the premise has a large source.
        #[derive(Clone, Copy)]
        enum Origin {
            Input,
            Simplified,
            Extensionality(usize),
            EqualityFactoring(usize),
            Injectivity(usize),
            BooleanReduction(usize),
            Resolution(usize),
        }
        use Origin::*;
        // Factoring and Boolean reduction can feed each other. Expand a
        // clause only after its first insertion in the relevant evidence index.
        if let Some(history) = &mut self.insertions {
            history.push(clause.clone());
        }
        let mut pending = vec![(clause.clone(), Input)];
        while let Some((current, origin)) = pending.pop() {
            let parent = self.next;
            if current.has_any_variable() {
                if self
                    .inherited
                    .as_ref()
                    .is_some_and(|(_, index)| index.contains(&current))
                    || !Arc::make_mut(&mut self.indexed).insert(current.clone())
                {
                    continue;
                }
                if let Some(literal) = current.extensionality() {
                    pending.push((Clause::new(vec![literal]), Extensionality(parent)));
                }
                pending.extend(
                    current
                        .equality_resolutions()
                        .into_iter()
                        .map(|c| (c, Resolution(parent))),
                );
                pending.extend(
                    current
                        .equality_factorings()
                        .into_iter()
                        .map(|c| (c, EqualityFactoring(parent))),
                );
                pending.extend(
                    current
                        .injectivities()
                        .into_iter()
                        .map(|c| (c, Injectivity(parent))),
                );
                current.visit_boolean_reductions(|_, _, row| {
                    pending.push((Clause::new(row), BooleanReduction(parent)))
                });
                self.record_clause(&current);
                Arc::make_mut(&mut self.generalizations).insert(current, self.next);
            } else {
                if let [unit] = current.literals.as_slice() {
                    if !self.units.insert(unit.clone()) {
                        continue;
                    }
                } else if current.len() > 1 {
                    if !self.disjunctions.insert(current.clone()) {
                        continue;
                    }
                    pending.extend(
                        current
                            .equality_factorings()
                            .into_iter()
                            .map(|c| (c, EqualityFactoring(parent))),
                    );
                }
                pending.extend(
                    current
                        .injectivities()
                        .into_iter()
                        .map(|c| (c, Injectivity(parent))),
                );
                current.visit_boolean_reductions(|_, _, row| {
                    pending.push((Clause::new(row), BooleanReduction(parent)))
                });
                self.record_clause(&current);
                self.graph.insert_clause(&current, StepId(self.next));
                pending.extend(
                    self.graph
                        .take_shortened()
                        .into_iter()
                        .map(|c| (c, Simplified)),
                );
            }
            if let Some(reasons) = &mut self.reasons {
                let reason = match origin {
                    Input => reason.clone().unwrap_or(StepReason::Simplification),
                    Simplified => StepReason::Simplification,
                    Extensionality(id) => StepReason::Extensionality(id),
                    EqualityFactoring(id) => StepReason::EqualityFactoring(id),
                    Injectivity(id) => StepReason::Injectivity(id),
                    BooleanReduction(id) => StepReason::BooleanReduction(id),
                    Resolution(id) => StepReason::EqualityResolution(id),
                };
                debug_assert_eq!(reasons.len(), self.next);
                reasons.push(reason);
            }
            self.next += 1;
        }
    }

    /// An explicit empty clause and contradictory ground relations both close a branch.
    pub fn has_contradiction(&self) -> bool {
        self.graph.has_contradiction()
    }

    fn fork_for_goal(&self) -> Self {
        debug_assert!(self.inherited.is_none());
        let mut branch = self.clone();
        branch.inherited = Some((
            std::mem::take(&mut branch.generalizations),
            std::mem::take(&mut branch.indexed),
        ));
        branch
    }

    fn generalization(&self, clause: &Clause) -> Option<usize> {
        self.inherited
            .as_ref()
            .and_then(|(tree, _)| tree.find_generalization(clause.clone()))
            .or_else(|| self.generalizations.find_generalization(clause.clone()))
    }

    /// Unknown is distinct from false, including for unsupported generic clauses.
    pub fn evaluate_clause(&self, clause: &Clause) -> Option<bool> {
        if clause.has_any_variable() {
            return None;
        }
        self.graph
            .evaluate_clause(clause)
            .or_else(|| self.generalization(clause).map(|_| true))
    }

    /// Logical entailment on a branch. Proof lines need their own evidence
    /// even when a previous step has already closed that branch.
    pub fn check_clause(&self, clause: &Clause) -> bool {
        self.graph.check_clause(clause)
            || self.disjunctions.contains(clause)
            || (!clause.has_any_variable() && self.generalization(clause).is_some())
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn minimize_only_valid_certificates() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", "theorem goal { true }\n");
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let cert = |lines| crate::certificate::Certificate {
            goal: node.goal().unwrap().name,
            proof: lines,
        };
        let clean = |lines| Checker::clean_cert(&project, &node, cert(lines));
        assert!(clean(None).is_err());
        assert!(clean(Some(vec!["true".into(), "unknown_name".into()])).is_err());
        let result = clean(Some(vec!["true".into(), "true".into()])).unwrap();
        assert_eq!(result.proof, Some(vec![]));
        Checker::check_cert(&project, &node, &result).unwrap();
    }

    #[test]
    fn unproved_claim_identifies_the_missing_conjunct_in_source_names() {
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_unqualified_constant("flag", vec![], AcornType::Bool, None, String::new());
        let mut symbols = crate::normalizer::Normalizer::new();
        let value = Checker::evaluate_source("flag", &project, &bindings).unwrap();
        symbols.term_from_value(&value, true).unwrap();
        bindings.add_unqualified_constant("ready", vec![], AcornType::Bool, None, String::new());
        let ready = Checker::evaluate_source("ready", &project, &bindings).unwrap();
        symbols.term_from_value(&ready, true).unwrap();
        let mut scope = Cow::Borrowed(&bindings);
        let mut checker = Checker::new();
        let error = checker
            .check_code("flag", &project, &mut scope, &symbols.clone(), &mut symbols)
            .unwrap_err();
        let CheckError::Unproved(reason) = error else {
            panic!("{error:?}")
        };
        assert_eq!(reason, r#"no ground evidence for claim "flag""#);
        checker.insert_clause(&symbols.clause_from_value(&ready).unwrap());
        let error = checker
            .check_code(
                "ready and flag",
                &project,
                &mut scope,
                &symbols.clone(),
                &mut symbols,
            )
            .unwrap_err();
        assert!(
            matches!(error, CheckError::Unproved(ref why)
            if why.contains(r#""flag""#) && why.contains("ready and flag")),
            "{error:?}"
        );
    }
    #[test]
    fn boolean_reductions_stop_at_existing_evidence() {
        use crate::atom::Atom;
        use crate::literal::Literal;
        use crate::term::{Term, BOOL};
        let t = |id| Term::atom(BOOL, Atom::GlobalConstant(id));
        let clause = Clause::new(vec![
            Literal::equals(t(0), t(1)),
            Literal::equals(t(0), t(2)),
        ]);
        let mut checker = Checker::new();
        checker.insert_clause(&clause);
        let count = checker.next;
        assert!(count > 1);
        for _ in 0..3 {
            checker.insert_clause(&clause);
        }
        assert_eq!(checker.next, count);
        assert!(!checker.check_clause(&Clause::new(vec![Literal::positive(t(0))])));
    }
    #[test]
    fn a_single_observation_cannot_identify_functions() {
        let mut checker = Checker::new();
        let conclusion = Clause::parse("c1 = c2");
        checker.insert_clause(&Clause::parse("c1(c3) = c2(c3)"));
        assert!(!checker.check_clause(&conclusion));
        checker.insert_clause(&Clause::parse("c1(x0) = c2(x0)"));
        assert!(checker.check_clause(&conclusion));
    }
    #[test]
    fn closed_branches_require_lexical_permission_for_intermediate_goals() {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            "let p: Bool = axiom\naxiom a { p }\naxiom b { not p }\ntheorem goal { true }",
        );
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        assert!(matches!(
            Checker::check_refutation(&project, &node, &[]),
            Err(CheckError::Unsupported(_))
        ));
    }
    #[test]
    fn a_joint_counterexample_must_cover_the_entire_negated_goal() {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac","type Item: axiom\nlet p: Item -> Bool = axiom\nlet q: Item -> Bool = axiom\naxiom fp { forall(x: Item) { p(x) } }\naxiom fq { forall(x: Item) { q(x) } }\ntheorem goal { forall(x: Item) { p(x) } and forall(y: Item) { q(y) } }");
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let proof = |line: &str| {
            Checker::check_refutation(
                &project,
                &node,
                &[line.into(), "p(s0)".into(), "q(s1)".into()],
            )
        };
        proof("let (s0: Item, s1: Item) satisfy { not p(s0) or not q(s1) }").unwrap();
        assert!(proof("let (s0: Item, s1: Item) satisfy { not p(s0) and not q(s1) }").is_err());
    }
    #[test]
    fn only_the_indirect_phase_can_name_a_universal_counterexample() {
        for known in [true, false] {
            let mut project = Project::new_mock();
            let premise = if known {
                "axiom premise { forall(x: Item) { p(x) } }"
            } else {
                ""
            };
            project.mock("/mock/main.ac", &format!("type Item: axiom\nlet p: Item -> Bool = axiom\n{premise}\ntheorem goal {{ forall(x: Item) {{ p(x) }} }}"));
            let module = project.expect_ok("main");
            let node = project
                .get_env_by_id(module)
                .unwrap()
                .get_node_by_name("goal");
            let declaration = String::from("let s0: Item satisfy { not p(s0) }");
            let result =
                Checker::check_refutation(&project, &node, &[declaration.clone(), "p(s0)".into()]);
            if known {
                result.unwrap();
            } else {
                assert!(result.is_err());
            }
            let direct = crate::proof::ConcreteProof {
                direct: vec![declaration],
                indirect: vec![],
            };
            assert!(Checker::check_proof(&project, &node, &direct).is_err());
            assert!(Checker::check_refutation(
                &project,
                &node,
                &["let s0: Item satisfy { p(s0) and not p(s0) }".into()]
            )
            .is_err());
        }
    }
    #[test]
    fn resolve_reversed_membership_with_the_original_universal_premises() {
        let mut c = evidence(&[
            "m1(x0, x1) != m1(x1, x0) or m1(x1, x0)",
            "m1(x0, x0)",
            "not m1(x0, x1) or m4(x1, x0) = x1",
            "m4(x0, x1) = x1 or m1(x1, x0)",
            "m4(c0, c1) = c1",
            "not m3(m4(c0, c1), c0)",
            "m1(c0, c0)",
            "m1(c1, c0) or m1(c0, c1)",
            "m1(c1, c0) != m1(c0, c1) or m1(c0, c1)",
            "m3(m4(c0, c1), c0) = m1(c0, m4(c0, c1))",
            "not m1(c0, m4(c0, c1))",
            "not m1(c0, c1)",
        ]);
        assert!(!c.has_contradiction());
        c.check_line(&[Clause::parse("m1(c1, c0)")]).unwrap();
        assert!(c.check_line(&[Clause::parse("m1(c0, c1)")]).is_err());
        // The remaining premise forces c0 = c1. This identifies a
        // positive reflexive instance with the denied membership.
        c.insert_clause(&Clause::parse("not m1(c1, c0) or m4(c0, c1) = c0"));
        assert!(c.has_contradiction());
        assert!(c.check_line(&[Clause::parse("c99")]).is_err());
    }
    #[test]
    fn verbose_failures_keep_the_original_premises_in_order() {
        let mut c = Checker::new_verbose();
        for text in ["c1", "not c2", "c1"] {
            c.insert_clause(&Clause::parse(text));
        }
        let q = Clause::parse("c3");
        let err = c
            .check_line(std::slice::from_ref(&q))
            .unwrap_err()
            .to_string();
        assert!(err.contains(r#"["c1", "not c2", "c1"]"#), "{err}");
        let mut normal = evidence(&["c1", "not c2"]);
        assert!(!normal
            .check_line(&[q])
            .unwrap_err()
            .to_string()
            .contains("after ["));
        assert!(normal.insertions.is_none());
    }
    #[test]
    fn all_eight_rows_are_needed_to_refute_three_atoms() {
        let mut c = crate::checker::Checker::new();
        for bits in 0..8 {
            let row = (0..3)
                .map(|i| format!("{}g{i}", if bits & (1 << i) == 0 { "" } else { "not " }))
                .collect::<Vec<_>>()
                .join(" or ");
            assert!(!c.has_contradiction());
            c.insert_clause(&Clause::parse(&row));
        }
        assert!(c.has_contradiction());
    }
    #[test]
    fn resolve_shortened_ground_clauses_in_every_order() {
        let facts = ["c0 or c1 or c2", "not c0 or c1", "not c2"];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut c = evidence(&order.map(|i| facts[i]));
            c.check_line(&[Clause::parse("c1")]).unwrap();
            assert!(c.check_line(&[Clause::parse("c0")]).is_err());
            assert!(!c.has_contradiction());
        }
        let mut missing = evidence(&facts[..2]);
        assert!(missing.check_line(&[Clause::parse("c1")]).is_err());
    }
    #[test]
    fn adding_consistent_equalities_preserves_a_justified_reduction() {
        let premises = [
            "m4(c4, c5) = c3",
            "c4 != c0",
            "m4(c4, c5) != c3 or m4(c4, m1(c5, c0)) = m1(c3, c0) or c4 = c0",
            "not m0(m1(c5, c0), c1)",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ];
        for order in [[0, 1, 2, 3, 4], [3, 4, 2, 1, 0], [4, 0, 2, 3, 1]] {
            let mut c = evidence(&order.map(|i| premises[i]));
            assert!(!c.has_contradiction());
            c.check_line(&[Clause::parse(
                "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1",
            )])
            .unwrap();
        }
    }
    #[test]
    fn drop_only_the_refuted_membership_alternative() {
        let mut c = evidence(&[
            "not m0(m1(c5, c0), c1)",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ]);
        c.check_line(&[Clause::parse(
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1",
        )])
        .unwrap();
        assert!(c
            .check_line(&[Clause::parse("not m0(m1(c3, c0), c1) or c4 = c1")])
            .is_err());
    }
    #[test]
    fn shortened_membership_clause_survives_the_full_premise_set() {
        let mut checker = evidence(&[
            "c1 != c0",
            "m1(x0, x1) = x0 or m0(x0, x1)",
            "not m0(m1(x0, x1), x2) or not m2(x0, x1, x2) or m0(x0, x2) or x1 = x2",
            "not m2(x0, x1, x2) or not m0(x0, x2) or m0(m1(x0, x1), x2) or x1 = x2",
            "x0 != x1 or m2(x2, x0, x1)",
            "m2(x0, x1, x1)",
            "not m0(m1(x0, x1), x2) or not m0(x0, x2) or m2(x0, x1, x2)",
            "m0(m1(x0, x1), x2) or m2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != m2(x0, x1, x2) or m2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != m0(x0, x2) or m2(x0, x1, x2) or m0(x0, x2)",
            "m1(x0, x1) != x0 or m2(x0, x1, x2) or m0(x0, x2)",
            "m3 != x0 or m3 = m1(x0, x1)",
            "m1(m3, x0) = m3",
            "m4(x0, x1) != x2 or m4(x0, m1(x1, x3)) = m1(x2, x3) or x3 = x0",
            "m4(x0, m1(x1, x2)) = m1(m4(x0, x1), x2) or x0 = x2",
            "m4(x0, x1) != x2 or x3 != x0 or m1(x2, x3) = m1(x1, x3)",
            "x0 != x1 or m1(m4(x0, x2), x1) = m1(x2, x1)",
            "m1(m4(x0, x1), x0) = m1(x1, x0)",
            "m4(x0, x1) != x2 or m1(x1, x0) = m1(x2, x0)",
            "m1(m4(x0, x1), x0) = m1(x1, x0)",
            "m3 != x0 or not m0(x0, x1)",
            "not m0(m3, x0)",
            "m4(x0, x1) != x2 or not m0(x2, x3) or m0(x1, x3) or x3 = x0",
            "not m0(m4(x0, x1), x2) or m0(x1, x2) or x0 = x2",
            "m4(x0, x1) != x2 or x3 != x0 or m0(x2, x3)",
            "x0 != x1 or m0(m4(x0, x2), x1)",
            "m0(m4(x0, x1), x0)",
            "m4(x0, x1) != x2 or m0(x2, x0)",
            "m0(m4(x0, x1), x0)",
            "m4(x0, x1) != x2 or not m0(x1, x3) or m0(x2, x3)",
            "not m0(x0, x1) or m0(m4(x2, x0), x1)",
            "not m0(m1(x0, x1), x2) or not c2(x0, x1, x2) or m0(x0, x2) or x1 = x2",
            "not c2(x0, x1, x2) or not m0(x0, x2) or m0(m1(x0, x1), x2) or x1 = x2",
            "x0 != x1 or c2(x2, x0, x1)",
            "c2(x0, x1, x1)",
            "not m0(m1(x0, x1), x2) or not m0(x0, x2) or c2(x0, x1, x2)",
            "m0(m1(x0, x1), x2) or c2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != c2(x0, x1, x2) or c2(x0, x1, x2) or m0(x0, x2)",
            "m0(m1(x0, x1), x2) != m0(x0, x2) or c2(x0, x1, x2) or m0(x0, x2)",
            "m1(x0, x1) != x0 or c2(x0, x1, x2) or m0(x0, x2)",
            "c2(m3, c0, c1)",
            "m4(c4, c5) = c3",
            "c2(c5, c0, c1)",
            "c1 != c0",
            "c2(c3, c0, c1) or m0(c3, c0)",
            "c2(c3, c0, c1) != m0(c3, c0) or m0(c3, c0)",
            "c4 != c0 or c2(c3, c0, c1)",
            "c4 != c0",
            "not m0(m1(c3, c0), c1) or c4 != c1",
            "m0(m1(c3, c0), c1) or c4 = c1",
            "not m0(m1(c5, c0), c1)",
            "m4(c4, c5) != c3 or m4(c4, m1(c5, c0)) = m1(c3, c0) or c4 = c0",
            "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or m0(m1(c5, c0), c1) or c4 = c1",
        ]);
        assert!(!checker.has_contradiction());
        checker
            .check_line(&[Clause::parse(
                "m4(c4, m1(c5, c0)) != m1(c3, c0) or not m0(m1(c3, c0), c1) or c4 = c1",
            )])
            .unwrap();
        // With the first disjunct refuted, the remaining rows have
        // signs (-,-), (+,+) and (-,+) on membership and c4 = c1.
        // They force c4 = c1 and negative membership at c1.
        for unit in ["c4 = c1", "not m0(m1(c3, c0), c1)"] {
            assert_eq!(checker.evaluate_clause(&Clause::parse(unit)), Some(true));
        }
        // The last fact asserts membership at c4. Congruence closes the
        // branch even before the repeated copy is inserted.
        let last = Clause::parse("m4(c4, m1(c5, c0)) != m1(c3, c0) or m0(m1(c3, c0), c4)");
        for _ in 0..2 {
            checker.insert_clause(&last);
            assert!(checker.has_contradiction());
            assert!(checker.check_line(&[Clause::parse("c99")]).is_err());
        }
    }
    fn evidence(clauses: &[&str]) -> Checker {
        let mut checker = Checker::new();
        for text in clauses {
            checker.insert_clause(&Clause::parse(text));
        }
        checker
    }
    #[test]
    fn ground_resolution_closes_only_the_supported_branches() {
        let mut c = Checker::new();
        c.insert_clause(&Clause::parse("c0 or c1"));
        c.insert_clause(&Clause::parse("not c0 or not c1"));
        assert!(c.check_line(&[Clause::parse("c1")]).is_err());
        c.insert_clause(&Clause::parse("not c0 or c1"));
        c.check_line(&[Clause::parse("c1")]).unwrap();
        c.insert_clause(&Clause::parse("not c1"));
        assert!(c.has_contradiction());
        assert!(c.check_line(&[Clause::parse("c2")]).is_err());
    }
    #[test]
    fn partial_predicate_instances_must_use_one_prefix_everywhere() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("x0(g1(x0, x1)) or g2(x0)"));
        for bad in [
            "g0(c0, g1(g0(c0), c2)) or g2(g0(c1))",
            "g0(c0, g1(g0(c1), c2)) or g2(g0(c0))",
            "not g0(c0, g1(g0(c0), c2)) or g2(g0(c0))",
            "g0(c0, g1(g0(c0), c2))",
        ] {
            assert!(checker.check_line(&[Clause::parse(bad)]).is_err(), "{bad}");
        }
        checker
            .check_line(&[Clause::parse("g2(g0(c0)) or g0(c0, g1(g0(c0), c2))")])
            .unwrap();
    }
    #[test]
    fn a_closed_branch_entails_a_claim_but_cannot_supply_arbitrary_proof_lines() {
        let mut checker = Checker::new();
        let other = Clause::parse("c1");
        assert!(!checker.check_clause(&other));
        checker.insert_clause(&Clause::impossible());
        assert!(checker.check_clause(&other));
        assert_eq!(checker.evaluate_clause(&other), None);
        assert!(checker.check_line(&[other]).is_err());
        let p = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let symbols = crate::normalizer::Normalizer::new();
        let mut proof = crate::proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        checker
            .check_direct(&proof, &p, &bindings, &symbols, &AcornValue::Bool(true))
            .unwrap();
        assert!(checker
            .check_direct(&proof, &p, &bindings, &symbols, &AcornValue::Bool(false))
            .is_err());
        proof.direct.push("false".into());
        assert!(checker
            .check_direct(&proof, &p, &bindings, &symbols, &AcornValue::Bool(true))
            .is_err());
    }
    #[test]
    fn a_source_disjunction_must_match_before_simplification() {
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_unqualified_constant("flag", vec![], AcornType::Bool, None, String::new());
        let mut symbols = crate::normalizer::Normalizer::new();
        let value = Checker::evaluate_source("flag", &project, &bindings).unwrap();
        symbols.term_from_value(&value, true).unwrap();
        let premises = symbols.clone();
        let mut scope = Cow::Borrowed(&bindings);
        let mut checker = Checker::new();
        let rule = AcornValue::forall(
            vec![AcornType::Bool; 2],
            AcornValue::or(
                AcornValue::Variable(0, AcornType::Bool),
                AcornValue::Variable(1, AcornType::Bool),
            ),
        );
        checker.insert_clause(&symbols.clause_from_value(&rule).unwrap());
        checker
            .check_code(
                "flag or flag",
                &project,
                &mut scope,
                &premises,
                &mut symbols,
            )
            .unwrap();
        assert!(checker.check_clause(&symbols.clause_from_value(&value).unwrap()));
    }
    #[test]
    fn checking_an_ordinary_claim_cannot_allocate_a_new_constant() {
        let project = Project::new_mock();
        let mut bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        bindings.add_unqualified_constant("unknown", vec![], AcornType::Bool, None, String::new());
        let mut scope = Cow::Borrowed(&bindings);
        let n = crate::normalizer::Normalizer::new();
        let mut scratch = n.clone();
        let mut checker = Checker::new();
        assert!(matches!(
            checker.check_code("unknown", &project, &mut scope, &n, &mut scratch),
            Err(CheckError::Normalization(_))
        ));
        assert_eq!(checker.next, 0);
    }
    #[test]
    fn specialization_may_repeat_a_disjunct_without_proving_either_side_alone() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("not c1(x0,x1) or not c1(x1,x0)"));
        let a = Clause::parse("not c1(c2,c2)").literals.pop().unwrap();
        let repeated = Clause {
            literals: vec![a.clone(), a.clone()],
        };
        let wrong = Clause::parse("not c1(c2,c3)");
        assert!(checker.check_line(&[wrong]).is_err());
        checker.check_line(&[repeated]).unwrap();
        assert!(checker.check_clause(&Clause::new(vec![a])));
    }
    #[test]
    fn injectivity_preserves_the_other_alternatives() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c4(c1) != c4(c2) or c3"));
        assert!(!checker.check_clause(&Clause::parse("c1 != c2")));
        assert!(checker.check_clause(&Clause::parse("c1 != c2 or c3")));
        checker.insert_clause(&Clause::parse("not c3"));
        assert!(checker.check_clause(&Clause::parse("c1 != c2")));
        let mut separate = Checker::new();
        separate.insert_clause(&Clause::parse("c4(c1, c2) != c4(c2, c1)"));
        assert!(!separate.check_clause(&Clause::parse("c1 != c2")));
    }
    #[test]
    fn a_vacuous_witness_cannot_establish_falsity() {
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut checker = Checker::new();
        let mut scope = Cow::Borrowed(&bindings);
        let mut n = crate::normalizer::Normalizer::new();
        let initial = n.clone();
        assert!(checker
            .check_code(
                "let invented: Bool satisfy { false }",
                &project,
                &mut scope,
                &initial,
                &mut n
            )
            .is_err());
        assert!(!scope.name_in_use("invented"));
        checker
            .check_code(
                "let invented: Bool satisfy { true }",
                &project,
                &mut scope,
                &initial,
                &mut n,
            )
            .unwrap();
        assert!(!checker.has_contradiction());
        assert!(checker
            .check_code("not invented", &project, &mut scope, &initial, &mut n)
            .is_err());
    }
    #[test]
    fn a_partial_disjunction_requires_evidence_for_every_removal() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 or c1 or c2"));
        let remaining = Clause::parse("c0 or c1");
        assert!(checker
            .check_line(std::slice::from_ref(&remaining))
            .is_err());
        checker.insert_clause(&Clause::parse("not c2"));
        checker.check_line(&[remaining]).unwrap();
        assert!(checker.check_line(&[Clause::parse("c0")]).is_err());
    }
    #[test]
    fn a_factored_instance_names_the_factoring_step() {
        let mut checker = Checker::seed(&[], true);
        checker.insert_clause(&Clause::parse("c3(x0) = c1 or c3(x0) = c2"));
        checker
            .check_line(&[Clause::parse("c2 != c1 or c3(c0) = c1")])
            .unwrap();
        assert_eq!(checker.last_reason, Some(StepReason::EqualityFactoring(0)));
    }

    #[test]
    fn specialize_a_factored_universal_premise() {
        let mut checker = Checker::new();
        let premise = Clause::parse("c3(x0) = c1 or c3(x0) = c2");
        checker.insert_clause(&premise);
        checker
            .check_line(&[Clause::parse("c2 != c1 or c3(c0) = c1")])
            .unwrap();
        assert!(!checker.has_contradiction());
    }
    #[test]
    fn check_factors_without_assuming_either_alternative() {
        let mut checker = Checker::new();
        let premise = Clause::parse("c3 = c1 or c3 = c2");
        checker.insert_clause(&premise);
        let factor = Clause::parse("c2 != c1 or c3 = c1");
        assert!(checker.check_clause(&factor));
        checker.check_line(&[factor]).unwrap();
        assert!(checker.check_line(&[Clause::parse("c3 = c1")]).is_err());
        assert!(checker
            .check_line(&[Clause::parse("c2 != c1 or c3 = c0")])
            .is_err());
        assert!(!checker.has_contradiction());
    }
    #[test]
    fn separate_existentials_do_not_supply_a_shared_witness() {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            r#"
            type T: axiom
            let f: T -> Bool = axiom
            let g: T -> Bool = axiom
            axiom first { exists(x: T) { f(x) } }
            axiom second { exists(x: T) { g(x) } }
            theorem goal { exists(x: T) { f(x) and g(x) } }
        "#,
        );
        let module = project.expect_ok("main");
        let node = project
            .get_env_by_id(module)
            .unwrap()
            .get_node_by_name("goal");
        let proof = crate::proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        assert!(matches!(
            Checker::check_proof(&project, &node, &proof),
            Err(CheckError::Unproved(_))
        ));
    }
    #[test]
    fn a_scratch_witness_never_authorizes_a_declaration() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut scope = Cow::Borrowed(&b);
        let facts = crate::normalizer::Normalizer::new();
        let mut scratch = facts.clone();
        scratch
            .normalize_value(
                &AcornValue::exists(
                    vec![AcornType::Bool],
                    AcornValue::Variable(0, AcornType::Bool),
                ),
                true,
            )
            .unwrap();
        let error = c
            .check_code(
                "let picked: Bool satisfy { picked }",
                &p,
                &mut scope,
                &facts,
                &mut scratch,
            )
            .unwrap_err();
        assert!(
            matches!(error,CheckError::Unproved(reason) if reason.contains("no matching existential premise") && reason.contains("let picked: Bool satisfy { picked }"))
        );
        assert!(!scope.name_in_use("picked"));
        assert_eq!(c.next, 0);
    }
    #[test]
    fn declaration_conditions_reuse_the_original_witness_in_local_scope() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::normalizer::Normalizer::new();
        n.normalize_value(
            &AcornValue::exists(
                vec![AcornType::Bool],
                AcornValue::Variable(0, AcornType::Bool),
            ),
            true,
        )
        .unwrap();
        let mut scope = Cow::Borrowed(&b);
        c.check_code(
            "let picked: Bool satisfy { picked }",
            &p,
            &mut scope,
            &n.clone(),
            &mut n,
        )
        .unwrap();
        let expr = crate::expression::Expression::parse_value_string("picked").unwrap();
        assert!(matches!(
            Checker::evaluate_claim(&expr, &p, &scope),
            Ok(AcornValue::Constant(c)) if c.global_name().synthetic_id()==Some(0)
        ));
        assert!(Checker::evaluate_claim(&expr, &p, &b).is_err());
        let input = n.clone();
        c.check_code("picked", &p, &mut scope, &input, &mut n)
            .unwrap();
        assert!(c
            .check_code("not picked", &p, &mut scope, &input, &mut n)
            .is_err());
    }
    #[test]
    fn a_witness_group_keeps_the_declared_order_across_claims() {
        let mut checker = Checker::new();
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut symbols = crate::normalizer::Normalizer::new();
        let b = AcornType::Bool;
        let condition = AcornValue::and(
            AcornValue::Variable(0, b.clone()),
            AcornValue::Variable(1, b.clone()).negate(),
        );
        symbols
            .normalize_value(&AcornValue::exists(vec![b.clone(), b], condition), true)
            .unwrap();
        let premises = symbols.clone();
        let mut scope = Cow::Borrowed(&bindings);
        checker
            .check_code(
                "let (first: Bool, second: Bool) satisfy { first and not second }",
                &project,
                &mut scope,
                &premises,
                &mut symbols,
            )
            .unwrap();
        for (name, id) in [("first", 0), ("second", 1)] {
            let expr = crate::expression::Expression::parse_value_string(name).unwrap();
            let value = Checker::evaluate_claim(&expr, &project, &scope).unwrap();
            assert_eq!(
                value.simple_constant_name().unwrap().synthetic_id(),
                Some(id)
            );
            assert!(!bindings.name_in_use(name));
        }
        checker
            .check_code(
                "first and not second",
                &project,
                &mut scope,
                &premises,
                &mut symbols,
            )
            .unwrap();
        assert!(checker
            .check_code("second", &project, &mut scope, &premises, &mut symbols)
            .is_err());
    }

    #[test]
    fn only_a_fresh_typed_choice_changes_the_private_scope() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::normalizer::Normalizer::new();
        let mut scope = Cow::Borrowed(&b);
        assert!(c
            .check_code(
                "let s: Bool satisfy { s }",
                &p,
                &mut scope,
                &n.clone(),
                &mut n
            )
            .is_err());
        assert!(matches!(scope, Cow::Borrowed(_)));
        c.check_code(
            "let s: Bool satisfy { true }",
            &p,
            &mut scope,
            &n.clone(),
            &mut n,
        )
        .unwrap();
        assert!(scope.name_in_use("s"));
        assert!(!b.name_in_use("s"));
        assert!(c
            .check_code(
                "let s: Bool satisfy { true }",
                &p,
                &mut scope,
                &n.clone(),
                &mut n
            )
            .is_err());
        assert!(c
            .check_code("s", &p, &mut scope, &n.clone(), &mut n)
            .is_err());
        assert!(c
            .check_code("not s", &p, &mut scope, &n.clone(), &mut n)
            .is_err());
    }
    #[test]
    fn witness_conditions_use_their_declared_names_and_types() {
        use crate::statement::{Statement, StatementInfo};
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::normalizer::Normalizer::new();
        let b = AcornType::Bool;
        n.normalize_value(
            &AcornValue::exists(vec![b.clone()], AcornValue::Variable(0, b)),
            true,
        )
        .unwrap();
        let check = |code: &str| {
            let StatementInfo::VariableSatisfy(decl) =
                Statement::parse_str_with_options(code, true)
                    .unwrap()
                    .statement
            else {
                panic!()
            };
            Checker::witness_declaration(&decl, &project, &bindings, &n).map(|(names, _)| names)
        };
        assert_eq!(
            check("let chosen: Bool satisfy { chosen }").unwrap()[0].0,
            "chosen"
        );
        assert!(check("let chosen: Bool satisfy { not chosen }").is_err());
        assert!(check("let chosen: Bool satisfy { absent }").is_err());
        assert!(check("let (x: Bool, x: Bool) satisfy { x }").is_err());
        assert!(check("let (x: Bool, y: Bool) satisfy { x }").is_err());
        assert!(!bindings.name_in_use("chosen"));
    }
    #[test]
    fn proof_statements_cannot_introduce_axioms() {
        let mut c = Checker::new();
        let p = Project::new_mock();
        let b = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::normalizer::Normalizer::new();
        let mut scope = Cow::Borrowed(&b);
        for text in [
            "true\nfalse",
            "axiom made_up { true }",
            "let a: Bool = axiom",
            "true }",
            "",
        ] {
            assert!(
                c.check_code(text, &p, &mut scope, &n.clone(), &mut n)
                    .is_err(),
                "{text}"
            );
        }
        c.check_code("true", &p, &mut scope, &n.clone(), &mut n)
            .unwrap();
        assert!(matches!(scope, Cow::Borrowed(_)));
        assert_eq!(c.next, 0);
    }
    #[test]
    fn explanation_orders_dependencies_before_the_checked_statement() {
        let mut checker = Checker::seed(&[], true);
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let normalizer = crate::normalizer::Normalizer::new();
        checker.clauses = Some(vec![Clause::impossible(), Clause::impossible()]);
        checker.reasons = Some(vec![StepReason::PreviousClaim, StepReason::Injectivity(0)]);
        let mut steps = Vec::new();
        checker.append_explanation(
            &mut steps,
            "claim",
            StepReason::EqualityResolution(1),
            &normalizer,
            &bindings,
        );
        assert_eq!(steps.len(), 3);
        assert_eq!(steps[0].reason, StepReason::PreviousClaim);
        assert_eq!(steps[1].reason, StepReason::Injectivity(0));
        assert_eq!(steps[2].statement, "claim");
    }

    #[test]
    fn resolution_records_its_own_parent() {
        let mut checker = Checker::seed(&[], true);
        checker.insert_clause(&Clause::parse("x0 != x1 or c2(x0,x1)"));
        checker.check_line(&[Clause::parse("c2(c3,c3)")]).unwrap();
        assert_eq!(checker.last_reason, Some(StepReason::EqualityResolution(0)));
    }
    #[test]
    fn resolution_accepts_only_instances_of_the_unified_diagonal() {
        let mut c = Checker::new();
        let rule = Clause::parse("c1(x0) != c1(x1) or c2(x0,x1)");
        c.insert_clause(&rule);
        assert!(c.check_clause(&Clause::parse("c2(c3,c3)")));
        assert!(!c.check_clause(&Clause::parse("c2(c3,c4)")));
        let count = c.next;
        c.insert_clause(&rule);
        assert_eq!(c.next, count);
        c.insert_clause(&Clause::parse("x0 != c3 or x1 != c4 or c5(x0,x1)"));
        assert!(c.check_clause(&Clause::parse("c5(c3,c4)")));
        assert!(!c.check_clause(&Clause::parse("c5(c4,c3)")));
    }
    #[test]
    fn a_late_conflict_preserves_the_alternative_it_denies() {
        let mut checker = Checker::new();
        for fact in [
            "c1 = c2",
            "c1 = c3 or c2 = c3 or c3 = c4",
            "c1 != c3",
            "c3 != c4",
        ] {
            checker.insert_clause(&Clause::parse(fact));
        }
        assert!(checker.has_contradiction());
        checker.check_line(&[Clause::parse("c2 = c3")]).unwrap();
        checker.check_line(&[Clause::parse("c2 != c3")]).unwrap();
        assert!(checker.check_line(&[Clause::parse("c3 = c5")]).is_err());
    }
    #[test]
    fn a_conflict_justifies_only_the_reduced_alternative() {
        let mut c = Checker::new();
        for text in ["c1 or c2 or c3", "not c1", "not c2", "not c3"] {
            c.insert_clause(&Clause::parse(text));
        }
        assert!(c.has_contradiction());
        c.check_line(&[Clause::parse("c3")]).unwrap();
        assert!(c.check_line(&[Clause::parse("c4")]).is_err());
        assert!(c.check_line(&[Clause::impossible()]).is_err());
    }
    #[test]
    fn a_denied_instance_closes_the_branch_only_with_matching_evidence() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c1(x0,x0)"));
        checker.insert_clause(&Clause::parse("not c1(c2,c2)"));
        assert!(checker.check_line(&[Clause::parse("c1(c2,c3)")]).is_err());
        assert!(!checker.has_contradiction());
        checker.check_line(&[Clause::parse("c1(c2,c2)")]).unwrap();
        assert!(checker.has_contradiction());
    }
    #[test]
    fn indirect_evidence_cannot_be_used_before_the_goal_is_negated() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac", "type T: axiom\nlet a: T = axiom\nlet b: T = axiom\nlet f: T -> Bool = axiom\naxiom all(x: T) { f(x) }\naxiom denied { f(a) implies a != b }\ntheorem goal { a != b }");
        let id = p.expect_ok("main");
        let node = p.get_env_by_id(id).unwrap().get_node_by_name("goal");
        let mut proof = crate::proof::ConcreteProof {
            direct: vec![],
            indirect: vec!["a = b".into()],
        };
        assert!(Checker::check_proof(&p, &node, &proof).is_err());
        proof.indirect.push("f(a)".into());
        Checker::check_proof(&p, &node, &proof).unwrap();
        proof.direct.push(proof.indirect.remove(0));
        assert!(Checker::check_proof(&p, &node, &proof).is_err());
    }
    #[test]
    fn refutation_needs_a_real_contradiction() {
        let mut c = Checker::new();
        c.insert_clause(&Clause::parse("c0 or c1"));
        assert!(!c
            .with_counterexample(&[Clause::parse("not c0")])
            .has_contradiction());
        for pair in [["not c0", "not c1"], ["not c1", "not c0"]] {
            assert!(c
                .with_counterexample(&pair.map(Clause::parse))
                .has_contradiction());
        }
        assert!(!c.has_contradiction());
    }
    #[test]
    fn counterexample_propagates_only_in_its_own_branch() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 or c1"));
        let before = checker.next;
        let branch = checker.with_counterexample(&[Clause::parse("not c0")]);
        assert!(branch.check_clause(&Clause::parse("c1")));
        assert!(!branch.has_contradiction());
        assert_eq!(checker.evaluate_clause(&Clause::parse("c1")), None);
        assert_eq!(checker.next, before);
        assert!(branch.next > before);
    }
    #[test]
    fn refuting_one_part_of_a_counterexample_is_sufficient() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0"));
        let negated = [Clause::parse("c1"), Clause::parse("not c0")];
        checker.check_negated_goal(&negated).unwrap();
        assert_eq!(checker.evaluate_clause(&negated[0]), None);
        assert!(!checker.has_contradiction());
    }
    #[test]
    fn negated_goal_steps_are_never_premises() {
        let mut step = crate::proof_step::ProofStep::mock("c0");
        let crate::proof_step::Rule::Assumption(info) = &mut step.rule else {
            panic!("expected an assumption")
        };
        info.source.source_type = crate::source::SourceType::NegatedGoal;
        let checker = Checker::from_assumptions(&[step]);
        assert_eq!(checker.evaluate_clause(&Clause::parse("c0")), None);
        assert_eq!(checker.next, 0);
    }
    #[test]
    fn positive_goal_requires_all_conjuncts() {
        let mut p = Project::new_mock();
        p.mock("/mock/main.ac", "let a: Bool = axiom\nlet b: Bool = axiom\naxiom known { a }\ntheorem partial { a and b }");
        let id = p.expect_ok("main");
        let node = p.get_env_by_id(id).unwrap().get_node_by_name("partial");
        let empty = crate::proof::ConcreteProof {
            direct: vec![],
            indirect: vec![],
        };
        assert!(matches!(
            Checker::check_proof(&p, &node, &empty),
            Err(CheckError::Unproved(_))
        ));
    }
    #[test]
    fn specialization_requires_one_substitution_for_the_entire_line() {
        let mut c = Checker::new();
        c.insert_clause(&Clause::parse("not c0(x0) or c1(x0)"));
        for text in ["c1(c2)", "not c0(c2) or c1(c3)", "c0(c2) or c1(c2)"] {
            assert_eq!(c.evaluate_clause(&Clause::parse(text)), None);
        }
        c.check_line(&[Clause::parse("not c0(c2) or c1(c2)")])
            .unwrap();
        c.insert_clause(&Clause::parse("c0(c2)"));
        assert!(c.check_clause(&Clause::parse("c1(c2)")));
        assert!(!c.check_clause(&Clause::parse("c1(c3)")));
    }
    use super::*;
    #[test]
    fn transitive_equalities_include_function_congruence() {
        let mut checker = Checker::new();
        for text in ["c0 = c1", "c1 = c2", "c3(c0) = c4", "c3(c2) = c5"] {
            checker.insert_clause(&Clause::parse(text));
        }
        assert!(checker.check_clause(&Clause::parse("c0 = c2")));
        assert!(checker.check_clause(&Clause::parse("c4 = c5")));
        assert!(!checker.check_clause(&Clause::parse("c4 != c5")));
    }

    #[test]
    fn explanation_indices_only_advance_for_admitted_clauses() {
        let mut checker = Checker::seed(&[], true);
        let premise = Clause::parse("c0(x0)");
        checker.insert_with_reason(&premise, Some(StepReason::PreviousClaim));
        checker.insert_clause(&premise);
        checker.insert_clause(&Clause::parse("c1"));
        assert_eq!(checker.next, 2);
        assert_eq!(
            checker.reasons.as_deref().unwrap(),
            [StepReason::PreviousClaim, StepReason::Simplification]
        );
        assert_eq!(
            checker.clauses.as_deref().unwrap(),
            [premise, Clause::parse("c1")]
        );
        assert!(Checker::new().reasons.is_none());
        assert!(Checker::new().clauses.is_none());
    }

    #[test]
    fn goal_local_patterns_do_not_copy_or_mutate_the_prefix_index() {
        let mut prefix = Checker::new();
        let pattern = Clause::parse("c1(x0)");
        prefix.insert_clause(&pattern);
        let mut local = prefix.fork_for_goal();
        local.insert_clause(&pattern);
        assert_eq!(local.next, prefix.next);
        local.insert_clause(&Clause::parse("c2(x0)"));
        assert_eq!(local.next, prefix.next + 1);
        assert!(Arc::ptr_eq(
            &prefix.generalizations,
            &local.inherited.as_ref().unwrap().0
        ));
        assert!(local.check_clause(&Clause::parse("c1(c0)")));
        assert!(local.check_clause(&Clause::parse("c2(c0)")));
        assert!(!prefix.check_clause(&Clause::parse("c2(c0)")));
    }

    #[test]
    fn patterns_stay_out_of_the_ground_graph() {
        let checker = Checker::new();
        let mut branch = checker.clone();
        let generic = Clause::parse("c0(x0)");
        assert!(Arc::ptr_eq(
            &checker.generalizations,
            &branch.generalizations
        ));
        assert!(branch.insert_clause(&generic));
        assert!(!Arc::ptr_eq(
            &checker.generalizations,
            &branch.generalizations
        ));
        assert!(!branch.check_clause(&generic));
        let instance = Clause::parse("c0(c1)");
        assert_eq!(
            branch.generalizations.find_generalization(instance.clone()),
            Some(0)
        );
        assert_eq!(branch.graph.evaluate_clause(&instance), None);
        assert_eq!(checker.generalizations.find_generalization(instance), None);
        assert_eq!(branch.next, 1);
    }

    #[test]
    fn a_counterfactual_step_is_not_a_premise() {
        let mut step = crate::proof_step::ProofStep::mock("c0");
        step.truthiness = crate::proof_step::Truthiness::Counterfactual;
        let checker = Checker::from_assumptions(std::slice::from_ref(&step));
        assert!(!checker.check_clause(&step.clause));
    }

    #[test]
    fn contradictory_assumptions_and_empty_clauses_close_the_branch() {
        let mut original = Checker::new();
        original.insert_clause(&Clause::parse("c0 = c1"));
        for last in [Clause::impossible(), Clause::parse("c0 != c1")] {
            let mut branch = original.clone();
            branch.insert_clause(&last);
            assert!(branch.has_contradiction());
        }
        assert!(!original.has_contradiction());
    }

    #[test]
    fn source_errors_preserve_parse_and_type_diagnostics() {
        let project = Project::new_mock();
        let mut env = crate::environment::Environment::new_test();
        env.add("type Foo: axiom");
        env.add("let item: Foo = axiom");
        assert!(Checker::evaluate_source("item = item", &project, &env.bindings).is_ok());
        for input in ["item", "missing", "item ="] {
            assert!(
                matches!(Checker::evaluate_source(input,&project,&env.bindings),Err(CheckError::Source(message)) if !message.is_empty())
            );
        }
    }

    #[test]
    fn distinguish_trivial_false_and_malformed_lines() {
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let mut n = crate::normalizer::Normalizer::new();
        let mut parse = |code: &str| Checker::normalize_line(code, &project, &bindings, &mut n);
        assert!(parse("true").unwrap().is_empty());
        assert_eq!(parse("false").unwrap(), vec![Clause::impossible()]);
        assert!(parse("unresolved").is_err());
    }

    #[test]
    fn evaluation_distinguishes_false_from_absent_evidence() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 = c1"));
        assert_eq!(
            checker.evaluate_clause(&Clause::parse("c0 = c1")),
            Some(true)
        );
        assert_eq!(
            checker.evaluate_clause(&Clause::parse("c0 != c1")),
            Some(false)
        );
        assert_eq!(checker.evaluate_clause(&Clause::parse("c0 != c2")), None);
        assert_eq!(checker.evaluate_clause(&Clause::parse("c0 = x0")), None);
        assert_eq!(checker.evaluate_clause(&Clause::impossible()), Some(false));
    }

    #[test]
    fn one_unknown_conjunct_rejects_the_line_without_adding_evidence() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 = c1"));
        let congruent = Clause::parse("c2(c0) = c2(c1)");
        let unknown = Clause::parse("c1 = c3");
        assert!(checker
            .check_line(&[congruent.clone(), unknown.clone()])
            .is_err());
        assert_eq!(checker.next, 1);
        assert_eq!(checker.evaluate_clause(&unknown), None);
        checker.check_line(&[congruent]).unwrap();
        assert_eq!(checker.next, 2);
        assert!(checker.check_line(&[Clause::parse("c0 != c1")]).is_err());
        assert!(!checker.has_contradiction());
    }

    #[test]
    fn goal_check_needs_a_refuted_alternative() {
        let mut checker = Checker::new();
        checker.insert_clause(&Clause::parse("c0 = c1"));
        let unknown = Clause::parse("c0 != c2");
        assert!(checker.check_negated_goal(&[]).is_err());
        assert!(checker
            .check_negated_goal(std::slice::from_ref(&unknown))
            .is_err());
        assert!(checker
            .check_negated_goal(&[Clause::parse("c0 = c1")])
            .is_err());
        checker
            .check_negated_goal(&[unknown, Clause::parse("c0 != c1")])
            .unwrap();
    }

    #[test]
    fn failed_attempts_and_indirect_lines_cannot_supply_premises() {
        let project = Project::new_mock();
        let bindings = BindingMap::new(crate::module::ModuleId::FIRST_NORMAL);
        let n = crate::normalizer::Normalizer::new();
        let checker = Checker::new();
        let mut proof = crate::proof::ConcreteProof {
            direct: vec!["false".into()],
            indirect: vec![],
        };
        let attempt = |proof: &crate::proof::ConcreteProof| {
            checker.check_direct(proof, &project, &bindings, &n, &AcornValue::Bool(false))
        };
        assert!(matches!(attempt(&proof), Err(CheckError::Unproved(_))));
        proof.direct = vec!["true".into()];
        proof.indirect = vec!["false".into()];
        assert!(matches!(attempt(&proof), Err(CheckError::Unsupported(_))));
        proof.indirect.clear();
        attempt(&proof).unwrap();
        assert!(!checker.has_contradiction());
    }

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

#[test]
fn proof_context_excludes_later_facts_and_the_goal_itself() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let p: Bool = axiom\ntheorem goal { p }\naxiom later { p }",
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    let mut proof = crate::proof::ConcreteProof {
        direct: vec![],
        indirect: vec![],
    };
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Unproved(_))
    ));
    proof.direct.push("p".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Unproved(_))
    ));
    proof.direct = vec!["later".into()];
    assert!(Checker::check_proof(&project, &node, &proof).is_err());
}

#[test]
fn check_each_direct_line_before_the_goal() {
    use crate::proof::ConcreteProof;
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        r#"
        type T: axiom
        let a: T = axiom
        let b: T = axiom
        let c: T = axiom
        let d: T = axiom
        axiom ab { a = b }
        axiom bc { b = c }
        theorem goal { a = c }
    "#,
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    let mut proof = ConcreteProof {
        direct: vec!["a = b".into(), "a = c".into()],
        indirect: vec![],
    };
    Checker::check_proof(&project, &node, &proof).unwrap();
    for bad in ["a = d", "a != c", "a = a\nfalse", "a", "unknown", "false"] {
        proof.direct[1] = bad.into();
        assert!(
            Checker::check_proof(&project, &node, &proof).is_err(),
            "{bad}"
        );
    }
    proof.direct.clear();
    Checker::check_proof(&project, &node, &proof).unwrap();
    // d is in the source environment but absent from all proof premises.
    proof.indirect.push("a = d".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Normalization(message)) if message.contains("unrecognized constant")
    ));
    // The negation of the goal is admissible on this branch, so use
    // an unrelated claim in a direct step to test missing evidence.
    proof.indirect.clear();
    proof.direct.push("a != c".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Unproved(_))
    ));
    proof.direct.clear();
    proof.indirect.push("bad input".into());
    assert!(matches!(
        Checker::check_proof(&project, &node, &proof),
        Err(CheckError::Source(_))
    ));
}

#[test]
fn an_induction_predicate_is_not_a_proof_of_its_own_application() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "type Item: axiom\nlet p: Item -> Bool = axiom\ntheorem goal(x: Item) { p(x) }",
    );
    let module = project.expect_ok("main");
    let node = project
        .get_env_by_id(module)
        .unwrap()
        .get_node_by_name("goal");
    for claim in ["goal(x)", "p(x)"] {
        let proof = crate::proof::ConcreteProof {
            direct: vec![claim.into()],
            indirect: vec![],
        };
        assert!(matches!(
            Checker::check_proof(&project, &node, &proof),
            Err(CheckError::Unproved(_))
        ));
        assert!(Checker::check_refutation(&project, &node, &[claim.into()]).is_err());
    }
    assert!(Checker::check_refutation(&project, &node, &[]).is_err());
}

#[cfg(test)]
#[test]
fn explanations_require_the_complete_proof_and_preserve_specialization_sources() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "type T: axiom\nlet a: T = axiom\nlet p: T -> Bool = axiom\naxiom all(x:T) { p(x) }\ntheorem target { p(a) }");
    let id = project.expect_ok("main");
    let node = project
        .get_env_by_id(id)
        .unwrap()
        .get_node_by_name("target");
    let mut cert = Certificate::new("target".into(), Some(vec!["p(a)".into()]));
    let history = Checker::explain_certificate(&project, &node, &cert).unwrap();
    assert_eq!(history.len(), 1);
    assert_eq!(history[0].statement, "p(a)");
    assert!(
        matches!(&history[0].reason,StepReason::Assumption(source) if source.range.start.line==3)
    );
    cert.proof.as_mut().unwrap().push("p(a)".into());
    let repeated = Checker::explain_certificate(&project, &node, &cert).unwrap();
    assert_eq!(repeated[1].reason, StepReason::PreviousClaim);
    cert.proof.as_mut().unwrap().push("unbound".into());
    assert!(Checker::explain_certificate(&project, &node, &cert).is_err());
}

#[cfg(test)]
#[test]
fn a_witness_explanation_uses_its_existential_premise() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac","type T: axiom\nlet p: T -> Bool = axiom\naxiom some { exists(x: T) { p(x) } }\ntheorem target { exists(x: T) { p(x) } }");
    let id = project.expect_ok("main");
    let node = project
        .get_env_by_id(id)
        .unwrap()
        .get_node_by_name("target");
    let cert = Certificate::new(
        "target".into(),
        Some(vec!["let y: T satisfy { p(y) }".into(), "not p(y)".into()]),
    );
    let history = Checker::explain_certificate(&project, &node, &cert).unwrap();
    assert!(
        matches!(&history[0].reason,StepReason::Skolemization(source) if source.range.start.line==2)
    );
}
