// Modified for Venticorn.
use std::collections::HashMap;
use std::fmt;

use crate::acorn_type::AcornType;
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::fact::Fact;
use crate::names::GlobalName;
use crate::potential_value::PotentialValue;
use crate::proof_step::Truthiness;
use crate::proposition::{MonomorphicProposition, Proposition};
use crate::type_unifier::{TypeUnifier, UnificationError};
use std::sync::Arc;

/// A sorted substitution of type variables belonging to one fact.
#[derive(PartialEq, Eq, Clone)]
struct PropParams {
    params: Vec<(String, AcornType)>,
}

impl PropParams {
    fn new(params: impl IntoIterator<Item = (String, AcornType)>) -> Self {
        let mut params: Vec<_> = params.into_iter().collect();
        params.sort();
        Self { params }
    }
}

/// Actual types for a constant, kept in declaration order rather than fact-name order.
#[derive(PartialEq, Eq, Clone)]
struct ConstantParams {
    params: Vec<AcornType>,
}

impl fmt::Display for ConstantParams {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for (i, t) in self.params.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", t)?;
        }
        Ok(())
    }
}

impl ConstantParams {
    fn new(params: Vec<AcornType>) -> Self {
        Self { params }
    }

    /// Match a single demand. In particular, preserve the exact missing
    /// instance even when the constrained parameter is nested in a family.
    fn match_demand<'t>(
        &'t self,
        demand: &'t Self,
        scope: &crate::proof_scope::ProofScope,
        formals: &[crate::acorn_type::TypeParam],
    ) -> Result<PropParams, UnificationError<'t>> {
        if self.params.len() != demand.params.len() {
            return Err(UnificationError::Mismatch);
        }
        let mut unifier = TypeUnifier::new(scope);
        for (pattern, actual) in self.params.iter().zip(&demand.params) {
            unifier.match_instance(pattern, actual)?;
        }
        // A single constant may mention only a subset of the formals, or
        // encode several of them inside a single nested argument.
        if formals
            .iter()
            .any(|formal| unifier.get(&formal.name).is_none())
        {
            return Err(UnificationError::Mismatch);
        }
        Ok(PropParams::new(unifier.into_mapping()))
    }

    /// Every replacement type must be fixed before it can drive proof search.
    fn assert_full(&self) {
        for t in &self.params {
            assert!(!t.is_generic(), "bad monomorphization: {}", self);
        }
    }
}

/// A generic proposition, its proof role and the complete substitutions already emitted.
#[derive(Clone)]
struct GenericPropInfo {
    proposition: Arc<Proposition>,
    /// Partial substitutions from several constants are not combined.
    instantiations: Vec<(PropParams, u8)>,
}

/// A canonical generic constant's demands and occurrences share one index entry.
#[derive(Clone, Default)]
struct GenericConstantInfo {
    instantiations: Vec<(ConstantParams, u8)>,
    occurrences: Vec<(usize, ConstantParams)>,
}

/// A helper structure to determine which monomorphs are necessary.
/// Tracks the generic constants used by each fact and the concrete instances needed by proofs.
#[derive(Clone)]
pub struct Monomorphizer {
    /// Immutable lexical authority; relation facts cannot grant or revive memberships.
    scope: crate::proof_scope::ProofScope,
    /// Generic propositions retain their own independent type-variable namespaces.
    prop_info: Vec<GenericPropInfo>,

    /// Facts that are fully monomorphized.
    /// The Monomorphizer only writes to this, never reads.
    output: Vec<MonomorphicProposition>,

    /// Facts, goals and definitions request concrete instances in declaration order.
    constant_info: HashMap<GlobalName, GenericConstantInfo>,
    /// Concrete definitions can hide generic calls. Follow them only when the
    /// defined constant occurs in a requested expression.
    dependencies: HashMap<GlobalName, Vec<ConstantInstance>>,
    expanded_at: HashMap<GlobalName, u8>,
}

// Generation zero is requested by a goal or local fact. Only following
// a new specialization consumes another generation.
const MAX_GENERATION: u8 = 10;

fn exceeds_nesting(ty: &AcornType, remaining: usize) -> bool {
    match ty {
        AcornType::Data(_, args) if !args.is_empty() => {
            remaining == 0 || args.iter().any(|t| exceeds_nesting(t, remaining - 1))
        }
        AcornType::Function(f) => {
            f.arg_types.iter().any(|t| exceeds_nesting(t, remaining))
                || exceeds_nesting(&f.return_type, remaining)
        }
        _ => false,
    }
}

impl Monomorphizer {
    pub fn new() -> Monomorphizer {
        Self::with_scope(crate::proof_scope::ProofScope::default())
    }

    pub fn with_scope(scope: crate::proof_scope::ProofScope) -> Self {
        Monomorphizer {
            scope,
            prop_info: vec![],
            output: vec![],
            constant_info: HashMap::new(),
            dependencies: HashMap::new(),
            expanded_at: HashMap::new(),
        }
    }

    pub(crate) fn proof_scope(&self) -> &crate::proof_scope::ProofScope {
        &self.scope
    }

    /// Adds a fact that could be either generic or monomorphic.
    pub fn add_fact(&mut self, fact: Fact) {
        self.insert_fact(fact, true);
    }

    /// Index the fact itself even when its concrete mentions should
    /// not trigger specializations of unrelated generic laws.
    pub(crate) fn insert_fact(&mut self, fact: Fact, demand: bool) {
        match fact {
            Fact::Proposition(proposition) => {
                if !demand
                    && matches!(
                        proposition.source.source_type,
                        crate::source::SourceType::TypeDefinition(..)
                    )
                {
                    self.index_member_equation(&proposition.value);
                }
                self.add_proposition(proposition, demand);
            }
            Fact::Definition(definition) => {
                if !demand {
                    self.index_definition(&definition);
                }
                self.add_proposition(Arc::new(definition.into_proposition()), demand)
            }
            // Only the immutable scope establishes bounds. An imported or
            // replayed relation cannot enlarge it or produce a proposition.
            Fact::Extends(..) => {}
            Fact::Instance(data, class, _) => {
                // Reflections must already belong to the captured lexical scope.
                // They cannot revive denied or not-yet-visible memberships.
                if !self.scope.has_class_membership(&data, &class) {
                    return;
                }
                // The immutable scope already contains all allowed relations;
                // no output or mutable membership table is needed.
            }
        }
    }

    // A concrete definition can hide a generic call, directly or through
    // an earlier definition. Dependencies request instances, never facts.
    fn index_definition(&mut self, definition: &crate::fact::DefinitionFact) {
        let PotentialValue::Resolved(AcornValue::Constant(c)) = definition.potential() else {
            return;
        };
        if !c.params.is_empty() {
            return;
        }
        let mut uses = vec![];
        definition.definition().find_constants(
            &|x| {
                !x.is_generic()
                    && (!x.params.is_empty() || self.dependencies.contains_key(x.global_name()))
            },
            &mut uses,
        );
        if !uses.is_empty() {
            self.dependencies.entry(c.key()).or_default().extend(uses);
        }
    }

    // For a member defined as foo<Bar>(x) = qux, a goal about qux can
    // need a generic law about foo. Index this direction only on concrete
    // names. The usual substitution checks still enforce the proof scope.
    fn index_member_equation(&mut self, mut value: &AcornValue) {
        while let AcornValue::ForAll(_, body) = value {
            value = body
        }
        let AcornValue::Binary(crate::acorn_value::BinaryOp::Equals, lhs, rhs) = value else {
            return;
        };
        let mut head = lhs.as_ref();
        while let AcornValue::Application(app) = head {
            head = &app.function
        }
        let AcornValue::Constant(member) = head else {
            return;
        };
        if member.params.is_empty() || member.is_generic() {
            return;
        }
        rhs.for_each_constant(&mut |c| {
            if c.params.is_empty() && !c.is_generic() {
                let demands = self.dependencies.entry(c.key()).or_default();
                if !demands.contains(member) {
                    demands.push(member.clone())
                }
            }
        });
    }

    fn add_proposition(&mut self, proposition: Arc<Proposition>, demand: bool) {
        if proposition.validate_params().is_err() {
            return;
        }
        if demand {
            self.add_monomorphs(&proposition.value);
        }

        let i = self.prop_info.len();
        let mut instances = vec![];
        proposition
            .value
            .find_constants(&|c| !c.params.is_empty() && c.is_generic(), &mut instances);
        if instances.is_empty() {
            // A generic fact without a constant demand cannot yet be specialized safely.
            let Ok(proposition) = Arc::unwrap_or_clone(proposition).into_monomorphic() else {
                return;
            };

            // There's nothing to monomorphize here. Just output it.
            self.output.push(proposition);
            return;
        }

        self.prop_info.push(GenericPropInfo {
            proposition,
            instantiations: vec![],
        });

        // Store a reference to our generic instances in the index
        for c in &instances {
            let constant_key = c.key();
            let params = ConstantParams::new(c.type_arguments().cloned().collect());
            self.constant_info
                .entry(constant_key)
                .or_default()
                .occurrences
                .push((i, params));
        }

        // Check how this new generic fact should be monomorphized
        for c in instances {
            if let Some(info) = self.constant_info.get(c.global_name()) {
                let instance_params = ConstantParams::new(c.type_arguments().cloned().collect());
                for (monomorph_params, generation) in info.instantiations.clone() {
                    self.try_to_monomorphize_prop(
                        i,
                        &instance_params,
                        &monomorph_params,
                        generation,
                    );
                }
            }
        }
    }

    /// Extract checked monomorphic propositions without weakening their metadata guarantee.
    pub fn take_monomorphic(&mut self) -> Vec<MonomorphicProposition> {
        std::mem::take(&mut self.output)
    }

    /// Compatibility output recovers the general representation without cloning.
    pub fn take_propositions(&mut self) -> Vec<Proposition> {
        self.take_monomorphic()
            .into_iter()
            .map(MonomorphicProposition::into_proposition)
            .collect()
    }

    /// Compatibility output derives each role from the moved proposition.
    pub fn take_output(&mut self) -> Vec<(Proposition, Truthiness)> {
        self.take_propositions()
            .into_iter()
            .map(|proposition| {
                let truthiness = proposition.truthiness();
                (proposition, truthiness)
            })
            .collect()
    }

    /// Compatibility collection; each proposition and role move without cloning.
    pub fn take_facts(&mut self) -> Vec<Fact> {
        self.take_propositions()
            .into_iter()
            .map(Fact::from)
            .collect()
    }

    /// Monomorphizes a generic constant.
    /// For every fact that uses this constant, we want to monomorphize the fact to use this
    /// form of the generic constant.
    fn monomorphize_matching_props(
        &mut self,
        constant_key: &GlobalName,
        monomorph_params: &ConstantParams,
        generation: u8,
    ) {
        monomorph_params.assert_full();
        let info = self.constant_info.entry(constant_key.clone()).or_default();
        if let Some((_, best)) = info
            .instantiations
            .iter_mut()
            .find(|(params, _)| params == monomorph_params)
        {
            if *best <= generation {
                return;
            }
            *best = generation;
        } else {
            info.instantiations
                .push((monomorph_params.clone(), generation));
        }

        // Clone only this constant's occurrences before recursive demand updates.
        for (prop_id, instance_params) in info.occurrences.clone() {
            self.try_to_monomorphize_prop(prop_id, &instance_params, monomorph_params, generation);
        }
    }

    /// Try to monomorphize the given fact so that the given params match.
    /// The instance params are the way this instance was parametrized in the fact.
    /// The monomorph params are how we would like to parametrize this instance.
    /// It may or may not be possible to match them up.
    /// For example, this may be a fact about `foo<bool, T>`, and our goal
    /// is saying something about `foo<Nat, Nat>`.
    fn try_to_monomorphize_prop(
        &mut self,
        prop_id: usize,
        instance_params: &ConstantParams,
        monomorph_params: &ConstantParams,
        generation: u8,
    ) {
        let formals = &self.prop_info[prop_id].proposition.params;
        // A missing instance is final for this scope. Adding a reflected
        // relation later cannot make the substitution admissible.
        let Ok(prop_params) = instance_params.match_demand(monomorph_params, &self.scope, formals)
        else {
            return;
        };

        let previous = self.prop_info[prop_id]
            .instantiations
            .iter()
            .position(|(params, _)| *params == prop_params);
        if previous.is_some_and(|i| self.prop_info[prop_id].instantiations[i].1 <= generation) {
            return;
        }

        // Check every formal, value and definition bound before substitution and emission.
        let Ok(monomorphic_prop) = self.prop_info[prop_id]
            .proposition
            .try_instantiate(&prop_params.params, &self.scope)
        else {
            return;
        };
        let Ok(monomorphic_prop) = monomorphic_prop.into_monomorphic() else {
            // Matching one constant may leave other type variables in the fact unresolved.
            // Do not emit or remember an incomplete substitution.
            return;
        };
        // A shorter path can reveal new dependencies. Never emit the same
        // checked proposition twice, even after output has been consumed.
        let seen = &mut self.prop_info[prop_id].instantiations;
        if let Some(i) = previous {
            seen[i].1 = generation;
        } else {
            seen.push((prop_params, generation));
        }
        if generation < MAX_GENERATION {
            self.expand(monomorphic_prop.value(), generation + 1);
        }
        if previous.is_none() {
            self.output.push(monomorphic_prop);
        }
    }

    pub fn add_monomorphs(&mut self, value: &AcornValue) {
        self.expand(value, 0);
    }

    fn expand(&mut self, value: &AcornValue, generation: u8) {
        value.for_each_constant(&mut |c| self.demand_constant(c, generation));
    }

    fn demand_constant(&mut self, c: &ConstantInstance, generation: u8) {
        if c.params.is_empty() {
            if let Some(uses) = self.dependencies.get(c.global_name()) {
                if self
                    .expanded_at
                    .get(c.global_name())
                    .is_some_and(|best| *best <= generation)
                {
                    return;
                }
                self.expanded_at.insert(c.key(), generation);
                for dep in uses.clone() {
                    self.demand_constant(&dep, generation);
                }
            }
        } else if !c.is_generic() {
            // A recursive generic law can produce larger types indefinitely.
            // Limit inferred dependencies only. An explicit request still runs.
            if generation > 0 && c.type_arguments().any(|ty| exceeds_nesting(ty, 3)) {
                return;
            }
            self.monomorphize_matching_props(
                c.global_name(),
                &ConstantParams::new(c.type_arguments().cloned().collect()),
                generation,
            );
        }
    }
}

#[cfg(test)]
mod membership_fact_tests {
    use super::*;
    use crate::acorn_type::{Datatype, TypeParam, Typeclass};
    use crate::project::Project;
    use crate::proof_scope::ProofScope;
    use crate::proposition::{Source, SourceType};
    use crate::prover::{Outcome, Prover};

    #[test]
    fn nested_demands_report_the_missing_instance_and_discard_partial_bindings() {
        let bound = Typeclass {
            module_id: crate::module::ModuleId(2),
            name: "Marked".into(),
        };
        let data = Datatype::new(crate::module::ModuleId(3), "Item".into());
        let wrap = |x| {
            AcornType::Data(
                Datatype::new(crate::module::ModuleId(4), "Box".into()),
                vec![x],
            )
        };
        let formals = [
            TypeParam::unconstrained("T"),
            TypeParam {
                name: "U".into(),
                typeclass: Some(bound.clone()),
            },
        ];
        let pattern = ConstantParams::new(vec![
            AcornType::Variable(formals[0].clone()),
            wrap(AcornType::Variable(formals[1].clone())),
        ]);
        let demand = ConstantParams::new(vec![
            AcornType::Bool,
            wrap(AcornType::Data(data.clone(), vec![])),
        ]);
        let mut allowed = ProofScope::default();
        allowed.record_instance(data.module_id, &data.name, &bound);
        let mut denied = allowed.clone();
        denied.deny_instance(data.module_id, &data.name, &bound);
        assert_eq!(
            pattern.match_demand(&demand, &denied, &formals).err(),
            Some(UnificationError::MissingInstance(&data, &bound))
        );
        let result = pattern.match_demand(&demand, &allowed, &formals).unwrap();
        assert_eq!(
            result.params,
            vec![
                ("T".into(), AcornType::Bool),
                ("U".into(), AcornType::Data(data, vec![]))
            ]
        );
    }

    #[test]
    fn reflected_membership_cannot_grant_or_revive_bounded_proof_authority() {
        let class = Typeclass {
            module_id: crate::module::ModuleId(2),
            name: "Marked".into(),
        };
        let foreign = Typeclass {
            module_id: crate::module::ModuleId(9),
            name: "Marked".into(),
        };
        let data = Datatype::new(crate::module::ModuleId(3), "Item".into());
        let actual = AcornType::Data(data.clone(), vec![]);
        let formal = AcornType::Variable(TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        });
        let predicate = |actual| {
            AcornValue::constant(
                crate::module::ModuleId(2),
                "flag".into(),
                vec![actual],
                AcornType::Bool,
            )
        };
        let law = Fact::new(
            Proposition::new(predicate(formal), Source::mock()),
            Truthiness::Factual,
        );
        let goal = Proposition::new(predicate(actual), Source::mock());
        let reflection = Fact::Instance(
            data.clone(),
            class.clone(),
            Source {
                module: data.module_id,
                source_type: SourceType::Instance(data.name.clone(), class.name.clone()),
                ..Source::mock()
            },
        );
        assert!(reflection.as_proposition().is_none());
        assert!(reflection.truthiness().is_none());
        assert!(reflection.clone().into_proposition().is_none());
        let mut allowed = ProofScope::default();
        allowed.record_instance(data.module_id, &data.name, &class);
        let mut denied = allowed.clone();
        denied.deny_instance(data.module_id, &data.name, &class);
        let mut wrong_owner = ProofScope::default();
        wrong_owner.record_instance(data.module_id, &data.name, &foreign);
        let project = Project::new_mock();
        for (scope, expected) in [
            (ProofScope::default(), Outcome::Exhausted),
            (denied, Outcome::Exhausted),
            (wrong_owner, Outcome::Exhausted),
            (allowed, Outcome::Success),
        ] {
            for reflect_first in [true, false] {
                let original_scope = scope.clone();
                let mut mono = Monomorphizer::with_scope(scope.clone());
                mono.add_fact(reflection.clone());
                assert_eq!(mono.scope, original_scope);
                assert!(mono.take_output().is_empty());
                let mut prover = Prover::with_scope(&project, false, scope.clone());
                if reflect_first {
                    prover.add_fact(reflection.clone());
                }
                prover.add_fact(law.clone());
                if !reflect_first {
                    prover.add_fact(reflection.clone());
                }
                let mut context = crate::goal::Goal::new(
                    &crate::environment::Environment::new(crate::module::ModuleId(2)),
                    goal.clone(),
                    0,
                    0,
                    0,
                )
                .unwrap();
                context.proof_scope = scope.clone();
                prover.set_goal(&context);
                let mut shallow = prover.clone();
                assert_eq!(prover.quick_search(), expected);
                assert_eq!(shallow.quick_verification_search(), expected);
                if expected == Outcome::Success {
                    assert!(prover.get_proof().is_some());
                }
            }
        }
    }
}

#[cfg(test)]
mod extension_tests {
    use super::Monomorphizer;
    use crate::{acorn_type::Typeclass, fact::Fact, source::Source};
    #[test]
    fn a_reflected_extension_cannot_grant_a_bound() {
        let tc = |name: &str| Typeclass {
            module_id: crate::module::ModuleId(1),
            name: name.into(),
        };
        let (child, base) = (tc("Child"), tc("Base"));
        let relation = Fact::Extends(child.clone(), [base.clone()].into(), Source::mock());
        assert!(relation.as_proposition().is_none());
        let mut mono = Monomorphizer::new();
        mono.add_fact(relation.clone());
        mono.add_fact(relation);
        assert!(!mono.proof_scope().extends(&child, &base));
        assert!(mono.take_output().is_empty());
    }
}
