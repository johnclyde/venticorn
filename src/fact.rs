use crate::acorn_type::{AcornType, Datatype, Typeclass};
use crate::acorn_value::{AcornValue, ConstantInstance};
use crate::names::GlobalName;
use crate::potential_value::PotentialValue;
use crate::proof_scope::ProofScope;
use crate::proof_step::Truthiness;
use crate::proposition::Proposition;
use crate::source::Source;
use std::sync::Arc;

/// A defining equation with one authoritative proposition metadata record.
/// This public constructor conveys equality only, never permission to alias atoms.
#[derive(Clone, Debug)]
pub struct DefinitionFact {
    potential: PotentialValue,
    definition: AcornValue,
    proposition: Proposition,
    instance_alias: Option<InstanceAlias>,
}

#[derive(Clone, Debug)]
struct InstanceAlias {
    data: Datatype,
    class: Typeclass,
    source: Source,
}

impl DefinitionFact {
    pub fn new(
        potential: PotentialValue,
        definition: AcornValue,
        source: Source,
    ) -> Result<Self, String> {
        let params = potential.unresolved_params().to_vec();
        let constant = potential.clone().to_generic_value();
        if !matches!(constant, AcornValue::Constant(_)) {
            return Err("a definition fact requires a named constant".into());
        }
        constant.validate()?;
        definition.validate()?;
        if constant.get_type() != definition.get_type() {
            return Err("a definition fact must preserve the declared type".into());
        }
        let value = constant.inflate_function_definition(definition.clone());
        value.validate()?;
        Ok(Self {
            potential,
            definition,
            proposition: Proposition::generic(value, params, source),
            instance_alias: None,
        })
    }

    // Only checked instance admission may seal this optimization. Public definitions
    // retain an equality and cannot confer declaration or membership authority.
    pub(crate) fn checked_instance_alias(
        potential: PotentialValue,
        definition: AcornValue,
        source: Source,
        data: Datatype,
        class: Typeclass,
        member: &str,
        scope: &ProofScope,
    ) -> Result<Self, String> {
        let generic_name = GlobalName::typeclass_attribute(&class, member);
        let PotentialValue::Resolved(AcornValue::Constant(generic)) = &potential else {
            return Err("instance alias requires a fixed generic member".into());
        };
        let AcornValue::Constant(implementation) = &definition else {
            return Err("instance alias requires a checked implementation constant".into());
        };
        if generic.global_name() != &generic_name
            || generic.params != [AcornType::Data(data.clone(), vec![])]
            || !implementation.params.is_empty()
            || generic.instance_type != implementation.instance_type
            || !generic.instance_type.is_normalized()
            || scope.implementation(&data, &class) != Some(source.module)
            || source.depth != 0
            || !source.importable
            || source.source_type
                != crate::source::SourceType::TypeDefinition(
                    data.name.clone(),
                    format!("instance.{}.{}", class.name, member),
                )
            || !scope.has_class_membership(&data, &class)
        {
            return Err("invalid checked instance alias metadata".into());
        }
        let mut result = Self::new(potential, definition, source.clone())?;
        if result.proposition.has_generic()
            || result.proposition.truthiness() != Truthiness::Factual
        {
            return Err("instance alias must be a fixed factual definition".into());
        }
        result.instance_alias = Some(InstanceAlias {
            data,
            class,
            source,
        });
        Ok(result)
    }

    pub(crate) fn instance_alias_in_scope(
        &self,
        scope: &ProofScope,
    ) -> Option<(&ConstantInstance, &ConstantInstance)> {
        let alias = self.instance_alias.as_ref()?;
        if self.proposition.has_generic()
            || self.proposition.truthiness() != Truthiness::Factual
            || self.proposition.source != alias.source
            || scope.implementation(&alias.data, &alias.class) != Some(alias.source.module)
            || !scope.has_class_membership(&alias.data, &alias.class)
        {
            return None;
        }
        let PotentialValue::Resolved(AcornValue::Constant(generic)) = &self.potential else {
            return None;
        };
        let AcornValue::Constant(implementation) = &self.definition else {
            return None;
        };
        Some((generic, implementation))
    }

    pub fn potential(&self) -> &PotentialValue {
        &self.potential
    }

    pub fn definition(&self) -> &AcornValue {
        &self.definition
    }

    pub fn proposition(&self) -> &Proposition {
        &self.proposition
    }

    pub fn into_proposition(self) -> Proposition {
        self.proposition
    }

    pub(crate) fn with_truthiness(mut self, role: Truthiness) -> Self {
        if role != self.proposition.truthiness() {
            self.instance_alias = None;
        }
        self.proposition = self.proposition.with_truthiness(role);
        self
    }

    // Expansion may change an equation. Such a fact keeps the resulting proposition,
    // but no longer carries a defining payload that describes the pre-expansion value.
    pub(crate) fn prepare(self, transform: impl FnOnce(Proposition) -> Proposition) -> Fact {
        let proposition = transform(self.proposition.clone());
        if proposition.value == self.proposition.value
            && proposition.params == self.proposition.params
        {
            let instance_alias = if proposition.source == self.proposition.source
                && proposition.truthiness() == self.proposition.truthiness()
            {
                self.instance_alias
            } else {
                None
            };
            Fact::Definition(Self {
                proposition,
                instance_alias,
                ..self
            })
        } else {
            Fact::from(proposition)
        }
    }
}

/// A statement available under a particular proof context.
#[derive(Clone, Debug)]
pub enum Fact {
    Proposition(Arc<Proposition>),
    Definition(DefinitionFact),
    /// A declaration relation, never an independent grant of proof authority.
    Instance(Datatype, Typeclass, Source),
    /// The complete, deduplicated ancestry of a declared typeclass.
    Extends(Typeclass, std::collections::BTreeSet<Typeclass>, Source),
}

impl std::fmt::Display for Fact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fact::Proposition(prop) => write!(f, "{prop}"),
            Fact::Definition(definition) => write!(f, "definition {}", definition.proposition()),
            Fact::Extends(child, bases, _) => {
                if bases.is_empty() {
                    return write!(f, "{} extends nothing", child.name);
                }
                let mut names: Vec<_> = bases.iter().map(|base| base.name.as_str()).collect();
                names.sort_unstable();
                write!(f, "{} extends {}", child.name, names.join(", "))
            }
            Fact::Instance(data, class, _) => write!(f, "instance {}: {}", data.name, class.name),
        }
    }
}

impl From<Proposition> for Fact {
    fn from(proposition: Proposition) -> Self {
        Fact::Proposition(Arc::new(proposition))
    }
}

impl Fact {
    /// Construct a fresh proposition with the source's default lexical role.
    /// Existing propositions should retain their metadata through Fact::new.
    pub fn proposition(value: AcornValue, source: Source) -> Self {
        Fact::from(Proposition::new(value, source))
    }

    /// The only defining equations that can identify atoms during normalization
    /// are checked instance aliases visible in this exact proof scope.
    pub(crate) fn normalization_alias(
        &self,
        scope: &ProofScope,
    ) -> Option<(&ConstantInstance, &ConstantInstance)> {
        match self {
            Fact::Definition(definition) => definition.instance_alias_in_scope(scope),
            _ => None,
        }
    }

    pub fn is_instance(&self) -> bool {
        matches!(self, Fact::Instance(..))
    }

    pub fn source(&self) -> &Source {
        match self {
            Fact::Proposition(proposition) => &proposition.source,
            Fact::Definition(definition) => &definition.proposition.source,
            Fact::Instance(_, _, source) | Fact::Extends(_, _, source) => source,
        }
    }

    // Compatibility constructor records the explicit role on the proposition.
    pub fn new(proposition: Proposition, truthiness: Truthiness) -> Fact {
        Fact::from(proposition.with_truthiness(truthiness))
    }

    pub fn as_proposition(&self) -> Option<&Proposition> {
        match self {
            Fact::Proposition(proposition) => Some(proposition),
            Fact::Definition(definition) => Some(definition.proposition()),
            Fact::Instance(..) | Fact::Extends(..) => None,
        }
    }

    pub fn truthiness(&self) -> Option<Truthiness> {
        self.as_proposition().map(Proposition::truthiness)
    }

    // Compatibility view derives the role rather than storing another copy.
    pub fn into_proposition(self) -> Option<(Proposition, Truthiness)> {
        match self {
            Fact::Proposition(proposition) => {
                let truthiness = proposition.truthiness();
                Some((Arc::unwrap_or_clone(proposition), truthiness))
            }
            Fact::Definition(definition) => {
                let proposition = definition.into_proposition();
                let truthiness = proposition.truthiness();
                Some((proposition, truthiness))
            }
            Fact::Instance(..) | Fact::Extends(..) => None,
        }
    }

    pub fn local(&self) -> bool {
        matches!(self.truthiness(), Some(role) if role != Truthiness::Factual)
    }

    // Substitutes known type variables, preserving those not provided and the role.
    pub fn instantiate(&self, params: &[(String, AcornType)]) -> Fact {
        match self {
            Fact::Proposition(proposition) => Fact::from(proposition.instantiate(params)),
            // Substitution consumes the defining relationship; no alias capability survives.
            Fact::Definition(definition) => Fact::from(definition.proposition.instantiate(params)),
            Fact::Extends(..) => self.clone(),
            Fact::Instance(data, class, source) => {
                Fact::Instance(data.clone(), class.clone(), source.clone())
            }
        }
    }
}

#[cfg(test)]
mod definition_tests {
    use super::*;
    use crate::acorn_type::TypeParam;
    use crate::names::{GlobalName, LocalName};
    use crate::normalizer::Normalizer;
    use crate::source::SourceType;

    #[test]
    fn definition_view_preserves_complete_formals_source_and_context() {
        let formals = vec![
            TypeParam {
                name: "Phantom".into(),
                typeclass: Some(Typeclass {
                    module_id: crate::module::ModuleId(7),
                    name: "Marked".into(),
                }),
            },
            TypeParam::unconstrained("Other"),
        ];
        let potential = PotentialValue::constant_named(
            GlobalName::new(crate::module::ModuleId(3), LocalName::unqualified("flag")),
            AcornType::Bool,
            formals.clone(),
        );
        let value = potential.clone().to_generic_value();
        let source = Source::constant_definition(
            crate::module::ModuleId(3),
            Default::default(),
            4,
            value.clone(),
            "flag",
        );
        let definition =
            DefinitionFact::new(potential.clone(), AcornValue::Bool(true), source.clone())
                .unwrap()
                .with_truthiness(Truthiness::Counterfactual);
        assert_eq!(definition.potential(), &potential);
        assert_eq!(definition.definition(), &AcornValue::Bool(true));
        let fact = Fact::Definition(definition);
        let proposition = fact.as_proposition().unwrap();
        assert_eq!(proposition.params, formals);
        assert_eq!(
            proposition.value,
            AcornValue::equals(value, AcornValue::Bool(true))
        );
        assert_eq!(fact.source(), &source);
        assert_eq!(fact.truthiness(), Some(Truthiness::Counterfactual));
        let partial = fact.instantiate(&[("Other".into(), AcornType::Bool)]);
        assert!(matches!(partial, Fact::Proposition(_)));
        let partial = partial.as_proposition().unwrap();
        assert_eq!(partial.params, formals[..1]);
        assert!(partial.has_generic());
        assert_eq!(partial.truthiness(), Truthiness::Counterfactual);
        assert_eq!(partial.source.depth, 4);
        assert_eq!(partial.source.range, source.range);
        assert_eq!(partial.source.importable, source.importable);
        let SourceType::ConstantDefinition(AcornValue::Constant(reference), _) =
            &partial.source.source_type
        else {
            panic!("definition metadata retained")
        };
        assert_eq!(reference.params[0], AcornType::Variable(formals[0].clone()));
        assert_eq!(reference.params[1], AcornType::Bool);
        assert!(Normalizer::new().normalize_monomorphic_fact(fact).is_err());
    }

    #[test]
    fn definition_expansion_keeps_only_consistent_payloads() {
        let potential =
            PotentialValue::constant(crate::module::ModuleId(1), "flag", AcornType::Bool, vec![]);
        let original =
            DefinitionFact::new(potential, AcornValue::Bool(true), Source::mock()).unwrap();
        let stamped = original.clone().prepare(|mut p| {
            p.source.depth = 2;
            p.source.importable = false;
            p.with_truthiness(Truthiness::Hypothetical)
        });
        assert!(matches!(stamped, Fact::Definition(_)));
        assert_eq!(stamped.source().depth, 2);
        assert!(!stamped.source().importable);
        assert_eq!(stamped.truthiness(), Some(Truthiness::Hypothetical));
        let changed = original.prepare(|p| p.with_value(AcornValue::Bool(true)));
        assert!(matches!(changed, Fact::Proposition(_)));
        assert_eq!(
            changed.as_proposition().unwrap().value,
            AcornValue::Bool(true)
        );
    }

    #[test]
    fn definition_constructor_checks_types_and_lowers_an_explicit_equation() {
        let potential =
            PotentialValue::constant(crate::module::ModuleId(1), "flag", AcornType::Bool, vec![]);
        let definition =
            DefinitionFact::new(potential.clone(), AcornValue::Bool(true), Source::mock()).unwrap();
        let expected = definition.proposition().clone();
        let mut normalizer = Normalizer::new();
        let steps = normalizer
            .normalize_monomorphic_fact(Fact::Definition(definition))
            .unwrap();
        assert!(!steps.is_empty());
        assert!(steps
            .iter()
            .all(|step| step.truthiness == Truthiness::Factual));
        let direct = Normalizer::new()
            .normalize_monomorphic_fact(Fact::from(expected))
            .unwrap();
        assert_eq!(steps.len(), direct.len());
        for (actual, expected) in steps.iter().zip(&direct) {
            assert_eq!(actual.clause, expected.clause);
        }
        let lambda = AcornValue::Lambda(
            vec![AcornType::Bool],
            Box::new(AcornValue::Variable(0, AcornType::Bool)),
        );
        assert!(DefinitionFact::new(potential, lambda.clone(), Source::mock()).is_err());
        assert!(DefinitionFact::new(
            PotentialValue::Resolved(AcornValue::Bool(true)),
            AcornValue::Bool(true),
            Source::mock()
        )
        .is_err());
        let function = PotentialValue::constant(
            crate::module::ModuleId(1),
            "identity",
            lambda.get_type(),
            vec![],
        );
        let definition = DefinitionFact::new(function, lambda, Source::mock()).unwrap();
        assert!(matches!(
            definition.proposition().value,
            AcornValue::ForAll(..)
        ));
        definition.proposition().value.validate().unwrap();
    }
}

#[cfg(test)]
mod display_tests {
    use super::*;

    #[test]
    fn extends_displays_names_in_lexical_order_even_across_modules() {
        let class = |module_id, name: &str| Typeclass {
            module_id,
            name: name.into(),
        };
        let display = |bases| {
            Fact::Extends(
                class(crate::module::ModuleId(3), "Child"),
                bases,
                Source::mock(),
            )
            .to_string()
        };
        assert_eq!(display(Default::default()), "Child extends nothing");
        assert_eq!(
            display(
                [
                    class(crate::module::ModuleId(1), "Zed"),
                    class(crate::module::ModuleId(2), "Alpha")
                ]
                .into()
            ),
            "Child extends Alpha, Zed"
        );
    }
}

#[cfg(test)]
#[test]
fn cloned_fact_shares_its_proposition_but_preserves_local_roles() {
    let original = Fact::proposition(AcornValue::Bool(true), Source::mock());
    let copy = original.clone();
    assert!(std::ptr::eq(
        original.as_proposition().unwrap(),
        copy.as_proposition().unwrap()
    ));
    let role = original.truthiness().unwrap();
    let (value, _) = copy.into_proposition().unwrap();
    let other = if role == Truthiness::Counterfactual {
        Truthiness::Factual
    } else {
        Truthiness::Counterfactual
    };
    assert_eq!(Fact::new(value, other).truthiness(), Some(other));
    assert_eq!(original.truthiness(), Some(role));
}
