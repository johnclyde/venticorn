use venticorn::acorn_type::Datatype;
use venticorn::module::ModuleId;
// Modified for Venticorn: instantiate generic facts only for consistent proof demand.
use venticorn::acorn_type::AcornType;
use venticorn::acorn_value::AcornValue;
use venticorn::fact::Fact;
use venticorn::monomorphizer::Monomorphizer;
use venticorn::proof_step::Truthiness;
use venticorn::proposition::Source;

fn variable(name: &str) -> AcornType {
    AcornType::Variable(venticorn::acorn_type::TypeParam {
        name: name.into(),
        typeclass: None,
    })
}
fn predicate(name: &str, actuals: Vec<AcornType>) -> AcornValue {
    let instance_type = AcornType::new_functional(actuals.clone(), AcornType::Bool);
    AcornValue::new_constant(ModuleId(10), name.into(), actuals, instance_type)
}
fn claim(name: &str, actuals: Vec<AcornType>) -> AcornValue {
    let args = actuals
        .iter()
        .enumerate()
        .map(|(i, t)| AcornValue::Variable(i as u16, t.clone()))
        .collect();
    AcornValue::new_forall(
        actuals.clone(),
        AcornValue::new_apply(predicate(name, actuals), args),
    )
}
fn fact(value: AcornValue, truthiness: Truthiness) -> Fact {
    value.validate().unwrap();
    Fact::new(
        venticorn::proposition::Proposition::new(value, Source::mock()),
        truthiness,
    )
}

#[test]
fn admitted_facts_and_goals_supply_demand_in_either_order() {
    for first in [true, false] {
        for truthiness in [
            Truthiness::Factual,
            Truthiness::Hypothetical,
            Truthiness::Counterfactual,
        ] {
            let mut mono = Monomorphizer::new();
            let generic = fact(claim("f", vec![variable("V")]), Truthiness::Factual);
            let concrete = claim("f", vec![AcornType::Bool]);
            if first {
                mono.add_fact(generic.clone());
                assert!(mono.take_facts().is_empty());
            }
            mono.add_fact(fact(concrete.clone(), truthiness));
            if !first {
                mono.add_fact(generic);
            }
            let output = mono.take_facts();
            assert_eq!(output.len(), 2);
            assert!(output
                .iter()
                .any(|f| f.truthiness() == Some(Truthiness::Factual)
                    && f.as_proposition().unwrap().value == concrete));
            mono.add_monomorphs(&concrete);
            assert!(
                mono.take_facts().is_empty(),
                "repeated demand must be deduplicated"
            );
        }
    }
    let mut mono = Monomorphizer::new();
    mono.add_fact(fact(claim("f", vec![variable("V")]), Truthiness::Factual));
    let concrete = claim("f", vec![AcornType::Bool]);
    mono.add_monomorphs(&concrete);
    assert_eq!(
        mono.take_facts().len(),
        1,
        "explicit goal demand must instantiate the generic fact"
    );
    mono.add_monomorphs(&concrete);
    assert!(mono.take_facts().is_empty());
}

#[test]
fn generated_instances_preserve_transitive_definition_demand() {
    let mut mono = Monomorphizer::new();
    let t = variable("V");
    mono.add_fact(fact(
        AcornValue::new_and(claim("f", vec![t.clone()]), claim("g", vec![t])),
        Truthiness::Factual,
    ));
    mono.add_fact(fact(claim("g", vec![variable("W")]), Truthiness::Factual));
    mono.add_monomorphs(&predicate("f", vec![AcornType::Bool]));
    assert_eq!(mono.take_facts().len(), 2);
    mono.add_monomorphs(&predicate("g", vec![AcornType::Bool]));
    assert!(
        mono.take_facts().is_empty(),
        "transitive instances must be deduplicated"
    );
}

#[test]
fn conflicting_repeated_parameters_do_not_create_or_cache_an_instance() {
    let mut mono = Monomorphizer::new();
    mono.add_fact(fact(
        claim("f", vec![variable("V"), variable("V")]),
        Truthiness::Factual,
    ));
    mono.add_monomorphs(&predicate(
        "f",
        vec![
            AcornType::Bool,
            AcornType::Data(Datatype::new(ModuleId(10), "Nat".into()), vec![]),
        ],
    ));
    assert!(mono.take_facts().is_empty());
    mono.add_monomorphs(&predicate("f", vec![AcornType::Bool, AcornType::Bool]));
    let output = mono.take_facts();
    assert_eq!(output.len(), 1);
    output[0]
        .as_proposition()
        .unwrap()
        .value
        .validate()
        .unwrap();
    assert!(!output[0].as_proposition().unwrap().value.is_generic());
}

#[test]
fn incomplete_fact_substitutions_wait_without_panicking_or_emitting() {
    let mut mono = Monomorphizer::new();
    let value = AcornValue::new_and(
        claim("f", vec![variable("V")]),
        claim("g", vec![variable("W")]),
    );
    mono.add_fact(fact(value, Truthiness::Factual));
    mono.add_monomorphs(&predicate("f", vec![AcornType::Bool]));
    assert!(mono.take_facts().is_empty());
    // Matching the other occurrence separately cannot fill the missing slots.
    mono.add_monomorphs(&predicate("g", vec![AcornType::Bool]));
    assert!(mono.take_facts().is_empty());
}

#[test]
fn constant_matching_uses_declared_positions_and_rejects_wrong_arity() {
    let mut mono = Monomorphizer::new();
    mono.add_fact(fact(
        claim("ordered", vec![variable("B"), variable("A")]),
        Truthiness::Factual,
    ));
    // An inconsistent request cannot truncate a zip or contaminate later requests.
    mono.add_monomorphs(&predicate("ordered", vec![AcornType::Bool]));
    assert!(mono.take_facts().is_empty());
    let nat = AcornType::Data(Datatype::new(ModuleId(10), "Nat".into()), vec![]);
    mono.add_monomorphs(&predicate("ordered", vec![nat.clone(), AcornType::Bool]));
    let emitted = mono.take_facts();
    assert_eq!(emitted.len(), 1);
    assert_eq!(
        emitted[0].as_proposition().unwrap().value,
        claim("ordered", vec![nat, AcornType::Bool])
    );
}

#[test]
fn whole_fact_bounds_guard_phantom_actuals_before_substitution() {
    use venticorn::acorn_type::{TypeParam, Typeclass};
    let class = Typeclass {
        module_id: ModuleId(10),
        name: "Magma".into(),
    };
    let bound = AcornType::Variable(TypeParam {
        name: "T".into(),
        typeclass: Some(class.clone()),
    });
    let loose = variable("T");
    let constant = |name: &str, actual: AcornType| {
        AcornValue::new_constant(ModuleId(10), name.into(), vec![actual], AcornType::Bool)
    };
    let mut mono = Monomorphizer::new();
    mono.add_fact(fact(
        AcornValue::new_and(constant("loose", loose), constant("bound", bound)),
        Truthiness::Factual,
    ));
    for actual in [
        AcornType::Bool,
        AcornType::Arbitrary(TypeParam::unconstrained("U")),
        AcornType::Arbitrary(TypeParam {
            name: "U".into(),
            typeclass: Some(Typeclass {
                module_id: ModuleId(11),
                name: "Magma".into(),
            }),
        }),
    ] {
        mono.add_monomorphs(&constant("loose", actual.clone()));
        mono.add_monomorphs(&constant("bound", actual));
        assert!(mono.take_facts().is_empty());
    }
    let valid = AcornType::Arbitrary(TypeParam {
        name: "U".into(),
        typeclass: Some(class),
    });
    mono.add_monomorphs(&constant("loose", valid.clone()));
    let output = mono.take_facts();
    assert_eq!(
        output.len(),
        1,
        "failed requests must not poison a later valid request"
    );
    assert_eq!(
        output[0].as_proposition().unwrap().value,
        AcornValue::new_and(constant("loose", valid.clone()), constant("bound", valid))
    );
}

#[test]
fn bounds_in_binders_and_effective_types_are_checked_for_whole_fact_demand() {
    use venticorn::acorn_type::{TypeParam, Typeclass};
    let class = Typeclass {
        module_id: ModuleId(10),
        name: "Magma".into(),
    };
    let bound = AcornType::Variable(TypeParam {
        name: "T".into(),
        typeclass: Some(class.clone()),
    });
    let nested = AcornType::Data(
        Datatype::new(ModuleId(10), "Wrap".into()),
        vec![AcornType::new_functional(vec![bound.clone()], bound)],
    );
    let seed = |actual| {
        AcornValue::new_constant(ModuleId(10), "seed".into(), vec![actual], AcornType::Bool)
    };
    let mut mono = Monomorphizer::new();
    let value = AcornValue::Variable(0, nested.clone());
    let generic = AcornValue::new_and(
        seed(variable("T")),
        AcornValue::new_forall(vec![nested], AcornValue::new_equals(value.clone(), value)),
    );
    mono.add_fact(fact(generic.clone(), Truthiness::Factual));
    mono.add_monomorphs(&seed(AcornType::Bool));
    assert!(mono.take_facts().is_empty());
    let valid = AcornType::Arbitrary(TypeParam {
        name: "U".into(),
        typeclass: Some(class),
    });
    mono.add_monomorphs(&seed(valid.clone()));
    let output = mono.take_facts();
    assert_eq!(output.len(), 1);
    assert_eq!(
        output[0].as_proposition().unwrap().value,
        generic.instantiate(&[("T".into(), valid)])
    );
}

#[test]
fn generic_no_demand_facts_are_not_emitted_from_nested_binders() {
    use venticorn::acorn_type::{TypeParam, Typeclass};
    let param = TypeParam {
        name: "T".into(),
        typeclass: Some(Typeclass {
            module_id: ModuleId(10),
            name: "Magma".into(),
        }),
    };
    for value in [
        AcornValue::new_exists(
            vec![AcornType::Variable(param.clone())],
            AcornValue::Bool(false),
        ),
        AcornValue::Not(Box::new(AcornValue::new_exists(
            vec![AcornType::Variable(param.clone())],
            AcornValue::Bool(true),
        ))),
    ] {
        let mut mono = Monomorphizer::new();
        mono.add_fact(fact(value, Truthiness::Factual));
        assert!(mono.take_facts().is_empty());
    }
    let mut mono = Monomorphizer::new();
    mono.add_fact(fact(
        AcornValue::new_exists(vec![AcornType::Arbitrary(param)], AcornValue::Bool(true)),
        Truthiness::Factual,
    ));
    assert_eq!(
        mono.take_facts().len(),
        1,
        "fixed scoped types remain usable"
    );
}

#[test]
fn concrete_scope_checks_whole_fact_bounds_before_phantom_erasure() {
    use venticorn::acorn_type::TypeParam;
    use venticorn::project::Project;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "typeclass T: Marked {\n flag: Bool\n}\ntype Item: axiom\ninstance Item: Marked {\n let flag: Bool = true\n}");
    let id = project.expect_ok("main");
    let bindings = &project.get_env_by_id(id).unwrap().bindings;
    let bound = AcornType::Variable(TypeParam {
        name: "T".into(),
        typeclass: Some(bindings.get_typeclass_for_name("Marked").unwrap().clone()),
    });
    let constant = |name: &str, actual: AcornType| {
        AcornValue::new_constant(id, name.into(), vec![actual], AcornType::Bool)
    };
    let generic = AcornValue::new_and(constant("loose", variable("T")), constant("bound", bound));
    let mut mono = Monomorphizer::with_scope(bindings.proof_scope().clone());
    mono.add_fact(fact(generic.clone(), Truthiness::Factual));
    for actual in [
        AcornType::Bool,
        AcornType::Data(Datatype::new(ModuleId(id.get() + 1), "Item".into()), vec![]),
        AcornType::Data(Datatype::new(id, "Item".into()), vec![AcornType::Bool]),
    ] {
        mono.add_monomorphs(&constant("loose", actual));
        assert!(mono.take_facts().is_empty());
    }
    let valid = AcornType::Data(Datatype::new(id, "Item".into()), vec![]);
    mono.add_monomorphs(&constant("loose", valid.clone()));
    let output = mono.take_facts();
    assert_eq!(output.len(), 1);
    assert_eq!(
        output[0].as_proposition().unwrap().value,
        generic.instantiate(&[("T".into(), valid)])
    );
}

#[test]
fn variable_visits_include_bounds_inside_phantom_function_results() {
    use venticorn::acorn_type::{TypeParam, Typeclass};
    let parameter = TypeParam {
        name: "T".into(),
        typeclass: Some(Typeclass {
            module_id: ModuleId(3),
            name: "Bound".into(),
        }),
    };
    let nested = AcornType::functional(
        vec![AcornType::Bool],
        AcornType::Data(
            Datatype::new(ModuleId(7), "Box".into()),
            vec![AcornType::Variable(parameter.clone())],
        ),
    );
    let flag = AcornValue::constant(ModuleId(7), "flag".into(), vec![nested], AcornType::Bool);
    assert!(flag.all_type_variables(&|p| p == &parameter));
    assert!(!flag.all_type_variables(&|p| p.typeclass.is_none()));
    assert!(AcornType::Arbitrary(parameter).all_type_variables(&|_| false));
}

#[test]
fn a_single_nested_argument_can_complete_a_two_parameter_demand() {
    use venticorn::acorn_type::TypeParam;
    use venticorn::proposition::Proposition;
    let pair = |a, b| AcornType::Data(Datatype::new(ModuleId(10), "Pair".into()), vec![a, b]);
    let fact = Proposition::generic(
        AcornValue::new_and(
            claim("left", vec![variable("T")]),
            claim("both", vec![pair(variable("T"), variable("U"))]),
        ),
        vec![TypeParam::unconstrained("T"), TypeParam::unconstrained("U")],
        Source::mock(),
    );
    let mut mono = Monomorphizer::new();
    mono.add_fact(Fact::from(fact));
    mono.add_monomorphs(&predicate("left", vec![AcornType::Bool]));
    assert!(mono.take_monomorphic().is_empty());
    let complete = predicate("both", vec![pair(AcornType::Bool, AcornType::Bool)]);
    mono.add_monomorphs(&complete);
    assert_eq!(mono.take_monomorphic().len(), 1);
    mono.add_monomorphs(&complete);
    assert!(mono.take_monomorphic().is_empty());
}

#[test]
fn expanding_product_types_stop_but_deep_explicit_demands_remain_valid() {
    let wrap = |t| AcornType::Data(Datatype::new(ModuleId(8), "List".into()), vec![t]);
    let t = variable("T");
    let mut mono = Monomorphizer::new();
    mono.add_fact(fact(
        AcornValue::new_and(claim("grow", vec![t.clone()]), claim("grow", vec![wrap(t)])),
        Truthiness::Factual,
    ));
    mono.add_monomorphs(&predicate("grow", vec![AcornType::Bool]));
    let initial = mono.take_facts();
    assert_eq!(initial.len(), 11);
    let deep = (0..14).fold(AcornType::Bool, |t, _| wrap(t));
    mono.add_monomorphs(&predicate("grow", vec![deep.clone()]));
    assert!(!mono.take_facts().is_empty());
    mono.add_monomorphs(&predicate("grow", vec![deep]));
    assert!(mono.take_facts().is_empty());
}

#[test]
fn shorter_demands_extend_the_generation_budget_without_repeating_facts() {
    let mut mono = Monomorphizer::new();
    for i in 0..14 {
        let t = variable("T");
        mono.add_fact(fact(
            AcornValue::new_and(
                claim(&format!("edge{i}"), vec![t.clone()]),
                claim(&format!("edge{}", i + 1), vec![t]),
            ),
            Truthiness::Factual,
        ));
    }
    let demand = |i| predicate(&format!("edge{i}"), vec![AcornType::Bool]);
    mono.add_monomorphs(&demand(0));
    let early = mono.take_propositions();
    assert_eq!(early.len(), 11);
    mono.add_monomorphs(&demand(9));
    let later = mono.take_propositions();
    assert_eq!(later.len(), 3);
    assert!(later
        .iter()
        .all(|p| early.iter().all(|q| p.value != q.value)));
    mono.add_monomorphs(&demand(9));
    assert!(mono.take_facts().is_empty());
}

#[test]
fn an_indirect_shortcut_does_not_restart_the_specialization_tree() {
    let mut mono = Monomorphizer::new();
    for i in 0..14 {
        let t = variable("T");
        mono.add_fact(fact(
            AcornValue::new_and(
                claim(&format!("hop{i}"), vec![t.clone()]),
                claim(&format!("hop{}", i + 1), vec![t]),
            ),
            Truthiness::Factual,
        ));
    }
    mono.add_monomorphs(&predicate("hop0", vec![AcornType::Bool]));
    assert_eq!(mono.take_facts().len(), 11);
    let t = variable("T");
    mono.add_fact(fact(
        AcornValue::new_and(claim("short", vec![t.clone()]), claim("hop9", vec![t])),
        Truthiness::Factual,
    ));
    mono.take_facts();
    mono.add_monomorphs(&predicate("short", vec![AcornType::Bool]));
    assert!(mono.take_facts().is_empty());
    mono.add_monomorphs(&predicate("hop9", vec![AcornType::Bool]));
    assert_eq!(mono.take_facts().len(), 3);
}
