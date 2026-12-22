use venticorn::acorn_type::Datatype;
use venticorn::module::ModuleId;
// Modified for Venticorn: check concrete types across generic instantiation boundaries.
use venticorn::acorn_type::AcornType;
use venticorn::acorn_value::AcornValue;

fn variable(name: &str) -> AcornType {
    AcornType::Variable(venticorn::acorn_type::TypeParam {
        name: name.into(),
        typeclass: None,
    })
}

fn first(params: Vec<(String, AcornType)>) -> AcornValue {
    let template = AcornType::new_functional(vec![variable("T"), variable("U")], variable("T"));
    let instance_type = template.instantiate(&params);
    AcornValue::new_constant(
        ModuleId(10),
        "first".into(),
        params.into_iter().map(|(_, t)| t).collect(),
        instance_type,
    )
}

#[test]
fn nested_instantiation_distinguishes_definition_and_outer_type_names() {
    let nat = AcornType::Data(Datatype::new(ModuleId(10), "Nat".into()), vec![]);
    // The declaration's T/U are bound to the surrounding U/T respectively.
    let swapped = first(vec![
        ("T".into(), variable("U")),
        ("U".into(), variable("T")),
    ]);
    let concrete = swapped.instantiate(&[("T".into(), AcornType::Bool), ("U".into(), nat.clone())]);
    let direct = first(vec![
        ("T".into(), nat.clone()),
        ("U".into(), AcornType::Bool),
    ]);
    assert_eq!(concrete, direct);
    let nat_value = AcornValue::new_constant(ModuleId(10), "zero".into(), vec![], nat.clone());
    let application = AcornValue::new_apply(concrete, vec![nat_value, AcornValue::Bool(true)]);
    application.validate().unwrap();
    assert_eq!(application.get_type(), nat);
}

#[test]
fn repeated_actual_types_retain_both_parameter_positions() {
    let repeated = first(vec![
        ("T".into(), variable("V")),
        ("U".into(), variable("V")),
    ]);
    let concrete = repeated.instantiate(&[("V".into(), AcornType::Bool)]);
    assert_eq!(
        concrete,
        first(vec![
            ("T".into(), AcornType::Bool),
            ("U".into(), AcornType::Bool)
        ])
    );
    let application = AcornValue::new_apply(
        concrete,
        vec![AcornValue::Bool(true), AcornValue::Bool(false)],
    );
    application.validate().unwrap();
    assert_eq!(application.get_type(), AcornType::Bool);
}

#[test]
fn scoped_plain_constants_follow_the_surrounding_type_substitution() {
    let local = AcornValue::new_constant(ModuleId(10), "local".into(), vec![], variable("T"));
    let concrete = local.instantiate(&[("T".into(), AcornType::Bool)]);
    concrete.validate().unwrap();
    assert_eq!(concrete.get_type(), AcornType::Bool);
    assert!(!concrete.is_generic());
    let arbitrary = local.to_arbitrary();
    assert_eq!(
        arbitrary.get_type(),
        AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: None
        })
    );
    assert!(!arbitrary.is_generic());
}

#[test]
fn opaque_scope_types_transform_in_effective_types_and_arguments_together() {
    let scoped = AcornType::Data(Datatype::new(ModuleId(20), "T".into()), vec![]);
    let instance = first(vec![
        ("T".into(), scoped.clone()),
        ("U".into(), AcornType::Bool),
    ]);
    let generic = instance.parametrize(ModuleId(20), &["T".into()]);
    assert_eq!(
        generic,
        first(vec![
            ("T".into(), variable("T")),
            ("U".into(), AcornType::Bool)
        ])
    );
    assert_eq!(
        generic.to_arbitrary().get_type(),
        AcornType::new_functional(
            vec![
                AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
                    name: "T".into(),
                    typeclass: None
                }),
                AcornType::Bool
            ],
            AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
                name: "T".into(),
                typeclass: None
            })
        )
    );
    let plain = AcornValue::new_constant(ModuleId(20), "local".into(), vec![], scoped);
    let generic_plain = plain.parametrize(ModuleId(20), &["T".into()]);
    assert!(generic_plain.is_generic());
    assert_eq!(
        generic_plain
            .instantiate(&[("T".into(), AcornType::Bool)])
            .get_type(),
        AcornType::Bool
    );
}
