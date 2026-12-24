use venticorn::acorn_type::{AcornType, Datatype, TypeParam, Typeclass};
use venticorn::acorn_value::{AcornValue, ConstantInstance};
use venticorn::module::ModuleId;
use venticorn::names::{GlobalName, LocalName};

fn bounded(owner: u16, name: &str) -> TypeParam {
    TypeParam {
        name: name.into(),
        typeclass: Some(Typeclass {
            module_id: ModuleId(owner),
            name: "Marked".into(),
        }),
    }
}

#[test]
fn selective_types_preserve_foreign_homonyms_and_outer_fixed_descriptors() {
    let selected = bounded(7, "T");
    let foreign = bounded(8, "T");
    let outer = TypeParam::unconstrained("Outer");
    let unbounded_homonym = TypeParam::unconstrained("T");
    let owner = Datatype::new(ModuleId(11), "Family".into());
    let nested = AcornType::Data(
        owner.clone(),
        vec![
            AcornType::Arbitrary(selected.clone()),
            AcornType::Arbitrary(foreign.clone()),
            AcornType::Arbitrary(outer.clone()),
            AcornType::Arbitrary(unbounded_homonym.clone()),
        ],
    );
    let value = AcornType::functional(vec![nested.clone()], AcornType::Arbitrary(selected.clone()));
    let expected_nested = AcornType::Data(
        owner,
        vec![
            AcornType::Variable(selected.clone()),
            AcornType::Arbitrary(foreign.clone()),
            AcornType::Arbitrary(outer.clone()),
            AcornType::Arbitrary(unbounded_homonym.clone()),
        ],
    );
    let expected =
        AcornType::functional(vec![expected_nested], AcornType::Variable(selected.clone()));
    assert_eq!(value.genericize(&[selected.clone()]), expected);
    assert_eq!(value.genericize(&[]), value);
    assert_eq!(expected.genericize(&[selected.clone()]), expected);
    assert_eq!(
        AcornType::Arbitrary(selected.clone()).genericize(&[foreign]),
        AcornType::Arbitrary(selected.clone())
    );
    assert_eq!(
        AcornType::Arbitrary(selected.clone()).genericize(&[unbounded_homonym]),
        AcornType::Arbitrary(selected)
    );
}

#[test]
fn selective_constants_keep_canonical_identity_order_and_phantom_actuals() {
    let selected = bounded(7, "T");
    let foreign = bounded(8, "T");
    let name = GlobalName::new(
        ModuleId(11),
        LocalName::instance(
            &Typeclass {
                module_id: ModuleId(19),
                name: "Marked".into(),
            },
            "flag",
            "State",
        ),
    );
    let original = ConstantInstance {
        name: name.clone(),
        params: vec![
            AcornType::Arbitrary(selected.clone()),
            AcornType::Arbitrary(foreign.clone()),
        ],
        instance_type: AcornType::Bool,
    };
    let converted = original.genericize(&[selected.clone()]);
    assert_eq!(converted.name, name);
    assert_eq!(
        converted.params,
        vec![
            AcornType::Variable(selected.clone()),
            AcornType::Arbitrary(foreign.clone())
        ]
    );
    assert_eq!(converted.instance_type, AcornType::Bool);
    assert!(converted.is_generic());
    assert_eq!(
        AcornValue::Constant(original.clone()).genericize(&[selected.clone()]),
        AcornValue::Constant(converted)
    );
    let function = ConstantInstance {
        instance_type: AcornType::functional(
            vec![AcornType::Arbitrary(selected.clone())],
            AcornType::Arbitrary(foreign.clone()),
        ),
        ..original
    };
    assert_eq!(
        function.genericize(&[selected.clone()]).instance_type,
        AcornType::functional(
            vec![AcornType::Variable(selected)],
            AcornType::Arbitrary(foreign)
        )
    );
}

#[test]
fn selective_values_transform_match_binders_and_uses_consistently() {
    let selected = bounded(7, "T");
    let fixed = AcornType::Arbitrary(TypeParam::unconstrained("Outer"));
    let local = AcornType::Arbitrary(selected.clone());
    let target = AcornType::Variable(selected.clone());
    let choose = AcornValue::Lambda(
        vec![local.clone(), fixed.clone()],
        Box::new(AcornValue::Match(
            Box::new(AcornValue::Variable(0, local.clone())),
            vec![(
                vec![local.clone()],
                AcornValue::Variable(2, local.clone()),
                AcornValue::IfThenElse(
                    Box::new(AcornValue::Bool(true)),
                    Box::new(AcornValue::Variable(2, local.clone())),
                    Box::new(AcornValue::Variable(0, local.clone())),
                ),
            )],
        )),
    );
    choose.validate().unwrap();
    let converted = choose.genericize(&[selected.clone()]);
    converted.validate().unwrap();
    assert_eq!(choose.genericize(&[]), choose);
    let AcornValue::Lambda(args, body) = &converted else {
        panic!("lambda retained")
    };
    assert_eq!(args, &vec![target.clone(), fixed]);
    let AcornValue::Match(scrutinee, cases) = body.as_ref() else {
        panic!("match retained")
    };
    assert_eq!(**scrutinee, AcornValue::Variable(0, target.clone()));
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0].0, vec![target.clone()]);
    assert_eq!(cases[0].1, AcornValue::Variable(2, target.clone()));
    assert_eq!(cases[0].2.get_type(), target);
    assert_eq!(converted.genericize(&[selected]), converted);
}

#[test]
fn nested_actuals_keep_the_declared_arity_when_generalized() {
    let t = TypeParam::unconstrained("T");
    let u = TypeParam::unconstrained("U");
    let list = Datatype::new(ModuleId(11), "List".into());
    let nested = |item| AcornType::Data(list.clone(), vec![item]);
    let instance = |a: AcornType, b: AcornType| ConstantInstance {
        name: GlobalName::new(ModuleId(11), LocalName::Unqualified("map".into())),
        params: vec![a.clone(), nested(b.clone())],
        instance_type: AcornType::functional(
            vec![
                nested(a.clone()),
                AcornType::functional(vec![a], nested(b.clone())),
            ],
            nested(nested(b)),
        ),
    };
    let original = instance(
        AcornType::Arbitrary(t.clone()),
        AcornType::Arbitrary(u.clone()),
    );
    let generalized = original.genericize(&[t.clone(), u.clone()]);
    assert_eq!(
        generalized,
        instance(AcornType::Variable(t), AcornType::Variable(u))
    );
    assert_eq!(generalized.type_arguments().len(), 2);
}
