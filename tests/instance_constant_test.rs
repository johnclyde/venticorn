use venticorn::acorn_type::{AcornType, Datatype, Typeclass};
use venticorn::acorn_value::AcornValue;
use venticorn::module::ModuleId;
use venticorn::names::{GlobalName, LocalName};

#[test]
fn explicit_instance_specialization_preserves_both_canonical_owners() {
    let class = Typeclass {
        module_id: ModuleId(3),
        name: "Marked".into(),
    };
    let target = Datatype::new(ModuleId(5), "State".into());
    let value = AcornValue::instance_constant(
        class.clone(),
        "flag".into(),
        target.clone(),
        AcornType::Bool,
    );
    let AcornValue::Constant(instance) = &value else {
        panic!("expected constant")
    };
    assert_eq!(
        instance.name,
        GlobalName::new(ModuleId(3), LocalName::attribute("Marked", "flag"))
    );
    assert_eq!(instance.params, [AcornType::Data(target.clone(), vec![])]);
    assert_eq!(instance.instance_type, AcornType::Bool);
    assert_ne!(
        value,
        AcornValue::instance_constant(
            Typeclass {
                module_id: ModuleId(4),
                ..class.clone()
            },
            "flag".into(),
            target.clone(),
            AcornType::Bool
        )
    );
    assert_ne!(
        value,
        AcornValue::instance_constant(
            class.clone(),
            "flag".into(),
            Datatype::new(ModuleId(6), "State".into()),
            AcornType::Bool
        )
    );
    assert_ne!(
        value,
        AcornValue::constant_named(
            GlobalName::new(ModuleId(5), LocalName::instance(&class, "flag", "State")),
            vec![],
            AcornType::Bool
        )
    );
}
