use venticorn::acorn_type::Datatype;
use venticorn::module::ModuleId;
// Modified for Venticorn: display failures must not prevent solving a typed goal.
use tower_lsp::lsp_types::{Position, Range};
use venticorn::acorn_type::AcornType;
use venticorn::acorn_value::AcornValue;
use venticorn::environment::Environment;
use venticorn::goal::Goal;

#[test]
fn anonymous_goal_falls_back_to_its_source_location_for_an_unavailable_type() {
    let env = Environment::new_test();
    let hidden = AcornType::Data(Datatype::new(ModuleId(123), "Hidden".to_string()), vec![]);
    let value = AcornValue::new_lambda(vec![hidden.clone()], AcornValue::Variable(0, hidden));
    let value = AcornValue::equals(value.clone(), value);
    value.validate().unwrap();
    assert_eq!(
        env.bindings.value_to_code(&value).unwrap_err().error_type(),
        "UnnamedType"
    );
    let range = Range::new(Position::new(6, 4), Position::new(6, 19));
    let claim = |value| venticorn::proposition::Proposition::anonymous(value, env.module_id, range);
    let context = Goal::new(&env, claim(value.clone()), 7, 6, 6).unwrap();
    assert_eq!(context.name, "claim at line 7");
    assert_eq!(context.value(), &value);
    assert_eq!(context.range(), range);
    let printable = Goal::new(&env, claim(AcornValue::Bool(true)), 7, 6, 6).unwrap();
    assert_eq!(printable.name, "true");
}

#[test]
fn formal_type_names_require_the_same_visible_bound() {
    use venticorn::acorn_type::{TypeParam, Typeclass};
    let mut env = Environment::new_test();
    let param = TypeParam {
        name: "F".into(),
        typeclass: Some(Typeclass {
            module_id: env.module_id,
            name: "Marked".into(),
        }),
    };
    let render = |env: &Environment, p| {
        let ty = AcornType::Variable(p);
        env.bindings.value_to_code(&AcornValue::new_lambda(
            vec![ty.clone()],
            AcornValue::Variable(0, ty),
        ))
    };
    assert_eq!(
        render(&env, param.clone()).unwrap_err().error_type(),
        "UnnamedType"
    );
    env.bindings.add_arbitrary_type_param(param.clone());
    assert_eq!(
        render(&env, param.clone()).unwrap(),
        "function(x0: F) { x0 }"
    );
    let mut foreign = param;
    foreign.typeclass.as_mut().unwrap().module_id.0 += 1;
    assert_eq!(
        render(&env, foreign).unwrap_err().error_type(),
        "UnnamedType"
    );
}

#[test]
fn an_unbound_variable_cannot_be_hidden_behind_a_location_label() {
    let env = Environment::new_test();
    let proposition = venticorn::proposition::Proposition::anonymous(
        AcornValue::Variable(0, AcornType::Bool),
        env.module_id,
        Range::default(),
    );
    let err = Goal::new(&env, proposition, 0, 0, 0)
        .err()
        .expect("unbound variable");
    assert!(err.contains("unbound variable"), "{err}");
}
