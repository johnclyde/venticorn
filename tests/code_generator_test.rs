use venticorn::module::ModuleId;
use venticorn::{
    acorn_type::AcornType, acorn_value::AcornValue, binding_map::BindingMap,
    code_generator::CodeGenerator,
};

#[test]
fn renders_bound_variables_in_scope_and_reports_a_free_variable() {
    let bindings = BindingMap::new(ModuleId(1));
    let free = AcornValue::Variable(0, AcornType::Bool);
    assert!(CodeGenerator::new(&bindings).value_to_code(&free).is_err());
    let nested = AcornValue::ForAll(
        vec![AcornType::Bool],
        Box::new(AcornValue::Exists(vec![AcornType::Bool], Box::new(free))),
    );
    let code = CodeGenerator::new(&bindings)
        .value_to_code(&nested)
        .unwrap();
    assert!(code.contains("k0"));
    assert_eq!(code.matches("x0").count(), 2);
    assert_eq!(code, bindings.value_to_code(&nested).unwrap());
}
