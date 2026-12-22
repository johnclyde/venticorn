use venticorn::acorn_type::AcornType;
use venticorn::binding_map::{BindingMap, Stack};
use venticorn::evaluator::Evaluator;
use venticorn::expression::Expression;
use venticorn::module::ModuleId;
use venticorn::project::Project;

#[test]
fn nested_errors_preserve_the_callers_stack() {
    let bindings = BindingMap::new(ModuleId(1));
    let project = Project::new_mock();
    let evaluator = Evaluator::new(&bindings, &project);
    let mut stack = Stack::new();
    stack.insert("outer".into(), AcornType::Bool);
    let bad = Expression::expect_value("forall(inner: Bool) { inner and missing }");
    assert!(evaluator
        .evaluate_value_with_stack(&mut stack, &bad, None)
        .is_err());
    assert_eq!(stack.names(), vec!["outer"]);
    let ok = Expression::expect_value("outer");
    let direct = evaluator
        .evaluate_value_with_stack(&mut stack, &ok, Some(&AcornType::Bool))
        .unwrap();
    assert_eq!(
        bindings
            .evaluate_value_with_stack(&mut stack, &ok, None, &project)
            .unwrap(),
        direct
    );
}

#[test]
fn a_module_qualified_expression_cannot_capture_a_local_variable() {
    let mut project = Project::new_mock();
    project.mock("/mock/other.ac", "let flag: Bool = true");
    let module = project.expect_ok("other");
    let mut bindings = BindingMap::new(ModuleId(module.get() + 1));
    bindings.import_module("other", module);
    let evaluator = Evaluator::new(&bindings, &project);
    let mut stack = Stack::new();
    stack.insert("local".into(), AcornType::Bool);
    let invalid = Expression::expect_value("other.local");
    assert!(evaluator
        .evaluate_value_with_stack(&mut stack, &invalid, None)
        .is_err());
    let flag = Expression::expect_value("other.flag");
    let resolved = evaluator.evaluate_value(&flag, None).unwrap();
    assert_eq!(resolved.constant_name().unwrap().module_id, module);
}

#[test]
fn qualified_references_use_the_importing_source_positions() {
    use tower_lsp::lsp_types::Position;
    use venticorn::token_map::TokenMap;
    let mut project = Project::new_mock();
    project.mock("/mock/other.ac", "let flag: Bool = true");
    let module = project.expect_ok("other");
    let mut bindings = BindingMap::new(ModuleId(module.get() + 1));
    bindings.import_module("other", module);
    let mut tokens = TokenMap::default();
    let evaluator = Evaluator::with_token_map(&bindings, &project, &mut tokens);
    let flag = evaluator
        .evaluate_value(&Expression::expect_value("other.flag"), None)
        .unwrap();
    assert_eq!(tokens.get(Position::new(0, 0)).unwrap().1.text, "other");
    assert!(tokens.get(Position::new(0, 5)).is_none());
    let member = tokens.get(Position::new(0, 8)).unwrap().1;
    assert_eq!(member.text, "flag");
    assert_eq!(
        tokens.get(Position::new(0, 0)).unwrap().1.to_string(),
        "module other"
    );
    assert_eq!(member.to_string(), "flag: Bool");
    assert_eq!(member.value(), Some(&flag));
}
