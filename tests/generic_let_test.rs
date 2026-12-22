use venticorn::environment::Environment;
use venticorn::project::Project;
use venticorn::statement::Statement;

fn reject(env: &mut Environment, text: &str) -> String {
    let statement = Statement::parse_str(text).unwrap();
    env.add_statement(&mut Project::new_mock(), &statement)
        .unwrap_err()
        .to_string()
}

#[test]
fn generic_constant_keeps_declared_parameters_even_for_an_alias() {
    let mut env = Environment::new_test();
    env.add("typeclass T: Marked {\n flag: Bool\n}");
    env.add("let old: Bool = axiom");
    env.add("let flag<T: Marked, U>: Bool = old");
    let (_, params) = env.bindings.get_definition_and_params("flag").unwrap();
    assert_eq!(params.len(), 2);
    assert_eq!(params[0].name, "T");
    assert_eq!(
        params[0].typeclass.as_ref(),
        env.bindings.get_typeclass_for_name("Marked")
    );
    assert_eq!(params[1].name, "U");
    assert!(params[1].typeclass.is_none());
    assert!(!env.bindings.name_in_use("T"));
    assert!(!env.bindings.name_in_use("U"));
    env.add("define read_flag<T: Marked>(x: T) -> Bool { flag<T, Bool> }");
    for input in [
        "let bad: Bool = flag<Bool, Bool>",
        "let bad: Bool = flag<Bool>",
        "let bad: Bool = flag",
    ] {
        reject(&mut env, input);
        assert!(!env.bindings.name_in_use("bad"));
    }
}

#[test]
fn failed_generic_constants_leave_no_parameter_or_definition_in_scope() {
    let mut env = Environment::new_test();
    env.add("type Item: axiom");
    for input in [
        "let bad<T, T>: T = axiom",
        "let bad<T: Missing>: T = axiom",
        "let bad<Item>: Item = axiom",
        "let bad<T>: Missing = true",
        "let bad<T>: T = true",
        "let bad<T>: T = bad<T>",
        "let 1<T>: T = axiom",
    ] {
        let before = env.nodes.len();
        reject(&mut env, input);
        assert_eq!(env.nodes.len(), before);
        assert!(!env.bindings.name_in_use("bad"));
        assert!(!env.bindings.name_in_use("T"));
        assert!(env.bindings.name_in_use("Item"));
    }
    env.add("let bad<T>: T = axiom");
    env.add("let instantiated: Bool = bad<Bool>");
    env.expect_type("instantiated", "Bool");
}

#[test]
fn generic_constants_require_module_scope() {
    let mut env = Environment::new_test();
    env.add("type Item: axiom");
    for input in [
        "class Item {\n let bad<T>: T = axiom\n}",
        "theorem attempt { true } by {\n let bad<T>: Bool = true\n}",
    ] {
        let error = reject(&mut env, input);
        assert!(error.contains("at the top level"), "{error}");
        assert!(!env.bindings.name_in_use("T"));
    }
}

#[test]
fn test_proving_with_parametrized_constant() {
    use venticorn::prover::Outcome;
    let text = concat!(
        r#"
            typeclass P: PointedSet {
                point: P
            }
"#,
        "        ",
        r#"
            let get_point1<P: PointedSet>: P = P.point
            let get_point2<P: PointedSet>: P = P.point
"#,
        "        ",
        r#"
            theorem goal<P: PointedSet> {
                get_point1<P> = get_point2<P>
            }
        "#
    );
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    let goals = env.iter_goals().collect::<Vec<_>>();
    assert_eq!(goals.len(), 1);
    let node = &goals[0];
    let goal = node.goal_context().unwrap();
    goal.goal.value().validate().unwrap();
    let mut shallow = project.prover_for_node(node, false);
    shallow.set_goal(&goal);
    assert_eq!(shallow.quick_shallow_search(), Outcome::Success);
    let mut ordinary = project.prover_for_node(node, false);
    ordinary.set_goal(&goal);
    assert_eq!(ordinary.quick_search(), Outcome::Success);
    assert!(ordinary.get_proof().is_some());
}

#[test]
fn inferred_constants_preserve_annotations_and_generic_scope() {
    let mut env = Environment::new_test();
    env.add(
        "let a = true\nlet alias = a\nlet id<T> = function(x: T) { x }\nlet copy = id<Bool>(alias)",
    );
    for name in ["a", "alias", "copy"] {
        env.expect_type(name, "Bool");
    }
    assert!(!env.bindings.name_in_use("T"));
    for input in [
        "let bad = axiom",
        "let bad<T> = axiom",
        "let bad = id",
        "let bad = bad",
        "let bad: Bool = id<Bool>",
    ] {
        reject(&mut env, input);
        assert!(!env.bindings.name_in_use("bad"));
    }
    for (input, expected) in [
        ("let flag = true", "let flag = true"),
        ("let flag: Bool = true", "let flag: Bool = true"),
        (
            "let item<T> = function(x: T) { x }",
            "let item<T> = function(x: T) {\n    x\n}",
        ),
    ] {
        let rendered = Statement::parse_str(input).unwrap().to_string();
        assert_eq!(rendered, expected);
        assert_eq!(
            Statement::parse_str(&rendered).unwrap().to_string(),
            rendered
        );
    }
}
