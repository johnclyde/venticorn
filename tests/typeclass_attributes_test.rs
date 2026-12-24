use venticorn::acorn_type::{AcornType, Typeclass};
use venticorn::binding_map::Stack;
use venticorn::environment::Environment;
use venticorn::expression::Expression;
use venticorn::module::ModuleId;
use venticorn::project::Project;

#[test]
fn instance_lookup_uses_the_parameter_name_and_canonical_class() {
    let mut env = Environment::new_test();
    env.add("typeclass M: Magma {\n mul: (M, M) -> M\n}");
    let class = Typeclass {
        module_id: env.module_id,
        name: "Magma".into(),
    };
    for parameter in [
        AcornType::Variable(venticorn::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: None,
        }),
        AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: None,
        }),
    ] {
        let mut stack = Stack::new();
        stack.insert("value".into(), parameter);
        let error = env
            .bindings
            .evaluate_value_with_stack(
                &mut stack,
                &Expression::expect_value("value.mul"),
                None,
                &Project::new_mock(),
            )
            .unwrap_err();
        assert_eq!(error.message(), "unqualified type T has no attributes");
    }
    for parameter in [
        AcornType::Variable(venticorn::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        }),
        AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: Some(class.clone()),
        }),
    ] {
        let mut stack = Stack::new();
        stack.insert("value".into(), parameter);
        let error = env
            .bindings
            .evaluate_value_with_stack(
                &mut stack,
                &Expression::expect_value("value.absent"),
                None,
                &Project::new_mock(),
            )
            .unwrap_err();
        assert_eq!(error.message(), "unknown attribute 'Magma.absent'");
        let member = env
            .bindings
            .evaluate_value_with_stack(
                &mut stack,
                &Expression::expect_value("value.mul"),
                None,
                &Project::new_mock(),
            )
            .unwrap();
        assert!(member.get_type().is_functional());
    }
    let mut stack = Stack::new();
    stack.insert(
        "value".into(),
        AcornType::Arbitrary(venticorn::acorn_type::TypeParam {
            name: "T".into(),
            typeclass: Some(Typeclass {
                module_id: ModuleId(env.module_id.get() + 1),
                name: "Magma".into(),
            }),
        }),
    );
    let error = env
        .bindings
        .evaluate_value_with_stack(
            &mut stack,
            &Expression::expect_value("value.mul"),
            None,
            &Project::new_mock(),
        )
        .unwrap_err();
    assert_eq!(
        error.message(),
        "could not load bindings for attribute module"
    );
}

#[test]
fn class_names_are_distinct_entities_with_qualified_member_completion() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/left.ac",
        "typeclass M: Magma {\n mul: (M, M) -> M\n}",
    );
    project.mock(
        "/mock/right.ac",
        "typeclass M: Magma {\n other: (M, M) -> M\n}",
    );
    project.mock(
        "/mock/main.ac",
        "import left\nimport right\ntypeclass N: Local {\n value: N\n}",
    );
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    for (prefix, expected) in [
        ("left.Magma.", "mul"),
        ("right.Magma.", "other"),
        ("Local.", "value"),
    ] {
        let items = env
            .bindings
            .get_completions(prefix, false, &project)
            .unwrap();
        assert_eq!(
            items.iter().map(|i| i.label.as_str()).collect::<Vec<_>>(),
            [expected]
        );
    }
    for input in ["Local", "left.Magma"] {
        let error = env
            .bindings
            .evaluate_value(&Expression::expect_value(input), None, &project)
            .unwrap_err();
        assert!(
            error
                .message()
                .contains("typeclass but we expected a value"),
            "{error}"
        );
    }
    for input in [
        "Local.value<Bool>",
        "left.Magma.mul(true, true)",
        "left.Magma.mul<Bool>(true, true)",
    ] {
        let error = env
            .bindings
            .evaluate_value(&Expression::expect_value(input), None, &project)
            .unwrap_err();
        assert!(
            error.message().contains("class bound") || error.message().contains("expected type"),
            "{error}"
        );
    }
    let mut direct = Project::new_mock();
    direct.mock(
        "/mock/dependency.ac",
        "typeclass M: Magma {\n mul: (M, M) -> M\n}",
    );
    direct.mock("/mock/main.ac", "from dependency import Magma");
    let id = direct.expect_ok("main");
    let owner = direct.expect_ok("dependency");
    let bindings = direct.get_bindings(id).unwrap();
    let class = bindings.get_typeclass_for_name("Magma").unwrap();
    assert_eq!(class.module_id, owner);
    assert!(bindings.get_typeclass_info(class).is_none());
    assert!(direct
        .get_bindings(owner)
        .unwrap()
        .get_typeclass_info(class)
        .is_some());
    let error = bindings
        .evaluate_value(
            &Expression::expect_value("Magma.mul(true, true)"),
            None,
            &direct,
        )
        .unwrap_err();
    assert!(error.message().contains("expected type"), "{error}");
}

#[test]
fn reexported_classes_keep_their_owner_and_reject_collisions() {
    let mut project = Project::new_mock();
    project.mock("/mock/left.ac", "typeclass T: Label {\n flag: Bool\n}");
    project.mock("/mock/right.ac", "typeclass T: Label {\n other: Bool\n}");
    project.mock("/mock/middle.ac", "from left import Label");
    project.mock("/mock/main.ac", "from middle import Label\nimport right\ninductive Item {\n only\n}\ninstance Item: Label {\n let flag: Bool = true\n}");
    let id = project.expect_ok("main");
    let owner = project.expect_ok("left");
    let bindings = project.get_bindings(id).unwrap();
    assert_eq!(
        bindings.get_typeclass_for_name("Label").unwrap().module_id,
        owner
    );
    assert!(bindings
        .evaluate_value(
            &Expression::expect_value("Label.flag<Item>"),
            None,
            &project
        )
        .is_ok());
    assert!(bindings
        .evaluate_value(
            &Expression::expect_value("right.Label.other<Item>"),
            None,
            &project
        )
        .is_err());
    for conflict in ["from left import Label", "type Label: axiom"] {
        let mut collision = Project::new_mock();
        collision.mock("/mock/left.ac", "typeclass T: Label {\n flag: Bool\n}");
        collision.mock("/mock/right.ac", "typeclass T: Label {\n other: Bool\n}");
        collision.mock(
            "/mock/main.ac",
            &format!("{conflict}\nfrom right import Label"),
        );
        assert!(collision
            .errors()
            .iter()
            .any(|(_, e)| e.message().contains("Label is already in use")));
    }
}

#[test]
fn bounded_operators_are_admitted_without_asserting_commutativity() {
    let mut env = venticorn::environment::Environment::new_test();
    env.add(
        r#"
            typeclass M: Magma {
                mul: (M, M) -> M
            }
            
            // Not true but syntactically valid
            theorem commutative<T: Magma>(a: T, b: T) {
                a * b = b * a
            }
            "#,
    );
}

#[test]
fn static_bounded_attributes_keep_phantom_actuals_and_canonical_owner() {
    use venticorn::acorn_value::AcornValue;
    let mut project = Project::new_mock();
    project.mock("/mock/left.ac", "typeclass F: Flagged {\n flag: Bool\n}");
    project.mock("/mock/right.ac", "typeclass F: Flagged {\n flag: Bool\n}");
    project.mock("/mock/main.ac", "import left\nimport right\ndefine left_flag<F: left.Flagged>(value: F) -> Bool { F.flag }\ndefine right_flag<F: right.Flagged>(value: F) -> Bool { F.flag }\ntheorem goal<F: left.Flagged> { F.flag or not F.flag }");
    let main = project.expect_ok("main");
    let left = project.expect_ok("left");
    let right = project.expect_ok("right");
    let env = project.get_env_by_id(main).unwrap();
    for (name, owner) in [("left_flag", left), ("right_flag", right)] {
        let definition = env.bindings.get_definition(name).unwrap();
        let mut constants = vec![];
        definition.find_constants(
            &|c| c.name.local_name.to_string() == "Flagged.flag",
            &mut constants,
        );
        assert_eq!(constants.len(), 1);
        let c = &constants[0];
        assert_eq!(c.name.module_id, owner);
        assert_eq!(c.params.len(), 1);
        let AcornType::Variable(param) = &c.params[0] else {
            panic!("{c:?}")
        };
        assert_eq!(param.name, "F");
        assert_eq!(param.typeclass.as_ref().unwrap().module_id, owner);
        let AcornType::Function(function) = definition.get_type() else {
            panic!()
        };
        assert_eq!(function.applied_type(1), AcornType::Bool);
    }
    let node = env.get_node_by_name("goal");
    let scope = &node.current().block().unwrap().env.bindings;
    let value = scope
        .evaluate_value(&Expression::expect_value("F.flag"), None, &project)
        .unwrap();
    let AcornValue::Constant(c) = &value else {
        panic!()
    };
    assert_eq!(c.params.len(), 1);
    assert!(
        matches!(&c.params[0], AcornType::Arbitrary(param) if param.typeclass.as_ref().unwrap().module_id == left)
    );
    assert_eq!(c.as_attribute(&c.params[0]), Some("flag"));
    let mut foreign = c.clone();
    foreign.name.module_id = right;
    let AcornType::Arbitrary(param) = &c.params[0] else {
        panic!("expected a fixed proof parameter");
    };
    let class = param.typeclass.as_ref().unwrap();
    assert_eq!(c.name.as_typeclass_attribute(class), Some("flag"));
    assert_eq!(foreign.name.as_typeclass_attribute(class), None);
    assert_eq!(foreign.as_attribute(&c.params[0]), None);
    let code = scope.value_to_code(&value).unwrap();
    assert_eq!(code, "F.flag");
    // The explicit spelling must resolve to the same imported member.
    assert_eq!(
        scope
            .evaluate_value(
                &Expression::expect_value("left.Flagged.flag<F>"),
                None,
                &project
            )
            .unwrap(),
        value
    );
    assert_eq!(
        scope
            .evaluate_value(&Expression::expect_value(&code), None, &project)
            .unwrap(),
        value
    );
    for bad in ["F.missing", "F.flag<Bool>", "right.Flagged.flag<F>"] {
        assert!(
            scope
                .evaluate_value(&Expression::expect_value(bad), None, &project)
                .is_err(),
            "{bad}"
        );
    }
    let mut unbounded = Environment::new_test();
    unbounded.bad("define bad<T>(value: T) -> Bool { T.flag }");
}

#[test]
fn a_failed_named_import_rolls_back_the_module_and_earlier_class_aliases() {
    use venticorn::statement::Statement;
    let mut project = Project::new_mock();
    project.mock("/mock/source.ac", "typeclass T: Label {\n flag: Bool\n}");
    let mut env = Environment::new_test();
    let before = env.bindings.proof_scope().clone();
    let bad = Statement::parse_str("from source import Label, Missing").unwrap();
    assert!(env.add_statement(&mut project, &bad).is_err());
    assert!(!env.bindings.name_in_use("source"));
    assert!(!env.bindings.name_in_use("Label"));
    assert_eq!(env.bindings.proof_scope(), &before);
    let valid = Statement::parse_str("from source import Label").unwrap();
    env.add_statement(&mut project, &valid).unwrap();
    assert!(env.bindings.get_typeclass_for_name("Label").is_some());
}

#[test]
fn receiver_and_qualified_calls_share_the_reexported_interface() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/base.ac",
        "typeclass F: Flagged {\n property: F -> Bool\n}",
    );
    p.mock("/mock/bridge.ac", "from base import Flagged");
    p.mock(
        "/mock/main.ac",
        "from bridge import Flagged\n\
        define receiver<T: Flagged>(x: T) -> Bool { x.property }\n\
        define qualified<T: Flagged>(x: T) -> Bool { Flagged.property(x) }\n\
        define associated<T: Flagged>(x: T) -> Bool { T.property(x) }",
    );
    let id = p.expect_ok("main");
    let b = &p.get_env_by_id(id).unwrap().bindings;
    let expected = b.get_definition("receiver").unwrap();
    assert_eq!(b.get_definition("qualified").unwrap(), expected);
    assert_eq!(b.get_definition("associated").unwrap(), expected);
}

#[test]
fn rejected_members_report_their_name() {
    let mut env = Environment::test();
    env.add("type Item: axiom\nlet item: Item = axiom");
    let diagnostic = env.bad("let result = item.missing");
    assert!(diagnostic.contains("missing"), "{diagnostic}");
}

#[test]
fn static_typeclass_attributes_suggest_the_visible_type_parameter() {
    let mut env = Environment::test();
    env.add("type Nat: axiom\ntypeclass F: FiniteField {\n n: Nat\n}");
    env.add("define size[T: FiniteField](f: T) -> Nat { T.n }");
    let diagnostic = env.bad("define wrong[K: FiniteField](f: K) -> Nat { f.n }");
    assert!(
        diagnostic.contains("type-level attribute") && diagnostic.contains("K.n"),
        "{diagnostic}"
    );
}
