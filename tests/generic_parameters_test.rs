// Modified for Venticorn: preserve declaration order and source boundaries for generic arguments.
use venticorn::environment::Environment;
use venticorn::project::Project;
use venticorn::prover::{Outcome, Prover};
use venticorn::statement::Statement;

fn prove(source: &str) -> Outcome {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", source);
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let node = env.get_node_by_name("goal");
    let context = node.goal_context().unwrap();
    context.goal.value().validate().unwrap();
    let mut prover = Prover::new(&project, false);
    for fact in node.usable_facts(&project) {
        fact.as_proposition().unwrap().value.validate().unwrap();
        prover.add_fact(fact);
    }
    prover.set_goal(&context);
    let outcome = prover.quick_verification_search();
    assert!(
        !matches!(outcome, Outcome::Error(_)),
        "{:?}\n{source}",
        prover.error()
    );
    outcome
}

#[test]
fn multiple_function_parameters_round_trip_and_keep_their_order() {
    let declaration = "define first<T, U>(left: T, right: U) -> T { left }";
    let parsed = Statement::parse_str(declaration).unwrap();
    let formatted = parsed.to_string();
    assert_eq!(
        Statement::parse_str(&formatted).unwrap().to_string(),
        formatted
    );
    let declarations = r#"
        inductive Item {
            one
            two
        }
        define first<T, U>(left: T, right: U) -> T { left }
        define swapped<T, U>(left: T, right: U) -> U { first(right, left) }
    "#;
    for goal in [
        "first(Item.one, true) = Item.one",
        "first(true, Item.one) = true",
        "swapped(true, Item.one) = Item.one",
        "first(Item.one, Item.two) = Item.one",
    ] {
        assert_eq!(
            prove(&format!("{declarations}\ntheorem goal {{ {goal} }}")),
            Outcome::Success
        );
    }
    assert_eq!(
        prove(&format!(
            "{declarations}\ntheorem goal {{ swapped(true, Item.one) = Item.two }}"
        )),
        Outcome::Exhausted
    );
}

#[test]
fn multiple_parameters_keep_invalid_declarations_and_arguments_rejected() {
    for source in [
        "define first<>(left: Bool) -> Bool { left }",
        "define first<T,>(left: T) -> T { left }",
        "define first<T U>(left: T) -> T { left }",
    ] {
        assert!(Statement::parse_str(source).is_err(), "{source}");
    }
    let mut env = Environment::new_test();
    env.bad("define duplicate<T, T>(left: T) -> T { left }");
    assert!(!env.bindings.has_identifier("duplicate"));
    assert!(!env.bindings.has_type_name("T"));
    env.add("define first<T, U>(left: T, right: U) -> T { left }");
    env.bad("let bad: Bool = first(true)");
    env.bad("let bad: Bool = first(true, true, true)");
    env.add("theorem same<T, U>(left: T, right: U) { left = left }");
    assert!(!env.bindings.has_type_name("T"));
    assert!(!env.bindings.has_type_name("U"));
    env.bad("theorem duplicate_theorem<T, T>(value: T) { value = value }");
    assert!(!env.bindings.has_identifier("duplicate_theorem"));
    assert!(!env.bindings.has_type_name("T"));
}

#[test]
fn type_parameter_lists_are_separate_from_value_argument_lists() {
    for source in [
        "define witness<T> -> T { axiom }",
        "define lower<t>(value: t) -> t { value }",
        "theorem identity<T> { true }",
        "axiom<T> { true }",
        "typeclass T: Reflect {\n reflexive { true }\n}",
    ] {
        let formatted = Statement::parse_str(source).unwrap().to_string();
        assert_eq!(
            Statement::parse_str(&formatted).unwrap().to_string(),
            formatted
        );
    }
    for source in [
        "forall<T>(flag: Bool) { true }",
        "typeclass T: Reflect {\n reflexive<U>(value: U) { value = value }\n}",
        "define bad<T, U(value: T) -> T { value }",
        "theorem bad<T,>(value: T) { value = value }",
    ] {
        assert!(Statement::parse_str(source).is_err(), "{source}");
    }
}

#[test]
fn generic_function_cannot_export_a_fixed_type_hidden_in_its_body() {
    let mut env = Environment::new_test();
    let statement = Statement::parse_str(
        "theorem outer<A>(a: A) { true } by {\n define inner<T>(x: T) -> Bool { a = a }\n}",
    )
    .unwrap();
    let error = env
        .add_statement(&mut Project::new_mock(), &statement)
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("cannot capture outer arbitrary types"),
        "{error}"
    );
    assert!(env.nodes.is_empty());
    for name in ["outer", "inner", "A", "T"] {
        assert!(!env.bindings.name_in_use(name));
    }
    env.add("theorem outer<A>(a: A) { true } by {\n define inner<T>(x: T) -> Bool { x = x }\n inner<A>(a)\n}");
}

#[test]
fn partial_call_inference_matches_the_remaining_signature() {
    let mut env = Environment::new_test();
    env.add("type Item: axiom\ndefine first<T, U>(left: T, right: U) -> T { left }");
    env.add("let select: Item -> Bool = first(true)");
    env.expect_type("select", "Item -> Bool");
    env.bad("let bad: Item -> Item = first(true)");
    env.bad("theorem bad { first(true) = first(false) }");
}

#[test]
fn test_env_compose_type_inference() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        define compose<T, U, V>(f: U -> V, g: T -> U) -> T -> V {
            function(t: T) { f(g(t)) }
        }
        type Nat: axiom
        let f: Nat -> Nat = axiom
        let g: Nat -> Nat = compose(f, f)
        let to_nat: Bool -> Nat = axiom
        let composed: Bool -> Nat = compose(f, to_nat)
        let partial: (Bool -> Nat, Bool) -> Nat = compose(f)
        let applied: Bool -> Nat = partial(to_nat)
    "#,
    );
    env.expect_type("composed", "Bool -> Nat");
    env.expect_type("applied", "Bool -> Nat");
    env.bad("let wrong: Bool -> Bool = compose(f, to_nat)");
    env.bad("let wrong: (Bool -> Bool, Bool) -> Nat = compose(f)");
}
