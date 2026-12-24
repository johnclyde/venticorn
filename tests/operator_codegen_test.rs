// Modified for Venticorn: generated arithmetic preserves the evaluated expression.
use venticorn::environment::Environment;
use venticorn::expression::Expression;
use venticorn::project::Project;

fn number_environment() -> Environment {
    let mut env = Environment::new_test();
    env.add("type Number: axiom\nclass Number {\n define neg(self) -> Number { axiom }\n define add(self, other: Number) -> Number { axiom }\n define sub(self, other: Number) -> Number { axiom }\n define mul(self, other: Number) -> Number { axiom }\n define suc(self) -> Number { axiom }\n let 0: Number = axiom\n let 1: Number = axiom\n}\nnumerals Number");
    env
}
fn roundtrip(env: &Environment, input: &str, expected_code: &str) {
    let project = Project::new_mock();
    let value = env
        .bindings
        .evaluate_value(&Expression::expect_value(input), None, &project)
        .unwrap();
    let code = env.bindings.value_to_code(&value).unwrap();
    assert_eq!(code, expected_code, "{input}");
    let recovered = env
        .bindings
        .evaluate_value(&Expression::expect_value(&code), None, &project)
        .unwrap();
    recovered.validate().unwrap();
    assert_eq!(value, recovered, "{input} became {code}");
}
#[test]
fn unary_arithmetic_codegen_preserves_precedence_and_receiver_grouping() {
    let env = number_environment();
    for code in [
        "-0 - 1", "-(0 - 1)", "-0 * 1", "-(0 * 1)", "0 + -1", "0 - -1", "--0", "-0.suc", "(-0).suc",
    ] {
        roundtrip(&env, code, code);
    }
    roundtrip(&env, "0.neg", "-0");
}
#[test]
fn function_valued_negation_stays_in_safe_member_notation() {
    let mut env = Environment::new_test();
    env.add("type Number: axiom\nclass Number {\n define neg(self) -> (Number -> Number) { axiom }\n}\nlet a: Number = axiom\nlet b: Number = axiom");
    roundtrip(&env, "(-a)(b)", "a.neg(b)");
}

#[test]
fn boolean_codegen_preserves_grouping_and_negation() {
    let mut env = Environment::new_test();
    env.add("let b: Bool = axiom\nlet c: Bool = axiom\nlet d: Bool = axiom");
    for code in [
        "not b or b",
        "b and not b",
        "not not b",
        "not (b and c)",
        "not (b or c)",
        "b and (c or d)",
        "b or (c and d)",
        "(b or c) and d",
        "b implies (c implies d)",
        "(b and c) = d",
    ] {
        // Left-associative Boolean operations do not need redundant left parentheses.
        let canonical = if code == "(b or c) and d" {
            "b or c and d"
        } else {
            code
        };
        roundtrip(&env, code, canonical);
    }
    roundtrip(&env, "b -> (c -> d)", "b implies (c implies d)");
}
#[test]
fn generated_boolean_goals_retain_their_proof_outcome() {
    use venticorn::builder::BuildStatus;
    let env = Environment::new_test();
    for (input, expected) in [
        ("not (false and false)", BuildStatus::Good),
        ("not (true or false)", BuildStatus::Warning),
    ] {
        let mut project = Project::new_mock();
        let value = env
            .bindings
            .evaluate_value(&Expression::expect_value(input), None, &project)
            .unwrap();
        let generated = env.bindings.value_to_code(&value).unwrap();
        assert_eq!(generated, input);
        project.mock("/mock/main.ac", &format!("theorem {{ {generated} }}"));
        let (status, events) = project.sync_build();
        assert_eq!(status, expected);
        assert!(!events.iter().any(|event| event
            .log_message
            .as_ref()
            .is_some_and(|message| message.contains("error:"))));
    }
}

#[test]
fn result_only_parameters_survive_a_call_and_a_function_reference() {
    let mut env = Environment::new_test();
    env.add("define project<T, U>(x: T) -> U { axiom }");
    env.add("define keep<T>(x: T) -> T { x }");
    roundtrip(
        &env,
        "project<Bool, Bool>(true)",
        "project[Bool, Bool](true)",
    );
    roundtrip(&env, "project<Bool, Bool>", "project[Bool, Bool]");
    roundtrip(&env, "keep<Bool>(false)", "keep(false)");
}

#[test]
fn set_operators_preserve_the_receiver_and_ordinary_fields() {
    let mut env = Environment::new_test();
    env.add("structure Bag {\n contains: Bool -> Bool\n not_contains: Bool -> Bool\n}\nclass Bag {\n define union(self, other: Bag) -> Bag { axiom }\n define intersection(self, other: Bag) -> Bag { axiom }\n}\nlet a: Bag = axiom\nlet b: Bag = axiom");
    for (expr, method) in [
        ("true ∈ a", "a.contains(true)"),
        ("a ∋ true", "a.contains(true)"),
        ("false ∉ b", "b.not_contains(false)"),
        ("b ∌ false", "b.not_contains(false)"),
        (
            "true ∈ a ∪ b ∩ a",
            "a.union(b.intersection(a)).contains(true)",
        ),
    ] {
        let eval = |input: &str| {
            env.bindings
                .evaluate_value(&Expression::expect_value(input), None, &Project::new_mock())
                .unwrap()
        };
        let value = eval(expr);
        value.validate().unwrap();
        assert_eq!(value, eval(method), "{expr}");
        let code = env.bindings.value_to_code(&value).unwrap();
        if expr.contains("∋") {
            assert_eq!(code, "true ∈ a");
        }
        if expr.contains("∌") {
            assert_eq!(code, "false ∉ b");
        }
        assert_eq!(value, eval(&code), "{code}");
    }
}
