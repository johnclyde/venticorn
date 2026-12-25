// Modified for Venticorn.
use venticorn::environment::Environment;

#[test]
fn test_structure_new_definition() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        structure BoolPair {
            first: Bool
            second: Bool
        }
        theorem goal(p: BoolPair) {
            p = BoolPair.new(BoolPair.first(p), BoolPair.second(p))
        }
        "#,
    );
}

#[test]
fn test_structure_cant_contain_itself() {
    // If you want a type to contain itself, it has to be inductive, not a structure.
    let mut env = Environment::new_test();
    env.bad(
        r#"
        structure InfiniteBools {
            head: Bool
            tail: InfiniteBools
        }
        "#,
    );
}

#[test]
fn test_inductive_new_definition() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Nat {
            zero
            suc(Nat)
        }
        theorem goal(n: Nat) {
            n = Nat.zero or exists(k: Nat) { n = Nat.suc(k) }
        }
        "#,
    );
}

#[test]
fn test_inductive_constructor_can_be_member() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Nat {
            zero
            suc(Nat)
        }
        theorem goal(n: Nat) {
            n = Nat.zero or exists(k: Nat) { n = k.suc }
        }
        "#,
    );
}

#[test]
fn test_inductive_statements_must_have_base_case() {
    let mut env = Environment::new_test();
    env.bad(
        r#"
        inductive Nat {
            suc(Nat)
        }"#,
    );
}

#[test]
fn test_structure_with_bad_constraint() {
    let mut env = Environment::new_test();
    env.bad(
        r#"
            structure Thing {
                foo: Bool
                baz: Bool
                bar: Bool
            } constraint {
                foo or qux
            }
        "#,
    );
}

#[test]
fn test_structure_with_good_constraint() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            structure Thing {
                foo: Bool
                baz: Bool
                bar: Bool
            } constraint {
                foo or baz or bar
            }
        "#,
    );
}

#[test]
fn postfix_requires_a_unary_constructor_and_the_right_payload() {
    let mut env = Environment::new_test();
    env.bad("let bad: Bool = true?");
    env.add("inductive PairChoice {\n none\n some(Bool, Bool)\n}\nlet pair: PairChoice = PairChoice.none");
    env.bad("let bad: Bool = pair?");
    env.add("inductive Switch {\n none\n some(Bool)\n}\nlet switch: Switch = Switch.some(true)");
    env.bad("let bad: Switch = switch?");
    env.add("let flag: Bool = switch?");
    env.bindings.expect_good_code("switch?");
    let extracted = env.bindings.get_definition("flag").unwrap();
    let mut normalizer = venticorn::normalizer::Normalizer::new();
    let err = normalizer.normalize_value(extracted, false).unwrap_err();
    assert!(err.contains("postfix"), "{err}");
}

#[test]
fn specialized_option_exposes_the_payload_type() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Option[T] {
            none
            some(T)
        }
        let foo: Option[Bool] = Option.some(true)
        let bar: Bool = foo?
    "#,
    );
    env.expect_type("bar", "Bool");
    env.bindings.expect_good_code("foo?");
    env.bad("let bad: Option[Bool] = foo?");
}
