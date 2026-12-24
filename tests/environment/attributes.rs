// Modified for Venticorn.
use super::*;

#[test]
fn test_undefined_class_name() {
    let mut env = Environment::new_test();
    env.bad("class Foo {}");
}

#[test]
fn test_class_variables() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                let zero: Nat = axiom
                let 1: Nat = axiom
            }

            axiom zero_neq_one(x: Nat) { Nat.zero = Nat.1 }
        "#,
    );

    // Datatype variables shouldn't get bound at module scope
    env.bad("let alsozero: Nat = zero");
}

#[test]
fn test_instance_methods() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define add(self, other: Nat) -> Nat { axiom }
            }
        "#,
    );
}

#[test]
fn test_no_methods_on_type_aliases() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.add("type NatFn: Nat -> Nat");
    env.bad("class NatFn {}");
}

#[test]
fn test_first_arg_must_be_self() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad(
        r#"
            class Nat {
                define add(a: Nat, b: Nat) -> Nat { axiom }
            }
            "#,
    );
}

#[test]
fn test_no_self_variables() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad("let foo: Bool = exists(self) { true }");
    env.bad("let foo: Bool = forall(self) { true }");
    env.bad("let self: Nat = axiom");
}

#[test]
fn test_no_self_args_outside_class() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad("define foo(self) -> Bool { true }");
}

#[test]
fn test_no_self_as_forall_arg() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad("forall(self) { true }");
}

#[test]
fn test_no_self_as_exists_arg() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad("exists(self) { true }");
}

#[test]
fn test_no_self_as_lambda_arg() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad("let f: Nat -> Bool = lambda(self) { true }");
}

#[test]
fn test_using_member_function() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define add(self, other: Nat) -> Nat { axiom }
            }
            theorem goal(a: Nat, b: Nat) {
                a.add(b) = b.add(a)
            }
        "#,
    );
}

#[test]
fn test_infix_add() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define add(self, other: Nat) -> Nat { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a + b = b + a }
        "#,
    );
}

#[test]
fn test_infix_sub() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define sub(self, other: Nat) -> Nat { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a - b = b - a }
        "#,
    );
}

#[test]
fn test_infix_mul() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define mul(self, other: Nat) -> Nat { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a * b = b * a }
        "#,
    );
}

#[test]
fn test_infix_div() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define div(self, other: Nat) -> Nat { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a / b = b / a }
        "#,
    );
}

#[test]
fn test_infix_mod() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define mod(self, other: Nat) -> Nat { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a % b = b % a }
        "#,
    );
}

#[test]
fn test_infix_lt() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define lt(self, other: Nat) -> Bool { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a < b = b < a }
        "#,
    );
}

#[test]
fn test_infix_gt() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define gt(self, other: Nat) -> Bool { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a > b = b > a }
        "#,
    );
}

#[test]
fn test_infix_lte() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define lte(self, other: Nat) -> Bool { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a <= b = b <= a }
        "#,
    );
}

#[test]
fn test_infix_gte() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            class Nat {
                define gte(self, other: Nat) -> Bool { axiom }
            }
            theorem goal(a: Nat, b: Nat) { a >= b = b >= a }
        "#,
    );
}

#[test]
fn test_self_must_have_correct_type() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad(
        r#"
            class Nat {
                define add(self: Bool, other: Nat) -> Nat { axiom }
            }
        "#,
    );
}

#[test]
fn test_no_dot_new() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            structure NatPair {
                first: Nat
                second: Nat
            }
        "#,
    );
    env.bad("theorem goal(p: NatPair): p.new = p.new");
}

#[test]
fn test_no_defining_new() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad(
        r#"
            class Nat {
                define new(self: Bool, other: Nat) -> Bool { true }
            }
        "#,
    );
}

#[test]
fn test_no_using_methods_with_mismatched_self() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            class Nat {
                let foo: Bool -> Bool = function(b: Bool) { b }
            }
        "#,
    );
    env.bad("theorem goal: zero.foo(true)");
}

#[test]
fn test_multi_digit_unary() {
    let mut env = Environment::new_test();
    env.add("type Unary: axiom");
    env.add(
        r#"
            class Unary {
                let 1: Unary = axiom
                define suc(self) -> Unary { axiom }
                define read(self, digit: Unary) -> Unary { self.suc }
            }
        "#,
    );
    env.add("numerals Unary");
    env.add("let two: Unary = 11");
}

#[test]
fn test_digits_must_be_correct_type() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad(
        r#"
            class Nat {
                let 1: Bool = axiom
            }
        "#,
    );
}

#[test]
fn test_read_must_have_correct_args() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad(
        r#"
            class Nat {
                let 1: Nat = axiom
                define suc(self) -> Nat: axiom
                define read(self, digit: Bool) -> Nat: Nat.1
            }
        "#,
    );
}

#[test]
fn test_read_must_return_correct_type() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom");
    env.bad(
        r#"
            class Nat {
                let 1: Nat = axiom
                define suc(self) -> Nat: axiom
                define read(self, digit: Nat) -> Bool: true
            }
        "#,
    );
}

#[test]
fn test_env_attribute_with_specific_parameter() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        structure Set[K] {
            contains: K -> Bool
        }

        attributes Set[Color] {
            define has_red(self) -> Bool {
                self.contains(Color.red)
            }
        }
        "#,
    );
}

#[test]
fn test_multiple_specific_parametrizations() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        inductive Size {
            small
            large
        }
        structure Set[K] {
            contains: K -> Bool
        }

        attributes Set[Color] {
            define has_red(self) -> Bool {
                self.contains(Color.red)
            }
        }

        attributes Set[Size] {
            define has_small(self) -> Bool {
                self.contains(Size.small)
            }
        }
        "#,
    );
}

#[test]
fn test_error_on_mixed_params() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        structure Pair[T, U] {
            first: T
            second: U
        }
        "#,
    );
    env.bad(
        r#"
        attributes Pair[Color, U] {
            define foo(self) -> Bool { true }
        }
        "#,
    );
}

#[test]
fn test_error_on_conflicting_attributes() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        structure Set[K] {
            contains: K -> Bool
        }

        attributes Set[K] {
            define foo(self) -> Bool { true }
        }
        "#,
    );
    env.bad(
        r#"
        attributes Set[Color] {
            define foo(self) -> Bool { false }
        }
        "#,
    );
}

#[test]
fn concrete_methods_are_distinct_even_when_their_names_match() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        type Color: axiom
        type Size: axiom
        structure Boxed[T] {
            value: T
        }
        attributes Boxed[Color] {
            define flag(self) -> Bool { true }
        }
        attributes Boxed[Size] {
            define flag(self) -> Bool { false }
        }
        let c: Boxed[Color] = axiom
        let s: Boxed[Size] = axiom
        let a: Bool = c.flag
        let b: Bool = Boxed[Size].flag(s)
    "#,
    );
    env.bad("let invalid: Bool = Boxed[Size].flag(c)");
    env.bad("attributes Boxed[T] {\n define flag(self) -> Bool { true }\n}");
}

#[test]
fn test_nested_specific_parametrization() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        inductive List[T] {
            nil
            cons(T, List[T])
        }
        structure Set[K] {
            contains: K -> Bool
        }

        attributes Set[List[Color]] {
            define check_colors(self) -> Bool {
                true  // simplified for testing
            }
        }
        "#,
    );
}

#[test]
fn test_double_nested_parametrization() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        inductive Size {
            small
            large
        }
        inductive List[T] {
            nil
            cons(T, List[T])
        }
        structure Set[K] {
            contains: K -> Bool
        }
        structure Map[K, V] {
            get: K -> V
        }

        attributes Map[List[Color], Set[Size]] {
            define complex_method(self) -> Bool {
                true
            }
        }
        "#,
    );
}

#[test]
fn test_specific_attribute_type_checking() {
    // Test that attributes defined on List[Color] don't work on List[Size]
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        inductive Size {
            small
            large
        }
        inductive List[T] {
            nil
            cons(T, List[T])
        }

        attributes List[Color] {
            define has_red(self) -> Bool {
                axiom
            }
        }

        let color_list: List[Color] = axiom
        let size_list: List[Size] = axiom

        theorem test_color {
            color_list.has_red
        }
        "#,
    );

    // This should fail - List[Size] doesn't have has_red
    env.bad(
        r#"
        theorem test_size {
            size_list.has_red
        }
        "#,
    );
}

#[test]
fn test_specific_vs_generic_attributes() {
    // Test that generic attributes work on all types but specific ones only on the right type
    let mut env = Environment::new_test();

    // First test: just the generic attributes
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        inductive Size {
            small
            large
        }
        inductive List[T] {
            nil
            cons(T, List[T])
        }

        attributes List[T] {
            define generic_method(self) -> Bool {
                axiom
            }
        }

        let color_list: List[Color] = axiom
        let size_list: List[Size] = axiom

        // Generic method should work on both
        theorem test_generic_color {
            color_list.generic_method
        }

        theorem test_generic_size {
            size_list.generic_method
        }
        "#,
    );

    // Now add specific attributes
    env.add(
        r#"
        attributes List[Color] {
            define color_specific(self) -> Bool {
                axiom
            }
        }

        // Specific method should only work on List[Color]
        theorem test_specific_color {
            color_list.color_specific
        }
        "#,
    );

    // This should fail - List[Size] doesn't have color_specific
    env.bad(
        r#"
        theorem test_specific_size {
            size_list.color_specific
        }
        "#,
    );
}

#[test]
fn test_nested_type_mismatch() {
    // Test that Set[List[Color]] attributes don't work on Set[List[Size]]
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        inductive Size {
            small
            large
        }
        inductive List[T] {
            nil
            cons(T, List[T])
        }
        structure Set[K] {
            contains: K -> Bool
        }

        attributes Set[List[Color]] {
            define check_colors(self) -> Bool {
                axiom
            }
        }

        let color_set: Set[List[Color]] = axiom
        let size_set: Set[List[Size]] = axiom

        // Should work on Set[List[Color]]
        theorem test_color_set {
            color_set.check_colors
        }
        "#,
    );

    // Should fail on Set[List[Size]]
    env.bad(
        r#"
        theorem test_size_set {
            size_set.check_colors
        }
        "#,
    );
}
