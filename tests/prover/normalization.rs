// Modified for Venticorn.
use super::*;

#[test]
fn test_proving_with_boxed_bool() {
    let text = r#"
    structure BoxedBool {
        value: Bool
    }

    define boxed_and(a: BoxedBool, b: BoxedBool) -> BoxedBool {
        BoxedBool.new(a.value and b.value)
    }

    theorem goal(b: BoxedBool) {
        not b.value implies not boxed_and(b, b).value
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_anonymous_function_as_argument() {
    let text = r#"
    type Thing: axiom
    let u: Thing = axiom
    define foo(f: Thing -> Bool) -> Bool {
        true
    }
    theorem goal {
        foo(function(t: Thing) { t = u })
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn a_lambda_argument_keeps_its_outer_parameter() {
    verify_succeeds(
        r#"
        type T: axiom
        define apply(f: T -> T, a: T) -> T { f(a) }
        theorem goal(a: T, b: T) { apply(function(x: T) { a }, b) = a }
    "#,
    );
}
