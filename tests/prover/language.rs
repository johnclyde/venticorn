// Modified for Venticorn.
use super::*;

#[test]
fn legacy_implication_and_keyword_produce_the_same_goal() {
    for connective in ["->", "implies"] {
        let source = format!("theorem goal(a: Bool) {{ a {connective} a }}");
        assert_eq!(prove_text(&source, "goal"), Outcome::Success);
    }
}

#[test]
fn test_proof_inside_theorem_block() {
    let text = r#"
            type Thing: axiom
            let t: Thing = axiom
            theorem reflexivity(x: Thing) {
                x = x
            } by {
                reflexivity(t)
            }
            "#;

    expect_proof(text, "reflexivity(t)", &[]);
}

#[test]
fn test_proof_inside_forall_block() {
    let text = r#"
            type Thing: axiom
            let t: Thing = axiom
            let foo: Thing -> Bool = axiom
            axiom foo_t { foo(t) }
            forall(x: Thing) {
                x = t implies foo(x)
            }
            "#;

    expect_proof(text, "x = t implies foo(x)", &[]);
}

#[test]
fn test_proof_inside_if_block() {
    let text = r#"
            type Thing: axiom
            forall(x: Thing, y: Thing) {
                if x = y {
                    x = y
                }
            }
            "#;
    expect_proof(text, "x = y", &[]);
}

#[test]
fn test_structure_new_equation() {
    let text = r#"
            structure Pair {
                first: Bool
                second: Bool
            }
            theorem goal(p: Pair) { p = Pair.new(Pair.first(p), Pair.second(p)) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_structure_first_member_equation() {
    let text = r#"
            structure Pair {
                first: Bool
                second: Bool
            }
            theorem goal(a: Bool, b: Bool) { Pair.first(Pair.new(a, b)) = a }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_structure_second_member_equation() {
    let text = r#"
            structure Pair {
                first: Bool
                second: Bool
            }
            theorem goal(a: Bool, b: Bool) { Pair.second(Pair.new(a, b)) = b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_inductive_no_confusion_property() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            theorem goal(a: Nat) { Nat.suc(a) != Nat.zero }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_inductive_canonical_form_principle() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            theorem goal(a: Nat) { a = Nat.zero or exists(b: Nat) { a = Nat.suc(b) } }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_inductive_constructors_injective() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            theorem goal(a: Nat, b: Nat) { Nat.suc(a) = Nat.suc(b) implies a = b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_prover_gets_structural_induction() {
    let text = r#"
            inductive Nat {
                zero
                suc(Nat)
            }
            let f: Nat -> Bool = axiom
            axiom base {
                f(Nat.zero)
            }
            axiom step(k: Nat) {
                f(k) implies f(k.suc)
            }
            theorem goal(n: Nat) {
                f(n)
            }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_proving_parametric_theorem() {
    let text = r#"
            theorem goal<T>(a: T, b: T, c: T) {
                a = b and b = c implies a = c
            } by {
                if (a = b and b = c) {
                    a = c
                }
            }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_proving_parametric_theorem_no_block() {
    let text = r#"
            theorem goal<T>(a: T, b: T, c: T) { a = b and b = c implies a = c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_citing_parametric_theorem() {
    verify_succeeds(
        r#"
            type Nat: axiom
            let zero: Nat = axiom
            theorem foo<T>(a: T) { a = a }
            theorem goal { foo(zero) }
        "#,
    );
}

#[test]
fn test_applying_parametric_function() {
    let text = r#"
            type Nat: axiom
            define foo<T>(a: T) -> Bool { (a = a) }
            let zero: Nat = axiom
            theorem goal { foo(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_parametric_definition_and_theorem() {
    let text = r#"
            define foo<T>(a: T) -> Bool { axiom }
            axiom foo_true<T>(a: T) { foo(a) }
            type Nat: axiom
            let zero: Nat = axiom
            theorem goal { foo(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_parameter_name_can_change() {
    let text = r#"
            define foo<T>(a: T) -> Bool { axiom }
            axiom foo_true<U>(a: U) { foo(a) }
            type Nat: axiom
            let zero: Nat = axiom
            theorem goal { foo(zero) }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_using_imported_axiom() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/bar.ac",
        r#"
            type Bar: axiom
            let bar: Bar = axiom
            let morph: Bar -> Bar = axiom
            axiom meq(b: Bar) { morph(b) = morph(bar) }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
            import bar
            theorem goal(a: bar.Bar, b: bar.Bar) { bar.morph(a) = bar.morph(b) }
        "#,
    );
    let (outcome, _) = prove_condensed(&mut p, "main", "goal");
    assert_eq!(outcome, Outcome::Success);
}

#[test]
fn test_proof_using_else() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        let c: Bool = axiom
        if a {
            b
        } else {
            c
        }
        theorem goal { not a implies c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_using_else_when_missing_if_block() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        if a {
        } else {
            b
        }
        theorem goal { not a implies b }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_nested_if_else() {
    let text = r#"
        let a: Bool = axiom
        let b: Bool = axiom
        let c: Bool = axiom
        if a {
            if b {
                c
            } else {
                c
            }
        }
        theorem goal { a implies c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_infix_addition_goes_left_to_right() {
    let text = r#"
        type Nat: axiom
        class Nat {
            define add(self, other: Nat) -> Nat { axiom }
        }
        theorem goal(a: Nat, b: Nat, c: Nat) { Nat.add(Nat.add(a, b), c) = a + b + c }
        theorem antigoal(a: Nat, b: Nat, c: Nat) { Nat.add(a, Nat.add(b, c)) = a + b + c }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
    assert_eq!(prove_text(text, "antigoal"), Outcome::Exhausted);
}

#[test]
fn test_infix_mul_before_plus() {
    let text = r#"
        type Nat: axiom
        class Nat {
            define add(self, other: Nat) -> Nat { axiom }
            define mul(self, other: Nat) -> Nat { axiom }
        }
        theorem goal1(a: Nat, b: Nat, c: Nat) { Nat.add(Nat.mul(a, b), c) = a * b + c }
        theorem goal2(a: Nat, b: Nat, c: Nat) { Nat.add(a, Nat.mul(b, c)) = a + b * c }
        "#;
    assert_eq!(prove_text(text, "goal1"), Outcome::Success);
    assert_eq!(prove_text(text, "goal2"), Outcome::Success);
}

#[test]
fn test_ways_to_call_methods() {
    let text = r#"
        type Nat: axiom
        class Nat {
            define suc(self) -> Nat { axiom }
            define add(self, other: Nat) -> Nat { axiom }
        }
        theorem goal1(a: Nat) { a.suc.suc = Nat.suc(Nat.suc(a)) }
        theorem goal2(a: Nat) { a.suc.suc = Nat.suc(a).suc }
        theorem goal3(a: Nat, b: Nat) { (a + b).suc = Nat.suc(Nat.add(a, b)) }
        "#;
    assert_eq!(prove_text(text, "goal1"), Outcome::Success);
    assert_eq!(prove_text(text, "goal2"), Outcome::Success);
    assert_eq!(prove_text(text, "goal3"), Outcome::Success);
}

#[test]
fn test_bag_of_digits() {
    let text = r#"
        type Bag: axiom
        class Bag {
            let 1: Bag = axiom
            let 2: Bag = axiom
            define read(self, other: Bag) -> Bag { axiom }
        }
        numerals Bag
        axiom comm(a: Bag, b: Bag) { a.read(b) = b.read(a) }
        theorem goal { 12 = 21 }
        "#;
    assert_eq!(prove_text(text, "goal"), Outcome::Success);
}

#[test]
fn test_verify_function_satisfy() {
    let text = r#"
        type Nat: axiom
        let zero: Nat = axiom
        let one: Nat = axiom
        axiom zero_neq_one { zero != one }
        let flip(a: Nat) -> b: Nat satisfy {
            a != b
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_if_else_theorem() {
    let text = r#"
        type Nat: axiom
        let f: Nat -> Bool = axiom
        let g: Nat -> Bool = axiom
        let h: Nat -> Bool = axiom
        axiom fgh(a: Nat) {
            if f(a) {
                g(a)
            } else {
                h(a)
            }
        }
        theorem goal(a: Nat) {
            g(a) or h(a)
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_verify_function_satisfy_with_if_else() {
    let text = r#"
        type Nat: axiom
        let suc: Nat -> Nat = axiom
        let zero: Nat = axiom
        axiom base(a: Nat) {
            a = zero or exists(b: Nat) { a = suc(b) }
        }
        let pred(a: Nat) -> b: Nat satisfy {
            if a = zero {
                b = zero
            } else {
                suc(b) = a
            }
        } by {
            if a != zero {
                exists(b: Nat) { a = suc(b) }
            }
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_with_match_in_define() {
    let text = r#"
            inductive Foo {
                bar
                baz
            }
            define foo(f: Foo) -> Bool {
                match f {
                    Foo.bar { true }
                    Foo.baz { true }
                }
            }
            theorem goal(f: Foo) { foo(f) }
        "#;
    assert_eq!(
        verify(text).expect("normalization failed"),
        Outcome::Success
    );
}
#[test]
fn test_prove_with_match_in_let() {
    verify_succeeds(
        r#"
            inductive Foo {
                bar
                baz
            }
            let foo: Bool = match Foo.bar {
                Foo.bar { true }
                Foo.baz { false }
            }
            theorem goal { foo }
        "#,
    );
}

#[test]
fn test_prove_with_match_statement() {
    // Combine a match-defined value with an exhaustive proof by cases.
    let text = r#"
        type Nat: axiom
        class Nat {
            define suc(self) -> Nat { axiom }
        }

        inductive Int {
            from_nat(Nat)
            neg_suc(Nat)
        }

        define abs_case_1(a: Int, n: Nat) -> Bool {
            a = Int.from_nat(n)
        }

        define abs_case_2(a: Int, n: Nat) -> Bool {
            exists(k: Nat) {
                a = Int.neg_suc(k) and n = k.suc
            }
        }

        define abs(a: Int) -> Nat {
            match a {
                Int.from_nat(n) {
                    n
                }
                Int.neg_suc(k) {
                    k.suc
                }
            }
        }

        theorem goal(a: Int) {
            abs_case_1(a, abs(a)) or abs_case_2(a, abs(a))
        } by {
            match a {
                Int.from_nat(n) {
                    abs_case_1(a, abs(a))
                }
                Int.neg_suc(k) {
                    abs_case_2(a, abs(a))
                }
            }
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_easy_constraint() {
    let text = r#"
        structure Foo {
            first: Bool
            second: Bool
        } constraint {
            first = second
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_impossible_constraint() {
    let text = r#"
        structure Foo {
            first: Bool
            second: Bool
            third: Bool
        } constraint {
            first != second and first != third and second != third
        }
        "#;
    verify_fails(text);
}
#[test]
fn test_prove_constraint_equation_with_distinct_witnesses() {
    let text = r#"
        let left: Bool = axiom
        let right: Bool = axiom
        axiom { left != right }
        structure Foo {
            first: Bool
            second: Bool
        } constraint {
            first != second
        }
        theorem goal(f: Foo) {
            f.first != f.second
        }
        "#;
    verify_succeeds(text);
}
#[test]
fn test_boolean_inequality_nonemptiness_without_witnesses_is_not_yet_proved() {
    verify_fails("structure Foo {\n first: Bool\n second: Bool\n} constraint { first != second }");
}

#[test]
fn test_prove_disjunctive_constraint_equation() {
    verify_succeeds("structure Foo {\n first: Bool\n second: Bool\n} constraint { first or second }\ntheorem goal(f: Foo) { f.first or f.second }");
}
#[test]
fn test_prove_constrained_member_equation() {
    let text = r#"
        type Foo: axiom
        let foo: Foo = axiom
        let foof: Foo -> Bool = axiom
        axiom {
            foof(foo)
        }

        structure Bar {
            f: Foo
        } constraint {
            foof(f)
        }
        theorem goal(f: Foo) {
            foof(f) implies Bar.new(f).f = f
        }
        "#;
    verify_succeeds(text);
}

#[test]
fn test_prove_member_equation_requires_constraint() {
    // This shouldn't work, because f may fail the constraint, so projecting Bar.new(f) need not recover f.
    let text = r#"
        type Foo: axiom
        let foo: Foo = axiom
        let foof: Foo -> Bool = axiom
        axiom {
            foof(foo)
        }

        structure Bar {
            f: Foo
        } constraint {
            foof(f)
        }
        theorem goal(f: Foo) {
            Bar.new(f).f = f
        }
        "#;
    verify_fails(text);
}
#[test]
fn test_boolean_equality_from_both_implications() {
    verify_succeeds(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            axiom { a implies b }
            axiom { b implies a }
            theorem { a = b }
        "#,
    );
}

#[test]
fn test_one_implication_does_not_establish_boolean_equality() {
    verify_fails(
        r#"
            let a: Bool = axiom
            let b: Bool = axiom
            axiom { a implies b }
            theorem { a = b }
        "#,
    );
}

#[test]
fn documentation_cannot_supply_or_remove_a_proof_premise() {
    let true_claim = "/// Documentation\ntheorem goal(p: Bool) { p implies p }";
    assert_eq!(prove_text(true_claim, "goal"), Outcome::Success);
    let false_claim = "/// axiom assume_all(p: Bool) { p }\ntheorem goal(p: Bool) { p }";
    assert_eq!(prove_text(false_claim, "goal"), Outcome::Exhausted);
}

#[test]
fn derived_attributes_unfold_using_the_checked_typeclass_bound() {
    let declarations = "typeclass A: Addable {\n zero: A\n add: (A, A) -> A\n}\nattributes A: Addable {\n define plus_zero(self) -> A { A.add(self, A.zero) }\n}";
    verify_succeeds(&format!(
        "{declarations}\ntheorem goal<A: Addable>(x: A) {{ x.plus_zero = A.add(x, A.zero) }}"
    ));
    verify_fails(&format!(
        "{declarations}\ntheorem goal<A: Addable>(x: A) {{ x.plus_zero = x }}"
    ));
}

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
fn recursive_list_method_matches_its_function_form() {
    let text = r#"
    inductive List<T> {
        nil
        cons(T, List<T>)
    }

    attributes List<T> {
        define map<U>(self, f: T -> U) -> List<U> {
            match self {
                List.nil {
                    List.nil<U>
                }
                List.cons(head, tail) {
                    List.cons(f(head), tail.map(f))
                }
            }
        }
    }

    define map<T, U>(items: List<T>, f: T -> U) -> List<U> {
        match items {
            List.nil {
                List.nil<U>
            }
            List.cons(head, tail) {
                List.cons(f(head), tail.map(f))
            }
        }
    }

    theorem pointwise<T, U>(items: List<T>, f: T -> U) {
        items.map(f) = map(items, f)
    } by {
        match items {
            List.nil {
                items.map(f) = List.nil<U>
                map(items, f) = List.nil<U>
                items.map(f) = map(items, f)
            }
            List.cons(head, tail) {
                items.map(f) = List.cons(f(head), tail.map(f))
                map(items, f) = List.cons(f(head), tail.map(f))
                items.map(f) = map(items, f)
            }
        }
    }

    theorem map_equivalence<T, U> {
        List.map<T, U> = map<T, U>
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn mapping_a_nonempty_list_reduces_to_the_recursive_method() {
    let text = r#"
    inductive List<T> {
        nil
        cons(T, List<T>)
    }


    attributes List<T> {
        define map<U>(self, f: T -> U) -> List<U> {
            match self {
                List.nil {
                    List.nil<U>
                }
                List.cons(head, tail) {
                    List.cons(f(head), tail.map(f))
                }
            }
        }
    }

    theorem goal<T, U>(head: T, tail: List<T>, f: T -> U) {
        List.cons(head, tail).map(f) = List.cons(f(head), tail.map(f))
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn mapping_a_present_option_preserves_the_constructor() {
    let text = r#"
    inductive Option<T> {
        none
        some(T)
    }

    attributes Option<T> {
        define map<U>(self, f: T -> U) -> Option<U> {
            match self {
                Option.none {
                    Option.none<U>
                }
                Option.some(t) {
                    Option.some(f(t))
                }
            }
        }
    }

    theorem goal<T, U>(t: T, f: T -> U) {
        Option.some(t).map(f) = Option.some(f(t))
    }
    "#;
    verify_succeeds(text);
}
