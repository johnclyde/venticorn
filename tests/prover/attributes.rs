// Modified for Venticorn.
use super::*;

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

#[test]
fn test_proving_with_attributes_on_parametrized_types() {
    // Test that we can define attributes on specific instantiations of parametrized types
    let text = r#"
    inductive Color {
        red
        blue
    }

    inductive List<T> {
        nil
        cons(T, List<T>)
    }

    // Define an attribute specifically for List[Color]
    attributes List[Color] {
        define has_red(self) -> Bool {
            match self {
                List.nil {
                    false
                }
                List.cons(head, tail) {
                    if head = Color.red {
                        true
                    } else {
                        tail.has_red
                    }
                }
            }
        }
    }

    theorem red_list_has_red {
        List.cons(Color.red, List.nil<Color>).has_red
    }

    theorem blue_list_no_red {
        not List.cons(Color.blue, List.nil<Color>).has_red
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn test_proving_with_typeclass_constrained_attributes() {
    // Test that we can define attributes with typeclass constraints (Foo[T: Bar] syntax)
    // and prove a simple theorem using them
    let text = r#"
    inductive Color {
        red
        blue
    }

    structure Set[K] {
        contains: K -> Bool
    }

    typeclass T: HasCompare {
        compare: (T, T) -> Bool
    }

    let color_compare: (Color, Color) -> Bool = axiom

    instance Color: HasCompare {
        let compare: (Color, Color) -> Bool = color_compare
    }

    // Define an attribute on Set[T: HasCompare]
    attributes Set[T: HasCompare] {
        define has_both(self, a: T, b: T) -> Bool {
            self.contains(a) and self.contains(b)
        }
    }

    // Just prove the definition expands correctly
    theorem has_both_def(s: Set[Color], a: Color, b: Color) {
        s.has_both(a, b) = (s.contains(a) and s.contains(b))
    } by {
        if s.has_both(a, b) {
            s.contains(a) and s.contains(b)
        }
        if s.contains(a) and s.contains(b) {
            s.has_both(a, b)
        }
    }
    "#;
    verify_succeeds(text);
}

#[test]
fn specialized_attributes_can_call_each_other() {
    let text = r#"
    inductive Color {
        red
        blue
    }

    structure Set[K] {
        contains: K -> Bool
    }

    attributes Set[Color] {
        define has_red(self) -> Bool {
            exists(a: Color) {
                self.contains(Color.red)
            }
        }

        define has_non(self, c: Color) -> Bool {
            exists(a: Color) {
                self.contains(a) and a != c
            }
        }

        define red_splits(self) -> Bool {
            self.has_red and self.has_non(Color.red)
        }
    }

    define true_fn(c: Color) -> Bool {
        true
    }

    let universal = Set.new(true_fn)

    theorem goal {
        universal.red_splits
    } by {
        let b = Color.blue
        universal.contains(b) and b != Color.red
        universal.has_non(Color.red)
        universal.has_red
    }
    "#;
    verify_succeeds(text);
}
