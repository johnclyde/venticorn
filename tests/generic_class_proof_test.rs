use venticorn::project::Project;
use venticorn::prover::{Outcome, Prover};

const PAIR: &str = "structure Pair<T, U> {\n first: T\n second: U\n}\nclass Pair<T, U> {\n define swap(self) -> Pair<U, T> { Pair.new(self.second, self.first) }\n}\n";

fn verify(source: &str) -> Outcome {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", source);
    let id = project.expect_ok("main");
    for node in project.get_env_by_id(id).unwrap().iter_goals() {
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            fact.as_proposition().unwrap().value.validate().unwrap();
            prover.add_fact(fact);
        }
        let context = node.goal_context().unwrap();
        assert!(!context.value().has_generic());
        prover.set_goal(&context);
        let outcome = prover.quick_verification_search();
        assert!(
            !matches!(outcome, Outcome::Error(_)),
            "{:?}",
            prover.error()
        );
        if outcome != Outcome::Success {
            return outcome;
        }
    }
    Outcome::Success
}

#[test]
fn double_swap_is_found_by_generic_proof_search() {
    for (relation, expected) in [("=", Outcome::Success), ("!=", Outcome::Exhausted)] {
        let source =
            format!("{PAIR}theorem goal<T, U>(p: Pair<T, U>) {{ p.swap.swap {relation} p }}");
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", &source);
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let node = env.get_node_by_name("goal");
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            prover.add_fact(fact);
        }
        prover.set_goal(&node.goal_context().unwrap());
        let outcome = prover.quick_search();
        if expected == Outcome::Success {
            assert_eq!(outcome, Outcome::Success);
        } else {
            assert!(
                matches!(
                    outcome,
                    Outcome::Exhausted | Outcome::Timeout | Outcome::Constrained
                ),
                "false inequality was not rejected: {outcome:?}"
            );
            assert_eq!(verify(&source), Outcome::Exhausted);
        }
    }
}

#[test]
fn generated_generic_method_witness_replays_with_false_control() {
    for actual in ["Bool", "(Bool -> Bool) -> Bool"] {
        let source = format!(
            "structure Marker<T> {{\n value: Bool\n}}\n\
             class Marker<T> {{\n define chosen(self) -> Marker<T> {{ axiom }}\n}}\n\
             let seed: Marker<{actual}> = axiom\n\
             let mul: (Marker<{actual}>, Marker<{actual}>) -> Marker<{actual}> = axiom\n\
             define marked(n: Marker<{actual}>) -> Bool {{ exists(d: Marker<{actual}>) {{ mul(seed, d) = n }} }}\n\
             axiom marker_right(a: Marker<{actual}>, b: Marker<{actual}>) {{ b = seed.chosen -> mul(a, b) = seed.chosen }}\n\
             theorem goal {{ marked(seed.chosen) }}"
        );
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", &source);
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let node = env.get_node_by_name("goal");
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            prover.add_fact(fact);
        }
        prover.set_goal(&node.goal_context().unwrap());
        assert_eq!(prover.quick_search(), Outcome::Success);
        let code = prover.get_proof().unwrap().to_code(&env.bindings).unwrap();
        assert!(!code.is_empty());
        assert!(code.join("\n").contains("chosen"), "{code:?}");
        assert_eq!(
            verify(&format!("{source} by {{\n{}\n}}", code.join("\n"))),
            Outcome::Success
        );
        assert_eq!(
            verify(&format!(
                "{source} by {{ exists(p: Marker<{actual}>) {{ p != p }} }}"
            )),
            Outcome::Exhausted
        );
    }
}

#[test]
fn generic_recursive_member_constants_keep_class_parameters() {
    let source = "inductive Nat {\n zero\n suc(Nat)\n}\nstructure Box<T, U> {\n value: T\n}\nclass Box<T, U> {\n define repeat(self, n: Nat) -> T { match n {\n Nat.zero { self.value }\n Nat.suc(previous) { self.repeat(previous) }\n} }\n}\ntheorem goal<T, U>(value: T) { Box.new<T, U>(value).repeat(Nat.suc(Nat.zero)) = value }";
    assert_eq!(verify(source), Outcome::Success);
    assert_eq!(
        verify(&source.replace("= value }", "!= value }")),
        Outcome::Exhausted
    );
}

#[test]
fn generic_swap_defining_equation_keeps_both_parameter_orders() {
    assert_eq!(
        verify(&format!(
            "{PAIR}theorem goal<T, U>(p: Pair<T, U>) {{ p.swap = Pair.new(p.second, p.first) }}"
        )),
        Outcome::Success
    );
}

#[test]
fn constant_boolean_functions_preserve_polarity_after_specialization() {
    for (body, claim, opposite) in [
        ("false", "not flag(x)", "flag(x)"),
        ("true", "flag(x)", "not flag(x)"),
    ] {
        let check = |goal: &str| {
            verify(&format!(
                "define flag<T>(x: T) -> Bool {{ {body} }}\ntheorem goal<T>(x: T) {{ {goal} }}"
            ))
        };
        assert_eq!(check(claim), Outcome::Success);
        assert!(matches!(
            check(opposite),
            Outcome::Exhausted | Outcome::Constrained
        ));
    }
}

#[test]
fn function_valued_class_constants_use_the_enclosing_parameter() {
    let source = r#"
        structure Box<T> {
            item: T
        }
        class Box<T> {
            let const_false: T -> Bool = function(x: T) { false }
        }
        theorem goal<T>(x: T) { not Box<T>.const_false(x) }
    "#;
    assert_eq!(verify(source), Outcome::Success);
    assert!(matches!(
        verify(&source.replace("not Box", "Box")),
        Outcome::Exhausted | Outcome::Constrained
    ));

    let mut env = venticorn::environment::Environment::new_test();
    env.add("structure Box<T> {\n item: T\n}");
    let statement = venticorn::statement::Statement::parse_str(
        "class Box<T> {\n let extra<U>: U -> Bool = function(x: U) { false }\n}",
    )
    .unwrap();
    let error = env
        .add_statement(&mut Project::new_mock(), &statement)
        .unwrap_err();
    assert!(error.to_string().contains("top level"), "{error}");
    assert!(!env.bindings.name_in_use("Box.extra"));
}

#[test]
fn qualified_method_proofs_infer_the_result_from_the_function_argument() {
    let source=format!("{PAIR}attributes Pair[T, U] {{\n define map_first[V](self, f: T -> V) -> V {{ f(self.first) }}\n}}\ntheorem goal[A,B,C](p: Pair[A,B], f: A -> C) {{ Pair.map_first(p,f) = f(p.first) }}");
    assert_eq!(verify(&source), Outcome::Success);
}

#[test]
fn generic_method_proofs_use_the_bound_receiver() {
    let source = r#"
        structure BoolPair {
            first: Bool
            second: Bool
        }
        attributes BoolPair {
            define apply_first[T](self, f: Bool -> T) -> T { f(self.first) }
        }
        theorem goal(b: BoolPair, f: Bool -> Bool) { b.apply_first(f) = f(b.first) }
    "#;
    assert_eq!(verify(source), Outcome::Success);
    assert_eq!(
        verify(&source.replace("b.apply_first(f)", "BoolPair.apply_first(b, f)")),
        Outcome::Success
    );
}

#[test]
fn receiver_and_method_actuals_keep_their_distinct_positions() {
    let source = format!("{PAIR}attributes Pair[T, U] {{\n define map_first[V](self, f: T -> V) -> V {{ f(self.first) }}\n}}\ntheorem goal[A,B,C](p: Pair[A,B], f: A -> C) {{ p.map_first(f) = f(p.first) }}");
    assert_eq!(verify(&source), Outcome::Success);
}

#[test]
fn nested_set_products_use_a_finite_set_of_specializations() {
    let source = r#"

        structure Set[K] {
            contains: K -> Bool
        }
        structure Pair[K1, K2] {
            first: K1
            second: K2
        }
        define elem_in_product[K1,K2](a1: Set[K1], a2: Set[K2], p: Pair[K1,K2]) -> Bool {
            a1.contains(p.first) and a2.contains(p.second)
        }
        attributes Set[K1] {
            define mul[K2](self, a: Set[K2]) -> Set[Pair[K1,K2]] {
                Set[Pair[K1,K2]].new(elem_in_product(self, a))
            }
        }
        theorem nested[K,L](a: Set[K], b: Set[L], c: Set[L]) {
            a.mul(b).mul(c) = (a * b) * c
        }
    "#;
    assert_eq!(verify(source), Outcome::Success);
}

#[test]
fn chained_generic_maps_do_not_prove_an_arbitrary_result() {
    let source = r#"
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
    theorem goal<T, U>(items: List<T>, f: T -> U, g: U -> U, expected: List<U>) {
        items.map(f).map(g) = expected
    }
    "#;
    assert!(matches!(
        verify(source),
        Outcome::Constrained | Outcome::Exhausted | Outcome::Timeout
    ));
}

#[test]
fn indexed_products_do_not_prevent_the_empty_set_witness() {
    // Specializing the indexed product introduces function types recursively.
    let source = r#"
    structure Set[K] {
        contains: K -> Bool
    }
    define constant_false[K](x: K) -> Bool {
        false
    }
    attributes Set[K] {
        let empty_set = Set[K].new(constant_false[K])
    }
    structure Map[K, L] {
        in_space: Set[K]
        out_space: Set[L]
        fn: K -> L
    }
    attributes Map[K, L] {
        define is_surjective(self) -> Bool {
            forall(y: L) {
                self.out_space.contains(y) implies exists(x: K) {
                    self.in_space.contains(x) and self.fn(x) = y
                }
            }
        }
    }
    define elem_in_product_index_map[I, K](m: Map[I, Set[K]], x: I -> K) -> Bool {
        forall(i: I) {
            m.in_space.contains(i) implies m.fn(i).contains(x(i))
        }
    }
    define product_index_map[I, K](m: Map[I, Set[K]]) -> Set[I -> K] {
        Set[I -> K].new(elem_in_product_index_map(m))
    }
    attributes Set[K] {
        define superset(self, a: Set[K]) -> Bool {
            forall(x: K) {
                a.contains(x) implies self.contains(x)
            }
        }
    }
    define power_set[K](a: Set[K]) -> Set[Set[K]] {
        Set[Set[K]].new(a.superset)
    }
    type Nat: axiom
    attributes Set[K] {
        define is_finite_set(self) -> Bool {
            if self = Set[K].empty_set {
                true
            } else {
                exists(num: Nat, m: Map[Nat, K]) {
                    m.out_space = self
                }
            }
        }
    }
    theorem goal[K] {
        exists(s: Set[K]) {
            s.is_finite_set
        }
    }
    "#;
    assert_eq!(verify(source), Outcome::Success);
}
