use venticorn::acorn_type::PotentialType;
use venticorn::environment::Environment;
use venticorn::expression::Expression;
use venticorn::project::Project;
use venticorn::prover::{Outcome, Prover};
use venticorn::statement::Statement;

const CLASSES: &str =
    "typeclass M: Magma {\n mul: (M, M) -> M\n}\ntypeclass O: Other {\n item: O\n}\n";
const PAIR: &str = "structure MagmaPair<T: Magma> {\n first: T\n second: T\n}\nclass MagmaPair<Renamed> {\n define prod(self) -> Renamed { self.first.mul(self.second) }\n}\n";

#[test]
fn bounded_families_retain_formals_and_reopening_inherits_bounds_positionally() {
    let mut env = Environment::new_test();
    env.add(&format!("{CLASSES}{PAIR}structure Phantom<T: Magma, U: Other> {{\n flag: Bool\n}}\nclass Phantom<A, B> {{\n let value: Bool = axiom\n define preserve(self) -> Phantom<A, B> {{ self }}\n}}\nlet create<T: Magma, U: Other>: Phantom<T, U> = Phantom.new<T, U>(true)"));
    let magma = env.bindings.get_typeclass_for_name("Magma").unwrap();
    let other = env.bindings.get_typeclass_for_name("Other").unwrap();
    let PotentialType::Unresolved(family) =
        env.bindings.get_potential_type_for_name("Phantom").unwrap()
    else {
        panic!("expected family")
    };
    assert_eq!(
        family
            .params
            .iter()
            .map(|p| (p.name.as_str(), p.typeclass.as_ref()))
            .collect::<Vec<_>>(),
        [("T", Some(magma)), ("U", Some(other))]
    );
    for name in [
        "Phantom.new",
        "Phantom.flag",
        "Phantom.value",
        "Phantom.preserve",
    ] {
        let formals = env.bindings.get_params(name);
        assert_eq!(formals.len(), 2, "{name}");
        assert_eq!(formals[0].typeclass.as_ref(), Some(magma));
        assert_eq!(formals[1].typeclass.as_ref(), Some(other));
    }
    let prod = env.bindings.get_params("MagmaPair.prod");
    assert_eq!(prod[0].name, "Renamed");
    assert_eq!(prod[0].typeclass.as_ref(), Some(magma));
    for name in ["T", "U", "A", "B", "Renamed"] {
        assert!(!env.bindings.name_in_use(name));
    }
    for node in &env.nodes {
        node.proposition().unwrap().value.validate().unwrap();
    }
}

#[test]
fn invalid_family_actuals_and_conflicting_reopenings_roll_back() {
    let mut env = Environment::new_test();
    env.add(&format!(
        "{CLASSES}{PAIR}structure Phantom<T: Magma, U: Other> {{\n flag: Bool\n}}"
    ));
    for source in [
        "let bad: MagmaPair<Bool> = axiom",
        "let bad: Bool = MagmaPair.new<Bool>(true, false).first",
        "let bad: Bool = MagmaPair<Bool>.new(true, false).first",
        "let bad: (MagmaPair<Bool> -> Bool) = MagmaPair.first<Bool>",
        "let bad: Bool = MagmaPair.new(true, false).first",
        "define bad<T>(x: T) -> MagmaPair<T> { MagmaPair.new(x, x) }",
        "define bad<T: Other>(x: T) -> MagmaPair<T> { MagmaPair.new(x, x) }",
        "let bad<T: Magma, U: Other>: Phantom<U, T> = axiom",
        "let bad<T: Magma>: Bool = Phantom.new<T, Bool>(true).flag",
        "class MagmaPair<A: Other> { define bad(self) -> Bool { true } }",
        "class MagmaPair<A, B> { define bad(self) -> Bool { true } }",
        "structure Bad<T: Magma, T: Magma> {\n value: T\n}",
    ] {
        let nodes = env.nodes.len();
        let line = env.last_line();
        let error = env
            .add_statement(
                &mut Project::new_mock(),
                &Statement::parse_str(source).unwrap(),
            )
            .unwrap_err();
        assert!(
            error.message().contains("bound")
                || error.message().contains("parameters")
                || error.message().contains("defined")
                || error.message().contains("duplicate type parameter")
                || error.message().contains("expected type"),
            "{error}"
        );
        assert_eq!(env.nodes.len(), nodes, "{source}");
        assert_eq!(env.last_line(), line, "{source}");
        for name in ["bad", "Bad", "T", "U", "A", "B", "MagmaPair.bad"] {
            assert!(!env.bindings.name_in_use(name), "{source}: {name}");
        }
    }
    env.add("class MagmaPair<Again: Magma> { define keep(self) -> MagmaPair<Again> { self } }");
}

#[test]
fn imported_family_aliases_and_reexports_keep_canonical_bounds_and_spelling() {
    let mut project = Project::new_mock();
    project.mock("/mock/left.ac", &format!("{CLASSES}{PAIR}"));
    project.mock("/mock/right.ac", CLASSES);
    project.mock(
        "/mock/bridge.ac",
        "from left import MagmaPair\ntype Reexport: MagmaPair",
    );
    project.mock("/mock/main.ac", "import left\nimport right\nfrom bridge import Reexport\ntype Alias: Reexport\ndefine make<T: left.Magma>(a: T) -> Alias<T> { Alias.new(a, a) }\ntheorem goal<T: left.Magma>(a: T) { Alias.new(a, a).first = a }");
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let node = env.get_node_by_name("goal");
    let scope = &node.current().block().unwrap().env.bindings;
    let value = scope
        .evaluate_value(
            &Expression::expect_value("forall(x: Alias<T>) { x.first = x.first }"),
            None,
            &project,
        )
        .unwrap();
    let code = scope.value_to_code(&value).unwrap();
    assert!(code.contains("Reexport[T]"), "{code}");
    assert_eq!(
        scope
            .evaluate_value(&Expression::expect_value(&code), None, &project)
            .unwrap(),
        value
    );
    let mut prover = Prover::new(&project, false);
    for fact in node.usable_facts(&project) {
        prover.add_fact(fact);
    }
    prover.set_goal(&node.goal_context().unwrap());
    assert_eq!(prover.quick_search(), Outcome::Success);
    let mut scope = env.child(0, false);
    for source in [
        "let bad: Alias<Bool> = axiom",
        "define bad<T: right.Magma>(a: T) -> Reexport<T> { axiom }",
        "define bad<T: right.Magma>(a: T) -> T { Alias.new(a, a).first }",
    ] {
        let error = scope
            .add_statement(&mut project, &Statement::parse_str(source).unwrap())
            .unwrap_err();
        assert!(
            error.message().contains("class bound") || error.message().contains("expected type"),
            "{error}"
        );
        assert!(!scope.bindings.name_in_use("bad"));
    }
}

#[test]
fn bounded_family_witness_emits_nonempty_proof_and_replays() {
    let source = format!("{CLASSES}structure Marker<T: Magma> {{\n value: Bool\n}}\nclass Marker<T> {{\n define chosen(self) -> Marker<T> {{ axiom }}\n}}\nlet seed<T: Magma>: Marker<T> = axiom\ndefine mul<T: Magma>(a: Marker<T>, b: Marker<T>) -> Marker<T> {{ axiom }}\ndefine marked<T: Magma>(n: Marker<T>) -> Bool {{ exists(d: Marker<T>) {{ mul(seed<T>, d) = n }} }}\naxiom right<T: Magma>(a: Marker<T>, b: Marker<T>) {{ b = seed<T>.chosen -> mul(a, b) = seed<T>.chosen }}\ntheorem goal<T: Magma> {{ marked(seed<T>.chosen) }}");
    fn search(source: &str, shallow: bool) -> Outcome {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", source);
        let id = project.expect_ok("main");
        for node in project.get_env_by_id(id).unwrap().iter_goals() {
            let mut prover = Prover::new(&project, false);
            for fact in node.usable_facts(&project) {
                fact.as_proposition().unwrap().value.validate().unwrap();
                prover.add_fact(fact);
            }
            prover.set_goal(&node.goal_context().unwrap());
            let result = if shallow {
                prover.quick_verification_search()
            } else {
                prover.quick_search()
            };
            if result != Outcome::Success {
                return result;
            }
        }
        Outcome::Success
    }
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", &source);
    let id = project.expect_ok("main");
    let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
    let mut prover = Prover::new(&project, false);
    for fact in node.usable_facts(&project) {
        prover.add_fact(fact);
    }
    prover.set_goal(&node.goal_context().unwrap());
    assert_eq!(prover.quick_search(), Outcome::Success);
    let code = prover
        .get_proof()
        .unwrap()
        .to_code(&node.current().block().unwrap().env.bindings)
        .unwrap();
    assert!(!code.is_empty());
    assert_eq!(
        search(&format!("{source} by {{\n{}\n}}", code.join("\n")), false),
        Outcome::Success
    );
    let bad = format!("{source} by {{ exists(x: Marker<T>) {{ x != x }} }}");
    assert!(matches!(
        search(&bad, false),
        Outcome::Exhausted | Outcome::Timeout | Outcome::Constrained
    ));
    assert_eq!(search(&bad, true), Outcome::Exhausted);
}

#[test]
fn bounded_structure_and_inherited_member_scope_are_admitted() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            typeclass M: Magma {
                mul: (M, M) -> M
            }
            
            structure MagmaPair<T: Magma> {
                first: T
                second: T
            }

            class MagmaPair<T> {
                define prod(self) -> T {
                    self.first.mul(self.second)
                }
            }
            "#,
    );
}

#[test]
fn bounded_family_projection_and_method_equations_prove_without_extra_laws() {
    for (operator, expected) in [("=", Outcome::Success), ("!=", Outcome::Exhausted)] {
        let source = format!("{CLASSES}{PAIR}theorem goal<T: Magma>(a: T, b: T) {{ MagmaPair.new(a, b).prod {operator} a.mul(b) }}");
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", &source);
        let id = project.expect_ok("main");
        let node = project.get_env_by_id(id).unwrap().get_node_by_name("goal");
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            fact.as_proposition().unwrap().value.validate().unwrap();
            prover.add_fact(fact);
        }
        prover.set_goal(&node.goal_context().unwrap());
        let mut ordinary = prover.clone();
        let outcome = ordinary.quick_search();
        if expected == Outcome::Success {
            assert_eq!(outcome, expected);
        } else {
            assert!(matches!(
                outcome,
                Outcome::Exhausted | Outcome::Timeout | Outcome::Constrained
            ));
        }
        assert_eq!(prover.quick_verification_search(), expected);
    }
}

#[test]
fn bounded_family_constraints_keep_scope_and_require_existence() {
    for (constraint, expected) in [("flag", Outcome::Success), ("false", Outcome::Exhausted)] {
        let source = format!("{CLASSES}structure Flagged<T: Magma> {{\n flag: Bool\n}} constraint {{ {constraint} }}");
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", &source);
        let id = project.expect_ok("main");
        let env = project.get_env_by_id(id).unwrap();
        let nodes = env.iter_goals().collect::<Vec<_>>();
        assert_eq!(nodes.len(), 1);
        let node = &nodes[0];
        let bindings = &node.current().block().unwrap().env.bindings;
        let venticorn::acorn_type::AcornType::Arbitrary(param) =
            bindings.get_type_for_name("T").unwrap()
        else {
            panic!("constraint must retain fixed bound parameter")
        };
        assert_eq!(
            param.typeclass.as_ref(),
            env.bindings.get_typeclass_for_name("Magma")
        );
        assert!(!bindings.name_in_use("Flagged"));
        assert!(!bindings.name_in_use("Flagged.new"));
        let mut prover = Prover::new(&project, false);
        for fact in node.usable_facts(&project) {
            prover.add_fact(fact);
        }
        prover.set_goal(&node.goal_context().unwrap());
        let mut ordinary = prover.clone();
        assert_eq!(ordinary.quick_search(), expected);
        assert_eq!(prover.quick_verification_search(), expected);
        assert!(!env.bindings.name_in_use("T"));
    }
}

#[test]
fn bounded_structure_and_explicit_member_scope_are_admitted() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            typeclass M: Magma {
                mul: (M, M) -> M
            }
            
            structure MagmaPair<T: Magma> {
                first: T
                second: T
            }

            class MagmaPair<T: Magma> {
                define prod(self) -> T {
                    self.first.mul(self.second)
                }
            }
            "#,
    );
}

#[test]
fn extra_class_bounds_apply_to_the_member_only() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            typeclass M: Magma {
                mul: (M, M) -> M
            }
            
            structure MagmaPair<T> {
                first: T
                second: T
            }
            "#,
    );
    env.add("class MagmaPair<T: Magma> { define prod(self) -> T { self.first.mul(self.second) } }");
    assert!(!env.bindings.name_in_use("T"));
    env.add("let pair: MagmaPair[Bool] = MagmaPair.new(true, false)");
    env.bad("let bad = pair.prod");
    env.bad("let bad = MagmaPair[Bool].prod(pair)");
    env.add("class MagmaPair<Again> { define keep(self) -> Again { self.first } }");
    env.add("let ok: Bool = pair.keep");
    assert!(!env.bindings.name_in_use("Again"));
}

#[test]
fn test_attribute_with_typeclass_parameter() {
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome

        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        // Actually use the splits method on Set[Color]
        theorem test_splits_on_color_set(s: Set[Color]) {
            s.splits or not s.splits
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_method_usage() {
    // Test that we can actually call the method on concrete types that satisfy the typeclass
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome

        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }

            define has_both(self, a: T, b: T) -> Bool {
                self.contains(a) and self.contains(b)
            }
        }

        let color_set: Set[Color] = axiom

        theorem test_call_splits {
            color_set.splits = color_set.splits
        }

        theorem test_call_has_both {
            color_set.has_both(Color.red, Color.blue) or true
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_with_multiple_instances() {
    // Test that attributes work on multiple types that implement the typeclass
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome
        instance Size: Twosome

        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        let color_set: Set[Color] = axiom
        let size_set: Set[Size] = axiom

        // Both should work since both Color and Size implement Twosome
        theorem test_color_splits {
            color_set.splits or not color_set.splits
        }

        theorem test_size_splits {
            size_set.splits or not size_set.splits
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_with_type_params() {
    // Test that typeclass-constrained attributes can have additional type parameters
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome

        attributes Set[T: Twosome] {
            define map_to<U>(self, f: T -> U) -> Set[U] {
                Set[U].new(function(u: U) {
                    exists(t: T) {
                        self.contains(t) and f(t) = u
                    }
                })
            }
        }

        type Nat: axiom
        let color_set: Set[Color] = axiom
        let f: Color -> Nat = axiom

        theorem test_map_to {
            color_set.map_to(f) = color_set.map_to(f)
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_type_syntax() {
    // Test different ways to access typeclass-constrained attributes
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome

        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        let color_set: Set[Color] = axiom

        // Both syntaxes should work
        theorem test_dot_syntax {
            color_set.splits or not color_set.splits
        }

        theorem test_type_syntax {
            Set.splits(color_set) or not Set.splits(color_set)
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_should_fail_on_non_instance() {
    // Test that typeclass-constrained attributes don't work on types that don't implement the typeclass
    let mut env = Environment::new_test();
    env.add(
        r#"
        inductive Color {
            red
            blue
        }
        type Nat: axiom
        structure Set[K] {
            contains: K -> Bool
        }

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome
        // Note: Nat does NOT implement Twosome

        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        let nat_set: Set[Nat] = axiom
        "#,
    );

    // This should fail because Nat doesn't implement Twosome
    env.bad(
        r#"
        theorem test_nat_splits {
            nat_set.splits
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_combining_with_generic() {
    // Test that we can have both generic and typeclass-constrained attributes on the same type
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome

        // Generic attribute that works on all Set[K]
        attributes Set[K] {
            define is_empty(self) -> Bool {
                forall(k: K) {
                    not self.contains(k)
                }
            }
        }

        // Typeclass-constrained attribute that only works on Set[T: Twosome]
        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        let color_set: Set[Color] = axiom

        // Both should work on Set[Color]
        theorem test_generic_method {
            color_set.is_empty or not color_set.is_empty
        }

        theorem test_typeclass_method {
            color_set.splits or not color_set.splits
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_with_recursive_method() {
    // Test typeclass-constrained attributes with recursive structures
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome

        attributes List[T: Twosome] {
            define has_distinct_pair(self) -> Bool {
                match self {
                    List.nil {
                        false
                    }
                    List.cons(head, tail) {
                        match tail {
                            List.nil {
                                false
                            }
                            List.cons(second, rest) {
                                head != second or tail.has_distinct_pair
                            }
                        }
                    }
                }
            }
        }

        let color_list: List[Color] = axiom

        theorem test_distinct_pair {
            color_list.has_distinct_pair or not color_list.has_distinct_pair
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_with_concrete_params() {
    // Test that we can have attributes on Set[Color] AND Set[T: Twosome]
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        instance Color: Twosome
        instance Size: Twosome

        // Attribute specific to Set[Color]
        attributes Set[Color] {
            define has_red(self) -> Bool {
                self.contains(Color.red)
            }
        }

        // Attribute for all Set[T: Twosome]
        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        let color_set: Set[Color] = axiom
        let size_set: Set[Size] = axiom

        // Set[Color] should have both has_red (specific) and splits (typeclass)
        theorem test_color_has_red {
            color_set.has_red or not color_set.has_red
        }

        theorem test_color_splits {
            color_set.splits or not color_set.splits
        }

        // Set[Size] should only have splits (typeclass), not has_red
        theorem test_size_splits {
            size_set.splits or not size_set.splits
        }
        "#,
    );

    // This should fail - Set[Size] doesn't have has_red
    env.bad(
        r#"
        theorem test_size_has_red {
            size_set.has_red
        }
        "#,
    );
}

#[test]
fn test_typeclass_attribute_multiple_constraints() {
    // Test attributes with multiple typeclass constraints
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

        typeclass T: Twosome {
            has_two {
                exists(a: T, b: T) {
                    a != b
                }
            }
        }

        typeclass T: HasDefault {
            default_value: T
        }

        instance Color: Twosome
        instance Color: HasDefault {
            let default_value: Color = Color.red
        }

        attributes Set[T: Twosome] {
            define splits(self) -> Bool {
                exists(a: T, b: T) {
                    self.contains(a) and not self.contains(b)
                }
            }
        }

        attributes Set[T: HasDefault] {
            define contains_default(self) -> Bool {
                self.contains(HasDefault.default_value)
            }
        }

        let color_set: Set[Color] = axiom

        // Set[Color] should have both attributes since Color implements both typeclasses
        theorem test_splits {
            color_set.splits or not color_set.splits
        }

        theorem test_contains_default {
            color_set.contains_default or not color_set.contains_default
        }
        "#,
    );
}
