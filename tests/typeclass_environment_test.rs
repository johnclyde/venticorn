// Modified for Venticorn.
use venticorn::environment::Environment;
use venticorn::project::Project;

#[test]
fn test_env_let_statements_with_params() {
    let mut env = Environment::new_test();
    env.add(
        r#"
        typeclass P: PointedSet {
            zero: P
        }

        let z<P: PointedSet>: P = P.zero

        define is_zero<P: PointedSet>(x: P) -> Bool {
            z<P> = x
        }
        "#,
    );
}

#[test]
fn test_instance_codegen() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            typeclass F: Foo {
                inverse: F -> F
                bar: F
            }
            inductive Qux {
                qux
                quux
            }
            let other: Qux -> Qux = axiom
            instance Qux: Foo {
                let inverse: Qux -> Qux = other
                let bar: Qux = Qux.qux
            }
            "#,
    );
    env.bindings.expect_good_code("Foo.bar<Qux>");
    env.bindings.expect_good_code("Foo.inverse(Qux.qux)");
    env.bindings.expect_good_code("Foo.inverse<Qux>");
}

#[test]
fn test_typeclass_codegen() {
    let mut env = Environment::new_test();
    env.add(
        r#"
            typeclass F: Foo {
                inverse: F -> F
                add: (F, F) -> F
                bar: F
            }

            let qux<F: Foo>: Bool = axiom

            theorem goal<F: Foo>(f: F) {
                true
            }
        "#,
    );
    assert_eq!(env.iter_goals().count(), 1);
    assert!(!env.bindings.name_in_use("F"));
    let scope = env.get_bindings("goal").unwrap();
    scope.expect_good_code("F.bar");
    scope.expect_good_code("F.add");
    scope.expect_good_code("F.add = F.add");
    scope.expect_good_code("f.inverse");
    scope.expect_good_code("f + f");
    // No value arguments determine the type of this constant.
    scope.expect_good_code("qux<F>");
    scope.expect_good_code("qux<F> and qux<F>");
}

#[test]
fn theorem_bindings_resolve_the_local_parameter_without_a_proof_statement() {
    use venticorn::acorn_type::AcornType;
    let mut env = Environment::new_test();
    env.add("typeclass T: Pointed {\n point: T\n}\naxiom known { true }\ntheorem goal<F: Pointed> { true }\ntheorem later<G: Pointed> { true }");
    assert!(env.get_bindings("missing").is_none());
    assert!(env.get_bindings("known").is_none());
    assert!(!env.bindings.name_in_use("F"));
    let scope = env.get_bindings("goal").unwrap();
    let Some(AcornType::Arbitrary(param)) = scope.get_type_for_name("F") else {
        panic!("the theorem parameter must be fixed inside its block");
    };
    assert_eq!(
        param.typeclass.as_ref(),
        env.bindings.get_typeclass_for_name("Pointed")
    );
    assert!(!scope.name_in_use("later"));
    assert!(!env.get_bindings("later").unwrap().name_in_use("F"));
}

#[test]
fn bounded_member_expression_round_trips_in_the_proof_scope() {
    use venticorn::expression::Expression;
    let mut env = Environment::new_test();
    env.add("typeclass T: Group {\n inverse: T -> T\n bar: T\n}\ntheorem goal<F: Group> { true }");
    let scope = env.get_bindings("goal").unwrap();
    let project = Project::new_mock();
    let input = "F.bar.inverse";
    let value = scope
        .evaluate_value(&Expression::expect_value(input), None, &project)
        .unwrap();
    let code = scope.value_to_code(&value).unwrap();
    assert_eq!(
        scope
            .evaluate_value(&Expression::expect_value(&code), None, &project)
            .unwrap(),
        value
    );
    assert_eq!(code, "F.bar.inverse");
}

#[test]
fn inherited_only_interfaces_use_their_original_members_without_a_local_binder() {
    let mut env = Environment::new_test();
    env.add("type T: axiom\ntypeclass F: Foo {\n property: F -> Bool\n}\ntypeclass B: Bar {\n other_property: B -> Bool\n}");
    env.bad("typeclass Qux extends Foo, Foo");
    env.bad("typeclass Qux extends Foo, Missing");
    assert!(!env.bindings.name_in_use("Qux"));
    env.add("typeclass Qux extends Foo, Bar\ntypeclass Child extends Qux");
    env.add("define both<X: Child>(x: X) -> Bool { x.property and x.other_property }");
    assert!(env.bindings.has_type_name("T"));
    assert!(!env.bindings.has_type_name("Qux"));
    assert!(env.bindings.get_typeclass_for_name("Qux").is_some());
    assert!(!env.bindings.has_constant_name("Qux.property"));
}

#[test]
fn instance_without_members_still_requires_a_proof_of_its_law() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntypeclass T: Trivial {\n reflexive(x: T) { x = x }\n}\ninstance Nat: Trivial");
    assert_eq!(env.iter_goals().count(), 1);
    let class = env.bindings.get_typeclass_for_name("Trivial").unwrap();
    let node = env.nodes.last().unwrap();
    assert!(!node
        .proof_scope()
        .has_membership(env.module_id, "Nat", class));
    assert!(env
        .bindings
        .proof_scope()
        .has_membership(env.module_id, "Nat", class));
}

#[test]
fn omitted_implementations_fail_before_registering_an_instance() {
    let mut env = Environment::new_test();
    env.add("type Nat: axiom\ntypeclass T: Marked {\n flag: Bool\n}");
    env.bad("instance Nat: Marked");
    let class = env.bindings.get_typeclass_for_name("Marked").unwrap();
    assert!(!env
        .bindings
        .proof_scope()
        .has_membership(env.module_id, "Nat", class));
    env.add("instance Nat: Marked {\n let flag: Bool = true\n}");
}
