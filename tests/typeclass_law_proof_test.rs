use venticorn::builder::BuildStatus;
use venticorn::persistent_cache::CachePolicy;
use venticorn::project::Project;
use venticorn::prover::Outcome;

#[test]
fn bounded_class_laws_prove_a_member_without_a_body() {
    let text = r#"
            typeclass F: FooTrue {
                foo: F -> Bool
                bar: F -> Bool

                foo_true(a: F) {
                    a.foo
                }

                foo_imp_bar(a: F) {
                    a.foo implies a.bar
                }
            }
            
            theorem bar_true<F: FooTrue>(a: F) {
                a.bar
            }
        "#;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert_eq!(env.iter_goals().count(), 1);
    for node in env.iter_goals() {
        let mut ordinary = project.prover_for_node(&node, false);
        ordinary.set_goal(&node.goal_context().unwrap());
        let mut shallow = ordinary.clone();
        assert_eq!(shallow.quick_shallow_search(), Outcome::Success);
        assert_eq!(ordinary.quick_search(), Outcome::Success);
        assert!(ordinary.get_proof().is_some());
    }
    project.set_cache_policy(CachePolicy::Disabled);
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Good);
    assert_eq!(
        (report.goals_done, report.num_success, report.num_cached),
        (1, 1, 0)
    );
}

#[test]
fn bounded_class_laws_prove_a_member_with_an_explicit_premise() {
    let text = r#"
            typeclass F: FooTrue {
                foo: F -> Bool
                bar: F -> Bool

                foo_true(a: F) {
                    a.foo
                }

                foo_imp_bar(a: F) {
                    a.foo implies a.bar
                }
            }

            theorem bar_true<F: FooTrue>(a: F) {
                a.bar
            } by {
                a.foo
            }
        "#;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert_eq!(env.iter_goals().count(), 2);
    for node in env.iter_goals() {
        let mut ordinary = project.prover_for_node(&node, false);
        ordinary.set_goal(&node.goal_context().unwrap());
        let mut shallow = ordinary.clone();
        assert_eq!(shallow.quick_shallow_search(), Outcome::Success);
        assert_eq!(ordinary.quick_search(), Outcome::Success);
        assert!(ordinary.get_proof().is_some());
    }
    project.set_cache_policy(CachePolicy::Disabled);
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Good);
    assert_eq!(
        (report.goals_done, report.num_success, report.num_cached),
        (2, 2, 0)
    );
}

#[test]
fn bounded_class_laws_prove_a_member_with_a_renamed_formal() {
    let text = r#"
            typeclass F: FooTrue {
                foo: F -> Bool
                bar: F -> Bool

                foo_true(a: F) {
                    a.foo
                }

                foo_imp_bar(a: F) {
                    a.foo implies a.bar
                }
            }

            theorem bar_true<G: FooTrue>(a: G) {
                a.bar
            }
        "#;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert_eq!(env.iter_goals().count(), 1);
    for node in env.iter_goals() {
        let mut ordinary = project.prover_for_node(&node, false);
        ordinary.set_goal(&node.goal_context().unwrap());
        let mut shallow = ordinary.clone();
        assert_eq!(shallow.quick_shallow_search(), Outcome::Success);
        assert_eq!(ordinary.quick_search(), Outcome::Success);
        assert!(ordinary.get_proof().is_some());
    }
    project.set_cache_policy(CachePolicy::Disabled);
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Good);
    assert_eq!(
        (report.goals_done, report.num_success, report.num_cached),
        (1, 1, 0)
    );
}

#[test]
fn a_reexported_instance_supplies_the_law_only_in_its_import_scope() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/base.ac",
        "inductive Item {\n item\n}\n\
        let predicate<T>: T -> Bool = axiom\n\
        typeclass S: Marked {\n marked(x: S) { predicate(x) }\n}",
    );
    p.mock(
        "/mock/relation.ac",
        "from base import Item, Marked\ninstance Item: Marked {}",
    );
    p.mock(
        "/mock/main.ac",
        "from base import predicate\nfrom relation import Item\n\
        theorem goal { predicate(Item.item) }",
    );
    p.mock(
        "/mock/other.ac",
        "from base import predicate, Item\n\
        theorem goal { predicate(Item.item) }",
    );
    // Check each goal in isolation. The consumer may use the imported law,
    // but a full build must also discharge the independent instance obligation.
    for (name, expected) in [
        ("relation", Outcome::Exhausted),
        ("main", Outcome::Success),
        ("other", Outcome::Exhausted),
    ] {
        let id = p.expect_ok(name);
        let env = p.get_env_by_id(id).unwrap();
        assert_eq!(env.iter_goals().count(), 1);
        p.for_each_prover_slow(env, &mut |mut prover, _| {
            assert_eq!(prover.quick_verification_search(), expected);
            true
        });
    }
    assert!(!p.sync_build_report().status.is_good());
}
