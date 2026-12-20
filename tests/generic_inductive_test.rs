use venticorn::environment::Environment;
use venticorn::project::Project;
use venticorn::statement::Statement;

#[test]
fn rejected_inductive_declarations_leave_no_types_members_or_laws() {
    let mut env = Environment::new_test();
    let mut project = Project::new_mock();
    for source in [
        "inductive List<T> {\n nil\n cons(T, List<Bool>)\n}",
        "inductive List<T> {\n cons(T, List<T>)\n}",
        "inductive List<T> {\n nil\n cons(Unknown)\n}",
        "inductive List<T, T> {\n nil\n}",
        "inductive List<List> {\n nil\n}",
        "inductive List {\n nil\n nil\n}",
        "inductive List {\n induction\n}",
    ] {
        let statement = Statement::parse_str(source).unwrap();
        assert!(
            env.add_statement(&mut project, &statement).is_err(),
            "{source}"
        );
        for name in ["List", "T", "List.nil", "List.cons", "List.induction"] {
            assert!(!env.bindings.name_in_use(name), "{source} leaked {name}");
        }
        assert!(env.nodes.is_empty());
    }
    env.add("inductive List {\n nil\n}");
    assert!(env.bindings.name_in_use("List.nil"));
}

const LIST: &str = "inductive List<T> {\n nil\n cons(T, List<T>)\n}\n";

#[test]
fn test_env_inductive_parameters() {
    let mut env = Environment::new_test();
    env.add(LIST);
    for name in ["List.nil", "List.cons", "List.induction"] {
        let params = env.bindings.get_params(name);
        assert_eq!(params.len(), 1);
        assert_eq!(params[0].name, "T");
    }
    env.add("let one_true: List<Bool> = List.cons(true, List.nil<Bool>)");
    env.expect_type("one_true", "List<Bool>");
    assert!(!env.bindings.name_in_use("T"));
    env.bad("define foo(x: T) -> Bool { true }");
    env.add("type T: axiom");
    env.add("let empty: List<T> = List.nil<T>");
    env.expect_type("empty", "List<T>");
    env.bindings
        .expect_good_code("List.cons(true, List.nil<Bool>)");
    env.bad("let wrong: List<Bool> = List.cons(false, List.nil<List<Bool>>)");
}

#[test]
fn phantom_constructor_parameters_are_still_checked() {
    let mut env = Environment::new_test();
    env.add("typeclass T: Marked {\n flag: Bool\n}\ninductive Token<T: Marked, U> {\n empty\n}");
    assert_eq!(env.bindings.get_params("Token.empty").len(), 2);
    env.bad("let bad: Token<Bool, Bool> = Token.empty<Bool, Bool>");
    env.add("define token<T: Marked>(x: T) -> Token<T, Bool> { Token.empty<T, Bool> }");
}

#[test]
fn exported_list_laws_have_no_fixed_declaration_types() {
    use venticorn::acorn_type::AcornType;
    let mut env = Environment::new_test();
    env.add(LIST);
    let formals = env.bindings.get_params("List.nil");
    let facts = env.importable_facts();
    // Disjointness, canonical form, injectivity and induction.
    assert_eq!(facts.len(), 4);
    for fact in facts {
        let prop = fact.as_proposition().unwrap();
        assert!(prop.source.importable);
        assert_eq!(prop.params, formals);
        assert!(prop.has_generic());
        assert!(!prop.value.has_arbitrary());
        prop.value.validate().unwrap();
        let fixed = prop
            .try_instantiate(&[("T".into(), AcornType::Bool)], env.bindings.proof_scope())
            .unwrap();
        fixed.value.validate().unwrap();
        assert!(!fixed.has_generic());
        assert!(fixed.as_monomorphic().is_some());
    }
}

#[test]
fn induction_retains_the_declared_bound_in_both_forms() {
    use venticorn::acorn_type::AcornType;
    let mut env = Environment::new_test();
    env.add("typeclass T: Marked {\n flag: Bool\n}\ninductive Chain<T: Marked> {\n end\n link(T, Chain<T>)\n}");
    let params = env.bindings.get_params("Chain.induction");
    assert_eq!(
        params[0].typeclass.as_ref(),
        env.bindings.get_typeclass_for_name("Marked")
    );
    let definition = env.bindings.get_definition("Chain.induction").unwrap();
    assert!(definition.is_generic());
    assert!(!definition.has_arbitrary());
    definition.validate().unwrap();
    let prop = env.nodes.last().unwrap().proposition().unwrap();
    assert_eq!(prop.params, params);
    assert!(prop
        .try_instantiate(&[("T".into(), AcornType::Bool)], env.bindings.proof_scope())
        .is_err());
}

#[test]
fn nullary_match_patterns_use_the_scrutinee_type() {
    let mut env = Environment::new_test();
    env.add("inductive Choice<T> {\n first\n second\n}");
    env.add("define first(c: Choice<Bool>) -> Bool { match c { Choice.first { true } Choice.second { false } } }");
    env.add("inductive Other<T> {\n first\n second\n}");
    env.bad("define wrong(c: Choice<Bool>) -> Bool { match c { Other.first { true } Choice.second { false } } }");
    env.bad("define duplicate(c: Choice<Bool>) -> Bool { match c { Choice.first { true } Choice.first { false } } }");
}

#[test]
fn inferred_constants_honor_the_complete_expected_type() {
    let mut env = Environment::new_test();
    env.add(LIST);
    env.add("let single: List<Bool> = List.cons(true, List.nil<Bool>)");
    env.add("let cons: (Bool, List<Bool>) -> List<Bool> = List.cons");
    env.expect_type("cons", "(Bool, List<Bool>) -> List<Bool>");
    env.bad("let bad: (Bool, List<Bool>) -> List<List<Bool>> = List.cons");
    env.bad("theorem ambiguous { List.nil = List.nil }");
}

#[test]
fn same_named_families_cannot_share_match_coverage_across_modules() {
    let mut project = Project::new_mock();
    let family = "inductive Choice<T> {\n first\n second\n}";
    project.mock("/mock/left.ac", family);
    project.mock("/mock/right.ac", family);
    project.mock("/mock/main.ac", "import left\nimport right\nlet sample: left.Choice<Bool> = axiom\ndefine first(c: left.Choice<Bool>) -> Bool { match c { left.Choice.first { true } left.Choice.second { false } } }");
    let main = project.expect_ok("main");
    let scope = &project.get_env_by_id(main).unwrap().bindings;
    let ty = scope.get_type_for_constant_name("sample").unwrap();
    let valid = venticorn::expression::Expression::expect_value("left.Choice.first");
    assert!(scope.evaluate_pattern(&project, &ty, &valid).is_ok());
    let wrong = venticorn::expression::Expression::expect_value("right.Choice.first");
    assert!(scope.evaluate_pattern(&project, &ty, &wrong).is_err());
}

const ANY: &str = r#"
define any(bs: List<Bool>) -> Bool {
    match bs {
        List.nil { false }
        List.cons(b, tail) { b or any(tail) }
    }
}
"#;

#[test]
fn test_env_match_on_implicit_parametrized_inductive() {
    let mut env = Environment::new_test();
    env.add(LIST);
    env.add(ANY);
    env.get_definition("any").unwrap().validate().unwrap();
    env.expect_type("any", "List<Bool> -> Bool");
    env.bad("define loop(bs: List<Bool>) -> Bool { match bs { List.nil { false } List.cons(b, tail) { loop(bs) } } }");
    env.bad("define shadow(bs: List<Bool>) -> Bool { match bs { List.nil { false } List.cons(b, bs) { b } } }");
    env.bad("define missing(bs: List<Bool>) -> Bool { match bs { List.cons(b, tail) { b } } }");
}

#[test]
fn test_env_match_on_explicit_parametrized_inductive() {
    let mut env = Environment::new_test();
    env.add(LIST);
    let explicit = ANY
        .replace("List.nil", "List.nil<Bool>")
        .replace("List.cons", "List.cons<Bool>");
    env.add(&explicit);
    let mut inferred = Environment::new_test();
    inferred.add(LIST);
    inferred.add(ANY);
    assert_eq!(
        env.get_definition("any").unwrap(),
        inferred.get_definition("any").unwrap()
    );
    for member in ["nil", "cons"] {
        let mismatch = explicit.replace(
            &format!("List.{member}<Bool>"),
            &format!("List.{member}<List<Bool>>"),
        );
        let mut bad = Environment::new_test();
        bad.add(LIST);
        let statement = Statement::parse_str(&mismatch).unwrap();
        assert!(bad
            .add_statement(&mut Project::new_mock(), &statement)
            .is_err());
        assert!(!bad.bindings.name_in_use("any"));
    }
}

#[test]
fn test_proving_with_parametrized_inductive() {
    use venticorn::prover::Outcome;
    for (claim, valid) in [
        ("exists(bs: List<Bool>) { any(bs) }", true),
        ("any(List.nil<Bool>)", false),
    ] {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            &format!("{LIST}{ANY}\ntheorem goal {{ {claim} }}"),
        );
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        assert_eq!(env.iter_goals().count(), 1);
        let goal = env.get_node_by_name("goal");
        let mut prover = project.prover_for_node(&goal, false);
        prover.set_goal(&goal.goal_context().unwrap());
        let mut ordinary = prover.clone();
        let outcome = prover.quick_verification_search();
        if valid {
            assert_eq!(outcome, Outcome::Success);
            assert_eq!(ordinary.quick_search(), Outcome::Success);
            assert!(ordinary.get_proof().is_some());
        } else {
            assert!(
                matches!(outcome, Outcome::Exhausted | Outcome::Constrained),
                "{outcome:?}"
            );
            assert!(prover.get_proof().is_none());
        }
    }
}

#[test]
fn test_env_infer_type_of_let_constant() {
    let mut env = Environment::new_test();
    env.add(LIST);
    env.add("let empty: List<Bool> = List.nil");
    env.add("let explicit: List<Bool> = List.nil<Bool>");
    assert_eq!(
        env.get_definition("empty").unwrap(),
        env.get_definition("explicit").unwrap()
    );
    env.add("let nested: List<List<Bool>> = List.nil");
    assert_ne!(
        env.get_definition("empty").unwrap(),
        env.get_definition("nested").unwrap()
    );
    env.bad("let wrong: List<Bool> = List.nil<List<Bool>>");
}

const CONTAINS: &str = r#"
class List<T> {
    define contains(self, item: T) -> Bool {
        match self {
            List.nil { false }
            List.cons(head, tail) {
                if head = item { true } else { tail.contains(item) }
            }
        }
    }
}
"#;

#[test]
fn recursive_list_method_generalizes_the_head_and_tail_of_each_match() {
    let mut env = Environment::new_test();
    env.add(LIST);
    env.add(CONTAINS);
    let method = env.get_definition("List.contains").unwrap();
    assert!(method.is_generic());
    assert!(!method.has_arbitrary());
    let mut calls = Vec::new();
    method.find_constants(
        &|c| c.name.module_id == env.module_id && c.name.local_name.to_string() == "List.contains",
        &mut calls,
    );
    assert_eq!(calls.len(), 1);
    let params = env.bindings.get_params("List.contains");
    assert_eq!(
        calls[0].params,
        [venticorn::acorn_type::AcornType::Variable(
            params[0].clone()
        )]
    );
    env.add("let bits: List<Bool> = List.cons(true, List.nil<Bool>)");
    env.add("let rows: List<List<Bool>> = List.cons(bits, List.nil<List<Bool>>)");
    env.add("let found_bit: Bool = bits.contains(true)");
    env.add("let found_row: Bool = rows.contains(bits)");
    env.bad("let wrong: Bool = rows.contains(true)");

    let mut bad = Environment::new_test();
    bad.add(LIST);
    let looping = CONTAINS.replace("tail.contains(item)", "self.contains(item)");
    let statement = Statement::parse_str(&looping).unwrap();
    let err = bad
        .add_statement(&mut Project::new_mock(), &statement)
        .unwrap_err();
    assert!(err.to_string().contains("termination checker"), "{err}");
}

#[test]
fn recursive_membership_distinguishes_a_singleton_from_the_empty_list() {
    use venticorn::prover::Outcome;
    for (list, present) in [
        ("List.cons(true, List.nil<Bool>)", true),
        ("List.nil<Bool>", false),
    ] {
        let mut project = Project::new_mock();
        project.mock(
            "/mock/main.ac",
            &format!("{LIST}{CONTAINS}theorem goal {{ {list}.contains(true) }}"),
        );
        let module = project.expect_ok("main");
        let env = project.get_env_by_id(module).unwrap();
        let goal = env.get_node_by_name("goal");
        let mut prover = project.prover_for_node(&goal, false);
        prover.set_goal(&goal.goal_context().unwrap());
        let result = prover.quick_verification_search();
        if present {
            assert_eq!(result, Outcome::Success);
            assert!(prover.get_proof().is_some());
        } else {
            assert!(
                matches!(result, Outcome::Exhausted | Outcome::Constrained),
                "{result:?}"
            );
            assert!(prover.get_proof().is_none());
        }
    }
}

#[test]
fn membership_in_the_tail_implies_membership_in_the_whole_list() {
    let mut project = Project::new_mock();
    let claim = r#"
        theorem tail_contains_imp_contains<T>(head: T, tail: List<T>, item: T) {
            tail.contains(item) implies List.cons(head, tail).contains(item)
        }
    "#;
    project.mock("/mock/main.ac", &format!("{LIST}{CONTAINS}{claim}"));
    let module = project.expect_ok("main");
    assert_eq!(
        project.get_env_by_id(module).unwrap().iter_goals().count(),
        1
    );
    let report = project.sync_build_report();
    assert_eq!(
        report.status,
        venticorn::builder::BuildStatus::Good,
        "{:?}",
        report.events
    );
}

#[test]
fn quantified_list_constraints_keep_their_generic_field_and_witness_scopes() {
    let mut env = Environment::new_test();
    env.add(LIST);
    env.add(CONTAINS);
    env.add(
        r#"
        structure Finset<T> {
            contains: T -> Bool
        } constraint {
            exists(superset: List<T>) {
                forall(x: T) {
                    contains(x) implies superset.contains(x)
                }
            }
        }
    "#,
    );
    let equation = env
        .nodes
        .iter()
        .find(|node| node.source_name().as_deref() == Some("Finset.constraint"))
        .unwrap()
        .proposition()
        .unwrap();
    equation.value.validate().unwrap();
    assert_eq!(equation.params, env.bindings.get_params("Finset.new"));
    assert!(!equation.value.has_arbitrary());
    assert_eq!(env.iter_goals().count(), 1);
    let goal = env.iter_goals().next().unwrap().goal_context().unwrap();
    goal.goal.value().validate().unwrap();
    assert!(!goal.goal.has_generic());
}

#[test]
fn a_function_valued_class_constant_builds_a_singleton() {
    let mut project = Project::new_mock();
    let member = r#"
        class List<T> {
            let singleton: T -> List<T> = function(x: T) {
                List.cons(x, List.nil<T>)
            }
        }
        theorem goal<T>(x: T) {
            List<T>.singleton(x) = List.cons(x, List.nil<T>)
        }
    "#;
    project.mock("/mock/main.ac", &format!("{LIST}{member}"));
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let value = env.get_definition("List.singleton").unwrap();
    assert!(value.is_generic() && !value.has_arbitrary());
    assert_eq!(env.iter_goals().count(), 1);
    let result = project.sync_build_report();
    assert_eq!(
        result.status,
        venticorn::builder::BuildStatus::Good,
        "{:?}",
        result.events
    );
    assert_eq!(result.num_success, 1);
}

#[test]
fn match_arms_can_return_conditionals_with_non_boolean_results() {
    let remove = r#"
        class List<T> {
            define remove_all(self, item: T) -> List<T> {
                match self {
                    List.nil { List.nil<T> }
                    List.cons(head, tail) {
                        if head = item {
                            tail.remove_all(item)
                        } else {
                            List.cons(head, tail.remove_all(item))
                        }
                    }
                }
            }
        }
        theorem nil_remove_all<T>(item: T) {
            List.nil<T>.remove_all(item) = List.nil<T>
        }
        theorem remove_repeated<T>(item: T) {
            List.cons(item, List.cons(item, List.nil<T>)).remove_all(item) = List.nil<T>
        }
    "#;
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", &format!("{LIST}{remove}"));
    let report = project.sync_build_report();
    assert_eq!(
        report.status,
        venticorn::builder::BuildStatus::Good,
        "{:?}",
        report.events
    );
    assert_eq!(report.num_success, 2);
}
