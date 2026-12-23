use venticorn::builder::BuildStatus;
use venticorn::environment::Environment;
use venticorn::goal::Goal;
use venticorn::module::ModuleId;
use venticorn::project::Project;
use venticorn::prover::Outcome;
use venticorn::statement::Statement;

#[test]
fn claimless_block_keeps_its_unsolved_child_out_of_the_cache() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let b: Bool = true\nproblem {\n true\n true != true\n}\n",
    );
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    let node = env.nodes.last().unwrap();
    assert_eq!(node.to_string(), "block without an exported fact");
    assert!(node.proposition().is_none());
    assert!(node.get_fact().is_none());
    assert!(!node.has_goal());
    assert!(node.block().unwrap().goal.is_none());
    let goals = env.iter_goals().collect::<Vec<_>>();
    assert_eq!(goals.len(), 2);
    assert!(goals
        .iter()
        .all(|n| matches!(n.goal_context().unwrap().goal, Goal::Prove(_))));
    let mut slow = vec![];
    project.for_each_prover_slow(env, &mut |mut prover, goal| {
        slow.push((
            (goal.first_line, goal.last_line),
            prover.verification_search(),
        ));
        true
    });
    let mut fast = vec![];
    project.for_each_prover_fast(env, &mut |mut prover, goal| {
        fast.push((
            (goal.first_line, goal.last_line),
            prover.verification_search(),
        ));
        true
    });
    assert_eq!(slow.len(), 2);
    assert_eq!(slow, fast);
    assert_eq!(
        slow.iter()
            .map(|(_, outcome)| outcome.clone())
            .collect::<Vec<_>>(),
        vec![Outcome::Success, Outcome::Exhausted]
    );
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Warning);
    assert_eq!(
        (report.goals_done, report.num_success, report.num_cached),
        (2, 1, 0)
    );
    assert_eq!(project.cached_build().num_modules(), 0);
}

#[test]
fn a_named_equality_exports_its_fact_and_checks_its_proof_goal() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "let b: Bool = true\ntheorem equal { b = true } by {}\n",
    );
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    let node = env.nodes.last().unwrap();
    assert!(node.proposition().is_some());
    assert!(node.get_fact().is_some());
    assert!(node.has_goal());
    assert!(node.block().unwrap().goal.is_some());
    let goals = env.iter_goals().collect::<Vec<_>>();
    assert_eq!(goals.len(), 1);
    assert!(matches!(
        goals[0].goal_context().unwrap().goal,
        Goal::Prove(_)
    ));
    for shallow in [false, true] {
        let mut outcomes = vec![];
        project.for_each_prover_slow(env, &mut |mut prover, _| {
            let outcome = if shallow {
                prover.quick_verification_search()
            } else {
                prover.verification_search()
            };
            assert_eq!(outcome, Outcome::Success);
            assert!(prover.get_proof().is_some());
            outcomes.push(outcome);
            true
        });
        assert_eq!(outcomes, vec![Outcome::Success]);
    }
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Good);
    assert_eq!(
        (report.goals_done, report.num_success, report.num_cached),
        (1, 1, 0)
    );
    assert_eq!(project.cached_build().num_modules(), 1);
    let module = venticorn::module::ModuleRef::Name("main".into());
    let cache = project.cached_build();
    assert!(cache
        .get(&module)
        .unwrap()
        .theorem_premises()
        .contains_key("equal"));
}

#[test]
fn claimless_problem_retains_its_false_child_and_cannot_complete_a_module_cache() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "problem {\n true\n true != true\n}\ntheorem tail { true }\n",
    );
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    let problem = &env.nodes[0];
    assert!(problem.proposition().is_none());
    assert!(problem.get_fact().is_none());
    assert!(!problem.has_goal());
    assert_eq!(
        problem
            .block()
            .unwrap()
            .env
            .nodes
            .iter()
            .filter(|node| node.has_goal())
            .count(),
        2
    );
    assert_eq!(env.iter_goals().count(), 3);
    for shallow in [false, true] {
        let mut outcomes = vec![];
        project.for_each_prover_slow(env, &mut |mut prover, _| {
            outcomes.push(if shallow {
                prover.quick_verification_search()
            } else {
                prover.verification_search()
            });
            true
        });
        assert_eq!(outcomes.len(), 3);
        assert_eq!(outcomes[0], Outcome::Success);
        assert_eq!(outcomes[1], Outcome::Exhausted);
        assert_eq!(outcomes[2], Outcome::Success);
    }
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Warning);
    assert_eq!(
        (report.goals_done, report.num_success, report.num_cached),
        (3, 2, 0)
    );
    assert_eq!(project.cached_build().num_modules(), 0);
}

#[test]
fn a_trailing_claimless_block_cannot_export_an_earlier_claim() {
    let mut env = Environment::new(ModuleId(2));
    let statement = Statement::parse_str("forall(x: Bool) {\n true\n problem { true }\n}").unwrap();
    let error = env
        .add_statement(&mut Project::new_mock(), &statement)
        .unwrap_err();
    assert_eq!(error.message(), "expected a claim in this block");
}

#[test]
fn todo_contents_are_checked_but_never_authorize_a_proof() {
    let mut env = Environment::test();
    env.bad("todo {\n theorem bad { missing }\n}");
    env.bad("todo {\n let wrong: Bool = Bool\n}");
    env.add("todo {\n theorem later { false }\n}");
    env.bad("let assumed = later");
    assert!(env.nodes[0].get_fact().is_none());
    assert_eq!(env.iter_goals().count(), 0);
    assert!(env.path_for_line(1).is_err());
    for source in [
        "todo {\n axiom hidden { false }\n}\ntheorem goal { false }",
        "theorem goal { false } by {\n todo {\n false\n }\n}",
    ] {
        let mut project = Project::new_mock();
        project.mock("/mock/main.ac", source);
        project.expect_ok("main");
        let report = project.sync_build_report();
        assert_eq!(report.status, BuildStatus::Warning);
        assert_eq!((report.goals_total, report.num_success), (1, 0));
    }
}

#[test]
fn both_traversals_skip_nested_todos_and_keep_surrounding_goals() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "theorem before { true }
todo {
    problem { false }
    todo { false }
}
theorem after { true } by {
    todo { false }
}",
    );
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let required: Vec<_> = (0..env.nodes.len())
        .map(|i| venticorn::block::NodeCursor::new(env, i).requires_verification())
        .collect();
    assert_eq!(required, [true, false, true]);
    let goals: Vec<_> = env.iter_goals().collect();
    assert_eq!(goals.len(), 2, "{goals:?}");
    let mut fast = 0;
    let mut slow = 0;
    project.for_each_prover_fast(env, &mut |_, _| {
        fast += 1;
        true
    });
    project.for_each_prover_slow(env, &mut |_, _| {
        slow += 1;
        true
    });
    assert_eq!((fast, slow), (2, 2));
    let report = project.sync_build_report();
    assert_eq!(report.status, BuildStatus::Good);
    assert_eq!((report.goals_total, report.num_success), (2, 2));
}
