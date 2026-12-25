use venticorn::{goal_context::GoalContext, module::ModuleRef, project::Project};

#[test]
fn context_uses_loaded_bounds_and_rejects_stale_lines() {
    let mut project = Project::new_mock();
    let source = "theorem simple { true }\r\ntheorem outer {\r\n true\r\n} by {\r\n true\r\n}\r\n";
    project.mock("/mock/main.ac", source);
    project.expect_ok("main");
    let env = project
        .get_env_by_ref(&ModuleRef::Name("main".into()))
        .unwrap();
    let mut goals = env.iter_goals();
    let mut goal = goals.next().unwrap().goal_context().unwrap().clone();
    let context = GoalContext::from_project_and_goal(&project, &goal).unwrap();
    assert_eq!(context.goal_lines, ["theorem simple { true }"]);
    assert!(context.theorem_prefix_lines.is_none());
    let next = goals.next().unwrap();
    let inner =
        GoalContext::from_project_and_goal(&project, &next.goal_context().unwrap()).unwrap();
    assert_eq!(
        inner.theorem_prefix_lines.unwrap(),
        ["theorem outer {", " true", "} by {"]
    );
    assert_eq!(inner.goal_lines, [" true"]);
    let next = goals.next().unwrap();
    let outer =
        GoalContext::from_project_and_goal(&project, &next.goal_context().unwrap()).unwrap();
    assert!(outer.theorem_prefix_lines.is_none());
    assert!(context.hypothesis.is_none());
    assert!(!context.counterfactual.is_empty());
    goal.last_line = u32::MAX;
    assert!(GoalContext::from_project_and_goal(&project, &goal).is_none());
    goal.module_id = venticorn::module::ModuleId(u16::MAX);
    assert!(GoalContext::from_project_and_goal(&project, &goal).is_none());
}

#[test]
fn flat_records_preserve_indentation_and_optional_sections() {
    use venticorn::certificate::Certificate;
    let context = GoalContext {
        theorem_prefix_lines: Some(vec!["theorem result {".into()]),
        goal_lines: vec!["  p implies q".into()],
        hypothesis: Some("p".into()),
        counterfactual: "not q".into(),
    };
    let mut out = Vec::new();
    context.write_to(&mut out).unwrap();
    Certificate::placeholder("pending".into())
        .write_proof_to(&mut out)
        .unwrap();
    assert_eq!(
        out,
        b"@T\ntheorem result {\n@G\n  p implies q\n@H\np\n@C\nnot q\n"
    );
    out.clear();
    Certificate::new("empty".into(), Some(vec![]))
        .write_proof_to(&mut out)
        .unwrap();
    assert_eq!(out, b"@P\n");
    assert!(context.write_to(&mut [0u8; 2][..]).is_err());
}

#[test]
fn generation_rejects_a_cursor_from_a_different_loaded_project() {
    use venticorn::goal_context::GenerationGoal;
    let mut a = Project::new_mock();
    let mut b = Project::new_mock();
    for p in [&mut a, &mut b] {
        p.mock("/mock/main.ac", "theorem ok { true }");
        p.expect_ok("main");
    }
    let env = a.get_env_by_ref(&ModuleRef::Name("main".into())).unwrap();
    let node = env.get_node_by_name("ok");
    let g = GenerationGoal::new(&a, &node).unwrap();
    assert_eq!(g.name(), "ok");
    assert!(g.prompt().unwrap().ends_with("@P\n"));
    assert!(GenerationGoal::new(&b, &node).is_err());
}
