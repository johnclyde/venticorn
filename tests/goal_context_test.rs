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
    assert_eq!(context.goal_lines, "theorem simple { true }");
    assert!(context.prefix_lines.is_empty());
    assert!(!context.counterfactual.is_empty());
    goal.last_line = u32::MAX;
    assert!(GoalContext::from_project_and_goal(&project, &goal).is_none());
    goal.module_id = venticorn::module::ModuleId(u16::MAX);
    assert!(GoalContext::from_project_and_goal(&project, &goal).is_none());
}
