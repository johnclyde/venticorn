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
