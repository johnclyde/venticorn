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
