use super::*;

#[test]
fn a_foreign_ordinary_definition_cannot_capture_a_local_spelling() {
    let env = Environment::new_test();
    let owned = GlobalName::unqualified(env.module_id, "flag".into());
    let other = GlobalName::unqualified(ModuleId(env.module_id.get() + 1), "flag".into());
    assert!(env.declaration_identity(other.into()).is_err());
    assert_eq!(
        env.declaration_identity(owned.into()),
        Ok(LocalName::unqualified("flag"))
    );
}

#[test]
fn foreign_instance_descriptors_fail_before_let_or_define_publication() {
    for source in [
        "let flag: Bool = true",
        "define flag(self) -> Bool { true }",
    ] {
        let mut env = Environment::new_test();
        env.add("typeclass T: Marked {\n flag: Bool\n}\ninductive State {\n only\n}");
        let project = Project::new_mock();
        let statement = Statement::parse_str(source).unwrap();
        let nodes = env.nodes.len();
        let line = env.last_line();
        let ranges = env.bindings.definition_ranges.clone();
        let scope = env.bindings.proof_scope().clone();
        let class = Typeclass {
            module_id: env.module_id,
            name: "Marked".into(),
        };
        let descriptor = DefinedName::instance(
            &class,
            "flag",
            Datatype::new(ModuleId(env.module_id.get() + 1), "State".into()),
        );
        let target = env.bindings.get_type_for_name("State").unwrap().clone();
        let error = match &statement.statement {
            StatementInfo::Let(ls) => env
                .add_let_statement(&project, descriptor, &[], ls, statement.range())
                .unwrap_err(),
            StatementInfo::Define(ds) => env
                .add_define_statement(
                    &project,
                    descriptor,
                    Some(&target),
                    &[],
                    ds,
                    statement.range(),
                )
                .unwrap_err(),
            _ => unreachable!(),
        };
        assert_eq!(
            error.message(),
            "instance declaration target belongs to a different module"
        );
        assert_eq!(env.nodes.len(), nodes);
        assert_eq!(env.last_line(), line);
        assert_eq!(env.bindings.definition_ranges, ranges);
        assert_eq!(env.bindings.proof_scope(), &scope);
        assert!(!env.bindings.name_in_use("State.Marked.flag"));
        env.add("instance State: Marked {\n let flag: Bool = true\n}");
        assert!(env
            .bindings
            .get_constant_value("State.Marked.flag")
            .is_some());
    }
}
