use venticorn::expression::Expression;
use venticorn::module::ModuleId;
use venticorn::project::Project;

const BASE: &str = "inductive Item {\n item\n}\nclass Item {\n let flag: Bool = true\n define same(self) -> Item { self }\n}";

fn roundtrip(project: &mut Project, module: &str, source: &str) {
    let id = project.expect_ok(module);
    let bindings = &project.get_env_by_id(id).unwrap().bindings;
    let eval = |s: &str| {
        bindings
            .evaluate_value(&Expression::expect_value(s), None, project)
            .unwrap()
    };
    let original = eval(source);
    original.validate().unwrap();
    let code = bindings.value_to_code(&original).unwrap();
    assert_eq!(eval(&code), original, "{source} rendered as {code}");
}

#[test]
fn indirect_imports_keep_both_kinds_of_original_member() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock("/mock/bridge.ac", "from base import Item");
    p.mock(
        "/mock/main.ac",
        "from bridge import Item\nlet yes: Bool = Item.flag\nlet it: Item = Item.item.same",
    );
    p.mock("/mock/qualified.ac", "import bridge\nlet yes: Bool = bridge.Item.flag\nlet it: bridge.Item = bridge.Item.item.same");
    p.expect_ok("qualified");
    roundtrip(&mut p, "main", "Item.flag");
    roundtrip(&mut p, "main", "Item.item.same");
}

const EXTENDED: &str = "from base import Item\nclass Item {\n let extra: Bool = true\n define again(self) -> Item { self.same }\n}";

#[test]
fn a_reexport_exposes_original_and_extended_members() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock("/mock/extended.ac", EXTENDED);
    p.mock("/mock/main.ac", "from extended import Item\nlet a: Bool = Item.flag\nlet b: Bool = Item.extra\nlet it: Item = Item.item.again");
    p.expect_ok("extended");
    for expr in ["Item.flag", "Item.extra", "Item.item.again", "Item.again"] {
        roundtrip(&mut p, "main", expr);
    }
}

#[test]
fn conflicts_with_native_and_extended_members_rollback_whole_class_blocks() {
    use venticorn::environment::Environment;
    use venticorn::statement::Statement;
    for member in [
        "let flag: Bool = false",
        "define same(self) -> Item { self }",
        "let extra: Bool = false",
        "define again(self) -> Item { self }",
    ] {
        let mut p = Project::new_mock();
        p.mock("/mock/base.ac", BASE);
        p.mock("/mock/extended.ac", EXTENDED);
        let mut env = Environment::new(ModuleId(90));
        let mut admit =
            |text: &str| env.add_statement(&mut p, &Statement::parse_str(text).unwrap());
        admit("from extended import Item").unwrap();
        let error = admit(&format!(
            "class Item {{\n let fresh: Bool = true\n {member}\n}}"
        ))
        .unwrap_err();
        assert!(error.message().contains("already defined"), "{error}");
        admit("class Item {\n let fresh: Bool = false\n}").unwrap();
    }
}

#[test]
fn importing_a_shared_extension_twice_keeps_one_owner_and_no_spelling_leaks() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock("/mock/other.ac", BASE);
    p.mock("/mock/extended.ac", EXTENDED);
    p.mock("/mock/left.ac", "import extended");
    p.mock("/mock/right.ac", "import extended");
    p.mock("/mock/main.ac", "from base import Item\nimport other\nimport left\nimport right\nlet it: Item = Item.item.again");
    roundtrip(&mut p, "main", "Item.again");
    let id = p.expect_ok("main");
    let b = &p.get_env_by_id(id).unwrap().bindings;
    assert!(b
        .evaluate_value(&Expression::expect_value("other.Item.item.again"), None, &p)
        .is_err());
}

#[test]
fn completions_observe_the_import_line_and_the_receiver_type() {
    let mut project = Project::new_mock();
    project.mock("/mock/base.ac", BASE);
    project.mock("/mock/extended.ac", EXTENDED);
    project.mock(
        "/mock/main.ac",
        "from base import Item\nlet it: Item = Item.item\nimport extended",
    );
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    let labels = |line, prefix| {
        env.get_completions(&project, line, prefix)
            .unwrap()
            .into_iter()
            .map(|entry| entry.label)
            .collect::<Vec<_>>()
    };
    assert_eq!(labels(1, "it."), ["same"]);
    assert_eq!(labels(2, "it."), ["again", "same"]);
    assert_eq!(labels(2, "Item.e"), ["extra"]);
    assert!(labels(1, "Item.e").is_empty());
}

#[test]
fn diamond_conflicts_report_the_member_and_leave_no_partial_import() {
    use venticorn::environment::Environment;
    use venticorn::statement::Statement;
    for (first, second) in [("left", "right"), ("right", "left")] {
        let mut p = Project::new_mock();
        p.mock("/mock/base.ac", BASE);
        p.mock(
            "/mock/left.ac",
            "from base import Item\nclass Item {\n let shared: Bool = true\n}",
        );
        p.mock("/mock/right.ac", "from base import Item\nclass Item {\n let another: Bool = true\n let shared: Bool = false\n}");
        p.expect_ok(first);
        p.expect_ok(second);
        let mut env = Environment::new(ModuleId(90));
        env.add_statement(
            &mut p,
            &Statement::parse_str(&format!("from {first} import Item")).unwrap(),
        )
        .unwrap();
        let eval = |env: &Environment, p: &Project, input: &str| {
            env.bindings
                .evaluate_value(&Expression::expect_value(input), None, p)
        };
        let before = eval(&env, &p, "Item.shared").unwrap();
        let error = env
            .add_statement(
                &mut p,
                &Statement::parse_str(&format!("import {second}")).unwrap(),
            )
            .unwrap_err();
        assert!(error.message().contains("Item.shared"), "{error}");
        assert!(!env.bindings.is_module(second));
        assert_eq!(eval(&env, &p, "Item.shared").unwrap(), before);
        assert_eq!(eval(&env, &p, "Item.another").is_ok(), first == "right");
    }
}

const POINTED: &str = "typeclass P: Pointed {\n origin: P\n}";
const RELATION: &str = "from base import Item\nfrom pointed import Pointed\ninstance Item: Pointed {\n let origin: Item = Item.item\n}";

#[test]
fn a_third_module_can_provide_the_implementation_for_a_generic_call() {
    use venticorn::prover::Outcome;
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock("/mock/pointed.ac", POINTED);
    p.mock("/mock/relation.ac", RELATION);
    let client = "from base import Item\nfrom pointed import Pointed\n\
         define point<P: Pointed>(p: P) -> P { P.origin }\n\
         let result: Item = point(Item.item)";
    p.mock(
        "/mock/main.ac",
        &format!("import relation\n{client}\ntheorem correct {{ point(Item.item) = Item.item }}"),
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(env.iter_goals().count(), 1);
    let mut proved = false;
    p.for_each_prover_slow(env, &mut |mut prover, _| {
        assert_eq!(prover.quick_verification_search(), Outcome::Success);
        proved = true;
        true
    });
    assert!(proved);
    p.mock("/mock/unrelated.ac", client);
    let other = p.load_module_by_name("unrelated").unwrap();
    assert!(p.errors().iter().any(|(id, _)| *id == other));
}

#[test]
fn remote_instance_names_replay_through_a_bridge_without_importing_the_owner() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock(
        "/mock/laws.ac",
        "typeclass F: Flagged {\n flag: Bool\n enabled { F.flag }\n}",
    );
    let declaration = "from base import Item\nfrom laws import Flagged\ninstance Item: Flagged {\n let flag: Bool = true\n}";
    p.mock("/mock/relation.ac", declaration);
    p.mock("/mock/bridge.ac", "from relation import Item");
    p.mock(
        "/mock/main.ac",
        "from bridge import Item\nlet ok: Bool = Item.Flagged.flag",
    );
    roundtrip(&mut p, "main", "Item.Flagged.flag");
    let relation = p.expect_ok("relation");
    let env = p.get_env_by_id(relation).unwrap();
    assert_eq!(env.iter_goals().count(), 1);
    p.for_each_prover_slow(env, &mut |mut prover, _| {
        assert_eq!(
            prover.quick_verification_search(),
            venticorn::prover::Outcome::Success
        );
        true
    });
    p.mock(
        "/mock/circular.ac",
        &format!("{declaration} by {{\n Flagged.enabled<Item>\n}}"),
    );
    let id = p.load_module_by_name("circular").unwrap();
    assert!(
        p.errors()
            .iter()
            .any(|(module, error)| *module == id && error.message().contains("class bound")),
        "{:?}",
        p.errors()
    );
}

#[test]
fn conflicting_instance_diamonds_rollback_without_losing_the_first_member() {
    use venticorn::environment::Environment;
    use venticorn::statement::Statement;
    for (first, second) in [("left", "right"), ("right", "left")] {
        let mut p = Project::new_mock();
        p.mock("/mock/base.ac", "inductive Item {\n red\n blue\n}");
        p.mock("/mock/pointed.ac", POINTED);
        p.mock("/mock/left.ac", &RELATION.replace("Item.item", "Item.red"));
        p.mock(
            "/mock/right.ac",
            &RELATION.replace("Item.item", "Item.blue"),
        );
        p.expect_ok(first);
        p.expect_ok(second);
        let mut env = Environment::new(ModuleId(90));
        let read_member = |env: &Environment, p: &Project| {
            env.bindings
                .evaluate_value(&Expression::expect_value("Item.Pointed.origin"), None, p)
                .unwrap()
        };
        env.add_statement(
            &mut p,
            &Statement::parse_str(&format!("from {first} import Item, Pointed")).unwrap(),
        )
        .unwrap();
        let before = read_member(&env, &p);
        let scope = env.bindings.proof_scope().clone();
        let error = env
            .add_statement(
                &mut p,
                &Statement::parse_str(&format!("import {second}")).unwrap(),
            )
            .unwrap_err();
        assert!(
            error.message().contains("instance Item: Pointed"),
            "{error}"
        );
        assert!(!env.bindings.is_module(second));
        assert_eq!(env.bindings.proof_scope(), &scope);
        assert_eq!(read_member(&env, &p), before);
        let duplicate =
            Statement::parse_str("instance Item: Pointed {\n let origin: Item = Item.red\n}")
                .unwrap();
        let err = env.add_statement(&mut p, &duplicate).unwrap_err();
        assert!(err.message().contains("already defined"), "{err}");
        assert_eq!(env.bindings.proof_scope(), &scope);
        assert_eq!(read_member(&env, &p), before);
    }
}

#[test]
fn a_shared_instance_owner_can_arrive_through_two_imports() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock("/mock/pointed.ac", POINTED);
    p.mock("/mock/relation.ac", RELATION);
    p.mock("/mock/left.ac", "import relation");
    p.mock("/mock/right.ac", "import relation");
    p.mock(
        "/mock/main.ac",
        "from base import Item\nimport left\nimport right\nlet value: Item = Item.Pointed.origin",
    );
    roundtrip(&mut p, "main", "Item.Pointed.origin");
}

#[test]
fn a_local_extension_can_prove_a_goal_on_an_imported_constructor() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock("/mock/main.ac","from base import Item\nclass Item {\n define enabled(self) -> Bool { true }\n}\ntheorem goal { Item.item.enabled }");
    roundtrip(&mut p, "main", "Item.item.enabled");
    let report = p.sync_build_report();
    assert_eq!(report.status, venticorn::builder::BuildStatus::Good);
    assert_eq!((report.goals_done, report.num_success), (1, 1));
}
