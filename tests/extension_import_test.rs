use venticorn::expression::Expression;
use venticorn::project::Project;

const BASE: &str = "inductive Item {\n item\n}\nclass Item {\n let flag: Bool = true\n define same(self) -> Item { self }\n}";

fn roundtrip(project: &mut Project, module: &str, source: &str) {
    let id = project.expect_ok(module);
    let bindings = &project.get_env_by_id(id).unwrap().bindings;
    let eval = |s: &str| {
        bindings
            .evaluate_value(project, &Expression::expect_value(s), None)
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
        let mut env = Environment::new(90);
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
        .evaluate_value(&p, &Expression::expect_value("other.Item.item.again"), None)
        .is_err());
}
