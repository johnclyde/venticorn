use venticorn::environment::Environment;
use venticorn::statement::Statement;

#[test]
fn extensions_do_not_add_instance_requirements() {
    let mut env = Environment::test();
    env.add("typeclass F: Foo {\n flag: Bool\n}\nattributes F: Foo {\n let extra: Bool = false\n}\ntype Item: axiom\ninstance Item: Foo {\n let flag = true\n}\ntheorem test { Foo.extra<Item> = false }");
    env.bad("attributes Foo {\n let x = true\n}");
    env.bad("attributes X: Foo<T> {\n let x = true\n}");
    env.bad("attributes X: Item {\n let x = true\n}");
    env.bad("attributes F: Foo {\n let temp = true\n let flag = false\n}");
    env.add("attributes F: Foo {\n let temp = false\n}");
}

#[test]
fn representative_is_preserved_when_printing() {
    let code = "attributes X: Foo {\n    let extra: Bool = false\n}";
    assert_eq!(Statement::parse_str(code).unwrap().to_string(), code);
}

#[test]
fn only_visible_instances_supply_derived_attributes() {
    let mut env = Environment::test();
    env.add("typeclass F: Foo {\n flag: Bool\n}\nattributes F: Foo {\n let extra: Bool = false\n}\ntype Item: axiom");
    env.bad("let hidden = Item.extra");
    env.add("instance Item: Foo {\n let flag = true\n}\ntheorem derived { Item.extra = Foo.extra<Item> }");
    env.add("attributes Item {\n let extra = true\n}\ntheorem preferred { Item.extra = true }");
}
