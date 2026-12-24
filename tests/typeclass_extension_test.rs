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

#[test]
fn unrelated_members_are_ambiguous_even_with_matching_signatures() {
    let mut env = Environment::test();
    env.add("typeclass A: Alpha {\n test: A -> Bool\n}\ntypeclass B: Beta {\n test: B -> Bool\n}\ntype Item: axiom\nlet x: Item = axiom\ninstance Item: Alpha {\n let test = function(a: Item) { true }\n}\ninstance Item: Beta {\n let test = function(b: Item) { false }\n}");
    for text in ["let ambiguous = x.test", "let ambiguous = Item.test"] {
        let statement = Statement::parse_str(text).unwrap();
        let err = env
            .add_statement(&mut venticorn::project::Project::new_mock(), &statement)
            .unwrap_err();
        assert!(err.message().contains("ambiguous"), "{err}");
    }
    env.add("let first = Alpha.test(x)\nlet second = Beta.test(x)");
}

#[test]
fn inherited_constants_share_a_single_origin() {
    let mut env = Environment::test();
    env.add("typeclass F: Foo {\n value: F -> Bool\n}\nattributes F: Foo {\n let flag = true\n}\ntypeclass B: Bar extends Foo {\n other: B -> Bool\n}\ntype Item: axiom\ninstance Item: Foo {\n let value = function(x: Item) { true }\n}\ninstance Item: Bar {\n let other = function(x: Item) { false }\n}\ntheorem inherited { Bar.flag<Item> = Item.flag }");
    env.bad("attributes B: Bar {\n let flag = false\n}");
}

#[test]
fn a_method_receives_the_bound_representative_as_self() {
    let mut env = Environment::test();
    env.add("typeclass F: Foo {\n tag: F\n}\nattributes F: Foo {\n define is_tag(self) -> Bool { self = F.tag }\n}\ninductive Bar {\n bar\n}\ninstance Bar: Foo {\n let tag = Bar.bar\n}\ntheorem concrete(x: Bar) { x.is_tag = (x = Bar.bar) }\ntheorem generic<T: Foo>(x: T) { x.is_tag = (x = T.tag) }");
    env.bad("let leaked: F = axiom");
    env.bad("attributes F: Foo {\n define bad(self) -> Bool { self.missing }\n}");
}

#[test]
fn operators_dispatch_through_concrete_and_inherited_bounds() {
    let mut env = Environment::test();
    env.add("typeclass A: Addable {\n flag: Bool\n}\nattributes A: Addable {\n define add(self, other: A) -> A { self }\n}\ntypeclass B: MoreAddable extends Addable {\n zero: B\n}\ninductive MyNum {\n zero\n}\ninstance MyNum: Addable {\n let flag = true\n}\ninstance MyNum: MoreAddable {\n let zero = MyNum.zero\n}\ntheorem concrete { MyNum.zero + MyNum.zero = MyNum.zero }\ntheorem generic<T: Addable>(a: T, b: T) { a + b = a }\ntheorem inherited<T: MoreAddable>(a: T, b: T) { a + b = a }");
}

#[test]
fn derived_bounds_keep_required_methods_and_constants() {
    let mut env = Environment::test();
    env.add("typeclass F: Foo {\n foo: F -> Bool\n flag: Bool\n}\ntypeclass B: Bar extends Foo {\n other: Bool\n}");
    env.add("define check<B: Bar>(b: B) -> Bool { b.foo = B.flag }");
    env.bad("define wrong<F: Foo>(f: F) -> Bool { F.other }");
}

fn roundtrip_member(env: &Environment, source: &str, expected: &str) {
    use venticorn::{expression::Expression, project::Project};
    let project = Project::new_mock();
    let eval = |s| {
        env.bindings
            .evaluate_value(&Expression::expect_value(s), None, &project)
            .unwrap()
    };
    let original = eval(source);
    let rendered = env.bindings.value_to_code(&original).unwrap();
    assert_eq!(rendered, expected);
    assert_eq!(eval(&rendered), original);
}

const PROVIDED:&str="typeclass F: Foo {\n item: F\n}\nattributes F: Foo {\n let flag = true\n define check(self) -> Bool { true }\n}\ninductive Item {\n item\n}\ninstance Item: Foo";

#[test]
fn provided_members_render_through_an_unambiguous_receiver() {
    let mut env = Environment::test();
    env.add(PROVIDED);
    roundtrip_member(&env, "Foo.flag<Item>", "Item.flag");
    roundtrip_member(&env, "Foo.check<Item>(Item.item)", "Item.item.check");
}

#[test]
fn explicit_class_members_keep_their_identity_across_overrides() {
    let mut env = Environment::test();
    env.add(PROVIDED);
    env.add("attributes Item {\n let flag = false\n define check(self) -> Bool { false }\n}");
    for spelling in [
        "Foo.flag<Item>",
        "Foo.check<Item>(Item.item)",
        "Item.flag",
        "Item.item.check",
    ] {
        roundtrip_member(&env, spelling, &spelling.replace("<Item>", "[Item]"));
    }
}

#[test]
fn independent_providers_are_never_shortened_to_ambiguous_receivers() {
    let mut env = Environment::test();
    env.add(PROVIDED);
    env.add("typeclass S: Second {\n item: S\n}\nattributes S: Second {\n let flag = false\n define check(self) -> Bool { false }\n}\ninstance Item: Second");
    for spelling in [
        "Foo.flag<Item>",
        "Foo.check<Item>(Item.item)",
        "Second.check<Item>(Item.item)",
    ] {
        roundtrip_member(&env, spelling, &spelling.replace("<Item>", "[Item]"));
    }
}
