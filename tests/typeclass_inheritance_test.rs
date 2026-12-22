use venticorn::environment::Environment;
use venticorn::project::Project;
use venticorn::statement::Statement;

const BASE: &str = "typeclass T: Base {\n flag: T -> Bool\n holds(x: T) { x.flag }\n}";
const CHILD: &str = "typeclass C: Child extends left.Left, right.Right {\n own: C -> Bool\n}";

#[test]
fn a_diamond_uses_the_shared_original_declarations() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", BASE);
    p.mock(
        "/mock/left.ac",
        "from base import Base\ntypeclass L: Left extends Base {\n left_flag: Bool\n}",
    );
    p.mock(
        "/mock/right.ac",
        "from base import Base\ntypeclass R: Right extends Base {\n right_flag: Bool\n}",
    );
    p.mock(
        "/mock/main.ac",
        &format!("import left\nimport right\n{CHILD}"),
    );
    // Finish editing before resolving module IDs for this project snapshot.
    p.mock("/mock/usecase.ac","from main import Child\nfrom base import Base\ndefine call<T: Base>(x: T) -> Bool { Child.flag(x) }");
    let base = p.expect_ok("base");
    let main = p.expect_ok("main");
    let b = &p.get_env_by_id(main).unwrap().bindings;
    let child = b.get_typeclass_for_name("Child").unwrap();
    let info = b.get_typeclass_info(child).unwrap();
    assert_eq!(info.direct_bases().len(), 2);
    assert!(info.direct_bases().iter().all(|base| info.extends(base)));
    assert!(info.extends(info.member_origin("flag").unwrap()));
    assert!(!info.extends(child));
    assert!(!info.extends(&venticorn::acorn_type::Typeclass {
        module_id: main,
        name: "Base".into()
    }));
    assert_eq!(info.member_origin("flag").unwrap().module_id, base);
    assert_eq!(info.member_origin("holds").unwrap().module_id, base);
    assert_eq!(info.member_origin("own"), Some(child));
    let labels = b
        .get_completions("Child.", false, &p)
        .unwrap()
        .into_iter()
        .map(|c| c.label)
        .collect::<Vec<_>>();
    assert_eq!(labels, ["flag", "holds", "left_flag", "own", "right_flag"]);
    let id = p.expect_ok("usecase");
    let b = &p.get_env_by_id(id).unwrap().bindings;
    let parent = b.get_typeclass_for_name("Base").unwrap();
    let descendant = b.get_typeclass_for_name("Child").unwrap();
    assert!(b.proof_scope().extends(descendant, parent));
    assert!(!b.proof_scope().extends(parent, descendant));
    assert!(!b.proof_scope().extends(descendant, descendant));
    let mut members = vec![];
    b.get_definition("call").unwrap().find_constants(
        &|c| c.name.local_name.to_string() == "Base.flag",
        &mut members,
    );
    assert_eq!(members.len(), 1);
    assert_eq!(members[0].name.module_id, base);
}

#[test]
fn conflicting_origins_and_invalid_bases_leave_no_partial_declaration() {
    let mut p = Project::new_mock();
    p.mock("/mock/other.ac", BASE);
    p.mock("/mock/local.ac", "");
    let local = p.expect_ok("local");
    assert_ne!(local, p.expect_ok("other"));
    let mut env = Environment::new(local);
    for text in [BASE, "import other", "type Plain: axiom"] {
        env.add_statement(&mut p, &Statement::parse_str(text).unwrap())
            .unwrap();
    }
    let before = env.nodes.len();
    for bases in [
        "Base, other.Base",
        "other.Base, Base",
        "Base, Base",
        "Missing",
        "Plain",
        "Child",
    ] {
        let text = format!("typeclass C: Child extends {bases} {{\n own: Bool\n}}");
        let err = env
            .add_statement(&mut p, &Statement::parse_str(&text).unwrap())
            .unwrap_err();
        if bases.contains("other.") {
            assert!(
                err.message().contains("conflicting inherited member"),
                "{err}"
            );
        }
        assert!(!env.bindings.name_in_use("Child"));
        assert_eq!(env.nodes.len(), before);
    }
    for member in ["flag: Bool", "holds: Bool", "flag { true }"] {
        let text = format!("typeclass C: Child extends Base {{\n {member}\n}}");
        assert!(env
            .add_statement(&mut p, &Statement::parse_str(&text).unwrap())
            .is_err());
        assert!(env.bindings.get_typeclass_for_name("Child").is_none());
    }
}

#[test]
fn declaring_a_child_instance_requires_each_base_implementation() {
    let mut env = Environment::new_test();
    env.add("inductive Item {\n item\n}\ntypeclass A: Parent {\n key: A\n}\ntypeclass B: Child extends Parent {\n value: B\n}");
    let child = "instance Item: Child {\n let value: Item = Item.item\n}";
    env.bad(child);
    env.add("instance Item: Parent {\n let key: Item = Item.item\n}");
    env.add(child);
}

#[test]
fn a_derived_bound_supports_inherited_receivers_but_not_the_reverse() {
    let mut env = Environment::new_test();
    env.add("typeclass F: Foo {\n property: F -> Bool\n}");
    env.add("typeclass B: Bar extends Foo {\n property_true(b: B) { b.property }\n}");
    env.add("typeclass D: Derived extends Bar {\n extra: Bool\n}");
    env.add("define check<T: Foo>(x: T) -> Bool { x.property }");
    env.add("define direct<T: Bar>(x: T) -> Bool { check(x) }");
    env.add("define indirect<T: Derived>(x: T) -> Bool { check<T>(x) }");
    env.bad("define reverse<T: Foo>(x: T) -> Bool { direct(x) }");
    env.bad("define unconstrained<T>(x: T) -> Bool { check(x) }");
}

#[test]
fn an_empty_child_instance_still_needs_the_inherited_property() {
    let mut env = Environment::new_test();
    env.add("typeclass F: Foo {\n property: F -> Bool\n}");
    env.add("typeclass B: Bar extends Foo {\n property_true(b: B) { b.property }\n}");
    env.add("inductive Qux {\n qux\n}");
    env.bad("instance Qux: Bar {\n}");
    env.add("instance Qux: Foo {\n define property(self) -> Bool { true }\n}");
    env.add("instance Qux: Bar {\n}");
}

#[test]
fn an_identical_signature_cannot_override_an_inherited_method() {
    let mut env = Environment::new_test();
    env.add(BASE);
    let statement =
        Statement::parse_str("typeclass C: Child extends Base {\n flag: C -> Bool\n}").unwrap();
    let error = env
        .add_statement(&mut Project::new_mock(), &statement)
        .unwrap_err();
    assert!(error.message().contains("inherited declaration of 'flag'"));
    assert!(!env.bindings.name_in_use("Child"));
    env.add("typeclass C: Child extends Base {\n other: C -> Bool\n}");
}

#[test]
fn empty_interfaces_require_multiple_compatible_bases() {
    for suffix in ["", " extends Base"] {
        assert!(Statement::parse_str(&format!("typeclass T: Empty{suffix} {{\n}}")).is_err());
    }
    let mut env = Environment::new_test();
    env.add(BASE);
    env.add("typeclass R: Rival {\n flag: R -> Bool\n}");
    env.add("typeclass O: Other {\n second: O -> Bool\n}");
    env.bad("typeclass C: Combined extends Base, Rival {\n}");
    env.bad("typeclass C: Combined extends Base, Base {\n}");
    env.add("typeclass C: Combined extends Base, Other {\n}");
    env.add("define both<T: Combined>(x: T) -> Bool { x.flag and x.second }");
}

#[test]
fn a_diamond_without_local_members_shares_one_ancestor_and_law() {
    let mut env = Environment::new_test();
    env.add(BASE);
    env.add("typeclass L: Left extends Base {\n left: L -> Bool\n}");
    env.add("typeclass R: Right extends Base {\n right: R -> Bool\n}");
    env.add("typeclass T: Diamond extends Left, Right {\n}");
    let b = &env.bindings;
    let root = b.get_typeclass_for_name("Base").unwrap();
    let diamond = b.get_typeclass_for_name("Diamond").unwrap();
    let info = b.get_typeclass_info(diamond).unwrap();
    assert_eq!(info.ancestors().count(), 3);
    assert_eq!(info.member_origin("flag"), Some(root));
    assert_eq!(info.member_origin("holds"), Some(root));
    assert!(b.proof_scope().extends(diamond, root));
    assert!(!b.proof_scope().extends(root, diamond));
}

#[test]
fn extension_nodes_preserve_provenance_without_adding_an_obligation() {
    use venticorn::fact::Fact;
    let mut env = Environment::new_test();
    env.add(BASE);
    let before = env.nodes.len();
    env.add("typeclass C: Child extends Base {\n extra: Bool\n}");
    assert_eq!(env.nodes.len(), before + 1);
    let node = &env.nodes[before];
    assert!(node.is_structural());
    let fact = node.get_fact().unwrap();
    assert!(fact.truthiness().is_none());
    assert_eq!(fact.source().name().as_deref(), Some("Child.extends"));
    assert_eq!(fact.to_string(), "Child extends Base");
    let Fact::Extends(child, bases, source) = fact else {
        panic!()
    };
    assert!(source.importable);
    assert_eq!(source.module_id(), child.module_id);
    assert_eq!(bases.len(), 1);
    assert!(bases.contains(env.bindings.get_typeclass_for_name("Base").unwrap()));
}

#[test]
fn selective_import_keeps_the_inherited_operator_and_its_owner() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/semigroup.ac",
        "typeclass S: Semigroup {\n mul: (S, S) -> S\n}",
    );
    project.mock(
        "/mock/group.ac",
        "from semigroup import Semigroup\ntypeclass G: Group extends Semigroup {\n item: G\n}",
    );
    project.mock(
        "/mock/subgroup.ac",
        r#"
from group import Group
define closed<G: Group>(contains: G -> Bool) -> Bool {
    forall(a: G, b: G) { contains(a) and contains(b) implies contains(a * b) }
}
"#,
    );
    let id = project.expect_ok("subgroup");
    let bindings = &project.get_env_by_id(id).unwrap().bindings;
    let group = bindings.get_typeclass_for_name("Group").unwrap();
    let owner = &project.get_env_by_id(group.module_id).unwrap().bindings;
    let info = owner.get_typeclass_info(group).unwrap();
    assert_eq!(info.member_origin("mul"), info.direct_bases().first());
    assert_eq!(info.member_origin("mul").unwrap().name, "Semigroup");
    assert!(bindings.get_typeclass_for_name("Semigroup").is_none());
}
