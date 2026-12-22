use super::*;
use crate::named_entity::NamedEntity;
use crate::token::Token;

#[test]
fn constructor_reference_keeps_its_resolved_value() {
    let mut env = Environment::test();
    env.add("inductive Nat {\n 0\n suc(Nat)\n}\nlet one: Nat = Nat.suc(Nat.0)\nlet two: Nat = Nat.suc(one)");
    let constructor = env.get_token_info(4, 19).unwrap();
    assert_eq!(constructor.text, "suc");
    assert!(constructor.value().is_some());
    assert_eq!(env.get_token_info(5, 24).unwrap().text, "one");
}

#[test]
fn child_references_are_visible_only_inside_their_proof() {
    let mut env = Environment::test();
    env.add("theorem identity(p: Bool) { p implies p } by {\n p\n}");
    let position = Position::new(1, 1);
    assert!(env.get_token_info(1, 1).is_none());
    let (scope, range, info) = env.find_token(position).unwrap();
    assert!(std::ptr::eq(scope, env.env_for_line(1)));
    assert!(!std::ptr::eq(scope, &env));
    assert_eq!(range.start, position);
    assert_eq!(info.text, "p");
    let key = LocalName::unqualified("p");
    assert_eq!(scope.bindings.declaration_text(&key), Some("p: Bool"));
    assert!(env.bindings.declaration_text(&key).is_none());
    assert!(env.find_token(Position::new(2, 1)).is_none());
}

#[test]
fn comments_separators_and_end_positions_are_not_references() {
    let mut env = Environment::test();
    env.add(
        "inductive Nat {\n 0\n suc(Nat)\n}\n// Nat.suc\n// padding\nlet one: Nat = Nat.suc(Nat.0)",
    );
    assert!(env.get_token_info(4, 7).is_none());
    for (column, name) in [
        (15, "Nat"),
        (19, "suc"),
        (21, "suc"),
        (23, "Nat"),
        (27, "0"),
    ] {
        assert_eq!(env.get_token_info(6, column).unwrap().text, name);
    }
    for column in [14, 18, 22, 26, 28, 30] {
        assert!(env.get_token_info(6, column).is_none());
    }
}

#[test]
fn scoped_function_body_records_locals_and_qualified_calls() {
    let mut env = Environment::test();
    env.add("inductive Nat {\n 0\n suc(Nat)\n}\nlet one: Nat = Nat.suc(Nat.0)\ndefine make_nat(odd: Bool) -> Nat {\n if odd {\n  one\n } else {\n  Nat.suc(one)\n }\n}");
    assert_eq!(
        env.get_token_info(5, 21).unwrap().entity,
        NamedEntity::Type(AcornType::Bool)
    );
    assert!(env.get_token_info(5, 25).is_none());
    assert_eq!(env.get_token_info(5, 30).unwrap().to_string(), "type Nat");
    assert_eq!(env.get_token_info(6, 4).unwrap().to_string(), "odd: Bool");
    let one = env
        .get_token_info(7, 2)
        .unwrap()
        .value()
        .unwrap()
        .constant_name()
        .unwrap();
    assert_eq!(one.module_id, env.module_id);
    assert_eq!(one.to_string(), "one");
    assert_eq!(
        env.get_token_info(9, 2).unwrap().entity,
        env.get_token_info(5, 30).unwrap().entity
    );
    assert!(env.get_token_info(9, 5).is_none());
    let constructor = env.get_token_info(9, 6).unwrap();
    assert_eq!(constructor.text, "suc");
    assert_eq!(
        constructor.entity,
        env.get_token_info(4, 19).unwrap().entity
    );
    assert_eq!(
        env.get_token_info(9, 10)
            .unwrap()
            .value()
            .unwrap()
            .constant_name(),
        Some(one)
    );
}

#[test]
fn additional_fragments_keep_previous_source_positions() {
    let mut env = Environment::test();
    env.add("let p: Bool = axiom\nlet q: Bool = p");
    env.add("// next fragment\n\nlet r: Bool = q");
    assert_eq!(env.get_token_info(1, 14).unwrap().text, "p");
    assert!(env.get_token_info(2, 14).is_none());
    assert_eq!(env.get_token_info(4, 14).unwrap().text, "q");
    assert_eq!(env.last_line(), 4);
}

#[test]
fn witness_references_use_the_named_constant() {
    let mut env = Environment::test();
    let source = "let chosen: Bool satisfy { chosen = true }";
    env.add(source);
    let info = env
        .get_token_info(0, source.rfind("chosen").unwrap() as u32)
        .unwrap();
    let name = info.value().unwrap().constant_name().unwrap();
    assert_eq!(name.to_string(), "chosen");
    assert_eq!(name.module_id, env.module_id);
}

#[test]
fn match_constructor_and_arm_references_are_recorded_once() {
    let mut env = Environment::test();
    env.add("inductive Foo {\n bar(Bool)\n baz(Bool)\n}\ndefine extract(v: Foo) -> Bool {\n match v {\n  Foo.bar(b) { b }\n  Foo.baz(c) { c }\n }\n}");
    assert_eq!(env.get_token_info(6, 6).unwrap().text, "bar");
    assert_eq!(env.get_token_info(6, 15).unwrap().to_string(), "b: Bool");
    assert_eq!(env.get_token_info(7, 6).unwrap().text, "baz");
    assert_eq!(env.get_token_info(7, 15).unwrap().to_string(), "c: Bool");
}

#[test]
fn annotations_and_body_references_share_source_coordinates() {
    let mut env = Environment::test();
    env.add(
        "inductive Nat {\n 0\n suc(Nat)\n}\n// marker\n// columns\nlet one: Nat = Nat.suc(Nat.0)",
    );
    assert_eq!(env.get_token_info(6, 9).unwrap().to_string(), "type Nat");
    assert_eq!(env.get_token_info(6, 19).unwrap().text, "suc");
    env.add("define identity(n: Nat) -> Nat { n }");
    assert_eq!(env.get_token_info(7, 19).unwrap().to_string(), "type Nat");
    assert_eq!(env.get_token_info(7, 27).unwrap().to_string(), "type Nat");
    assert_eq!(env.get_token_info(7, 33).unwrap().to_string(), "n: Nat");
}

#[test]
fn generic_annotation_records_constructor_and_actual_type() {
    let mut env = Environment::test();
    env.add("inductive Box<T> {\n new(T)\n}\nlet boxed: Box<Bool> = axiom");
    assert_eq!(env.get_token_info(3, 11).unwrap().to_string(), "type Box");
    assert_eq!(env.get_token_info(3, 15).unwrap().to_string(), "type Bool");
}

#[test]
fn a_rejected_fragment_preserves_the_previous_index() {
    let mut env = Environment::test();
    env.add("let p: Bool = axiom\nlet q: Bool = p");
    env.bad("let x: Bool = q and missing");
    assert_eq!(env.get_token_info(1, 14).unwrap().text, "p");
    assert!(env.get_token_info(2, 14).is_none());
    assert_eq!(env.last_line(), 1);
    assert!(env.get_token_info(0, 14).is_none());
    env.add("let r: Bool = q");
    assert_eq!(env.get_token_info(2, 14).unwrap().text, "q");
}

#[test]
fn nested_binders_record_their_own_argument_types() {
    let mut env = Environment::test();
    env.add("define constant(p: Bool) -> Bool -> Bool { function(q: Bool) { p } }");
    assert_eq!(env.get_token_info(0, 19).unwrap().text, "Bool");
    assert_eq!(env.get_token_info(0, 28).unwrap().text, "Bool");
    assert!(env.get_token_info(0, 33).is_none());
    assert_eq!(env.get_token_info(0, 36).unwrap().text, "Bool");
    assert_eq!(env.get_token_info(0, 55).unwrap().text, "Bool");
    assert_eq!(env.get_token_info(0, 63).unwrap().to_string(), "p: Bool");
}
#[test]
fn inferred_generic_body_keeps_type_and_local_references() {
    let mut env = Environment::test();
    env.add("let id<T> = function(x: T) { x }");
    assert_eq!(env.get_token_info(0, 24).unwrap().text, "T");
    assert!(matches!(
        env.get_token_info(0, 29).unwrap().value(),
        Some(AcornValue::Variable(..))
    ));
}
fn zero_instance() -> Environment {
    let mut env = Environment::test();
    env.add("inductive Nat {\n 0\n suc(Nat)\n}\ntypeclass Z: HasZero {\n 0: Z\n}\ninstance Nat: HasZero {\n let 0 = Nat.0\n}");
    env
}

#[test]
fn instance_target_records_the_validated_concrete_type() {
    let env = zero_instance();
    assert_eq!(env.get_token_info(7, 9).unwrap().to_string(), "type Nat");
    assert!(env.get_token_info(7, 12).is_none());
}
#[test]
fn instance_references_distinguish_interface_from_implementation() {
    let env = zero_instance();
    assert_eq!(
        env.get_token_info(7, 14).unwrap().to_string(),
        "typeclass HasZero"
    );
    assert_eq!(
        env.get_token_info(8, 9).unwrap().entity,
        env.get_token_info(7, 9).unwrap().entity
    );
    let zero = env.get_token_info(8, 13).unwrap();
    assert_eq!(zero.text, "0");
    assert_eq!(
        zero.value().unwrap().constant_name().unwrap().module_id,
        env.module_id
    );
}
fn bounded_proof() -> Environment {
    let mut env = zero_instance();
    env.add("theorem keep<Z: HasZero>(a: Z) {\n a = a and Z.0 = Z.0\n} by {\n let b: Z = a\n}");
    env
}

#[test]
fn proof_references_stay_out_of_the_module_index() {
    let env = bounded_proof();
    assert!(env.get_token_info(13, 8).is_none());
    assert!(env.get_token_info(13, 12).is_none());
    assert!(env.get_token_info(11, 1).unwrap().value().is_some());
}
#[test]
fn bounds_in_signatures_and_inferred_constants_keep_their_class() {
    let mut env = bounded_proof();
    env.add("let id<T: HasZero> = function(x: T) { x }");
    let class = &env.get_token_info(7, 14).unwrap().entity;
    assert_eq!(&env.get_token_info(10, 16).unwrap().entity, class);
    assert_eq!(&env.get_token_info(15, 10).unwrap().entity, class);
}
#[test]
fn bounded_claim_and_body_are_indexed_in_their_evaluation_scopes() {
    let env = bounded_proof();
    assert_eq!(env.get_token_info(10, 28).unwrap().text, "Z");
    for (col, name) in [(1, "a"), (11, "Z"), (13, "0")] {
        assert_eq!(env.get_token_info(11, col).unwrap().text, name);
    }
    let proof = env.env_for_line(13);
    assert_eq!(proof.get_token_info(13, 8).unwrap().text, "Z");
    assert!(std::ptr::eq(env.env_for_line(14), &env));
}
#[test]
fn lookup_returns_the_proof_scope_for_type_and_value_uses() {
    let env = bounded_proof();
    let (scope, _, ty) = env.find_token(Position::new(13, 8)).unwrap();
    let (value_scope, _, arg) = env.find_token(Position::new(13, 12)).unwrap();
    assert!(std::ptr::eq(scope, value_scope));
    assert!(!std::ptr::eq(scope, &env));
    assert_eq!(ty.text, "Z");
    assert_eq!(arg.text, "a");
    assert!(arg.value().is_some());
}
#[test]
fn adjacent_documentation_is_stored_once_per_binding() {
    let mut env = Environment::test();
    env.add("/// First line\n///\n/// Last line\nlet flag: Bool = axiom\nlet other: Bool = axiom");
    let flag = LocalName::unqualified("flag");
    assert_eq!(
        env.bindings.documentation(&flag),
        Some("First line\n\nLast line")
    );
    assert_eq!(
        env.bindings.documentation(&LocalName::unqualified("other")),
        None
    );
    let mut child = env.child(5, false);
    child.add("/// Child\nlet local: Bool = axiom");
    assert_eq!(
        child.bindings.documentation(&flag),
        env.bindings.documentation(&flag)
    );
    assert!(env
        .bindings
        .documentation(&LocalName::unqualified("local"))
        .is_none());
}
#[test]
fn documentation_is_scoped_to_named_declarations_and_members() {
    let mut env = Environment::test();
    env.add("/// Negate\ndefine flip(p: Bool) -> Bool { not p }\n/// Identity\ntheorem identity(p: Bool) { p implies p }\n/// Chosen\nlet chosen: Bool satisfy { chosen = true }\ntype Nat: axiom\nclass Nat {\n /// Origin\n let zero: Nat = axiom\n}");
    for (name, doc) in [
        ("flip", "Negate"),
        ("identity", "Identity"),
        ("chosen", "Chosen"),
    ] {
        assert_eq!(
            env.bindings.documentation(&LocalName::unqualified(name)),
            Some(doc)
        );
    }
    assert_eq!(
        env.bindings
            .documentation(&LocalName::attribute("Nat", "zero")),
        Some("Origin")
    );
}
#[test]
fn unused_documentation_never_leaks_past_a_boundary() {
    for gap in ["\n", "// stop\n", "theorem { true }\n"] {
        let mut env = Environment::test();
        env.add(&format!("/// Detached\n{gap}let next: Bool = axiom"));
        assert!(env
            .bindings
            .documentation(&LocalName::unqualified("next"))
            .is_none());
    }
    for bad in ["let failed: Bool = missing", "let ="] {
        let mut env = Environment::test();
        let input = format!("/// Rejected\n{bad}");
        assert!(env
            .add_tokens(&mut Project::new_mock(), Token::scan(&input))
            .is_err());
        env.add("let next: Bool = axiom");
        assert!(env
            .bindings
            .documentation(&LocalName::unqualified("next"))
            .is_none());
    }
}
#[test]
fn rejected_statement_does_not_publish_partial_references() {
    let mut env = Environment::test();
    env.add("let p: Bool = axiom\nlet q: Bool = p");
    let reference = env.get_token_info(1, 14).unwrap();
    assert_eq!(reference.text, "p");
    let child = env.child(2, false);
    assert!(child.get_token_info(1, 14).is_none());
    let tokens = Token::scan("\n\nlet r: Bool = q and missing");
    assert!(env.add_tokens(&mut Project::new_mock(), tokens).is_err());
    assert!(env.get_token_info(2, 14).is_none());
    assert_eq!(env.get_token_info(1, 14).unwrap().text, "p");
}

#[test]
fn witness_binders_record_each_annotation_and_only_the_selected_values() {
    let mut env = Environment::test();
    env.add("let (x: Bool, y: Bool) satisfy { x = y }");
    for col in [8, 17] {
        assert_eq!(env.get_token_info(0, col).unwrap().text, "Bool");
    }
    for (col, name) in [(33, "x"), (37, "y")] {
        let v = env.get_token_info(0, col).unwrap().value().unwrap();
        assert_eq!(v.constant_name().unwrap().to_string(), name);
    }
}

#[test]
fn declaration_ranges_follow_scope_snapshots() {
    let mut env = Environment::test();
    env.add("let p = true");
    let mut child = env.child(1, false);
    child.add("let q = false");
    let p = LocalName::unqualified("p");
    let q = LocalName::unqualified("q");
    assert_eq!(
        child.bindings.definition_ranges[&p],
        env.bindings.definition_ranges[&p]
    );
    assert!(child.bindings.definition_ranges.contains_key(&q));
    assert!(!env.bindings.definition_ranges.contains_key(&q));
}

#[test]
fn type_navigation_selects_the_name_inside_the_statement() {
    let mut env = Environment::test();
    env.add("type A: axiom\nstructure Box {\n value: A\n}\ninductive Color {\n red\n blue\n}");
    for (name, line, col) in [("A", 0, 5), ("Box", 1, 10), ("Color", 4, 10)] {
        let key = LocalName::unqualified(name);
        let range = env.bindings.get_definition_range(&key).unwrap();
        assert_eq!(range.start, Position::new(line, col));
        assert_eq!(range.end.character, col + name.len() as u32);
        assert_eq!(env.bindings.definition_ranges[&key].start.character, 0);
    }
}

#[test]
fn typeclass_navigation_distinguishes_members() {
    let mut env = Environment::test();
    env.add("typeclass Z: HasZero {\n 0: Z\n}");
    let lookup = |key| env.bindings.get_definition_range(&key).unwrap().start;
    assert_eq!(
        lookup(LocalName::unqualified("HasZero")),
        Position::new(0, 13)
    );
    assert_eq!(
        lookup(LocalName::attribute("HasZero", "0")),
        Position::new(1, 1)
    );
}

#[test]
fn duplicate_forall_variables_are_diagnostics_before_block_admission() {
    let mut env = Environment::test();
    env.bad("theorem shadow(g: Bool) { g = g } by {\n forall(g: Bool) { g = g }\n}");
    env.bad("forall(g: Bool, g: Bool) { g = g }");
    env.add("forall(g: Bool) { g = g }");
}

#[test]
fn attributes_and_class_extend_the_same_datatype() {
    let mut env = Environment::test();
    env.add("type Item: axiom\nclass Item {\n let x: Item = axiom\n}\nattributes Item {\n let y = Item.x\n}\nlet z = Item.y");
    env.expect_type("z", "Item");
}

#[test]
fn only_admitted_datatypes_receive_declaration_text() {
    let mut env = Environment::test();
    env.add("type Item: axiom\ntype Alias: Item\ninductive Box<T> {\n wrap(T)\n}\nstructure Pair {\n left: Item\n right: Item\n}");
    env.bad("structure Bad {\n missing: Unknown\n}");
    for (name, text) in [
        ("Item", "type Item: axiom"),
        ("Box", "inductive Box<T> {\n    wrap(T)\n}"),
        (
            "Pair",
            "structure Pair {\n    left: Item\n    right: Item\n}",
        ),
    ] {
        assert_eq!(
            env.bindings.declaration_text(&LocalName::unqualified(name)),
            Some(text)
        );
    }
    for name in ["Alias", "Bad"] {
        assert!(env
            .bindings
            .declaration_text(&LocalName::unqualified(name))
            .is_none());
    }
}

#[test]
fn declarations_are_available_without_comments_and_respect_rollback() {
    let mut env = Environment::test();
    env.add("typeclass F: Flag {\n flag: Bool\n}\ntype Item: axiom\nattributes Item {\n let flag = true\n}\ndefine id(x: Item) -> Item { x }\ntheorem yes { true }");
    for (name, start) in [
        ("Flag", "typeclass F: Flag"),
        ("id", "define id(x: Item)"),
        ("yes", "theorem yes"),
    ] {
        assert!(env
            .bindings
            .declaration_text(&LocalName::unqualified(name))
            .unwrap()
            .starts_with(start));
    }
    assert_eq!(
        env.bindings
            .declaration_text(&LocalName::attribute("Item", "flag")),
        Some("let flag = true")
    );
    env.bad("attributes Item {\n let temporary = true\n let flag = false\n}");
    assert!(env
        .bindings
        .declaration_text(&LocalName::attribute("Item", "temporary"))
        .is_none());
}

#[test]
fn generated_members_have_checked_signatures() {
    let mut env = Environment::test();
    env.add("structure Pair {\n left: Bool\n right: Bool\n}\ninductive Color {\n red\n blue\n}");
    for (owner, member, expected) in [
        ("Pair", "left", "Pair.left: Pair -> Bool"),
        ("Pair", "new", "Pair.new: (Bool, Bool) -> Pair"),
        ("Color", "red", "Color.red: Color"),
        ("Color", "induction", "Color.induction: "),
    ] {
        let source = env
            .bindings
            .declaration_text(&LocalName::attribute(owner, member))
            .unwrap();
        assert!(source.starts_with(expected), "{source}");
    }
}

#[test]
fn aliases_retain_their_source_without_taking_ownership_of_the_target() {
    let mut env = Environment::test();
    env.add(
        "type Item: axiom\nlet original: Item = axiom\n/// A shortcut.\nlet shortcut = original",
    );
    let alias = LocalName::unqualified("shortcut");
    let target = LocalName::unqualified("original");
    assert!(env.bindings.is_alias(&alias));
    assert_eq!(
        env.bindings.declaration_text(&alias),
        Some("let shortcut = original")
    );
    assert_eq!(env.bindings.documentation(&alias), Some("A shortcut."));
    assert_eq!(
        env.bindings.declaration_text(&target),
        Some("let original: Item = axiom")
    );
    assert!(env.bindings.documentation(&target).is_none());
}
