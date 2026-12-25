use super::*;

#[test]
fn imported_references_are_positioned_in_the_consumer() {
    let mut project = Project::new_mock();
    project.mock("/mock/foo.ac", "type Foo: axiom");
    project.mock(
        "/mock/main.ac",
        "// header\nfrom foo import Foo\nlet x: Foo = axiom",
    );
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert!(env.get_token_info(0, 3).is_none());
    assert!(env.get_token_info(1, 2).is_none());
    assert_eq!(env.get_token_info(1, 7).unwrap().to_string(), "module foo");
    assert!(env.get_token_info(1, 10).is_none());
    assert_eq!(env.get_token_info(1, 17).unwrap().to_string(), "type Foo");
    assert_eq!(env.get_token_info(2, 7).unwrap().text, "Foo");
}
#[test]
fn only_the_final_path_component_names_the_module() {
    let mut project = Project::new_mock();
    project.mock("/mock/stuff/foo.ac", "type Foo: axiom");
    project.mock("/mock/main.ac", "import stuff.foo");
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert!(env.get_token_info(0, 7).is_none());
    assert!(env.get_token_info(0, 12).is_none());
    assert_eq!(env.get_token_info(0, 13).unwrap().to_string(), "module foo");
    let (_, _, info) = env.find_token(Position::new(0, 13)).unwrap();
    assert_eq!(project.hover_label(env, info).unwrap(), "module stuff.foo");
    assert!(env.get_token_info(0, 16).is_none());
}
#[test]
fn imported_values_keep_their_defining_module() {
    let mut project = Project::new_mock();
    project.mock("/mock/foo.ac", "type Foo: axiom\nlet item: Foo = axiom");
    project.mock("/mock/main.ac", "from foo import Foo, item");
    let owner = project.expect_ok("foo");
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert!(env.get_token_info(0, 19).is_none());
    let value = env.get_token_info(0, 22).unwrap().value().unwrap();
    assert_eq!(value.constant_name().unwrap().module_id, owner);
}
#[test]
fn proof_header_and_body_references_select_distinct_environments() {
    use tower_lsp::lsp_types::Position;
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "theorem identity(p: Bool) { p implies p } by {\n p\n}",
    );
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    let (outer, _, annotation) = env.find_token(Position::new(0, 21)).unwrap();
    assert!(std::ptr::eq(outer, env));
    assert_eq!(annotation.text, "Bool");
    let (inner, span, arg) = env.find_token(Position::new(1, 1)).unwrap();
    assert!(!std::ptr::eq(outer, inner));
    assert_eq!(arg.text, "p");
    assert_eq!(span.end, Position::new(1, 2));
    assert!(env.find_token(span.end).is_none());
}
#[test]
fn hover_uses_half_open_ranges_and_ignores_non_references() {
    let mut p = Project::new_mock();
    p.mock("/mock/nat.ac", "inductive Nat {\n 0\n suc(Nat)\n}");
    p.mock(
        "/mock/main.ac",
        "from nat import Nat\nlet one: Nat = Nat.suc(Nat.0)",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    for (line, col, start, end) in [
        (0, 6, 5, 8),
        (0, 18, 16, 19),
        (1, 20, 19, 22),
        (1, 27, 27, 28),
    ] {
        let span = p.hover(env, line, col).unwrap().range.unwrap();
        assert_eq!(span.start, Position::new(line, start));
        assert_eq!(span.end, Position::new(line, end));
    }
    for (line, col) in [
        (0, 2),
        (0, 8),
        (0, 9),
        (1, 18),
        (1, 22),
        (1, 26),
        (1, 28),
        (1, 50),
    ] {
        assert!(p.hover(env, line, col).is_none());
    }
}
fn label(p: &Project, env: &Environment, line: u32, col: u32) -> String {
    let (scope, _, info) = env.find_token(Position::new(line, col)).unwrap();
    let expected = p.hover_label(scope, info).unwrap();
    let hover = p.hover(env, line, col).unwrap();
    let signature = match hover.contents {
        HoverContents::Scalar(value) => value,
        HoverContents::Array(values) => values.into_iter().next().unwrap(),
        _ => panic!("expected an Acorn signature"),
    };
    let MarkedString::LanguageString(code) = signature else {
        panic!("missing signature")
    };
    assert_eq!(code.language, "acorn");
    assert_eq!(code.value, expected);
    code.value
}

#[test]
fn hover_renders_formals_after_the_signature_scope_is_gone() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "define equals<T>(x: T, y: T) -> Bool { x = y }\nlet same = equals(true, true)",
    );
    let module = p.expect_ok("main");
    let env = p.get_env_by_id(module).unwrap();
    assert_eq!(label(&p, env, 0, 20), "type T");
    assert_eq!(label(&p, env, 0, 39), "x: T");
    assert_eq!(label(&p, env, 1, 11), "equals: (T, T) -> Bool");
}
#[test]
fn hover_labels_generic_type_constructors_as_types() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "inductive Box<T> {\n wrap(T)\n}\nlet boxed: Box<Bool> = axiom",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(label(&p, env, 3, 11), "type Box[T]");
    assert_eq!(label(&p, env, 3, 15), "type Bool");
}
#[test]
fn inference_keeps_each_qualified_argument_reference() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac","inductive Nat {\n 0\n}\ndefine equals<T>(x: T, y: T) -> Bool { x = y }\nlet same = equals(Nat.0, Nat.0)");
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    for start in [18, 25] {
        assert_eq!(label(&p, env, 4, start), "type Nat");
        assert!(p.hover(env, 4, start + 3).is_none());
        assert_eq!(label(&p, env, 4, start + 4), "Nat.0: Nat");
    }
}
#[test]
fn documentation_lines_preserve_source_positions_and_proof_nodes() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac","/// A type.\ntype Nat: axiom\n/// A value.\nlet x: Nat = axiom\n/// Another.\nlet y: Nat = x");
    p.mock(
        "/mock/plain.ac",
        "type Nat: axiom\nlet x: Nat = axiom\nlet y: Nat = x",
    );
    let id = p.expect_ok("main");
    let plain = p.expect_ok("plain");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(env.nodes.len(), p.get_env_by_id(plain).unwrap().nodes.len());
    for line in [0, 2, 4] {
        assert!(p.hover(env, line, 5).is_none());
    }
    assert_eq!(env.find_token(Position::new(5, 13)).unwrap().2.text, "x");
    assert_eq!(env.last_line(), 5);
}
fn documented(p: &Project, env: &Environment, line: u32, column: u32) -> (String, String) {
    let hover = p.hover(env, line, column).unwrap();
    let HoverContents::Array(parts) = hover.contents else {
        panic!("missing docs at {line}:{column}")
    };
    let [MarkedString::LanguageString(code), MarkedString::LanguageString(docs), ..] =
        parts.as_slice()
    else {
        panic!("unexpected hover {parts:?}")
    };
    assert_eq!(code.language, "acorn");
    assert_eq!(docs.language, "plaintext");
    (code.value.clone(), docs.value.clone())
}

#[test]
fn imported_constant_docs_follow_identity_across_matching_names() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/left.ac",
        "/// Left\n/// [example](file:///tmp)\nlet flag: Bool = axiom",
    );
    p.mock("/mock/right.ac", "/// Right\nlet flag: Bool = axiom");
    p.mock(
        "/mock/main.ac",
        "import left\nimport right\nlet both = left.flag and right.flag",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 2, 16).1, "Left\n[example](file:///tmp)");
    assert_eq!(documented(&p, env, 2, 31).1, "Right");
}
#[test]
fn generic_and_numeric_members_retain_their_own_documentation() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", "type Nat: axiom\nclass Nat {\n /// The origin\n let 0: Nat = axiom\n}\n/// Equality\ndefine equals<T>(x: T, y: T) -> Bool { x = y }\nlet same = equals(Nat.0, Nat.0)");
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 7, 11).1, "Equality");
    for col in [22, 29] {
        assert_eq!(
            documented(&p, env, 7, col),
            ("Nat.0: Nat".into(), "The origin".into())
        );
    }
}
#[test]
fn generic_and_concrete_type_documentation_excludes_generated_members() {
    let mut p = Project::new_mock();
    p.mock("/mock/types.ac","/// An element\ntype Item: axiom\n/// A container\ninductive Box<T> {\n wrap(T)\n}\n/// A record\nstructure Pair {\n left: Item\n right: Item\n}");
    p.mock(
        "/mock/main.ac",
        "from types import Item, Box, Pair\nlet boxed: Box<Item> = axiom\nlet pair: Pair = axiom",
    );
    let types_id = p.expect_ok("types");
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 1, 11).1, "A container");
    assert_eq!(documented(&p, env, 1, 15).1, "An element");
    assert_eq!(documented(&p, env, 2, 10).1, "A record");
    let owner = p.get_env_by_id(types_id).unwrap();
    assert!(owner
        .bindings
        .documentation(&crate::names::LocalName::attribute("Box", "wrap"))
        .is_none());
}
#[test]
fn typeclass_docs_resolve_in_instance_headers_and_imported_bounds() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/classes.ac",
        "/// Supplies zero\ntypeclass Z: HasZero {\n 0: Z\n}",
    );
    p.mock("/mock/main.ac","from classes import HasZero\n/// Naturals\ninductive Nat {\n 0\n}\ninstance Nat: HasZero {\n let 0 = Nat.0\n}\ntheorem keep<Z: HasZero>(a: Z) { a = a }");
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 5, 9).1, "Naturals");
    for (line, col) in [(0, 20), (5, 14), (8, 16)] {
        assert_eq!(
            documented(&p, env, line, col),
            ("typeclass HasZero".into(), "Supplies zero".into())
        );
    }
}

#[test]
fn proof_local_names_render_in_source_spelling_with_scoped_docs() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac","theorem keep(p: Bool) { p implies p } by {\n /// Saved hypothesis\n let saved: Bool = p and true\n saved implies saved\n}");
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(label(&p, env, 0, 24), "p: Bool");
    assert_eq!(label(&p, env, 2, 19), "p: Bool");
    assert_eq!(
        documented(&p, env, 3, 1),
        ("saved: Bool".into(), "Saved hypothesis".into())
    );
}

#[test]
fn witness_annotations_resolve_the_declared_type_in_the_loaded_module() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "type Nat: axiom\nlet m: Nat satisfy {\n m = m\n}",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(label(&p, env, 1, 8), "type Nat");
    assert_eq!(label(&p, env, 2, 1), "m: Nat");
    assert!(p.hover(env, 1, 10).is_none());
}

#[test]
fn module_preamble_and_first_declaration_have_distinct_docs() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/data.ac",
        "/// Module\n/// Second line\n\n/// Element\ntype Item: axiom",
    );
    p.mock("/mock/main.ac", "from data import Item");
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 0, 6).1, "Module\nSecond line");
    assert_eq!(documented(&p, env, 0, 17).1, "Element");
    assert!(env.child(1, false).module_docs().is_none());
}

#[test]
fn imported_types_and_values_show_their_own_documentation() {
    let mut p = Project::new_mock();
    p.mock("/mock/data.ac","/// Module\n\n/// Enumeration\ninductive Item {\n first\n}\n/// Reflexive\nlet same = (Item.first = Item.first)");
    p.mock(
        "/mock/main.ac",
        "from data import Item, same\nlet use_it = same",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 0, 17).1, "Enumeration");
    assert_eq!(documented(&p, env, 0, 23).1, "Reflexive");
    assert_eq!(documented(&p, env, 1, 13).1, "Reflexive");
    assert!(p.hover(env, 0, 21).is_none());
}

#[test]
fn documentation_follows_a_generic_function_through_a_reexport() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/source.ac",
        "/// Original generic\ndefine identity<T>(x: T) -> T { x }",
    );
    p.mock("/mock/exported.ac", "from source import identity");
    p.mock(
        "/mock/main.ac",
        "from exported import identity\nlet accepted = identity(true)",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 0, 21).1, "Original generic");
    assert_eq!(documented(&p, env, 1, 15).1, "Original generic");
}

fn destination(p: &Project, env: &Environment, line: u32, col: u32) -> Option<String> {
    let HoverContents::Array(parts) = p.hover(env, line, col).unwrap().contents else {
        return None;
    };
    match parts.last()? {
        MarkedString::String(link) => Some(link.clone()),
        _ => None,
    }
}

#[test]
fn hover_links_point_to_the_declaring_module() {
    let mut p = Project::new_mock();
    p.mock("/mock/other.ac", "/// Entity\ntype Item: axiom");
    p.mock(
        "/mock/main.ac",
        "from other import Item\nlet x: Item = axiom\nlet flag: Bool = true",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(
        destination(&p, env, 1, 7).as_deref(),
        Some(if cfg!(windows) {
            "[Go to Item](file:///C:/mock/other.ac#2,6)"
        } else {
            "[Go to Item](file:///mock/other.ac#2,6)"
        })
    );
    assert_eq!(destination(&p, env, 2, 10), None);
    let site = p.definition_location(env, 1, 7).unwrap();
    assert_eq!(
        site.uri,
        p.url_from_module_ref(&ModuleRef::named("other")).unwrap()
    );
    assert_eq!(site.range.start, Position::new(1, 5));
    assert_eq!(site.range.end, Position::new(1, 9));
    assert!(p.definition_location(env, 2, 10).is_none());
    assert!(p.definition_location(env, 1, 11).is_none());
}

#[test]
fn theorem_link_selects_its_name_after_the_keyword() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "theorem identity(p: Bool) { p = p }\nlet check = identity(true)",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(
        destination(&p, env, 1, 12).as_deref(),
        Some(if cfg!(windows) {
            "[Go to identity](file:///C:/mock/main.ac#1,9)"
        } else {
            "[Go to identity](file:///mock/main.ac#1,9)"
        })
    );
    let site = p.definition_location(env, 1, 12).unwrap();
    assert_eq!(
        site.uri,
        p.url_from_module_ref(&ModuleRef::named("main")).unwrap()
    );
    assert_eq!(site.range.start, Position::new(0, 8));
}

const METHOD_CALL: &str="inductive Item {\n item\n}\nattributes Item {\n /// Test a flag.\n define check(self, flag: Bool) -> Bool { flag }\n}\nlet result = Item.item.check(true)";
#[test]
fn a_receiver_call_indexes_the_method_token_separately() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", METHOD_CALL);
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    let method = env.get_token_info(7, 24).unwrap();
    assert_eq!(method.text, "check");
    assert_eq!(label(&p, env, 7, 24), "Item.check: (Item, Bool) -> Bool");
    let range = p.hover(env, 7, 24).unwrap().range.unwrap();
    assert_eq!((range.start.character, range.end.character), (23, 28));
    assert_eq!(env.get_token_info(7, 19).unwrap().text, "item");
}

#[test]
fn bound_calls_keep_the_method_comment_and_declaration_link() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", METHOD_CALL);
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    assert_eq!(documented(&p, env, 7, 24).1, "Test a flag.");
    assert!(destination(&p, env, 7, 24)
        .unwrap()
        .ends_with("main.ac#6,9)"));
}

const CLASS_CALL: &str = "typeclass T: Thing {\n item: T\n}\nattributes T: Thing {\n /// Check for the distinguished element.\n define is_item(self) -> Bool { self = T.item }\n}\ninductive Item {\n item\n}\ninstance Item: Thing\nlet found = Item.item.is_item";

#[test]
fn hover_follows_the_provided_method_to_its_documentation() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", CLASS_CALL);
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    let (signature, doc) = documented(&p, env, 11, 23);
    assert_eq!(signature, "Item.is_item: Item -> Bool");
    assert_eq!(doc, "Check for the distinguished element.");
    assert!(destination(&p, env, 11, 23)
        .unwrap()
        .contains("main.ac#6,9"));
}

#[test]
fn generic_calls_show_the_local_representative_and_the_original_comment() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        &format!("{CLASS_CALL}\ntheorem goal<A: Thing>(a: A) {{ a.is_item }}"),
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    let (signature, doc) = documented(&p, env, 12, 34);
    assert_eq!(signature, "A.is_item: A -> Bool");
    assert_eq!(doc, "Check for the distinguished element.");
    assert_eq!(destination(&p, env, 12, 34), destination(&p, env, 11, 23));
}

#[test]
fn a_reexport_preserves_documentation_for_the_type_and_its_direct_methods() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/base.ac",
        "/// An item.\ntype Item: axiom\nattributes Item {\n /// Direct.\n let flag = true\n}",
    );
    project.mock("/mock/bridge.ac", "from base import Item");
    project.mock(
        "/mock/main.ac",
        "from bridge import Item\nlet test = Item.flag",
    );
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    assert_eq!(documented(&project, env, 1, 16).1, "Direct.");
    let mut page = Vec::new();
    crate::doc_generator::DocGenerator::new(&project)
        .document_type("main", "Item", &mut page)
        .unwrap();
    assert_eq!(page, b"# Item\n\n```acorn\ntype Item: axiom\n```\n\nAn item.\n\n## flag\n\n```acorn\nlet flag = true\n```\n\nDirect.\n");
}

#[test]
fn hover_follows_a_reexport_to_the_module_that_added_the_method() {
    let mut project = Project::new_mock();
    project.mock("/mock/base.ac", "type Item: axiom");
    project.mock("/mock/extra.ac", "from base import Item\nattributes Item {\n /// From the extension.\n define flag(self) -> Bool { true }\n}");
    project.mock("/mock/bridge.ac", "from extra import Item");
    project.mock(
        "/mock/main.ac",
        "from bridge import Item\nlet x: Item = axiom\nlet test = x.flag",
    );
    let id = project.expect_ok("main");
    let env = project.get_env_by_id(id).unwrap();
    assert_eq!(documented(&project, env, 2, 14).1, "From the extension.");
    let hover = project.hover(env, 2, 14).unwrap();
    assert!(format!("{:?}", hover.contents).contains("extra.ac"));
}

#[test]
fn hover_distinguishes_a_declaration_from_its_inferred_signature() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/main.ac",
        "/// A flag.\nlet flag: Bool = axiom\nlet another = flag",
    );
    let id = p.expect_ok("main");
    let env = p.get_env_by_id(id).unwrap();
    let HoverContents::Array(parts) = p.hover(env, 2, 15).unwrap().contents else {
        panic!("expected declaration")
    };
    let [MarkedString::LanguageString(sig), MarkedString::LanguageString(docs), MarkedString::LanguageString(source), MarkedString::String(link)] =
        parts.as_slice()
    else {
        panic!("{parts:?}")
    };
    assert_eq!(sig.value, "flag: Bool");
    assert_eq!(docs.language, "plaintext");
    assert_eq!(source.language, "acorn");
    assert_eq!(source.value, "let flag: Bool = axiom");
    assert!(link.contains("main.ac#2,5"));
}

#[test]
fn diagnostic_paths_are_relative_only_inside_the_library() {
    let p = Project::new_mock();
    assert_eq!(
        p.display_path(&ModuleRef::Name("detail.foo".into())),
        std::path::Path::new("detail")
            .join("foo.ac")
            .display()
            .to_string()
    );
    assert_eq!(
        p.display_path(&ModuleRef::File("/mock-other/item.ac".into())),
        "/mock-other/item.ac"
    );
}
