use super::*;

impl Project {
    fn expect_build_ok(&self) {
        let (status, events) = self.sync_build();
        assert_eq!(status, BuildStatus::Good);
        assert!(!events.is_empty());
    }
}

#[test]
fn invalid_file_updates_and_closes_preserve_existing_state() {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "theorem identity { true }");
    let invalid = PathBuf::from("/outside/not_source.txt");
    assert!(project
        .update_file(invalid.clone(), "theorem identity { true }", 1)
        .is_err());
    assert!(!project.open_files.contains_key(&invalid));
    project
        .open_files
        .insert(invalid.clone(), ("editor content".to_string(), 1));
    assert!(project.close_file(invalid.clone()).is_err());
    assert_eq!(project.open_files[&invalid].0, "editor content");
    assert_eq!(project.sync_build().0, BuildStatus::Good);
}

const FOO_AC: &str = r#"
// Imported by other tests
type Foo: axiom
type AlsoFoo: Foo
type NotFoo: axiom
let foo: Foo = axiom
define fooify(x: Foo) -> Foo { foo }
"#;

#[test]
fn test_named_module_cache_and_path() {
    let mut project = Project::new_mock();
    project.mock("/mock/foo.ac", FOO_AC);
    let first = project.load_module_by_name("foo").unwrap();
    assert_eq!(project.load_module_by_name("foo").unwrap(), first);
    assert!(matches!(
        project.get_module_by_ref(&ModuleRef::Name("foo".to_string())),
        Module::Ok(_)
    ));
    assert_eq!(
        project.path_from_module_id(first),
        Some(PathBuf::from("/mock/foo.ac"))
    );
}

#[test]
fn test_module_references_from_unsaved_paths() {
    let project = Project::new_mock();
    assert_eq!(
        project
            .module_ref_from_path(Path::new("/mock/folder/name.ac"))
            .unwrap(),
        ModuleRef::Name("folder.name".to_string())
    );
    assert_eq!(
        project
            .module_ref_from_path(Path::new("/outside/unsaved.ac"))
            .unwrap(),
        ModuleRef::File(PathBuf::from("/outside/unsaved.ac"))
    );
    for path in [
        "/mock",
        "/mock/file.txt",
        "/outside/file.txt",
        "/mock/invalid-name.ac",
    ] {
        assert!(
            project.module_ref_from_path(Path::new(path)).is_err(),
            "{}",
            path
        );
    }
    assert!(matches!(
        project.get_module_by_ref(&ModuleRef::Anonymous),
        Module::None
    ));
}

#[test]
fn test_reference_paths_and_unknown_module_ids() {
    let project = Project::new_mock();
    assert_eq!(
        project.path_from_module_ref(&ModuleRef::Name("nested.module".to_string())),
        Some(PathBuf::from("/mock/nested/module.ac"))
    );
    let file = PathBuf::from("/outside/unsaved.ac");
    assert_eq!(
        project.path_from_module_ref(&ModuleRef::File(file.clone())),
        Some(file)
    );
    assert_eq!(project.path_from_module_ref(&ModuleRef::Anonymous), None);
    assert_eq!(
        project.path_from_module_ref(&ModuleRef::Name("invalid-name".to_string())),
        None
    );
    assert_eq!(project.path_from_module_id(ModuleId::MAX), None);
}

#[test]
fn test_load_file_reference_and_anonymous_reference() {
    let mut project = Project::new_mock();
    let path = PathBuf::from("/outside/direct.ac");
    project
        .open_files
        .insert(path.clone(), ("theorem identity { true }".to_string(), 1));
    let reference = ModuleRef::File(path.clone());
    let id = project.load_module_by_ref(&reference).unwrap();
    assert_eq!(project.load_module_by_ref(&reference).unwrap(), id);
    assert!(project.get_env_by_ref(&reference).is_some());
    assert_eq!(project.path_from_module_id(id), Some(path));
    assert!(project.load_module_by_ref(&ModuleRef::Anonymous).is_err());
}

#[test]
fn test_basic_import() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock("/mock/main.ac", "from foo import Foo");
    p.expect_ok("main");
}

#[test]
fn test_direct_import_nonexistent() {
    let mut p = Project::new_mock();
    p.expect_load_err("main");
}

#[test]
fn test_indirect_import_nonexistent() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", "import nonexistent");
    p.expect_module_err("main");
}

#[test]
fn test_nonexistent_property() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock(
        "/mock/main.ac",
        r#"
        import foo
        let bar: foo.nonexistent = axiom
    "#,
    );
    p.expect_module_err("main");
}

#[test]
fn test_circular_imports() {
    let mut p = Project::new_mock();
    // Each mock edit starts discovery at the last file written. Load
    // from a explicitly to check the intended c -> a closing edge.
    p.mock("/mock/a.ac", "import b");
    p.mock("/mock/b.ac", "import c");
    p.mock("/mock/c.ac", "import a");
    p.drop_modules();
    p.expect_module_err("a");
    let cycles: Vec<_> = p
        .errors()
        .into_iter()
        .filter(|(_, e)| e.circular.is_some())
        .collect();
    assert_eq!(cycles.len(), 1);
    let (origin, error) = cycles[0];
    assert_eq!(
        p.modules[origin.index()].descriptor,
        ModuleRef::Name("c".into())
    );
    assert_eq!(
        p.modules[error.circular.unwrap().index()].descriptor,
        ModuleRef::Name("a".into())
    );
    assert!(error.message().contains("circular import of 'a'"));
}

#[test]
fn test_self_import() {
    let mut p = Project::new_mock();
    p.mock("/mock/a.ac", "import a");
    p.expect_module_err("a");
}

#[test]
fn test_import_from_subdir() {
    let mut p = Project::new_mock();
    p.mock("/mock/stuff/foo.ac", FOO_AC);
    p.mock("/mock/main.ac", "from stuff.foo import Foo");
    p.expect_ok("main");
}

#[test]
fn test_good_imported_types() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock(
        "/mock/main.ac",
        r#"
        from foo import Foo, AlsoFoo
        type MyFoo: AlsoFoo
        let x: Foo = axiom
        let y: MyFoo = axiom
        let z: Bool = (x = y)
    "#,
    );
    p.expect_ok("main");
}

#[test]
fn test_bad_imported_types() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock(
        "/mock/main.ac",
        r#"
        import foo
        type MyFoo: foo.NotFoo
        let x: foo.Foo = axiom
        let y: MyFoo = axiom
        let z: Bool = (x = y)
    "#,
    );
    p.expect_module_err("main");
}

#[test]
fn test_imported_constants() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock(
        "/mock/main.ac",
        r#"
        import foo
        let x: foo.Foo = axiom
        let y: foo.Foo = foo.foo
        let z: Bool = (x = y)
    "#,
    );
    p.expect_ok("main");
}

#[test]
fn test_building_project() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock(
        "/mock/main.ac",
        r#"
        import foo
        let new_foo: foo.Foo = axiom
        theorem goal { foo.fooify(new_foo) = foo.foo }
    "#,
    );
    p.load_module_by_name("foo").expect("loading foo failed");
    p.load_module_by_name("main").expect("loading main failed");
    p.add_target_by_name("foo");
    p.add_target_by_name("main");
    p.expect_build_ok();
}

#[test]
fn test_module_rejects_retired_solve_blocks() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", "let b: Bool = axiom\nsolve b by {\n}");
    p.expect_module_err("main");
}

#[test]
fn test_external_target_imports_library_and_builds() {
    let mut project = Project::new_mock();
    project.mock("/mock/foo.ac", FOO_AC);
    let outside_path = PathBuf::from("/outside/proof.ac");
    project
        .update_file(
            outside_path.clone(),
            "import foo\ntheorem identity { foo.foo = foo.foo }",
            1,
        )
        .unwrap();
    let reference = ModuleRef::File(outside_path.clone());
    assert!(project.open_files.contains_key(&outside_path));
    assert!(project.get_env_by_ref(&reference).is_some());
    project.expect_build_ok();
}

#[test]
fn test_prover_iteration_methods() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/nat.ac",
        r#"
        inductive Nat {
            0
            suc(Nat)
        }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from nat import Nat
        let x: Nat = axiom
        let y: Nat = axiom
        theorem goal(a: Nat) {
            a != x or a != y or x = y
        } by {
            if a = x {
                if a = y {
                    x = y
                }
                a != y or x = y
            }
            a != x or a != y or x = y
        }
        "#,
    );

    let env = p
        .get_env_by_ref(&ModuleRef::Name("main".to_string()))
        .unwrap();

    let mut fast_count = 0;
    let mut slow_count = 0;

    p.for_each_prover_slow(env, &mut |_, _| {
        slow_count += 1;
        true
    });

    p.for_each_prover_fast(env, &mut |_, _| {
        fast_count += 1;
        true
    });

    assert_eq!(fast_count, slow_count);

    // I could test more here. But do I need to?
}

#[test]
fn directory_modules_round_trip_through_nested_imports() {
    let mut project = Project::new_mock();
    project.mock("/mock/math/group/default.ac", "type Group: axiom");
    project.mock(
        "/mock/main.ac",
        "from math.group import Group\nlet x: Group = axiom",
    );
    project.expect_ok("main");
    let id = project.expect_ok("math.group");
    let path = Path::new("/mock/math/group/default.ac");
    assert_eq!(project.path_from_module_id(id).as_deref(), Some(path));
    assert_eq!(
        project.module_ref_from_path(path).unwrap(),
        ModuleRef::Name("math.group".into())
    );
    assert_eq!(
        project
            .module_ref_from_path(Path::new("/mock/default.ac"))
            .unwrap(),
        ModuleRef::Name("default".into())
    );
}

#[test]
fn a_second_editor_buffer_makes_a_module_ambiguous() {
    let mut project = Project::new_mock();
    project.mock("/mock/group.ac", "type Group: axiom");
    project.mock("/mock/group/default.ac", "type Group: axiom");
    let error = project.path_from_module_name("group").unwrap_err();
    assert!(error.to_string().contains("ambiguous"));
}

#[test]
fn typeclass_extensions_keep_their_source_across_imports() {
    let mut p = Project::new_mock();
    p.mock("/mock/addable.ac", "typeclass A: Addable {\n zero: A\n}");
    p.mock("/mock/extras.ac","from addable import Addable\nattributes A: Addable {\n define is_zero(self) -> Bool { self = A.zero }\n}");
    let body="inductive Item {\n item\n}\ninstance Item: Addable {\n let zero = Item.item\n}\ntheorem test { Item.item.is_zero }";
    p.mock(
        "/mock/consumer.ac",
        &format!("from addable import Addable\nimport extras\n{body}"),
    );
    let id = p.expect_ok("consumer");
    let extras = p.expect_ok("extras");
    let env = p.get_env_by_id(id).unwrap();
    let class = env.bindings.get_typeclass_for_name("Addable").unwrap();
    assert_eq!(
        env.bindings.typeclass_extension_owner(class, "is_zero"),
        Some(extras)
    );
    p.mock(
        "/mock/plain.ac",
        &format!("from addable import Addable\n{body}"),
    );
    p.expect_module_err("plain");
}

#[test]
fn imported_typeclass_diamonds_compare_declarations_not_import_paths() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", "typeclass A: Addable {\n zero: A\n}");
    for (module, value) in [("first", "true"), ("second", "false")] {
        p.mock(&format!("/mock/{module}.ac"), &format!("from base import Addable\nattributes A: Addable {{\n define helper(self) -> Bool {{ {value} }}\n}}"));
    }
    p.mock("/mock/left.ac", "import first");
    p.mock("/mock/right.ac", "import first");
    p.mock("/mock/shared.ac","import left\nimport right\nfrom base import Addable\ntheorem use_it<A: Addable>(a: A) { a.helper }");
    p.expect_ok("shared");
    p.mock("/mock/conflict.ac", "import left\nimport second");
    p.expect_module_err("conflict");
    assert!(p.errors().iter().any(|(_, e)| e
        .message()
        .contains("conflicting definitions of Addable.helper")));
}

#[test]
fn directory_entry_points_cannot_be_loaded_twice_by_name() {
    let mut project = Project::new_mock();
    project.mock("/mock/math/group/default.ac", "type Element: axiom");
    let id = project.expect_ok("math.group");
    let before = project.modules.len();
    let error = project
        .load_module_by_name("math.group.default")
        .unwrap_err();
    assert!(error.to_string().contains("import 'math.group'"));
    assert_eq!(project.modules.len(), before);
    assert_eq!(project.expect_ok("math.group"), id);

    // A real subdirectory named default is still a valid module.
    project.mock("/mock/other/default/default.ac", "type Item: axiom");
    project.expect_ok("other.default");
    project.mock("/mock/default.ac", "type Root: axiom");
    project.expect_ok("default");
}

#[test]
fn library_qualification_requires_a_dependency_even_when_already_loaded() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", "type Foo: axiom\nlet bar: Foo = axiom");
    p.expect_ok("foo");
    p.mock("/mock/other.ac", "let bad: lib(foo).Foo = lib(foo).bar");
    p.expect_module_err("other");
    p.mock("/mock/bridge.ac", "import foo");
    p.mock(
        "/mock/main.ac",
        "import bridge\nlet ok: lib(foo).Foo = lib(foo).bar",
    );
    p.expect_ok("main");
}

#[test]
fn library_qualifiers_require_one_module_path_and_a_member() {
    for invalid in [
        "lib",
        "lib.foo.bar",
        "lib(foo)",
        "lib(foo,foo).bar",
        "lib(true).bar",
        "lib(foo + foo).bar",
        "lib(foo()).bar",
        "lib(missing).bar",
        "lib<foo>.bar",
    ] {
        let mut p = Project::new_mock();
        p.mock("/mock/foo.ac", "let bar: Bool = axiom");
        p.mock(
            "/mock/main.ac",
            &format!("import foo\nlet value: Bool = {invalid}"),
        );
        p.expect_module_err("main");
    }
}

#[test]
fn retiring_a_completed_view_before_publication_discards_its_results() {
    let mut p = Project::new_mock();
    p.mock("/mock/main.ac", "theorem fine { true }");
    let mut builder = p.builder(|_| {});
    builder.bind(&p).run();
    assert!(builder.status.is_good());
    assert_eq!(builder.cache().unwrap().num_modules(), 1);
    p.stop_builds();
    p.update_build_cache(&mut builder);
    assert_eq!(p.cached_build().num_modules(), 0);
    p.allow_builds();
    assert!(p.sync_build_report().status.is_good());
    assert_eq!(p.cached_build().num_modules(), 1);
}

#[test]
fn from_import_binds_only_the_selected_names() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock("/mock/main.ac", "from foo import Foo\nlet foo: Bool = true\nfrom foo import AlsoFoo\nlet x: AlsoFoo = axiom");
    let id = p.expect_ok("main");
    let bindings = &p.get_env_by_id(id).unwrap().bindings;
    assert_eq!(bindings.direct_dependencies().len(), 1);
    assert!(bindings.module_named("foo").is_none());
    p.mock(
        "/mock/alias.ac",
        "from foo import Foo, foo\nlet x: Foo = foo",
    );
    p.expect_ok("alias");
}

#[test]
fn duplicate_type_imports_are_diagnostics() {
    for duplicate in [
        "from foo import Foo\nfrom foo import Foo",
        "from foo import Foo, Foo",
    ] {
        let mut project = Project::new_mock();
        project.mock("/mock/foo.ac", FOO_AC);
        project.mock("/mock/main.ac", duplicate);
        project.expect_ok("foo");
        project.expect_module_err("main");
    }
}

#[test]
fn duplicate_value_and_typeclass_imports_are_diagnostics() {
    for name in ["Magma", "flag"] {
        let mut p = Project::new_mock();
        p.mock(
            "/mock/foo.ac",
            "typeclass M: Magma {\n mul: (M, M) -> M\n}\nlet flag: Bool = true",
        );
        p.mock(
            "/mock/main.ac",
            &format!("from foo import {name}\nfrom foo import {name}"),
        );
        p.expect_ok("foo");
        p.expect_module_err("main");
        p.mock(
            "/mock/other.ac",
            "from foo import Magma\nfrom foo import flag",
        );
        p.expect_ok("other");
    }
}

#[test]
fn legacy_qualifiers_require_one_direct_import_and_yield_to_local_names() {
    let mut p = Project::new_mock();
    p.mock("/mock/foo.ac", FOO_AC);
    p.mock(
        "/mock/direct.ac",
        "from foo import Foo\nlet value: Foo = foo.foo",
    );
    p.expect_ok("direct");
    p.mock(
        "/mock/hidden.ac",
        "from direct import value\nlet v = foo.foo",
    );
    p.expect_module_err("hidden");
    p.mock(
        "/mock/shadow.ac",
        "from foo import Foo\nlet foo: Bool = true\nlet v: Foo = foo.foo",
    );
    p.expect_module_err("shadow");
    p.mock("/mock/other/foo.ac", "type Bar: axiom");
    p.mock(
        "/mock/conflict.ac",
        "from foo import Foo\nfrom other.foo import Bar\nlet v: Foo = foo.foo",
    );
    p.expect_module_err("conflict");
    p.mock(
        "/mock/explicit.ac",
        "from foo import Foo\nfrom other.foo import Bar\nlet v: Foo = lib(foo).foo",
    );
    p.expect_ok("explicit");
}

#[test]
fn mock_files_follow_the_project_source_root() {
    let mut project = Project::new_mock();
    project.src_dir = PathBuf::from("/workspace/lib");
    project.mock("/mock/nested/foo.ac", FOO_AC);
    let path = project.src_dir.join("nested").join("foo.ac");
    let id = project.load_module_by_name("nested.foo").unwrap();
    assert_eq!(project.path_from_module_id(id), Some(path.clone()));
    project.mock("/mock/nested/foo.ac", FOO_AC);
    assert_eq!(project.get_version(&path), Some(1));
    project.mock("/mocked/foo.ac", FOO_AC);
    assert!(project.has_version(&PathBuf::from("/mocked/foo.ac"), 0));
}

#[test]
fn external_mock_and_nested_module_keep_distinct_versions_and_urls() {
    let mut project = Project::new_mock();
    project.mock("/mock/nested/main.ac", FOO_AC);
    project.mock("/outside/main.ac", FOO_AC);
    let outside = PathBuf::from("/outside/main.ac");
    project.add_target_by_path(&outside).unwrap();
    let nested = ModuleRef::named("nested.main");
    let path = project.path_from_module_ref(&nested).unwrap();
    project
        .update_file(path.clone(), &format!("// edit\n{FOO_AC}"), 1)
        .unwrap();
    assert!(project.has_version(&path, 1));
    assert!(project.has_version(&outside, 0));
    let urls: Vec<_> = project.open_urls().collect();
    let a = project.url_from_module_ref(&nested).unwrap();
    let b = project
        .url_from_module_ref(&ModuleRef::File(outside))
        .unwrap();
    assert_ne!(a, b);
    assert!(urls.contains(&(a, 1)));
    assert!(urls.contains(&(b, 0)));
    project.expect_build_ok();
}

#[test]
fn specialize_imported_set_in_the_declaring_module() {
    let mut p = Project::new_mock();
    p.mock(
        "/mock/base.ac",
        r#"
        structure Set[T] {
            contains: T -> Bool
        }

        inductive Real {
            zero
            one
        }

        attributes Real {
            define lte(self, other: Real) -> Bool {
                self != Real.one or other != Real.zero
            }
        }
        "#,
    );
    p.mock(
        "/mock/main.ac",
        r#"
        from base import Set, Real

        attributes Set[Real] {
            define is_upper_bound(self, b: Real) -> Bool {
                forall(x: Real) {
                    self.contains(x) implies x <= b
                }
            }

            define has_upper_bound(self) -> Bool {
                exists(b: Real) {
                    self.is_upper_bound(b)
                }
            }
        }
        "#,
    );
    p.expect_ok("main");
}
