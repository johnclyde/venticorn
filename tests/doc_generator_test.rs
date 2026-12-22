use venticorn::doc_generator::DocGenerator;
use venticorn::project::Project;

// Check prose and heading order independently of the declaration snippets.
fn prose(page: impl AsRef<[u8]>) -> String {
    let text = std::str::from_utf8(page.as_ref()).unwrap();
    let mut result = String::new();
    let mut lines = text.split_inclusive('\n');
    while let Some(line) = lines.next() {
        if line == "```acorn\n" {
            assert!(lines.by_ref().any(|line| line == "```\n"));
            if lines.clone().next() == Some("\n") {
                lines.next();
            } else {
                result.pop();
            }
        } else {
            result.push_str(line);
        }
    }
    result
}

#[test]
fn direct_members_are_sorted_and_separate_from_instances() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/item.ac",
        "type Item: axiom
attributes Item {
    let second = true
    /// First in order.
    let first = false
}
typeclass T: Flag {
    flag: Bool
}
instance Item: Flag {
    let flag = true
}",
    );
    project.expect_ok("item");
    let generator = DocGenerator::new(&project);
    let mut bytes = Vec::new();
    generator.document_type("item", "Item", &mut bytes).unwrap();
    assert_eq!(
        prose(bytes),
        "# Item\n\n## first\n\nFirst in order.\n\n## second\n"
    );
    for (module, name) in [("other", "Item"), ("item", "Absent"), ("item", "Bool")] {
        let mut empty = Vec::new();
        assert!(generator.document_type(module, name, &mut empty).is_err());
        assert!(empty.is_empty());
    }
}

use std::fs;
use std::path::PathBuf;

struct OutputDir(PathBuf);

impl OutputDir {
    fn new() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("venticorn_docs_{}_{id}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::write(root.join("_category_.json"), "{}").unwrap();
        Self(root)
    }
}

impl Drop for OutputDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn top_level_pages_ignore_aliases_and_private_dependencies() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    project.mock("/mock/detail/inner.ac", "type Internal: axiom");
    project.mock(
        "/mock/item.ac",
        "import detail.inner\ntype Item: axiom\ntype Alias: Item",
    );
    project.expect_ok("item");
    let generator = DocGenerator::new(&project);
    assert!(generator.generate(root.0.join("missing")).is_err());
    assert_eq!(generator.generate(&root.0).unwrap(), 1);
    assert!(root.0.join("Item.md").is_file());
    assert!(!root.0.join("Alias.md").exists());
    assert!(!root.0.join("Internal.md").exists());
    assert!(generator.generate(root.0.join("Item.md")).is_err());
}

#[test]
fn conflicting_pages_are_reported_before_writing() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    project.mock("/mock/beta.ac", "type Item: axiom");
    project.mock("/mock/alpha.ac", "type Earlier: axiom\ntype Item: axiom");
    let err = DocGenerator::new(&project).generate(&root.0).unwrap_err();
    assert!(err.to_string().contains("Item in alpha and beta"), "{err}");
    assert!(!root.0.join("Earlier.md").exists());
}

#[test]
fn only_the_matching_public_import_documents_a_nested_type() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    project.mock(
        "/mock/detail/inner.ac",
        "/// Original declaration.\ntype MyItem: axiom",
    );
    project.mock("/mock/client.ac", "from detail.inner import MyItem");
    project.expect_ok("client");
    assert_eq!(DocGenerator::new(&project).generate(&root.0).unwrap(), 0);
    project.mock("/mock/my_item.ac", "from detail.inner import MyItem");
    project.expect_ok("my_item");
    assert_eq!(DocGenerator::new(&project).generate(&root.0).unwrap(), 1);
    assert_eq!(
        prose(fs::read(root.0.join("MyItem.md")).unwrap())
            .lines()
            .nth(2),
        Some("Original declaration.")
    );
}

#[test]
fn require_a_category_file_even_in_an_existing_directory() {
    let root = OutputDir::new();
    let path = root.0.join("_category_.json");
    fs::remove_file(&path).unwrap();
    let project = Project::new_mock();
    for _ in 0..2 {
        let error = DocGenerator::new(&project).generate(&root.0).unwrap_err();
        assert!(error.to_string().contains("_category_.json"));
        if !path.exists() {
            fs::create_dir(&path).unwrap();
        }
    }
}

#[test]
fn regeneration_preserves_manual_pages_copies_and_local_edits() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    project.mock(
        "/mock/item.ac",
        "type Item: axiom\ntype Old: axiom\ntype Edited: axiom",
    );
    let generator = DocGenerator::new(&project);
    let generate = || generator.generate(&root.0).unwrap();
    assert_eq!(generate(), 3);
    let page = root.0.join("Item.md");
    let original = fs::read(&page).unwrap();
    assert_eq!(generate(), 3);
    assert_eq!(fs::read(&page).unwrap(), original);
    fs::copy(&page, root.0.join("Copy.md")).unwrap();
    fs::write(root.0.join("notes.md"), "mine").unwrap();
    let edited = root.0.join("Edited.md");
    let changed = format!("notes\n{}", fs::read_to_string(&edited).unwrap());
    fs::write(&edited, &changed).unwrap();

    let mut next = Project::new_mock();
    next.mock(
        "/mock/item.ac",
        "type Item: axiom\nattributes Item {\n let ready = true\n}",
    );
    assert_eq!(DocGenerator::new(&next).generate(&root.0).unwrap(), 1);
    assert!(fs::read_to_string(&page).unwrap().contains("## ready"));
    assert!(!root.0.join("Old.md").exists());
    assert_eq!(fs::read_to_string(edited).unwrap(), changed);
    assert_eq!(fs::read_to_string(root.0.join("notes.md")).unwrap(), "mine");
    assert_eq!(fs::read(root.0.join("Copy.md")).unwrap(), original);
    assert_eq!(
        fs::read_to_string(root.0.join("_category_.json")).unwrap(),
        "{}"
    );
}

#[test]
fn a_manual_page_blocks_the_entire_update() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", "type Earlier: axiom\ntype Item: axiom");
    let page = root.0.join("Item.md");
    fs::write(&page, "handwritten").unwrap();
    let generator = DocGenerator::new(&project);
    assert!(generator.generate(&root.0).is_err());
    assert_eq!(fs::read_to_string(&page).unwrap(), "handwritten");
    assert!(!root.0.join("Earlier.md").exists());
    #[cfg(unix)]
    {
        fs::remove_file(&page).unwrap();
        std::os::unix::fs::symlink("absent", &page).unwrap();
        assert!(generator.generate(&root.0).is_err());
        assert!(page.is_symlink());
        assert!(!root.0.join("Earlier.md").exists());
    }
}

fn cli(root: &OutputDir, args: &[&str]) -> std::process::Output {
    std::process::Command::new(env!("CARGO_BIN_EXE_venticorn"))
        .env("VENTICORN_LIBRARY", root.0.join("lib"))
        .current_dir(&root.0)
        .arg("--doc-root")
        .arg(&root.0)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn cli_loads_sources_and_rejects_incompatible_modes_and_broken_sources() {
    let root = OutputDir::new();
    let library = root.0.join("lib");
    fs::create_dir(&library).unwrap();
    let source = library.join("item.ac");
    fs::write(&source, "type Item: axiom").unwrap();
    for args in [
        &["item"][..],
        &["--cache"],
        &["--line", "1"],
        &["--extension-root", "."],
        &["--version"],
    ] {
        assert_eq!(cli(&root, args).status.code(), Some(2));
    }
    let ok = cli(&root, &[]);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let page = root.0.join("Item.md");
    assert!(String::from_utf8_lossy(&ok.stderr).contains("warning: no doc comments for 'Item'"));
    let previous = fs::read(&page).unwrap();
    fs::write(&source, "type Item: Missing").unwrap();
    let error = cli(&root, &[]);
    assert_eq!(error.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&error.stderr).contains("item.ac"));
    assert_eq!(fs::read(&page).unwrap(), previous);
}

#[test]
fn cli_counts_public_pages_after_loading_nested_sources() {
    let root = OutputDir::new();
    let library = root.0.join("lib");
    fs::create_dir_all(library.join("item")).unwrap();
    fs::write(
        library.join("item/inner.ac"),
        "type Item: axiom\ntype Hidden: axiom",
    )
    .unwrap();
    fs::write(
        library.join("item/default.ac"),
        "from item.inner import Item",
    )
    .unwrap();
    fs::write(
        library.join("user.ac"),
        "from item import Item\ntype Other: axiom",
    )
    .unwrap();
    for _ in 0..2 {
        let output = cli(&root, &[]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let message = String::from_utf8(output.stdout).unwrap();
        assert!(message.contains("Generated 2 reference pages"), "{message}");
        assert!(root.0.join("Item.md").is_file());
        assert!(root.0.join("Other.md").is_file());
        assert!(!root.0.join("Hidden.md").exists());
    }
}

#[test]
fn numeric_literals_do_not_crowd_out_named_members() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/nat.ac",
        "type Nat: axiom
attributes Nat {
    let 0: Nat = axiom
    let 1: Nat = axiom
    let base2: Nat = axiom
}",
    );
    project.expect_ok("nat");
    let mut page = Vec::new();
    DocGenerator::new(&project)
        .document_type("nat", "Nat", &mut page)
        .unwrap();
    assert_eq!(prose(page), "# Nat\n\n## base2\n");
}

#[test]
fn datatype_descriptions_keep_paragraphs_before_the_constructor_list() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/container.ac",
        "/// A container.\n///\n/// Holds one value.\ninductive Box<T> {\n wrap(T)\n}",
    );
    project.expect_ok("container");
    let mut page = Vec::new();
    DocGenerator::new(&project)
        .document_type("container", "Box", &mut page)
        .unwrap();
    assert_eq!(
        prose(page),
        "# Box\n\nA container.\n\nHolds one value.\n\n## wrap\n"
    );
}

#[test]
fn identical_names_in_different_modules_keep_their_own_descriptions() {
    let mut project = Project::new_mock();
    for (module, description) in [("left", "First"), ("right", "Second")] {
        project.mock(
            &format!("/mock/{module}.ac"),
            &format!("/// {description}\ntype Item: axiom"),
        );
    }
    let generator = DocGenerator::new(&project);
    for (module, description) in [("left", "First"), ("right", "Second")] {
        let mut page = Vec::new();
        generator.document_type(module, "Item", &mut page).unwrap();
        assert_eq!(prose(page), format!("# Item\n\n{description}\n"));
    }
}

#[test]
fn only_visible_extensions_contribute_their_own_documentation() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/detail/base.ac",
        "type Item: axiom\nattributes Item {\n /// Native.\n let last = true\n}",
    );
    project.mock(
        "/mock/detail/extra.ac",
        "from detail.base import Item\nattributes Item {\n /// Extension.\n let first = false\n}",
    );
    project.mock("/mock/item.ac", "from detail.extra import Item");
    project.mock("/mock/plain.ac", "from detail.base import Item");
    project.expect_ok("item");
    project.expect_ok("plain");
    let generator = DocGenerator::new(&project);
    let mut plain = Vec::new();
    generator
        .document_type("plain", "Item", &mut plain)
        .unwrap();
    assert_eq!(prose(plain), "# Item\n\n## last\n\nNative.\n");
    let mut full = Vec::new();
    generator.document_type("item", "Item", &mut full).unwrap();
    assert_eq!(
        prose(full),
        "# Item\n\n## first\n\nExtension.\n\n## last\n\nNative.\n"
    );
}

#[test]
fn interfaces_include_inherited_requirements_laws_and_visible_extensions() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    let source = "typeclass B: Base {\n    /// The flag.\n    flag: Bool\n    /// Its law.\n    law {\n        B.flag\n    }\n}";
    let parsed = venticorn::statement::Statement::parse_str(source).unwrap();
    assert_eq!(parsed.to_string(), source);
    project.mock("/mock/detail/base.ac", source);
    project.expect_ok("detail.base");
    project.mock("/mock/detail/extended.ac", "from detail.base import Base\nattributes B: Base {\n /// Available by import.\n let extra = true\n}");
    project.mock("/mock/main.ac", "from detail.extended import Base\n/// A stronger class.\ntypeclass C: Child extends Base {\n /// Detached.\n\n own: Bool\n}");
    project.expect_ok("main");
    let generator = DocGenerator::new(&project);
    let mut page = Vec::new();
    generator
        .document_typeclass("main", "Child", &mut page)
        .unwrap();
    assert!(std::str::from_utf8(&page)
        .unwrap()
        .contains("## flag\n\n```acorn\nflag: Bool\n```\n\nThe flag."));
    assert!(std::str::from_utf8(&page)
        .unwrap()
        .contains("## law\n\n```acorn\nlaw {\n    B.flag\n}\n```\n\nIts law."));
    assert_eq!(prose(page), "# Child\n\nA stronger class.\n\n## extra\n\nAvailable by import.\n\nInherited from Base.extra.\n\n## flag\n\nThe flag.\n\nInherited from Base.flag.\n\n## law\n\nIts law.\n\nInherited from Base.law.\n\n## own\n");
    assert_eq!(generator.generate(&root.0).unwrap(), 1);
    assert!(root.0.join("Child.md").exists());
}

#[test]
fn type_and_interface_conflicts_are_checked_together() {
    let root = OutputDir::new();
    let mut project = Project::new_mock();
    project.mock("/mock/alpha.ac", "type Item: axiom");
    project.mock("/mock/beta.ac", "typeclass T: Item {\n flag: Bool\n}");
    let error = DocGenerator::new(&project).generate(&root.0).unwrap_err();
    assert!(
        error.to_string().contains("Item in alpha and beta"),
        "{error}"
    );
    assert!(!root.0.join("Item.md").exists());
}

#[test]
fn a_matching_public_module_can_enrich_the_same_top_level_definition() {
    // Exercise both lexical discovery orders.
    for base in ["base", "real_base"] {
        let root = OutputDir::new();
        let mut project = Project::new_mock();
        project.mock(
            &format!("/mock/{base}.ac"),
            "/// A real number.\ntype Real: axiom",
        );
        project.mock(
            "/mock/real.ac",
            &format!("from {base} import Real\nattributes Real {{\n let extra = true\n}}"),
        );
        project.expect_ok("real");
        assert_eq!(DocGenerator::new(&project).generate(&root.0).unwrap(), 1);
        let page = fs::read_to_string(root.0.join("Real.md")).unwrap();
        assert!(prose(page).starts_with("# Real\n\nA real number.\n\n## extra\n"));
    }
}

#[test]
fn markdown_indentation_and_hard_breaks_survive_generation() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "/// Example  \n///\n///     code\ntypeclass F: Flag {\n ///\tTabbed  \n flag: Bool\n}",
    );
    project.expect_ok("main");
    let mut page = Vec::new();
    DocGenerator::new(&project)
        .document_typeclass("main", "Flag", &mut page)
        .unwrap();
    assert_eq!(
        prose(page),
        "# Flag\n\nExample  \n\n    code\n\n## flag\n\n\tTabbed  \n"
    );
}

#[test]
fn source_links_follow_the_declaration_and_require_a_known_public_root() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/detail/base/default.ac",
        "type Item: axiom\ntypeclass F: Flag {\n flag: Bool\n}",
    );
    project.mock("/mock/main.ac", "from detail.base import Item, Flag");
    project.expect_ok("main");
    let mut local = Vec::new();
    DocGenerator::new(&project)
        .document_type("main", "Item", &mut local)
        .unwrap();
    assert!(!String::from_utf8(local).unwrap().contains("https://"));
    let generator = DocGenerator::new(&project).with_source_base("https://example.org/library/");
    let mut item = Vec::new();
    let mut flag = Vec::new();
    generator.document_type("main", "Item", &mut item).unwrap();
    generator
        .document_typeclass("main", "Flag", &mut flag)
        .unwrap();
    for page in [item, flag] {
        let text = String::from_utf8(page).unwrap();
        assert!(
            text.contains("[Source](https://example.org/library/detail/base/default.ac)\n\n---"),
            "{text}"
        );
        assert!(!text.contains("/mock/"));
    }
}

#[test]
fn code_fences_delimit_declarations_even_when_comments_contain_backticks() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "typeclass F: Flag {\n /// A ``` example.\n flag: Bool\n}",
    );
    project.expect_ok("main");
    let mut page = Vec::new();
    DocGenerator::new(&project)
        .document_typeclass("main", "Flag", &mut page)
        .unwrap();
    let text = String::from_utf8(page).unwrap();
    assert!(text.contains("````acorn\ntypeclass F: Flag {"), "{text}");
    assert!(text.contains("}\n````\n\n## flag"), "{text}");
}

#[test]
fn generated_constructor_is_not_a_separate_section() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/main.ac",
        "structure Pair {\n first: Bool\n second: Bool\n}",
    );
    project.expect_ok("main");
    let mut out = Vec::new();
    DocGenerator::new(&project)
        .document_type("main", "Pair", &mut out)
        .unwrap();
    assert_eq!(prose(out), "# Pair\n\n## first\n\n## second\n");
}

#[test]
fn reexported_constructors_keep_adjacent_descriptions() {
    let mut project = Project::new_mock();
    let source="inductive List<T> {\n    /// No elements.\n    nil\n    /// First element.\n    /// Remaining list.\n    cons(T, List<T>)\n}";
    let printed = venticorn::statement::Statement::parse_str(source)
        .unwrap()
        .to_string();
    assert_eq!(printed, source);
    project.mock("/mock/detail.ac", source);
    project.mock("/mock/main.ac", "from detail import List");
    project.expect_ok("main");
    let mut out = Vec::new();
    DocGenerator::new(&project)
        .document_type("main", "List", &mut out)
        .unwrap();
    let text = std::str::from_utf8(&out).unwrap();
    assert!(text.contains("List.nil: List<T>"), "{text}");
    assert!(
        text.contains("List.cons: (T, List<T>) -> List<T>"),
        "{text}"
    );
    assert_eq!(
        prose(out),
        "# List\n\n## cons\n\nFirst element.\nRemaining list.\n\n## nil\n\nNo elements.\n"
    );
}

#[test]
fn record_fields_keep_only_adjacent_comments_on_reexport() {
    let mut project = Project::new_mock();
    let source="structure Pair {\n    /// First value.\n    first: Bool\n    /// Detached.\n\n    second: Bool\n}";
    let parsed = venticorn::statement::Statement::parse_str(source).unwrap();
    assert_eq!(
        parsed.to_string(),
        source.replace("    /// Detached.\n\n", "")
    );
    project.mock("/mock/detail.ac", source);
    project.mock("/mock/main.ac", "from detail import Pair");
    project.expect_ok("main");
    let mut out = Vec::new();
    DocGenerator::new(&project)
        .document_type("main", "Pair", &mut out)
        .unwrap();
    assert_eq!(
        prose(out),
        "# Pair\n\n## first\n\nFirst value.\n\n## second\n"
    );
}

#[test]
fn reexports_keep_datatype_and_member_descriptions_distinct() {
    let mut project = Project::new_mock();
    project.mock("/mock/original.ac","/// A record.\nstructure Entry {\n /// A field.\n value: Bool\n}\n/// A choice.\ninductive Choice {\n /// One branch.\n only\n}");
    project.mock("/mock/facade.ac", "from original import Entry, Choice");
    project.mock("/mock/main.ac", "from facade import Entry, Choice");
    project.expect_ok("main");
    for (name, expected) in [
        ("Entry", "# Entry\n\nA record.\n\n## value\n\nA field.\n"),
        (
            "Choice",
            "# Choice\n\nA choice.\n\n## only\n\nOne branch.\n",
        ),
    ] {
        let mut out = Vec::new();
        DocGenerator::new(&project)
            .document_type("main", name, &mut out)
            .unwrap();
        assert_eq!(prose(out), expected);
    }
}

#[test]
fn reexported_interfaces_keep_requirement_and_law_comments_separate() {
    let mut project = Project::new_mock();
    project.mock("/mock/original.ac","/// A predicate.\ntypeclass P: Predicate {\n /// The test.\n test: P -> Bool\n /// The law.\n holds(x: P) {\n  P.test(x)\n }\n}");
    project.mock("/mock/facade.ac", "from original import Predicate");
    project.mock("/mock/main.ac", "from facade import Predicate");
    project.expect_ok("main");
    let mut out = Vec::new();
    DocGenerator::new(&project)
        .document_typeclass("main", "Predicate", &mut out)
        .unwrap();
    assert_eq!(
        prose(out),
        "# Predicate\n\nA predicate.\n\n## holds\n\nThe law.\n\n## test\n\nThe test.\n"
    );
}

#[test]
fn inherited_members_link_to_the_public_base_page() {
    let mut p = Project::new_mock();
    p.mock("/mock/base.ac", "typeclass B: Base {\n flag: Bool\n}");
    p.mock(
        "/mock/main.ac",
        "from base import Base\ntypeclass C: Child extends Base {\n extra: Bool\n}",
    );
    p.expect_ok("main");
    let root = OutputDir::new();
    DocGenerator::new(&p).generate(&root.0).unwrap();
    let child = fs::read_to_string(root.0.join("Child.md")).unwrap();
    assert!(
        child.contains("Inherited from [Base](Base.md#flag)."),
        "{child}"
    );
    let base = fs::read_to_string(root.0.join("Base.md")).unwrap();
    assert!(base.contains("## flag\n"));
    assert!(!base.contains("Inherited from"));
}
