use venticorn::doc_generator::DocGenerator;
use venticorn::project::Project;

#[test]
fn direct_members_are_sorted_and_separate_from_instances() {
    let mut project = Project::new_mock();
    project.mock(
        "/mock/item.ac",
        "type Item: axiom
attributes Item {
    let second = true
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
        String::from_utf8(bytes).unwrap(),
        "# Item Type Documentation\n\n## first\n\n## second\n"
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
    project.mock("/mock/detail/inner.ac", "type MyItem: axiom");
    project.mock("/mock/client.ac", "from detail.inner import MyItem");
    project.expect_ok("client");
    assert_eq!(DocGenerator::new(&project).generate(&root.0).unwrap(), 0);
    project.mock("/mock/my_item.ac", "from detail.inner import MyItem");
    project.expect_ok("my_item");
    assert_eq!(DocGenerator::new(&project).generate(&root.0).unwrap(), 1);
    assert!(root.0.join("MyItem.md").is_file());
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
