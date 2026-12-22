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
