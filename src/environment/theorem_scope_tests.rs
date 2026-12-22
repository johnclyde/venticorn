use super::*;

#[test]
fn lookup_does_not_require_a_child_node_or_a_generated_definition() {
    let mut env = Environment::new_test();
    env.add("theorem goal<T> { true }");
    // Model an empty proof block without the synthesized theorem identity.
    env.nodes
        .last_mut()
        .unwrap()
        .block_mut()
        .unwrap()
        .env
        .nodes
        .clear();
    assert!(env.get_bindings("goal").unwrap().has_type_name("T"));
}
