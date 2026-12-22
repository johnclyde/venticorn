use super::*;
use crate::constant_name::LocalConstantName;

#[test]
fn failed_member_admission_restores_the_complete_typed_range_map() {
    let mut env = Environment::new_test();
    env.add(
        "inductive State {
 clean
}",
    );
    let before = env.bindings.definition_ranges.clone();
    env.bad(
        "class State {
 let temporary: Bool = true
 let invalid: Missing = axiom
}",
    );
    assert_eq!(env.bindings.definition_ranges, before);
    assert!(!env.bindings.has_constant_name("State.temporary"));
    env.add(
        "class State {
 let temporary: Bool = true
}",
    );
    assert!(env
        .bindings
        .definition_ranges
        .contains_key(&LocalConstantName::attribute("State", "temporary")));
    assert!(!env
        .bindings
        .definition_ranges
        .contains_key(&LocalConstantName::unqualified("State.temporary")));
}
