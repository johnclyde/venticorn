use tower_lsp::lsp_types::Range;
use venticorn::acorn_value::AcornValue;
use venticorn::environment::Environment;
use venticorn::module::ModuleId;
use venticorn::project::Project;
use venticorn::proposition::{Proposition, SourceType};

fn check_node_depths(env: &Environment, expected: u32) -> usize {
    assert_eq!(env.depth, expected);
    let mut total = 0;
    for node in &env.nodes {
        total += 1;
        assert_eq!(node.source().unwrap().depth, expected);
        if let Some(block) = node.block() {
            total += check_node_depths(&block.env, expected + 1);
        }
    }
    total
}

#[test]
fn lexical_depth_survives_same_scope_staging_and_real_children() {
    let source = "typeclass T: Marked {\n flag: Bool\n reflexive(x: T) { x = x }\n}\ntype Item: axiom\ninstance Item: Marked {\n let flag: Bool = true\n} by { true }\naxiom named { true }\naxiom { true }\ntheorem outer { true } by {\n theorem inner { true } by { true }\n if true { true }\n true\n}";
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", source);
    let module = project.expect_ok("main");
    let env = project.get_env_by_id(module).unwrap();
    assert!(check_node_depths(env, 0) > env.nodes.len());
    let condition = env
        .nodes
        .iter()
        .find(|n| {
            matches!(&n.source().unwrap().source_type,
        SourceType::Axiom(Some(name)) if name == "Marked.reflexive")
        })
        .unwrap();
    assert_eq!(condition.source().unwrap().depth, 0);
    assert!(condition.source().unwrap().importable);
    let instance = env
        .nodes
        .iter()
        .find(|n| {
            matches!(&n.source().unwrap().source_type,
        SourceType::Instance(name, class) if name == "Item" && class == "Marked")
        })
        .unwrap();
    let instance_block = instance.block().unwrap();
    assert_eq!(instance_block.env.depth, 1);
    let instance_goal = &instance_block
        .goal
        .as_ref()
        .expect("real instance obligation")
        .goal
        .proposition;
    assert_eq!(instance_goal.source.depth, 0);
    assert_ne!(instance_goal.value, AcornValue::Bool(true));
    let outer = env.get_node_by_name("outer");
    let block = outer.current().block().unwrap();
    let goal = &block.goal.as_ref().expect("theorem goal").goal.proposition;
    assert_eq!(goal.source.depth, 1);
    let inner = block
        .env
        .nodes
        .iter()
        .find(|n| n.proposition().unwrap().theorem_name() == Some("inner"))
        .unwrap();
    let inner = inner.block().unwrap();
    let goal = &inner
        .goal
        .as_ref()
        .expect("nested theorem goal")
        .goal
        .proposition;
    assert_eq!(goal.source.depth, 2);
    assert!(block
        .env
        .nodes
        .iter()
        .all(|n| !n.source().unwrap().importable));
}

#[test]
fn value_and_source_transforms_preserve_depth_and_visibility() {
    let original =
        Proposition::anonymous(AcornValue::Bool(true), ModuleId(7), Range::default()).with_depth(4);
    let replaced = original.with_value(AcornValue::Bool(false));
    let specialized = original.instantiate(&[]);
    for transformed in [replaced, specialized] {
        assert_eq!(transformed.source, original.source);
        assert_eq!(transformed.source.depth, 4);
        assert!(!transformed.source.importable);
    }
    let negated = original.with_negated_goal(AcornValue::Bool(false));
    assert_eq!(negated.source.depth, 4);
    assert_eq!(negated.source.module, original.source.module);
    assert_eq!(negated.source.range, original.source.range);
    assert!(!negated.source.importable);
    assert!(matches!(
        negated.source.source_type,
        SourceType::NegatedGoal
    ));
}

#[test]
fn lexical_role_does_not_rewrite_explicit_compatibility_fact_roles() {
    use venticorn::fact::Fact;
    use venticorn::proof_step::Truthiness;
    let prop = Proposition::anonymous(AcornValue::Bool(true), ModuleId(7), Range::default());
    assert_eq!(prop.truthiness(), Truthiness::Factual);
    assert_eq!(
        prop.clone().with_depth(2).truthiness(),
        Truthiness::Hypothetical
    );
    assert_eq!(
        prop.with_negated_goal(AcornValue::Bool(false)).truthiness(),
        Truthiness::Counterfactual
    );
    let fact = Fact::new(prop.clone(), Truthiness::Hypothetical);
    assert_eq!(fact.truthiness(), Some(Truthiness::Hypothetical));
    assert_eq!(fact.as_proposition().unwrap().source, prop.source);
}

#[test]
fn the_depth_limit_applies_to_all_sources_independently_of_proof_size() {
    use venticorn::proof_step::{ProofStep, Truthiness};
    let mut step = ProofStep::mock("c1 = c2");
    for source in [
        Truthiness::Factual,
        Truthiness::Hypothetical,
        Truthiness::Counterfactual,
    ] {
        step.truthiness = source;
        step.depth = 29;
        step.proof_size = 2;
        assert!(!step.automatic_reject());
        step.proof_size = 3;
        assert_eq!(step.automatic_reject(), source == Truthiness::Factual);
        step.proof_size = 1;
        step.depth = 30;
        assert!(step.automatic_reject());
    }
}
