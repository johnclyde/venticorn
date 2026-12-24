// Modified for Venticorn.
use venticorn::code_gen_error::CodeGenError;
use venticorn::environment::Environment;
use venticorn::module::Module;
use venticorn::project::Project;
use venticorn::proof::ConcreteProof;
use venticorn::prover::{Outcome, Prover};

fn search<'a>(
    project: &'a mut Project,
    module_name: &str,
    goal_name: &str,
) -> (&'a Environment, Prover, Outcome) {
    let module_id = project
        .load_module_by_name(module_name)
        .expect("load failed");
    let env = match project.get_module_by_id(module_id) {
        Module::Ok(env) => env,
        Module::Error(error) => panic!("module loading error: {}", error),
        _ => panic!("module did not finish loading"),
    };
    let node = env.get_node_by_goal_name(goal_name);
    let facts = node.usable_facts(project);
    let goal = node.goal().unwrap();
    let mut prover = Prover::with_scope(project, false, goal.proof_scope.clone());
    for fact in facts {
        prover
            .try_add_fact(fact)
            .expect("proof fact did not normalize");
    }
    prover.try_set_goal(&goal).expect("goal did not normalize");
    let outcome = prover.quick_search();
    if matches!(outcome, Outcome::Error(_)) {
        panic!("prover error: {}", prover.error().unwrap());
    }
    (env, prover, outcome)
}

pub(super) fn prove_with_concrete(
    project: &mut Project,
    module_name: &str,
    goal_name: &str,
) -> (Outcome, Result<ConcreteProof, CodeGenError>) {
    let (env, prover, outcome) = search(project, module_name, goal_name);
    let bindings = env.get_node_by_goal_name(goal_name).bindings_for_codegen();
    let code = prover
        .get_uncondensed_proof(false)
        .ok_or(CodeGenError::NoProof)
        .and_then(|proof| proof.make_concrete(&bindings));
    (outcome, code)
}

// Tries to prove one thing from the project.
// If the proof is successful, try to generate the code.
pub(super) fn prove_condensed(
    project: &mut Project,
    module_name: &str,
    goal_name: &str,
) -> (Outcome, Result<Vec<String>, CodeGenError>) {
    let (env, prover, outcome) = search(project, module_name, goal_name);
    let code = match prover.get_proof() {
        Some(proof) => proof.to_code(&env.bindings),
        None => Err(CodeGenError::NoProof),
    };
    (outcome, code)
}

pub(super) fn prove_as_main(
    text: &str,
    goal_name: &str,
) -> (Outcome, Result<Vec<String>, CodeGenError>) {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    prove_condensed(&mut project, "main", goal_name)
}

// Does one proof on the provided text.
pub(super) fn prove_text(text: &str, goal_name: &str) -> Outcome {
    prove_as_main(text, goal_name).0
}

// Verifies all the goals in the provided text, returning any non-Success outcome.
pub(super) fn verify(text: &str) -> Result<Outcome, String> {
    let mut project = Project::new_mock();
    project.mock("/mock/main.ac", text);
    let module_id = project.load_module_by_name("main").expect("load failed");
    let env = match project.get_module_by_id(module_id) {
        Module::Ok(env) => env,
        Module::Error(e) => panic!("error: {}", e),
        _ => panic!("no module"),
    };
    for node in env.iter_goals() {
        let facts = node.usable_facts(&project);
        let goal = node.goal()?;
        let mut prover = Prover::with_scope(&project, false, goal.proof_scope.clone());
        for fact in facts {
            prover.try_add_fact(fact)?;
        }
        prover.try_set_goal(&goal)?;
        let outcome = prover.quick_verification_search();
        if outcome != Outcome::Success {
            return Ok(outcome);
        }
        let certificate = prover
            .make_cert(&project, &node)
            .map_err(|e| format!("{} generation failed: {e}", goal.name))?;
        prover
            .check_cert(&project, &node, &certificate)
            .map_err(|e| format!("{} replay failed: {e}", goal.name))?;
    }
    Ok(Outcome::Success)
}

pub(super) fn verify_succeeds(text: &str) {
    assert_eq!(
        verify(text).expect("normalization failed"),
        Outcome::Success
    );
}

pub(super) fn verify_fails(text: &str) {
    assert_eq!(
        verify(text).expect("normalization failed"),
        Outcome::Exhausted
    );
}

pub(super) fn expect_proof(text: &str, goal_name: &str, expected: &[&str]) {
    let (outcome, code) = prove_as_main(text, goal_name);
    assert_eq!(outcome, Outcome::Success);
    let actual = code.expect("code generation failed");
    assert_eq!(actual, expected);
}

// Expects the prover to find a proof that's one of the provided ones.
pub(super) fn expect_proof_in(text: &str, goal_name: &str, expected: &[&[&str]]) {
    let (outcome, code) = prove_as_main(text, goal_name);
    assert_eq!(outcome, Outcome::Success);
    let actual = code.expect("code generation failed");

    // There's multiple things it could be that would be fine.
    for e in expected {
        if actual == *e {
            return;
        }
    }

    println!("unexpected code:");
    for line in &actual {
        println!("{}", line);
    }
    panic!("as vec: {:?}", actual);
}

const THING: &str = r#"
    type Thing: axiom
    let t: Thing = axiom
    let t2: Thing = axiom
    let f: Thing -> Bool = axiom
    let g: (Thing, Thing) -> Thing = axiom
    let h: Thing -> Thing = axiom
    "#;

// Does one proof in the "thing" environment.
pub(super) fn prove_thing(text: &str, goal_name: &str) -> Outcome {
    let text = format!("{}\n{}", THING, text);
    prove_text(&text, goal_name)
}

/// Require both the search and reconstruction to succeed.
pub(super) fn checked_concrete_proof(
    project: &mut Project,
    module: &str,
    goal: &str,
) -> ConcreteProof {
    check_proof_and_certificate(project, module, goal).0
}

pub(super) fn check_proof_and_certificate(
    project: &mut Project,
    module: &str,
    goal: &str,
) -> (ConcreteProof, venticorn::certificate::Certificate) {
    let (env, prover, outcome) = search(project, module, goal);
    assert_eq!(outcome, Outcome::Success);
    let module_id = env.module_id;
    let node = project
        .get_env_by_id(module_id)
        .unwrap()
        .get_node_by_goal_name(goal);
    let derivation = prover.get_uncondensed_proof(false).unwrap();
    let bindings = node.bindings_for_codegen();
    let proof = derivation.make_concrete(&bindings).unwrap();
    let certificate = prover
        .make_cert(project, &node)
        .expect("independent refutation check failed");

    assert_eq!(certificate.goal, node.goal().unwrap().name);
    venticorn::checker::Checker::check_cert(project, &node, &certificate)
        .expect("returned lines must pass strict replay");
    Prover::check_proof(project, &node, &proof).expect("independent ground proof check failed");
    (proof, certificate)
}
