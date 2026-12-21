// Modified for Venticorn.
// Searches for a proof for a particular goal in an acorn file.
//
// This is the CLI equivalent of what the IDE runs when you click on a proposition.
//
// The user passes the line in externally-visible line number, which starts at 1.
// Don't forget that the release build is much faster than debug.

const USAGE: &str = "cargo run --release --bin=search <module name> <line number>";

use std::process::ExitCode;
use venticorn::block::NodeCursor;
use venticorn::project::Project;
use venticorn::prover::Outcome;
use venticorn::verifier::VerifierMode;

#[tokio::main]
async fn main() -> ExitCode {
    // Parse command line arguments
    let mut args = std::env::args().skip(1);
    let module_name = args.next().expect(USAGE);
    let external_line_number = args.next().expect(USAGE).parse::<u32>().expect(USAGE);
    let internal_line_number = external_line_number - 1;

    let mut project = match std::env::current_dir()
        .map_err(venticorn::project::LoadError::from)
        .and_then(|start| Project::local_with_mode(&start, VerifierMode::Full))
    {
        Ok(project) => project,
        Err(error) => {
            eprintln!("error loading library: {}", error);
            return ExitCode::FAILURE;
        }
    };
    let module_id = project.load_module_by_name(&module_name).unwrap();
    let env = project.get_env_by_id(module_id).unwrap();
    let path = match env.path_for_line(internal_line_number) {
        Ok(path) => path,
        Err(s) => {
            eprintln!(
                "no proposition for line {} in {}: {}",
                external_line_number, module_name, s
            );
            return ExitCode::SUCCESS;
        }
    };

    let node = NodeCursor::from_path(env, &path);
    let goal_context = node.goal_context().unwrap();
    println!("proving {} ...", goal_context.description());
    let verbose = true;
    let mut prover = project.prover_for_node(&node, verbose);
    prover.set_goal(&goal_context);

    loop {
        let outcome = prover.partial_search();

        match outcome {
            Outcome::Success => {
                println!("Success!");
                let bindings = node.bindings_for_codegen();
                let Some(proof) = prover.print_proof_in_scope(&project, &bindings) else {
                    eprintln!("search succeeded but no proof could be extracted");
                    return ExitCode::FAILURE;
                };
                match proof.to_code(&bindings) {
                    Ok(code) => {
                        println!("\ngenerated code:\n");
                        for line in &code {
                            println!("{}", line);
                        }
                    }
                    Err(e) => {
                        eprintln!("\nerror generating code: {}", e);
                    }
                }
            }
            Outcome::Inconsistent => {
                println!("Found inconsistency!");
                prover.print_proof_in_scope(&project, &node.bindings_for_codegen());
            }
            Outcome::Exhausted => {
                println!("All possibilities have been exhausted.");
            }
            Outcome::Timeout => {
                println!("activated {} steps", prover.num_activated());
                continue;
            }
            Outcome::Interrupted => {
                println!("Interrupted.");
            }
            Outcome::Constrained => {
                println!("Constrained.");
            }
            Outcome::Error(error) => {
                println!("Error: {}", error);
            }
        }

        break;
    }
    ExitCode::SUCCESS
}
