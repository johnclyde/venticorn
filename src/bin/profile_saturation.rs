// Modified for Venticorn.
// A representative run of the prover, to use for profiling.
// To profile using samply:
//
//   cargo build --bin=profile_saturation --profile=fastdev
//   samply record target/fastdev/profile_saturation

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::process::ExitCode;

use venticorn::project::Project;
use venticorn::project::ProjectConfig;

fn main() -> ExitCode {
    let start = match std::env::current_dir() {
        Ok(start) => start,
        Err(error) => {
            eprintln!("error loading library: {}", error);
            return ExitCode::FAILURE;
        }
    };
    for _ in 0..10 {
        let mut project = match Project::local_with_config(&start, ProjectConfig::fresh()) {
            Ok(project) => project,
            Err(error) => {
                eprintln!("error loading library: {}", error);
                return ExitCode::FAILURE;
            }
        };
        assert!(project.add_target_by_name("nat"));
        assert!(project.add_target_by_name("nat_gcd"));
        assert!(project.add_target_by_name("int"));
        let mut logger = venticorn::builder::Builder::for_project(&project, |event| {
            if let Some(m) = event.log_message {
                println!("{}", m);
            }
            if let Some((d, t)) = event.progress {
                if d == t {
                    println!("{}/{} done", d, t);
                }
            }
        });
        logger.build(&project);
    }
    ExitCode::SUCCESS
}
