//! Verify a library, write reference pages or serve the editor.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use clap::{CommandFactory, FromArgMatches, Parser, Subcommand};
use std::path::PathBuf;
use std::process::ExitCode;
use venticorn::doc_generator::DocGenerator;
use venticorn::project::Project;
use venticorn::server::{run_server, ServerArgs};
use venticorn::verifier::VerificationArgs;

#[derive(Parser)]
#[command(
    about = "Verify Venticorn theorems and search for proofs",
    long_about = "Verify a library, a module or an .ac file. With no target, Venticorn checks the entire library.\n\nUse --line with a target to search for a proof at a specific line."
)]
struct Args {
    #[command(subcommand)]
    command: Option<Command>,

    /// Print the release version and exit before library discovery.
    #[arg(short, long)]
    version: bool,

    /// Start the language server with the installed extension directory.
    #[arg(long, hide = true, conflicts_with_all = ["target", "module", "library", "generate_training", "cache", "no_cache", "filtered", "certs", "verify"])]
    extension_root: Option<PathBuf>,

    /// Workspace directory for language server discovery.
    #[arg(long, hide = true, requires = "extension_root")]
    workspace_root: Option<PathBuf>,

    /// Search or verify a saved proof at a one-based line in a module or file.
    #[arg(long, conflicts_with_all = ["extension_root", "certs"])]
    line: Option<u32>,

    /// Write Markdown reference pages into a directory containing _category_.json.
    #[arg(long, value_name = "DIR", conflicts_with_all = ["version", "target", "module", "line", "library", "generate_training", "cache", "no_cache", "filtered", "certs", "verify", "extension_root", "workspace_root"])]
    doc_root: Option<PathBuf>,

    #[command(flatten)]
    verification: VerificationArgs,
}

#[derive(Subcommand)]
enum Command {
    /// Remove redundant proof steps in a module, or the whole library if omitted.
    Clean { module: Option<String> },
    /// Start the language server.
    Serve(ServerArgs),
    /// Write library reference pages.
    Docs { dir: PathBuf },
    /// Export checked proofs for training.
    Training { dir: PathBuf },
    /// Verify a library, module, file or piped source.
    Verify {
        #[command(flatten)]
        options: VerificationArgs,
        /// Search a single goal by its one-based source line.
        #[arg(long, conflicts_with = "certs")]
        line: Option<u32>,
    },
    /// Inspect a saved proof at a one-based line without running search.
    Select {
        /// Module name or source file.
        target: String,
        /// Source line counting from one.
        line: u32,
    },
    /// Search again and check fresh certificates without reading or writing caches.
    Reprove {
        target: Option<String>,
        /// Use a local generation model in place of saturation.
        #[cfg(feature = "onnx")]
        #[arg(long, value_name = "MODEL_DIR")]
        generative: Option<PathBuf>,
        #[arg(long, requires = "target")]
        line: Option<u32>,
    },
    /// Check saved proofs without running search.
    Reverify {
        /// Module name or file to replay. Omit to check the whole library.
        target: Option<String>,
        /// Check only the selected one-based source line.
        #[arg(long, requires = "target")]
        line: Option<u32>,
    },
}

fn main() -> ExitCode {
    let mut command = Args::command();
    let matches = command.get_matches_mut();
    if matches.subcommand().is_some()
        && command.get_arguments().any(|arg| {
            let id = arg.get_id();
            id != "library"
                && matches.value_source(id.as_str()) == Some(clap::parser::ValueSource::CommandLine)
        })
    {
        command
            .error(
                clap::error::ErrorKind::ArgumentConflict,
                "place command options after the command name",
            )
            .exit();
    }
    let mut args = Args::from_arg_matches(&matches).unwrap_or_else(|error| error.exit());
    match args.command {
        Some(Command::Clean { module }) => {
            let result = std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|start| {
                    venticorn::cleaner::clean(
                        &start,
                        args.verification.library(),
                        module.as_deref(),
                    )
                });
            return match result {
                Ok(stats) => {
                    println!("Removed {} proof steps, kept {}", stats.removed, stats.kept);
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("Could not clean module. {message}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Serve(options)) => return serve(options),
        Some(Command::Docs { dir }) => args.doc_root = Some(dir),
        Some(Command::Training { dir }) => {
            args.verification = args.verification.replay(None, Some(dir))
        }
        Some(Command::Verify { options, line }) => {
            args.verification = options;
            args.line = line;
        }
        Some(Command::Select { target, line }) => {
            let selected = std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|start| args.verification.select(&start, target, line));
            return match selected {
                Ok(goals) => {
                    let multiple = goals.len() > 1;
                    for (index, goal) in goals.into_iter().enumerate() {
                        if multiple {
                            print!("Goal {}: ", index + 1);
                        }
                        println!("{}", goal.name);
                        match goal.steps {
                            None => println!("No checked proof available."),
                            Some(steps) if steps.is_empty() => {
                                println!("Verified without additional proof steps.")
                            }
                            Some(steps) => {
                                for (i, step) in steps.iter().enumerate() {
                                    println!("{}. {}  [{}]", i + 1, step.statement, step.reason);
                                }
                            }
                        }
                    }
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("{message}");
                    ExitCode::FAILURE
                }
            };
        }
        Some(Command::Reprove {
            target,
            line,
            #[cfg(feature = "onnx")]
            generative,
        }) => {
            let verifier = args.verification.reprove(target);
            #[cfg(feature = "onnx")]
            let verifier = if let Some(dir) = generative {
                verifier.with_generation(dir)
            } else {
                verifier
            };
            return match line {
                Some(line) => verifier.with_line(line).with_verbose(true).run(),
                None => verifier.run(),
            };
        }
        Some(Command::Reverify { target, line }) => {
            args.verification = args.verification.replay(target, None);
            args.line = line;
        }
        None => {}
    }
    if args.version {
        println!("{}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    if let Some(root) = args.doc_root {
        return match generate_docs(&root, args.verification.library()) {
            Ok(count) => {
                println!("Generated {count} reference pages in {}", root.display());
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!(
                    "Could not generate documentation in {}: {error}",
                    root.display()
                );
                ExitCode::FAILURE
            }
        };
    }
    if let Some(root) = args.extension_root {
        return serve(ServerArgs {
            workspace_root: args.workspace_root,
            extension_root: Some(root),
        });
    }
    let verifier = args.verification.verifier_for_run(args.line.is_some());
    if let Some(line) = args.line {
        return verifier.with_line(line).with_verbose(true).run();
    }
    verifier.run()
}

fn generate_docs(
    root: &std::path::Path,
    library: Option<&std::path::Path>,
) -> Result<usize, Box<dyn std::error::Error>> {
    let mut project = match library {
        Some(dir) => Project::from_library_root(dir.to_owned()),
        None => Project::new_local(),
    }
    .map_err(|error| error.to_string())?;
    project
        .add_src_targets()
        .map_err(|error| error.to_string())?;
    Ok(DocGenerator::new(&project)
        .warn_missing_docs()
        .generate(root)?)
}

#[tokio::main]
async fn serve(args: ServerArgs) -> ExitCode {
    run_server(args).await
}
