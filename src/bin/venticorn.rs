//! Verify a library, write reference pages or serve the editor.
use clap::Parser;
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
    /// Print the release version and exit before library discovery.
    #[arg(short, long)]
    version: bool,

    /// Start the language server with the installed extension directory.
    #[arg(long, hide = true, conflicts_with_all = ["target", "module", "dataset", "cache", "no_cache", "filtered", "concrete"])]
    extension_root: Option<PathBuf>,

    /// Workspace directory for language server discovery.
    #[arg(long, hide = true, requires = "extension_root")]
    workspace_root: Option<PathBuf>,

    /// Search at a one-based line in a target module or file.
    #[arg(long, conflicts_with_all = ["dataset", "extension_root", "concrete"])]
    line: Option<u32>,

    /// Write Markdown reference pages into a directory containing _category_.json.
    #[arg(long, value_name = "DIR", conflicts_with_all = ["version", "target", "module", "line", "dataset", "cache", "no_cache", "filtered", "concrete", "extension_root", "workspace_root"])]
    doc_root: Option<PathBuf>,

    #[command(flatten)]
    verification: VerificationArgs,
}

fn main() -> ExitCode {
    let args = Args::parse();
    if args.version {
        println!("{}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    if let Some(root) = args.doc_root {
        return match generate_docs(&root) {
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
    if let Some(line) = args.line {
        let result = std::env::current_dir()
            .map_err(|e| e.to_string())
            .and_then(|start| args.verification.searcher(start, line))
            .and_then(|search| search.run());
        return match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        };
    }
    let Some(root) = args.extension_root else {
        return args.verification.verifier().run();
    };
    serve(ServerArgs {
        workspace_root: args.workspace_root,
        extension_root: Some(root),
    })
}

fn generate_docs(root: &std::path::Path) -> Result<usize, Box<dyn std::error::Error>> {
    let mut project = Project::new_local().map_err(|error| error.to_string())?;
    project
        .add_all_targets()
        .map_err(|error| error.to_string())?;
    Ok(DocGenerator::new(&project)
        .warn_missing_docs()
        .generate(root)?)
}

#[tokio::main]
async fn serve(args: ServerArgs) -> ExitCode {
    run_server(args).await
}
