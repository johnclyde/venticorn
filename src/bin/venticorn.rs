//! Verify a library or serve the editor over standard input and output.
use clap::Parser;
use std::path::PathBuf;
use std::process::ExitCode;
use venticorn::server::{run_server, ServerArgs};
use venticorn::verifier::VerificationArgs;

#[derive(Parser)]
struct Args {
    /// Print the release version and exit before library discovery.
    #[arg(short, long)]
    version: bool,

    /// Start the language server with the installed extension directory.
    #[arg(long, conflicts_with_all = ["target", "module", "dataset", "cache", "no_cache", "filtered"])]
    extension_root: Option<PathBuf>,

    /// Workspace directory for language server discovery.
    #[arg(long, requires = "extension_root")]
    workspace_root: Option<PathBuf>,

    #[command(flatten)]
    verification: VerificationArgs,
}

fn main() -> ExitCode {
    let args = Args::parse();
    if args.version {
        println!("{}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    let Some(root) = args.extension_root else {
        return args.verification.verifier().run();
    };
    serve(ServerArgs {
        workspace_root: args.workspace_root,
        extension_root: Some(root),
    })
}

#[tokio::main]
async fn serve(args: ServerArgs) -> ExitCode {
    run_server(args).await
}
