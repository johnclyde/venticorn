//! Standalone verification command.
use clap::Parser;
use std::process::ExitCode;
use venticorn::verifier::{Verifier, VerifierMode};

#[derive(Parser)]
struct Args {
    /// Verify one module name or .ac file; omit to verify the library.
    target: Option<String>,

    /// Verify one module (compatible with the positional module argument).
    #[clap(long, conflicts_with = "target")]
    module: Option<String>,

    /// Reuse validated proof results and save completed builds for future runs.
    #[clap(long, conflicts_with = "no_cache")]
    cache: bool,

    /// Reprove every goal using saved premise hints. Fail if any full search is needed.
    #[clap(long, conflicts_with_all = ["cache", "no_cache"])]
    filtered: bool,

    /// Verify without cached results (the default; retained for compatibility).
    #[clap(long, visible_alias = "full")]
    no_cache: bool,

    // Create a dataset from the prover logs.
    #[clap(long)]
    dataset: bool,
}

fn main() -> ExitCode {
    let args = Args::parse();
    let mode = if args.filtered {
        VerifierMode::Filtered
    } else if args.cache {
        VerifierMode::Standard
    } else {
        VerifierMode::Full
    };
    match args.module {
        Some(module) => Verifier::for_module(mode, module, args.dataset),
        None => Verifier::new(mode, args.target, args.dataset),
    }
    .run()
}
