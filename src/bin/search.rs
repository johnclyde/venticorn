// Modified for Venticorn.
use clap::Parser;
use std::process::ExitCode;
use venticorn::verifier::{Verifier, VerifierMode};

/// Search for a proof at a one-based line in a module or file.
#[derive(Parser)]
struct Args {
    target: String,
    line: u32,
}

fn main() -> ExitCode {
    let args = Args::parse();
    Verifier::new(VerifierMode::Full, Some(args.target), false)
        .with_line(args.line)
        .with_verbose(true)
        .run()
}
