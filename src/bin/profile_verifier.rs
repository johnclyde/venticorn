// Modified for Venticorn.
// Build with cargo build --profile fastdev --bin profile_verifier.
// Pass a module name or a file to measure one verification run.
use clap::Parser;
use std::process::ExitCode;
use venticorn::verifier::{Verifier, VerifierMode};

#[derive(Parser)]
struct Args {
    target: String,
}

fn main() -> ExitCode {
    let args = Args::parse();
    Verifier::new(VerifierMode::Full, Some(args.target), false).run()
}
