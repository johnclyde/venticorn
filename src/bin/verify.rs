//! Standalone verification command.
use clap::Parser;
use venticorn::verifier::VerificationArgs;

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    verification: VerificationArgs,
}

fn main() -> std::process::ExitCode {
    Args::parse().verification.verifier().run()
}
