//! Standalone verification command.
use clap::Parser;
use venticorn::verifier::VerificationArgs;

#[derive(Parser)]
struct Args {
    #[command(flatten)]
    verification: VerificationArgs,

    /// Collect training data from fresh proof searches.
    #[arg(long, conflicts_with_all = ["certs","verify","generate_training"])]
    dataset: bool,
}

fn main() -> std::process::ExitCode {
    let args = Args::parse();
    args.verification
        .verifier_for_run(args.dataset)
        .with_dataset(args.dataset)
        .run()
}
