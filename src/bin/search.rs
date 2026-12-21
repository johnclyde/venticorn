// Modified for Venticorn.
use clap::Parser;
use std::process::ExitCode;
use venticorn::searcher::Searcher;

/// Search for a proof at a one-based line in a module or file.
#[derive(Parser)]
struct Args {
    target: String,
    line: u32,
}

fn main() -> ExitCode {
    let args = Args::parse();
    match std::env::current_dir()
        .map_err(|error| error.to_string())
        .and_then(|start| Searcher::new(start, args.target, args.line).run())
    {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
