//! Generate a candidate continuation locally without sending it to the prover.
use clap::Parser;
use std::{io::Write, path::PathBuf};
use venticorn::generative::tactics_model::TacticsModel;

#[derive(Parser)]
struct Args {
    model: PathBuf,
    #[clap(default_value = "theorem ")]
    prompt: String,
    #[clap(long, default_value = "32")]
    bytes: usize,
    /// Use zero for greedy decoding.
    #[clap(long, default_value = "1")]
    temperature: f32,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = Args::parse();
    let model = TacticsModel::load(args.model)?;
    let next = model.generate(args.prompt.as_bytes(), args.bytes, args.temperature)?;
    std::io::stdout().write_all(&next)?;
    Ok(())
}
