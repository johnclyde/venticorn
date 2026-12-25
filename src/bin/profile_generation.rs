//! Measure suggestions on one loaded goal without populating the proof cache.
use clap::Parser;
use std::{path::PathBuf, time::Instant};
use venticorn::{
    generative::{
        generative_prover::{Limits, Rollout},
        token_model::TokenModel,
    },
    goal_context::GenerationGoal,
    project::Project,
};

#[derive(Parser)]
struct Args {
    model: PathBuf,
    #[arg(default_value = "complex")]
    module: String,
    #[arg(long, default_value_t = 0)]
    goal: usize,
    #[arg(long, default_value_t = 10)]
    steps: usize,
    #[arg(long, default_value_t = 1)]
    rollouts: usize,
    #[arg(long, default_value_t = 5000)]
    milliseconds: u64,
    #[arg(long, default_value_t = 100)]
    tokens: usize,
    #[arg(long, default_value_t = 0.8)]
    temperature: f32,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = Args::parse();
    let mut project = Project::new_local().map_err(|e| e.to_string())?;
    let id = project
        .load_module_by_name(&args.module)
        .map_err(|e| e.to_string())?;
    let node = project
        .get_env_by_id(id)
        .ok_or("module unavailable")?
        .iter_goals()
        .nth(args.goal)
        .ok_or("goal unavailable")?;
    let goal = GenerationGoal::new(&project, &node)?;
    let model = TokenModel::load(&args.model)?;
    let start = Instant::now();
    let mut trial = Rollout::new(goal)?;
    trial.search(
        &model,
        &Limits {
            steps: args.steps,
            rollouts: args.rollouts,
            tokens: args.tokens,
            temperature: args.temperature,
            time: std::time::Duration::from_millis(args.milliseconds),
        },
    )?;
    println!("{} rollouts", trial.stats.rollouts);
    let time = start.elapsed().as_secs_f64();
    let count = trial.stats.accepted + trial.stats.rejected;
    let rate = if time > 0.0 { count as f64 / time } else { 0.0 };
    println!(
        "{} accepted, {} rejected, closed={}, {:.3}s, {:.2} attempts/s",
        trial.stats.accepted,
        trial.stats.rejected,
        trial.closed(),
        time,
        rate
    );
    Ok(())
}
