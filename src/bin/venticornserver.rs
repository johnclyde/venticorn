//! Compatibility entry point for server-only launchers.
use clap::Parser;
use venticorn::server::{run_server, ServerArgs};

#[tokio::main]
async fn main() -> std::process::ExitCode {
    run_server(ServerArgs::parse()).await
}
