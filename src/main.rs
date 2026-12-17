//! Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

use std::process::ExitCode;

use clap::Parser;

#[derive(Parser)]
#[command(name = "tlala", version, about)]
struct Cli {}

fn main() -> ExitCode {
    let Cli {} = Cli::parse();
    ExitCode::SUCCESS
}
