#![deny(clippy::iter_over_hash_type)]

mod cli;
mod config;
mod diff;
mod finding;
mod front;
mod model;
mod output;
mod program;
mod rules;
mod snapshot;
mod workspace;

fn main() -> std::process::ExitCode {
    cli::run()
}
