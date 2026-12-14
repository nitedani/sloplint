#![deny(clippy::iter_over_hash_type)]

mod cli;
mod closure;
mod config;
mod correspondence;
mod diff;
mod finding;
mod flow;
mod front;
mod gate;
mod graph;
mod history;
mod impact;
mod markdown;
mod model;
mod output;
mod plan;
mod program;
mod rules;
mod snapshot;
mod study;
mod targets;
mod update;
mod view;
mod workspace;

#[cfg(target_os = "linux")]
#[global_allocator]
static GLOBAL: mimalloc_safe::MiMalloc = mimalloc_safe::MiMalloc;

fn main() -> std::process::ExitCode {
    cli::run()
}
