use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "missing-abort-propagation",
    summary: "A call to `fetch`, or to a function of this repository that takes a signal, from a function with an `AbortSignal` in scope that it does not pass",
    help: "pass the signal on, so cancelling the caller cancels the work",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
