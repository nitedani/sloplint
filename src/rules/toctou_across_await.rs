use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "toctou-across-await",
    summary: "A check of a shared map or a path, an `await`, then an act on the same key or path: two callers can both pass the check",
    help: "store the promise itself in the map, or check and act in one atomic call",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &["stale-check-after-await"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
