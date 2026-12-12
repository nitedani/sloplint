use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "effect-cascade",
    summary: "React effects that set state other effects depend on: a chain through two or more effects, a cycle, or one cell set by three or more effects",
    help: "compute the value during render or in the event handler that causes it; keep effects for syncing with things outside React",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
