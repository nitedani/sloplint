use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "reset-effect",
    summary: "A React effect that only sets state back to constants when a dependency changes",
    help: "render the component with `key={dependency}` so React resets its state, or derive the value during render",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Shape,
    shadows: &["derived-state-effect"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
