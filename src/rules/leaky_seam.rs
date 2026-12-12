use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "leaky-seam",
    summary: "An exported function that returns a module-level `Map`, `Set`, array or object by reference, which a caller in another module mutates",
    help: "return a copy or a read-only view, and give the module a function for the change its callers make",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
