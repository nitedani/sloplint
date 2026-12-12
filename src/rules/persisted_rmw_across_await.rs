use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "persisted-rmw-across-await",
    summary: "A function that reads persisted state (a file, storage, a store), awaits other work, then writes back a value built from what it read, so concurrent calls lose each other's writes",
    help: "read and write under one lock or transaction, or write with an updater that reads the current value",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
