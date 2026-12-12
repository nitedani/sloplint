use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "test-double-in-prod-type",
    summary: "An exported production type with a `'fake'`, `'mock'`, `'stub'`, `'dummy'` or `'test'` member that production code branches on",
    help: "inject the test double from the test instead of teaching production code about it",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
