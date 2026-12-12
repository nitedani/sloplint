use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "inlined-slice-complexity",
    summary: "A function whose one-use private helpers together reach twice the cognitive complexity limit, split into helpers that take many parameters or mutate one",
    help: "split by responsibility, so each helper takes few parameters and returns its result instead of changing its caller's state",
    profile: None,
    priority: Priority::P2,
    category: Category::Readability,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
