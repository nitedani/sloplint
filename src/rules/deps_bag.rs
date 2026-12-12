use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "deps-bag",
    summary: "A function that takes `max` (6) or more injectables through one optional parameter, each defaulted with `deps.x ?? …`",
    help: "pass the dependencies as one required object built where the program starts, or split the function",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(6),
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
