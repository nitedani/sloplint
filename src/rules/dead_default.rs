use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "dead-default",
    summary: "A parameter default that never applies: every call passes a value",
    help: "remove the default and make the parameter required",
    profile: None,
    priority: Priority::P4,
    category: Category::Contracts,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
