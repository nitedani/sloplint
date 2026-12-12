use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "unused-result",
    summary: "A function whose three or more calls all throw away what it returns",
    help: "return nothing, or use the value where it is called",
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
