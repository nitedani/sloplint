use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "optional-spread-ritual",
    summary: "`...(x !== undefined ? { x } : {})` written `max` (20) or more times in one package",
    help: "write one helper that leaves out `undefined` fields, or let the target type accept `undefined`",
    profile: None,
    priority: Priority::P3,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(20),
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
