use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "unpassed-prop",
    summary: "A prop of a component that none of its two or more JSX sites passes",
    help: "remove the prop and keep the behavior every site gets",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
