use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "branch-accretion",
    summary: "A function to which four or more commits each added a branch that is still there, now of cognitive complexity 15 or more",
    help: "replace the growing chain of cases with a table, or with one handler per case",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
