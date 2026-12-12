use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "suppression-cluster",
    summary: "A declaration whose uses need five or more type escapes (`@ts-ignore`, `as any`, `as unknown as`) in three or more files",
    help: "fix the declaration's type, so its callers no longer need to escape it",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
