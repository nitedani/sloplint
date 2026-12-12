use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "package-cycle",
    summary: "Workspace packages that import each other at runtime, directly or through other packages; type-only imports and tests aside",
    help: "move what both need into a package of its own, or invert the dependency through an interface",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
