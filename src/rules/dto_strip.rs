use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "dto-strip",
    summary: "A destructuring with a rest element that drops three or more properties into `_`-prefixed names",
    help: "give the target a type of its own and pick the fields it needs, instead of stripping a wider one",
    profile: None,
    priority: Priority::P3,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
