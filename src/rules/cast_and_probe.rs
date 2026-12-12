use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "cast-and-probe",
    summary: "Values cast to `Record<string, unknown>`, `any` or an index signature and then probed member by member: five or more in one function, or eight in one file",
    help: "decode the value once at the boundary with a parser or a type guard, and pass the typed result on",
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
