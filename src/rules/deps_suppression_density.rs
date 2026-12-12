use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "deps-suppression-density",
    summary: "A component with three or more `react-hooks/exhaustive-deps` disables, or one on a `useMemo` or `useCallback`",
    help: "make the dependencies honest: move the logic into an event handler, or read the latest value through a ref",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(_program: &Program, _out: &mut Vec<Finding>) {}
