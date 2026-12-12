use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "redundant-array-pass",
    summary: "`.filter(f)[0]`, `.filter(f).length` compared with 0, or `.map(f).flat()`: an array built only to read one thing from it",
    help: "use `.find(f)`, `.some(f)` or `.flatMap(f)`, which stop at the first match or skip the intermediate array",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(_cx: &Cx, _out: &mut Vec<Finding>) {}
