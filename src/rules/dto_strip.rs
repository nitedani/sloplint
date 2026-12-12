use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileKind, Program};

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

/// Properties a strip drops before it reads as a narrower type in disguise.
const MIN_DROPPED: usize = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        for strip in facts.seams.dto_strips.iter().filter(|s| s.dropped.len() >= MIN_DROPPED) {
            let dropped = strip.dropped.iter().map(|d| format!("`{d}`")).collect::<Vec<_>>().join(", ");
            let from = strip.source.as_ref().map_or_else(String::new, |s| format!(" of `{}`", s.name));
            let message = format!("this destructuring drops {} properties{from} to keep the rest: {dropped}", strip.dropped.len());
            let mut finding = Finding::new(&RULE, &facts.path, strip.span, &strip.anchor, &strip.dropped.join(","), message);
            finding.measure = strip.dropped.len() as u32;
            out.push(finding);
        }
    }
}
