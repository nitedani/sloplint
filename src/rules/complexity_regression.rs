use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "complexity-regression",
    summary: "A function whose cognitive complexity rose by 5 or more, to 10 or more",
    help: "move the new branches into functions of their own",
    profile: None,
    priority: Priority::P2,
    category: Category::Readability,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

const MIN_SCORE: u32 = 10;
const MIN_RISE: u32 = 5;

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        let anchor = function.anchor.as_str();
        if function.cognitive < MIN_SCORE || function.cognitive < before.cognitive + MIN_RISE {
            continue;
        }
        let message = format!("cognitive complexity rose from {} to {}", before.cognitive, function.cognitive);
        let mut finding = Finding::new(&RULE, path, function.span, anchor, "", message);
        finding.content = function.content;
        finding.measure = function.cognitive;
        let note = format!("scored {} at base", before.cognitive);
        finding.witness.push(Witness { path: base_path.clone(), span: before.span, note });
        out.push(finding);
    }
}
