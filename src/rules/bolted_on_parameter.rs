//! One more positional parameter on a function that already had three: the signature grows
//! by accretion instead of being reshaped.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "bolted-on-parameter",
    summary: "A parameter added to a function that already had three or more",
    help: "group the parameters into an options object, or split the function",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

const MIN_BEFORE: usize = 3;

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path, before, .. } in super::same_functions(places) {
        if function.inline || function.name.is_none() || before.params.len() < MIN_BEFORE || function.params.len() <= before.params.len() {
            continue;
        }
        let message = format!("`{}` grows from {} to {} parameters", function.label(), before.params.len(), function.params.len());
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, "", message);
        finding.measure = function.params.len() as u32;
        finding.witness.push(Witness {
            path: base_path.clone(),
            span: before.span,
            note: format!("{} parameters at base", before.params.len()),
        });
        out.push(finding);
    }
}
