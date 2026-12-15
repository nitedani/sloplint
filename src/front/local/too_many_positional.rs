use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "too-many-positional",
    summary: "A function with more than four positional parameters, or three or more optional ones",
    help: "take an options object for everything past the essential inputs",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MAX: usize = 4;
const MIN_OPTIONAL: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let overloaded = cx.overloaded_names();
    for node in cx.functions() {
        let Some(params) = own_params(&node.kind()) else { continue };
        // Constructor parameter properties are injected fields, not call-site arguments.
        let positional = params.items.iter().filter(|p| p.accessibility.is_none() && !p.readonly);
        let total = positional.clone().count() + usize::from(params.rest.is_some());
        let optional = positional.filter(|p| p.optional || p.initializer.is_some()).count();
        if cx.signature_is_imposed(node.id(), &overloaded) {
            continue;
        }
        let (message, measure) = if total > MAX {
            (format!("this function takes {total} positional parameters"), total as u32)
        } else if optional >= MIN_OPTIONAL {
            (format!("this function takes {optional} optional positional parameters"), optional as u32)
        } else {
            continue;
        };
        let mut finding = cx.finding(&RULE, node.id(), message);
        finding.content = xxhash_rust::xxh3::xxh3_64(finding.anchor.as_bytes());
        finding.measure = measure;
        out.push(finding);
    }
}
