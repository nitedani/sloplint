use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "too-many-positional",
    summary: "A function with more than three positional parameters",
    help: "take an options object for everything past the essential inputs",
    default: [Level::Warn; 2],
    priority: Priority::P3,
    category: Category::Contracts,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MAX: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let overloaded = cx.overloaded_names();
    for node in cx.nodes() {
        let Some(params) = own_params(&node.kind()) else { continue };
        // Constructor parameter properties are injected fields, not call-site arguments.
        let positional =
            params.items.iter().filter(|p| p.accessibility.is_none() && !p.readonly).count() + usize::from(params.rest.is_some());
        if positional > MAX && !cx.signature_is_imposed(node.id(), &overloaded) {
            out.push(cx.finding(&RULE, node.id(), format!("this function takes {positional} positional parameters")));
        }
    }
}
