//! One module's exported functions that say the same act with different verbs: `getUser`,
//! `fetchPosts`, `loadComments`. A reader expects a different verb to mean a different act.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::front::local::words;
use crate::model::{FileKind, Function, Program};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "sibling-naming",
    summary: "Exported functions of one file using three or more verbs for the same act: `get`/`fetch`/`load`, `create`/`make`/`build`",
    help: "pick one verb for the act and use it in every name",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Verbs that name the same act.
const FAMILIES: &[&[&str]] = &[
    &["get", "fetch", "load", "read", "retrieve"],
    &["create", "make", "build", "construct", "new"],
    &["delete", "remove", "destroy", "drop", "erase"],
];

const MIN_VERBS: usize = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        let exported = facts.functions.iter().filter(|f| f.top_level && !f.exported_as.is_empty());
        let mut by_family: BTreeMap<usize, BTreeMap<String, Vec<&Function>>> = BTreeMap::new();
        for function in exported {
            let Some(verb) = function.name.as_deref().and_then(|n| words(n).into_iter().next()) else { continue };
            if let Some(family) = FAMILIES.iter().position(|f| f.contains(&verb.as_str())) {
                by_family.entry(family).or_default().entry(verb).or_default().push(function);
            }
        }
        for verbs in by_family.into_values().filter(|verbs| verbs.len() >= MIN_VERBS) {
            let mut functions: Vec<&Function> = verbs.values().flatten().copied().collect();
            functions.sort_by_key(|f| f.span);
            let names: Vec<&str> = verbs.keys().map(String::as_str).collect();
            let message = format!(
                "exported functions here use {} for the same act",
                names.iter().map(|v| format!("`{v}`")).collect::<Vec<_>>().join(", ")
            );
            let mut finding = Finding::new(&RULE, &facts.path, functions[0].span, MODULE_ANCHOR, &names.join(","), message);
            finding.measure = names.len() as u32;
            finding.witness = functions[1..]
                .iter()
                .map(|f| Witness { path: facts.path.clone(), span: f.span, note: format!("`{}`", f.label()) })
                .collect();
            out.push(finding);
        }
    }
}
