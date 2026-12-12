//! A change to one copy of duplicated code that leaves the other copies as they were: a fix
//! applied once where it was needed in several places.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "asymmetric-clone-edit",
    summary: "A change to one copy of code duplicated at base that leaves its other copies unchanged",
    help: "apply the change to every copy, or merge the copies first",
    profile: None,
    priority: Priority::P2,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::{Function, Program, RepoPath};
use std::collections::BTreeMap;

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    let mut now: BTreeMap<(&RepoPath, &str), Option<(usize, &Function)>> = BTreeMap::new();
    for id in 0..head.calls.functions.len() {
        let function = head.function(id);
        now.entry((head.function_path(id), function.anchor.as_str())).and_modify(|f| *f = None).or_insert(Some((id, function)));
    }
    let mut reported = Vec::new();
    for class in &base.clones {
        let mut edited = Vec::new();
        let mut kept = Vec::new();
        for member in &class.members {
            let (path, before) = (base.function_path(member.function), base.function(member.function));
            let Some(Some((id, after))) = now.get(&(path, before.anchor.as_str())) else { continue };
            if after.content == before.content {
                kept.push((path, after));
            } else {
                edited.push((*id, path, after));
            }
        }
        let Some((_, kept_path, kept_function)) = kept.first().map(|(p, f)| ((), *p, *f)) else { continue };
        for (id, path, function) in edited {
            // The edit left the copied statements alone when the head still has them in the same class.
            let intact = head.clones.iter().any(|c| c.content == class.content && c.members.iter().any(|m| m.function == id));
            if intact || reported.contains(&id) {
                continue;
            }
            reported.push(id);
            let message = format!("`{}` changed, but its copy `{}` did not", function.label(), kept_function.label());
            let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, kept_function.label(), message);
            finding.witness.push(Witness { path: kept_path.clone(), span: kept_function.span, note: "the unchanged copy".to_string() });
            out.push(finding);
        }
    }
}
