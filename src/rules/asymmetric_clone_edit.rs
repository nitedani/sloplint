//! A change to one copy of duplicated code that leaves the other copies as they were: a fix
//! applied once where it was needed in several places.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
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

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let mut reported = Vec::new();
    for class in &base.clones {
        let mut edited = Vec::new();
        let mut kept = Vec::new();
        for member in &class.members {
            let Some(id) = places.function(member.function) else { continue };
            let (path, after) = (head.function_path(id), head.function(id));
            if after.content == base.function(member.function).content {
                kept.push((path, after));
            } else {
                edited.push((id, path, after));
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
