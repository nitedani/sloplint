//! A function moved to another file and rewritten in the same change: the diff shows a deletion
//! and an addition, and the rewrite hides between them.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "moved-and-modified",
    summary: "A function that a change moves to another file and rewrites at once, so the diff shows no edit to review",
    help: "move the function in one change and modify it in another",
    profile: None,
    priority: Priority::P3,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::Function;

/// Share of the base function's statements left, in percent: below `MAX` it was rewritten, below
/// `MIN` it is a different function with the same name.
const MIN_KEPT: usize = 30;
const MAX_KEPT: usize = 80;

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    for super::Continued { path, function, base_path: old_path, before: old, .. } in super::same_functions(places) {
        let Some(name) = function.name.as_deref() else { continue };
        let small = |f: &Function| !f.top_level || f.elements.len() < 3;
        if small(function) || small(old) || path == old_path || function.content == old.content {
            continue;
        }
        let mut left: Vec<u64> = function.elements.iter().map(|e| e.hash).collect();
        let kept = old.elements.iter().filter(|e| left.iter().position(|h| *h == e.hash).map(|i| left.swap_remove(i)).is_some()).count();
        let share = kept * 100 / old.elements.len().max(function.elements.len());
        if !(MIN_KEPT..MAX_KEPT).contains(&share) {
            continue;
        }
        let message = format!("`{name}` moved from `{old_path}` and kept only {share}% of its statements");
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, name, message);
        finding.witness.push(Witness { path: old_path.clone(), span: old.span, note: "where it was at base".to_string() });
        out.push(finding);
    }
}
