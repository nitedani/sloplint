//! A comment that names, in backticks, a declaration this change removed: the comment now
//! points at nothing.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::Finding;

pub static RULE: Rule = Rule {
    id: "stale-comment-reference",
    summary: "A comment in a changed file naming in backticks a declaration of that file the change removed, which exists nowhere now",
    help: "update the comment to the name that replaced it, or remove the reference",
    profile: None,
    priority: Priority::P2,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::FileFacts;
use std::collections::BTreeSet;

/// The names a file declares: its functions, types and exports.
fn declared(facts: &FileFacts) -> impl Iterator<Item = &str> {
    let functions = facts.functions.iter().filter_map(|f| f.name.as_deref());
    let types = facts.types.iter().map(|t| t.name.as_str());
    functions.chain(types).chain(facts.exports.iter().map(|e| e.name.as_str()))
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let everywhere: BTreeSet<&str> = head.files.iter().flat_map(declared).collect();
    for facts in &head.files {
        let Some(before) = base.file(&facts.path).map(|f| &base.files[f]) else { continue };
        if head.snapshot.text(&facts.path) == base.snapshot.text(&facts.path) {
            continue;
        }
        let had: BTreeSet<&str> = declared(before).collect();
        let text = head.snapshot.text(&facts.path).map_or("", |t| t);
        for mention in &facts.comment_refs {
            let name = mention.name.as_str();
            let only_in_comments = text.matches(name).count() <= facts.comment_refs.iter().filter(|m| m.name == name).count();
            if had.contains(name) && !everywhere.contains(name) && only_in_comments {
                let message = format!("this comment names `{name}`, which this change removed");
                out.push(Finding::new(&RULE, &facts.path, mention.span, crate::finding::MODULE_ANCHOR, name, message));
            }
        }
    }
}
