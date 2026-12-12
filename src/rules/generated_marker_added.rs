use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::Finding;
use crate::model::{FileKind, RepoPath};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "generated-marker-added",
    summary: "A hand-written file gains a generated-code marker, which hides it from every rule",
    help: "remove the marker; only a generator's output carries one",
    profile: None,
    priority: Priority::P1,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let base_kinds: BTreeMap<&RepoPath, FileKind> = base.files.iter().map(|f| (&f.path, f.kind)).collect();
    for file in &head.files {
        let was_hand_written = base_kinds.get(&file.path).is_some_and(|kind| *kind != FileKind::Generated);
        if file.kind == FileKind::Generated && was_hand_written {
            let message = "this file is hand-written at base and marked generated at head".to_string();
            out.push(Finding::at_file(&RULE, &file.path, message));
        }
    }
}
