//! Tests that a change removes, unless the same titles appear in another test file of the head.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "deleted-test",
    summary: "A change that deletes a test file or removes tests from one, unless the same tests appear in another test file",
    help: "keep the tests, or delete them together with the behavior they cover",
    profile: None,
    priority: Priority::P2,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::{FileFacts, FileKind};
use std::collections::BTreeSet;

fn titles(facts: &FileFacts) -> Vec<&str> {
    facts.functions.iter().filter_map(|f| f.test.as_deref()).collect()
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let elsewhere: BTreeSet<&str> = head.files.iter().filter(|f| f.kind == FileKind::Test).flat_map(titles).collect();
    for before in base.files.iter().filter(|f| f.kind == FileKind::Test) {
        let old = titles(before);
        if old.is_empty() {
            continue;
        }
        let now = head.file(&before.path).map(|f| titles(&head.files[f])).unwrap_or_default();
        let kept = head.file(&before.path).is_some();
        let missing: Vec<&str> = old.iter().copied().filter(|t| !now.contains(t) && !elsewhere.contains(t)).collect();
        if missing.is_empty() || kept && now.len() >= old.len() {
            continue;
        }
        let message = match kept {
            true => {
                let named: Vec<String> = missing.iter().map(|t| format!("`{}`", t.trim_matches(['\'', '"', '`']))).collect();
                format!("this change removes {} test(s): {}", missing.len(), named.join(", "))
            }
            false => format!("this change deletes a test file with {} test(s)", old.len()),
        };
        let mut finding = Finding::at_file(&RULE, &before.path, message);
        finding.measure = missing.len() as u32;
        let removed = before.functions.iter().filter(|f| f.test.as_deref().is_some_and(|t| missing.contains(&t)));
        finding.witness = removed.map(|f| Witness { path: before.path.clone(), span: f.span, note: "at base".to_string() }).collect();
        out.push(finding);
    }
}
