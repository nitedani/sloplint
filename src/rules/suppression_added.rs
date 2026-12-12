use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::Finding;
use crate::model::{RepoPath, Suppression};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "suppression-added",
    summary: "The change adds a `slopzero-ignore` directive",
    help: "fix what the directive hides; when it must stay, the reviewer accepts it with its reason",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};

/// Rules, anchor and reason: a directive keeps them when lines around it move.
type DirectiveKey<'s> = (&'s str, Vec<&'s str>, Option<&'s str>);

fn key(suppression: &Suppression) -> DirectiveKey<'_> {
    let mut rules: Vec<&str> = suppression.rules.iter().map(String::as_str).collect();
    rules.sort_unstable();
    (suppression.anchor.as_str(), rules, suppression.reason.as_deref())
}

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    let base_suppressions: BTreeMap<&RepoPath, &[Suppression]> = base.suppressions().collect();
    for (path, suppressions) in head.suppressions() {
        let mut at_base: BTreeMap<DirectiveKey, usize> = BTreeMap::new();
        for suppression in base_suppressions.get(path).copied().unwrap_or_default() {
            *at_base.entry(key(suppression)).or_default() += 1;
        }
        for suppression in suppressions {
            match at_base.get_mut(&key(suppression)) {
                Some(count) if *count > 0 => *count -= 1,
                _ => {
                    let message = format!("this change adds `{}`", suppression.text);
                    out.push(Finding::new(&RULE, path, suppression.span, &suppression.anchor, &suppression.text, message));
                }
            }
        }
    }
}
