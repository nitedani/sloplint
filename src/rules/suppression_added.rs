use super::{Category, Priority, Rule, Run};
use crate::finding::{Finding, Level};
use crate::model::{Program, Suppression};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "suppression-added",
    summary: "The change adds a `zeroslop-ignore` directive",
    help: "fix what the directive hides; when it must stay, the reviewer accepts it with its reason",
    default: [Level::Warn; 2],
    priority: Priority::P2,
    category: Category::Integrity,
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

fn run(head: &Program, base: &Program, out: &mut Vec<Finding>) {
    for facts in &head.files {
        let mut at_base: BTreeMap<DirectiveKey, usize> = BTreeMap::new();
        for suppression in base.file(&facts.path).into_iter().flat_map(|f| &base.files[f].suppressions) {
            *at_base.entry(key(suppression)).or_default() += 1;
        }
        for suppression in &facts.suppressions {
            match at_base.get_mut(&key(suppression)) {
                Some(count) if *count > 0 => *count -= 1,
                _ => {
                    let message = format!("this change adds `{}`", suppression.text);
                    out.push(Finding::new(&RULE, &facts.path, suppression.span, &suppression.anchor, &suppression.text, message));
                }
            }
        }
    }
}
