//! `// slopzero-ignore <rule>[, <rule>]: <reason>` directives: what they hide, and when they are wrong.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, RuleId};
use crate::model::{RepoPath, Suppression};
use std::collections::BTreeMap;

pub static INVALID: Rule = Rule {
    id: "invalid-suppression",
    summary: "A `slopzero-ignore` directive names an unknown or unsuppressible rule, or gives no reason of two or more words",
    help: "write `// slopzero-ignore <rule>[, <rule>]: <reason>` with registered rule ids",
    profile: None,
    priority: Priority::P2,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Core,
    rewitness: None,
};

pub static UNUSED: Rule = Rule {
    id: "unused-suppression",
    summary: "A `slopzero-ignore` directive hides no finding",
    help: "delete the directive",
    profile: None,
    priority: Priority::P3,
    category: Category::Integrity,
    lane: Lane::Local,
    shadows: &[],
    suppressible: false,
    max: None,
    run: Run::Core,
    rewitness: None,
};

struct Directive<'f> {
    suppression: &'f Suppression,
    rules: Vec<RuleId>,
    used: bool,
}

/// Drops the findings a valid directive covers, then reports directives that are invalid or cover
/// nothing. `judged` says whether `findings` holds every finding a rule can have at a path: a
/// directive naming a rule it does not is never called unused.
pub fn apply<'p>(
    suppressions: impl Iterator<Item = (&'p RepoPath, &'p [Suppression])>,
    findings: Vec<Finding>,
    judged: impl Fn(RuleId, &RepoPath) -> bool,
) -> Vec<Finding> {
    let mut reported = Vec::new();
    let mut directives: BTreeMap<&RepoPath, Vec<Directive>> = BTreeMap::new();
    for (path, suppressions) in suppressions {
        for suppression in suppressions {
            match validate(suppression) {
                Ok(rules) => directives.entry(path).or_default().push(Directive { suppression, rules, used: false }),
                Err(why) => reported.push(directive_finding(&INVALID, path, suppression, why)),
            }
        }
    }
    let mut kept = Vec::with_capacity(findings.len());
    for finding in findings {
        let covering = directives
            .get_mut(&finding.path)
            .and_then(|ds| ds.iter_mut().find(|d| d.rules.contains(&finding.rule) && d.suppression.covers.contains(finding.span)));
        match covering {
            Some(directive) => directive.used = true,
            None => kept.push(finding),
        }
    }
    for (path, ds) in &directives {
        for d in ds.iter().filter(|d| !d.used && d.rules.iter().all(|r| judged(*r, path))) {
            let message = format!("this directive hides no `{}` finding", names(&d.rules));
            reported.push(directive_finding(&UNUSED, path, d.suppression, message));
        }
    }
    kept.extend(reported);
    kept
}

fn validate(suppression: &Suppression) -> Result<Vec<RuleId>, String> {
    if suppression.rules.is_empty() {
        return Err("this directive names no rule".to_string());
    }
    let mut rules = Vec::new();
    for id in &suppression.rules {
        match RuleId::parse(id) {
            Some(rule) if rule.rule().suppressible => rules.push(rule),
            Some(_) => return Err(format!("`{id}` cannot be suppressed")),
            None => return Err(format!("`{id}` is not a slopzero rule")),
        }
    }
    if suppression.reason.is_none() {
        return Err("this directive gives no reason of two or more words after `:`".to_string());
    }
    Ok(rules)
}

fn names(rules: &[RuleId]) -> String {
    rules.iter().map(|r| r.name()).collect::<Vec<_>>().join("`, `")
}

fn directive_finding(rule: &'static Rule, path: &RepoPath, suppression: &Suppression, message: String) -> Finding {
    Finding::new(rule, path, suppression.span, &suppression.anchor, &suppression.text, message)
}
