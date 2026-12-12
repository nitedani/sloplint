//! `// sloplint-ignore <rule>[, <rule>]: <reason>` directives: what they hide, and when they are wrong.

use super::{Rule, Run};
use crate::finding::{Finding, Level, RuleId};
use crate::model::{FileFacts, RepoPath, Suppression};
use std::collections::BTreeMap;

pub static INVALID: Rule = Rule {
    id: "invalid-suppression",
    summary: "A `sloplint-ignore` directive names an unknown or unsuppressible rule, or gives no reason of two or more words",
    help: "write `// sloplint-ignore <rule>[, <rule>]: <reason>` with registered rule ids",
    default: Level::Error,
    suppressible: false,
    run: Run::Core,
};

pub static UNUSED: Rule = Rule {
    id: "unused-suppression",
    summary: "A `sloplint-ignore` directive hides no finding",
    help: "delete the directive",
    default: Level::Error,
    suppressible: false,
    run: Run::Core,
};

struct Directive<'f> {
    suppression: &'f Suppression,
    rules: Vec<RuleId>,
    used: bool,
}

/// Drops the findings a valid directive covers, then reports directives that are invalid or cover
/// nothing. A directive naming a rule that is not active is never called unused.
pub fn apply(files: &[FileFacts], findings: Vec<Finding>, active: impl Fn(RuleId) -> bool) -> Vec<Finding> {
    let mut reported = Vec::new();
    let mut directives: BTreeMap<&RepoPath, Vec<Directive>> = BTreeMap::new();
    for file in files {
        for suppression in &file.suppressions {
            match validate(suppression) {
                Ok(rules) => directives.entry(&file.path).or_default().push(Directive { suppression, rules, used: false }),
                Err(why) => reported.push(directive_finding(&INVALID, &file.path, suppression, why)),
            }
        }
    }
    let mut kept = Vec::with_capacity(findings.len());
    for finding in findings {
        let covering = directives.get_mut(&finding.path).and_then(|ds| {
            ds.iter_mut().find(|d| d.rules.contains(&finding.rule) && d.suppression.covers.contains(finding.span))
        });
        match covering {
            Some(directive) => directive.used = true,
            None => kept.push(finding),
        }
    }
    for (path, ds) in &directives {
        for d in ds.iter().filter(|d| !d.used && d.rules.iter().all(|r| active(*r))) {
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
            None => return Err(format!("`{id}` is not a sloplint rule")),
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
    Finding {
        rule: RuleId::of(rule),
        path: path.clone(),
        span: suppression.span,
        anchor: suppression.anchor.clone(),
        content: xxhash_rust::xxh3::xxh3_64(suppression.text.as_bytes()),
        measure: 1,
        message,
        witness: Vec::new(),
    }
}
