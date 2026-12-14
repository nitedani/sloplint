//! Which findings the policy reports: one pass for every run kind, the delta rules' included.

use crate::config::Policy;
use crate::finding::{Finding, RuleId};
use crate::model::{Program, RepoPath};
use crate::rules::{RULES, Run, suppression};

/// `raw` holds every finding the rules made on `program`, and in diff mode the delta rules' too.
/// Drops the findings of rules the policy turns off and program findings under their limit, then
/// those another finding shadows; adds the `Findings` rules' findings, then applies the directives.
pub fn gate(program: &Program, mut raw: Vec<Finding>, policy: &Policy) -> Vec<Finding> {
    let active = |rule, path: &RepoPath| policy.priority(rule, path, program.profile(path)).is_some();
    raw.retain(|f| active(f.rule, &f.path) && reaches_limit(f, policy));
    let (delta, mut findings): (Vec<Finding>, Vec<Finding>) = shadow(raw).into_iter().partition(|f| is_delta(f.rule));
    let mut accrued = Vec::new();
    for rule in RULES {
        if let Run::Findings(run) = rule.run {
            run(program, &findings, &mut accrued);
        }
    }
    findings.extend(delta);
    findings.extend(accrued);
    // A delta finding exists only in the change that makes it, so its directive is unused anywhere else.
    let mut findings = suppression::apply(program.suppressions(), findings, |rule, path| active(rule, path) && !is_delta(rule));
    findings.retain(|f| active(f.rule, &f.path));
    findings
}

/// A program rule with a limit reports every candidate with its measure; the policy's limit picks.
/// Local checks apply their limit while they walk the file.
fn reaches_limit(finding: &Finding, policy: &Policy) -> bool {
    let rule = finding.rule.rule();
    !matches!(rule.run, Run::Program(_)) || rule.max.is_none() || finding.measure >= policy.max(rule, &finding.path)
}

fn is_delta(rule: RuleId) -> bool {
    matches!(rule.rule().run, Run::Delta(_))
}

/// Without each finding that another rule's finding replaces: one that lists it in `shadows` and
/// covers its span in the same file. Runs before suppressions, so hiding the specific finding does
/// not bring back the generic one.
pub(crate) fn shadow(findings: Vec<Finding>) -> Vec<Finding> {
    let shadowers: Vec<&Finding> = findings.iter().filter(|f| !f.rule.rule().shadows.is_empty()).collect();
    let shadowed: Vec<bool> = findings
        .iter()
        .map(|b| shadowers.iter().any(|a| a.path == b.path && a.rule.rule().shadows.contains(&b.rule.name()) && a.span.contains(b.span)))
        .collect();
    findings.into_iter().zip(shadowed).filter(|(_, shadowed)| !shadowed).map(|(f, _)| f).collect()
}
