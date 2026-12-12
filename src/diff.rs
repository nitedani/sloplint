//! What a PR adds: the head's findings minus the base's, by key and measure. Rules never see this.

use crate::closure::{self, Closure};
use crate::config::Policy;
use crate::finding::{Finding, Key, RuleId, Status};
use crate::model::{Program, RepoPath};
use crate::program::Analysis;
use crate::rules::{Priority, RULES, Run};
use std::collections::BTreeMap;

pub struct Reported {
    pub finding: Finding,
    /// The policy's priority for the finding's rule in the finding's package.
    pub priority: Priority,
    pub status: Status,
    /// The base's total measure under the same key; 0 when new.
    pub base_measure: u32,
}

pub fn full_scan(head: Analysis, policy: &Policy) -> Vec<Reported> {
    let program = &head.program;
    head.findings.into_iter().filter_map(|finding| reported(finding, Status::New, 0, program, policy)).collect()
}

/// `None` when the policy turns the finding's rule off in the finding's package.
fn reported(finding: Finding, status: Status, base_measure: u32, head: &Program, policy: &Policy) -> Option<Reported> {
    let priority = policy.priority(finding.rule, &finding.path, head.profile(&finding.path))?;
    Some(Reported { finding, priority, status, base_measure })
}

/// Classifies every head finding against the base, reports the base findings a mask hid or a split
/// moved again, then adds the delta rules' findings as new. `changed` says whether a file's text
/// differs between the two snapshots.
pub fn report(head: Analysis, base: &Analysis, policy: &Policy, changed: impl Fn(&RepoPath) -> bool) -> (Vec<Reported>, Vec<Closure>) {
    let Analysis { program, findings } = head;
    let mut base_keys: BTreeMap<Key, Vec<&Finding>> = BTreeMap::new();
    for f in &base.findings {
        base_keys.entry(f.key()).or_default().push(f);
    }
    let mut head_keys: BTreeMap<Key, Vec<Finding>> = BTreeMap::new();
    for f in findings {
        head_keys.entry(f.key()).or_default().push(f);
    }
    let mut reported = Vec::new();
    // Per rule and content, each base finding whose key is gone, with its share of its key's measure.
    let mut vanished: BTreeMap<(RuleId, u64), Vec<(u32, &Finding)>> = BTreeMap::new();
    for (key, mut instances) in head_keys {
        let olds = base_keys.remove(&key).unwrap_or_default();
        let base_count = olds.len() as u32;
        let base_measure: u32 = olds.iter().map(|f| f.measure).sum();
        let head_count = instances.len() as u32;
        let head_measure: u32 = instances.iter().map(|f| f.measure).sum();
        if base_count > head_count {
            let gone = vanished.entry((instances[0].rule, instances[0].content)).or_default();
            gone.extend(olds[head_count as usize..].iter().map(|f| (base_measure / base_count, *f)));
        }
        let excess = match head_measure > base_measure {
            false => 0,
            true if head_count > base_count => head_count - base_count,
            true => 1,
        };
        let status = if base_count == 0 { Status::New } else { Status::Worsened };
        instances.sort_by(|a, b| (!changed(&a.path), &a.path, a.span).cmp(&(!changed(&b.path), &b.path, b.span)));
        for (i, finding) in instances.into_iter().enumerate() {
            let status = if (i as u32) < excess { status } else { Status::Inherited };
            reported.extend(self::reported(finding, status, base_measure, &program, policy));
        }
    }
    for olds in base_keys.into_values() {
        let measure = olds.iter().map(|f| f.measure).sum::<u32>() / olds.len() as u32;
        vanished.entry((olds[0].rule, olds[0].content)).or_default().extend(olds.iter().map(|f| (measure, *f)));
    }
    // Slop that only moved (a renamed file or function) keeps its content hash: it is inherited,
    // unless it also grew, such as a clone whose new copy now comes first.
    reported.sort_by(|a, b| (&a.finding.path, a.finding.span).cmp(&(&b.finding.path, b.finding.span)));
    for r in reported.iter_mut().filter(|r| r.status == Status::New) {
        let Some(gone) = vanished.get_mut(&(r.finding.rule, r.finding.content)) else { continue };
        if let Some(i) = gone.iter().position(|(measure, _)| *measure >= r.finding.measure) {
            gone.swap_remove(i);
            r.status = Status::Inherited;
        }
    }
    let closed: Vec<&Finding> = vanished.into_values().flatten().map(|(_, f)| f).collect();
    let audit = closure::audit(&program, &base.program, &closed, &changed);
    for r in reported.iter_mut().filter(|r| r.status != Status::Inherited) {
        if let Some(rewitness) = r.finding.rule.rule().rewitness {
            rewitness(&program, &base.program, &mut r.finding);
        }
    }
    for reopened in audit.reopened {
        reported.extend(self::reported(reopened.finding, reopened.status, reopened.base_measure, &program, policy));
    }
    for rule in RULES {
        if let Run::Delta(run) = rule.run {
            let mut findings = Vec::new();
            run(&program, &base.program, &mut findings);
            reported.extend(findings.into_iter().filter_map(|finding| self::reported(finding, Status::New, 0, &program, policy)));
        }
    }
    (reported, audit.closures)
}
