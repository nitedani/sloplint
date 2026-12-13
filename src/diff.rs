//! What a PR adds: the head's findings minus the base's, by key and measure, and the delta rules'
//! findings, which compare the two.

use crate::closure::{self, Closure, Reopened};
use crate::config::Policy;
use crate::correspondence::Correspondence;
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

/// `findings` went through the gate, so the policy gives each one a priority.
pub fn full_scan(program: &Program, findings: Vec<Finding>, policy: &Policy) -> Vec<Reported> {
    findings.into_iter().map(|finding| reported(finding, Status::New, 0, program, policy)).collect()
}

fn reported(finding: Finding, status: Status, base_measure: u32, head: &Program, policy: &Policy) -> Reported {
    let priority = priority(&finding, head, policy).expect("the gate keeps only findings of active rules");
    Reported { finding, priority, status, base_measure }
}

/// `None` when the policy turns the finding's rule off in the finding's package.
fn priority(finding: &Finding, head: &Program, policy: &Policy) -> Option<Priority> {
    policy.priority(finding.rule, &finding.path, head.profile(&finding.path))
}

/// The delta rules' findings on the change from `base` to `head`, for the gate.
pub fn delta(head: &Program, base: &Program) -> Vec<Finding> {
    let places = Correspondence::between(base, head);
    let mut findings = Vec::new();
    for rule in RULES {
        if let Run::Delta(run) = rule.run {
            run(&places, &mut findings);
        }
    }
    findings
}

/// A base finding, with its share of its key's measure.
type Share<'f> = (u32, &'f Finding);

/// Classifies every head finding against the base, reports the base findings a mask hid or a split
/// moved again, and reports the delta rules' findings as new. `findings` went through the gate, the
/// delta rules' included. `changed` says whether a file's text differs between the two snapshots.
pub fn report(
    program: &Program,
    findings: Vec<Finding>,
    base: &Analysis,
    policy: &Policy,
    changed: impl Fn(&RepoPath) -> bool,
) -> (Vec<Reported>, Vec<Closure>) {
    against(program, findings, &base.program, &base.findings, policy, changed)
}

/// The same subtraction for a revision and a Board overlay, borrowing the already linked base.
pub(crate) fn against(
    program: &Program,
    findings: Vec<Finding>,
    base: &Program,
    originals: &[Finding],
    policy: &Policy,
    changed: impl Fn(&RepoPath) -> bool,
) -> (Vec<Reported>, Vec<Closure>) {
    let (delta, findings): (Vec<Finding>, Vec<Finding>) = findings.into_iter().partition(|f| matches!(f.rule.rule().run, Run::Delta(_)));
    let mut base_keys: BTreeMap<Key, Vec<&Finding>> = BTreeMap::new();
    for f in originals {
        base_keys.entry(f.key()).or_default().push(f);
    }
    let mut head_keys: BTreeMap<Key, Vec<Finding>> = BTreeMap::new();
    for f in findings {
        head_keys.entry(f.key()).or_default().push(f);
    }
    let mut reported = Vec::new();
    // Per rule and subject, each base finding whose key is gone.
    let mut vanished: BTreeMap<(RuleId, Option<u64>), Vec<Share>> = BTreeMap::new();
    for (key, mut instances) in head_keys {
        let olds = base_keys.remove(&key).unwrap_or_default();
        let base_count = olds.len() as u32;
        let base_measure: u32 = olds.iter().map(|f| f.measure).sum();
        let head_count = instances.len() as u32;
        let head_measure: u32 = instances.iter().map(|f| f.measure).sum();
        if base_count > head_count {
            let gone = vanished.entry((instances[0].rule, instances[0].subject())).or_default();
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
            reported.push(self::reported(finding, status, base_measure, program, policy));
        }
    }
    for olds in base_keys.into_values() {
        let measure = olds.iter().map(|f| f.measure).sum::<u32>() / olds.len() as u32;
        vanished.entry((olds[0].rule, olds[0].subject())).or_default().extend(olds.iter().map(|f| (measure, *f)));
    }
    // Slop that only moved (a renamed file or function) keeps its rule and subject, and stays in the
    // declaration or file that corresponds to its base one: it is inherited, unless it also grew,
    // such as a clone whose new copy now comes first.
    let places = Correspondence::between(base, program);
    reported.sort_by(|a, b| (&a.finding.path, a.finding.span).cmp(&(&b.finding.path, b.finding.span)));
    for r in reported.iter_mut().filter(|r| r.status == Status::New) {
        let Some(gone) = vanished.get_mut(&(r.finding.rule, r.finding.subject())) else { continue };
        if let Some(i) = gone.iter().position(|(measure, old)| *measure >= r.finding.measure && places.corresponds(old, &r.finding)) {
            gone.swap_remove(i);
            r.status = Status::Inherited;
        }
    }
    let closed: Vec<&Finding> = vanished.into_values().flatten().map(|(_, f)| f).collect();
    let audit = closure::audit(&places, &closed);
    for r in reported.iter_mut().filter(|r| r.status != Status::Inherited) {
        if let Some(rewitness) = r.finding.rule.rule().rewitness {
            rewitness(&places, &mut r.finding);
        }
    }
    // A reopened finding skips the gate, or the directive that masked it would hide it again; the
    // code that took over its measure may sit where the policy turns its rule off.
    for reopened in audit.reopened {
        if let Some(priority) = priority(&reopened.finding, program, policy) {
            let Reopened { finding, status, base_measure } = reopened;
            reported.push(Reported { finding, priority, status, base_measure });
        }
    }
    reported.extend(delta.into_iter().map(|finding| self::reported(finding, Status::New, 0, program, policy)));
    (reported, audit.closures)
}
