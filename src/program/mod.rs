//! Builds one snapshot's program and runs every rule on it. Knows nothing of diffs.

use crate::config::Policy;
use crate::finding::{Finding, Level};
use crate::front::{self, FileAnalysis, FilePolicy};
use crate::model::Program;
use crate::rules::suppression;
use crate::snapshot::Snapshot;
use crate::workspace;
use rayon::prelude::*;

pub struct Analysis {
    pub program: Program,
    /// After suppressions, without findings of rules the policy turns off.
    pub findings: Vec<Finding>,
}

pub fn analyze(snapshot: &Snapshot, policy: &Policy) -> Analysis {
    let inputs: Vec<_> = snapshot
        .texts()
        .filter(|(path, _)| workspace::is_source(path) && !policy.is_excluded(path))
        .collect();
    let analyses: Vec<FileAnalysis> = inputs
        .par_iter()
        .map(|(path, text)| front::analyze_file(path, text, &FilePolicy { kind: workspace::kind(path, text) }))
        .collect();
    let mut files = Vec::with_capacity(analyses.len());
    let mut findings = Vec::new();
    for analysis in analyses {
        files.push(analysis.facts);
        findings.extend(analysis.findings);
    }
    let active = |rule| policy.level(rule) != Level::Off;
    findings.retain(|f| active(f.rule));
    let mut findings = suppression::apply(&files, findings, active);
    findings.retain(|f| active(f.rule));
    Analysis { program: Program { files }, findings }
}
