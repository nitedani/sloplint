//! Builds one snapshot's program and runs every rule on it. Knows nothing of diffs.

use crate::config::Policy;
use crate::finding::{Finding, Level};
use crate::front::{self, FileAnalysis, FilePolicy, PARSE_ERROR, Resolver};
use crate::model::{Program, Resolution};
use crate::rules::{RULES, Run, suppression};
use crate::snapshot::Snapshot;
use crate::workspace::{self, Workspace};
use rayon::prelude::*;

pub struct Analysis {
    pub program: Program,
    /// After suppressions, without findings of rules the policy turns off.
    pub findings: Vec<Finding>,
}

pub fn analyze(snapshot: &Snapshot, policy: &Policy) -> Analysis {
    let workspace = Workspace::discover(snapshot);
    let inputs: Vec<_> = snapshot
        .texts()
        .filter(|(path, _)| workspace::is_source(path) && !policy.is_excluded(path))
        .collect();
    let analyses: Vec<FileAnalysis> = inputs
        .par_iter()
        .map(|(path, text)| front::analyze_file(path, text, &FilePolicy { kind: workspace.kind(path, text) }))
        .collect();
    let mut files = Vec::with_capacity(analyses.len());
    let mut findings: Vec<Finding> = workspace
        .errors
        .iter()
        .map(|(path, error)| Finding::at_file(&PARSE_ERROR, path, format!("this manifest does not parse: {error}")))
        .collect();
    for analysis in analyses {
        files.push(analysis.facts);
        findings.extend(analysis.findings);
    }
    let resolver = Resolver::new(snapshot, &workspace);
    let resolutions: Vec<Vec<Resolution>> = files
        .par_iter()
        .map(|f| f.imports.iter().map(|i| resolver.resolve(&f.path, &i.specifier)).collect())
        .collect();
    let program = Program { files, resolutions };
    for rule in RULES {
        if let Run::Program(run) = rule.run {
            run(&program, &mut findings);
        }
    }
    let active = |rule| policy.level(rule) != Level::Off;
    findings.retain(|f| active(f.rule));
    let mut findings = suppression::apply(&program.files, findings, active);
    findings.retain(|f| active(f.rule));
    Analysis { program, findings }
}
