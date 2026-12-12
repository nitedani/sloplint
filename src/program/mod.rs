//! Builds one snapshot's program and runs every rule on it. Knows nothing of diffs.

pub mod calls;
pub mod clones;
mod link;
mod roots;

use crate::config::Policy;
use crate::finding::{Finding, Level};
use crate::front::{self, FileAnalysis, FilePolicy, PARSE_ERROR, Resolver};
use crate::model::{FileFacts, FileId, JsxRuntime, Program, RepoPath, Resolution};
use crate::rules::{RULES, Run, suppression};
use crate::snapshot::Snapshot;
use crate::workspace::{self, Workspace};
use globset::GlobBuilder;
use link::GlobTargets;
use rayon::prelude::*;

pub struct Analysis {
    pub program: Program,
    /// After suppressions, without findings of rules the policy turns off.
    pub findings: Vec<Finding>,
}

pub fn analyze(snapshot: &Snapshot, policy: &Policy) -> Result<Analysis, String> {
    let workspace = Workspace::discover(snapshot);
    let inputs: Vec<_> = snapshot.texts().filter(|(path, _)| workspace::is_source(path) && !policy.is_excluded(path)).collect();
    let analyses: Vec<FileAnalysis> = inputs
        .par_iter()
        .map(|(path, text)| {
            let package = workspace.package_of(path);
            let jsx = package.map_or(JsxRuntime::Unknown, |p| p.jsx);
            let released = package.is_some_and(|p| p.released());
            front::analyze_file(path, text, &FilePolicy { kind: workspace.kind(path, text), jsx, released, policy })
        })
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
    let resolutions: Vec<Vec<Resolution>> =
        files.par_iter().map(|f| f.imports.iter().map(|i| resolver.resolve(&f.path, &i.specifier)).collect()).collect();
    let globs = glob_targets(&files, &workspace);
    let roots = roots::find(snapshot, &workspace, &resolver, &files, policy);
    let verbatim = |f: FileId| workspace.package_of(&files[f].path).is_some_and(|p| p.verbatim);
    let linker = link::Linker::new(&files, &resolutions);
    let links = link::link(&linker, &globs, &roots.files, verbatim, |f| roots.open[f]);
    let calls = calls::graph(&files, &linker);
    let implementers = linker.implementers();
    let clones = clones::classes(&files, &calls.functions);
    let receiver_types = files
        .iter()
        .enumerate()
        .map(|(file, facts)| facts.member_reads.iter().map(|read| linker.type_decl(file, &read.receiver)).collect())
        .collect();
    let program = Program {
        workspace,
        files,
        resolutions,
        roots: roots.files,
        referrers: links.referrers,
        liveness: links.liveness,
        templated: roots.templated,
        runtime_edges: links.runtime_edges,
        calls,
        implementers,
        clones,
        receiver_types,
        snapshot: snapshot.clone(),
    };
    findings.extend(front::typecheck::check(&program, policy)?);
    for rule in RULES {
        if let Run::Program(run) = rule.run {
            run(&program, &mut findings);
        }
    }
    let mut accrued = Vec::new();
    for rule in RULES {
        if let Run::Findings(run) = rule.run {
            run(&program, &findings, &mut accrued);
        }
    }
    findings.extend(accrued);
    let active = |rule, path: &RepoPath| policy.level(rule, path, program.profile(path)) != Level::Off;
    findings.retain(|f| active(f.rule, &f.path));
    let mut findings = suppression::apply(&program.files, findings, active);
    findings.retain(|f| active(f.rule, &f.path));
    Ok(Analysis { program, findings })
}

/// The files each `import.meta.glob` pattern matches: relative to the importer, or to the
/// importer's package when the pattern starts with `/`.
fn glob_targets(files: &[FileFacts], workspace: &Workspace) -> GlobTargets {
    files
        .iter()
        .map(|facts| {
            let mut targets = Vec::new();
            for glob in &facts.globs {
                let dir = match glob.pattern.starts_with('/') {
                    true => workspace.package_of(&facts.path).map_or("", |p| p.dir.as_str()),
                    false => workspace::parent(facts.path.as_str()),
                };
                let Some(pattern) = workspace::join(dir, &glob.pattern) else { continue };
                let Ok(matcher) = GlobBuilder::new(&pattern).literal_separator(true).build() else { continue };
                let matcher = matcher.compile_matcher();
                targets.extend((0..files.len()).filter(|f| matcher.is_match(files[*f].path.as_str())).map(|f| (f, glob.span)));
            }
            targets
        })
        .collect()
}
