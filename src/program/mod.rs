//! Builds one snapshot's program and runs every rule on it. Knows nothing of diffs.

pub mod calls;
pub mod clones;
mod demand;
mod evolution;
mod externals;
mod frontier;
mod geometry;
mod link;
mod roots;
mod summaries;
mod symbols;

use crate::config::Policy;
use crate::finding::Finding;
use crate::front::{self, FileAnalysis, FilePolicy, PARSE_ERROR, Resolver};
use crate::markdown::{self, Markdown};
use crate::model::{Demand, Doc, Evolution, FileFacts, FileId, Frontier, Geometry, JsxRuntime, Program, RepoPath, Resolution};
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
    let docs = read_docs(snapshot, policy, &mut findings);
    let resolver = Resolver::new(snapshot, &workspace);
    let resolutions: Vec<Vec<Resolution>> =
        files.par_iter().map(|f| f.imports.iter().map(|i| resolver.resolve(&f.path, &i.specifier)).collect()).collect();
    let globs = glob_targets(&files, &workspace);
    let roots = roots::find(snapshot, &workspace, &resolver, &files, policy);
    let verbatim = |f: FileId| workspace.package_of(&files[f].path).is_some_and(|p| p.verbatim);
    let linker = link::Linker::new(&files, &resolutions);
    let links = link::link(&linker, &globs, &roots.files, verbatim, |f| roots.open[f]);
    let symbols = symbols::graph(&files, &linker, verbatim);
    let calls = calls::graph(&files, &linker);
    let implementers = linker.implementers();
    let clones = clones::classes(&files, &calls.functions);
    let receiver_types = files
        .iter()
        .enumerate()
        .map(|(file, facts)| facts.member_reads.iter().map(|read| linker.type_decl(file, &read.receiver)).collect())
        .collect();
    let mut program = Program {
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
        layers: policy.layers.clone(),
        snapshot: snapshot.clone(),
        docs,
        evolution: Evolution::default(),
        geometry: Geometry::default(),
        frontier: Frontier::default(),
        demand: Demand::default(),
        symbols,
        summaries: Vec::new(),
        library: Default::default(),
        flow: Default::default(),
    };
    program.summaries = summaries::compute(&program);
    for (file, types) in front::oracle::types(&program, &crate::flow::report::oracle_queries(&program))? {
        program.files[file].oracle_types = types;
    }
    program.flow = crate::flow::report::report(&program);
    program.evolution = evolution::trace(&program, policy);
    program.geometry = geometry::measure(&program);
    program.frontier = frontier::find(&program);
    program.demand = demand::index(&program);
    findings.extend(front::typecheck::check(&program, policy)?);
    for rule in RULES {
        if let Run::Program(run) = rule.run {
            let mut found = Vec::new();
            run(&program, &mut found);
            // A program rule with a limit reports every candidate with its measure; the policy's limit picks.
            found.retain(|f| rule.max.is_none() || f.measure >= policy.max(rule, &f.path));
            findings.extend(found);
        }
    }
    let active = |rule, path: &RepoPath| policy.priority(rule, path, program.profile(path)).is_some();
    findings.retain(|f| active(f.rule, &f.path));
    let mut findings = shadow(findings);
    let mut accrued = Vec::new();
    for rule in RULES {
        if let Run::Findings(run) = rule.run {
            run(&program, &findings, &mut accrued);
        }
    }
    accrued.retain(|f| active(f.rule, &f.path));
    findings.extend(accrued);
    let mut findings = suppression::apply(program.suppressions(), findings, active);
    findings.retain(|f| active(f.rule, &f.path));
    Ok(Analysis { program, findings })
}

/// Runs the `Markdown` checks on each Markdown file the policy does not exclude.
fn read_docs(snapshot: &Snapshot, policy: &Policy, findings: &mut Vec<Finding>) -> Vec<Doc> {
    let mut docs = Vec::new();
    for (path, text) in snapshot.texts().filter(|(path, _)| markdown::is_doc(path) && !policy.is_excluded(path)) {
        let doc = Markdown::parse(path, text);
        for rule in RULES {
            if let Run::Markdown(check) | Run::LocalAndMarkdown(_, check) = rule.run {
                check(&doc, findings);
            }
        }
        docs.push(Doc { path: path.clone(), suppressions: doc.directives() });
    }
    docs
}

/// Without each finding that another rule's finding replaces: one that lists it in `shadows` and
/// covers its span in the same file. Runs before suppressions, so hiding the specific finding does
/// not bring back the generic one.
fn shadow(findings: Vec<Finding>) -> Vec<Finding> {
    let shadowers: Vec<&Finding> = findings.iter().filter(|f| !f.rule.rule().shadows.is_empty()).collect();
    let shadowed: Vec<bool> = findings
        .iter()
        .map(|b| shadowers.iter().any(|a| a.path == b.path && a.rule.rule().shadows.contains(&b.rule.name()) && a.span.contains(b.span)))
        .collect();
    findings.into_iter().zip(shadowed).filter(|(_, shadowed)| !shadowed).map(|(f, _)| f).collect()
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

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    /// The rules reporting `raw as any` under `config`.
    fn cast_rules(config: &str) -> Vec<&'static str> {
        let snapshot = Snapshot::from_texts(&[
            ("src/load.ts", "export const load = (raw: string): number => raw as any\n"),
            (".slopzero.toml", config),
        ]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = super::analyze(&snapshot, &policy).unwrap();
        let mut rules: Vec<_> =
            analysis.findings.iter().map(|f| f.rule.name()).filter(|r| ["any-type", "double-cast"].contains(r)).collect();
        rules.sort();
        rules
    }

    #[test]
    fn an_active_rule_shadows_the_generic_finding_inside_its_span() {
        assert_eq!(cast_rules(""), ["double-cast"]);
        assert_eq!(cast_rules("[rules]\n\"double-cast\" = \"off\"\n"), ["any-type"]);
    }
}
