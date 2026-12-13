//! Builds one snapshot's program and runs every rule that reads one snapshot on it. Knows nothing of diffs.

pub mod boundaries;
pub mod calls;
pub mod clones;
mod demand;
mod dependencies;
mod evolution;
pub(crate) mod externals;
mod frontier;
mod geometry;
mod link;
pub mod machines;
pub mod places;
pub(crate) mod profile;
pub mod relations;
mod reuse;
mod roots;
pub mod semantics;
mod summaries;
mod symbols;

use crate::config::Policy;
use crate::finding::{Finding, Span};
use crate::front::{self, PARSE_ERROR, Resolver};
use crate::gate;
use crate::markdown::{self, Markdown};
use crate::model::{Demand, Doc, Evolution, FileFacts, FileId, Frontier, Geometry, Program, RepoPath, Resolution};
use crate::rules::{RULES, Run};
use crate::snapshot::Snapshot;
use crate::workspace::{self, Workspace};
use globset::GlobBuilder;
use rayon::prelude::*;
pub(crate) use reuse::Local;
use std::collections::BTreeSet;

pub struct Analysis {
    pub program: Program,
    /// What the policy reports of the rules' findings: see [`gate::gate`].
    pub findings: Vec<Finding>,
}

/// The snapshot's program, and the findings the policy reports.
pub fn analyze(snapshot: &Snapshot, policy: &Policy) -> Result<Analysis, String> {
    let (program, raw) = build(snapshot, policy)?;
    let findings = gate::gate(&program, raw, policy);
    Ok(Analysis { program, findings })
}

/// The snapshot's program, and every finding its rules make before the policy picks.
pub fn build(snapshot: &Snapshot, policy: &Policy) -> Result<(Program, Vec<Finding>), String> {
    build_from(snapshot, policy, None)
}

/// Reuse local extractions from this exact base, including their raw diagnostics.
/// Import resolution, type information and whole-program checks see the new snapshot.
pub fn rebuild(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
) -> Result<(Program, Vec<Finding>), String> {
    build_from(snapshot, policy, Some((base, changed)))
}

fn build_from(
    snapshot: &Snapshot,
    policy: &Policy,
    previous: Option<(&Program, &BTreeSet<RepoPath>)>,
) -> Result<(Program, Vec<Finding>), String> {
    let mut profile = profile::Clock::default();
    let workspace = Workspace::discover(snapshot);
    let resolver = Resolver::new(snapshot, &workspace);
    let workspace = workspace.with_bins(|package, target| resolver.source_of(package, target));
    let inputs: Vec<_> = snapshot.texts().filter(|(path, _)| workspace::is_source(path) && !policy.is_excluded(path)).collect();
    let (files, local): (Vec<FileFacts>, Vec<Local>) = inputs
        .par_iter()
        .map(|(path, text)| {
            let base = previous.and_then(|(base, changed)| (!changed.contains(path)).then_some(base));
            reuse::analyze(path, text, &workspace, policy, base)
        })
        .unzip();
    let mut findings: Vec<Finding> = workspace
        .errors
        .iter()
        .map(|(path, error)| Finding::at_file(&PARSE_ERROR, path, format!("this manifest does not parse: {error}")))
        .collect();
    findings.extend(local.iter().flat_map(|run| run.findings.iter().cloned()));
    let docs = read_docs(snapshot, policy, &mut findings);
    profile.mark("extract");
    let resolutions: Vec<Vec<Resolution>> =
        files.par_iter().map(|f| f.imports.iter().map(|i| resolver.resolve_import(&f.path, i)).collect()).collect();
    let roots = roots::find(snapshot, &workspace, &resolver, &files, policy)?;
    let verbatim = |f: FileId| workspace.package_of(&files[f].path).is_some_and(|p| p.verbatim);
    let imports = link::imports(&files, &resolutions, glob_targets(&files, &workspace), verbatim);
    let linker = link::Linker::new(&files, &imports);
    let links = link::link(&linker, &roots.files, |f| roots.open[f]);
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
        local,
        checker: Default::default(),
        machines: Default::default(),
        resolutions,
        imports,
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
        installed: Default::default(),
        flow: Default::default(),
    };
    program.demand = demand::index(&program);
    program.frontier = frontier::find(&program);
    profile.mark("link");
    program.installed = externals::load(&program, policy, previous.map(|(base, _)| &base.installed));
    profile.mark("libraries");
    let checks = front::oracle::enrich(&mut program, policy, previous.map(|(base, _)| base))?;
    profile.mark("checker-projects");
    let solution = semantics::solve(&program, previous.map(|(base, _)| base));
    program.summaries = solution.summaries;
    program.calls.semantics = solution.semantics;
    profile.mark("summaries");
    program.flow = crate::flow::report::report(&program);
    let linked = semantics::findings(&program, &mut findings);
    // Replace a local explanation once, before appending every distinct proven caller.
    let sites: BTreeSet<_> = linked.iter().map(|f| (f.kind, f.function, f.span)).collect();
    program.flow.findings.retain(|f| !sites.contains(&(f.kind, f.function, f.span)));
    program.flow.findings.extend(linked);
    profile.mark("flow");
    program.evolution = evolution::trace(&program, policy, previous.map(|(base, _)| base));
    profile.mark("history");
    program.geometry = geometry::measure(&program);
    profile.mark("geometry");
    findings.extend(checks.finish(&program)?);
    profile.mark("typecheck");
    program.machines = relations::MachineIndex::build_from(&program, previous.map(|(base, _)| base));
    profile.mark("state-participants");
    for rule in RULES {
        if let Run::Program(run) | Run::LocalAndProgram(_, run) = rule.run {
            run(&program, &mut findings);
        }
    }
    summaries::resolve_pending(&program, &mut findings);
    profile.mark("rules");
    #[cfg(feature = "profiling")]
    profile::program_size(&program, previous.map(|(_, changed)| changed));
    Ok((program, findings))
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

/// The files each `import.meta.glob` pattern matches: relative to the importer, or to the
/// importer's package when the pattern starts with `/`.
fn glob_targets(files: &[FileFacts], workspace: &Workspace) -> Vec<Vec<(FileId, Span)>> {
    #[cfg(test)]
    passes::ran("globs");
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

/// How many times each counted pass ran on this thread, for the test that each runs once per program.
#[cfg(test)]
pub(crate) mod passes {
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    thread_local! {
        static RAN: RefCell<BTreeMap<&'static str, usize>> = RefCell::default();
    }

    pub fn ran(pass: &'static str) {
        RAN.with(|ran| *ran.borrow_mut().entry(pass).or_default() += 1);
    }

    /// The passes run since the last call, with their counts.
    pub fn take() -> BTreeMap<&'static str, usize> {
        RAN.with(|ran| std::mem::take(&mut *ran.borrow_mut()))
    }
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
    fn each_program_pass_runs_once_and_the_frontier_covers_every_function() {
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{ "name": "app", "private": true }"#),
            ("src/index.ts", "import { run } from './run'\nconst pages = import.meta.glob('./pages/*.ts')\nrun(pages)\n"),
            ("src/run.ts", "export function run(pages: unknown) { return helper(pages) }\nfunction helper(p: unknown) { return p }\n"),
            ("src/pages/a.ts", "export const a = 1\n"),
        ]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        super::passes::take();
        let program = super::analyze(&snapshot, &policy).unwrap().program;
        let ran: Vec<_> = super::passes::take().into_iter().collect();
        assert_eq!(ran, [("demand", 1), ("globs", 1), ("imports", 1)]);
        assert_eq!(program.frontier.closed.len(), program.calls.functions.len());
        assert_eq!(program.imports.globs[program.file(&crate::model::RepoPath::new("src/index.ts")).unwrap()].len(), 1);
    }

    #[test]
    fn an_active_rule_shadows_the_generic_finding_inside_its_span() {
        assert_eq!(cast_rules(""), ["double-cast"]);
        assert_eq!(cast_rules("[rules]\n\"double-cast\" = \"off\"\n"), ["any-type"]);
    }
}
