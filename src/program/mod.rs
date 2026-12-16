//! Builds one snapshot's program and runs every rule that reads one snapshot on it. Knows nothing of diffs.

#[allow(dead_code)] // boundaries::Index::project is unused after Report.boundaries removal
pub mod boundaries;
pub mod calls;
pub mod clones;
mod demand;
mod dependencies;
mod evolution;
pub(crate) mod externals;
mod externals_cache;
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
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock, Weak};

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

pub enum RebuildOutcome<E> {
    Full(Program, Vec<Finding>),
    EarlyStop(Program, E),
}

/// Reuse local extractions from this exact base, including their raw diagnostics.
/// Import resolution, type information and whole-program checks see the new snapshot.
pub fn rebuild(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
) -> Result<(Program, Vec<Finding>), String> {
    match build_from_checked(snapshot, policy, Some((base, changed)), |_| Ok::<(), std::convert::Infallible>(()))? {
        RebuildOutcome::Full(program, findings) => Ok((program, findings)),
        RebuildOutcome::EarlyStop(_, never) => match never {},
    }
}

/// Like [`rebuild`], but runs `early_check` immediately after extraction, linking, and type
/// checking so failing trials abort before expensive whole-program semantics, flow, and rules.
pub fn rebuild_checked<E>(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
    early_check: impl FnOnce(&Program) -> Result<(), E>,
) -> Result<RebuildOutcome<E>, String> {
    build_from_checked(snapshot, policy, Some((base, changed)), early_check)
}

fn build_from(
    snapshot: &Snapshot,
    policy: &Policy,
    previous: Option<(&Program, &BTreeSet<RepoPath>)>,
) -> Result<(Program, Vec<Finding>), String> {
    match build_from_checked(snapshot, policy, previous, |_| Ok::<(), std::convert::Infallible>(()))? {
        RebuildOutcome::Full(program, findings) => Ok((program, findings)),
        RebuildOutcome::EarlyStop(_, never) => match never {},
    }
}

fn build_from_checked<E>(
    snapshot: &Snapshot,
    policy: &Policy,
    previous: Option<(&Program, &BTreeSet<RepoPath>)>,
    early_check: impl FnOnce(&Program) -> Result<(), E>,
) -> Result<RebuildOutcome<E>, String> {
    let mut profile = profile::Clock::default();
    let prev = previous.map(|(base, _)| base);
    let is_manifest = |p: &RepoPath| {
        matches!(p.file_name(), "package.json" | "pnpm-workspace.yaml" | "tsconfig.json" | ".gitignore")
            || p.as_str().ends_with(".openapi-generator/FILES")
            || p.as_str().ends_with(".json")
    };
    let same_text = |base: &Program, path: &RepoPath| match (snapshot.text(path), base.snapshot.text(path)) {
        (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a == b,
        (None, None) => true,
        _ => false,
    };
    let is_ci_config = |p: &RepoPath| {
        let s = p.as_str();
        s.ends_with(".json") || s.ends_with(".yml") || s.ends_with(".yaml")
    };
    let same_layout = previous.is_some_and(|(base, changed)| {
        snapshot.paths() == base.snapshot.paths()
            && snapshot.links() == base.snapshot.links()
            && changed.iter().all(|p| !is_manifest(p))
            && snapshot.paths().iter().filter(|p| is_manifest(p)).all(|p| same_text(base, p))
    });
    let same_ci_layout = same_layout
        && previous.is_some_and(|(base, changed)| {
            changed.iter().all(|p| !is_ci_config(p)) && snapshot.paths().iter().filter(|p| is_ci_config(p)).all(|p| same_text(base, p))
        });
    let (workspace, cached_resolver) = if same_layout {
        (prev.expect("same_layout requires prev").workspace.clone(), None)
    } else {
        let workspace = Workspace::discover(snapshot);
        let resolver = Resolver::new(snapshot, &workspace);
        let workspace = workspace.with_bins(|package, target| resolver.source_of(package, target));
        (workspace, Some(resolver))
    };
    let inputs: Vec<_> = snapshot.texts().filter(|(path, _)| workspace::is_source(path) && !policy.is_excluded(path)).collect();
    let ((files, local), (docs, doc_findings)) = rayon::join(
        || {
            inputs
                .par_iter()
                .map(|(path, text)| {
                    let base = previous.and_then(|(base, changed)| (!changed.contains(path)).then_some(base));
                    reuse::analyze(path, text, &workspace, policy, base)
                })
                .unzip::<_, _, Vec<FileFacts>, Vec<Local>>()
        },
        || read_docs(snapshot, policy, prev),
    );
    let mut findings: Vec<Finding> = workspace
        .errors
        .iter()
        .map(|(path, error)| Finding::at_file(&PARSE_ERROR, path, format!("this manifest does not parse: {error}")))
        .collect();
    findings.extend(local.iter().flat_map(|run| run.findings.iter().cloned()));
    findings.extend(doc_findings);
    profile.mark("extract");
    let resolver = cached_resolver.unwrap_or_else(|| Resolver::new(snapshot, &workspace));
    let resolutions: Vec<Vec<Resolution>> = if same_layout
        && let Some((base, changed)) = previous
        && base.files.len() == files.len()
    {
        files
            .par_iter()
            .enumerate()
            .map(|(i, f)| {
                if !changed.contains(&f.path) && base.files[i].path == f.path && same_text(base, &f.path) {
                    base.resolutions[i].clone()
                } else {
                    f.imports.iter().map(|imp| resolver.resolve_import(&f.path, imp)).collect()
                }
            })
            .collect()
    } else {
        files.par_iter().map(|f| f.imports.iter().map(|i| resolver.resolve_import(&f.path, i)).collect()).collect()
    };
    let roots = roots::find(snapshot, &workspace, &resolver, &files, policy)?;
    let verbatim = |f: FileId| workspace.package_of(&files[f].path).is_some_and(|p| p.verbatim);
    let imports = link::imports(&files, &resolutions, glob_targets(&files, &workspace), verbatim);
    let linker = link::Linker::new(&files, &imports);
    let fn_index: Vec<(FileId, usize)> =
        files.iter().enumerate().flat_map(|(f, facts)| (0..facts.functions.len()).map(move |i| (f, i))).collect();
    let (((links, symbols), (calls, implementers)), (clones, receiver_types)) = rayon::join(
        || {
            rayon::join(
                || rayon::join(|| link::link(&linker, &roots.files, |f| roots.open[f]), || symbols::graph(&files, &linker, verbatim)),
                || rayon::join(|| calls::graph(&files, &linker), || linker.implementers()),
            )
        },
        || {
            rayon::join(
                || clones::classes(&files, &fn_index),
                || {
                    files
                        .par_iter()
                        .enumerate()
                        .map(|(file, facts)| facts.member_reads.iter().map(|read| linker.type_decl(file, &read.receiver)).collect())
                        .collect()
                },
            )
        },
    );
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
        ci_findings: Arc::from([]),
    };
    program.demand = demand::index(&program);
    program.frontier = frontier::find(&program);
    profile.mark("link");
    let (installed, enriched) =
        rayon::join(|| externals::load(&program, policy, prev), || front::oracle::enrich_readonly(&program, policy, prev));
    program.installed = installed;
    let checks = front::oracle::apply_enriched(&mut program, enriched?);
    profile.mark("libraries+checker");
    if let Err(early) = early_check(&program) {
        return Ok(RebuildOutcome::EarlyStop(program, early));
    }
    let (solution, ((evolution, geometry), machines)) = rayon::join(
        || {
            #[cfg(feature = "profiling")]
            let t = std::time::Instant::now();
            let res = semantics::solve(&program, prev);
            #[cfg(feature = "profiling")]
            eprintln!("{{\"stage\":\"sub-semantics\",\"ms\":{}}}", t.elapsed().as_millis());
            res
        },
        || {
            rayon::join(
                || {
                    rayon::join(
                        || {
                            #[cfg(feature = "profiling")]
                            let t = std::time::Instant::now();
                            let res = evolution::trace(&program, policy, prev);
                            #[cfg(feature = "profiling")]
                            eprintln!("{{\"stage\":\"sub-evolution\",\"ms\":{}}}", t.elapsed().as_millis());
                            res
                        },
                        || {
                            #[cfg(feature = "profiling")]
                            let t = std::time::Instant::now();
                            let res = geometry::measure(&program);
                            #[cfg(feature = "profiling")]
                            eprintln!("{{\"stage\":\"sub-geometry\",\"ms\":{}}}", t.elapsed().as_millis());
                            res
                        },
                    )
                },
                || {
                    #[cfg(feature = "profiling")]
                    let t = std::time::Instant::now();
                    let res = relations::MachineIndex::build_from(&program, prev);
                    #[cfg(feature = "profiling")]
                    eprintln!("{{\"stage\":\"sub-machines\",\"ms\":{}}}", t.elapsed().as_millis());
                    res
                },
            )
        },
    );
    program.summaries = solution.summaries;
    program.calls.semantics = solution.semantics;
    program.evolution = evolution;
    program.geometry = geometry;
    program.machines = machines;
    profile.mark("summaries");
    let (flow_res, typecheck_findings) = rayon::join(|| crate::flow::report::report(&program), || checks.finish(&program));
    program.flow = flow_res;
    let linked = semantics::findings(&program, &mut findings);
    // Replace a local explanation once, before appending every distinct proven caller.
    let sites: BTreeSet<_> = linked.iter().map(|f| (f.kind, f.function, f.span)).collect();
    program.flow.findings.retain(|f| !sites.contains(&(f.kind, f.function, f.span)));
    program.flow.findings.extend(linked);
    findings.extend(typecheck_findings?);
    profile.mark("flow");
    let ci_rule = &crate::rules::proofs::CI_TYPECHECK_BLIND_SPOT;
    let (rule_findings, ci_findings): (Vec<Vec<Finding>>, Arc<[Finding]>) = rayon::join(
        || {
            RULES
                .par_iter()
                .filter(|rule| !std::ptr::eq(**rule, ci_rule))
                .filter_map(|rule| match rule.run {
                    Run::Program(run) | Run::LocalAndProgram(_, run) => {
                        #[cfg(feature = "profiling")]
                        let t = std::time::Instant::now();
                        let mut out = Vec::new();
                        run(&program, &mut out);
                        #[cfg(feature = "profiling")]
                        if t.elapsed().as_millis() >= 50 {
                            eprintln!(
                                "{{\"stage\":\"slow-rule\",\"rule\":{:?},\"ms\":{},\"findings\":{}}}",
                                rule.id,
                                t.elapsed().as_millis(),
                                out.len()
                            );
                        }
                        Some(out)
                    }
                    _ => None,
                })
                .collect()
        },
        || {
            if same_ci_layout {
                Arc::clone(&prev.expect("same_ci_layout requires prev").ci_findings)
            } else {
                let mut out = Vec::new();
                if let Run::Program(run) = ci_rule.run {
                    run(&program, &mut out);
                }
                Arc::from(out)
            }
        },
    );
    for batch in rule_findings {
        findings.extend(batch);
    }
    findings.extend(ci_findings.iter().cloned());
    program.ci_findings = ci_findings;
    summaries::resolve_pending(&program, &mut findings);
    profile.mark("rules");
    #[cfg(feature = "profiling")]
    profile::program_size(&program, previous.map(|(_, changed)| changed));
    Ok(RebuildOutcome::Full(program, findings))
}

type DocCache = BTreeMap<(RepoPath, usize), (Weak<str>, Arc<[Finding]>)>;

fn doc_cache() -> &'static Mutex<DocCache> {
    static CACHE: OnceLock<Mutex<DocCache>> = OnceLock::new();
    CACHE.get_or_init(Default::default)
}

fn doc_key(path: &RepoPath, text: &Arc<str>) -> (RepoPath, usize) {
    (path.clone(), Arc::as_ptr(text).cast::<u8>() as usize)
}

fn lookup_doc_findings(path: &RepoPath, text: &Arc<str>) -> Option<Arc<[Finding]>> {
    let cache = doc_cache().lock().unwrap();
    let (weak, findings) = cache.get(&doc_key(path, text))?;
    let live = weak.upgrade()?;
    Arc::ptr_eq(&live, text).then(|| Arc::clone(findings))
}

fn store_doc_findings(path: &RepoPath, text: &Arc<str>, findings: Arc<[Finding]>) {
    let mut cache = doc_cache().lock().unwrap();
    if cache.len() >= 256 {
        cache.retain(|_, (weak, _)| weak.strong_count() > 0);
    }
    cache.insert(doc_key(path, text), (Arc::downgrade(text), findings));
}

/// Runs the `Markdown` checks on each Markdown file the policy does not exclude, reusing unchanged
/// docs and findings from `previous`.
fn read_docs(snapshot: &Snapshot, policy: &Policy, previous: Option<&Program>) -> (Vec<Doc>, Vec<Finding>) {
    let inputs: Vec<(&RepoPath, &Arc<str>)> =
        snapshot.texts().filter(|(path, _)| markdown::is_doc(path) && !policy.is_excluded(path)).collect();
    let entries: Vec<(Doc, Arc<[Finding]>)> = inputs
        .par_iter()
        .map(|&(path, text)| {
            if let Some(prev) = previous
                && let Some(old_text) = prev.snapshot.text(path)
                && (Arc::ptr_eq(old_text, text) || old_text == text)
                && let Ok(idx) = prev.docs.binary_search_by(|d| d.path.cmp(path))
                && let Some(cached) = lookup_doc_findings(path, old_text)
            {
                if !Arc::ptr_eq(old_text, text) {
                    store_doc_findings(path, text, Arc::clone(&cached));
                }
                return (Doc { path: path.clone(), suppressions: prev.docs[idx].suppressions.clone() }, cached);
            }
            let doc = Markdown::parse(path, text);
            let mut out = Vec::new();
            for rule in RULES {
                if let Run::Markdown(check) | Run::LocalAndMarkdown(_, check) = rule.run {
                    check(&doc, &mut out);
                }
            }
            let shared: Arc<[Finding]> = out.into();
            store_doc_findings(path, text, Arc::clone(&shared));
            (Doc { path: path.clone(), suppressions: doc.directives() }, shared)
        })
        .collect();
    let mut docs = Vec::with_capacity(entries.len());
    let mut findings = Vec::new();
    for (doc, batch) in entries {
        docs.push(doc);
        findings.extend(batch.iter().cloned());
    }
    (docs, findings)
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
