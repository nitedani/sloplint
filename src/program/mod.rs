//! Builds one snapshot's program and runs every rule that reads one snapshot on it. Knows nothing of diffs.

#[allow(dead_code)] // boundaries::Index::project is unused after Report.boundaries removal
pub mod boundaries;
pub mod calls;
pub mod clones;
mod demand;
pub(crate) mod dependencies;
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RebuildMode {
    Full,
    Semantic,
    Light,
    GraphOnly,
}

/// Reuse local extractions from this exact base, including their raw diagnostics.
/// Import resolution, type information and whole-program checks see the new snapshot.
pub fn rebuild(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
) -> Result<(Program, Vec<Finding>), String> {
    match build_from_checked(snapshot, policy, Some((base, changed)), RebuildMode::Full, |_| Ok::<(), std::convert::Infallible>(()))? {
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
    build_from_checked(snapshot, policy, Some((base, changed)), RebuildMode::Full, early_check)
}

/// Like [`rebuild_checked`], running full semantics, flow, machines, TypeScript, and graph rules,
/// while reusing cached `study/*` proof engines whose trigger tokens do not appear in the
/// directly changed files (used for Phase 1 semantic verification; the composed end-state always
/// runs full [`rebuild_checked`]).
pub fn rebuild_semantic<E>(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
    early_check: impl FnOnce(&Program) -> Result<(), E>,
) -> Result<RebuildOutcome<E>, String> {
    build_from_checked(snapshot, policy, Some((base, changed)), RebuildMode::Semantic, early_check)
}

/// Fast incremental whole-program rebuild for non-flow/non-study/non-machine structural moves:
/// runs full incremental `extract`, `link`, `oracle` type checking, `evolution`, `geometry`,
/// `TypeAware` rules, and every fast graph/symbol/call/export/JSX `Run::Program` rule while
/// skipping `externals::load`, `semantics::solve`, `MachineIndex`, `flow::report`, and heavy
/// `study/*` proof engines (reusing their findings verbatim from `base.program_rule_findings`).
pub fn rebuild_light<E>(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
    early_check: impl FnOnce(&Program) -> Result<(), E>,
) -> Result<RebuildOutcome<E>, String> {
    build_from_checked(snapshot, policy, Some((base, changed)), RebuildMode::Light, early_check)
}

/// Ultra-fast pure-graph rebuild (~150–250ms, zero `tsrs` and zero `externals::load`): runs
/// incremental `extract`, `link`, `evolution`, `geometry`, and all non-heavy `Run::Program` rules
/// so pure-graph / Delta / import regressions are rejected before paying for TypeScript.
pub fn rebuild_graph_only<E>(
    base: &Program,
    snapshot: &Snapshot,
    policy: &Policy,
    changed: &BTreeSet<RepoPath>,
    early_check: impl FnOnce(&Program) -> Result<(), E>,
) -> Result<RebuildOutcome<E>, String> {
    build_from_checked(snapshot, policy, Some((base, changed)), RebuildMode::GraphOnly, early_check)
}

fn build_from(
    snapshot: &Snapshot,
    policy: &Policy,
    previous: Option<(&Program, &BTreeSet<RepoPath>)>,
) -> Result<(Program, Vec<Finding>), String> {
    match build_from_checked(snapshot, policy, previous, RebuildMode::Full, |_| Ok::<(), std::convert::Infallible>(()))? {
        RebuildOutcome::Full(program, findings) => Ok((program, findings)),
        RebuildOutcome::EarlyStop(_, never) => match never {},
    }
}

fn build_from_checked<E>(
    snapshot: &Snapshot,
    policy: &Policy,
    previous: Option<(&Program, &BTreeSet<RepoPath>)>,
    mode: RebuildMode,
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
    let ci_files_unchanged = previous.is_some_and(|(base, changed)| {
        changed.iter().all(|p| !is_manifest(p) && !is_ci_config(p))
            && snapshot.paths().iter().filter(|p| is_manifest(p) || is_ci_config(p)).all(|p| same_text(base, p))
    });
    let same_ci_layout = same_layout && ci_files_unchanged;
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
        program_rule_findings: Default::default(),
    };
    program.demand = demand::index(&program);
    program.frontier = frontier::find(&program);
    profile.mark("link");
    if mode == RebuildMode::GraphOnly
        && let Some(base) = prev
    {
        if let Err(early) = early_check(&program) {
            return Ok(RebuildOutcome::EarlyStop(program, early));
        }
        let (evolution, geometry) = rayon::join(|| evolution::trace(&program, policy, prev), || geometry::measure(&program));
        program.evolution = evolution;
        program.geometry = geometry;
        findings.retain(|f| f.rule.name() != "ignored-pure-return");
        let ci_rule = &crate::rules::proofs::CI_TYPECHECK_BLIND_SPOT;
        let (rule_findings, ci_findings): (Vec<_>, Arc<[Finding]>) = rayon::join(
            || {
                RULES
                    .par_iter()
                    .filter(|rule| !std::ptr::eq(**rule, ci_rule))
                    .filter_map(|rule| match rule.run {
                        Run::Program(run) | Run::LocalAndProgram(_, run) => {
                            if is_heavy_program_rule(rule.id) {
                                let cached = base.program_rule_findings.get(rule.id).map(Arc::clone).unwrap_or_else(|| Arc::from([]));
                                return Some((rule.id, cached));
                            }
                            let mut out = Vec::new();
                            run(&program, &mut out);
                            Some((rule.id, Arc::from(out)))
                        }
                        _ => None,
                    })
                    .collect()
            },
            || {
                if ci_files_unchanged {
                    Arc::clone(&base.ci_findings)
                } else {
                    let mut out = Vec::new();
                    if let Run::Program(run) = ci_rule.run {
                        run(&program, &mut out);
                    }
                    Arc::from(out)
                }
            },
        );
        let mut cached_rules = BTreeMap::new();
        for (id, batch) in rule_findings {
            findings.extend(batch.iter().cloned());
            cached_rules.insert(id, batch);
        }
        for pending_id in ["ignored-pure-return", "unthrowing-try"] {
            if let Some(batch) = base.program_rule_findings.get(pending_id) {
                findings.extend(batch.iter().cloned());
                cached_rules.insert(pending_id, Arc::clone(batch));
            }
        }
        findings.extend(ci_findings.iter().cloned());
        program.ci_findings = ci_findings;
        program.program_rule_findings = Arc::new(cached_rules);
        return Ok(RebuildOutcome::Full(program, findings));
    }
    let checks = match mode {
        RebuildMode::Light => {
            let enriched = if let Some(base) = prev {
                front::oracle::enrich_light_readonly(&program, policy, base)
            } else {
                front::oracle::enrich_readonly(&program, policy, prev)
            };
            let checks = front::oracle::apply_enriched(&mut program, enriched?);
            profile.mark("libraries+checker");
            if let Err(early) = early_check(&program) {
                return Ok(RebuildOutcome::EarlyStop(program, early));
            }
            checks
        }
        RebuildMode::Full | RebuildMode::Semantic | RebuildMode::GraphOnly if prev.is_some() => {
            // Run TypeScript + early_check BEFORE `externals::load` on incremental rebuilds so
            // syntax/export/import/TS errors fail fast without re-scanning `node_modules`.
            let enriched = front::oracle::enrich_readonly(&program, policy, prev);
            let checks = front::oracle::apply_enriched(&mut program, enriched?);
            if let Err(early) = early_check(&program) {
                profile.mark("libraries+checker");
                return Ok(RebuildOutcome::EarlyStop(program, early));
            }
            program.installed = externals::load(&program, policy, prev);
            profile.mark("libraries+checker");
            checks
        }
        RebuildMode::Full | RebuildMode::Semantic | RebuildMode::GraphOnly => {
            let (installed, enriched) =
                rayon::join(|| externals::load(&program, policy, prev), || front::oracle::enrich_readonly(&program, policy, prev));
            program.installed = installed;
            let checks = front::oracle::apply_enriched(&mut program, enriched?);
            profile.mark("libraries+checker");
            if let Err(early) = early_check(&program) {
                return Ok(RebuildOutcome::EarlyStop(program, early));
            }
            checks
        }
    };
    if mode == RebuildMode::Light
        && let Some(base) = prev
    {
        let (evolution, geometry) = rayon::join(|| evolution::trace(&program, policy, prev), || geometry::measure(&program));
        program.evolution = evolution;
        program.geometry = geometry;
        program.summaries = copy_base_summaries(base, &program);
        let typecheck_findings = checks.finish(&program)?;
        findings.retain(|f| f.rule.name() != "ignored-pure-return");
        findings.extend(typecheck_findings);
        let ci_rule = &crate::rules::proofs::CI_TYPECHECK_BLIND_SPOT;
        let (rule_findings, ci_findings): (Vec<_>, Arc<[Finding]>) = rayon::join(
            || {
                RULES
                    .par_iter()
                    .filter(|rule| !std::ptr::eq(**rule, ci_rule))
                    .filter_map(|rule| match rule.run {
                        Run::Program(run) | Run::LocalAndProgram(_, run) => {
                            if is_heavy_program_rule(rule.id) {
                                let cached = base.program_rule_findings.get(rule.id).map(Arc::clone).unwrap_or_else(|| Arc::from([]));
                                return Some((rule.id, cached));
                            }
                            let mut out = Vec::new();
                            run(&program, &mut out);
                            Some((rule.id, Arc::from(out)))
                        }
                        _ => None,
                    })
                    .collect()
            },
            || {
                if ci_files_unchanged {
                    Arc::clone(&base.ci_findings)
                } else {
                    let mut out = Vec::new();
                    if let Run::Program(run) = ci_rule.run {
                        run(&program, &mut out);
                    }
                    Arc::from(out)
                }
            },
        );
        let mut cached_rules = BTreeMap::new();
        for (id, batch) in rule_findings {
            findings.extend(batch.iter().cloned());
            cached_rules.insert(id, batch);
        }
        for pending_id in ["ignored-pure-return", "unthrowing-try"] {
            if let Some(batch) = base.program_rule_findings.get(pending_id) {
                findings.extend(batch.iter().cloned());
                cached_rules.insert(pending_id, Arc::clone(batch));
            }
        }
        findings.extend(ci_findings.iter().cloned());
        program.ci_findings = ci_findings;
        program.program_rule_findings = Arc::new(cached_rules);
        profile.mark("light-rules");
        return Ok(RebuildOutcome::Full(program, findings));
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
    let dirty_proof_ctx = previous.map(|(base, changed)| {
        if mode == RebuildMode::Semantic {
            DirtyProofContext::new_local(base, &program, changed)
        } else {
            DirtyProofContext::new(base, &program, changed)
        }
    });
    let (rule_findings, ci_findings): (Vec<_>, Arc<[Finding]>) = rayon::join(
        || {
            RULES
                .par_iter()
                .filter(|rule| !std::ptr::eq(**rule, ci_rule))
                .filter_map(|rule| match rule.run {
                    Run::Program(run) | Run::LocalAndProgram(_, run) => {
                        if let (Some(base), Some(ctx)) = (prev, dirty_proof_ctx.as_ref())
                            && let Some(cached) = base.program_rule_findings.get(rule.id)
                            && ctx.can_reuse(rule.id, cached)
                        {
                            return Some((rule.id, Arc::clone(cached)));
                        }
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
                        Some((rule.id, Arc::from(out)))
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
    let mut cached_rules = BTreeMap::new();
    for (id, batch) in rule_findings {
        findings.extend(batch.iter().cloned());
        cached_rules.insert(id, batch);
    }
    findings.extend(ci_findings.iter().cloned());
    program.ci_findings = ci_findings;
    summaries::resolve_pending(&program, &mut findings);
    let ignored_pure: Vec<Finding> = findings.iter().filter(|f| f.rule.name() == "ignored-pure-return").cloned().collect();
    let unthrowing: Vec<Finding> = findings.iter().filter(|f| f.rule.name() == "unthrowing-try").cloned().collect();
    cached_rules.insert("ignored-pure-return", Arc::from(ignored_pure));
    cached_rules.insert("unthrowing-try", Arc::from(unthrowing));
    program.program_rule_findings = Arc::new(cached_rules);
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

/// Directed causal-cone trigger index for sound reuse of heavy `study/*` proof findings across
/// incremental `rebuild_checked` calls. A proof rule is reused from `base` only when:
/// 1. Neither `base` nor `head` has any finding (or witness) for that rule in the causal cone
///    `forward(changed) ∪ backward(changed)` (transitive imports ∪ transitive importers), AND
/// 2. Zero files in that causal cone (in `base` or `head`) contain any required trigger token.
struct DirtyProofContext<'a> {
    dirty_has_source: bool,
    dirty_paths: std::collections::HashSet<&'a RepoPath>,
    dirty_texts: Vec<&'a str>,
}

impl<'a> DirtyProofContext<'a> {
    fn causal_cone(prog: &Program, changed: &BTreeSet<RepoPath>) -> Vec<bool> {
        let n = prog.files.len();
        let mut fwd: Vec<Vec<FileId>> = vec![Vec::new(); n];
        let mut rev: Vec<Vec<FileId>> = vec![Vec::new(); n];
        for from in 0..n {
            if dependencies::is_pure_barrel(&prog.files[from]) {
                // Only connect an edited pure barrel directly to its neighbors; unchanged pure
                // barrels are bypassed via `precise_file_deps` so unrelated sibling exports never
                // fan out across the monorepo.
                if changed.contains(&prog.files[from].path) {
                    for (_, to, _) in prog.imports.of(from) {
                        if to < n {
                            fwd[from].push(to);
                            rev[to].push(from);
                        }
                    }
                }
                continue;
            }
            for to in dependencies::precise_file_deps_runtime(prog, from) {
                if to < n {
                    fwd[from].push(to);
                    rev[to].push(from);
                }
            }
            for (_, to, _) in prog.imports.of(from) {
                if to < n && dependencies::is_pure_barrel(&prog.files[to]) && changed.contains(&prog.files[to].path) {
                    fwd[from].push(to);
                    rev[to].push(from);
                }
            }
        }
        let seeds: Vec<FileId> = changed.iter().filter_map(|p| prog.file(p)).collect();
        let mut visited = vec![false; n];
        let mut walk = |adj: &[Vec<FileId>]| {
            let mut seen = vec![false; n];
            let mut stack = Vec::with_capacity(seeds.len());
            for &s in &seeds {
                if !seen[s] {
                    seen[s] = true;
                    visited[s] = true;
                    stack.push(s);
                }
            }
            while let Some(cur) = stack.pop() {
                for &next in &adj[cur] {
                    if !seen[next] {
                        seen[next] = true;
                        visited[next] = true;
                        stack.push(next);
                    }
                }
            }
        };
        walk(&fwd);
        walk(&rev);
        visited
    }

    /// Local 1-hop dirty context for `RebuildMode::Semantic`: checks only directly edited files
    /// (and 1-hop findings) when deciding whether an unrelated `study/*` proof engine can be
    /// reused, avoiding monorepo-wide barrel invalidation during Phase 1 batch verification.
    fn new_local(base: &'a Program, head: &'a Program, changed: &BTreeSet<RepoPath>) -> Self {
        let mut dirty_has_source = false;
        let mut dirty_paths = std::collections::HashSet::new();
        let mut dirty_texts = Vec::new();
        for path in changed {
            if let Some(id) = head.file(path) {
                let p = &head.files[id].path;
                dirty_paths.insert(p);
                if head.files[id].kind == crate::model::FileKind::Source {
                    dirty_has_source = true;
                    if let Some(t) = head.snapshot.text(p) {
                        dirty_texts.push(&t[..]);
                    }
                }
                for (_, to, _) in head.imports.of(id) {
                    dirty_paths.insert(&head.files[to].path);
                }
            }
            if let Some(id) = base.file(path) {
                let p = &base.files[id].path;
                let newly = dirty_paths.insert(p);
                if base.files[id].kind == crate::model::FileKind::Source {
                    dirty_has_source = true;
                    if let Some(t) = base.snapshot.text(p)
                        && (newly || head.snapshot.text(p).is_none_or(|ht| !Arc::ptr_eq(ht, t)))
                    {
                        dirty_texts.push(&t[..]);
                    }
                }
                for (_, to, _) in base.imports.of(id) {
                    dirty_paths.insert(&base.files[to].path);
                }
            }
        }
        Self { dirty_has_source, dirty_paths, dirty_texts }
    }

    fn new(base: &'a Program, head: &'a Program, changed: &BTreeSet<RepoPath>) -> Self {
        let base_cone = Self::causal_cone(base, changed);
        let head_cone = Self::causal_cone(head, changed);
        let mut dirty_has_source = false;
        let mut dirty_paths = std::collections::HashSet::new();
        let mut dirty_texts = Vec::new();
        for (id, &is_dirty) in head_cone.iter().enumerate() {
            if !is_dirty {
                continue;
            }
            let path = &head.files[id].path;
            dirty_paths.insert(path);
            if head.files[id].kind == crate::model::FileKind::Source {
                dirty_has_source = true;
                if let Some(t) = head.snapshot.text(path) {
                    dirty_texts.push(&t[..]);
                }
            }
        }
        for (id, &is_dirty) in base_cone.iter().enumerate() {
            if !is_dirty {
                continue;
            }
            let path = &base.files[id].path;
            let newly_inserted = dirty_paths.insert(path);
            if base.files[id].kind == crate::model::FileKind::Source {
                dirty_has_source = true;
                if let Some(t) = base.snapshot.text(path)
                    && (newly_inserted || head.snapshot.text(path).is_none_or(|ht| !Arc::ptr_eq(ht, t)))
                {
                    dirty_texts.push(&t[..]);
                }
            }
        }
        Self { dirty_has_source, dirty_paths, dirty_texts }
    }

    fn can_reuse(&self, rule_id: &str, cached: &[Finding]) -> bool {
        let Some(triggers) = proof_rule_triggers(rule_id) else {
            return false;
        };
        if cached.iter().any(|f| self.dirty_paths.contains(&f.path) || f.witness.iter().any(|w| self.dirty_paths.contains(&w.path))) {
            return false;
        }
        if !self.dirty_has_source {
            return true;
        }
        if triggers.is_empty() {
            return false;
        }
        !self.dirty_texts.iter().any(|text| triggers.iter().any(|tok| text.contains(tok)))
    }
}

/// Conservative required source-text tokens for heavy `study/*` proof engines. If NONE of these
/// tokens appears anywhere in the edited connected component (in `base` or `head`), the proof
/// engine cannot possibly emit a new finding in that component.
fn proof_rule_triggers(rule_id: &str) -> Option<&'static [&'static str]> {
    Some(match rule_id {
        "lease-deadline-gap" => &["setTimeout", "setInterval", "AbortSignal", "timeout", "deadline", "lease"],
        "crash-unsafe-persistence" => &["readFile", "writeFile", "appendFile", "rename", "openSync", "Bun.file", "Bun.write", "fs."],
        "unread-response-body-leak" => &["fetch", "Response"],
        "utf8-chunk-boundary-corruption" => &["TextDecoder", "StringDecoder", "toString", "Buffer", "Uint8Array"],
        "reentrant-reviver-path-pollution" => &["JSON.parse", "reviver", "__proto__", "constructor", "prototype"],
        "sourcemap-wrapper-offset-drift" => &["mappings", "sourceMap", "SourceMap", "vlq", "VLQ", "sourcesContent"],
        "histogram-bucket-conservation" => &["bucket", "Bucket", "histogram", "Histogram", "observe", "+Inf"],
        "sql-dropped-limit-zero" => &["limit", "LIMIT", "offset", "OFFSET", "select", "SELECT", "sql", "SQL"],
        "sql-upsert-conflict-truncation" => &["CONFLICT", "conflict", "upsert", "UPSERT", "INSERT", "insert", "onConflict"],
        "http-negotiation-specificity-bug" => &["accept", "Accept", "quality", "q=", "negotiate", "mediaType"],
        "json-pointer-resolution-bug" => &["~0", "~1", "Pointer", "pointer", "jsonPointer"],
        "quoted-metric-description-loss" => &["Server-Timing", "desc=", "timing", "Timing", "metric"],
        "ssr-hydration-marker-mismatch" => &["hydrate", "Hydrate", "renderToString", "ssr", "SSR", "marker"],
        "strict-mode-effect-replay-drift" => &["useEffect", "useLayoutEffect", "createEffect", "onMount"],
        "clamped-timer-reset-cycle" => &["setTimeout", "setInterval", "clearTimeout", "clearInterval"],
        "spent-throttle-handle" => &["setTimeout", "setInterval", "clearTimeout", "throttle", "debounce"],
        "orphaned-response-completion" => &["fetch", "Response", "respondWith", "writeHead", ".end(", ".finish("],
        "missed-initial-abort" => &["AbortController", "AbortSignal", "aborted", "addEventListener"],
        "backing-buffer-retention" => &["Buffer", "ArrayBuffer", "Uint8Array", "subarray", "byteOffset"],
        "symbol-log-redaction-bypass" => &["Symbol", "redact", "sanitize", "mask", "inspect"],
        "route-hook-pathname-mismatch" => &["pathname", "usePathname", "useLocation", "useRoute", "router", "Router"],
        "stream-premature-write-before-drain" => &["drain", ".write(", "Writable", "highWaterMark", "backpressure"],
        "superseded-stream-write" => &["Writable", "getWriter", ".write(", "AbortController", "stream"],
        "half-open-range-rounding" => &["Math.floor", "Math.ceil", "Math.round", "Math.trunc", "range", "Range"],
        "replacement-template-drift" => &[".replace(", ".replaceAll(", "$&", "$1", "$$"],
        "form-value-redecode" => &["FormData", "URLSearchParams", "decodeURIComponent", "urlencoded"],
        "post-flush-cursor-skip" => &["flush", "cursor", "offset", "position", "index"],
        "reused-equality-match" => &["RegExp", ".exec(", ".test(", "lastIndex"],
        "dst-elapsed-time-drift" => &["Date", "getTime", "getTimezoneOffset", "86400", "3600"],
        "concurrent-scope-ownership-leak" => &["AbortController", "AsyncLocalStorage", "dispose", "Symbol.dispose", "scope", "Scope"],
        "async-publication-barrier-race" => &["Promise", "async", "await", "publish", "emit", "notify", "subscribe"],
        "reentrant-once-callback" => &["once", "Once", "unsubscribe", "off", "removeListener", "dispose"],
        "stale-handle-removal-notify" => &["delete", "splice", "remove", "unsubscribe", "off", "notify", "emit", "listeners"],
        "subscribe-gap-stale-snapshot" => &["subscribe", "getSnapshot", "useSyncExternalStore", "listener", "observer"],
        "captured-generated-constant" => &["emit", "generate", "compile", "codegen", "template", "ast"],
        "thenable-slot-release" => &["then", "Promise", "resolve", "reject", "release", "lock", "semaphore"],
        "fastpath-transcript-divergence" => &["fastPath", "fast_path", "transcript", "replay", "stream", "flush", "chunk"],
        "stacked-retry" => &["retry", "Retry", "retries", "attempt", "backoff"],
        "logical-clock-id-reuse" => &["clock", "Clock", "timestamp", "now", "counter", "seq", "sequence"],
        "async-generator-cancel-deadlock" => &["yield", "AsyncGenerator", "Symbol.asyncIterator", "return(", "throw("],
        "memo-cache-key-omission" => &["memo", "Memo", "cache", "Cache", "WeakMap", "Map"],
        "unpaired-registry-contract" => &["register", "unregister", "registry", "Registry", "subscribe", "unsubscribe"],
        "uncleared-interval" => &["setInterval", "clearInterval"],
        "cyclic-next-hop-reconstruction" => &["nextHop", "next_hop", "visited", "cycle", "parent", "predecessor"],
        "exhausted-retry-input" => &["retry", "Retry", "body", "Body", "stream", "ReadableStream", "clone"],
        "array-length-string-invalidation" => &[".length", "length", "join(", "slice(", "splice("],
        "absent-consumer-break" => &["export", "package.json", "exports"],
        "destructuring-elision-slot-shift" => &[", ,", ",,", "destructure"],
        "duplicate-constructor-projection" => &["constructor", "prototype", "Object.create"],
        "duplicate-index-policy" => &["index", "Index", "sort", "order"],
        "duplicate-listener-dispatch" => &["addEventListener", "on(", "emit(", "listener", "dispatch"],
        "duplicate-literal-catalog" => &["switch", "case ", "enum ", "Record<"],
        "duplicate-regexp-language" => &["RegExp", "new RegExp", "/"],
        "duplicate-retry-protocol" => &["retry", "Retry", "backoff", "attempt"],
        "fragmented-permit-deadlock" => &["acquire", "release", "permit", "semaphore", "mutex", "lock"],
        "incremental-line-break-drift" => &["\\n", "\\r", "line", "split", "chunk"],
        "inherited-error-node" => &["issues", "path", "errors", "ZodError", "in "],
        "missing-generated-value-encoder" => &["encode", "serialize", "stringify", "generate"],
        "multivalue-field-loss" => &["getAll", "append", "Headers", "FormData", "URLSearchParams", "set-cookie"],
        "namespace-default-substitution" => &["import *", "__esModule", "default", "interop"],
        "redundant-sort-pass" => &[".sort(", ".toSorted("],
        "repeated-immutable-map-rebuild" => &["new Map", "new Set", "Object.fromEntries"],
        "response-encoding-drift" => &["Content-Encoding", "gzip", "deflate", "brotli", "Response", "compress"],
        "same-value-zero-folding" => &["-0", "NaN", "Object.is", "SameValue", "new Map", "new Set"],
        "schema-allof-false-accept" => &["allOf", "oneOf", "anyOf", "schema", "Schema"],
        "schema-import-emission-drift" => &["import ", "emit", "generate", "schema"],
        "schema-length-unit-mismatch" => &["minLength", "maxLength", "byteLength", "codePoint", "length"],
        "shadowed-conditional-export" => &["exports", "conditions", "package.json"],
        "transaction-boundary-leak" => &["transaction", "BEGIN", "COMMIT", "ROLLBACK", "tx."],
        "valued-branch-pruning" => &["switch", "if (", "else", "branch", "prune"],
        "wire-identity-drift" => &["JSON.stringify", "JSON.parse", "serialize", "deserialize", "wire"],
        _ => return None,
    })
}

pub(crate) fn is_study_proof_rule(rule_id: &str) -> bool {
    proof_rule_triggers(rule_id).is_some() || rule_id == "ci-typecheck-blind-spot"
}

/// Copies `base.summaries` into `head`'s function ID space in O(N_functions) (~1ms) so light
/// rebuilds keep accurate callee summaries for `checks.finish(&head)` on unchanged functions.
fn copy_base_summaries(base: &Program, head: &Program) -> Vec<crate::model::Summary> {
    let mut out = vec![crate::model::Summary::default(); head.calls.functions.len()];
    if base.summaries.is_empty() {
        return out;
    }
    let mut base_offset = vec![0usize; base.files.len()];
    let mut acc = 0usize;
    for (f, facts) in base.files.iter().enumerate() {
        base_offset[f] = acc;
        acc += facts.functions.len();
    }
    let mut head_id = 0usize;
    for head_facts in &head.files {
        if let Some(bf) = base.file(&head_facts.path) {
            let base_facts = &base.files[bf];
            let base_start = base_offset[bf];
            let same_text = match (head.snapshot.text(&head_facts.path), base.snapshot.text(&head_facts.path)) {
                (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a == b,
                _ => false,
            };
            if same_text && base_facts.functions.len() == head_facts.functions.len() {
                for idx in 0..head_facts.functions.len() {
                    if let Some(s) = base.summaries.get(base_start + idx) {
                        out[head_id + idx] = s.clone();
                    }
                }
            } else {
                for (idx, hf) in head_facts.functions.iter().enumerate() {
                    if let Some(bidx) = base_facts
                        .functions
                        .iter()
                        .position(|bfn| bfn.name == hf.name && bfn.class == hf.class && bfn.content == hf.content)
                        && let Some(s) = base.summaries.get(base_start + bidx)
                    {
                        out[head_id + idx] = s.clone();
                    }
                }
            }
        }
        head_id += head_facts.functions.len();
    }
    out
}

/// Rules that require `semantics::solve`, `flow::report`, `MachineIndex`, or heavy `study/*`
/// proof engines — skipped by [`rebuild_light`] (reusing `base.program_rule_findings`) and always
/// re-verified by full `rebuild_checked` on the composed end-state and on semantic/flow moves.
pub(crate) fn is_heavy_program_rule(rule_id: &str) -> bool {
    if proof_rule_triggers(rule_id).is_some() {
        return true;
    }
    matches!(
        rule_id,
        // Remaining study/proof rules
        "absent-consumer-break"
            | "array-length-string-invalidation"
            | "ci-typecheck-blind-spot"
            | "destructuring-elision-slot-shift"
            | "duplicate-constructor-projection"
            | "duplicate-index-policy"
            | "duplicate-listener-dispatch"
            | "duplicate-literal-catalog"
            | "duplicate-regexp-language"
            | "duplicate-retry-protocol"
            | "fragmented-permit-deadlock"
            | "incremental-line-break-drift"
            | "inherited-error-node"
            | "missing-generated-value-encoder"
            | "multivalue-field-loss"
            | "namespace-default-substitution"
            | "redundant-sort-pass"
            | "repeated-immutable-map-rebuild"
            | "response-encoding-drift"
            | "same-value-zero-folding"
            | "schema-allof-false-accept"
            | "schema-import-emission-drift"
            | "schema-length-unit-mismatch"
            | "shadowed-conditional-export"
            | "transaction-boundary-leak"
            | "valued-branch-pruning"
            | "wire-identity-drift"
            // Flow rules (`flow_protocol`, `flow_react`, `flow_regex`, `flow_taint`, `flow_value`)
            | "ambient-state-across-await"
            | "delayed-rejection"
            | "dropped-callback-promise"
            | "dropped-disposer"
            | "reentrant-acquire"
            | "resource-leak-on-error-path"
            | "stream-pipe-unhandled-error"
            | "sync-io-in-async-handler"
            | "unbounded-retention-chain"
            | "unchecked-fetch-status"
            | "unhandled-node-callback-error"
            | "unsettled-promise"
            | "use-after-close"
            | "direct-state-or-prop-mutation"
            | "invalid-dom-event-usage"
            | "render-phase-impurity-or-ref-access"
            | "stale-state-in-deferred-callback"
            | "unstable-dep-effect-loop"
            | "broken-regex"
            | "non-global-regex-in-all-method"
            | "stateful-regex-lastindex"
            | "eval-or-script-url"
            | "glob-pattern-injection"
            | "incomplete-url-host-check"
            | "path-traversal-fs-sink"
            | "prefix-containment-without-boundary"
            | "request-forgery"
            | "timing-unsafe-secret-compare"
            | "unescaped-template-context"
            | "unsafe-dynamic-regexp"
            | "unvalidated-postmessage-origin"
            | "url-authority-injection"
            | "weak-crypto"
            | "aliased-input-mutation"
            | "broken-sort-comparator"
            | "dead-overwrite-before-read"
            | "error-enumeration-loss"
            | "explicit-undefined-override"
            | "falsy-caught-value"
            | "invalid-loop-direction"
            | "loop-mutation-index-skip"
            | "lossy-json-stringify"
            | "lossy-split-index"
            | "meaningful-falsy-conflation"
            | "null-deref-on-feasible-path"
            | "nullable-guard-gap-on-any"
            | "numeric-contract-violation"
            | "partial-function-on-external-text"
            | "prototype-chain-lookup"
            | "shared-constant-mutation"
            | "single-iteration-loop"
            | "unassigned-variable-read"
            | "unchecked-index-deref"
            | "unconditional-recursion"
            | "unmodified-loop-condition"
            // State-machine rules
            | "impossible-states"
            | "state-explosion"
            | "boolean-state-soup"
            | "exclusive-optional-fields"
            | "redundant-state-flag"
            // Summary / semantic-call-graph rules
            | "forwarding-chain"
            | "leaky-seam"
            | "missing-abort-propagation"
            | "mutating-query"
            | "stacked-retry"
            | "test-without-assertion"
            | "unused-result"
            | "unbounded-concurrency"
            | "param-mutation"
            | "ignored-pure-return"
            | "unthrowing-try"
            | "rules-of-hooks"
    )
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
