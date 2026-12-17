//! Follow runtime edges from user observations. Only the summary graph sees installed bodies.
//! The two hosts share parsing, but never a resolution or module instance.

use super::{boundaries, calls, externals_cache, link, summaries};
use crate::config::Policy;
use crate::flow::platform;
use crate::front::library::{self, Disk, Edge, Module, Runtime};
use crate::model::{
    ArgShape, Callee, Const, Demand, Effects, Evolution, ExportSource, FileFacts, FileId, FlowResults, Frontier, Geometry, LibraryFile,
    LibraryFunction, LibrarySummaries, Liveness, MutationKind, Op, Origin, Program, RepoPath, Resolution, Slot, Summary, SymbolGraph, Term,
    Trust, Uses,
};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use xxhash_rust::xxh3::xxh3_64;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Operation {
    Load,
    Read,
    Call,
    Construct,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct DemandKey {
    pub importer: RepoPath,
    pub specifier: String,
    pub edge_kind: Edge,
    pub conditions: Runtime,
    pub export_path: Vec<String>,
    pub operation: Operation,
    pub argument_shape: Vec<String>,
    pub capture_class: Vec<(usize, usize)>,
}

#[derive(Clone, Default, Debug, serde::Serialize)]
pub struct Stats {
    pub requested: usize,
    pub resolved: usize,
    pub parsed: usize,
    pub reached: usize,
    pub partially_answered: usize,
    pub exact: usize,
    pub open: usize,
    pub builtin_model: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Completeness {
    pub throws: bool,
    pub writes: bool,
    pub result: bool,
    pub callbacks: bool,
}

impl Completeness {
    fn of(summary: &Summary) -> Self {
        let closed = summary.trust == Trust::Exact && !summary.effects.has(Effects::UNKNOWN);
        Self {
            throws: closed || summary.throws.may(),
            writes: closed || summary.params.iter().any(|p| p.mutates.kind != MutationKind::None),
            result: summary.trust == Trust::Exact && !matches!(summary.ret.origin, Origin::Mixed | Origin::Unknown),
            callbacks: closed || summary.params.iter().any(|p| p.invoked.now || p.invoked.later),
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct DemandSig {
    pub importer: RepoPath,
    pub specifier: String,
    pub edge_kind: Edge,
    pub conditions: Runtime,
    pub export_path: Vec<String>,
    pub resolution: Resolution,
}

pub(super) type EntryPath = (RepoPath, String, Edge, String, usize);
pub(super) type DemandedImports = BTreeMap<(RepoPath, String, Edge, String), Vec<(FileId, usize)>>;

#[derive(Clone)]
pub(super) struct ReuseKey {
    pub root: Option<PathBuf>,
    pub rev: Option<String>,
    pub demands: Vec<DemandSig>,
    pub manifests: Vec<(RepoPath, u64)>,
    /// `(path, byte_len, mtime_nanos)` metadata stamp for fast unchanged-install verification.
    pub disk_files: Vec<(PathBuf, u64, u128)>,
    pub unresolved: Vec<(RepoPath, String, Runtime, Edge)>,
    pub lib_touches_user: bool,
    pub user_deps: BTreeSet<RepoPath>,
    pub user_file_count: usize,
    pub user_fn_count: usize,
    pub entry_paths: Vec<EntryPath>,
    pub has_user_refs: bool,
}

fn disk_stamp(path: &Path) -> Option<(u64, u128)> {
    let meta = std::fs::metadata(path).ok()?;
    let mtime = meta.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?.as_nanos();
    Some((meta.len(), mtime))
}

#[derive(Default)]
pub struct Report {
    blobs: Blobs,
    pub stats: Stats,
    pub library: LibrarySummaries,
    reuse: Option<ReuseKey>,
    /// True when this report was reused directly from `previous` via `try_reuse` (identical library
    /// summaries, differing only by any remapped `user_fn_count`/`user_file_count` offset).
    pub(crate) reused_from_prev: bool,
}

type Entry = (FileId, usize, String);

fn demand_sigs(program: &Program, demands: &BTreeMap<DemandKey, Vec<(FileId, usize)>>) -> (Vec<DemandSig>, DemandedImports) {
    let mut sigs = BTreeSet::new();
    let mut demanded_imports = DemandedImports::new();
    for (k, indices) in demands {
        let name = k.export_path.join(".");
        let locs = demanded_imports.entry((k.importer.clone(), k.specifier.clone(), k.edge_kind, name)).or_default();
        for &(f, i) in indices {
            if !locs.contains(&(f, i)) {
                locs.push((f, i));
            }
            sigs.insert(DemandSig {
                importer: k.importer.clone(),
                specifier: k.specifier.clone(),
                edge_kind: k.edge_kind,
                conditions: k.conditions,
                export_path: k.export_path.clone(),
                resolution: program.resolutions[f][i].clone(),
            });
        }
    }
    (sigs.into_iter().collect(), demanded_imports)
}

fn snapshot_manifests(program: &Program) -> Vec<(RepoPath, u64)> {
    program
        .snapshot
        .texts()
        .filter(|(p, _)| matches!(p.file_name(), "package.json" | "pnpm-workspace.yaml"))
        .map(|(p, t)| (p.clone(), xxh3_64(t.as_bytes())))
        .collect()
}

fn try_reuse(
    program: &Program,
    prev: &Program,
    sigs: &[DemandSig],
    manifests: &[(RepoPath, u64)],
    demanded_imports: &DemandedImports,
) -> Option<Report> {
    let key = prev.installed.reuse.as_ref()?;
    if program.snapshot.root != key.root || program.snapshot.rev != key.rev || manifests != key.manifests.as_slice() {
        return None;
    }
    let same_counts = program.files.len() == key.user_file_count && program.calls.functions.len() == key.user_fn_count;
    if key.lib_touches_user || key.has_user_refs {
        for path in &key.user_deps {
            let old_f = prev.file(path)?;
            let new_f = program.file(path)?;
            if !std::ptr::eq(&*prev.files[old_f], &*program.files[new_f]) {
                return None;
            }
            if key.has_user_refs && (old_f != new_f || prev.functions_of(old_f) != program.functions_of(new_f)) {
                return None;
            }
        }
    }
    fn parent_dir(p: &RepoPath) -> &Path {
        Path::new(p.as_str()).parent().unwrap_or_else(|| Path::new(""))
    }
    let exact_demands = sigs == key.demands.as_slice();
    if !exact_demands {
        let dir_demands: BTreeSet<_> = key
            .demands
            .iter()
            .map(|d| (parent_dir(&d.importer), &d.specifier, d.edge_kind, d.conditions, &d.export_path, &d.resolution))
            .collect();
        // Subset & same-directory sibling reuse: deleting/moving imports within an existing
        // package directory leaves every library resolution and summary identical once every
        // `user_deps` file is verified unchanged above.
        let all_covered = sigs.iter().all(|s| {
            key.demands.binary_search(s).is_ok()
                || dir_demands.contains(&(parent_dir(&s.importer), &s.specifier, s.edge_kind, s.conditions, &s.export_path, &s.resolution))
        });
        if !all_covered {
            return None;
        }
    }
    let disk_unchanged =
        key.disk_files.par_iter().all(|(path, len, mtime)| disk_stamp(path).is_some_and(|(l, m)| l == *len && m == *mtime));
    if !disk_unchanged {
        return None;
    }
    if !key.unresolved.is_empty()
        && program.snapshot.rev.is_none()
        && let Some(root) = program.snapshot.root.as_ref()
    {
        let mut disk = Disk::new(&program.snapshot);
        for (importer, specifier, host, edge_kind) in &key.unresolved {
            if disk.resolve(&root.join(importer.as_str()), specifier, *host, *edge_kind).is_some() {
                return None;
            }
        }
    }
    let prev_lib = &prev.installed.library;
    let mut entries: BTreeMap<(FileId, usize), BTreeMap<String, usize>> = BTreeMap::new();
    let mut matched_exact: BTreeSet<(RepoPath, String, Edge, String)> = BTreeSet::new();
    for (path, specifier, edge_kind, name, target_idx) in &key.entry_paths {
        let lookup = (path.clone(), specifier.clone(), *edge_kind, name.clone());
        let Some(locs) = demanded_imports.get(&lookup) else {
            if exact_demands {
                return None;
            }
            continue;
        };
        matched_exact.insert(lookup);
        for &(new_file, import_idx) in locs {
            entries.entry((new_file, import_idx)).or_default().insert(name.clone(), *target_idx);
        }
    }
    if !exact_demands && matched_exact.len() < demanded_imports.len() {
        let mut by_dir: BTreeMap<(&Path, &str, Edge, &str, Vec<Runtime>), usize> = BTreeMap::new();
        for (path, specifier, edge_kind, name, target_idx) in &key.entry_paths {
            let runtimes = Runtime::of(path.as_str()).to_vec();
            by_dir.entry((parent_dir(path), specifier.as_str(), *edge_kind, name.as_str(), runtimes)).or_insert(*target_idx);
        }
        for (lookup, locs) in demanded_imports {
            if matched_exact.contains(lookup) {
                continue;
            }
            let (path, specifier, edge_kind, name) = lookup;
            let runtimes = Runtime::of(path.as_str()).to_vec();
            if let Some(&target_idx) = by_dir.get(&(parent_dir(path), specifier.as_str(), *edge_kind, name.as_str(), runtimes)) {
                for &(new_file, import_idx) in locs {
                    entries.entry((new_file, import_idx)).or_default().insert(name.clone(), target_idx);
                }
            }
        }
    }
    let mut summaries = prev_lib.summaries.clone();
    if !same_counts {
        let new_files = program.files.len();
        let new_fns = program.calls.functions.len();
        for summary in &mut summaries {
            summary.forwards_to =
                summary.forwards_to.map(|to| if to >= key.user_fn_count { new_fns + (to - key.user_fn_count) } else { to });
            for fact in &mut summary.outer {
                if fact.file >= key.user_file_count {
                    fact.file = new_files + (fact.file - key.user_file_count);
                }
            }
        }
    }
    let mut next_key = key.clone();
    next_key.user_file_count = program.files.len();
    next_key.user_fn_count = program.calls.functions.len();
    Some(Report {
        blobs: prev.installed.blobs.clone(),
        stats: prev.installed.stats.clone(),
        library: LibrarySummaries {
            files: prev_lib.files.clone(),
            functions: prev_lib.functions.clone(),
            summaries,
            entries,
            demanded: prev_lib.demanded,
            summarized: prev_lib.summarized,
            packages_demanded: prev_lib.packages_demanded,
            packages_summarized: prev_lib.packages_summarized,
            files_loaded: prev_lib.files_loaded,
            truncated: prev_lib.truncated,
        },
        reuse: Some(next_key),
        reused_from_prev: true,
    })
}

/// Include unresolved requests even on a snapshot without an install. Reuses the previous
/// report when external demands, manifests, and resolved on-disk library files are unchanged.
pub fn load(program: &Program, policy: &Policy, previous: Option<&Program>) -> Report {
    let demands = demand(program);
    let (sigs, demanded_imports) = demand_sigs(program, &demands);
    let manifests = snapshot_manifests(program);
    if let Some(prev) = previous
        && let Some(reused) = try_reuse(program, prev, &sigs, &manifests, &demanded_imports)
    {
        return reused;
    }
    if previous.is_none()
        && let Some(cached) = externals_cache::load(program, &sigs, &manifests, &demanded_imports)
    {
        return Report {
            blobs: Default::default(),
            stats: cached.stats,
            library: cached.library,
            reuse: Some(cached.reuse),
            reused_from_prev: false,
        };
    }
    let mut report = Report::default();
    let mut disk = Disk::new(&program.snapshot);
    let mut cache = Cache { previous: previous.map(|p| &p.installed.blobs), ..Cache::default() };
    let mut entries = BTreeMap::<Entry, BTreeSet<usize>>::new();
    let mut observed = BTreeMap::<Entry, BTreeSet<Runtime>>::new();
    let mut graphs = Vec::new();
    let mut paths = BTreeSet::new();
    let mut requested = BTreeSet::new();
    let mut packages = BTreeSet::new();
    let mut answered = BTreeSet::new();
    let mut installed = BTreeSet::new();
    let mut unresolved = Vec::new();
    for host in [Runtime::Node, Runtime::Browser] {
        let mut queue = BTreeSet::new();
        let mut roots = BTreeMap::new();
        let mut graph = Graph::default();
        for (key, indices) in demands.iter().filter(|(k, _)| k.conditions == host) {
            let name = key.export_path.join(".");
            let (file, import) = indices[0];
            let resolution = &program.resolutions[file][import];
            if matches!(resolution, Resolution::Builtin) || platform::import(resolution, &key.specifier, &name).is_some() {
                if platform::import(resolution, &key.specifier, &name).is_some() {
                    report.stats.builtin_model += 1;
                    if let Resolution::External(_) = resolution
                        && let Some(path) = program
                            .snapshot
                            .root
                            .as_ref()
                            .and_then(|root| disk.resolve(&root.join(key.importer.as_str()), &key.specifier, host, key.edge_kind))
                    {
                        for &(file, import) in indices {
                            graph.links.insert((program.files[file].path.clone(), import), path.clone());
                        }
                    }
                } else {
                    report.stats.open += 1;
                }
                continue;
            }
            let path = program
                .snapshot
                .root
                .as_ref()
                .and_then(|root| disk.resolve(&root.join(key.importer.as_str()), &key.specifier, host, key.edge_kind));
            if key.edge_kind == Edge::Type {
                if path.is_none() {
                    unresolved.push((key.importer.clone(), key.specifier.clone(), host, key.edge_kind));
                }
                report.stats.resolved += usize::from(path.is_some());
                report.stats.exact += usize::from(path.is_some());
                report.stats.open += usize::from(path.is_none());
                continue;
            }
            let package = match resolution {
                Resolution::External(p) => p.as_str(),
                _ => key.specifier.as_str(),
            };
            let identity = path.clone().unwrap_or_else(|| PathBuf::from(package));
            if !name.is_empty() {
                requested.insert((identity.clone(), key.specifier.clone(), name.clone()));
                packages.insert((package, disk.manifests.get(&identity).unwrap_or(&identity).clone()));
            }
            let Some(path) = path else {
                unresolved.push((key.importer.clone(), key.specifier.clone(), host, key.edge_kind));
                report.stats.open += 1;
                continue;
            };
            report.stats.resolved += 1;
            queue.insert((path.clone(), name.clone()));
            for &(file, import) in indices {
                graph.links.insert((program.files[file].path.clone(), import), path.clone());
            }
            roots.insert(key, (path, package));
        }
        if roots.is_empty() {
            continue;
        }
        let root = program.snapshot.root.as_deref().unwrap();
        #[cfg(feature = "profiling")]
        let t_follow = std::time::Instant::now();
        graph.follow(root, host, &mut disk, &mut cache, policy, queue);
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"ext-follow\",\"host\":\"{host:?}\",\"ms\":{},\"files\":{}}}",
            t_follow.elapsed().as_millis(),
            graph.files.len()
        );
        paths.extend(graph.files.keys().cloned());
        graphs.push((host, graph, roots));
    }
    if graphs.len() == 2 && graphs[0].1.links == graphs[1].1.links && graphs[0].1.reached == graphs[1].1.reached {
        let (_, _, other) = graphs.pop().unwrap();
        graphs[0].2.extend(other);
    }
    let mut user_deps = BTreeSet::new();
    let mut lib_touches_user = false;
    let mut has_user_refs = false;
    let mut reached_flows_total = 0usize;
    let processed_graphs: Vec<_> = graphs
        .into_par_iter()
        .map(|(_, graph, roots)| {
            let root = program.snapshot.root.as_deref().unwrap();
            #[cfg(feature = "profiling")]
            let t0 = std::time::Instant::now();
            let (mut joined, _joined_users) = graph.program(program, &disk);
            #[cfg(feature = "profiling")]
            let ms_prog = t0.elapsed().as_millis();
            let is_lib_file: Vec<bool> = joined.files.iter().map(|facts| program.file(&facts.path).is_none()).collect();
            let mut lib_roots = BTreeSet::new();
            let mut resolved_roots = Vec::with_capacity(roots.len());
            for (key, (path, package)) in roots {
                let name = key.export_path.join(".");
                let target = joined.file(&repo_path(root, &path)).and_then(|file| {
                    if name.is_empty() {
                        return None;
                    }
                    trace(&joined, file, &name)
                });
                if let Some(t) = target
                    && is_lib_file[joined.calls.functions[t].0]
                {
                    lib_roots.insert(t);
                }
                resolved_roots.push((key, path, package, name, target));
            }
            // Map repo paths back to their `Graph` modules so dynamic `import(...)` loads inside
            // reached library functions also seed their lazy target files' reached exports.
            let modules_by_repo: std::collections::HashMap<RepoPath, (&PathBuf, &Arc<Module>)> =
                graph.files.iter().map(|(abs, m)| (repo_path(root, abs), (abs, m))).collect();
            let mut lazy_files_seeded = BTreeSet::new();
            // Scope `boundaries::Index::installed_for` to functions reachable from user code or demanded
            // library exports instead of walking 250k+ unreachable internal bundler functions.
            let total_fns = joined.calls.functions.len();
            let mut allowed = vec![false; total_fns];
            let mut bfs: Vec<usize> = Vec::new();
            for (id, &(f, _)) in joined.calls.functions.iter().enumerate() {
                if !is_lib_file[f] || lib_roots.contains(&id) {
                    allowed[id] = true;
                    bfs.push(id);
                }
            }
            while let Some(id) = bfs.pop() {
                let (f, idx) = joined.calls.functions[id];
                let base = joined.functions_of(f).start;
                for &inner in &joined.calls.inner[id] {
                    if !allowed[inner] {
                        allowed[inner] = true;
                        bfs.push(inner);
                    }
                }
                for target in joined.calls.targets[id].iter().flatten() {
                    if !allowed[*target] {
                        allowed[*target] = true;
                        bfs.push(*target);
                    }
                }
                if let Some(Some(body)) = joined.files[f].flows.get(idx) {
                    for op in &body.ops {
                        if let Op::Closure { function, .. } = op {
                            let cid = base + *function;
                            if cid < total_fns && !allowed[cid] {
                                allowed[cid] = true;
                                bfs.push(cid);
                            }
                        }
                    }
                }
                if is_lib_file[f]
                    && let Some((_, module)) = modules_by_repo.get(&joined.files[f].path)
                    && let Some(loads) = module.loads.get(&Some(idx))
                {
                    for &imp in loads {
                        let Some(target_abs) = graph.links.get(&(joined.files[f].path.clone(), imp)) else {
                            continue;
                        };
                        if !lazy_files_seeded.insert(target_abs.clone()) {
                            continue;
                        }
                        let target_repo = repo_path(root, target_abs);
                        let Some(tf) = joined.file(&target_repo) else { continue };
                        if !is_lib_file[tf] {
                            continue;
                        }
                        let tbase = joined.functions_of(tf).start;
                        if let Some(reached_fns) = graph.reached.get(target_abs) {
                            for &tidx in reached_fns {
                                let tid = tbase + tidx;
                                if tid < total_fns {
                                    lib_roots.insert(tid);
                                    if !allowed[tid] {
                                        allowed[tid] = true;
                                        bfs.push(tid);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            #[cfg(feature = "profiling")]
            let t1 = std::time::Instant::now();
            let contracts = boundaries::Index::installed_for(&joined, &graph.versions(&disk), Some(&allowed));
            contracts.connect(&mut joined);
            #[cfg(feature = "profiling")]
            let ms_bound = t1.elapsed().as_millis();
            // Compute exact user files reached from `lib_roots` after `contracts.connect`.
            let mut lib_seen = vec![false; total_fns];
            let mut lbfs: Vec<usize> = lib_roots.iter().copied().collect();
            for &id in &lbfs {
                lib_seen[id] = true;
            }
            let mut local_user_deps = BTreeSet::new();
            while let Some(id) = lbfs.pop() {
                let (f, idx) = joined.calls.functions[id];
                if !is_lib_file[f] {
                    local_user_deps.insert(joined.files[f].path.clone());
                    continue;
                }
                let base = joined.functions_of(f).start;
                for &inner in &joined.calls.inner[id] {
                    if !lib_seen[inner] {
                        lib_seen[inner] = true;
                        lbfs.push(inner);
                    }
                }
                for target in joined.calls.targets[id].iter().flatten() {
                    if !lib_seen[*target] {
                        lib_seen[*target] = true;
                        lbfs.push(*target);
                    }
                }
                if let Some(Some(body)) = joined.files[f].flows.get(idx) {
                    for op in &body.ops {
                        if let Op::Closure { function, .. } = op {
                            let cid = base + *function;
                            if cid < total_fns && !lib_seen[cid] {
                                lib_seen[cid] = true;
                                lbfs.push(cid);
                            }
                        }
                    }
                }
            }
            #[cfg(feature = "profiling")]
            let t2 = std::time::Instant::now();
            let mut solved = summaries::compute_reached(&joined, &lib_roots);
            contracts.transfer(&joined, &mut solved);
            #[cfg(feature = "profiling")]
            eprintln!(
                "{{\"stage\":\"ext-graph\",\"prog_ms\":{ms_prog},\"bound_ms\":{ms_bound},\"sum_ms\":{},\"lib_roots\":{},\"allowed_fns\":{},\"joined_fns\":{total_fns},\"user_deps\":{}}}",
                t2.elapsed().as_millis(),
                lib_roots.len(),
                allowed.iter().filter(|&&b| b).count(),
                local_user_deps.len()
            );
            (joined, is_lib_file, resolved_roots, lib_roots, solved, local_user_deps)
        })
        .collect();
    for (joined, is_lib_file, resolved_roots, lib_roots, mut solved, local_user_deps) in processed_graphs {
        let root = program.snapshot.root.as_deref().unwrap();
        if !local_user_deps.is_empty() {
            lib_touches_user = true;
            user_deps.extend(local_user_deps);
        }
        let mut ids = BTreeMap::new();
        let mut files = BTreeMap::new();
        for (f, facts) in joined.files.iter().enumerate() {
            if !is_lib_file[f] {
                continue;
            }
            let lib = report.library.files.len() + files.len();
            files.insert(f, lib);
            reached_flows_total += facts.flows.iter().flatten().count();
            for (i, id) in joined.functions_of(f).enumerate() {
                ids.insert(id, report.library.functions.len());
                report.library.functions.push((lib, i));
            }
        }
        let mut kept_entry_fns: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for tid in lib_roots {
            let (tf, ti) = joined.calls.functions[tid];
            kept_entry_fns.entry(tf).or_default().insert(ti);
        }
        for (key, path, package, name, target) in resolved_roots {
            if joined.file(&repo_path(root, &path)).is_none() {
                report.stats.open += 1;
                continue;
            }
            if name.is_empty() {
                report.stats.exact += 1;
                continue;
            }
            let Some(target) = target else {
                report.stats.open += 1;
                continue;
            };
            let Some(&id) = ids.get(&target) else {
                report.stats.open += 1;
                continue;
            };
            let (tf, ti) = joined.calls.functions[target];
            kept_entry_fns.entry(tf).or_default().insert(ti);
            let summary = &solved[target];
            let completeness = Completeness::of(summary);
            if summary.trust == Trust::Exact {
                answered.insert((path.clone(), key.specifier.clone(), name.clone()));
                installed.insert((package, disk.manifests.get(&path).unwrap_or(&path).clone()));
            }
            if summary.trust == Trust::Exact && !summary.effects.has(Effects::UNKNOWN) {
                report.stats.exact += 1;
            } else if completeness != Completeness::default() {
                report.stats.partially_answered += 1;
            } else {
                report.stats.open += 1;
            }
            for &(file, import) in &demands[key] {
                observed.entry((file, import, name.clone())).or_default().insert(key.conditions);
                entries.entry((file, import, name.clone())).or_default().insert(id);
            }
        }
        for &id in ids.keys() {
            let mut summary = std::mem::take(&mut solved[id]);
            summary.forwards_to = summary.forwards_to.map(|to| {
                let (file, index) = joined.calls.functions[to];
                if let Some(lib) = ids.get(&to) {
                    program.calls.functions.len() + lib
                } else {
                    has_user_refs = true;
                    program.functions_of(program.file(&joined.files[file].path).unwrap()).start + index
                }
            });
            for fact in &mut summary.outer {
                fact.file = match files.get(&fact.file) {
                    Some(f) => program.files.len() + f,
                    None => {
                        has_user_refs = true;
                        program.file(&joined.files[fact.file].path).unwrap()
                    }
                };
            }
            report.library.summaries.push(summary);
        }
        for (file, facts) in joined.files.into_iter().enumerate() {
            if files.contains_key(&file) {
                let keep = kept_entry_fns.get(&file);
                let functions = facts
                    .functions
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        let kept = keep.is_some_and(|s| s.contains(&i));
                        let has_flow = kept && facts.flows.get(i).and_then(Option::as_ref).is_some();
                        let returns_value = has_flow && flow_returns_value(&facts, i);
                        LibraryFunction {
                            name: f.name.clone(),
                            label: f.label().to_owned(),
                            span: f.span,
                            is_async: f.is_async,
                            has_flow,
                            returns_value,
                        }
                    })
                    .collect();
                report.library.files.push(LibraryFile { path: facts.path.clone(), functions });
            }
        }
    }
    let mut entry_paths: Vec<EntryPath> = Vec::new();
    let lib = &mut report.library;
    for ((file, import, name), targets) in entries {
        let mut targets = targets.into_iter();
        let Some(first) = targets.next() else { continue };
        let same = targets.all(|i| same_summary(program, lib, first, i));
        // The unqualified projection is safe only when every applicable host proved it.
        if same && observed[&(file, import, name.clone())].len() == Runtime::of(program.files[file].path.as_str()).len() {
            let imp = &program.files[file].imports[import];
            if let Some(edge_kind) = Edge::of(imp) {
                entry_paths.push((program.files[file].path.clone(), imp.specifier.clone(), edge_kind, name.clone(), first));
            }
            lib.entries.entry((file, import)).or_default().insert(name, first);
        }
    }
    lib.demanded = requested.len() as u32;
    lib.summarized = answered.len() as u32;
    lib.packages_demanded = packages.len() as u32;
    lib.packages_summarized = installed.len() as u32;
    lib.files_loaded = paths.len() as u32;
    report.stats.requested = demands.len();
    report.stats.parsed = cache.blobs.values().flatten().filter(|(_, m)| m.is_some()).count();
    report.stats.reached = reached_flows_total;
    let mut disk_paths: BTreeSet<PathBuf> = paths;
    for manifest in disk.manifests.values() {
        disk_paths.insert(manifest.clone());
    }
    let disk_files: Vec<(PathBuf, u64, u128)> = disk_paths
        .into_par_iter()
        .filter_map(|p| {
            let (len, mtime) = disk_stamp(&p)?;
            Some((p, len, mtime))
        })
        .collect();
    report.blobs = cache.blobs;
    let reuse = ReuseKey {
        root: program.snapshot.root.clone(),
        rev: program.snapshot.rev.clone(),
        demands: sigs,
        manifests,
        disk_files,
        unresolved,
        lib_touches_user,
        user_deps,
        user_file_count: program.files.len(),
        user_fn_count: program.calls.functions.len(),
        entry_paths,
        has_user_refs,
    };
    if previous.is_none() {
        externals_cache::store(program, &report.stats, &report.library, &reuse);
    }
    report.reuse = Some(reuse);
    report
}

fn flow_returns_value(facts: &FileFacts, index: usize) -> bool {
    let Some(Some(body)) = facts.flows.get(index) else { return false };
    let undefined = |local: u32| {
        let defs = body.ops.iter().filter(|op| op.defines() == Some(local));
        defs.clone().count() == 1 && defs.into_iter().all(|op| matches!(op, Op::Const { value: Const::Undefined, .. }))
    };
    body.order.iter().any(|(b, _)| matches!(body.blocks[*b as usize].term, Term::Return(Some(v)) if !undefined(v)))
}
/// Each host has its own file and function indices. Compare references by declaration
/// identity without merging either host's state or allocating a common module instance.
fn same_summary(user: &Program, lib: &LibrarySummaries, left: usize, right: usize) -> bool {
    let declaration = |i: usize| {
        let (file, index) = lib.functions[i];
        (&lib.files[file].path, index)
    };
    if declaration(left) != declaration(right) {
        return false;
    }
    let mut other = lib.summaries[right].clone();
    let first = &lib.summaries[left];
    let functions = user.calls.functions.len();
    if let (Some(a), Some(b)) = (first.forwards_to, other.forwards_to)
        && a >= functions
        && b >= functions
        && declaration(a - functions) == declaration(b - functions)
    {
        other.forwards_to = Some(a);
    }
    let files = user.files.len();
    for (a, b) in first.outer.iter().zip(&mut other.outer) {
        if a.file >= files && b.file >= files && lib.files[a.file - files].path == lib.files[b.file - files].path {
            b.file = a.file;
        }
    }
    first == &other
}

fn demand(program: &Program) -> BTreeMap<DemandKey, Vec<(FileId, usize)>> {
    let mut demands = BTreeMap::<DemandKey, Vec<_>>::new();
    for (file, facts) in program.files.iter().enumerate() {
        let mut add = |i: usize, name: &str, operation: Operation, shape: Vec<String>, captures: Vec<(usize, usize)>| {
            let import = &facts.imports[i];
            let Some(edge_kind) = Edge::of(import) else { return };
            if !matches!(program.resolutions[file][i], Resolution::External(_) | Resolution::Builtin) && !import.specifier.starts_with('#')
            {
                return;
            }
            for &conditions in Runtime::of(facts.path.as_str()) {
                let key = DemandKey {
                    importer: facts.path.clone(),
                    specifier: import.specifier.clone(),
                    edge_kind,
                    conditions,
                    export_path: if name.is_empty() { vec![] } else { vec![name.into()] },
                    operation: operation.clone(),
                    argument_shape: shape.clone(),
                    capture_class: captures.clone(),
                };
                let indices = demands.entry(key).or_default();
                if !indices.contains(&(file, i)) {
                    indices.push((file, i));
                }
            }
        };
        let mut called = BTreeSet::new();
        for (index, f) in facts.functions.iter().enumerate() {
            for c in &f.calls {
                if let Callee::Import { import, name } = &c.callee {
                    let shape = c
                        .shapes
                        .iter()
                        .map(|arg| match arg {
                            ArgShape::Undefined => "undefined".into(),
                            ArgShape::Literal(l) => l.clone(),
                            ArgShape::Object { keys, open } => format!("{keys:?}{open}"),
                            ArgShape::Other => "_".into(),
                        })
                        .collect();
                    let captures = facts
                        .functions
                        .iter()
                        .enumerate()
                        .filter(|(_, g)| g.parent == Some(index) && c.span.contains(g.span))
                        .map(|(i, _)| (file, i))
                        .collect();
                    add(*import, name, Operation::Call, shape, captures);
                    called.insert((*import, name.clone()));
                }
            }
            if let Some(body) = facts.flows.get(index).and_then(Option::as_ref) {
                for op in &body.ops {
                    if let Op::Call { new: true, callee: crate::model::CalleeRef::Value(to), .. } = op
                        && let Some(Op::LoadOuter { slot: Slot::Import { import, name }, .. }) =
                            body.ops.iter().find(|op| op.defines() == Some(*to))
                    {
                        add(*import, &facts.atoms[*name as usize], Operation::Construct, vec![], vec![]);
                    }
                }
            }
        }
        for (i, import) in facts.imports.iter().enumerate() {
            if import.type_only {
                add(i, "", Operation::Read, vec![], vec![]);
                continue;
            }
            let mut read = false;
            if let Uses::Names(names) = &import.uses {
                for n in names.iter().filter(|n| n.value) {
                    if !called.contains(&(i, n.name.clone())) {
                        add(i, &n.name, Operation::Read, vec![], vec![]);
                    }
                    read = true;
                }
                if !read && !names.is_empty() {
                    continue;
                }
            }
            if !read {
                let name = if matches!(import.uses, Uses::All { type_only: false }) { "*" } else { "" };
                add(i, name, Operation::Load, vec![], vec![]);
            }
        }
        for e in &facts.exports {
            if let ExportSource::Reexport { import, name } = &e.source
                && !e.type_only
            {
                add(*import, name, Operation::Read, vec![], vec![]);
            }
        }
    }
    demands
}

/// Content equality is checked on a hash hit. Path, resolution and singleton state stay per installation.
type Blob = (Arc<str>, Option<Arc<Module>>);

#[derive(Default)]
struct Cache<'a> {
    previous: Option<&'a Blobs>,
    files: BTreeMap<PathBuf, Option<Arc<Module>>>,
    blobs: Blobs,
}

type Blobs = BTreeMap<(u64, String), Vec<Blob>>;

impl Cache<'_> {
    fn read(&mut self, root: &Path, policy: &Policy, paths: BTreeSet<PathBuf>) {
        let texts: Vec<_> = paths
            .into_par_iter()
            .filter(|path| !self.files.contains_key(path))
            .map(|path| {
                let text = std::fs::read_to_string(&path).ok().map(Arc::<str>::from);
                (path, text)
            })
            .collect();
        let mut work = Vec::new();
        let mut copies = Vec::new();
        for (path, text) in texts {
            let Some(text) = text else {
                self.files.insert(path, None);
                continue;
            };
            let key = (xxh3_64(text.as_bytes()), path.extension().unwrap_or_default().to_string_lossy().into_owned());
            let bucket = self.blobs.entry(key.clone()).or_default();
            let at = bucket.iter().position(|(bytes, _)| *bytes == text).unwrap_or_else(|| {
                let at = bucket.len();
                if let Some(hit) = self.previous.and_then(|blobs| blobs.get(&key)).and_then(|b| b.iter().find(|(bytes, _)| *bytes == text))
                {
                    bucket.push(hit.clone());
                } else {
                    bucket.push((text.clone(), None));
                    work.push((key.clone(), at, repo_path(root, &path), text));
                }
                at
            });
            copies.push((path, key, at));
        }
        let done: Vec<_> =
            work.into_par_iter().map(|(key, at, path, text)| (key, at, library::facts(&path, &text, policy).map(Arc::new))).collect();
        for (key, at, parsed) in done {
            self.blobs.get_mut(&key).unwrap()[at].1 = parsed;
        }
        for (path, key, at) in copies {
            self.files.insert(path, self.blobs[&key][at].1.clone());
        }
    }
}

#[derive(Default)]
struct Graph {
    files: BTreeMap<PathBuf, Arc<Module>>,
    links: BTreeMap<(RepoPath, usize), PathBuf>,
    reached: BTreeMap<PathBuf, BTreeSet<usize>>,
}

impl Graph {
    fn versions(&self, disk: &Disk) -> BTreeMap<(RepoPath, usize), String> {
        self.links.iter().filter_map(|(edge, path)| Some((edge.clone(), disk.versions.get(path)?.clone()))).collect()
    }

    fn follow(
        &mut self,
        root: &Path,
        host: Runtime,
        disk: &mut Disk,
        cache: &mut Cache<'_>,
        policy: &Policy,
        mut queue: BTreeSet<(PathBuf, String)>,
    ) {
        let mut seen = BTreeSet::new();
        while !queue.is_empty() {
            cache.read(root, policy, queue.iter().map(|(p, _)| p.clone()).collect());
            for (path, name) in std::mem::take(&mut queue) {
                if !seen.insert((path.clone(), name.clone())) {
                    continue;
                }
                let Some(module) = &cache.files[&path] else { continue };
                let facts = &module.facts;
                let here = repo_path(root, &path);
                let mut stack = Vec::new();
                let mut request = |import: usize, name: &str| {
                    let source = &facts.imports[import];
                    let Some(edge) = Edge::of(source) else { return };
                    if edge == Edge::Type {
                        return;
                    }
                    if let Some(target) = disk.resolve(&path, &source.specifier, host, edge) {
                        self.links.insert((here.clone(), import), target.clone());
                        queue.insert((target, name.to_owned()));
                    }
                };
                if self.files.insert(path.clone(), module.clone()).is_none() {
                    for &i in module.loads.get(&None).into_iter().flatten() {
                        request(i, "");
                    }
                    for (i, name) in &module.eager {
                        request(*i, name);
                    }
                    stack.extend(module.initializers.iter().copied());
                }
                let mut explicit = false;
                for export in facts.exports.iter().filter(|e| !e.type_only && (name == "*" || e.name == name)) {
                    explicit = true;
                    match &export.source {
                        ExportSource::Local { .. } => stack.extend(module.exported.get(&export.name).into_iter().flatten().copied()),
                        ExportSource::Reexport { import, name } => request(*import, name),
                        ExportSource::Namespace { import } => request(*import, "*"),
                    }
                }
                if (!explicit || name == "*") && !matches!(name.as_str(), "" | "default") {
                    for &i in &facts.stars {
                        request(i, &name);
                    }
                }
                let reached = self.reached.entry(path.clone()).or_default();
                while let Some(index) = stack.pop() {
                    if !reached.insert(index) {
                        continue;
                    }
                    for &i in module.loads.get(&Some(index)).into_iter().flatten() {
                        match &facts.imports[i].uses {
                            Uses::Names(names) => {
                                for n in names.iter().filter(|n| n.value) {
                                    request(i, &n.name);
                                }
                            }
                            _ => request(i, "*"),
                        }
                    }
                    let f = &facts.functions[index];
                    for call in &f.calls {
                        match &call.callee {
                            Callee::Local(j) => stack.push(*j),
                            Callee::Import { import, name } => request(*import, name),
                            Callee::This(name) => stack.extend(
                                facts
                                    .functions
                                    .iter()
                                    .enumerate()
                                    .filter(|(_, g)| g.class == f.class && g.name.as_ref() == Some(name))
                                    .map(|(i, _)| i),
                            ),
                            _ => {}
                        }
                    }
                    if let Some(body) = facts.flows[index].as_ref() {
                        for op in &body.ops {
                            match op {
                                Op::Closure { function, .. } if !module.factories.contains(function) => stack.push(*function),
                                Op::LoadOuter { slot: Slot::Import { import, name }, .. } => request(*import, &facts.atoms[*name as usize]),
                                Op::LoadOuter { slot: Slot::Module(name), .. } => {
                                    let name = &facts.atoms[*name as usize];
                                    stack.extend(module.top_level.get(name).into_iter().flatten().copied());
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }
    fn program(&self, program: &Program, disk: &Disk) -> (Program, BTreeSet<RepoPath>) {
        let root = program.snapshot.root.as_deref().unwrap();
        let mut lib_files = Vec::new();
        for (path, module) in &self.files {
            let path_in_repo = repo_path(root, path);
            if program.file(&path_in_repo).is_some() {
                continue;
            }
            let reached = &self.reached[path];
            let mut facts = module.facts.clone();
            let needs_path = facts.path != path_in_repo;
            let needs_prune = facts.flows.iter().enumerate().any(|(i, flow)| flow.is_some() && !reached.contains(&i));
            if needs_path || needs_prune {
                if needs_path {
                    facts.path = path_in_repo;
                }
                if needs_prune {
                    for (index, flow) in facts.flows.iter_mut().enumerate() {
                        if !reached.contains(&index) {
                            *flow = None;
                        }
                    }
                }
            }
            lib_files.push(facts);
        }
        // Only include user files that can reach or be reached from a library importer.
        let mut rev: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
        for from in 0..program.files.len() {
            for (_, to, _) in program.imports.of(from) {
                rev[to].push(from);
            }
        }
        let mut connected = BTreeSet::new();
        let mut stack: Vec<FileId> = self.links.keys().filter_map(|(path, _)| program.file(path)).collect();
        while let Some(file) = stack.pop() {
            if !connected.insert(file) {
                continue;
            }
            for &importer in &rev[file] {
                if !connected.contains(&importer) {
                    stack.push(importer);
                }
            }
        }
        let mut forward: Vec<FileId> = connected.iter().copied().collect();
        while let Some(file) = forward.pop() {
            for (_, to, _) in program.imports.of(file) {
                if connected.insert(to) {
                    forward.push(to);
                }
            }
        }
        let mut user_deps = BTreeSet::new();
        for file in connected {
            user_deps.insert(program.files[file].path.clone());
            lib_files.push(program.files[file].clone());
        }
        lib_files.sort_by(|a, b| a.path.cmp(&b.path));
        let resolutions: Vec<Vec<_>> = lib_files
            .iter()
            .map(|facts| {
                let user = program.file(&facts.path);
                facts
                    .imports
                    .iter()
                    .enumerate()
                    .map(|(i, import)| {
                        if let Some(target) = self.links.get(&(facts.path.clone(), i))
                            && self.files.contains_key(target)
                        {
                            return Resolution::File(repo_path(root, target));
                        }
                        if let Some(file) = user {
                            return program.resolutions[file][i].clone();
                        }
                        if import.specifier.starts_with("node:") || disk.builtins.contains(&import.specifier) {
                            return Resolution::Builtin;
                        }
                        Resolution::External(import.specifier.clone())
                    })
                    .collect()
            })
            .collect();
        let count = lib_files.len();
        let imports = link::imports(&lib_files, &resolutions, vec![Vec::new(); count], |_| false);
        let calls = calls::graph(&lib_files, &link::Linker::new(&lib_files, &imports));
        let joined = Program {
            workspace: program.workspace.clone(),
            files: lib_files,
            local: Vec::new(),
            checker: Default::default(),
            machines: Default::default(),
            resolutions,
            imports,
            roots: BTreeSet::new(),
            referrers: BTreeMap::new(),
            liveness: vec![Liveness::Unknown; count],
            templated: vec![false; count],
            runtime_edges: vec![Vec::new(); count],
            calls,
            implementers: BTreeMap::new(),
            clones: Vec::new(),
            receiver_types: vec![Vec::new(); count],
            layers: Vec::new(),
            snapshot: program.snapshot.clone(),
            docs: Vec::new(),
            evolution: Evolution::default(),
            geometry: Geometry::default(),
            frontier: Frontier::default(),
            demand: Demand::default(),
            symbols: SymbolGraph::default(),
            summaries: Vec::new(),
            installed: Report::default(),
            flow: FlowResults::default(),
            ci_findings: std::sync::Arc::from([]),
            program_rule_findings: Default::default(),
        };
        (joined, user_deps)
    }
}

/// Resolve star diamonds by declaration identity. Two paths to the same binding are unambiguous.
fn trace(program: &Program, file: FileId, name: &str) -> Option<usize> {
    let mut visiting = vec![(file, name)];
    let mut seen = BTreeSet::new();
    let mut found = BTreeSet::new();
    while let Some((file, name)) = visiting.pop() {
        if !seen.insert((file, name)) {
            continue;
        }
        let facts = &program.files[file];
        let target = |i: usize| program.imports.edges[file][i].map(|(f, _)| f);
        let mut explicit = false;
        for export in facts.exports.iter().filter(|e| !e.type_only && e.name == name) {
            explicit = true;
            match &export.source {
                ExportSource::Local { .. } => {
                    found.extend(program.functions_of(file).filter(|id| program.function(*id).exported_as.iter().any(|e| e == name)));
                }
                ExportSource::Reexport { import, name } => visiting.push((target(*import)?, name.as_str())),
                ExportSource::Namespace { .. } => return None,
            }
        }
        if !explicit && name != "default" {
            for i in &facts.stars {
                if let Some(next) = target(*i) {
                    visiting.push((next, name));
                }
            }
        }
    }
    (found.len() == 1).then(|| found.pop_first().unwrap())
}

fn repo_path(root: &Path, path: &Path) -> RepoPath {
    RepoPath::new(path.strip_prefix(root).unwrap_or(path).to_string_lossy().replace('\\', "/"))
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::MutationKind;
    use crate::snapshot::Snapshot;
    use std::fs;

    /// What `setIt` does to its parameter, which it only hands to a library function that writes it.
    fn set_it(installed: bool) -> MutationKind {
        let root = tempfile::tempdir().unwrap();
        let lib = root.path().join("node_modules/lib");
        fs::create_dir_all(&lib).unwrap();
        fs::write(lib.join("package.json"), r#"{ "name": "lib", "main": "index.js" }"#).unwrap();
        fs::write(lib.join("index.js"), "exports.assign = function (target, value) {\n  target.value = value\n}\n").unwrap();
        let app = "import { assign } from 'lib'\nexport function setIt(o: { value?: number }) {\n  assign(o, 1)\n}\n";
        let mut snapshot = Snapshot::from_texts(&[("src/app.ts", app)]);
        snapshot.root = installed.then(|| root.path().to_path_buf());
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some("setIt")).unwrap();
        program.summaries[id].params[0].mutates.kind
    }

    #[test]
    fn a_library_summary_reaches_its_callers() {
        assert_eq!(set_it(false), MutationKind::None);
        assert_eq!(set_it(true), MutationKind::Writes);
    }
    #[test]
    fn only_a_current_install_in_this_checkout_can_supply_a_call() {
        let home = tempfile::tempdir().unwrap();
        let root = home.path().join("repo");
        let dependency = |dir: &std::path::Path, value: &str| {
            let path = dir.join("node_modules/example");
            fs::create_dir_all(&path).unwrap();
            fs::write(path.join("index.js"), value).unwrap();
        };
        let write = "export function set(o) {o.x=1}";
        dependency(home.path(), write);
        fs::create_dir_all(&root).unwrap();
        let mut snapshot = Snapshot::from_texts(&[("src/app.ts", "const {set: put}=require('example'); export function run(o){put(o)}")]);
        snapshot.root = Some(root.clone());
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let cold = |snap: &Snapshot| crate::program::build(snap, &policy).unwrap().0;
        let rebuild = |base| crate::program::rebuild(base, &snapshot, &policy, &Default::default()).unwrap().0;
        let missing = cold(&snapshot);
        assert!(missing.installed.library.entries.is_empty());
        dependency(&root, write);
        let installed = rebuild(&missing);
        assert_eq!(installed.installed.library.entries.len(), 1);
        assert_eq!(installed.summaries[0].params[0].mutates.kind, MutationKind::Writes);
        let warm = rebuild(&installed);
        let module = |p: &crate::model::Program| p.installed.blobs.values().next().unwrap()[0].1.clone().unwrap();
        assert!(std::sync::Arc::ptr_eq(&module(&installed), &module(&warm)));
        assert_eq!(cold(&snapshot).summaries, warm.summaries);
        dependency(&root, "export function set(o) {o.x+1}");
        let changed = rebuild(&warm);
        assert_eq!(changed.summaries[0].params[0].mutates.kind, MutationKind::None);
        assert_eq!(changed.summaries, cold(&snapshot).summaries);
        snapshot.rev = Some("old".into());
        let historical = cold(&snapshot);
        assert!(historical.installed.library.entries.is_empty());
        assert_eq!(historical.installed.stats.resolved, 0);
    }

    #[test]
    fn installed_wrappers_preserve_host_evidence_and_independent_effects() {
        use super::Completeness;
        use crate::model::Effects;
        let root = tempfile::tempdir().unwrap();
        let package = root.path().join("node_modules/bridge");
        fs::create_dir_all(&package).unwrap();
        let react = root.path().join("node_modules/react");
        fs::create_dir_all(&react).unwrap();
        fs::write(react.join("package.json"), r#"{"version":"19.2.1","main":"index.js"}"#).unwrap();
        fs::write(react.join("index.js"), "export function useState(x){return internals.H.useState(x)}").unwrap();
        fs::write(package.join("index.js"),"import { useState as cell } from 'react'; export function slot(){return cell(0)} export function useConfig(){return 1} export function check(x){if(!x)throw Error();return unknown(x)}").unwrap();
        let app = "import {slot,useConfig,check} from 'bridge'; export function render(){slot();useConfig();check(1)}";
        let mut snapshot = Snapshot::from_texts(&[("app.server.ts", app)]);
        snapshot.root = Some(root.path().to_path_buf());
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let report = &program.installed;
        let entries = &report.library.entries[&(0, 0)];
        let slot = &report.library.summaries[entries["slot"]];
        let use_config = &report.library.summaries[entries["useConfig"]];
        let check = &report.library.summaries[entries["check"]];
        assert!(slot.effects.has(Effects::HOOKS));
        assert!(!use_config.effects.has(Effects::HOOKS));
        let answer = Completeness::of(check);
        assert!(answer.throws && !answer.result);
        assert_eq!(report.stats.partially_answered, 1);
        assert_eq!(report.stats.parsed, 2);
    }
}
