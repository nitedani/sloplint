//! Whole-program prover for duplicated synchronous listener-dispatch loops
//! (`duplicate-listener-dispatch`).
//!
//! Detects clusters of `>= 3` structurally compatible listener-dispatch loops in the same
//! package/directory subtree that can be consolidated into a shared synchronous `visit` (and
//! optional `deliver`) helper without introducing a module import cycle or changing completion
//! timing, synchronous abort behavior, or per-listener byte-view ownership.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{
    CompletionAfterLoop, ErrorAbortMode, ExportSource, FileId, FileKind, ImportKind, ListenerDispatchLoop, Program, PromiseHandling,
    PromisePredicate, RepoPath,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MIN_CLUSTER_LOOPS: usize = 3;

pub static RULE: Rule = Rule {
    id: "duplicate-listener-dispatch",
    summary: "Three or more structurally compatible synchronous listener-dispatch loops can share a `visit`/`deliver` helper without altering completion timing, abort semantics, or byte-view ownership",
    help: "consolidate the duplicated snapshot-iterate-invoke-catch loops into a shared synchronous `visit` (and `deliver` for `Promise.all().finally()`) helper in a cycle-free module while keeping post-loop continuations and per-listener payload copies in place",
    profile: None,
    priority: Priority::P3,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &["duplicate-code", "near-duplicate"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Where the synthesized `visit` / `deliver` helpers should live without introducing a cycle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HelperPlacement {
    /// All matched loops are in one file: add private helpers in that file.
    Same(FileId),
    /// Append exported helpers to an existing cycle-free leaf helper module.
    Existing(FileId),
    /// Create a new cycle-free sibling helper module in the common directory.
    NewSibling(RepoPath),
}

/// Canonical resolved promise predicate shared across a cluster.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ResolvedPromisePredicate {
    None,
    Imported { file: FileId, export_name: String },
    LocalSameFile { file: FileId, name: String },
    InlineInstanceOf,
    InlineThenable,
}

/// One matched listener-dispatch loop site inside `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DispatchSite {
    pub file: FileId,
    pub loop_index: usize,
}

/// Shared index-aware payload transform (e.g. `forListener(value, list, i)`) used by all `deliver` sites.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeliverTransform {
    pub file: FileId,
    pub export_name: String,
    pub receiver_method: String,
}

/// One proven consolidatable cluster of `>= 3` compatible synchronous listener-dispatch loops.
#[derive(Clone, Debug)]
pub struct DispatchCluster {
    pub sites: Vec<DispatchSite>,
    pub primary: DispatchSite,
    pub handles_promises: bool,
    pub promise_predicate: ResolvedPromisePredicate,
    pub aborts_sync: bool,
    pub deliver_count: usize,
    pub shared_deliver_transform: Option<DeliverTransform>,
    pub placement: HelperPlacement,
}

/// Detect all cycle-free consolidatable listener-dispatch clusters across `program`.
pub fn detect(program: &Program) -> Vec<DispatchCluster> {
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct ClusterKey {
        subtree: String,
        handles_promises: bool,
        predicate: ResolvedPromisePredicate,
        aborts_sync: bool,
    }

    let mut buckets: BTreeMap<ClusterKey, Vec<DispatchSite>> = BTreeMap::new();
    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || file.listener_dispatch.loops.is_empty() {
            continue;
        }
        let subtree = subtree_key(program, file_id);
        for (loop_index, lp) in file.listener_dispatch.loops.iter().enumerate() {
            // Never consolidate loops inside an `async` enclosing function into a sync helper.
            if lp.is_async_enclosing {
                continue;
            }
            let Some(predicate) = resolve_promise_predicate(program, file_id, &lp.promise_predicate) else {
                continue;
            };
            let handles_promises = lp.promise_handling != PromiseHandling::SyncOnly;
            let aborts_sync = lp.error_abort != ErrorAbortMode::Never;
            let key = ClusterKey { subtree: subtree.clone(), handles_promises, predicate, aborts_sync };
            buckets.entry(key).or_default().push(DispatchSite { file: file_id, loop_index });
        }
    }

    if buckets.is_empty() {
        return Vec::new();
    }

    let value_deps = build_value_dep_graph(program);
    let mut clusters = Vec::new();

    for (key, mut sites) in buckets {
        if sites.len() < MIN_CLUSTER_LOOPS {
            continue;
        }
        sites.sort_by_key(|s| (s.file, loop_of(program, *s).span.start));

        // If `LocalSameFile` predicate was used, all sites are already guaranteed to be in that one file.
        if let ResolvedPromisePredicate::LocalSameFile { file: pred_file, .. } = key.predicate
            && sites.iter().any(|s| s.file != pred_file)
        {
            continue;
        }

        let deliver_sites: Vec<DispatchSite> = sites
            .iter()
            .copied()
            .filter(|&s| loop_of(program, s).completion_after_loop == CompletionAfterLoop::PromiseAllFinally)
            .collect();
        let deliver_count = deliver_sites.len();
        let shared_deliver_transform = if deliver_count >= 2 { resolve_shared_deliver_transform(program, &deliver_sites) } else { None };

        let dispatch_files: BTreeSet<FileId> = sites.iter().map(|s| s.file).collect();
        let mut helper_deps: BTreeSet<FileId> = BTreeSet::new();
        if let ResolvedPromisePredicate::Imported { file: pred_file, .. } = key.predicate {
            helper_deps.insert(pred_file);
        }
        if let Some(ref tf) = shared_deliver_transform {
            helper_deps.insert(tf.file);
        }

        let Some(placement) =
            choose_cycle_free_placement(program, &value_deps, &dispatch_files, &helper_deps, shared_deliver_transform.as_ref())
        else {
            continue;
        };

        let primary = sites[0];
        clusters.push(DispatchCluster {
            sites,
            primary,
            handles_promises: key.handles_promises,
            promise_predicate: key.predicate,
            aborts_sync: key.aborts_sync,
            deliver_count,
            shared_deliver_transform,
            placement,
        });
    }

    clusters
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for cluster in detect(program) {
        let primary_loop = loop_of(program, cluster.primary);
        let primary_path = &program.files[cluster.primary.file].path;
        let files_count = cluster.sites.iter().map(|s| s.file).collect::<BTreeSet<_>>().len();
        let helpers_label = if cluster.deliver_count >= 2 { "`visit`/`deliver`" } else { "`visit`" };
        let contract = describe_preserved_contract(program, &cluster);
        let message = format!(
            "{} compatible synchronous listener-dispatch loops across {} {} can share {helpers_label} while preserving {contract}",
            cluster.sites.len(),
            files_count,
            if files_count == 1 { "file" } else { "files" },
        );
        let subject = format!("{}::{}::{}", primary_loop.anchor, cluster.sites.len(), cluster.deliver_count);
        let mut finding = Finding::new(&RULE, primary_path, primary_loop.span, &primary_loop.anchor, &subject, message);
        finding.measure = cluster.sites.len() as u32;

        for &site in &cluster.sites {
            if site == cluster.primary {
                continue;
            }
            let lp = loop_of(program, site);
            finding.witness.push(Witness {
                path: program.files[site.file].path.clone(),
                span: lp.span,
                note: format!("compatible dispatch loop in `{}` ({})", lp.anchor, describe_loop_contract(lp)),
            });
        }
        out.push(finding);
    }
}

fn loop_of(program: &Program, site: DispatchSite) -> &ListenerDispatchLoop {
    &program.files[site.file].listener_dispatch.loops[site.loop_index]
}

fn describe_preserved_contract(program: &Program, cluster: &DispatchCluster) -> String {
    let mut parts = Vec::new();
    if cluster.deliver_count >= 2 {
        parts.push("`Promise.all().finally()` completion timing");
    } else {
        parts.push("synchronous completion timing");
    }
    if cluster.aborts_sync {
        if cluster.sites.iter().any(|&s| loop_of(program, s).error_handler_returns_abort_bool()) {
            parts.push("conditional sync abort");
        } else {
            parts.push("sync abort");
        }
    }
    if cluster.sites.iter().any(|&s| loop_of(program, s).copies_payload_inside_try) {
        parts.push("in-`try` payload copies");
    }
    if cluster.sites.iter().any(|&s| loop_of(program, s).uses_index_aware_payload_transform) {
        parts.push("index-aware byte ownership");
    }
    parts.join(", ")
}

fn describe_loop_contract(lp: &ListenerDispatchLoop) -> &'static str {
    match (lp.completion_after_loop, lp.copies_payload_inside_try, lp.uses_index_aware_payload_transform) {
        (CompletionAfterLoop::PromiseAllFinally, _, true) => "pending wait + index-aware payload transform",
        (CompletionAfterLoop::PromiseAllFinally, _, false) => "pending wait + Promise.all().finally()",
        (CompletionAfterLoop::ConditionalPostLoop, true, _) => "conditional continuation + in-try payload copy",
        (CompletionAfterLoop::ConditionalPostLoop, false, _) => "conditional post-loop continuation",
        (CompletionAfterLoop::Immediate, true, _) => "immediate completion + in-try payload copy",
        (CompletionAfterLoop::Immediate, false, _) => "immediate post-loop completion",
    }
}

fn subtree_key(program: &Program, file: FileId) -> String {
    let path = &program.files[file].path;
    if let Some(pkg) = program.workspace.package_of(path) {
        return pkg.dir.as_str().to_string();
    }
    // Outside a package manifest, group by the top-level directory segment (or root).
    path.as_str().split_once('/').map_or_else(String::new, |(top, _)| top.to_string())
}

fn resolve_promise_predicate(program: &Program, file: FileId, pred: &PromisePredicate) -> Option<ResolvedPromisePredicate> {
    match pred {
        PromisePredicate::None => Some(ResolvedPromisePredicate::None),
        PromisePredicate::InlineInstanceOf => Some(ResolvedPromisePredicate::InlineInstanceOf),
        PromisePredicate::InlineThenable => Some(ResolvedPromisePredicate::InlineThenable),
        PromisePredicate::Imported { import_idx, exported_name, .. } => {
            let (target_file, real_name) = resolve_export(program, file, *import_idx, exported_name)?;
            Some(ResolvedPromisePredicate::Imported { file: target_file, export_name: real_name })
        }
        PromisePredicate::LocalFn { name } => {
            // If this local function is exported, other files importing it will resolve to `(file, name)`.
            if program.files[file].exports.iter().any(|e| !e.type_only && e.name == *name) {
                Some(ResolvedPromisePredicate::Imported { file, export_name: name.clone() })
            } else {
                Some(ResolvedPromisePredicate::LocalSameFile { file, name: name.clone() })
            }
        }
    }
}

fn resolve_shared_deliver_transform(program: &Program, deliver_sites: &[DispatchSite]) -> Option<DeliverTransform> {
    let mut shared: Option<DeliverTransform> = None;
    for &site in deliver_sites {
        let lp = loop_of(program, site);
        let tf = lp.index_transform.as_ref()?;
        let (_, recv_method) = lp.list_receiver_call.as_ref()?;
        let (tf_file, tf_export) = match &tf.import {
            Some((imp_idx, exported)) => resolve_export(program, site.file, *imp_idx, exported)?,
            None => {
                if program.files[site.file].exports.iter().any(|e| !e.type_only && e.name == tf.local_name) {
                    (site.file, tf.local_name.clone())
                } else {
                    return None;
                }
            }
        };
        let cand = DeliverTransform { file: tf_file, export_name: tf_export, receiver_method: recv_method.clone() };
        match &shared {
            None => shared = Some(cand),
            Some(prev) if prev == &cand => {}
            Some(_) => return None,
        }
    }
    shared
}

fn resolve_export(program: &Program, from_file: FileId, import_idx: usize, export_name: &str) -> Option<(FileId, String)> {
    let mut cur_file = program.imports.target(from_file, import_idx)?;
    let mut cur_name = export_name.to_string();
    let mut visited = BTreeSet::new();

    for _ in 0..8 {
        if !visited.insert((cur_file, cur_name.clone())) {
            return None;
        }
        let facts = &program.files[cur_file];
        if let Some(exp) = facts.exports.iter().find(|e| !e.type_only && e.name == cur_name) {
            match &exp.source {
                ExportSource::Local { .. } => return Some((cur_file, cur_name)),
                ExportSource::Reexport { import, name } => {
                    cur_file = program.imports.target(cur_file, *import)?;
                    cur_name = name.clone();
                    continue;
                }
                ExportSource::Namespace { .. } => return None,
            }
        }
        let mut next = None;
        for &star_import in &facts.stars {
            let Some(target) = program.imports.target(cur_file, star_import) else { continue };
            if program.files[target].exports.iter().any(|e| !e.type_only && e.name == cur_name) || !program.files[target].stars.is_empty() {
                next = Some(target);
                break;
            }
        }
        cur_file = next?;
    }
    None
}

fn build_value_dep_graph(program: &Program) -> Vec<Vec<FileId>> {
    let mut adj = vec![Vec::new(); program.files.len()];
    for file in 0..program.files.len() {
        let mut targets = BTreeSet::new();
        for (imp_idx, target, _) in program.imports.of(file) {
            let imp = &program.files[file].imports[imp_idx];
            if !imp.type_only && matches!(imp.kind, ImportKind::Static | ImportKind::ReExport | ImportKind::Require) {
                targets.insert(target);
            }
        }
        adj[file] = targets.into_iter().collect();
    }
    adj
}

fn choose_cycle_free_placement(
    program: &Program,
    value_deps: &[Vec<FileId>],
    dispatch_files: &BTreeSet<FileId>,
    helper_deps: &BTreeSet<FileId>,
    shared_deliver_transform: Option<&DeliverTransform>,
) -> Option<HelperPlacement> {
    if dispatch_files.len() == 1 {
        let &only = dispatch_files.iter().next()?;
        return Some(HelperPlacement::Same(only));
    }

    let needs_ts = dispatch_files.iter().any(|&f| is_ts_path(&program.files[f].path));
    let common_dir = common_ancestor_dir(program, dispatch_files);

    // Rank 0: existing defining file of the shared index-aware transform (e.g. `listenerAnswer.ts`).
    if let Some(tf) = shared_deliver_transform
        && is_eligible_existing_host(program, tf.file, needs_ts, dispatch_files)
        && !existing_host_creates_cycle(value_deps, dispatch_files, helper_deps, tf.file)
    {
        return Some(HelperPlacement::Existing(tf.file));
    }

    // Rank 1: existing non-root leaf helper inside `common_dir` already imported by >= 2 dispatchers.
    let mut importer_counts: BTreeMap<FileId, usize> = BTreeMap::new();
    for &d in dispatch_files {
        for &target in &value_deps[d] {
            if !dispatch_files.contains(&target) {
                *importer_counts.entry(target).or_default() += 1;
            }
        }
    }
    let mut in_common: Vec<(usize, FileId)> = importer_counts
        .iter()
        .filter(|&(cand, &count)| {
            count >= 2
                && is_eligible_existing_host(program, *cand, needs_ts, dispatch_files)
                && program.files[*cand].path.is_under(&common_dir)
                && !existing_host_creates_cycle(value_deps, dispatch_files, helper_deps, *cand)
        })
        .map(|(&cand, &count)| (count, cand))
        .collect();
    in_common.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    if let Some(&(_, best)) = in_common.first() {
        return Some(HelperPlacement::Existing(best));
    }

    // Rank 2: new sibling helper module `<common_dir>/dispatchListeners.<ext>` if cycle-free.
    // Cycle-free iff no dependency in `helper_deps` can reach any dispatcher (0+ hops).
    if !new_sibling_creates_cycle(value_deps, dispatch_files, helper_deps) {
        let ext = if needs_ts { "ts" } else { "js" };
        if let Some(path) = fresh_sibling_path(program, &common_dir, ext) {
            return Some(HelperPlacement::NewSibling(path));
        }
    }

    // Rank 3: if a dispatcher itself defines a required helper dependency (so a new sibling would
    // cycle back through it), check if placing the exported helper in that dependency file is cycle-free.
    for &dep in helper_deps {
        if is_eligible_host_allowing_dispatcher(program, dep, needs_ts)
            && !existing_host_creates_cycle(value_deps, dispatch_files, helper_deps, dep)
        {
            return Some(HelperPlacement::Existing(dep));
        }
    }

    None
}

fn is_eligible_existing_host(program: &Program, cand: FileId, needs_ts: bool, dispatch_files: &BTreeSet<FileId>) -> bool {
    !dispatch_files.contains(&cand) && is_eligible_host_allowing_dispatcher(program, cand, needs_ts)
}

fn is_eligible_host_allowing_dispatcher(program: &Program, cand: FileId, needs_ts: bool) -> bool {
    let facts = &program.files[cand];
    if facts.kind != FileKind::Source || !facts.parsed || program.roots.contains(&cand) {
        return false;
    }
    if needs_ts && !is_ts_path(&facts.path) {
        return false;
    }
    // Never pollute barrel index files.
    let fname = facts.path.file_name();
    !matches!(fname, "index.ts" | "index.tsx" | "index.mts" | "index.js" | "index.mjs")
}

/// True iff adding `{ d -> host | d in dispatch_files, d != host }` and `{ host -> dep | dep in helper_deps, dep != host }`
/// leaves `host` on any directed cycle in the module value-import graph.
fn existing_host_creates_cycle(
    value_deps: &[Vec<FileId>],
    dispatch_files: &BTreeSet<FileId>,
    helper_deps: &BTreeSet<FileId>,
    host: FileId,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for &n in value_deps[host].iter().chain(helper_deps.iter()) {
        if n != host && visited.insert(n) {
            queue.push_back(n);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if cur == host {
            return true;
        }
        // In the augmented graph, every dispatcher `d != host` gains an edge `d -> host`.
        if dispatch_files.contains(&cur) {
            return true;
        }
        for &next in &value_deps[cur] {
            if visited.insert(next) {
                queue.push_back(next);
            }
        }
    }
    false
}

/// True iff creating a new module `v` with `{ d -> v | d in dispatch_files }` and `{ v -> dep | dep in helper_deps }`
/// creates a cycle (iff any dispatcher is reachable from `helper_deps` in 0+ hops).
fn new_sibling_creates_cycle(value_deps: &[Vec<FileId>], dispatch_files: &BTreeSet<FileId>, helper_deps: &BTreeSet<FileId>) -> bool {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for &dep in helper_deps {
        if visited.insert(dep) {
            queue.push_back(dep);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if dispatch_files.contains(&cur) {
            return true;
        }
        for &next in &value_deps[cur] {
            if visited.insert(next) {
                queue.push_back(next);
            }
        }
    }
    false
}

fn common_ancestor_dir(program: &Program, files: &BTreeSet<FileId>) -> String {
    let mut iter = files.iter().map(|&f| {
        let mut parts: Vec<&str> = program.files[f].path.as_str().split('/').collect();
        parts.pop();
        parts
    });
    let Some(mut common) = iter.next() else { return String::new() };
    for parts in iter {
        let keep = common.iter().zip(&parts).take_while(|(a, b)| a == b).count();
        common.truncate(keep);
    }
    common.join("/")
}

fn fresh_sibling_path(program: &Program, dir: &str, ext: &str) -> Option<RepoPath> {
    let prefix = if dir.is_empty() { String::new() } else { format!("{dir}/") };
    let candidates =
        [format!("{prefix}dispatchListeners.{ext}"), format!("{prefix}listenerDispatch.{ext}"), format!("{prefix}visitListeners.{ext}")];
    for cand in candidates {
        let rp = RepoPath::new(cand);
        if program.snapshot.text(&rp).is_none() && program.file(&rp).is_none() {
            return Some(rp);
        }
    }
    None
}

fn is_ts_path(path: &RepoPath) -> bool {
    matches!(path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"))
}
