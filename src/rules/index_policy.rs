//! Whole-program rule (`divergent-index-policy`) for 3+ source files in the same package
//! implementing locally duplicated decimal-key or canonical ECMAScript array-index recognizers
//! with overlapping/divergent policies.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{
    ExportSource, FileId, FileKind, ImportKind, IndexPolicyKind, Program, RepoPath, Resolution, Uses, shortest_distinguishing_input,
};
use crate::workspace;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "divergent-index-policy",
    summary: "Three or more source files in the same package implement overlapping local decimal-key or array-index policies",
    help: "extract a private internal decimal-key helper with typed per-caller adapters and review the shortest distinguishing inputs separately",
    profile: None,
    priority: Priority::P3,
    category: Category::Duplication,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_DISTINCT_FILES: usize = 3;

/// One participating local decimal-key / array-index site inside a `divergent-index-policy` group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexPolicyMember {
    pub file: FileId,
    pub site_index: usize,
}

/// One detected package-level family of overlapping decimal-key / array-index recognizers.
#[derive(Clone, Debug)]
pub struct IndexPolicyGroup {
    pub package_dir: String,
    pub members: Vec<IndexPolicyMember>,
    pub policies: Vec<IndexPolicyKind>,
    /// Exact shortest distinguishing inputs across the group's policies (e.g. `["00", "4294967295"]`).
    pub distinguishing_inputs: Vec<String>,
    /// Target path of the synthesized zero-import private internal leaf helper module.
    pub leaf_path: RepoPath,
}

/// Detect all overlapping local decimal-key / array-index families across `program`.
pub fn detect(program: &Program) -> Vec<IndexPolicyGroup> {
    let observable_ns = namespace_observed_files(program);
    let runtime_adj = runtime_adjacency(program);

    let mut raw_groups: BTreeMap<String, Vec<IndexPolicyMember>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let ip = &facts.index_policy;
        if ip.sites.is_empty() || ip.has_reflection_hazard {
            continue;
        }
        if observable_ns.contains(&file) || in_runtime_cycle(&runtime_adj, file) {
            continue;
        }
        let pkg_dir = package_dir(program, file);
        for site_index in 0..ip.sites.len() {
            raw_groups.entry(pkg_dir.clone()).or_default().push(IndexPolicyMember { file, site_index });
        }
    }

    let mut groups = Vec::new();
    let mut reserved_paths: BTreeSet<RepoPath> = BTreeSet::new();

    for (pkg_dir, mut members) in raw_groups {
        members.sort_by(|a, b| {
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].index_policy.sites[a.site_index].decision_span;
            let sb = program.files[b.file].index_policy.sites[b.site_index].decision_span;
            (pa, sa).cmp(&(pb, sb))
        });

        let distinct_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
        if distinct_files.len() < MIN_DISTINCT_FILES {
            continue;
        }

        let policy_set: BTreeSet<IndexPolicyKind> =
            members.iter().map(|m| program.files[m.file].index_policy.sites[m.site_index].policy).collect();
        let policies: Vec<IndexPolicyKind> = policy_set.into_iter().collect();

        // Compute exact shortest distinguishing inputs across every adjacent pair of policies.
        let mut witnesses: BTreeSet<String> = BTreeSet::new();
        for pair in policies.windows(2) {
            if let Some(input) = shortest_distinguishing_input(pair[0], pair[1]) {
                witnesses.insert(input);
            }
        }
        let mut distinguishing_inputs: Vec<String> = witnesses.into_iter().collect();
        distinguishing_inputs.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));

        let Some(leaf_path) = choose_leaf_path(program, &pkg_dir, &distinct_files, &reserved_paths) else {
            continue;
        };
        reserved_paths.insert(leaf_path.clone());

        groups.push(IndexPolicyGroup { package_dir: pkg_dir, members, policies, distinguishing_inputs, leaf_path });
    }

    groups.sort_by(|a, b| {
        let pa = program.files[a.members[0].file].path.as_str();
        let pb = program.files[b.members[0].file].path.as_str();
        let sa = program.files[a.members[0].file].index_policy.sites[a.members[0].site_index].decision_span.0;
        let sb = program.files[b.members[0].file].index_policy.sites[b.members[0].site_index].decision_span.0;
        (pa, sa).cmp(&(pb, sb))
    });

    groups
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for group in detect(program) {
        let primary = &group.members[0];
        let primary_facts = &program.files[primary.file];
        let primary_site = &primary_facts.index_policy.sites[primary.site_index];
        let distinct_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();

        let message = if group.distinguishing_inputs.is_empty() {
            format!("{} files repeat local decimal-key recognizers", distinct_files.len())
        } else {
            let quoted: Vec<String> = group.distinguishing_inputs.iter().map(|s| format!("\"{s}\"")).collect();
            let label = if quoted.len() == 1 { "shortest distinguishing input" } else { "shortest distinguishing inputs" };
            format!("{} files implement overlapping decimal-key policies ({label}: {})", distinct_files.len(), quoted.join(", "))
        };

        let subject = format!("decimal-key:{}", group.policies.iter().map(|p| p.label()).collect::<Vec<_>>().join("+"));
        let mut finding = Finding::new(&RULE, &primary_facts.path, primary_site.span, MODULE_ANCHOR, &subject, message);
        finding.measure = (group.members.len() - 1) as u32;

        for sibling in &group.members[1..] {
            let sib_facts = &program.files[sibling.file];
            let sib_site = &sib_facts.index_policy.sites[sibling.site_index];
            let note = sibling_witness_note(primary_site.policy, sib_site.policy, &group.policies);
            finding.witness.push(Witness { path: sib_facts.path.clone(), span: sib_site.span, note });
        }
        out.push(finding);
    }
}

fn sibling_witness_note(primary: IndexPolicyKind, sibling: IndexPolicyKind, all_policies: &[IndexPolicyKind]) -> String {
    if let Some(input) = shortest_distinguishing_input(primary, sibling) {
        return format!("{} policy (diverges from {} on \"{input}\")", sibling.label(), primary.label());
    }
    for &other in all_policies {
        if other != sibling
            && let Some(input) = shortest_distinguishing_input(sibling, other)
        {
            return format!("{} policy (diverges from {} on \"{input}\")", sibling.label(), other.label());
        }
    }
    format!("{} policy", sibling.label())
}

fn choose_leaf_path(
    program: &Program,
    pkg_dir: &str,
    distinct_files: &BTreeSet<FileId>,
    reserved_paths: &BTreeSet<RepoPath>,
) -> Option<RepoPath> {
    let common_dir = common_ancestor_dir(program, pkg_dir, distinct_files);
    let ext = choose_extension(program, distinct_files);

    let mut candidate_dirs: Vec<String> = Vec::new();
    let mut push_dir = |d: String| {
        if (pkg_dir.is_empty() || d == pkg_dir || d.starts_with(&format!("{pkg_dir}/"))) && !candidate_dirs.contains(&d) {
            candidate_dirs.push(d);
        }
    };

    // Prefer private `<common_dir>/internal` (or `<pkg>/src/internal`), falling back to `<common_dir>`.
    push_dir(join_dir(&common_dir, "internal"));
    let pkg_src_internal = join_dir(&join_dir(pkg_dir, "src"), "internal");
    push_dir(pkg_src_internal);
    push_dir(join_dir(pkg_dir, "internal"));
    push_dir(common_dir);

    for dir in candidate_dirs {
        for suffix in 0..=16usize {
            let stem = if suffix == 0 { "decimalKey".to_string() } else { format!("decimalKey{suffix}") };
            let rel = if dir.is_empty() { format!("{stem}.{ext}") } else { format!("{dir}/{stem}.{ext}") };
            let candidate = RepoPath::new(rel);
            if program.file(&candidate).is_some() || program.snapshot.text(&candidate).is_some() || reserved_paths.contains(&candidate) {
                continue;
            }
            if is_public_export_path(program, pkg_dir, &candidate) {
                continue;
            }
            if would_violate_layers(program, distinct_files, &candidate) {
                continue;
            }
            if would_create_tangle(program, distinct_files, &candidate) {
                continue;
            }
            return Some(candidate);
        }
    }

    None
}

fn choose_extension(program: &Program, files: &BTreeSet<FileId>) -> &'static str {
    let mut any_ts = false;
    let mut all_mts = true;
    let mut all_mjs = true;
    let mut all_cts = true;
    let mut all_cjs = true;
    for &f in files {
        match program.files[f].path.as_str().rsplit('.').next() {
            Some("ts" | "tsx") => {
                any_ts = true;
                all_mts = false;
                all_mjs = false;
                all_cts = false;
                all_cjs = false;
            }
            Some("mts") => {
                any_ts = true;
                all_mjs = false;
                all_cts = false;
                all_cjs = false;
            }
            Some("cts") => {
                any_ts = true;
                all_mts = false;
                all_mjs = false;
                all_cjs = false;
            }
            Some("mjs") => {
                all_mts = false;
                all_cts = false;
                all_cjs = false;
            }
            Some("cjs") => {
                all_mts = false;
                all_mjs = false;
                all_cts = false;
            }
            _ => {
                all_mts = false;
                all_mjs = false;
                all_cts = false;
                all_cjs = false;
            }
        }
    }
    if all_mts {
        "mts"
    } else if all_cts {
        "cts"
    } else if any_ts {
        "ts"
    } else if all_mjs {
        "mjs"
    } else if all_cjs {
        "cjs"
    } else {
        "js"
    }
}

fn common_ancestor_dir(program: &Program, pkg_dir: &str, files: &BTreeSet<FileId>) -> String {
    let mut iter = files.iter().map(|&f| workspace::parent(program.files[f].path.as_str()));
    let Some(first) = iter.next() else {
        return pkg_dir.to_string();
    };
    let mut prefix: Vec<&str> = if first.is_empty() { Vec::new() } else { first.split('/').collect() };
    for dir in iter {
        let parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
        let common = prefix.iter().zip(&parts).take_while(|(a, b)| a == b).count();
        prefix.truncate(common);
    }
    let joined = prefix.join("/");
    if !pkg_dir.is_empty() && joined != pkg_dir && !joined.starts_with(&format!("{pkg_dir}/")) { pkg_dir.to_string() } else { joined }
}

fn join_dir(base: &str, child: &str) -> String {
    if base.is_empty() { child.to_string() } else { format!("{base}/{child}") }
}

/// True if `candidate` matches a package's declared public entry point (`exports`, `main`, `module`, `bin`),
/// respecting explicit `null` subpath exclusions (such as `"./internal/*": null`).
fn is_public_export_path(program: &Program, pkg_dir: &str, candidate: &RepoPath) -> bool {
    let Some(pkg) = program.workspace.packages.iter().find(|p| p.dir == pkg_dir) else {
        return false;
    };
    let rel_to_pkg = if pkg_dir.is_empty() {
        candidate.as_str()
    } else {
        candidate.as_str().strip_prefix(pkg_dir).and_then(|s| s.strip_prefix('/')).unwrap_or(candidate.as_str())
    };
    let rel_dot = format!("./{rel_to_pkg}");
    let rel_stem = strip_js_ts_ext(&rel_dot);

    for field in ["main", "module"] {
        if let Some(target) = pkg.manifest.get(field).and_then(Value::as_str)
            && path_matches_export_target(&rel_dot, rel_stem, target)
        {
            return true;
        }
    }
    if let Some(bin) = pkg.manifest.get("bin") {
        let mut targets = Vec::new();
        collect_export_targets(bin, &mut targets);
        if targets.iter().any(|t| path_matches_export_target(&rel_dot, rel_stem, t)) {
            return true;
        }
    }
    if let Some(exports) = pkg.manifest.get("exports") {
        if is_explicitly_excluded_by_exports(exports, &rel_dot, rel_stem) {
            return false;
        }
        let mut targets = Vec::new();
        collect_export_targets(exports, &mut targets);
        if targets.iter().any(|t| path_matches_export_target(&rel_dot, rel_stem, t)) {
            return true;
        }
    }
    false
}

/// Node `exports` subpath maps can exclude internal paths via `"./internal/*": null`.
/// Resolves any wildcard export target (`"./*": "./<dir>/*.ts"`) back to its subpath key (`"./internal/..."`)
/// before testing against `null`-mapped exclusions.
fn is_explicitly_excluded_by_exports(exports: &Value, rel_dot: &str, rel_stem: &str) -> bool {
    let Some(map) = exports.as_object() else { return false };
    let null_keys: Vec<&str> = map.iter().filter(|(_, v)| v.is_null()).map(|(k, _)| k.as_str()).collect();
    if null_keys.is_empty() {
        return false;
    }

    let mut subpaths: Vec<String> = vec![rel_dot.to_string()];
    for (key, val) in map {
        if val.is_null() {
            continue;
        }
        let Some((key_prefix, key_suffix)) = key.split_once('*') else { continue };
        let mut targets = Vec::new();
        collect_export_targets(val, &mut targets);
        for target in targets {
            let norm = if target.starts_with("./") { target.to_string() } else { format!("./{target}") };
            let Some((t_prefix, t_suffix)) = norm.split_once('*') else { continue };
            let captured = rel_dot
                .strip_prefix(t_prefix)
                .and_then(|s| s.strip_suffix(t_suffix))
                .or_else(|| rel_stem.strip_prefix(t_prefix).and_then(|s| s.strip_suffix(strip_js_ts_ext(t_suffix))));
            if let Some(cap) = captured {
                subpaths.push(format!("{key_prefix}{cap}{key_suffix}"));
            }
        }
    }

    for sp in &subpaths {
        let sp_stem = strip_js_ts_ext(sp);
        if null_keys.iter().any(|nk| path_matches_export_target(sp, sp_stem, nk)) {
            return true;
        }
    }
    false
}

fn collect_export_targets<'a>(value: &'a Value, out: &mut Vec<&'a str>) {
    match value {
        Value::String(s) => out.push(s.as_str()),
        Value::Array(arr) => {
            for item in arr {
                collect_export_targets(item, out);
            }
        }
        Value::Object(map) => {
            for v in map.values() {
                collect_export_targets(v, out);
            }
        }
        _ => {}
    }
}

fn path_matches_export_target(rel_dot: &str, rel_stem: &str, target: &str) -> bool {
    let norm = if target.starts_with("./") { target.to_string() } else { format!("./{target}") };
    if let Some((prefix, suffix)) = norm.split_once('*') {
        let suffix_stem = strip_js_ts_ext(suffix);
        return (rel_dot.starts_with(prefix) && rel_dot.ends_with(suffix))
            || (rel_stem.starts_with(prefix) && rel_stem.ends_with(suffix_stem));
    }
    rel_dot == norm || rel_stem == strip_js_ts_ext(&norm)
}

fn strip_js_ts_ext(path: &str) -> &str {
    for ext in [".tsx", ".mts", ".cts", ".ts", ".jsx", ".mjs", ".cjs", ".js"] {
        if let Some(s) = path.strip_suffix(ext) {
            return s;
        }
    }
    path
}

fn would_violate_layers(program: &Program, callers: &BTreeSet<FileId>, target: &RepoPath) -> bool {
    if program.layers.is_empty() {
        return false;
    }
    let Some(target_layer) = program.layers.iter().position(|l| l.contains(target)) else {
        return false;
    };
    callers.iter().any(|&f| program.layers.iter().position(|l| l.contains(&program.files[f].path)).is_some_and(|own| target_layer < own))
}

fn would_create_tangle(program: &Program, callers: &BTreeSet<FileId>, target: &RepoPath) -> bool {
    let target_dir = workspace::parent(target.as_str());
    let mut new_down: BTreeSet<(&str, &str)> = BTreeSet::new();
    let mut new_up: BTreeSet<(&str, &str)> = BTreeSet::new();
    for &caller in callers {
        let importer_dir = workspace::parent(program.files[caller].path.as_str());
        if let Some(child) = child_of(importer_dir, target_dir) {
            new_down.insert((importer_dir, child));
        } else if let Some(child) = child_of(target_dir, importer_dir) {
            new_up.insert((target_dir, child));
        }
    }
    if new_down.is_empty() && new_up.is_empty() {
        return false;
    }
    if new_down.iter().any(|pair| new_up.contains(pair)) {
        return true;
    }

    let counted = |file: usize| !matches!(program.files[file].kind, FileKind::Test | FileKind::Story | FileKind::Generated);
    for (from, edges) in program.runtime_edges.iter().enumerate() {
        for edge in edges.iter().filter(|e| !e.reexport && counted(from) && counted(e.to)) {
            let importer_dir = workspace::parent(program.files[from].path.as_str());
            let edge_target_dir = workspace::parent(program.files[edge.to].path.as_str());
            if let Some(child) = child_of(importer_dir, edge_target_dir)
                && new_up.contains(&(importer_dir, child))
            {
                return true;
            }
            if let Some(child) = child_of(edge_target_dir, importer_dir)
                && new_down.contains(&(edge_target_dir, child))
            {
                return true;
            }
        }
    }
    false
}

fn child_of<'d>(parent: &str, dir: &'d str) -> Option<&'d str> {
    let rest = if parent.is_empty() { dir } else { dir.strip_prefix(parent)?.strip_prefix('/')? };
    let name = rest.split('/').next().filter(|n| !n.is_empty())?;
    Some(&dir[..dir.len() - rest.len() + name.len()])
}

fn package_dir(program: &Program, file: FileId) -> String {
    program.workspace.package_of(&program.files[file].path).map_or_else(String::new, |p| p.dir.clone())
}

fn namespace_observed_files(program: &Program) -> BTreeSet<FileId> {
    let mut observed = BTreeSet::new();
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx) else { continue };
            let Some(target) = program.file(path) else { continue };
            if matches!(imp.uses, Uses::All { type_only: false }) || facts.index_policy.namespace_enumerated_imports.contains(&imp_idx) {
                observed.insert(target);
            }
        }
        for exp in &facts.exports {
            if !exp.type_only
                && let ExportSource::Namespace { import } = &exp.source
                && let Some(Resolution::File(path)) = program.resolutions[file].get(*import)
                && let Some(target) = program.file(path)
            {
                observed.insert(target);
            }
        }
    }
    let mut stack: Vec<FileId> = observed.iter().copied().collect();
    while let Some(file) = stack.pop() {
        for &star_idx in &program.files[file].stars {
            if program.files[file].imports[star_idx].type_only {
                continue;
            }
            if let Some(target) = program.imports.target(file, star_idx)
                && observed.insert(target)
            {
                stack.push(target);
            }
        }
    }
    observed
}

fn runtime_adjacency(program: &Program) -> Vec<Vec<FileId>> {
    let mut adj = vec![Vec::new(); program.files.len()];
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            if imp.type_only || !matches!(imp.kind, ImportKind::Static | ImportKind::ReExport | ImportKind::Require) {
                continue;
            }
            if let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx)
                && let Some(target) = program.file(path)
            {
                adj[file].push(target);
            }
        }
        adj[file].sort_unstable();
        adj[file].dedup();
    }
    adj
}

fn in_runtime_cycle(adj: &[Vec<FileId>], start: FileId) -> bool {
    let mut stack = adj[start].clone();
    let mut visited = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if visited.insert(cur) {
            stack.extend(adj[cur].iter().copied());
        }
    }
    false
}
