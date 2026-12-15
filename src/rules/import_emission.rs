//! Whole-program rule (`scattered-import-emission`) for 3+ source files in the same package
//! building JavaScript module-specifier import fragments (`import ${...}`,
//! `import ${binding} from ${...}`, `import(${...})`, or quoted module-specifier literals),
//! separating Oxc ESM module-mode round-trip corruption from safe consolidation.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{
    ExportSource, FileId, FileKind, ImportEmissionForm, ImportKind, MAX_IMPORT_EMISSION_FILES, MAX_IMPORT_EMISSION_FRAGMENT_CHECKS,
    MAX_IMPORT_EMISSION_SLOTS, Program, RepoPath, Resolution, Uses, format_counterexample,
};
use crate::workspace;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "scattered-import-emission",
    summary: "Three or more source files in the same package scatter JavaScript module-specifier import-emission fragments",
    help: "fix any raw-quoted specifier round-trip failures with JSON.stringify first, then consolidate safe emitters into a private zero-import leaf module",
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

/// One participating import-emission site inside a `scattered-import-emission` group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportEmissionMember {
    pub file: FileId,
    pub site_index: usize,
}

/// One detected package-level family of scattered JavaScript import emitters.
#[derive(Clone, Debug)]
pub struct ImportEmissionGroup {
    pub package_dir: String,
    pub members: Vec<ImportEmissionMember>,
    pub forms: Vec<ImportEmissionForm>,
    pub total_checked: usize,
    pub total_invalid_or_wrong_shape: usize,
    pub total_different_decoded: usize,
    pub total_failures: usize,
    pub failing_sites: usize,
    pub shortest_counterexample: Option<String>,
    /// Target path of the synthesized zero-import private internal leaf helper module (`moduleSyntax.ts`).
    pub leaf_path: Option<RepoPath>,
}

/// Detect all scattered JavaScript import-emission groups across `program`.
pub fn detect(program: &Program) -> Vec<ImportEmissionGroup> {
    let observable_ns = namespace_observed_files(program);
    let runtime_adj = runtime_adjacency(program);

    let mut raw_groups: BTreeMap<String, Vec<ImportEmissionMember>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let ie = &facts.import_emission;
        if ie.sites.is_empty() || ie.has_hazard {
            continue;
        }
        if observable_ns.contains(&file) || in_runtime_cycle(&runtime_adj, file) {
            continue;
        }
        let pkg_dir = package_dir(program, file);
        for (site_index, site) in ie.sites.iter().enumerate() {
            let has_unresolved =
                site.proof_imports.iter().any(|&imp_idx| matches!(program.resolutions[file].get(imp_idx), Some(Resolution::Unresolved)));
            if has_unresolved {
                continue;
            }
            raw_groups.entry(pkg_dir.clone()).or_default().push(ImportEmissionMember { file, site_index });
        }
    }

    let mut groups = Vec::new();
    let mut reserved_paths: BTreeSet<RepoPath> = BTreeSet::new();

    for (pkg_dir, mut members) in raw_groups {
        members.sort_by(|a, b| {
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].import_emission.sites[a.site_index].expr_span;
            let sb = program.files[b.file].import_emission.sites[b.site_index].expr_span;
            let fa = program.files[a.file].import_emission.sites[a.site_index].span.start;
            let fb = program.files[b.file].import_emission.sites[b.site_index].span.start;
            (pa, sa, fa).cmp(&(pb, sb, fb))
        });

        let distinct_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
        if distinct_files.len() < MIN_DISTINCT_FILES
            || distinct_files.len() > MAX_IMPORT_EMISSION_FILES
            || members.len() > MAX_IMPORT_EMISSION_SLOTS
        {
            continue;
        }

        let mut forms_set: BTreeSet<ImportEmissionForm> = BTreeSet::new();
        let mut total_checked = 0usize;
        let mut total_invalid_or_wrong_shape = 0usize;
        let mut total_different_decoded = 0usize;
        let mut failing_sites = 0usize;
        let mut shortest_counterexample: Option<String> = None;

        for m in &members {
            let site = &program.files[m.file].import_emission.sites[m.site_index];
            forms_set.insert(site.form);
            total_checked += site.round_trip.checked;
            total_invalid_or_wrong_shape += site.round_trip.invalid_or_wrong_shape;
            total_different_decoded += site.round_trip.different_decoded_name;
            if site.round_trip.total_failures() > 0 {
                failing_sites += 1;
                if let Some(ce) = &site.round_trip.shortest_counterexample {
                    let replace = match &shortest_counterexample {
                        None => true,
                        Some(cur) => (ce.len(), ce.as_str()) < (cur.len(), cur.as_str()),
                    };
                    if replace {
                        shortest_counterexample = Some(ce.clone());
                    }
                }
            }
        }

        if total_checked == 0 || total_checked > MAX_IMPORT_EMISSION_FRAGMENT_CHECKS {
            continue;
        }

        let total_failures = total_invalid_or_wrong_shape + total_different_decoded;
        let leaf_path = choose_leaf_path(program, &pkg_dir, &distinct_files, &reserved_paths);
        if let Some(ref lp) = leaf_path {
            reserved_paths.insert(lp.clone());
        }

        groups.push(ImportEmissionGroup {
            package_dir: pkg_dir,
            members,
            forms: forms_set.into_iter().collect(),
            total_checked,
            total_invalid_or_wrong_shape,
            total_different_decoded,
            total_failures,
            failing_sites,
            shortest_counterexample,
            leaf_path,
        });
    }

    groups.sort_by(|a, b| {
        let pa = program.files[a.members[0].file].path.as_str();
        let pb = program.files[b.members[0].file].path.as_str();
        let sa = program.files[a.members[0].file].import_emission.sites[a.members[0].site_index].span.start;
        let sb = program.files[b.members[0].file].import_emission.sites[b.members[0].site_index].span.start;
        (pa, sa).cmp(&(pb, sb))
    });

    groups
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for group in detect(program) {
        let primary = &group.members[0];
        let primary_facts = &program.files[primary.file];
        let primary_site = &primary_facts.import_emission.sites[primary.site_index];
        let distinct_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();

        let message = if group.total_failures > 0 {
            let ce = group.shortest_counterexample.as_deref().map(format_counterexample).unwrap_or_else(|| "`\"`".to_string());
            format!(
                "{} files scatter {} JavaScript import-emission sites ({}/{} specifier round-trip failures: {} invalid, {} decoded mismatch; shortest counterexample {ce}; fix raw quoting before consolidating)",
                distinct_files.len(),
                group.members.len(),
                group.total_failures,
                group.total_checked,
                group.total_invalid_or_wrong_shape,
                group.total_different_decoded,
            )
        } else {
            format!(
                "{} files scatter {} JavaScript import-emission sites (0/{} specifier round-trip failures)",
                distinct_files.len(),
                group.members.len(),
                group.total_checked,
            )
        };

        let forms_tag = group.forms.iter().map(|f| f.label()).collect::<Vec<_>>().join("+");
        let subject =
            if group.total_failures > 0 { format!("import-emission-corrupt:{forms_tag}") } else { format!("import-emission:{forms_tag}") };
        let mut finding = Finding::new(&RULE, &primary_facts.path, primary_site.span, MODULE_ANCHOR, &subject, message);
        finding.measure = (distinct_files.len() - 1) as u32;

        for sibling in &group.members[1..] {
            let sib_facts = &program.files[sibling.file];
            let sib_site = &sib_facts.import_emission.sites[sibling.site_index];
            let note = if sib_site.round_trip.total_failures() > 0 {
                let ce =
                    sib_site.round_trip.shortest_counterexample.as_deref().map(format_counterexample).unwrap_or_else(|| "`\"`".to_string());
                format!(
                    "{} ({}/{} round-trip failures, shortest {ce})",
                    sib_site.form.label(),
                    sib_site.round_trip.total_failures(),
                    sib_site.round_trip.checked,
                )
            } else {
                format!("{} (0/{} round-trip failures)", sib_site.form.label(), sib_site.round_trip.checked)
            };
            finding.witness.push(Witness { path: sib_facts.path.clone(), span: sib_site.span, note });
        }
        out.push(finding);
    }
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

    // Prefer private `<common_dir>/moduleSyntax.<ext>`, falling back to `<common_dir>/internal` when
    // `<common_dir>` is covered by a wildcard `package.json#exports` pattern.
    push_dir(common_dir.clone());
    push_dir(join_dir(&common_dir, "internal"));
    push_dir(join_dir(&join_dir(pkg_dir, "src"), "internal"));
    push_dir(join_dir(pkg_dir, "internal"));

    for dir in candidate_dirs {
        for suffix in 0..=16usize {
            let stem = if suffix == 0 { "moduleSyntax".to_string() } else { format!("moduleSyntax{suffix}") };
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
            if matches!(imp.uses, Uses::All { type_only: false }) || facts.import_emission.namespace_enumerated_imports.contains(&imp_idx) {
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
