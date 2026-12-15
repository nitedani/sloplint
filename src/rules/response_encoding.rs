//! Whole-program rule (`repeated-response-encoding`) for conditional HTTP response-body
//! encoding adapters: proves UTF-8 BOM stripping across all `3,906` 0–5 scalar words per site
//! (`res.text()` or `TextDecoder` without `ignoreBOM: true`) and detects repeated BOM-safe
//! response-encoding families within a package for dual-oracle verified consolidation.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{
    ExportSource, FileId, FileKind, ImportKind, MAX_RESPONSE_ENCODING_HANDLERS, MAX_RESPONSE_ENCODING_PACKAGES, Program, RegexSpec,
    RepoPath, Resolution, Uses,
};
use crate::workspace;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "repeated-response-encoding",
    summary: "Repeated conditional HTTP response-body encoding or UTF-8 BOM-stripping text decode across adapters",
    help: "preserve UTF-8 BOM with new TextDecoder('utf-8', { ignoreBOM: true }) first, then share non-stateful media patterns and a synchronous encoder selector before the caller's await",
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

const MIN_DISTINCT_FILES: usize = 2;

/// One participating conditional response-encoding site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseEncodingMember {
    pub file: FileId,
    pub site_index: usize,
}

/// One detected response-encoding family (primary package + optional cross-package standalone clones).
#[derive(Clone, Debug)]
pub struct ResponseEncodingGroup {
    pub package_dir: String,
    /// Sites in the primary package (consolidated via the private leaf module when BOM-safe).
    pub primary_members: Vec<ResponseEncodingMember>,
    /// Matching single-file sibling copies in separate packages (updated locally with no cross-package import).
    pub sibling_members: Vec<ResponseEncodingMember>,
    /// Total 0–5 scalar UTF-8 words checked across all participating sites.
    pub total_checked: usize,
    /// Total stripped-BOM failures across all participating sites (`781` per broken site).
    pub total_bom_failures: usize,
    /// Number of sites that strip leading UTF-8 BOM (`EF BB BF`).
    pub failing_sites: usize,
    /// Shortest BOM-stripping witness (single `U+FEFF` when any site fails).
    pub shortest_counterexample: Option<String>,
    /// Target path of the private zero-import leaf module (`body-encoding.ts`) inside `package_dir`.
    pub leaf_path: Option<RepoPath>,
    /// Non-stateful regexes shared by 2+ distinct files in `primary_members`, paired with export names.
    pub shared_regexes: Vec<(String, RegexSpec)>,
}

impl ResponseEncodingGroup {
    pub fn all_members(&self) -> impl Iterator<Item = &ResponseEncodingMember> {
        self.primary_members.iter().chain(self.sibling_members.iter())
    }

    pub fn total_sites(&self) -> usize {
        self.primary_members.len() + self.sibling_members.len()
    }
}

/// Detect all `repeated-response-encoding` families across `program`.
pub fn detect(program: &Program) -> Vec<ResponseEncodingGroup> {
    let observable_ns = namespace_observed_files(program);
    let runtime_adj = runtime_adjacency(program);

    let mut by_pkg: BTreeMap<String, Vec<ResponseEncodingMember>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let re = &facts.response_encoding;
        if re.sites.is_empty() || re.has_hazard {
            continue;
        }
        if observable_ns.contains(&file) || in_runtime_cycle(&runtime_adj, file) {
            continue;
        }
        let pkg_dir = package_dir(program, file);
        for (site_index, site) in re.sites.iter().enumerate() {
            let has_unresolved =
                site.proof_imports.iter().any(|&imp_idx| matches!(program.resolutions[file].get(imp_idx), Some(Resolution::Unresolved)));
            if has_unresolved {
                continue;
            }
            by_pkg.entry(pkg_dir.clone()).or_default().push(ResponseEncodingMember { file, site_index });
        }
    }

    // Sort members deterministically inside each package.
    for members in by_pkg.values_mut() {
        sort_members(program, members);
    }

    // Partition into multi-file primary packages (>= 2 distinct files with actionable sites)
    // and single-file standalone packages.
    let mut multi_pkgs: Vec<(String, Vec<ResponseEncodingMember>)> = Vec::new();
    let mut single_pkgs: Vec<(String, Vec<ResponseEncodingMember>)> = Vec::new();

    for (pkg_dir, members) in by_pkg {
        let distinct_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
        let has_bom_bug = members.iter().any(|m| program.files[m.file].response_encoding.sites[m.site_index].bom_check.stripped_bom > 0);
        let actionable_files: BTreeSet<FileId> = members
            .iter()
            .filter(|m| {
                let s = &program.files[m.file].response_encoding.sites[m.site_index];
                !s.uses_local_selector || s.bom_check.stripped_bom > 0
            })
            .map(|m| m.file)
            .collect();

        if distinct_files.len() >= MIN_DISTINCT_FILES && (actionable_files.len() >= MIN_DISTINCT_FILES || has_bom_bug) {
            multi_pkgs.push((pkg_dir, members));
        } else {
            single_pkgs.push((pkg_dir, members));
        }
    }

    let mut groups: Vec<ResponseEncodingGroup> = Vec::new();
    let mut reserved_paths: BTreeSet<RepoPath> = BTreeSet::new();
    let mut claimed_single_pkgs: BTreeSet<usize> = BTreeSet::new();

    // 1. Build groups for multi-file packages, attaching standalone single-file sibling copies
    //    within the handler & package bounds so cross-package clones stay synchronized.
    for (pkg_dir, primary_members) in multi_pkgs {
        let primary_files: BTreeSet<FileId> = primary_members.iter().map(|m| m.file).collect();
        if primary_files.len() > MAX_RESPONSE_ENCODING_HANDLERS {
            continue;
        }

        let mut sibling_members: Vec<ResponseEncodingMember> = Vec::new();
        let mut pkg_count = 1usize;
        let mut handler_count = primary_files.len();

        for (idx, (_, smembers)) in single_pkgs.iter().enumerate() {
            if claimed_single_pkgs.contains(&idx) {
                continue;
            }
            if pkg_count >= MAX_RESPONSE_ENCODING_PACKAGES {
                break;
            }
            let eligible: Vec<ResponseEncodingMember> = smembers
                .iter()
                .filter(|m| {
                    let s = &program.files[m.file].response_encoding.sites[m.site_index];
                    !s.uses_local_selector || s.bom_check.stripped_bom > 0
                })
                .cloned()
                .collect();
            if eligible.is_empty() {
                continue;
            }
            let added_files: BTreeSet<FileId> = eligible.iter().map(|m| m.file).collect();
            if handler_count + added_files.len() > MAX_RESPONSE_ENCODING_HANDLERS {
                continue;
            }
            claimed_single_pkgs.insert(idx);
            pkg_count += 1;
            handler_count += added_files.len();
            sibling_members.extend(eligible);
        }

        sort_members(program, &mut sibling_members);
        let (total_checked, total_bom_failures, failing_sites, shortest_counterexample) =
            summarize_bom(program, primary_members.iter().chain(sibling_members.iter()));

        let leaf_path = choose_leaf_path(program, &pkg_dir, &primary_files, &reserved_paths);
        // Clean consolidation must never cross a public export boundary: if no private leaf path
        // is legal and there are zero BOM-stripping bugs, abstain cleanly.
        if total_bom_failures == 0 && leaf_path.is_none() {
            continue;
        }
        if let Some(ref lp) = leaf_path {
            reserved_paths.insert(lp.clone());
        }

        let shared_regexes = collect_shared_regexes(program, &primary_members);
        groups.push(ResponseEncodingGroup {
            package_dir: pkg_dir,
            primary_members,
            sibling_members,
            total_checked,
            total_bom_failures,
            failing_sites,
            shortest_counterexample,
            leaf_path,
            shared_regexes,
        });
    }

    // 2. Any unattached single-file package that proves active UTF-8 BOM stripping still emits a
    //    BOM-proof finding (with `leaf_path: None`, so no equivalence refactor is proposed).
    let mut orphan_broken: Vec<(String, Vec<ResponseEncodingMember>)> = Vec::new();
    for (idx, (pkg_dir, members)) in single_pkgs.into_iter().enumerate() {
        if claimed_single_pkgs.contains(&idx) {
            continue;
        }
        let broken: Vec<ResponseEncodingMember> = members
            .into_iter()
            .filter(|m| program.files[m.file].response_encoding.sites[m.site_index].bom_check.stripped_bom > 0)
            .collect();
        if !broken.is_empty() {
            orphan_broken.push((pkg_dir, broken));
        }
    }

    if !orphan_broken.is_empty() {
        let mut iter = orphan_broken.into_iter();
        if let Some((first_pkg, mut primary_members)) = iter.next() {
            let mut sibling_members = Vec::new();
            for (_, more) in iter.take(MAX_RESPONSE_ENCODING_PACKAGES.saturating_sub(1)) {
                sibling_members.extend(more);
            }
            sort_members(program, &mut primary_members);
            sort_members(program, &mut sibling_members);
            let (total_checked, total_bom_failures, failing_sites, shortest_counterexample) =
                summarize_bom(program, primary_members.iter().chain(sibling_members.iter()));
            groups.push(ResponseEncodingGroup {
                package_dir: first_pkg,
                primary_members,
                sibling_members,
                total_checked,
                total_bom_failures,
                failing_sites,
                shortest_counterexample,
                leaf_path: None,
                shared_regexes: Vec::new(),
            });
        }
    }

    groups.sort_by(|a, b| {
        let pa = program.files[a.primary_members[0].file].path.as_str();
        let pb = program.files[b.primary_members[0].file].path.as_str();
        let sa = program.files[a.primary_members[0].file].response_encoding.sites[a.primary_members[0].site_index].span.start;
        let sb = program.files[b.primary_members[0].file].response_encoding.sites[b.primary_members[0].site_index].span.start;
        (pa, sa).cmp(&(pb, sb))
    });

    groups
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for group in detect(program) {
        let primary = &group.primary_members[0];
        let primary_facts = &program.files[primary.file];
        let primary_site = &primary_facts.response_encoding.sites[primary.site_index];

        let all_members: Vec<&ResponseEncodingMember> = group.all_members().collect();
        let all_files: BTreeSet<FileId> = all_members.iter().map(|m| m.file).collect();
        let primary_files: BTreeSet<FileId> = group.primary_members.iter().map(|m| m.file).collect();

        let message = if group.total_bom_failures > 0 {
            let per_site = group.total_bom_failures.checked_div(group.failing_sites).unwrap_or(0);
            let ce_display = match group.shortest_counterexample.as_deref() {
                Some("\u{FEFF}") | None => "`\"\\uFEFF\"` (EF BB BF -> `\"\"`)",
                Some(_) => "`\"\\uFEFF\"` (EF BB BF)",
            };
            format!(
                "{} adapter files ({} sites) strip leading UTF-8 BOM in conditional response encoding ({}/{} words failed, {} per site; shortest witness {}; switch to `new TextDecoder('utf-8', {{ ignoreBOM: true }})` before consolidating)",
                all_files.len(),
                all_members.len(),
                group.total_bom_failures,
                group.total_checked,
                per_site,
                ce_display,
            )
        } else {
            format!(
                "{} adapter files in package duplicate conditional response-body encoding ({} sites total, 0/{} UTF-8 BOM failures)",
                primary_files.len(),
                all_members.len(),
                group.total_checked,
            )
        };

        let subject = if group.total_bom_failures > 0 { "response-encoding-bom-strip" } else { "response-encoding-duplicate" };
        let mut finding = Finding::new(&RULE, &primary_facts.path, primary_site.span, MODULE_ANCHOR, subject, message);
        finding.measure = all_files.len().saturating_sub(1).max(1) as u32;

        for sibling in &all_members[1..] {
            let sib_facts = &program.files[sibling.file];
            let sib_site = &sib_facts.response_encoding.sites[sibling.site_index];
            let note = if sib_site.bom_check.stripped_bom > 0 {
                format!(
                    "{} ({}/{} stripped UTF-8 BOMs, shortest `\"\\uFEFF\"`)",
                    sib_site.decode_mode.label(),
                    sib_site.bom_check.stripped_bom,
                    sib_site.bom_check.checked,
                )
            } else {
                format!("{} (0/{} UTF-8 BOM failures)", sib_site.decode_mode.label(), sib_site.bom_check.checked)
            };
            finding.witness.push(Witness { path: sib_facts.path.clone(), span: sib_site.span, note });
        }

        out.push(finding);
    }
}

fn sort_members(program: &Program, members: &mut [ResponseEncodingMember]) {
    members.sort_by(|a, b| {
        let pa = program.files[a.file].path.as_str();
        let pb = program.files[b.file].path.as_str();
        let sa = program.files[a.file].response_encoding.sites[a.site_index].rewrite_span;
        let sb = program.files[b.file].response_encoding.sites[b.site_index].rewrite_span;
        (pa, sa).cmp(&(pb, sb))
    });
}

fn summarize_bom<'a>(
    program: &Program,
    members: impl Iterator<Item = &'a ResponseEncodingMember>,
) -> (usize, usize, usize, Option<String>) {
    let mut total_checked = 0usize;
    let mut total_bom_failures = 0usize;
    let mut failing_sites = 0usize;
    let mut shortest_counterexample: Option<String> = None;

    for m in members {
        let site = &program.files[m.file].response_encoding.sites[m.site_index];
        total_checked += site.bom_check.checked;
        total_bom_failures += site.bom_check.stripped_bom;
        if site.bom_check.stripped_bom > 0 {
            failing_sites += 1;
            if let Some(ce) = &site.bom_check.shortest_counterexample {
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

    (total_checked, total_bom_failures, failing_sites, shortest_counterexample)
}

fn collect_shared_regexes(program: &Program, primary_members: &[ResponseEncodingMember]) -> Vec<(String, RegexSpec)> {
    let mut files_by_spec: BTreeMap<RegexSpec, BTreeSet<FileId>> = BTreeMap::new();
    let mut preferred_name: BTreeMap<RegexSpec, String> = BTreeMap::new();

    for m in primary_members {
        let site = &program.files[m.file].response_encoding.sites[m.site_index];
        for rx in &site.regexes {
            if rx.spec.is_stateful() {
                continue;
            }
            files_by_spec.entry(rx.spec.clone()).or_default().insert(m.file);
            if let Some((name, _)) = &rx.local_const {
                preferred_name.entry(rx.spec.clone()).or_insert_with(|| name.clone());
            }
        }
    }

    let mut used_names: BTreeSet<String> = BTreeSet::new();
    used_names.insert("chooseEncoder".to_string());
    let mut result = Vec::new();
    let mut counter = 1usize;

    for (spec, files) in files_by_spec {
        if files.len() < 2 {
            continue;
        }
        let base = preferred_name.get(&spec).cloned().unwrap_or_else(|| {
            let n = format!("SHARED_MEDIA_PATTERN_{counter}");
            counter += 1;
            n
        });
        let mut candidate = base.clone();
        let mut suffix = 2usize;
        while !used_names.insert(candidate.clone()) {
            candidate = format!("{base}_{suffix}");
            suffix += 1;
        }
        result.push((candidate, spec));
    }

    result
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

    push_dir(common_dir.clone());
    push_dir(join_dir(&common_dir, "internal"));
    push_dir(join_dir(&join_dir(pkg_dir, "src"), "internal"));
    push_dir(join_dir(pkg_dir, "internal"));

    for dir in candidate_dirs {
        for suffix in 0..=16usize {
            let stem = if suffix == 0 { "body-encoding".to_string() } else { format!("body-encoding-{suffix}") };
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

pub(crate) fn package_dir(program: &Program, file: FileId) -> String {
    program.workspace.package_of(&program.files[file].path).map_or_else(String::new, |p| p.dir.clone())
}

fn namespace_observed_files(program: &Program) -> BTreeSet<FileId> {
    let mut observed = BTreeSet::new();
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx) else { continue };
            let Some(target) = program.file(path) else { continue };
            if matches!(imp.uses, Uses::All { type_only: false }) || facts.response_encoding.namespace_enumerated_imports.contains(&imp_idx)
            {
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
