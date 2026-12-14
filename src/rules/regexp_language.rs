//! Whole-program rule (`duplicate-regexp-language`) for 3+ source files in the same package
//! defining private constant extension-matcher regular expressions that recognize the exact same
//! DFA language and are used exclusively for boolean `.test(...)`.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{
    CanonicalExtensionKey, ExportSource, ExtensionMatcher, FileId, FileKind, ImportKind, Program, RepoPath, Resolution, Uses,
    prove_dfa_equivalence,
};
use crate::workspace;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "duplicate-regexp-language",
    summary: "Three or more source files define private extension-matcher regexes that recognize the exact same language",
    help: "extract one shared exported regex constant into a sibling leaf utility module and import it in each caller",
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

const UTILITY_DIR_NAMES: &[&str] = &["utils", "util", "shared", "common"];

const JS_RESERVED: &[&str] = &[
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "import",
    "in",
    "instanceof",
    "let",
    "new",
    "null",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "static",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
    "arguments",
    "eval",
];

/// One participating constant regex declaration inside a `duplicate-regexp-language` group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegExpGroupMember {
    pub file: FileId,
    pub decl_index: usize,
}

/// One proven multi-file group of constant extension-matcher regexes sharing an identical DFA language.
#[derive(Clone, Debug)]
pub struct RegExpLanguageGroup {
    pub package_dir: String,
    pub canonical_key: CanonicalExtensionKey,
    pub canonical_matcher: ExtensionMatcher,
    pub members: Vec<RegExpGroupMember>,
    /// Target path of the synthesized zero-import leaf utility module.
    pub leaf_path: RepoPath,
    /// Exported constant identifier in `leaf_path`.
    pub export_name: String,
}

/// Detect all provably shareable extension-matcher regex groups across `program`.
pub fn detect(program: &Program) -> Vec<RegExpLanguageGroup> {
    let observable_ns = namespace_observed_files(program);
    let runtime_adj = runtime_adjacency(program);

    type GroupKey = (String, CanonicalExtensionKey);
    let mut raw_groups: BTreeMap<GroupKey, Vec<RegExpGroupMember>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let rf = &facts.regexp_language;
        if rf.decls.is_empty() || rf.has_reflection_hazard {
            continue;
        }
        if observable_ns.contains(&file) || in_runtime_cycle(&runtime_adj, file) {
            continue;
        }
        let pkg_dir = package_dir(program, file);
        for (decl_index, decl) in rf.decls.iter().enumerate() {
            let key = (pkg_dir.clone(), decl.matcher.canonical_key());
            raw_groups.entry(key).or_default().push(RegExpGroupMember { file, decl_index });
        }
    }

    let mut existing_dirs: BTreeSet<String> = BTreeSet::new();
    for facts in &program.files {
        if facts.kind == FileKind::Source {
            let d = workspace::parent(facts.path.as_str());
            existing_dirs.insert(d.to_string());
        }
    }

    let mut groups = Vec::new();
    let mut reserved_paths: BTreeSet<RepoPath> = BTreeSet::new();

    for ((pkg_dir, canonical_key), mut members) in raw_groups {
        members.sort_by(|a, b| {
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].regexp_language.decls[a.decl_index].decl_stmt_span.0;
            let sb = program.files[b.file].regexp_language.decls[b.decl_index].decl_stmt_span.0;
            (pa, sa).cmp(&(pb, sb))
        });

        let Some(first) = members.first() else { continue };
        let rep_matcher = program.files[first.file].regexp_language.decls[first.decl_index].matcher.clone();

        // Confirm exact DFA product-automaton equivalence for every member against the group representative.
        members.retain(|m| {
            let cand = &program.files[m.file].regexp_language.decls[m.decl_index].matcher;
            prove_dfa_equivalence(&rep_matcher, cand).is_ok()
        });

        let distinct_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
        if distinct_files.len() < MIN_DISTINCT_FILES {
            continue;
        }

        let export_name = pick_export_name(program, &members);
        let Some(leaf_path) = choose_leaf_path(program, &pkg_dir, &distinct_files, &export_name, &existing_dirs, &reserved_paths) else {
            continue;
        };
        reserved_paths.insert(leaf_path.clone());

        groups.push(RegExpLanguageGroup {
            package_dir: pkg_dir,
            canonical_key,
            canonical_matcher: rep_matcher,
            members,
            leaf_path,
            export_name,
        });
    }

    groups.sort_by(|a, b| {
        let pa = program.files[a.members[0].file].path.as_str();
        let pb = program.files[b.members[0].file].path.as_str();
        let sa = program.files[a.members[0].file].regexp_language.decls[a.members[0].decl_index].decl_stmt_span.0;
        let sb = program.files[b.members[0].file].regexp_language.decls[b.members[0].decl_index].decl_stmt_span.0;
        (pa, sa, &a.canonical_key).cmp(&(pb, sb, &b.canonical_key))
    });

    groups
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for group in detect(program) {
        let primary = &group.members[0];
        let primary_facts = &program.files[primary.file];
        let primary_decl = &primary_facts.regexp_language.decls[primary.decl_index];
        let distinct_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();
        let literal = group.canonical_matcher.render_literal();
        let message = format!("{} files repeat the same extension-matcher regex `{literal}`", distinct_files.len());
        let suffix_tag = if group.canonical_key.0 { "query" } else { "end" };
        let flag_tag = if group.canonical_key.1 { ":i" } else { "" };
        let subject = format!("{}:{suffix_tag}{flag_tag}", group.canonical_key.2.join("|"));

        let mut finding = Finding::new(&RULE, &primary_facts.path, primary_decl.span, MODULE_ANCHOR, &subject, message);
        finding.measure = (group.members.len() - 1) as u32;
        for sibling in &group.members[1..] {
            let sib_facts = &program.files[sibling.file];
            let sib_decl = &sib_facts.regexp_language.decls[sibling.decl_index];
            finding.witness.push(Witness {
                path: sib_facts.path.clone(),
                span: sib_decl.span,
                note: format!("equivalent extension-matcher `{}`", sib_decl.matcher.render_literal()),
            });
        }
        out.push(finding);
    }
}

fn pick_export_name(program: &Program, members: &[RegExpGroupMember]) -> String {
    let mut counts: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for m in members {
        let decl = &program.files[m.file].regexp_language.decls[m.decl_index];
        if !is_valid_ident(&decl.name) {
            continue;
        }
        let entry = counts.entry(decl.name.as_str()).or_default();
        entry.0 += 1;
        if decl.test_calls.iter().any(|c| c.in_type_assertion) {
            entry.1 += 1;
        }
    }
    counts
        .into_iter()
        .max_by(|(na, (ca, ta)), (nb, (cb, tb))| ca.cmp(cb).then_with(|| ta.cmp(tb)).then_with(|| nb.cmp(na)))
        .map_or_else(|| "extensionMatcherRE".to_string(), |(name, _)| name.to_string())
}

fn is_valid_ident(name: &str) -> bool {
    let mut bytes = name.bytes();
    let Some(first) = bytes.next() else { return false };
    let first_ok = first.is_ascii_alphabetic() || first == b'_' || first == b'$';
    let rest_ok = bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$');
    first_ok && rest_ok && !JS_RESERVED.contains(&name)
}

fn choose_leaf_path(
    program: &Program,
    pkg_dir: &str,
    distinct_files: &BTreeSet<FileId>,
    export_name: &str,
    existing_dirs: &BTreeSet<String>,
    reserved_paths: &BTreeSet<RepoPath>,
) -> Option<RepoPath> {
    let common_dir = common_ancestor_dir(program, pkg_dir, distinct_files);
    let has_nested_callers = distinct_files.iter().any(|&f| workspace::parent(program.files[f].path.as_str()) != common_dir);
    let ext = choose_extension(program, distinct_files);

    let mut candidate_dirs: Vec<String> = Vec::new();
    let mut push_dir = |d: String| {
        if (pkg_dir.is_empty() || d == pkg_dir || d.starts_with(&format!("{pkg_dir}/"))) && !candidate_dirs.contains(&d) {
            candidate_dirs.push(d);
        }
    };

    // 1. Prefer an existing sibling utility directory (e.g. `<pkg>/utils` beside `<pkg>/node`).
    let parent_of_common = workspace::parent(&common_dir);
    for util in UTILITY_DIR_NAMES {
        if !common_dir.is_empty() {
            let sibling_util = join_dir(parent_of_common, util);
            if existing_dirs.contains(&sibling_util) {
                push_dir(sibling_util);
            }
        }
    }
    for util in UTILITY_DIR_NAMES {
        let pkg_util = join_dir(pkg_dir, util);
        if existing_dirs.contains(&pkg_util) {
            push_dir(pkg_util);
        }
        let src_util = join_dir(&join_dir(pkg_dir, "src"), util);
        if existing_dirs.contains(&src_util) {
            push_dir(src_util);
        }
        let common_util = join_dir(&common_dir, util);
        if existing_dirs.contains(&common_util) {
            push_dir(common_util);
        }
    }

    // 2. If all callers live directly in `common_dir`, a sibling in `common_dir` causes no tangle.
    // Otherwise create a clean leaf `<common_dir>/utils` directory (sibling to caller subdirs).
    if !has_nested_callers {
        push_dir(common_dir.clone());
    } else {
        push_dir(join_dir(&common_dir, "utils"));
        push_dir(common_dir.clone());
    }

    for dir in candidate_dirs {
        for suffix in 0..=16usize {
            let stem = if suffix == 0 { export_name.to_string() } else { format!("{export_name}{suffix}") };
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

/// True if `candidate` matches a package's declared public entry point (`exports`, `main`, `module`, `bin`).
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
        let mut targets = Vec::new();
        collect_export_targets(exports, &mut targets);
        if targets.iter().any(|t| path_matches_export_target(&rel_dot, rel_stem, t)) {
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

/// True if adding runtime imports `caller -> target` would create or worsen a `tangle` finding.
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

/// Files whose module namespace is enumerated, escaped, `export * as ns`'d, or dynamically loaded
/// (plus files transitively `export *`'d by one).
fn namespace_observed_files(program: &Program) -> BTreeSet<FileId> {
    let mut observed = BTreeSet::new();
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx) else { continue };
            let Some(target) = program.file(path) else { continue };
            if matches!(imp.uses, Uses::All { type_only: false }) || facts.regexp_language.namespace_enumerated_imports.contains(&imp_idx) {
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
