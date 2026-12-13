//! `clean-architecture`: S5 semantic architecture, anti-unification & portability generator (+ N01/N03/N08/N09).

use super::intent::IntentMap;
use super::patch::imports::relative;
use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::finding::{Finding, Span};
use crate::front::rewrite::{FileRewriteCx, RewriteCandidate, TextReplacement, arch};
use crate::model::{ExportSource, FileId, FileKind, ImportKind, Init, Program, RepoPath, Resolution, Uses};
use crate::workspace::{Package, parent};
use std::collections::{BTreeMap, BTreeSet};

pub struct CleanArchitecture;

impl Generator for CleanArchitecture {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let intent = IntentMap::build(program);
        let mut moves = Vec::new();
        let mut edge_seen: BTreeSet<(FileId, u32)> = BTreeSet::new();

        for (aim, reported) in cx.reported.iter().enumerate() {
            if cx.budget.expired() {
                break;
            }
            let finding = &reported.finding;
            let Some(file) = program.file(&finding.path) else { continue };
            match finding.rule.name() {
                "type-only-import-export-leak" => {
                    if let Some(mv) = fix_type_only_leak(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "self-import" => {
                    if let Some(mv) = fix_self_import(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "layer-inversion" => {
                    moves.extend(fix_layer_inversion(program, file, finding, aim));
                }
                "test-app-source-import" => {
                    if let Some(mv) = fix_test_app_source_import(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "compat-shim" => {
                    if let Some(mv) = fix_compat_shim(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "single-implementation-interface" => {
                    if let Some(mv) = fix_single_impl_interface(program, &intent, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "test-only-export" => {
                    if let Some(mv) = fix_test_only_export(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "near-duplicate-type" => {
                    if let Some(mv) = fix_near_duplicate_type(program, &intent, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "tangle" => {
                    moves.extend(fix_tangle(program, file, finding, aim));
                }
                "generic-imports-specific" => {
                    moves.extend(fix_generic_imports_specific(program, file, finding, aim));
                }
                "barrel-bloat" => {
                    if let Some(mv) = fix_barrel_bloat(program, file, aim) {
                        moves.push(mv);
                    }
                }
                "misplaced-export" => {
                    if let Some(mv) = fix_misplaced_export(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "micro-helper-fragmentation" => {
                    if let Some(mv) = fix_micro_helpers(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "pure-forwarder" => {
                    // N08: single-caller trivial private helper inline when in same file.
                    if let Some(mv) = fix_n08_trivial_helper(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "near-duplicate" => {
                    if let Some(mv) = fix_near_duplicate(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "call-site-ritual" => {
                    if let Some(mv) = fix_call_site_ritual(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "optional-spread-ritual" => {
                    if let Some(mv) = fix_optional_spread_ritual(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "scattered-env-read" => {
                    if let Some(mv) = fix_scattered_env_read(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "stateless-class" => {
                    if let Some(mv) = fix_stateless_class(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "feature-envy" => {
                    if let Some(mv) = fix_feature_envy(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "low-cohesion-class" => {
                    if let Some(mv) = fix_low_cohesion_class(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "inlined-slice-complexity" => {
                    if let Some(mv) = fix_inlined_slice_complexity(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "duplicate-store-factory" => {
                    if let Some(mv) = fix_duplicate_store_factory(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "prop-drilling" => {
                    if let Some(mv) = fix_prop_drilling(program, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "module-state" => {
                    // N03: migrate module state to the repository's `getGlobalObject` convention.
                    if let Some(mv) = fix_n03_module_state(program, &intent, file, finding, aim) {
                        moves.push(mv);
                    }
                }
                "edge-top-level-node-import" => {
                    edge_seen.insert((file, finding.span.start));
                    if let Some(mv) = fix_n01_edge_import(program, file, finding.span, vec![aim]) {
                        moves.push(mv);
                    }
                }
                _ => {}
            }
        }

        // N01: proactive scan for top-level static `node:*` imports in edge-targeted packages.
        for (file, facts) in program.files.iter().enumerate() {
            if cx.budget.expired() {
                break;
            }
            if facts.kind != FileKind::Source
                || !intent.module(file).runtime.is_edge
                || facts
                    .path
                    .as_str()
                    .split('/')
                    .any(|s| matches!(s, "node" | "cli" | "bin" | "scripts" | "test" | "tests" | "fixtures" | "__tests__"))
            {
                continue;
            }
            for import in &facts.imports {
                if import.kind == ImportKind::Static
                    && !import.type_only
                    && import.specifier.starts_with("node:")
                    && edge_seen.insert((file, import.span.start))
                    && let Some(mv) = fix_n01_edge_import(program, file, import.span, Vec::new())
                {
                    moves.push(mv);
                }
            }
        }

        moves
    }
}

fn file_cx(program: &Program, file: FileId) -> Option<FileRewriteCx<'_>> {
    let facts = &program.files[file];
    let text = program.snapshot.text(&facts.path)?;
    Some(FileRewriteCx { file, path: &facts.path, text: text.as_ref(), facts })
}

fn relative_spec(program: &Program, from: FileId, to: FileId) -> String {
    let from_facts = &program.files[from];
    let style = from_facts.imports.iter().find(|i| i.specifier.starts_with('.')).map_or("", |i| i.specifier.as_str());
    relative(&from_facts.path, &program.files[to].path, style)
}

fn is_inert_file(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    facts.imports.iter().all(|i| i.type_only) && facts.decls.iter().all(|d| d.init == Init::Inert)
}

fn reaches_any(program: &Program, from: FileId, targets: &BTreeSet<FileId>) -> bool {
    let mut seen = BTreeSet::from([from]);
    let mut stack = vec![from];
    while let Some(cur) = stack.pop() {
        for edge in &program.runtime_edges[cur] {
            if targets.contains(&edge.to) && edge.to != from {
                return true;
            }
            if seen.insert(edge.to) {
                stack.push(edge.to);
            }
        }
    }
    false
}

fn pick_acyclic_home(program: &Program, candidates: &[FileId]) -> Option<FileId> {
    let set: BTreeSet<FileId> = candidates.iter().copied().collect();
    candidates
        .iter()
        .copied()
        .filter(|&f| !program.roots.contains(&f) && !reaches_any(program, f, &set))
        .min_by_key(|&f| (!is_inert_file(program, f), f))
}

fn fix_type_only_leak(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let import = fcx.facts.imports.iter().find(|i| i.span == finding.span)?;
    let type_only_names = match &import.uses {
        Uses::Names(names) => names.iter().filter(|n| !n.value).map(|n| n.name.clone()).collect(),
        _ => Vec::new(),
    };
    let cand = arch::demote_import_type(&fcx, import.span, &type_only_names, true, "demote-import-type")?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_self_import(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let cand = arch::remove_self_import(&fcx, finding.span)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_layer_inversion(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Vec<Move> {
    let mut out = Vec::new();
    let Some(fcx) = file_cx(program, file) else { return out };
    let Some((idx, import)) = fcx.facts.imports.iter().enumerate().find(|(_, i)| i.span == finding.span) else {
        return out;
    };
    // Strategy A: if every imported specifier is only used in type positions, demote to `import type`.
    let all_type_only = match &import.uses {
        Uses::Names(names) => !names.is_empty() && names.iter().all(|n| !n.value),
        Uses::All { type_only } => *type_only,
        Uses::Nothing => false,
    };
    if all_type_only && !import.type_only && import.kind == ImportKind::Static {
        let names = match &import.uses {
            Uses::Names(n) => n.iter().map(|u| u.name.clone()).collect(),
            _ => Vec::new(),
        };
        if let Some(cand) = arch::demote_import_type(&fcx, import.span, &names, true, "demote-layer-import-type")
            && let Some(mv) = semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
        {
            out.push(mv);
        }
    }
    // Strategy B: retarget deep cross-package import to package's public `exports` specifier when all symbols are exported there.
    if let Some(Resolution::File(target_path)) = program.resolutions[file].get(idx)
        && let Some(pkg) = program.workspace.package_of(target_path)
        && let Some(public_spec) = public_export_specifier(program, pkg, &import.uses)
    {
        let step = format!("retarget deep import `{}` to public package export `{public_spec}`", import.specifier);
        if let Some(cand) = arch::rewrite_import_specifier(&fcx, import.span, &public_spec, "retarget-public-export", step)
            && let Some(mv) = semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
        {
            out.push(mv);
        }
    }
    out
}

fn fix_test_app_source_import(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let (idx, import) = fcx.facts.imports.iter().enumerate().find(|(_, i)| i.span == finding.span)?;
    let Resolution::File(target_path) = program.resolutions[file].get(idx)? else { return None };
    let pkg = program.workspace.package_of(target_path)?;
    let public_spec = public_export_specifier(program, pkg, &import.uses)?;
    let step = format!("import `{public_spec}` by package name instead of relative source path `{}`", import.specifier);
    let cand = arch::rewrite_import_specifier(&fcx, import.span, &public_spec, "import-package-name", step)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

/// Find the public package specifier (`pkg` or `pkg/subpath`) whose entry module exports every
/// imported name in `uses`.
fn public_export_specifier(program: &Program, pkg: &Package, uses: &Uses) -> Option<String> {
    let pkg_name = pkg.name.as_deref()?;
    let needed: Vec<&str> = match uses {
        Uses::Names(names) if !names.is_empty() => names.iter().map(|n| n.name.as_str()).collect(),
        _ => return None,
    };
    let mut candidates: Vec<(String, RepoPath)> = Vec::new();
    if let Some(exports) = pkg.manifest.get("exports").and_then(serde_json::Value::as_object) {
        for (subpath, target) in exports {
            if subpath.contains('*') {
                continue;
            }
            let Some(rel_target) = extract_export_target_path(target) else { continue };
            let full = resolve_pkg_source_path(program, pkg, rel_target);
            if let Some(entry_path) = full {
                let spec = if subpath == "." { pkg_name.to_string() } else { format!("{pkg_name}/{}", subpath.trim_start_matches("./")) };
                candidates.push((spec, entry_path));
            }
        }
    }
    if candidates.is_empty()
        && let Some(main_field) = pkg.manifest.get("main").and_then(serde_json::Value::as_str)
        && let Some(entry_path) = resolve_pkg_source_path(program, pkg, main_field)
    {
        candidates.push((pkg_name.to_string(), entry_path));
    }
    // Prefer root package name (`pkg`) before subpaths.
    candidates.sort_by_key(|(spec, _)| (spec.contains('/'), spec.clone()));
    for (spec, entry_path) in candidates {
        let Some(entry_file) = program.file(&entry_path) else { continue };
        if needed.iter().all(|name| file_exports_symbol(program, entry_file, name, &mut BTreeSet::new())) {
            return Some(spec);
        }
    }
    None
}

fn extract_export_target_path(val: &serde_json::Value) -> Option<&str> {
    match val {
        serde_json::Value::String(s) => Some(s.as_str()),
        serde_json::Value::Object(map) => {
            for key in ["types", "import", "default", "node", "browser", "module"] {
                if let Some(v) = map.get(key)
                    && let Some(s) = extract_export_target_path(v)
                {
                    return Some(s);
                }
            }
            map.values().find_map(extract_export_target_path)
        }
        _ => None,
    }
}

fn resolve_pkg_source_path(program: &Program, pkg: &Package, raw: &str) -> Option<RepoPath> {
    let trimmed = raw.trim_start_matches("./");
    let joined = |p: &str| if pkg.dir.is_empty() { RepoPath::new(p) } else { RepoPath::new(format!("{}/{p}", pkg.dir)) };
    let direct = joined(trimmed);
    if program.file(&direct).is_some() {
        return Some(direct);
    }
    // Map dist/build paths back to `src/` when package uses `outDir` / `rootDir`.
    let mut tries = Vec::new();
    for stem_src in [trimmed.strip_prefix("dist/"), trimmed.strip_prefix("build/"), trimmed.strip_prefix("lib/"), Some(trimmed)] {
        let Some(rest) = stem_src else { continue };
        let base = rest
            .strip_suffix(".d.ts")
            .or_else(|| rest.strip_suffix(".js"))
            .or_else(|| rest.strip_suffix(".mjs"))
            .or_else(|| rest.strip_suffix(".cjs"))
            .unwrap_or(rest);
        for prefix in ["src/", ""] {
            for ext in [".ts", ".tsx", ".mts", ".js"] {
                tries.push(joined(&format!("{prefix}{base}{ext}")));
            }
        }
    }
    tries.into_iter().find(|p| program.file(p).is_some())
}

fn file_exports_symbol(program: &Program, file: FileId, name: &str, seen: &mut BTreeSet<FileId>) -> bool {
    if !seen.insert(file) {
        return false;
    }
    let facts = &program.files[file];
    if facts.exports.iter().any(|e| e.name == name) {
        return true;
    }
    for &star_import in &facts.stars {
        if let Some(target) = program.imports.target(file, star_import)
            && file_exports_symbol(program, target, name, seen)
        {
            return true;
        }
    }
    false
}

fn fix_compat_shim(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    if program.roots.contains(&file) {
        return None;
    }
    let fcx = file_cx(program, file)?;
    let (export_idx, _) = fcx
        .facts
        .exports
        .iter()
        .enumerate()
        .find(|(_, e)| e.span == finding.span || finding.span.contains(e.span) || e.span.contains(finding.span))?;
    let mut by_importer: BTreeMap<FileId, Vec<Span>> = BTreeMap::new();
    if let Some(refs) = program.referrers.get(&(file, export_idx)) {
        if refs.iter().any(|r| r.interface) {
            return None;
        }
        for r in refs {
            by_importer.entry(r.file).or_default().push(r.span);
        }
    }
    let mut importer_cxs: Vec<(FileRewriteCx<'_>, Vec<Span>)> = Vec::new();
    for (imp_file, spans) in by_importer {
        importer_cxs.push((file_cx(program, imp_file)?, spans));
    }
    let importer_refs: Vec<(&FileRewriteCx<'_>, Vec<Span>)> = importer_cxs.iter().map(|(c, s)| (c, s.clone())).collect();
    let cand = arch::inline_compat_alias(&fcx, finding.span, &importer_refs)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_single_impl_interface(program: &Program, _intent: &IntentMap, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    if program.roots.contains(&file) {
        return None;
    }
    let type_idx = program.files[file].types.iter().position(|t| t.span == finding.span)?;
    let [(impl_file, impl_type_idx)] = program.implementers.get(&(file, type_idx))?.as_slice() else {
        return None;
    };
    let impl_file = *impl_file;
    let impl_span = program.files[impl_file].types[*impl_type_idx].span;
    let iface_name = &program.files[file].types[type_idx].name;
    let export_idx = program.files[file].exports.iter().position(|e| e.name == *iface_name);

    let mut by_importer: BTreeMap<FileId, Vec<Span>> = BTreeMap::new();
    if let Some(eidx) = export_idx
        && let Some(refs) = program.referrers.get(&(file, eidx))
    {
        if refs.iter().any(|r| r.interface) {
            return None;
        }
        for r in refs {
            by_importer.entry(r.file).or_default().push(r.span);
        }
    }

    let iface_cx = file_cx(program, file)?;
    let impl_cx = file_cx(program, impl_file)?;
    let mut importer_cxs: Vec<(FileRewriteCx<'_>, Vec<Span>)> = Vec::new();
    for (imp_file, spans) in by_importer {
        importer_cxs.push((file_cx(program, imp_file)?, spans));
    }
    let importer_refs: Vec<(&FileRewriteCx<'_>, Vec<Span>)> = importer_cxs.iter().map(|(c, s)| (c, s.clone())).collect();
    let cand = arch::collapse_single_impl_interface(
        &iface_cx,
        finding.span,
        &impl_cx,
        impl_span,
        |from| relative_spec(program, from, impl_file),
        &importer_refs,
    )?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_test_only_export(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    if program.roots.contains(&file) {
        return None;
    }
    let facts = &program.files[file];
    let (exp_idx, exp) = facts.exports.iter().enumerate().find(|(_, e)| e.span == finding.span)?;
    let ExportSource::Local { used_locally: false } = exp.source else { return None };
    let refs = program.referrers.get(&(file, exp_idx))?;
    let test_files: BTreeSet<FileId> = refs.iter().map(|r| r.file).collect();
    let [test_file] = test_files.into_iter().collect::<Vec<_>>()[..] else { return None };
    let decl = facts.decls.iter().find(|d| d.exports.contains(&exp_idx))?;
    let from_cx = file_cx(program, file)?;
    let to_cx = file_cx(program, test_file)?;
    let step = format!("move test-only helper `{}` from {} into {}", exp.name, facts.path, to_cx.path);
    let cand = arch::relocate_declaration(&from_cx, &to_cx, decl.span, &exp.name, false, "relocate-test-only-helper", step)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_near_duplicate_type(program: &Program, _intent: &IntentMap, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let w = finding.witness.first()?;
    let other_file = program.file(&w.path)?;
    let pkg = |f: FileId| program.workspace.package_of(&program.files[f].path).map(|p| &p.dir);
    if pkg(file) != pkg(other_file) {
        return None;
    }
    // `other_file` (`w`) is the earlier-declared type `A`; `file` (`finding`) is `B`.
    let cx_a = file_cx(program, other_file)?;
    let cx_b = file_cx(program, file)?;
    let rel = (other_file != file).then(|| relative_spec(program, file, other_file));
    let cand = arch::factor_near_duplicate_type(&cx_a, w.span, &cx_b, finding.span, rel.as_deref())?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_tangle(program: &Program, _file: FileId, finding: &Finding, aim: usize) -> Vec<Move> {
    let mut out = Vec::new();
    // Parse parent & child dir names from `tangle` message: "`parent` and its subdirectory `child` import each other".
    let mut quoted = finding.message.split('`');
    let _ = quoted.next();
    let Some(parent_raw) = quoted.next() else { return out };
    let _ = quoted.next();
    let Some(child_dir) = quoted.next() else { return out };
    let parent_dir = if parent_raw == "the repository root" { "" } else { parent_raw };

    let is_in_parent = |f: FileId| parent(program.files[f].path.as_str()) == parent_dir;
    let is_in_child = |f: FileId| {
        let d = parent(program.files[f].path.as_str());
        d == child_dir || d.starts_with(&format!("{child_dir}/"))
    };

    let mut down_edges: Vec<(FileId, usize, FileId)> = Vec::new();
    let mut up_edges: Vec<(FileId, usize, FileId)> = Vec::new();
    for (from, facts) in program.files.iter().enumerate() {
        if matches!(facts.kind, FileKind::Test | FileKind::Story | FileKind::Generated) {
            continue;
        }
        for (idx, to, kind) in program.imports.of(from) {
            if kind != crate::model::EdgeKind::Load || facts.imports[idx].kind == ImportKind::ReExport {
                continue;
            }
            if is_in_parent(from) && is_in_child(to) {
                down_edges.push((from, idx, to));
            } else if is_in_child(from) && is_in_parent(to) {
                up_edges.push((from, idx, to));
            }
        }
    }

    // Strategy A: if every edge in `up_edges` (or `down_edges`) is type-only, demote all of them!
    for (dir_label, edges) in [("upward", &up_edges), ("downward", &down_edges)] {
        if edges.is_empty() {
            continue;
        }
        let mut combined_edits: Vec<TextReplacement> = Vec::new();
        let mut all_ok = true;
        for &(from, idx, _) in edges {
            let Some(fcx) = file_cx(program, from) else {
                all_ok = false;
                break;
            };
            let import = &fcx.facts.imports[idx];
            let all_type = match &import.uses {
                Uses::Names(names) => !names.is_empty() && names.iter().all(|n| !n.value),
                Uses::All { type_only } => *type_only,
                Uses::Nothing => false,
            };
            if !all_type || import.kind != ImportKind::Static || import.type_only {
                all_ok = false;
                break;
            }
            let names: Vec<String> = match &import.uses {
                Uses::Names(n) => n.iter().map(|u| u.name.clone()).collect(),
                _ => Vec::new(),
            };
            if let Some(cand) = arch::demote_import_type(&fcx, import.span, &names, true, "demote-tangle-import-type") {
                combined_edits.extend(cand.edits);
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok && !combined_edits.is_empty() {
            let cand = RewriteCandidate {
                strategy: "demote-tangle-import-type",
                step: format!(
                    "demote {} {dir_label} tangle import(s) between `{parent_raw}` and `{child_dir}` to `import type`",
                    edges.len()
                ),
                edits: combined_edits,
                text: None,
                cascading: true,
            };
            if let Some(mv) = semantic_move(program, MoveKind::BreakCycle, vec![aim], cand) {
                out.push(mv);
            }
        }
    }
    out
}

fn fix_generic_imports_specific(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Vec<Move> {
    let mut out = Vec::new();
    let Some(fcx) = file_cx(program, file) else { return out };
    let Some((idx, import)) = fcx.facts.imports.iter().enumerate().find(|(_, i)| i.span == finding.span) else {
        return out;
    };
    let all_type = match &import.uses {
        Uses::Names(names) => !names.is_empty() && names.iter().all(|n| !n.value),
        Uses::All { type_only } => *type_only,
        Uses::Nothing => false,
    };
    if all_type && !import.type_only && import.kind == ImportKind::Static {
        let names = match &import.uses {
            Uses::Names(n) => n.iter().map(|u| u.name.clone()).collect(),
            _ => Vec::new(),
        };
        if let Some(cand) = arch::demote_import_type(&fcx, import.span, &names, true, "demote-generic-specific-type")
            && let Some(mv) = semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
        {
            out.push(mv);
        }
    }
    // Strategy B: if importing a single self-contained declaration only used by this generic module, move it into the generic module.
    if let Uses::Names(names) = &import.uses
        && names.len() == 1
        && let Some(target_file) = program.imports.target(file, idx)
        && !program.roots.contains(&target_file)
    {
        let name = &names[0].name;
        if let Some((eidx, exp)) = program.files[target_file].exports.iter().enumerate().find(|(_, e)| e.name == *name)
            && matches!(exp.source, ExportSource::Local { used_locally: false })
            && program.referrers.get(&(target_file, eidx)).is_some_and(|rs| rs.iter().all(|r| r.file == file))
            && let Some(decl) = program.files[target_file].decls.iter().find(|d| d.exports.contains(&eidx))
            && let Some(from_cx) = file_cx(program, target_file)
        {
            let step = format!("move generic helper `{name}` out of {} into {}", from_cx.path, fcx.path);
            if let Some(cand) = arch::relocate_declaration(&from_cx, &fcx, decl.span, name, false, "relocate-from-specific", step)
                && let Some(mv) = semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
            {
                out.push(mv);
            }
        }
    }
    out
}

fn fix_barrel_bloat(program: &Program, barrel: FileId, aim: usize) -> Option<Move> {
    if program.roots.contains(&barrel) {
        return None;
    }
    let barrel_facts = &program.files[barrel];
    let mut all_edits = Vec::new();
    let mut retargeted_importers = 0usize;

    for (importer, imp_facts) in program.files.iter().enumerate() {
        if importer == barrel {
            continue;
        }
        for (idx, to, _) in program.imports.of(importer) {
            if to != barrel {
                continue;
            }
            let import = &imp_facts.imports[idx];
            if import.kind != ImportKind::Static {
                continue;
            }
            let Uses::Names(names) = &import.uses else { continue };
            let mut targets: BTreeMap<String, String> = BTreeMap::new();
            let mut ok = true;
            for n in names {
                let Some(exp) = barrel_facts.exports.iter().find(|e| e.name == n.name) else {
                    ok = false;
                    break;
                };
                let ExportSource::Reexport { import: re_idx, .. } = &exp.source else {
                    ok = false;
                    break;
                };
                let Some(leaf) = program.imports.target(barrel, *re_idx) else {
                    ok = false;
                    break;
                };
                targets.insert(n.name.clone(), relative_spec(program, importer, leaf));
            }
            if !ok || targets.is_empty() {
                continue;
            }
            let Some(icx) = file_cx(program, importer) else { continue };
            if let Some(edits) = arch::retarget_barrel_importer(&icx, import.span, &targets) {
                all_edits.extend(edits);
                retargeted_importers += 1;
            }
        }
    }
    if retargeted_importers == 0 || all_edits.is_empty() {
        return None;
    }
    let cand = RewriteCandidate {
        strategy: "bypass-bloated-barrel",
        step: format!("retarget {retargeted_importers} importer(s) past bloated barrel {} to leaf modules", barrel_facts.path),
        edits: all_edits,
        text: None,
        cascading: false,
    };
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_misplaced_export(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    if program.roots.contains(&file) {
        return None;
    }
    let w = finding.witness.first()?;
    let dest_file = program.file(&w.path)?;
    let facts = &program.files[file];
    let (exp_idx, exp) = facts.exports.iter().enumerate().find(|(_, e)| e.span == finding.span)?;
    let decl = facts.decls.iter().find(|d| d.exports.contains(&exp_idx))?;
    let from_cx = file_cx(program, file)?;
    let to_cx = file_cx(program, dest_file)?;
    let step = format!("relocate misplaced export `{}` from {} into its sole consumer {}", exp.name, from_cx.path, to_cx.path);
    let cand = arch::relocate_declaration(&from_cx, &to_cx, decl.span, &exp.name, false, "relocate-misplaced-export", step)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_micro_helpers(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let call_spans: Vec<Span> = finding.witness.iter().map(|w| w.span).collect();
    let step = format!("inline {} single-caller trivial helpers into caller in {}", call_spans.len(), fcx.path);
    let cand = arch::inline_micro_helpers(&fcx, &call_spans, "inline-micro-helpers", step)?;
    semantic_move(program, MoveKind::Inline, vec![aim], cand)
}

fn fix_n08_trivial_helper(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fn_id = program.function_at(&finding.path, finding.span)?;
    let func = program.function(fn_id);
    if !func.exported_as.is_empty() || !program.frontier.closed[fn_id] {
        return None;
    }
    let [(caller_id, call_idx)] = program.demand.callers[fn_id].as_slice() else {
        return None;
    };
    let (caller_file, _) = program.calls.functions[*caller_id];
    if caller_file != file {
        return None;
    }
    let call_span = program.function(*caller_id).calls[*call_idx].span;
    let fcx = file_cx(program, file)?;
    let step = format!("inline single-caller trivial helper `{}` into its sole callsite in {}", func.label(), fcx.path);
    let cand = arch::inline_micro_helpers(&fcx, &[call_span], "inline-trivial-helper", step)?;
    semantic_move(program, MoveKind::Inline, vec![aim], cand)
}

fn fix_near_duplicate(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let mut members = vec![(file, finding.span)];
    for w in &finding.witness {
        members.push((program.file(&w.path)?, w.span));
    }
    let pkg = |f: FileId| program.workspace.package_of(&program.files[f].path).map(|p| &p.dir);
    if members.len() < 2 || members.iter().any(|(f, _)| pkg(*f) != pkg(file)) {
        return None;
    }
    let unique_files: Vec<FileId> = members.iter().map(|(f, _)| *f).collect::<BTreeSet<_>>().into_iter().collect();
    let home = if unique_files.len() == 1 { unique_files[0] } else { pick_acyclic_home(program, &unique_files)? };
    let home_idx = members.iter().position(|(f, _)| *f == home)?;
    let mut sites = Vec::with_capacity(members.len());
    for &(f, sp) in &members {
        let fcx = file_cx(program, f)?;
        let import_spec_to_home = (f != home).then(|| relative_spec(program, f, home));
        sites.push(arch::CloneSite { cx: fcx, span: sp, import_spec_to_home });
    }
    let cand = arch::anti_unify_clones(home_idx, &sites, "anti-unify-near-duplicate")?;
    semantic_move(program, MoveKind::Extract, vec![aim], cand)
}

fn fix_call_site_ritual(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let mut quoted = finding.message.split('`');
    let _ = quoted.next();
    let fn_a = quoted.next()?;
    let _ = quoted.next();
    let fn_b = quoted.next()?;

    let mut raw_sites = vec![(file, finding.span)];
    for w in &finding.witness {
        raw_sites.push((program.file(&w.path)?, w.span));
    }
    let pkg = |f: FileId| program.workspace.package_of(&program.files[f].path).map(|p| &p.dir);
    if raw_sites.len() < 3 || raw_sites.iter().any(|(f, _)| pkg(*f) != pkg(file)) {
        return None;
    }

    // Locate declaring files of `fn_a` and `fn_b` from the first callsite.
    let first_fn = program.function_at(&finding.path, finding.span)?;
    let first_call_idx = program.function(first_fn).calls.iter().position(|c| c.span == finding.span)?;
    let target_a = program.calls.targets[first_fn].get(first_call_idx).copied().flatten()?;
    let file_a = program.calls.functions[target_a].0;
    let next_call_idx = (first_call_idx + 1..program.function(first_fn).calls.len()).find(|&i| program.function(first_fn).calls[i].step)?;
    let target_b = program.calls.targets[first_fn].get(next_call_idx).copied().flatten()?;
    let file_b = program.calls.functions[target_b].0;

    let site_files: Vec<FileId> = raw_sites.iter().map(|(f, _)| *f).collect::<BTreeSet<_>>().into_iter().collect();
    let home = if site_files.len() == 1 {
        site_files[0]
    } else if !program.roots.contains(&file_a)
        && pkg(file_a) == pkg(file)
        && !reaches_any(program, file_a, &site_files.iter().copied().collect())
    {
        file_a
    } else {
        pick_acyclic_home(program, &site_files)?
    };
    let home_cx = file_cx(program, home)?;
    let imp_a = (file_a != home).then(|| relative_spec(program, home, file_a));
    let imp_b = (file_b != home).then(|| relative_spec(program, home, file_b));

    let mut sites = Vec::with_capacity(raw_sites.len());
    for (f, sp) in raw_sites {
        let fcx = file_cx(program, f)?;
        let import_spec_to_home = (f != home).then(|| relative_spec(program, f, home));
        sites.push(arch::RitualSite { cx: fcx, first_call_span: sp, import_spec_to_home });
    }
    let cand = arch::compose_call_site_ritual(&home_cx, fn_a, fn_b, &sites, (&imp_a, &imp_b))?;
    semantic_move(program, MoveKind::Extract, vec![aim], cand)
}

fn fix_optional_spread_ritual(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let mut files: Vec<FileId> = finding.witness.iter().filter_map(|w| program.file(&w.path)).collect();
    if files.is_empty() {
        files.push(file);
    }
    files.sort_unstable();
    files.dedup();
    let home = if files.len() == 1 { files[0] } else { pick_acyclic_home(program, &files)? };
    let home_cx = file_cx(program, home)?;
    let mut cxs = Vec::with_capacity(files.len());
    for &f in &files {
        let rel = (f != home).then(|| relative_spec(program, f, home));
        cxs.push((file_cx(program, f)?, rel));
    }
    let refs: Vec<(&FileRewriteCx<'_>, Option<String>)> = cxs.iter().map(|(c, r)| (c, r.clone())).collect();
    let cand = arch::extract_optional_spread_helper(&home_cx, &refs)?;
    semantic_move(program, MoveKind::Extract, vec![aim], cand)
}

fn fix_scattered_env_read(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let env_key = finding.message.split('`').nth(1)?;
    let mut files = vec![file];
    for w in &finding.witness {
        files.push(program.file(&w.path)?);
    }
    files.sort_unstable();
    files.dedup();
    let home = pick_acyclic_home(program, &files)?;
    let home_cx = file_cx(program, home)?;
    let mut cxs = Vec::with_capacity(files.len());
    for &f in &files {
        let rel = (f != home).then(|| relative_spec(program, f, home));
        cxs.push((file_cx(program, f)?, rel));
    }
    let refs: Vec<(&FileRewriteCx<'_>, Option<String>)> = cxs.iter().map(|(c, r)| (c, r.clone())).collect();
    let cand = arch::centralize_env_read(&home_cx, env_key, &refs)?;
    semantic_move(program, MoveKind::Extract, vec![aim], cand)
}

fn fix_stateless_class(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let cand = arch::flatten_stateless_class(&fcx, finding.span)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_feature_envy(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let class_is_closed =
        !program.roots.contains(&file) && !fcx.facts.decls.iter().any(|d| d.span.contains(finding.span) && !d.exports.is_empty());
    let cand = arch::extract_feature_envy_method(&fcx, finding.span, class_is_closed)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_low_cohesion_class(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let is_exported = fcx.facts.decls.iter().any(|d| d.span.contains(finding.span) && !d.exports.is_empty());
    let cand = arch::split_low_cohesion_class(&fcx, finding.span, is_exported)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_inlined_slice_complexity(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    if finding.witness.len() < 2 {
        return None;
    }
    let fcx = file_cx(program, file)?;
    let helper_spans: Vec<Span> = finding.witness[1..].iter().map(|w| w.span).collect();
    let cand = arch::bundle_slice_helper_params(&fcx, &helper_spans)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_duplicate_store_factory(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let factory_name = finding.message.split('`').nth(1)?;
    let fcx = file_cx(program, file)?;
    let cand = arch::consolidate_store_factory(&fcx, factory_name)?;
    semantic_move(program, MoveKind::Extract, vec![aim], cand)
}

fn fix_prop_drilling(program: &Program, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let param_name = finding.message.split('`').nth(1)?.to_string();
    let head = program.function_at(&finding.path, finding.span)?;
    let mut chain_fns = vec![(file, head)];
    for w in &finding.witness {
        let wf = program.file(&w.path)?;
        let fid = program.function_at(&w.path, w.span)?;
        chain_fns.push((wf, fid));
    }
    if chain_fns.len() < 4 || chain_fns.iter().any(|&(_, f)| !program.frontier.closed[f]) {
        return None;
    }
    let mut hops = Vec::with_capacity(chain_fns.len());
    for (hf, fid) in &chain_fns {
        let func = program.function(*fid);
        let p_idx = func.params.iter().position(|p| p.name.as_deref() == Some(param_name.as_str()))?;
        hops.push(arch::DrillHop { cx: file_cx(program, *hf)?, fn_span: func.span, param_index: p_idx, param_name: param_name.clone() });
    }
    let callers = &program.demand.callers[head];
    if callers.is_empty() {
        return None;
    }
    let mut caller_cxs = Vec::with_capacity(callers.len());
    for &(caller_id, call_idx) in callers {
        let (cf, _) = program.calls.functions[caller_id];
        let cspan = program.function(caller_id).calls[call_idx].span;
        caller_cxs.push((file_cx(program, cf)?, cspan));
    }
    let caller_refs: Vec<(&FileRewriteCx<'_>, Span)> = caller_cxs.iter().map(|(c, s)| (c, *s)).collect();
    let cand = arch::bundle_prop_drilling(&hops, &caller_refs)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_n03_module_state(program: &Program, intent: &IntentMap, file: FileId, finding: &Finding, aim: usize) -> Option<Move> {
    let helper = intent.conventions.global_object_helper.as_ref()?;
    let (helper_name, spec) = intent.convention_import(program, file, helper)?;
    let fcx = file_cx(program, file)?;
    let cand = arch::migrate_module_state_to_global_object(&fcx, finding.span, &helper_name, &spec)?;
    semantic_move(program, MoveKind::CleanArchitecture, vec![aim], cand)
}

fn fix_n01_edge_import(program: &Program, file: FileId, import_span: Span, aims: Vec<usize>) -> Option<Move> {
    let fcx = file_cx(program, file)?;
    let cand = arch::rewrite_edge_node_import(&fcx, import_span)?;
    semantic_move(program, MoveKind::CleanArchitecture, aims, cand)
}
