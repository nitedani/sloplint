use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::front::library::{Disk, Edge as DiskEdge, Runtime};
use crate::model::{
    CalleeRef, ExportSource, FileFacts, FileId, FileKind, FunctionId, Import, ImportKind, Op, Program, RefTarget, Resolution, Slot, Uses,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};

pub static RULE: Rule = Rule {
    id: "eager-heavy-dependency-cut",
    summary: "A production entry statically imports a heavy package (>= 150 KB of JS/TS source) whose bindings are only used inside deferred functions, reporting the exact minimum cut of static imports needed to detach it",
    help: "convert every static import in the minimum cut to a dynamic `import()` inside the deferred function that uses it",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const KB: u64 = 1024;
const MIN_HEAVY_BYTES: u64 = 150 * KB;
const MAX_CUT: usize = 5;
const MAX_WALK_FILES: usize = 200;
const MAX_WALK_BYTES: u64 = 5 * 1024 * KB;
const MAX_WALK_DEPTH: usize = 8;
const MAX_SUBPATH_FILES: usize = 64;
const INF: u32 = 1_000_000;

#[derive(Clone, Debug)]
struct ImportEdge {
    file: FileId,
    import_idx: usize,
    specifier: String,
    span: Span,
    anchor: String,
    movable: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum TargetKey {
    External(PathBuf),
    Local(FileId),
}

struct HeavyTarget {
    key: TargetKey,
    label: String,
    bytes: u64,
    incoming: Vec<ImportEdge>,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    if program.files.is_empty() {
        return;
    }

    let prod_files: Vec<bool> = (0..program.files.len()).map(|f| is_production_file(program, f)).collect();
    let startup_fns = startup_executed_functions(program, &prod_files);

    // Collect eager static load edges per file: internal file->file edges and external edges.
    let mut internal_edges: Vec<Vec<(FileId, ImportEdge)>> = vec![Vec::new(); program.files.len()];
    let mut external_edges: Vec<Vec<(String, ImportEdge)>> = vec![Vec::new(); program.files.len()];

    for (file, facts) in program.files.iter().enumerate() {
        if !matches!(facts.kind, FileKind::Source | FileKind::Generated) || is_excluded_path(facts.path.as_str()) {
            continue;
        }
        let allow_movable = prod_files[file];
        let used_at_load = imports_used_at_load(program, file, &startup_fns);
        for (import_idx, import) in facts.imports.iter().enumerate() {
            let Some(movable_edge) = classify_eager_import(facts, import_idx, import, &used_at_load) else {
                continue;
            };
            let movable = allow_movable && movable_edge;
            let edge = ImportEdge {
                file,
                import_idx,
                specifier: import.specifier.clone(),
                span: import.span,
                anchor: import.anchor.clone(),
                movable,
            };
            match &program.resolutions[file][import_idx] {
                Resolution::File(_) => {
                    if let Some(to) = program.imports.target(file, import_idx)
                        && matches!(program.files[to].kind, FileKind::Source | FileKind::Generated)
                        && !is_excluded_path(program.files[to].path.as_str())
                    {
                        internal_edges[file].push((to, edge));
                    }
                }
                Resolution::External(pkg)
                    if !import.specifier.starts_with("node:") && !pkg.starts_with("node:") && !is_core_ui_runtime_package(pkg) =>
                {
                    external_edges[file].push((pkg.clone(), edge));
                }
                Resolution::Builtin | Resolution::Asset | Resolution::Unresolved | Resolution::External(_) => {}
            }
        }
    }

    let prod_roots = production_roots(program, &prod_files, &internal_edges);
    if prod_roots.is_empty() {
        return;
    }

    let reachable = reachable_from_roots(program.files.len(), &prod_roots, &internal_edges);
    let mut targets = collect_heavy_targets(program, &prod_roots, &reachable, &internal_edges, &external_edges);
    targets.sort_by(|a, b| a.key.cmp(&b.key));

    for target in targets {
        let Some(mut cut) = solve_target_min_cut(program.files.len(), &prod_roots, &reachable, &internal_edges, &target) else {
            continue;
        };
        if cut.is_empty() || cut.len() > MAX_CUT {
            continue;
        }
        cut.sort_by(|a, b| {
            program.files[a.file]
                .path
                .cmp(&program.files[b.file].path)
                .then_with(|| a.span.start.cmp(&b.span.start))
                .then_with(|| a.import_idx.cmp(&b.import_idx))
        });

        let kb = (target.bytes + KB / 2) / KB;
        let primary = &cut[0];
        let n = cut.len();
        let message = if n == 1 {
            format!(
                "startup eagerly imports `{}` (~{kb} KB of JS/TS source) whose bindings are only used in deferred functions; convert 1 static import to dynamic `import()`",
                target.label
            )
        } else {
            format!(
                "startup eagerly imports `{}` (~{kb} KB of JS/TS source) through {n} static paths; converting 1 of {n} static imports saves 0 KB; convert all {n} cut edges to dynamic `import()`",
                target.label
            )
        };
        let subject = format!("eager-heavy-dependency-cut:{}", target.label);
        let mut finding = Finding::new(&RULE, &program.files[primary.file].path, primary.span, &primary.anchor, &subject, message);
        finding.measure = u32::try_from(kb).unwrap_or(u32::MAX);
        finding.witness = cut
            .iter()
            .enumerate()
            .map(|(i, edge)| Witness {
                path: program.files[edge.file].path.clone(),
                span: edge.span,
                note: format!("cut edge {}/{n}: static import `{}` (bindings used only in deferred functions)", i + 1, edge.specifier),
            })
            .collect();
        out.push(finding);
    }
}

fn is_production_file(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    if facts.kind != FileKind::Source || program.workspace.is_bin(&facts.path) {
        return false;
    }
    if program.snapshot.text(&facts.path).is_some_and(|t| t.starts_with("#!")) {
        return false;
    }
    !is_excluded_path(facts.path.as_str())
}

fn is_core_ui_runtime_package(pkg: &str) -> bool {
    matches!(pkg, "react" | "react-dom" | "vue" | "@vue/server-renderer" | "solid-js" | "svelte" | "preact")
}

fn is_excluded_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    for seg in lower.split('/') {
        if matches!(
            seg,
            "test"
                | "tests"
                | "__tests__"
                | "__mocks__"
                | "spec"
                | "specs"
                | "fixture"
                | "fixtures"
                | "example"
                | "examples"
                | "script"
                | "scripts"
                | "bench"
                | "benches"
                | "benchmarks"
                | "bin"
                | "e2e"
                | "sandbox"
                | "demo"
                | "demos"
        ) || seg.starts_with("e2e-")
            || seg.starts_with("e2e_")
        {
            return true;
        }
    }
    let name = lower.rsplit_once('/').map_or(lower.as_str(), |(_, n)| n);
    [".test.", ".spec.", ".bench.", ".fixture.", ".example.", ".stories.", ".story.", ".config."].iter().any(|infix| name.contains(infix))
}

/// Production entrypoints: declared `program.roots` per package, falling back to in-degree-0
/// production files only for packages (or package-less repos) that declare no production root.
fn production_roots(program: &Program, prod_files: &[bool], internal_edges: &[Vec<(FileId, ImportEdge)>]) -> BTreeSet<FileId> {
    let mut by_pkg: BTreeMap<Option<&str>, Vec<FileId>> = BTreeMap::new();
    for (file, &is_prod) in prod_files.iter().enumerate() {
        if is_prod {
            let pkg = program.workspace.package_of(&program.files[file].path).map(|p| p.dir.as_str());
            by_pkg.entry(pkg).or_default().push(file);
        }
    }
    let mut in_degree = vec![0usize; program.files.len()];
    for (from, edges) in internal_edges.iter().enumerate() {
        if !prod_files[from] {
            continue;
        }
        for &(to, _) in edges {
            if to != from {
                in_degree[to] += 1;
            }
        }
    }
    let mut roots = BTreeSet::new();
    for files in by_pkg.values() {
        let declared: Vec<FileId> = files.iter().copied().filter(|f| program.roots.contains(f)).collect();
        if !declared.is_empty() {
            roots.extend(declared);
        } else {
            let entries: Vec<FileId> = files.iter().copied().filter(|&f| in_degree[f] == 0).collect();
            roots.extend(entries);
        }
    }
    roots
}

/// Every function invoked synchronously at module load (locally or via direct cross-file call
/// in a module initializer) and its transitive callees.
fn startup_executed_functions(program: &Program, prod_files: &[bool]) -> BTreeSet<FunctionId> {
    let mut executed = BTreeSet::new();
    let mut queue = VecDeque::new();
    let linker = program.linker();

    let mut decl_to_fn: BTreeMap<(FileId, usize), FunctionId> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        let base_fn = program.functions_of(file).start;
        for decl in &facts.decls {
            if let Some(local_fn) = decl.function {
                for &export_idx in &decl.exports {
                    decl_to_fn.insert((file, export_idx), base_fn + local_fn);
                }
            }
        }
    }

    for (file, facts) in program.files.iter().enumerate() {
        if !prod_files[file] {
            continue;
        }
        let base_fn = program.functions_of(file).start;
        for (local_fn, &calls) in facts.references.module_calls.iter().enumerate() {
            if calls > 0 {
                let id = base_fn + local_fn;
                if executed.insert(id) {
                    queue.push_back(id);
                }
            }
        }
        // Direct cross-file calls executed inside the module's top-level initializer body.
        if let Some(init) = &facts.initializer {
            let mut import_locals: BTreeMap<u32, (usize, &str)> = BTreeMap::new();
            for op in &init.ops {
                match op {
                    Op::LoadOuter { to, slot: Slot::Import { import, name } } => {
                        if let Some(atom) = facts.atoms.get(*name as usize) {
                            import_locals.insert(*to, (*import, atom.as_str()));
                        }
                    }
                    Op::Copy { to, from } => {
                        if let Some(&binding) = import_locals.get(from) {
                            import_locals.insert(*to, binding);
                        }
                    }
                    Op::Call { callee: CalleeRef::Value(v), .. } => {
                        if let Some(&(import, name)) = import_locals.get(v)
                            && let Some((target_file, export_idx)) = linker.origin(file, import, name)
                            && let Some(&fn_id) = decl_to_fn.get(&(target_file, export_idx))
                            && executed.insert(fn_id)
                        {
                            queue.push_back(fn_id);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    while let Some(fn_id) = queue.pop_front() {
        for callee in program.calls.targets[fn_id].iter().flatten() {
            if executed.insert(*callee) {
                queue.push_back(*callee);
            }
        }
        for &inner in &program.calls.inner[fn_id] {
            if executed.insert(inner) {
                queue.push_back(inner);
            }
        }
    }
    executed
}

/// Import indices of `file` whose bindings are evaluated during module load (either directly at
/// top level, via synchronous re-export, or inside a function invoked at module load).
fn imports_used_at_load(program: &Program, file: FileId, startup_fns: &BTreeSet<FunctionId>) -> BTreeSet<usize> {
    let facts = &program.files[file];
    let base_fn = program.functions_of(file).start;
    let mut used = BTreeSet::new();

    for decl in &facts.decls {
        let decl_runs_at_load = decl.function.is_some_and(|local_fn| startup_fns.contains(&(base_fn + local_fn)));
        for r in &decl.refs {
            if let RefTarget::Import { import, .. } = &r.target
                && r.value
                && (r.at_load || decl_runs_at_load)
            {
                used.insert(*import);
            }
        }
    }
    for &star_import in &facts.stars {
        used.insert(star_import);
    }
    for export in &facts.exports {
        if export.type_only {
            continue;
        }
        match export.source {
            ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => {
                used.insert(import);
            }
            ExportSource::Local { .. } => {}
        }
    }
    used
}

/// Returns `None` if `import` does not eagerly load its target at module startup.
/// Returns `Some(true)` if it is a movable static value import (deferred use only),
/// or `Some(false)` if it is an eager, unmovable load edge (side-effect, re-export,
/// top-level `require()`, or binding used at module load).
fn classify_eager_import(facts: &FileFacts, index: usize, import: &Import, used_at_load: &BTreeSet<usize>) -> Option<bool> {
    if import.type_only {
        return None;
    }
    match import.kind {
        ImportKind::Dynamic | ImportKind::Mock => None,
        ImportKind::Require => {
            // `require()` written inside a function body is already lazy.
            let inside_fn = facts.functions.iter().any(|f| f.span.contains(import.span));
            if inside_fn && !used_at_load.contains(&index) { None } else { Some(false) }
        }
        ImportKind::ReExport => {
            let reexports_value = facts.stars.contains(&index)
                || facts.exports.iter().any(|e| {
                    !e.type_only
                        && matches!(e.source, ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } if import == index)
                });
            reexports_value.then_some(false)
        }
        ImportKind::Static => match &import.uses {
            // Bare side-effect import (`import 'pkg'`): eager and unmovable.
            Uses::Nothing => Some(false),
            Uses::All { type_only: true } => None,
            Uses::All { type_only: false } => Some(!used_at_load.contains(&index)),
            Uses::Names(names) => {
                if !names.iter().any(|n| n.value) {
                    return None;
                }
                Some(!used_at_load.contains(&index))
            }
        },
    }
}

fn reachable_from_roots(n: usize, roots: &BTreeSet<FileId>, internal_edges: &[Vec<(FileId, ImportEdge)>]) -> Vec<bool> {
    let mut seen = vec![false; n];
    let mut queue = VecDeque::new();
    for &r in roots {
        if !seen[r] {
            seen[r] = true;
            queue.push_back(r);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &(to, _) in &internal_edges[u] {
            if !seen[to] {
                seen[to] = true;
                queue.push_back(to);
            }
        }
    }
    seen
}

fn collect_heavy_targets(
    program: &Program,
    prod_roots: &BTreeSet<FileId>,
    reachable: &[bool],
    internal_edges: &[Vec<(FileId, ImportEdge)>],
    external_edges: &[Vec<(String, ImportEdge)>],
) -> Vec<HeavyTarget> {
    let mut targets = Vec::new();

    // 1. In-repo heavy modules (>= 150 KB of source) reachable from production roots.
    let mut local_incoming: BTreeMap<FileId, Vec<ImportEdge>> = BTreeMap::new();
    for (from, edges) in internal_edges.iter().enumerate() {
        if !reachable[from] {
            continue;
        }
        for (to, edge) in edges {
            if prod_roots.contains(to) {
                continue;
            }
            let bytes = program.snapshot.text(&program.files[*to].path).map_or(0, |s| s.len() as u64);
            if bytes >= MIN_HEAVY_BYTES {
                local_incoming.entry(*to).or_default().push(edge.clone());
            }
        }
    }
    for (to, incoming) in local_incoming {
        let bytes = program.snapshot.text(&program.files[to].path).map_or(0, |s| s.len() as u64);
        targets.push(HeavyTarget { key: TargetKey::Local(to), label: program.files[to].path.to_string(), bytes, incoming });
    }

    // 2. Installed external packages in `node_modules` (>= 150 KB of JS/TS source).
    if let Some(root) = program.snapshot.root.as_ref().filter(|_| program.snapshot.rev.is_none()) {
        collect_external_targets(program, root, reachable, external_edges, &mut targets);
    }

    targets
}

fn collect_external_targets(
    program: &Program,
    root: &Path,
    reachable: &[bool],
    external_edges: &[Vec<(String, ImportEdge)>],
    targets: &mut Vec<HeavyTarget>,
) {
    if !reachable.iter().enumerate().any(|(f, &r)| r && !external_edges[f].is_empty()) {
        return;
    }
    let mut disk = Disk::new(&program.snapshot);
    let mut size_cache: BTreeMap<(PathBuf, bool), u64> = BTreeMap::new();
    let mut ext_groups: BTreeMap<PathBuf, (String, u64, Vec<ImportEdge>)> = BTreeMap::new();

    for (file, edges) in external_edges.iter().enumerate() {
        if !reachable[file] || edges.is_empty() {
            continue;
        }
        let importer_path = root.join(program.files[file].path.as_str());
        let runtime = Runtime::of(program.files[file].path.as_str())[0];
        for (pkg, edge) in edges {
            let import = &program.files[file].imports[edge.import_idx];
            let Some(disk_edge) = DiskEdge::of(import) else { continue };
            let Some(entry) = disk.resolve(&importer_path, &import.specifier, runtime, disk_edge) else {
                continue;
            };
            let pkg_root = disk.manifests.get(&entry).and_then(|m| m.parent()).map(Path::to_path_buf);
            let bytes = if is_non_index_subpath(&edge.specifier, &entry) {
                *size_cache.entry((entry.clone(), true)).or_insert_with(|| measure_subpath_bytes(&entry, pkg_root.as_deref()))
            } else {
                let walk_root = entry.parent().unwrap_or(&entry).to_path_buf();
                let prefer_cjs = matches!(disk_edge, DiskEdge::Require) || entry.extension().and_then(|e| e.to_str()) == Some("cjs");
                *size_cache.entry((walk_root.clone(), prefer_cjs)).or_insert_with(|| measure_package_dir_bytes(&walk_root, prefer_cjs))
            };
            if bytes >= MIN_HEAVY_BYTES {
                let label = if has_subpath(&edge.specifier) { edge.specifier.clone() } else { pkg.clone() };
                let group = ext_groups.entry(entry).or_insert_with(|| (label, bytes, Vec::new()));
                if edge.specifier.len() < group.0.len() {
                    group.0 = edge.specifier.clone();
                }
                group.2.push(edge.clone());
            }
        }
    }

    for (entry, (label, bytes, incoming)) in ext_groups {
        targets.push(HeavyTarget { key: TargetKey::External(entry), label, bytes, incoming });
    }
}

fn has_subpath(specifier: &str) -> bool {
    if let Some(rest) = specifier.strip_prefix('@') { rest.split('/').count() > 2 } else { specifier.contains('/') }
}

fn is_non_index_subpath(specifier: &str, entry: &Path) -> bool {
    if !has_subpath(specifier) {
        return false;
    }
    let stem = entry.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    !matches!(stem, "index" | "main" | "mod")
}

/// Measure JS/TS source bytes inside a package build directory, deterministically and bounded.
/// Never recurses into nested `node_modules` or test/doc directories.
fn measure_package_dir_bytes(dir: &Path, prefer_cjs: bool) -> u64 {
    let mut total: u64 = 0;
    let mut files_seen: usize = 0;
    let mut queue = VecDeque::from([(dir.to_path_buf(), 0usize)]);

    while let Some((current, depth)) = queue.pop_front() {
        if files_seen >= MAX_WALK_FILES || total >= MAX_WALK_BYTES || depth > MAX_WALK_DEPTH {
            break;
        }
        let Ok(read_dir) = std::fs::read_dir(&current) else { continue };
        let mut entries: Vec<_> = read_dir.filter_map(Result::ok).collect();
        entries.sort_by_key(|e| e.file_name());

        let has_esm_and_cjs = entries.iter().any(|e| e.file_name() == "esm") && entries.iter().any(|e| e.file_name() == "cjs");

        for entry in entries {
            if files_seen >= MAX_WALK_FILES || total >= MAX_WALK_BYTES {
                break;
            }
            let Ok(ft) = entry.file_type() else { continue };
            if ft.is_symlink() {
                continue;
            }
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else { continue };
            let lower = name_str.to_ascii_lowercase();
            if ft.is_dir() {
                if matches!(
                    lower.as_str(),
                    "node_modules"
                        | ".git"
                        | "test"
                        | "tests"
                        | "__tests__"
                        | "__mocks__"
                        | "example"
                        | "examples"
                        | "docs"
                        | "doc"
                        | "scripts"
                        | "benchmark"
                        | "benchmarks"
                        | "fixtures"
                        | "types"
                        | "@types"
                        | "typings"
                ) {
                    continue;
                }
                if has_esm_and_cjs && ((prefer_cjs && lower == "esm") || (!prefer_cjs && lower == "cjs")) {
                    continue;
                }
                queue.push_back((entry.path(), depth + 1));
            } else if ft.is_file() && is_runtime_js_ts(&lower, prefer_cjs) {
                files_seen += 1;
                if let Ok(meta) = entry.metadata() {
                    total = total.saturating_add(meta.len());
                }
            }
        }
    }
    total
}

/// Measure a specific non-index subpath file plus any local relative JS/TS modules it imports
/// inside the same package root, so importing `big-pkg/tiny` never sums unrelated sibling files.
fn measure_subpath_bytes(entry: &Path, pkg_root: Option<&Path>) -> u64 {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut total: u64 = 0;

    if visited.insert(entry.to_path_buf()) {
        queue.push_back(entry.to_path_buf());
    }

    while let Some(path) = queue.pop_front() {
        if visited.len() > MAX_SUBPATH_FILES || total >= MAX_WALK_BYTES {
            break;
        }
        let Ok(meta) = std::fs::metadata(&path) else { continue };
        let len = meta.len();
        total = total.saturating_add(len);
        if total >= MIN_HEAVY_BYTES {
            // Once already above threshold, finish reading this file's size accurately without expanding huge bundles.
            continue;
        }
        if len > 512 * KB {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(&path) else { continue };
        let Some(parent) = path.parent() else { continue };
        for rel in scan_relative_specifiers(&text) {
            if let Some(target) = resolve_local_file(parent, &rel) {
                if let Some(root) = pkg_root
                    && !target.starts_with(root)
                {
                    continue;
                }
                if visited.len() < MAX_SUBPATH_FILES && visited.insert(target.clone()) {
                    queue.push_back(target);
                }
            }
        }
    }
    total
}

fn ends_with_keyword(prefix: &str, kw: &str) -> bool {
    let Some(before) = prefix.strip_suffix(kw) else { return false };
    !before.as_bytes().last().is_some_and(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
}

fn scan_relative_specifiers(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if !matches!(bytes[i], b'\'' | b'"') {
            i += 1;
            continue;
        }
        let quote = bytes[i];
        let start = i + 1;
        let mut end = start;
        while end < bytes.len() && bytes[end] != quote && bytes[end] != b'\n' {
            end += if bytes[end] == b'\\' { 2 } else { 1 };
        }
        if end < bytes.len() && bytes[end] == quote {
            if let Ok(lit) = std::str::from_utf8(&bytes[start..end])
                && (lit.starts_with("./") || lit.starts_with("../"))
            {
                let trimmed = text[..i].trim_end();
                let is_import_site = ends_with_keyword(trimmed, "from")
                    || ends_with_keyword(trimmed, "import")
                    || trimmed.strip_suffix('(').is_some_and(|p| ends_with_keyword(p.trim_end(), "require"));
                if is_import_site {
                    out.push(lit.to_string());
                }
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

fn resolve_local_file(parent: &Path, rel: &str) -> Option<PathBuf> {
    let base = parent.join(rel);
    if base.is_file() {
        return base.canonicalize().ok();
    }
    for ext in ["js", "mjs", "cjs", "ts", "mts", "cts", "jsx", "tsx"] {
        let with_ext = base.with_extension(ext);
        if with_ext.is_file() {
            return with_ext.canonicalize().ok();
        }
    }
    for index in ["index.js", "index.mjs", "index.cjs", "index.ts"] {
        let candidate = base.join(index);
        if candidate.is_file() {
            return candidate.canonicalize().ok();
        }
    }
    None
}

fn is_runtime_js_ts(lower_name: &str, prefer_cjs: bool) -> bool {
    if lower_name.ends_with(".d.ts")
        || lower_name.ends_with(".d.mts")
        || lower_name.ends_with(".d.cts")
        || lower_name.contains(".test.")
        || lower_name.contains(".spec.")
        || lower_name.contains(".min.js.map")
    {
        return false;
    }
    let Some((_, ext)) = lower_name.rsplit_once('.') else { return false };
    if prefer_cjs && matches!(ext, "mjs" | "mts") {
        return false;
    }
    if !prefer_cjs && matches!(ext, "cjs" | "cts") {
        return false;
    }
    matches!(ext, "js" | "mjs" | "cjs" | "jsx" | "ts" | "mts" | "cts" | "tsx")
}

/// Restricts the eager import graph to nodes on any path from `prod_roots` to `target`,
/// then runs Edmonds-Karp max-flow and recovers the sink-side minimum edge cut.
fn solve_target_min_cut(
    n_files: usize,
    prod_roots: &BTreeSet<FileId>,
    forward_reachable: &[bool],
    internal_edges: &[Vec<(FileId, ImportEdge)>],
    target: &HeavyTarget,
) -> Option<Vec<ImportEdge>> {
    // Backward BFS from the target's direct importers to keep only nodes that can reach `target`.
    let mut rev_adj: Vec<Vec<FileId>> = vec![Vec::new(); n_files];
    for (from, edges) in internal_edges.iter().enumerate() {
        if !forward_reachable[from] {
            continue;
        }
        for &(to, _) in edges {
            if forward_reachable[to] {
                rev_adj[to].push(from);
            }
        }
    }

    let excluded_local = match target.key {
        TargetKey::Local(f) => Some(f),
        TargetKey::External(_) => None,
    };

    let mut can_reach_target = vec![false; n_files];
    let mut queue = VecDeque::new();
    for edge in &target.incoming {
        if forward_reachable[edge.file] && Some(edge.file) != excluded_local && !can_reach_target[edge.file] {
            can_reach_target[edge.file] = true;
            queue.push_back(edge.file);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &prev in &rev_adj[u] {
            if Some(prev) != excluded_local && !can_reach_target[prev] {
                can_reach_target[prev] = true;
                queue.push_back(prev);
            }
        }
    }

    let mut file_to_node: Vec<Option<usize>> = vec![None; n_files];
    let mut active_files = Vec::new();
    for (f, &active) in can_reach_target.iter().enumerate() {
        if active {
            file_to_node[f] = Some(active_files.len());
            active_files.push(f);
        }
    }
    if active_files.is_empty() {
        return None;
    }

    let source = active_files.len();
    let sink = source + 1;
    let mut graph = FlowGraph::new(sink + 1);
    let mut edge_payloads: Vec<ImportEdge> = Vec::new();

    for &r in prod_roots {
        if let Some(node) = file_to_node[r] {
            graph.add_edge(source, node, INF, None);
        }
    }
    for &from in &active_files {
        let u = file_to_node[from].expect("active file has node id");
        for (to, edge) in &internal_edges[from] {
            if Some(*to) == excluded_local {
                continue;
            }
            if let Some(v) = file_to_node[*to] {
                let id = edge_payloads.len();
                edge_payloads.push(edge.clone());
                let cap = if edge.movable { 1 } else { INF };
                graph.add_edge(u, v, cap, Some(id));
            }
        }
    }
    for edge in &target.incoming {
        if let Some(u) = file_to_node[edge.file] {
            let id = edge_payloads.len();
            edge_payloads.push(edge.clone());
            let cap = if edge.movable { 1 } else { INF };
            graph.add_edge(u, sink, cap, Some(id));
        }
    }

    let cut_ids = graph.min_cut_sink_side(source, sink, MAX_CUT as u32)?;
    Some(cut_ids.into_iter().map(|id| edge_payloads[id].clone()).collect())
}

#[derive(Clone, Debug)]
struct ResidualEdge {
    to: usize,
    rev: usize,
    cap: u32,
    orig: Option<usize>,
}

struct FlowGraph {
    adj: Vec<Vec<ResidualEdge>>,
}

impl FlowGraph {
    fn new(nodes: usize) -> Self {
        Self { adj: vec![Vec::new(); nodes] }
    }

    fn add_edge(&mut self, from: usize, to: usize, cap: u32, orig: Option<usize>) {
        let rev_from = self.adj[to].len();
        let rev_to = self.adj[from].len();
        self.adj[from].push(ResidualEdge { to, rev: rev_from, cap, orig });
        self.adj[to].push(ResidualEdge { to: from, rev: rev_to, cap: 0, orig: None });
    }

    /// Edmonds-Karp max-flow with early abort once flow exceeds `max_cut`, followed by
    /// reverse residual BFS from `sink` to recover the unique sink-side minimum cut.
    fn min_cut_sink_side(&mut self, source: usize, sink: usize, max_cut: u32) -> Option<Vec<usize>> {
        let n = self.adj.len();
        let mut total_flow: u32 = 0;

        loop {
            let mut parent: Vec<Option<(usize, usize)>> = vec![None; n];
            let mut visited = vec![false; n];
            let mut queue = VecDeque::new();
            visited[source] = true;
            queue.push_back(source);

            while let Some(u) = queue.pop_front() {
                if u == sink {
                    break;
                }
                for (ei, e) in self.adj[u].iter().enumerate() {
                    if e.cap > 0 && !visited[e.to] {
                        visited[e.to] = true;
                        parent[e.to] = Some((u, ei));
                        queue.push_back(e.to);
                    }
                }
            }

            if !visited[sink] {
                break;
            }

            let mut bottleneck = u32::MAX;
            let mut cur = sink;
            while let Some((prev, ei)) = parent[cur] {
                bottleneck = bottleneck.min(self.adj[prev][ei].cap);
                cur = prev;
            }

            cur = sink;
            while let Some((prev, ei)) = parent[cur] {
                let rev = self.adj[prev][ei].rev;
                self.adj[prev][ei].cap -= bottleneck;
                self.adj[cur][rev].cap += bottleneck;
                cur = prev;
            }

            total_flow = total_flow.saturating_add(bottleneck);
            if total_flow > max_cut {
                return None;
            }
        }

        if total_flow == 0 {
            return None;
        }

        // Reverse BFS from `sink` over edges `(u -> v)` that still have positive residual capacity.
        let mut in_t_side = vec![false; n];
        let mut queue = VecDeque::new();
        in_t_side[sink] = true;
        queue.push_back(sink);
        while let Some(v) = queue.pop_front() {
            for rev_entry in &self.adj[v] {
                let u = rev_entry.to;
                if !in_t_side[u] && self.adj[u][rev_entry.rev].cap > 0 {
                    in_t_side[u] = true;
                    queue.push_back(u);
                }
            }
        }

        let mut cut = Vec::new();
        for (u, edges) in self.adj.iter().enumerate() {
            if in_t_side[u] {
                continue;
            }
            for e in edges {
                if let Some(orig) = e.orig
                    && in_t_side[e.to]
                {
                    debug_assert_eq!(e.cap, 0, "minimum cut edge must be saturated");
                    cut.push(orig);
                }
            }
        }
        debug_assert_eq!(cut.len(), total_flow as usize, "cut cardinality must equal max flow");
        Some(cut)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edmonds_karp_finds_single_edge_cut() {
        // S -> 0 (INF), 0 -> T (cap 1, edge 0)
        let mut g = FlowGraph::new(3);
        g.add_edge(1, 0, INF, None);
        g.add_edge(0, 2, 1, Some(0));
        assert_eq!(g.min_cut_sink_side(1, 2, 5), Some(vec![0]));
    }

    #[test]
    fn edmonds_karp_picks_sink_side_cut_on_diamond() {
        // S(3) -> index(0) (INF)
        // index(0) -> a(1) (cap 1, edge 10), index(0) -> b(2) (cap 1, edge 11)
        // a(1) -> T(4) (cap 1, edge 20), b(2) -> T(4) (cap 1, edge 21)
        let mut g = FlowGraph::new(5);
        g.add_edge(3, 0, INF, None);
        g.add_edge(0, 1, 1, Some(10));
        g.add_edge(0, 2, 1, Some(11));
        g.add_edge(1, 4, 1, Some(20));
        g.add_edge(2, 4, 1, Some(21));
        let mut cut = g.min_cut_sink_side(3, 4, 5).unwrap();
        cut.sort_unstable();
        assert_eq!(cut, vec![20, 21]);
    }

    #[test]
    fn edmonds_karp_picks_strictly_smaller_bottleneck_cut() {
        // S(4) -> index(0) (INF) -> feature(1) (cap 1, edge 1) -> {a(2), b(3)} -> T(5)
        let mut g = FlowGraph::new(6);
        g.add_edge(4, 0, INF, None);
        g.add_edge(0, 1, 1, Some(1));
        g.add_edge(1, 2, 1, Some(2));
        g.add_edge(1, 3, 1, Some(3));
        g.add_edge(2, 5, 1, Some(4));
        g.add_edge(3, 5, 1, Some(5));
        assert_eq!(g.min_cut_sink_side(4, 5, 5), Some(vec![1]));
    }

    #[test]
    fn edmonds_karp_returns_none_when_unmovable_path_exists() {
        // S(3) -> index(0) (INF)
        // index(0) -> a(1) (INF) -> T(4) (INF)
        // index(0) -> b(2) (INF) -> T(4) (cap 1)
        let mut g = FlowGraph::new(5);
        g.add_edge(3, 0, INF, None);
        g.add_edge(0, 1, INF, Some(1));
        g.add_edge(1, 4, INF, Some(2));
        g.add_edge(0, 2, INF, Some(3));
        g.add_edge(2, 4, 1, Some(4));
        assert_eq!(g.min_cut_sink_side(3, 4, 5), None);
    }

    #[test]
    fn edmonds_karp_returns_none_when_cut_exceeds_max() {
        // 6 parallel unit edges from 0 to T
        let mut g = FlowGraph::new(3);
        g.add_edge(1, 0, INF, None);
        for i in 0..6 {
            g.add_edge(0, 2, 1, Some(i));
        }
        assert_eq!(g.min_cut_sink_side(1, 2, 5), None);
    }
}
