//! Native TypeScript 7.1 virtual consumer batcher and exported signature extractor
//! for `--study consumers`. Only owned Rust data crosses out of `src/front/`.

use super::super::local::LineIndex;
use super::{Owner, SnapshotFs, aliases, typecheck};
use crate::model::{ExportSource, FileId, FileKind, Program, RepoPath};
use crate::workspace::{self, Package};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BindingPattern, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameter, FormalParameters, Function, ModuleExportName,
    Statement, TSLiteral, TSSignature, TSTemplateLiteralType, TSTupleElement, TSType, TSTypeName, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::collections::OrderedMap;
use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
use tsrs_vfs::{FS, bundled};

const MAX_SAMPLES_PER_PARAM: usize = 16;
const MAX_TYPE_DEPTH: usize = 6;
const MAX_REEXPORT_HOPS: usize = 8;

/// Owned diagnostic emitted by the native TypeScript 7.1 checker on a virtual consumer file.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ConsumerDiagnostic {
    pub code: u32,
    pub message: String,
    pub line: u32,
    pub column: u32,
}

/// Result of compiling bidirectional assignability (`base -> head` and `head -> base`) for one export.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssignabilityCheck {
    pub base_to_head: bool,
    pub head_to_base: bool,
    /// False when imports or ambient prerequisites failed to resolve, preventing a reliable verdict.
    pub valid: bool,
}

impl AssignabilityCheck {
    pub fn mutually_assignable(self) -> Option<bool> {
        self.valid.then_some(self.base_to_head && self.head_to_base)
    }
}

/// Extracted metadata for one parameter position of a signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamInfo {
    pub optional: bool,
    pub rest: bool,
    pub sample_literals: Vec<String>,
    pub tuple_elements: Vec<Vec<String>>,
}

/// One public call/value signature in exact source order, excluding implementation bodies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignatureInfo {
    /// Canonical whitespace-normalized public signature text for base/head diffing.
    pub text: String,
    /// Human-readable declaration excerpt (exact source line(s) without body).
    pub display: String,
    pub line: u32,
    pub column: u32,
    pub is_overload: bool,
    pub params: Vec<ParamInfo>,
    pub return_type: Option<String>,
    pub return_literals: Vec<String>,
}

/// An exported callable/value API reachable from `entry_path` under `export_name`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedApi {
    pub decl_path: RepoPath,
    pub decl_name: String,
    pub entry_path: RepoPath,
    pub export_name: String,
    pub package_specifier: Option<String>,
    pub signatures: Vec<SignatureInfo>,
    pub is_callable: bool,
    pub line: u32,
    pub column: u32,
    pub decl_excerpt: String,
}

/// Returns true when a diagnostic code represents an unresolved import, missing declaration,
/// syntax error, or compiler environment error that must never count as a consumer regression.
pub fn is_import_or_env_error(code: u32) -> bool {
    code < 2000
        || matches!(code, 2304 | 2305 | 2306 | 2307 | 2318 | 2503 | 2580 | 2584 | 2613 | 2614 | 2724 | 2792 | 2834 | 2835 | 5000..=7999)
}

/// Returns true when a diagnostic code represents a genuine semantic type error on a consumer.
pub fn is_semantic_type_error(code: u32) -> bool {
    !is_import_or_env_error(code) && (matches!(code, 2000..=2999 | 18046..=18049))
}

/// Mounts `program`'s snapshot files plus `virtual_files` into a strict native TS 7.1 compiler
/// and returns owned diagnostics per virtual file path.
pub fn check_virtual_consumers(
    program: &Program,
    virtual_files: &[(String, String)],
) -> Result<BTreeMap<String, Vec<ConsumerDiagnostic>>, String> {
    check_virtual_consumers_with_paths(program, virtual_files, &[])
}

/// Same as `check_virtual_consumers`, additionally mapping bare package specifiers in `extra_paths`
/// (`(specifier, relative_target_path)`) via compiler `paths`.
pub fn check_virtual_consumers_with_paths(
    program: &Program,
    virtual_files: &[(String, String)],
    extra_paths: &[(String, String)],
) -> Result<BTreeMap<String, Vec<ConsumerDiagnostic>>, String> {
    if virtual_files.is_empty() {
        return Ok(BTreeMap::new());
    }
    let root = typecheck::root(program);
    let mut files: BTreeMap<String, Arc<str>> = (*typecheck::sources(program)).clone();
    let mut normalized_virtuals = Vec::with_capacity(virtual_files.len());
    for (rel, content) in virtual_files {
        let clean = rel.trim_start_matches('/').to_owned();
        files.insert(clean.clone(), Arc::from(content.as_str()));
        normalized_virtuals.push((rel.clone(), format!("{root}/{clean}")));
    }

    let all_ids: Vec<FileId> = (0..program.files.len()).collect();
    let mut paths = aliases(program, &root, &all_ids);
    for (spec, target) in extra_paths {
        let abs = format!("{root}/{}", target.trim_start_matches('/'));
        paths.insert(spec.clone(), Some(vec![abs]));
    }

    let ambient_decls: Vec<String> =
        program.files.iter().filter(|f| f.kind == FileKind::Declaration).map(|f| format!("{root}/{}", f.path)).collect();

    run_checker_program(root, files, paths, normalized_virtuals, ambient_decls)
}

/// Checks bidirectional assignability (`base -> head` and `head -> base`) for a batch of exports
/// in one native TS 7.1 program by mounting `base` under `__base__/` and `head` under `__head__/`.
/// Each entry in `checks` is `(id, import_rel_path, export_name)`.
pub fn check_bidirectional_assignability(
    base: &Program,
    head: &Program,
    checks: &[(String, String, String)],
) -> Result<BTreeMap<String, AssignabilityCheck>, String> {
    if checks.is_empty() {
        return Ok(BTreeMap::new());
    }
    let root = "/__slopzero_assign".to_string();
    let mut files = BTreeMap::<String, Arc<str>>::new();
    for (rel, text) in typecheck::sources(base).iter() {
        files.insert(format!("__base__/{rel}"), Arc::clone(text));
    }
    for (rel, text) in typecheck::sources(head).iter() {
        files.insert(format!("__head__/{rel}"), Arc::clone(text));
    }

    let mut paths: OrderedMap<String, Option<Vec<String>>> = OrderedMap::default();
    let head_ids: Vec<FileId> = (0..head.files.len()).collect();
    for (spec, targets) in aliases(head, &format!("{root}/__head__"), &head_ids) {
        paths.insert(spec, targets);
    }

    let mut virtuals = Vec::with_capacity(checks.len());
    for (idx, (id, import_rel, export_name)) in checks.iter().enumerate() {
        let import_base = format_import_line(export_name, "_base", &format!("./__base__/{import_rel}"));
        let import_head = format_import_line(export_name, "_head", &format!("./__head__/{import_rel}"));
        let code = format!(
            "{import_base}\n\
             {import_head}\n\
             declare const _b: typeof _base;\n\
             declare const _h: typeof _head;\n\
             const _b2h: typeof _head = _b;\n\
             const _h2b: typeof _base = _h;\n\
             void _b2h; void _h2b;\n"
        );
        let rel = format!("__slopzero_assign_{idx}.ts");
        files.insert(rel.clone(), Arc::from(code));
        virtuals.push((id.clone(), format!("{root}/{rel}")));
    }

    let raw = run_checker_program(root, files, paths, virtuals, Vec::new())?;
    let mut out = BTreeMap::new();
    for (id, diags) in raw {
        let invalid = diags.iter().any(|d| is_import_or_env_error(d.code) || d.line <= 4);
        if invalid {
            out.insert(id, AssignabilityCheck { base_to_head: false, head_to_base: false, valid: false });
        } else {
            let base_to_head = !diags.iter().any(|d| d.line == 5);
            let head_to_base = !diags.iter().any(|d| d.line == 6);
            out.insert(id, AssignabilityCheck { base_to_head, head_to_base, valid: true });
        }
    }
    Ok(out)
}

fn format_import_line(export_name: &str, local_alias: &str, specifier: &str) -> String {
    if export_name == "default" {
        format!("import {local_alias} from \"{specifier}\";")
    } else {
        format!("import {{ {export_name} as {local_alias} }} from \"{specifier}\";")
    }
}

fn run_checker_program(
    root: String,
    files: BTreeMap<String, Arc<str>>,
    paths: OrderedMap<String, Option<Vec<String>>>,
    virtuals: Vec<(String, String)>,
    ambient_decls: Vec<String>,
) -> Result<BTreeMap<String, Vec<ConsumerDiagnostic>>, String> {
    typecheck::on_checker_thread(move || -> Result<BTreeMap<String, Vec<ConsumerDiagnostic>>, String> {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let snapshot_fs = Arc::new(SnapshotFs::new(root.clone(), Arc::new(files), None, None));
        let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(snapshot_fs));
        let options = CompilerOptions {
            allow_js: Tristate::True,
            strict: Tristate::True,
            module: ModuleKind::ES_NEXT,
            module_resolution: ModuleResolutionKind::BUNDLER,
            target: ScriptTarget::ES_NEXT,
            jsx: JsxEmit::REACT_JSX,
            allow_importing_ts_extensions: Tristate::True,
            es_module_interop: Tristate::True,
            resolve_json_module: Tristate::True,
            skip_lib_check: Tristate::True,
            skip_default_lib_check: Tristate::True,
            no_emit: Tristate::True,
            paths: (!paths.is_empty()).then(|| Arc::new(paths)),
            ..Default::default()
        };
        let mut roots: Vec<String> = virtuals.iter().map(|(_, abs)| abs.clone()).collect();
        roots.extend(ambient_decls);
        let config = tsrs_tsoptions::new_parsed_command_line(
            P::new(options),
            roots,
            Vec::new(),
            tspath::ComparePathsOptions {
                current_directory: root.clone(),
                use_case_sensitive_file_names: fs.use_case_sensitive_file_names(),
            },
        );
        let host = tsrs_compiler::new_compiler_host(&root, Arc::clone(&fs), &bundled::default_lib_path(), None, None, None);
        let mut prog_opts = ProgramOptions::new(P::new(config), host);
        let loaders = Arc::new(tsrs_compiler::ProgramRegions::default());
        prog_opts.regions = Some(Arc::clone(&loaders));
        prog_opts.checker_regions = true;
        prog_opts.checker_diagnostic_regions = true;
        let tsrs = tsrs_compiler::new_program(&Context::default(), prog_opts).expect("a program without cancellation is always created");
        let owner = Owner { program: tsrs, _loaders: loaders };
        owner.program.bind_source_files();

        let mut loaded = Vec::with_capacity(virtuals.len());
        let mut results: BTreeMap<String, Vec<ConsumerDiagnostic>> = virtuals.iter().map(|(key, _)| (key.clone(), Vec::new())).collect();
        for (key, abs) in &virtuals {
            if let Some(sf) = owner.program.get_source_file(abs) {
                loaded.push((key.clone(), sf));
            }
        }
        let ctx = Context::default();
        let list: Vec<_> = loaded.iter().map(|&(_, sf)| sf).collect();
        let slots: Vec<Mutex<Vec<ConsumerDiagnostic>>> = loaded.iter().map(|_| Mutex::default()).collect();
        let pooled = owner.program.for_each_checker_group(&ctx, &list, |checker, idx, sf| {
            let line_index = LineIndex::new(sf.text());
            let mut diags = Vec::new();
            for d in owner
                .program
                .get_syntactic_diagnostics(&ctx, Some(sf))
                .into_iter()
                .chain(owner.program.get_semantic_diagnostics_with_checker(&ctx, checker, sf))
            {
                if d.file() != Some(sf) {
                    continue;
                }
                let Ok(code) = u32::try_from(d.code()) else { continue };
                let start = d.pos().unwrap_or(0);
                let end = d.end().unwrap_or(start);
                let span = line_index.span(start, end);
                diags.push(ConsumerDiagnostic { code, message: format_diagnostic_message(&d), line: span.line, column: span.column });
            }
            diags.sort();
            diags.dedup();
            *slots[idx].lock().unwrap_or_else(|e| e.into_inner()) = diags;
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        for ((key, _), slot) in loaded.into_iter().zip(slots) {
            results.insert(key, slot.into_inner().unwrap_or_else(|e| e.into_inner()));
        }
        drop(owner);
        Ok(results)
    })?
}

pub(super) fn format_diagnostic_message(d: &P<tsrs_ast::Diagnostic>) -> String {
    let mut msg = d.message_text().to_owned();
    if let Some(first) = d.message_chain().first() {
        let detail = first.message_text();
        if !detail.is_empty() && !msg.contains(detail) {
            msg.push(' ');
            msg.push_str(detail);
        }
    }
    msg
}

/// Converts a snapshot source path into a clean relative import specifier (relative to repo root).
pub fn relative_import_specifier(path: &RepoPath) -> String {
    let s = path.as_str();
    if let Some(stem) = s.strip_suffix(".d.ts") {
        return stem.to_owned();
    }
    if let Some(stem) = s.strip_suffix(".d.mts") {
        return format!("{stem}.mjs");
    }
    if let Some(stem) = s.strip_suffix(".d.cts") {
        return format!("{stem}.cjs");
    }
    s.to_owned()
}

/// Extracts all exported value/callable APIs (preserving exact overload order and excluding
/// implementation bodies) across `program`, resolving barrel re-exports and `package.json` entries.
pub fn extract_exported_apis(program: &Program) -> BTreeMap<(RepoPath, String), ExportedApi> {
    let mut local_by_file: BTreeMap<FileId, BTreeMap<String, LocalApi>> = BTreeMap::new();
    for (file_id, facts) in program.files.iter().enumerate() {
        if !facts.parsed || !matches!(facts.kind, FileKind::Source | FileKind::Declaration) {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let locals = extract_file_locals(&facts.path, text);
        if !locals.is_empty() {
            local_by_file.insert(file_id, locals);
        }
    }

    let pkg_specifiers = package_export_specifiers(program);
    let mut out = BTreeMap::new();

    for (file_id, facts) in program.files.iter().enumerate() {
        if !facts.parsed || !matches!(facts.kind, FileKind::Source | FileKind::Declaration) {
            continue;
        }
        let pkg_spec = pkg_specifiers.get(&facts.path).cloned();

        // Direct exports and named re-exports.
        for export in &facts.exports {
            if export.type_only {
                continue;
            }
            if let Some((decl_file, local)) = resolve_export_local(program, &local_by_file, file_id, export) {
                let api = build_exported_api(&program.files[decl_file].path, &facts.path, &export.name, pkg_spec.clone(), local);
                out.insert((facts.path.clone(), export.name.clone()), api);
            }
        }

        // Star re-exports (`export * from './...'`), never shadowing explicit exports on `file_id`.
        if !facts.stars.is_empty() {
            let mut visited = BTreeSet::new();
            visited.insert(file_id);
            let mut queue: Vec<(FileId, usize)> =
                facts.stars.iter().filter_map(|&imp| program.imports.target(file_id, imp).map(|target| (target, 1))).collect();
            while let Some((target_id, depth)) = queue.pop() {
                if depth > MAX_REEXPORT_HOPS || !visited.insert(target_id) {
                    continue;
                }
                let target_facts = &program.files[target_id];
                for export in &target_facts.exports {
                    if export.type_only || export.name == "default" {
                        continue;
                    }
                    let key = (facts.path.clone(), export.name.clone());
                    if out.contains_key(&key) {
                        continue;
                    }
                    if let Some((decl_file, local)) = resolve_export_local(program, &local_by_file, target_id, export) {
                        let api = build_exported_api(&program.files[decl_file].path, &facts.path, &export.name, pkg_spec.clone(), local);
                        out.insert(key, api);
                    }
                }
                for &star_imp in &target_facts.stars {
                    if let Some(next) = program.imports.target(target_id, star_imp) {
                        queue.push((next, depth + 1));
                    }
                }
            }
        }
    }

    out
}

fn resolve_export_local<'a>(
    program: &Program,
    local_by_file: &'a BTreeMap<FileId, BTreeMap<String, LocalApi>>,
    file_id: FileId,
    export: &crate::model::Export,
) -> Option<(FileId, &'a LocalApi)> {
    match &export.source {
        ExportSource::Local { .. } => local_by_file.get(&file_id).and_then(|map| map.get(&export.name)).map(|api| (file_id, api)),
        ExportSource::Reexport { import, name } => {
            let (decl_file, decl_name) = resolve_reexport_origin(program, file_id, *import, name)?;
            local_by_file.get(&decl_file).and_then(|map| map.get(&decl_name)).map(|api| (decl_file, api))
        }
        ExportSource::Namespace { .. } => None,
    }
}

/// Traces a re-export through named and star hops to a unique declaring `(file, export_name)`,
/// coalescing multiple overload declarations of the same function in one file.
fn resolve_reexport_origin(program: &Program, start_file: FileId, import: usize, name: &str) -> Option<(FileId, String)> {
    let first = program.imports.target(start_file, import)?;
    let mut pending = vec![(first, name.to_owned(), 0usize)];
    let mut visited = BTreeSet::new();
    let mut found: BTreeSet<(FileId, String)> = BTreeSet::new();
    while let Some((file, cur_name, depth)) = pending.pop() {
        if depth > MAX_REEXPORT_HOPS || !visited.insert((file, cur_name.clone())) {
            continue;
        }
        let facts = &program.files[file];
        let mut explicit = false;
        for export in facts.exports.iter().filter(|e| !e.type_only && e.name == cur_name) {
            explicit = true;
            match &export.source {
                ExportSource::Local { .. } => {
                    found.insert((file, export.name.clone()));
                }
                ExportSource::Reexport { import: next_imp, name: next_name } => {
                    if let Some(next_file) = program.imports.target(file, *next_imp) {
                        pending.push((next_file, next_name.clone(), depth + 1));
                    }
                }
                ExportSource::Namespace { .. } => {}
            }
        }
        if !explicit && cur_name != "default" {
            for &star_imp in &facts.stars {
                if let Some(next_file) = program.imports.target(file, star_imp) {
                    pending.push((next_file, cur_name.clone(), depth + 1));
                }
            }
        }
    }
    (found.len() == 1).then(|| found.into_iter().next().unwrap())
}

fn build_exported_api(
    decl_path: &RepoPath,
    entry_path: &RepoPath,
    export_name: &str,
    package_specifier: Option<String>,
    local: &LocalApi,
) -> ExportedApi {
    let decl_excerpt = local.signatures.iter().map(|s| s.display.as_str()).collect::<Vec<_>>().join("\n");
    ExportedApi {
        decl_path: decl_path.clone(),
        decl_name: local.local_name.clone(),
        entry_path: entry_path.clone(),
        export_name: export_name.to_owned(),
        package_specifier,
        signatures: local.signatures.clone(),
        is_callable: local.is_callable,
        line: local.line,
        column: local.column,
        decl_excerpt,
    }
}

/// Maps source paths referenced by workspace `package.json` `exports` / `main` / `module` / `types`
/// to their bare package specifier (e.g. `"vite-plugin-ssr/abort"`).
fn package_export_specifiers(program: &Program) -> BTreeMap<RepoPath, String> {
    let mut map = BTreeMap::new();
    let existing: BTreeSet<&str> = program.files.iter().map(|f| f.path.as_str()).collect();
    for pkg in &program.workspace.packages {
        let Some(pkg_name) = pkg.name.as_deref().filter(|n| !n.is_empty()) else { continue };
        let exports = &pkg.manifest["exports"];
        if let Some(obj) = exports.as_object() {
            let mut has_subpath_keys = false;
            for (subpath, val) in obj {
                if !subpath.starts_with('.') {
                    continue;
                }
                has_subpath_keys = true;
                if subpath.contains('*') {
                    continue;
                }
                let spec = if subpath == "." { pkg_name.to_owned() } else { format!("{pkg_name}/{}", subpath.trim_start_matches("./")) };
                if let Some(found) = resolve_manifest_target(pkg, val, &existing) {
                    map.entry(found).or_insert(spec);
                }
            }
            if !has_subpath_keys && let Some(found) = resolve_manifest_target(pkg, exports, &existing) {
                map.entry(found).or_insert_with(|| pkg_name.to_owned());
            }
        } else if exports.is_string() {
            if let Some(found) = resolve_manifest_target(pkg, exports, &existing) {
                map.entry(found).or_insert_with(|| pkg_name.to_owned());
            }
        } else {
            for field in ["types", "typings", "module", "main"] {
                if let Some(target) = pkg.manifest[field].as_str()
                    && let Some(found) = resolve_target_string(pkg, target, &existing)
                {
                    map.entry(found).or_insert_with(|| pkg_name.to_owned());
                    break;
                }
            }
        }
    }
    map
}

fn resolve_manifest_target(pkg: &Package, value: &serde_json::Value, existing: &BTreeSet<&str>) -> Option<RepoPath> {
    match value {
        serde_json::Value::String(s) => resolve_target_string(pkg, s, existing),
        serde_json::Value::Array(arr) => arr.iter().find_map(|v| resolve_manifest_target(pkg, v, existing)),
        serde_json::Value::Object(obj) => {
            for key in ["types", "import", "default", "module", "require"] {
                if let Some(v) = obj.get(key)
                    && let Some(found) = resolve_manifest_target(pkg, v, existing)
                {
                    return Some(found);
                }
            }
            obj.values().find_map(|v| resolve_manifest_target(pkg, v, existing))
        }
        _ => None,
    }
}

fn resolve_target_string(pkg: &Package, target: &str, existing: &BTreeSet<&str>) -> Option<RepoPath> {
    const BUILT_EXTS: &[&str] = &[".d.ts", ".d.mts", ".d.cts", ".mjs", ".cjs", ".js", ".jsx"];
    const SRC_EXTS: &[&str] = &[".ts", ".tsx", ".mts", ".cts", ".d.ts", ".js", ".jsx"];
    let joined = workspace::join(&pkg.dir, target)?;
    if existing.contains(joined.as_str()) {
        return Some(RepoPath::new(joined));
    }
    let stem = BUILT_EXTS.iter().find_map(|e| joined.strip_suffix(e)).unwrap_or(&joined);
    let mut stems = vec![stem.to_owned()];
    let rel_in_pkg = if pkg.dir.is_empty() { stem } else { stem.strip_prefix(&pkg.dir).and_then(|s| s.strip_prefix('/')).unwrap_or(stem) };
    for prefix in ["dist/esm/", "dist/cjs/", "dist/es/", "dist/types/", "dist/", "lib/esm/", "lib/cjs/", "lib/", "build/"] {
        if let Some(rest) = rel_in_pkg.strip_prefix(prefix) {
            for replacement in ["", "src/"] {
                let candidate =
                    if pkg.dir.is_empty() { format!("{replacement}{rest}") } else { format!("{}/{replacement}{rest}", pkg.dir) };
                stems.push(candidate);
            }
        }
    }
    for s in stems {
        for ext in SRC_EXTS {
            let direct = format!("{s}{ext}");
            if existing.contains(direct.as_str()) {
                return Some(RepoPath::new(direct));
            }
            let index = format!("{s}/index{ext}");
            if existing.contains(index.as_str()) {
                return Some(RepoPath::new(index));
            }
        }
    }
    None
}

#[derive(Clone)]
struct LocalApi {
    local_name: String,
    signatures: Vec<SignatureInfo>,
    is_callable: bool,
    line: u32,
    column: u32,
}

#[derive(Default)]
struct FunctionBucket {
    overloads: Vec<SignatureInfo>,
    implementation: Option<SignatureInfo>,
}

fn extract_file_locals(path: &RepoPath, text: &str) -> BTreeMap<String, LocalApi> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return BTreeMap::new();
    }
    let lines = LineIndex::new(text);
    let body = &parsed.program.body;

    // Collect local type aliases so parameter types referencing `type StatusCode = 401 | ...` expand.
    let mut type_aliases: HashMap<&str, &TSType<'_>> = HashMap::new();
    for stmt in body {
        match stmt {
            Statement::TSTypeAliasDeclaration(alias) => {
                type_aliases.insert(alias.id.name.as_str(), &alias.type_annotation);
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::TSTypeAliasDeclaration(alias) = &exp.declaration {
                    type_aliases.insert(alias.id.name.as_str(), &alias.type_annotation);
                }
            }
            _ => {}
        }
    }

    let mut fn_buckets: BTreeMap<String, FunctionBucket> = BTreeMap::new();
    let mut value_decls: BTreeMap<String, LocalApi> = BTreeMap::new();
    let mut exported_names: BTreeMap<String, String> = BTreeMap::new();
    let mut default_bucket = FunctionBucket::default();
    let mut default_local_name = "default".to_string();

    for stmt in body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    record_function(&mut fn_buckets, id.name.as_str(), f, text, &lines, &type_aliases);
                }
            }
            Statement::VariableDeclaration(var) => {
                for decl in &var.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &decl.id
                        && let Some(api) = extract_var_declarator(id.name.as_str(), decl, text, &lines, &type_aliases)
                    {
                        value_decls.insert(id.name.to_string(), api);
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.to_string();
                        record_function(&mut fn_buckets, &name, f, text, &lines, &type_aliases);
                        exported_names.insert(name.clone(), name);
                    }
                }
                Declaration::VariableDeclaration(var) => {
                    for d in &var.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(api) = extract_var_declarator(id.name.as_str(), d, text, &lines, &type_aliases)
                        {
                            let name = id.name.to_string();
                            value_decls.insert(name.clone(), api);
                            exported_names.insert(name.clone(), name);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(exp) => {
                if exp.export_kind.is_value() {
                    for spec in &exp.specifiers {
                        if !spec.export_kind.is_value() {
                            continue;
                        }
                        if let ModuleExportName::IdentifierReference(local) = &spec.local {
                            let exported = match &spec.exported {
                                ModuleExportName::IdentifierName(id) => id.name.to_string(),
                                ModuleExportName::IdentifierReference(id) => id.name.to_string(),
                                ModuleExportName::StringLiteral(s) => match s.value.as_str() {
                                    Some(val) => val.to_owned(),
                                    None => continue,
                                },
                            };
                            exported_names.insert(exported, local.name.to_string());
                        }
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        default_local_name = id.name.to_string();
                    }
                    if let Some(sig) = extract_function_sig(f, text, &lines, &type_aliases) {
                        if sig.is_overload {
                            default_bucket.overloads.push(sig);
                        } else {
                            default_bucket.implementation = Some(sig);
                        }
                    }
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    exported_names.insert("default".to_string(), id.name.to_string());
                }
                _ => {}
            },
            _ => {}
        }
    }

    // Materialize local functions: if overloads exist, ONLY overload signatures enter the public API.
    let mut locals: BTreeMap<String, LocalApi> = value_decls;
    for (name, bucket) in fn_buckets {
        let signatures = if !bucket.overloads.is_empty() {
            bucket.overloads
        } else if let Some(imp) = bucket.implementation {
            vec![imp]
        } else {
            continue;
        };
        let (line, column) = (signatures[0].line, signatures[0].column);
        locals.insert(name.clone(), LocalApi { local_name: name, signatures, is_callable: true, line, column });
    }

    // Build map keyed by exported name in this file.
    let mut out = BTreeMap::new();
    for (export_name, local_name) in exported_names {
        if let Some(api) = locals.get(&local_name) {
            out.insert(export_name, api.clone());
        }
    }
    let default_sigs = if !default_bucket.overloads.is_empty() {
        default_bucket.overloads
    } else if let Some(imp) = default_bucket.implementation {
        vec![imp]
    } else {
        Vec::new()
    };
    if !default_sigs.is_empty() {
        let (line, column) = (default_sigs[0].line, default_sigs[0].column);
        out.entry("default".to_string()).or_insert(LocalApi {
            local_name: default_local_name,
            signatures: default_sigs,
            is_callable: true,
            line,
            column,
        });
    }
    out
}

fn record_function(
    buckets: &mut BTreeMap<String, FunctionBucket>,
    name: &str,
    func: &Function<'_>,
    text: &str,
    lines: &LineIndex<'_>,
    aliases: &HashMap<&str, &TSType<'_>>,
) {
    let Some(sig) = extract_function_sig(func, text, lines, aliases) else { return };
    let bucket = buckets.entry(name.to_owned()).or_default();
    if sig.is_overload {
        bucket.overloads.push(sig);
    } else {
        bucket.implementation = Some(sig);
    }
}

fn extract_function_sig(
    func: &Function<'_>,
    text: &str,
    lines: &LineIndex<'_>,
    aliases: &HashMap<&str, &TSType<'_>>,
) -> Option<SignatureInfo> {
    let start = func.span.start as usize;
    let end = match &func.body {
        Some(body) => body.span.start as usize,
        None => func.span.end as usize,
    };
    let raw = text.get(start..end)?.trim().trim_end_matches(';').trim();
    if raw.is_empty() {
        return None;
    }
    let span = lines.span(func.span.start, end as u32);
    let params = extract_params(&func.params, aliases);
    let (return_type, return_literals) = extract_return_type(func.return_type.as_deref(), text, aliases);
    Some(SignatureInfo {
        text: normalize_ws(raw),
        display: raw.to_owned(),
        line: span.line,
        column: span.column,
        is_overload: func.body.is_none(),
        params,
        return_type,
        return_literals,
    })
}

fn extract_var_declarator(
    name: &str,
    decl: &oxc_ast::ast::VariableDeclarator<'_>,
    text: &str,
    lines: &LineIndex<'_>,
    aliases: &HashMap<&str, &TSType<'_>>,
) -> Option<LocalApi> {
    let span = lines.span(decl.span.start, decl.span.end);
    // 1. Explicit type annotation on variable binding (e.g. `export const render: { ... } = ...`).
    if let Some(ann) = &decl.type_annotation {
        let ty = &ann.type_annotation;
        match ty {
            TSType::TSTypeLiteral(lit) => {
                let mut call_sigs = Vec::new();
                for member in &lit.members {
                    if let TSSignature::TSCallSignatureDeclaration(call) = member {
                        let raw = slice_span(text, call.span)?;
                        let s_span = lines.span(call.span.start, call.span.end);
                        let params = extract_params(&call.params, aliases);
                        let (return_type, return_literals) = extract_return_type(call.return_type.as_deref(), text, aliases);
                        call_sigs.push(SignatureInfo {
                            text: normalize_ws(raw),
                            display: format!("{name}{raw}"),
                            line: s_span.line,
                            column: s_span.column,
                            is_overload: true,
                            params,
                            return_type,
                            return_literals,
                        });
                    }
                }
                if !call_sigs.is_empty() {
                    return Some(LocalApi {
                        local_name: name.to_owned(),
                        line: call_sigs[0].line,
                        column: call_sigs[0].column,
                        signatures: call_sigs,
                        is_callable: true,
                    });
                }
            }
            TSType::TSFunctionType(ft) => {
                let raw = slice_span(text, ft.span)?;
                let params = extract_params(&ft.params, aliases);
                let (return_type, return_literals) = extract_return_type(Some(&ft.return_type), text, aliases);
                let display = format!("const {name}: {raw}");
                return Some(LocalApi {
                    local_name: name.to_owned(),
                    line: span.line,
                    column: span.column,
                    signatures: vec![SignatureInfo {
                        text: normalize_ws(&display),
                        display,
                        line: span.line,
                        column: span.column,
                        is_overload: false,
                        params,
                        return_type,
                        return_literals,
                    }],
                    is_callable: true,
                });
            }
            _ => {}
        }
        let raw = slice_span(text, ty.span())?;
        let display = format!("const {name}: {raw}");
        let mut samples = Vec::new();
        collect_type_samples(ty, aliases, 0, &mut HashSet::new(), &mut samples);
        return Some(LocalApi {
            local_name: name.to_owned(),
            line: span.line,
            column: span.column,
            signatures: vec![SignatureInfo {
                text: normalize_ws(&display),
                display,
                line: span.line,
                column: span.column,
                is_overload: false,
                params: Vec::new(),
                return_type: Some(raw.to_owned()),
                return_literals: samples,
            }],
            is_callable: false,
        });
    }

    // 2. Arrow function or function expression initializer without explicit variable annotation.
    match decl.init.as_ref()? {
        Expression::ArrowFunctionExpression(arrow) => {
            let start = arrow.span.start as usize;
            let end = arrow.body.span().start as usize;
            let header = text.get(start..end)?.trim().trim_end_matches("=>").trim();
            if header.is_empty() {
                return None;
            }
            let display = format!("const {name} = {header} => ...");
            let params = extract_params(&arrow.params, aliases);
            let (return_type, return_literals) = extract_return_type(arrow.return_type.as_deref(), text, aliases);
            Some(LocalApi {
                local_name: name.to_owned(),
                line: span.line,
                column: span.column,
                signatures: vec![SignatureInfo {
                    text: normalize_ws(&display),
                    display,
                    line: span.line,
                    column: span.column,
                    is_overload: false,
                    params,
                    return_type,
                    return_literals,
                }],
                is_callable: true,
            })
        }
        Expression::FunctionExpression(f) => {
            let sig = extract_function_sig(f, text, lines, aliases)?;
            Some(LocalApi { local_name: name.to_owned(), line: sig.line, column: sig.column, signatures: vec![sig], is_callable: true })
        }
        _ => None,
    }
}

fn extract_params(params: &FormalParameters<'_>, aliases: &HashMap<&str, &TSType<'_>>) -> Vec<ParamInfo> {
    let mut out = Vec::new();
    for item in &params.items {
        out.push(extract_formal_param(item, aliases));
    }
    if let Some(rest) = &params.rest {
        let mut samples = Vec::new();
        let mut tuple_elements = Vec::new();
        if let Some(ann) = &rest.type_annotation {
            extract_param_type_samples(&ann.type_annotation, aliases, &mut samples, &mut tuple_elements);
        }
        out.push(ParamInfo { optional: true, rest: true, sample_literals: samples, tuple_elements });
    }
    out
}

fn extract_formal_param(param: &FormalParameter<'_>, aliases: &HashMap<&str, &TSType<'_>>) -> ParamInfo {
    let optional = param.optional || param.initializer.is_some();
    let mut samples = Vec::new();
    let mut tuple_elements = Vec::new();
    if let Some(ann) = &param.type_annotation {
        extract_param_type_samples(&ann.type_annotation, aliases, &mut samples, &mut tuple_elements);
    }
    ParamInfo { optional, rest: false, sample_literals: samples, tuple_elements }
}

fn extract_return_type(
    ret: Option<&oxc_ast::ast::TSTypeAnnotation<'_>>,
    text: &str,
    aliases: &HashMap<&str, &TSType<'_>>,
) -> (Option<String>, Vec<String>) {
    let Some(ann) = ret else { return (None, Vec::new()) };
    let ty_text = slice_span(text, ann.type_annotation.span()).map(str::to_owned);
    let mut samples = Vec::new();
    collect_type_samples(&ann.type_annotation, aliases, 0, &mut HashSet::new(), &mut samples);
    (ty_text, samples)
}

fn extract_param_type_samples(
    ty: &TSType<'_>,
    aliases: &HashMap<&str, &TSType<'_>>,
    samples: &mut Vec<String>,
    tuple_elements: &mut Vec<Vec<String>>,
) {
    let mut visited = HashSet::new();
    if let TSType::TSTupleType(tuple) = unwrap_parens(ty) {
        for elem in &tuple.element_types {
            let mut elem_samples = Vec::new();
            if let Some(elem_ty) = tuple_element_type(elem) {
                collect_type_samples(elem_ty, aliases, 0, &mut visited, &mut elem_samples);
            }
            tuple_elements.push(elem_samples);
        }
    }
    collect_type_samples(ty, aliases, 0, &mut visited, samples);
}

fn unwrap_parens<'a>(mut ty: &'a TSType<'a>) -> &'a TSType<'a> {
    while let TSType::TSParenthesizedType(p) = ty {
        ty = &p.type_annotation;
    }
    ty
}

fn tuple_element_type<'a>(elem: &'a TSTupleElement<'a>) -> Option<&'a TSType<'a>> {
    match elem {
        TSTupleElement::TSOptionalType(o) => Some(&o.type_annotation),
        TSTupleElement::TSRestType(r) => Some(&r.type_annotation),
        TSTupleElement::TSNamedTupleMember(m) => tuple_element_type(&m.element_type),
        _ => elem.as_ts_type(),
    }
}

fn push_unique(out: &mut Vec<String>, val: String) {
    if out.len() < MAX_SAMPLES_PER_PARAM && !out.contains(&val) {
        out.push(val);
    }
}

fn collect_type_samples<'a>(
    ty: &'a TSType<'a>,
    aliases: &HashMap<&str, &'a TSType<'a>>,
    depth: usize,
    visited: &mut HashSet<String>,
    out: &mut Vec<String>,
) {
    if depth > MAX_TYPE_DEPTH || out.len() >= MAX_SAMPLES_PER_PARAM {
        return;
    }
    match ty {
        TSType::TSParenthesizedType(p) => collect_type_samples(&p.type_annotation, aliases, depth + 1, visited, out),
        TSType::TSUnionType(u) => {
            for member in &u.types {
                collect_type_samples(member, aliases, depth + 1, visited, out);
            }
        }
        TSType::TSLiteralType(lit) => match &lit.literal {
            TSLiteral::NumericLiteral(n) => {
                let raw = n.raw.as_ref().map_or_else(|| n.value.to_string(), |r| r.to_string());
                push_unique(out, raw);
            }
            TSLiteral::StringLiteral(s) => {
                if let Some(val) = s.value.as_str()
                    && let Ok(quoted) = serde_json::to_string(val)
                {
                    push_unique(out, quoted);
                }
            }
            TSLiteral::BooleanLiteral(b) => push_unique(out, if b.value { "true".into() } else { "false".into() }),
            TSLiteral::BigIntLiteral(bi) => push_unique(out, bi.value.to_string()),
            TSLiteral::UnaryExpression(u) => {
                if matches!(u.operator, UnaryOperator::UnaryNegation)
                    && let Expression::NumericLiteral(n) = &u.argument
                {
                    let raw = n.raw.as_ref().map_or_else(|| n.value.to_string(), |r| r.to_string());
                    push_unique(out, format!("-{raw}"));
                }
            }
            TSLiteral::TemplateLiteral(tpl) => {
                if let Some(first) = tpl.quasis.first()
                    && let Some(val) = first.value.cooked.as_ref().and_then(|c| c.as_str())
                    && let Ok(quoted) = serde_json::to_string(val)
                {
                    push_unique(out, quoted);
                }
            }
        },
        TSType::TSTemplateLiteralType(tpl) => {
            for sample in template_literal_samples(tpl, aliases, depth + 1, visited) {
                if let Ok(quoted) = serde_json::to_string(&sample) {
                    push_unique(out, quoted);
                }
            }
        }
        TSType::TSStringKeyword(_) => {
            push_unique(out, "\"/\"".into());
            push_unique(out, "\"/a\"".into());
        }
        TSType::TSNumberKeyword(_) => {
            push_unique(out, "0".into());
            push_unique(out, "1".into());
        }
        TSType::TSBooleanKeyword(_) => {
            push_unique(out, "true".into());
            push_unique(out, "false".into());
        }
        TSType::TSNullKeyword(_) => push_unique(out, "null".into()),
        TSType::TSUndefinedKeyword(_) => push_unique(out, "undefined".into()),
        TSType::TSTupleType(tuple) => {
            let mut elems = Vec::new();
            for elem in &tuple.element_types {
                let Some(elem_ty) = tuple_element_type(elem) else { return };
                let mut sub = Vec::new();
                collect_type_samples(elem_ty, aliases, depth + 1, visited, &mut sub);
                let Some(first) = sub.into_iter().next() else { return };
                elems.push(first);
            }
            push_unique(out, format!("[{}]", elems.join(", ")));
        }
        TSType::TSTypeReference(tr) => {
            if let TSTypeName::IdentifierReference(id) = &tr.type_name {
                let name = id.name.as_str();
                if let Some(&target) = aliases.get(name)
                    && visited.insert(name.to_owned())
                {
                    collect_type_samples(target, aliases, depth + 1, visited, out);
                    visited.remove(name);
                }
            }
        }
        _ => {}
    }
}

fn template_literal_samples<'a>(
    tpl: &'a TSTemplateLiteralType<'a>,
    aliases: &HashMap<&str, &'a TSType<'a>>,
    depth: usize,
    visited: &mut HashSet<String>,
) -> Vec<String> {
    let mut parts_a = String::new();
    let mut parts_b = String::new();
    let mut saw_string = false;
    for (idx, quasi) in tpl.quasis.iter().enumerate() {
        let q = quasi.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or(quasi.value.raw.as_str());
        parts_a.push_str(q);
        parts_b.push_str(q);
        if let Some(ty) = tpl.types.get(idx) {
            match unwrap_parens(ty) {
                TSType::TSStringKeyword(_) => {
                    saw_string = true;
                    parts_b.push('a');
                }
                TSType::TSNumberKeyword(_) => {
                    parts_a.push('0');
                    parts_b.push('1');
                }
                TSType::TSBooleanKeyword(_) => {
                    parts_a.push_str("true");
                    parts_b.push_str("false");
                }
                other => {
                    let mut sub = Vec::new();
                    collect_type_samples(other, aliases, depth + 1, visited, &mut sub);
                    let unquoted = sub.first().map(|s| s.trim_matches('"')).unwrap_or("a");
                    parts_a.push_str(unquoted);
                    parts_b.push_str(unquoted);
                }
            }
        }
    }
    let mut out = vec![parts_a];
    if saw_string && parts_b != out[0] {
        out.push(parts_b);
    }
    out
}

fn slice_span(text: &str, span: oxc_span::Span) -> Option<&str> {
    text.get(span.start as usize..span.end as usize).map(str::trim)
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn analyze_texts(texts: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(texts);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    #[test]
    fn check_virtual_consumers_detects_vike_overload_break_and_guards_bad_imports() {
        let base_prog = analyze_texts(&[(
            "src/abort.ts",
            "export type AbortRender = Error\n\
             export function render(url: string): AbortRender\n\
             export function render(statusCode: 401 | 403 | 404 | 429 | 500 | 503): AbortRender\n\
             export function render(arg: string | number): AbortRender { return new Error(String(arg)) }\n",
        )]);
        let head_prog = analyze_texts(&[(
            "src/abort.ts",
            "export type AbortRender = Error\n\
             export function render(statusCode: 401 | 403 | 404 | 429 | 500 | 503): AbortRender\n\
             export function render(url: string): AbortRender\n\
             export function render(arg: string | number): AbortRender { return new Error(String(arg)) }\n",
        )]);

        let consumers = vec![
            (
                "__c_ok.ts".to_string(),
                "import { render } from \"./src/abort.ts\"\nconst _p0: Parameters<typeof render>[0] = 404\n".to_string(),
            ),
            ("__c_bad_import.ts".to_string(), "import { nope } from \"./does-not-exist\"\nconst _x = nope\n".to_string()),
        ];

        let base_diags = check_virtual_consumers(&base_prog, &consumers).unwrap();
        let head_diags = check_virtual_consumers(&head_prog, &consumers).unwrap();

        assert!(base_diags["__c_ok.ts"].is_empty(), "base should pass: {:?}", base_diags["__c_ok.ts"]);
        assert!(head_diags["__c_ok.ts"].iter().any(|d| d.code == 2322), "head should fail with TS2322: {:?}", head_diags["__c_ok.ts"]);
        assert!(
            head_diags["__c_bad_import.ts"].iter().any(|d| d.code == 2307 && is_import_or_env_error(d.code)),
            "bad import should yield TS2307 guarded as import/env error: {:?}",
            head_diags["__c_bad_import.ts"]
        );
        assert!(!is_semantic_type_error(2307));
    }
}
