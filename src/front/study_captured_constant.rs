//! Front-end Oxc AST extractor for `captured-generated-constant`: traces compiler/bundler
//! constant-value-to-JS-source emitters linked to expression-replacement sinks across ESM and
//! CommonJS modules. All Oxc inspection stays here; `src/study/captured_constant.rs` operates
//! exclusively on the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const MAX_EVAL_DEPTH: usize = 8;
const MAX_EVAL_STEPS: usize = 512;
const MAX_RESOLVE_DEPTH: usize = 8;
const MAX_LOCAL_TRACE_STEPS: usize = 16;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const SHADOWABLE_INTRINSICS: &[&str] = &["Number", "Object", "String", "RegExp", "Boolean", "undefined", "NaN", "Infinity"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/captured_constant.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CapturedConstantSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SinkKind {
    /// Dependency object storing expression + range, applied via `source.replace(range[0], range[1] - 1, dep.expr)`.
    DependencyRangeReplace,
    /// Direct 3-arg `source.replace(start, end, code)` or `source.overwrite(start, end, code)`.
    DirectRangeReplace,
    /// AST expression source splice (e.g., `path.replaceWithSourceString(code)` or `replaceWith(parseExpression(code))`).
    AstExpressionSplice,
    /// Explicit source-range string splice (`src.slice(0, start) + code + src.slice(end)`).
    SliceSplice,
}

impl SinkKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::DependencyRangeReplace => "dependency-range-replace",
            Self::DirectRangeReplace => "direct-range-replace",
            Self::AstExpressionSplice => "ast-expression-splice",
            Self::SliceSplice => "slice-splice",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedConstantCaseIr {
    pub path: String,
    pub source_digest: String,
    pub extra_digests: Vec<(String, String)>,
    pub fn_name: String,
    /// Emitted JS source expressions for `[undefined, NaN, +Infinity, -Infinity]`.
    pub emitted: Option<[String; 4]>,
    pub sink_kind: Option<SinkKind>,
    pub emitter_site: CapturedConstantSite,
    pub call_site: Option<CapturedConstantSite>,
    pub helper_site: Option<CapturedConstantSite>,
    pub sink_site: Option<CapturedConstantSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CapturedConstantProgramIr {
    pub cases: Vec<CapturedConstantCaseIr>,
}

// ---------------------------------------------------------------------------
// Internal Cross-File Indexing Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ImportTarget {
    File { target: FileId, exported_name: String },
    External,
}

#[derive(Debug, Clone)]
struct SinkInfo {
    expr_arg_index: usize,
    kind: SinkKind,
    site: CapturedConstantSite,
    inner_site: Option<CapturedConstantSite>,
    extra_digests: Vec<(String, String)>,
    blocked_reason: Option<String>,
}

#[derive(Debug, Clone)]
struct PendingCtorCall {
    class_ref: CalleeRef,
    arg_to_param: Vec<(usize, usize)>,
    helper_site: CapturedConstantSite,
    blocked_reason: Option<String>,
}

#[derive(Debug, Clone)]
struct PendingHelperCall {
    callee_ref: CalleeRef,
    arg_to_param: Vec<(usize, usize)>,
    helper_site: CapturedConstantSite,
    blocked_reason: Option<String>,
}

#[derive(Debug, Clone)]
enum CalleeRef {
    Ident(String),
    Member(String, String),
}

#[derive(Debug, Clone, Default)]
struct FileSummary {
    path: String,
    digest: String,
    imports: BTreeMap<String, ImportTarget>,
    ns_imports: BTreeMap<String, FileId>,
    exports_map: BTreeMap<String, String>,
    default_export: Option<String>,
    shadowed_intrinsics: Vec<String>,
    class_sinks: BTreeMap<String, SinkInfo>,
    helper_sinks: BTreeMap<String, SinkInfo>,
    pending_ctors: BTreeMap<String, Vec<PendingCtorCall>>,
    pending_helpers: BTreeMap<String, Vec<PendingHelperCall>>,
}

type DedupKey = (String, String, Option<[String; 4]>, Option<String>);

#[derive(Debug, Clone)]
struct RawEmitterCandidate {
    fid: FileId,
    fn_name: String,
    emitted: [String; 4],
    site: CapturedConstantSite,
    shadowed_intrinsic: Option<String>,
    has_eval: bool,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts all constant-value-to-JS-source emitters and expression-replacement sinks across `program`.
pub fn extract_program(program: &Program) -> CapturedConstantProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut prod_files: Vec<(FileId, &str, &str)> = Vec::new();
    let mut any_signal = false;

    for (idx, file) in program.files.iter().enumerate() {
        let fid: FileId = idx;
        path_to_id.insert(file.path.as_str(), fid);
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if has_program_signal(text) {
            any_signal = true;
        }
        prod_files.push((fid, file.path.as_str(), text));
    }

    if !any_signal {
        return CapturedConstantProgramIr::default();
    }

    let mut candidate_files: Vec<(FileId, &str, &str)> = Vec::new();
    for &(fid, path, text) in &prod_files {
        if has_file_signal(text) {
            candidate_files.push((fid, path, text));
        }
    }

    if candidate_files.is_empty() {
        return CapturedConstantProgramIr::default();
    }

    // Pass 1: Index imports/requires, exports, shadowed intrinsics, class sinks, and helper sinks.
    let mut summaries: BTreeMap<FileId, FileSummary> = BTreeMap::new();
    for &(fid, path, text) in &candidate_files {
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let digest = digest_text(text);
        let summary = build_file_summary(program, fid, path, text, &lines, &digest, &parsed.program.body, &path_to_id);
        summaries.insert(fid, summary);
    }

    // Fixed-point propagation of class sinks -> helper sinks -> outer helper sinks across files.
    propagate_sinks(&mut summaries);

    // Pass 2: Link expression-replacement sink call sites to their emitter functions.
    let mut cases: Vec<CapturedConstantCaseIr> = Vec::new();
    let mut linked_emitters: BTreeSet<(FileId, String)> = BTreeSet::new();
    let mut seen_dedup: BTreeSet<DedupKey> = BTreeSet::new();

    for &(fid, path, text) in &candidate_files {
        let Some(summary) = summaries.get(&fid) else { continue };
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        extract_linked_cases(
            program,
            fid,
            path,
            text,
            &lines,
            summary,
            &parsed.program.body,
            &summaries,
            &mut linked_emitters,
            &mut seen_dedup,
            &mut cases,
        );
    }

    // Pass 3: Surface standalone primitive-to-JS-source emitters that lack an expression-replacement sink as `Unknown`.
    for &(fid, path, text) in &candidate_files {
        if !has_emitter_signal(text) {
            continue;
        }
        let Some(summary) = summaries.get(&fid) else { continue };
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let standalone = collect_standalone_emitters(program, fid, path, text, &lines, summary, &parsed.program.body, &summaries);
        for cand in standalone {
            if linked_emitters.contains(&(cand.fid, cand.fn_name.clone())) {
                continue;
            }
            let dedup_key = (path.to_string(), cand.fn_name.clone(), Some(cand.emitted.clone()), Some("no-sink".to_string()));
            if !seen_dedup.insert(dedup_key) {
                continue;
            }
            let mut reasons = vec!["constant emitter does not feed a verified expression-replacement sink".to_string()];
            if let Some(intr) = cand.shadowed_intrinsic {
                reasons.push(format!("intrinsic `{intr}` is shadowed in emitter module"));
            }
            if cand.has_eval {
                reasons.push("emitter uses dynamic eval or Function constructor".to_string());
            }
            cases.push(CapturedConstantCaseIr {
                path: path.to_string(),
                source_digest: summary.digest.clone(),
                extra_digests: Vec::new(),
                fn_name: cand.fn_name,
                emitted: Some(cand.emitted),
                sink_kind: None,
                emitter_site: cand.site,
                call_site: None,
                helper_site: None,
                sink_site: None,
                unknown_reasons: reasons,
            });
        }
    }

    cases.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.emitter_site.line.cmp(&b.emitter_site.line))
            .then_with(|| a.emitter_site.column.cmp(&b.emitter_site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    CapturedConstantProgramIr { cases }
}

fn has_program_signal(text: &str) -> bool {
    has_emitter_signal(text)
        || text.contains(".overwrite(")
        || text.contains("replaceWithSourceString")
        || has_three_arg_replace_signal(text)
}

fn has_three_arg_replace_signal(text: &str) -> bool {
    let mut start = 0;
    while let Some(rel) = text[start..].find(".replace(") {
        let after = start + rel + ".replace(".len();
        let mut depth = 1usize;
        let mut top_commas = 0usize;
        for b in text[after..].bytes().take(200) {
            match b {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                b',' if depth == 1 => {
                    top_commas += 1;
                    if top_commas >= 2 {
                        return true;
                    }
                }
                b';' if depth == 1 => break,
                _ => {}
            }
        }
        start = after;
    }
    false
}

fn has_emitter_signal(text: &str) -> bool {
    text.contains("\"undefined\"")
        || text.contains("'undefined'")
        || text.contains("void 0")
        || text.contains("void 1")
        || text.contains("void(")
        || text.contains("0/0")
        || text.contains("1/0")
        || text.contains("isFinite")
        || text.contains("isNaN")
        || text.contains("\"NaN\"")
        || text.contains("'NaN'")
        || text.contains("\"Infinity\"")
        || text.contains("'Infinity'")
        || (text.contains("undefined") && (text.contains("String(") || text.contains("${") || text.contains("toString")))
}

fn has_sink_signal(text: &str) -> bool {
    text.contains(".replace(")
        || text.contains(".overwrite(")
        || text.contains(".insert(")
        || text.contains("replaceWithSourceString")
        || text.contains("replaceWith(")
        || text.contains(".slice(")
        || text.contains("new ")
        || text.contains("eval(")
        || text.contains("new Function")
}

fn has_file_signal(text: &str) -> bool {
    has_emitter_signal(text) || has_sink_signal(text)
}

// ---------------------------------------------------------------------------
// Pass 1: File Summary, Import/Require Resolution, and Sink Detection
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn build_file_summary<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    body: &'a [Statement<'a>],
    path_to_id: &BTreeMap<&str, FileId>,
) -> FileSummary {
    let mut summary = FileSummary { path: path.to_string(), digest: digest.to_string(), ..Default::default() };

    // Map ESM import specifiers from `program.files[fid].imports` and `program.resolutions[fid]`.
    let mut spec_to_target: BTreeMap<&str, Option<FileId>> = BTreeMap::new();
    for (imp, res) in program.files[fid].imports.iter().zip(program.resolutions[fid].iter()) {
        if imp.type_only {
            continue;
        }
        let resolved = match res {
            Resolution::File(target_path) => path_to_id.get(target_path.as_str()).copied(),
            _ => None,
        };
        spec_to_target.insert(imp.specifier.as_str(), resolved);
    }

    // Pass 1a: Imports, requires, exports, shadowed intrinsics, and class constructor prop maps.
    let mut class_ctor_props: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    let mut class_spans: BTreeMap<String, Span> = BTreeMap::new();

    for stmt in body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let Some(spec) = imp.source.value.as_str() else { continue };
                let target_fid = resolve_specifier(path, spec, &spec_to_target, path_to_id);
                if let Some(specifiers) = &imp.specifiers {
                    for s in specifiers {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                let local = named.local.name.as_str().to_string();
                                record_shadowed_intrinsic(&local, &mut summary.shadowed_intrinsics);
                                let imported = named.imported.name().as_str().to_string();
                                let tgt = target_fid
                                    .map(|t| ImportTarget::File { target: t, exported_name: imported })
                                    .unwrap_or(ImportTarget::External);
                                summary.imports.insert(local, tgt);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                let local = def.local.name.as_str().to_string();
                                record_shadowed_intrinsic(&local, &mut summary.shadowed_intrinsics);
                                let tgt = target_fid
                                    .map(|t| ImportTarget::File { target: t, exported_name: "default".to_string() })
                                    .unwrap_or(ImportTarget::External);
                                summary.imports.insert(local, tgt);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                let local = ns.local.name.as_str().to_string();
                                record_shadowed_intrinsic(&local, &mut summary.shadowed_intrinsics);
                                if let Some(t) = target_fid {
                                    summary.ns_imports.insert(local, t);
                                }
                            }
                        }
                    }
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_imports_and_decls(path, vd, &spec_to_target, path_to_id, &mut summary, &mut class_ctor_props, &mut class_spans);
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    record_shadowed_intrinsic(id.name.as_str(), &mut summary.shadowed_intrinsics);
                }
            }
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id {
                    let name = id.name.as_str().to_string();
                    record_shadowed_intrinsic(&name, &mut summary.shadowed_intrinsics);
                    let props = extract_class_ctor_props(cls);
                    class_ctor_props.insert(name.clone(), props);
                    class_spans.insert(name, cls.span);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.as_str().to_string();
                        record_shadowed_intrinsic(&name, &mut summary.shadowed_intrinsics);
                        summary.exports_map.insert(name.clone(), name);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    collect_var_imports_and_decls(
                        path,
                        vd,
                        &spec_to_target,
                        path_to_id,
                        &mut summary,
                        &mut class_ctor_props,
                        &mut class_spans,
                    );
                    for d in &vd.declarations {
                        if let Some(name) = binding_ident_name(&d.id) {
                            summary.exports_map.insert(name.clone(), name);
                        }
                    }
                }
                Declaration::ClassDeclaration(cls) => {
                    if let Some(id) = &cls.id {
                        let name = id.name.as_str().to_string();
                        record_shadowed_intrinsic(&name, &mut summary.shadowed_intrinsics);
                        let props = extract_class_ctor_props(cls);
                        class_ctor_props.insert(name.clone(), props);
                        class_spans.insert(name.clone(), cls.span);
                        summary.exports_map.insert(name.clone(), name);
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    let local = spec.local.name().as_str().to_string();
                    let exported = spec.exported.name().as_str().to_string();
                    summary.exports_map.insert(exported, local);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let local = f.id.as_ref().map(|i| i.name.as_str().to_string()).unwrap_or_else(|| "default".to_string());
                    summary.default_export = Some(local.clone());
                    summary.exports_map.insert("default".to_string(), local);
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    let local = cls.id.as_ref().map(|i| i.name.as_str().to_string()).unwrap_or_else(|| "default".to_string());
                    let props = extract_class_ctor_props(cls);
                    class_ctor_props.insert(local.clone(), props);
                    class_spans.insert(local.clone(), cls.span);
                    summary.default_export = Some(local.clone());
                    summary.exports_map.insert("default".to_string(), local);
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    let local = id.name.as_str().to_string();
                    summary.default_export = Some(local.clone());
                    summary.exports_map.insert("default".to_string(), local);
                }
                _ => {
                    summary.default_export = Some("default".to_string());
                    summary.exports_map.insert("default".to_string(), "default".to_string());
                }
            },
            Statement::ExpressionStatement(es) => {
                collect_cjs_exports(es.expression.get_inner_expression(), &mut summary, &mut class_ctor_props, &mut class_spans);
            }
            _ => {}
        }
    }

    // Pass 1b: Inspect class methods, static template classes (`C.Template = class { ... }`), and module functions for range sinks.
    for stmt in body {
        match stmt {
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id {
                    let cname = id.name.as_str();
                    if let Some(props) = class_ctor_props.get(cname) {
                        inspect_class_for_sinks(path, text, lines, cname, cls, props, &mut summary);
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(cls) = &exp.declaration
                    && let Some(id) = &cls.id
                {
                    let cname = id.name.as_str();
                    if let Some(props) = class_ctor_props.get(cname) {
                        inspect_class_for_sinks(path, text, lines, cname, cls, props, &mut summary);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(cls) = &exp.declaration {
                    let cname = cls.id.as_ref().map(|i| i.name.as_str()).unwrap_or("default");
                    if let Some(props) = class_ctor_props.get(cname) {
                        inspect_class_for_sinks(path, text, lines, cname, cls, props, &mut summary);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                // Handle `ConstDependency.Template = class ... { apply(dep, source) { source.replace(..., dep.expression); } }`
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::StaticMemberExpression(mem) = &assign.left
                    && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                {
                    let owner = obj.name.as_str();
                    if let Some(props) = class_ctor_props.get(owner)
                        && let Expression::ClassExpression(tpl_cls) = unwrap_expr(&assign.right)
                    {
                        inspect_template_class_for_sinks(path, text, lines, owner, tpl_cls, props, &mut summary);
                    }
                }
            }
            _ => {}
        }
    }

    // Also inspect module-level functions & helpers for direct sinks and pending constructor/helper delegations.
    for stmt in body {
        inspect_stmt_for_helper_sinks(path, text, lines, stmt, &class_ctor_props, &mut summary);
    }

    summary
}

fn record_shadowed_intrinsic(name: &str, out: &mut Vec<String>) {
    if SHADOWABLE_INTRINSICS.contains(&name) && !out.iter().any(|existing| existing == name) {
        out.push(name.to_string());
    }
}

fn resolve_specifier(
    from_path: &str,
    spec: &str,
    spec_to_target: &BTreeMap<&str, Option<FileId>>,
    path_to_id: &BTreeMap<&str, FileId>,
) -> Option<FileId> {
    if let Some(Some(fid)) = spec_to_target.get(spec) {
        return Some(*fid);
    }
    if !spec.starts_with('.') {
        return None;
    }
    let dir = from_path.rsplit_once('/').map_or("", |(d, _)| d);
    let mut parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
    for seg in spec.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    let base = parts.join("/");
    if let Some(&fid) = path_to_id.get(base.as_str()) {
        return Some(fid);
    }
    for ext in [".js", ".ts", ".mjs", ".cjs", ".tsx", ".jsx", "/index.js", "/index.ts"] {
        let candidate = format!("{base}{ext}");
        if let Some(&fid) = path_to_id.get(candidate.as_str()) {
            return Some(fid);
        }
    }
    // TypeScript ESM imports written with `.js` pointing to `.ts`
    if let Some(stem) = base.strip_suffix(".js") {
        for ext in [".ts", ".tsx"] {
            let candidate = format!("{stem}{ext}");
            if let Some(&fid) = path_to_id.get(candidate.as_str()) {
                return Some(fid);
            }
        }
    }
    None
}

fn extract_require_specifier<'a>(expr: &'a Expression<'a>) -> Option<(&'a str, Option<String>)> {
    let e = unwrap_expr(expr);
    if let Expression::CallExpression(call) = e
        && let Expression::Identifier(id) = unwrap_expr(&call.callee)
        && id.name.as_str() == "require"
        && call.arguments.len() == 1
        && let Some(Argument::StringLiteral(lit)) = call.arguments.first()
    {
        return Some((lit.value.as_str()?, None));
    }
    if let Expression::StaticMemberExpression(mem) = e
        && let Some((spec, None)) = extract_require_specifier(&mem.object)
    {
        return Some((spec, Some(mem.property.name.as_str().to_string())));
    }
    None
}

fn collect_var_imports_and_decls<'a>(
    path: &str,
    vd: &'a VariableDeclaration<'a>,
    spec_to_target: &BTreeMap<&str, Option<FileId>>,
    path_to_id: &BTreeMap<&str, FileId>,
    summary: &mut FileSummary,
    class_ctor_props: &mut BTreeMap<String, BTreeMap<String, usize>>,
    class_spans: &mut BTreeMap<String, Span>,
) {
    for decl in &vd.declarations {
        if let Some(name) = binding_ident_name(&decl.id) {
            record_shadowed_intrinsic(&name, &mut summary.shadowed_intrinsics);
        }
        let Some(init) = &decl.init else { continue };
        let init_u = unwrap_expr(init);
        // CommonJS `require(...)`
        if let Some((spec, prop)) = extract_require_specifier(init_u) {
            let target_fid = resolve_specifier(path, spec, spec_to_target, path_to_id);
            match &decl.id {
                BindingPattern::BindingIdentifier(id) => {
                    let local = id.name.as_str().to_string();
                    if let Some(prop_name) = prop {
                        let tgt = target_fid
                            .map(|t| ImportTarget::File { target: t, exported_name: prop_name })
                            .unwrap_or(ImportTarget::External);
                        summary.imports.insert(local, tgt);
                    } else if let Some(t) = target_fid {
                        summary.imports.insert(local.clone(), ImportTarget::File { target: t, exported_name: "default".to_string() });
                        summary.ns_imports.insert(local, t);
                    } else {
                        summary.imports.insert(local, ImportTarget::External);
                    }
                }
                BindingPattern::ObjectPattern(obj) => {
                    for p in &obj.properties {
                        if let Some(key_name) = prop_key_name(&p.key)
                            && let Some(local) = binding_ident_name(&p.value)
                        {
                            record_shadowed_intrinsic(&local, &mut summary.shadowed_intrinsics);
                            let tgt = target_fid
                                .map(|t| ImportTarget::File { target: t, exported_name: key_name })
                                .unwrap_or(ImportTarget::External);
                            summary.imports.insert(local, tgt);
                        }
                    }
                }
                _ => {}
            }
            continue;
        }
        // `const C = class { ... }`
        if let BindingPattern::BindingIdentifier(id) = &decl.id
            && let Expression::ClassExpression(cls) = init_u
        {
            let name = id.name.as_str().to_string();
            class_ctor_props.insert(name.clone(), extract_class_ctor_props(cls));
            class_spans.insert(name, cls.span);
        }
    }
}

fn collect_cjs_exports<'a>(
    expr: &'a Expression<'a>,
    summary: &mut FileSummary,
    class_ctor_props: &mut BTreeMap<String, BTreeMap<String, usize>>,
    class_spans: &mut BTreeMap<String, Span>,
) {
    let Expression::AssignmentExpression(assign) = unwrap_expr(expr) else { return };
    let AssignmentTarget::StaticMemberExpression(mem) = &assign.left else { return };
    let right = unwrap_expr(&assign.right);

    // `module.exports = ...`
    if let Expression::Identifier(obj) = unwrap_expr(&mem.object)
        && obj.name.as_str() == "module"
        && mem.property.name.as_str() == "exports"
    {
        match right {
            Expression::Identifier(id) => {
                let local = id.name.as_str().to_string();
                summary.default_export = Some(local.clone());
                summary.exports_map.insert("default".to_string(), local);
            }
            Expression::ObjectExpression(obj_expr) => {
                for prop in &obj_expr.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop
                        && let Some(key) = prop_key_name(&p.key)
                    {
                        if let Expression::Identifier(val_id) = unwrap_expr(&p.value) {
                            summary.exports_map.insert(key, val_id.name.as_str().to_string());
                        } else {
                            summary.exports_map.insert(key.clone(), key);
                        }
                    }
                }
            }
            Expression::ClassExpression(cls) => {
                let local = cls.id.as_ref().map(|i| i.name.as_str().to_string()).unwrap_or_else(|| "default".to_string());
                class_ctor_props.insert(local.clone(), extract_class_ctor_props(cls));
                class_spans.insert(local.clone(), cls.span);
                summary.default_export = Some(local.clone());
                summary.exports_map.insert("default".to_string(), local);
            }
            _ => {
                summary.default_export = Some("default".to_string());
                summary.exports_map.insert("default".to_string(), "default".to_string());
            }
        }
        return;
    }

    // `exports.foo = ...` or `module.exports.foo = ...`
    let is_exports_prop = match unwrap_expr(&mem.object) {
        Expression::Identifier(id) => id.name.as_str() == "exports",
        Expression::StaticMemberExpression(inner) => {
            matches!(unwrap_expr(&inner.object), Expression::Identifier(id) if id.name.as_str() == "module")
                && inner.property.name.as_str() == "exports"
        }
        _ => false,
    };
    if is_exports_prop {
        let exported = mem.property.name.as_str().to_string();
        if let Expression::Identifier(id) = right {
            summary.exports_map.insert(exported, id.name.as_str().to_string());
        } else {
            summary.exports_map.insert(exported.clone(), exported);
        }
    }
}

fn extract_class_ctor_props<'a>(cls: &'a Class<'a>) -> BTreeMap<String, usize> {
    let mut map = BTreeMap::new();
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && m.kind.is_constructor()
            && let Some(body) = &m.value.body
        {
            let params = collect_param_names(&m.value.params);
            for stmt in &body.statements {
                if let Statement::ExpressionStatement(es) = stmt
                    && let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::StaticMemberExpression(mem) = &assign.left
                    && matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_))
                    && let Expression::Identifier(rhs) = unwrap_expr(&assign.right)
                    && let Some(idx) = params.iter().position(|p| p == rhs.name.as_str())
                {
                    map.insert(mem.property.name.as_str().to_string(), idx);
                }
            }
        }
    }
    map
}

fn inspect_class_for_sinks<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cname: &str,
    cls: &'a Class<'a>,
    props: &BTreeMap<String, usize>,
    summary: &mut FileSummary,
) {
    if props.is_empty() {
        return;
    }
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && !m.kind.is_constructor()
            && let Some(body) = &m.value.body
        {
            let params = collect_param_names(&m.value.params);
            let mut found = None;
            let mut blocked = None;
            find_prop_range_sink_in_stmts(&body.statements, props, &params, true, &mut found, &mut blocked);
            if let Some((expr_idx, span)) = found {
                summary.class_sinks.insert(
                    cname.to_string(),
                    SinkInfo {
                        expr_arg_index: expr_idx,
                        kind: SinkKind::DependencyRangeReplace,
                        site: make_site(path, text, lines, span, "expression range-replace sink"),
                        inner_site: None,
                        extra_digests: vec![(path.to_string(), summary.digest.clone())],
                        blocked_reason: blocked,
                    },
                );
                return;
            }
        }
    }
}

fn inspect_template_class_for_sinks<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    owner_class: &str,
    tpl_cls: &'a Class<'a>,
    props: &BTreeMap<String, usize>,
    summary: &mut FileSummary,
) {
    if props.is_empty() {
        return;
    }
    for elem in &tpl_cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            let params = collect_param_names(&m.value.params);
            let mut found = None;
            let mut blocked = None;
            find_prop_range_sink_in_stmts(&body.statements, props, &params, false, &mut found, &mut blocked);
            if let Some((expr_idx, span)) = found {
                summary.class_sinks.insert(
                    owner_class.to_string(),
                    SinkInfo {
                        expr_arg_index: expr_idx,
                        kind: SinkKind::DependencyRangeReplace,
                        site: make_site(path, text, lines, span, "expression range-replace sink"),
                        inner_site: None,
                        extra_digests: vec![(path.to_string(), summary.digest.clone())],
                        blocked_reason: blocked,
                    },
                );
                return;
            }
        }
    }
}

fn find_prop_range_sink_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    props: &BTreeMap<String, usize>,
    params: &[String],
    allow_this: bool,
    found: &mut Option<(usize, Span)>,
    blocked: &mut Option<String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                find_prop_range_sink_in_expr(&es.expression, props, params, allow_this, found, blocked);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    find_prop_range_sink_in_expr(arg, props, params, allow_this, found, blocked);
                }
            }
            Statement::IfStatement(ifs) => {
                find_prop_range_sink_in_stmt(&ifs.consequent, props, params, allow_this, found, blocked);
                if let Some(alt) = &ifs.alternate {
                    find_prop_range_sink_in_stmt(alt, props, params, allow_this, found, blocked);
                }
            }
            Statement::BlockStatement(blk) => {
                find_prop_range_sink_in_stmts(&blk.body, props, params, allow_this, found, blocked);
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        find_prop_range_sink_in_expr(init, props, params, allow_this, found, blocked);
                    }
                }
            }
            Statement::TryStatement(ts) => {
                find_prop_range_sink_in_stmts(&ts.block.body, props, params, allow_this, found, blocked);
            }
            _ => {}
        }
    }
}

fn find_prop_range_sink_in_stmt<'a>(
    stmt: &'a Statement<'a>,
    props: &BTreeMap<String, usize>,
    params: &[String],
    allow_this: bool,
    found: &mut Option<(usize, Span)>,
    blocked: &mut Option<String>,
) {
    find_prop_range_sink_in_stmts(std::slice::from_ref(stmt), props, params, allow_this, found, blocked);
}

fn find_prop_range_sink_in_expr<'a>(
    expr: &'a Expression<'a>,
    props: &BTreeMap<String, usize>,
    params: &[String],
    allow_this: bool,
    found: &mut Option<(usize, Span)>,
    blocked: &mut Option<String>,
) {
    let e = unwrap_expr(expr);
    if is_dynamic_eval_expr(e) {
        *blocked = Some("expression sink invokes dynamic eval or Function".to_string());
    }
    if let Expression::CallExpression(call) = e {
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
            let method = mem.property.name.as_str();
            let expr_arg = match (method, call.arguments.len()) {
                ("replace" | "overwrite", 3) => call.arguments.get(2).and_then(|a| a.as_expression()),
                ("insert", 2) => call.arguments.get(1).and_then(|a| a.as_expression()),
                _ => None,
            };
            if let Some(arg_expr) = expr_arg
                && let Some(prop_name) = extract_owner_prop(arg_expr, params, allow_this)
                && let Some(&idx) = props.get(prop_name)
                && found.is_none()
            {
                *found = Some((idx, call.span));
            }
        }
        for arg in &call.arguments {
            if let Some(ae) = arg.as_expression() {
                find_prop_range_sink_in_expr(ae, props, params, allow_this, found, blocked);
            }
        }
    }
}

fn extract_owner_prop<'a>(expr: &'a Expression<'a>, params: &[String], allow_this: bool) -> Option<&'a str> {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(expr) else { return None };
    match unwrap_expr(&mem.object) {
        Expression::ThisExpression(_) if allow_this => Some(mem.property.name.as_str()),
        Expression::Identifier(id) if params.iter().any(|p| p == id.name.as_str()) => Some(mem.property.name.as_str()),
        _ => None,
    }
}

fn inspect_stmt_for_helper_sinks<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    stmt: &'a Statement<'a>,
    class_ctor_props: &BTreeMap<String, BTreeMap<String, usize>>,
    summary: &mut FileSummary,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(body) = &f.body
            {
                analyze_helper_fn_body(path, text, lines, id.name.as_str(), f.span, &f.params, &body.statements, class_ctor_props, summary);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(name) = binding_ident_name(&d.id)
                    && let Some(init) = &d.init
                {
                    analyze_helper_expr(path, text, lines, &name, init, class_ctor_props, summary);
                }
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                {
                    analyze_helper_fn_body(
                        path,
                        text,
                        lines,
                        id.name.as_str(),
                        f.span,
                        &f.params,
                        &body.statements,
                        class_ctor_props,
                        summary,
                    );
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(name) = binding_ident_name(&d.id)
                        && let Some(init) = &d.init
                    {
                        analyze_helper_expr(path, text, lines, &name, init, class_ctor_props, summary);
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("default");
                if let Some(body) = &f.body {
                    analyze_helper_fn_body(path, text, lines, name, f.span, &f.params, &body.statements, class_ctor_props, summary);
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                analyze_helper_arrow(path, text, lines, "default", arrow, class_ctor_props, summary);
            }
            _ => {}
        },
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                && let AssignmentTarget::StaticMemberExpression(mem) = &assign.left
            {
                let is_exports_prop = match unwrap_expr(&mem.object) {
                    Expression::Identifier(id) => id.name.as_str() == "exports",
                    Expression::StaticMemberExpression(inner) => {
                        matches!(unwrap_expr(&inner.object), Expression::Identifier(id) if id.name.as_str() == "module")
                            && inner.property.name.as_str() == "exports"
                    }
                    _ => false,
                };
                if is_exports_prop {
                    let name = mem.property.name.as_str();
                    analyze_helper_expr(path, text, lines, name, &assign.right, class_ctor_props, summary);
                }
            }
        }
        _ => {}
    }
}

fn analyze_helper_expr<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    name: &str,
    expr: &'a Expression<'a>,
    class_ctor_props: &BTreeMap<String, BTreeMap<String, usize>>,
    summary: &mut FileSummary,
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            analyze_helper_arrow(path, text, lines, name, arrow, class_ctor_props, summary);
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                analyze_helper_fn_body(path, text, lines, name, f.span, &f.params, &body.statements, class_ctor_props, summary);
            }
        }
        _ => {}
    }
}

fn analyze_helper_arrow<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    name: &str,
    arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>,
    class_ctor_props: &BTreeMap<String, BTreeMap<String, usize>>,
    summary: &mut FileSummary,
) {
    let params = collect_param_names(&arrow.params);
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(fb) => {
            analyze_helper_stmts(path, text, lines, name, arrow.span, &params, &fb.statements, class_ctor_props, summary);
        }
        other => {
            if let Some(expr) = other.as_expression() {
                analyze_helper_expr_body(path, text, lines, name, arrow.span, &params, expr, summary);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_helper_expr_body<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    name: &str,
    fn_span: Span,
    params: &[String],
    expr: &'a Expression<'a>,
    summary: &mut FileSummary,
) {
    if params.is_empty() {
        return;
    }
    let mut direct_sink: Option<(usize, SinkKind, Span)> = None;
    let mut ctor_calls: Vec<PendingCtorCall> = Vec::new();
    let mut helper_calls: Vec<PendingHelperCall> = Vec::new();
    let mut blocked_reason: Option<String> = None;
    let helper_site = make_site(path, text, lines, fn_span, format!("replacement helper `{name}`"));
    collect_helper_sink_signals_in_expr(
        expr,
        params,
        &helper_site,
        &mut direct_sink,
        &mut ctor_calls,
        &mut helper_calls,
        &mut blocked_reason,
    );
    if let Some((expr_idx, kind, span)) = direct_sink {
        summary.helper_sinks.insert(
            name.to_string(),
            SinkInfo {
                expr_arg_index: expr_idx,
                kind,
                site: make_site(path, text, lines, span, "expression range-replace sink"),
                inner_site: None,
                extra_digests: vec![(path.to_string(), summary.digest.clone())],
                blocked_reason,
            },
        );
    } else {
        if !ctor_calls.is_empty() {
            for c in &mut ctor_calls {
                if c.blocked_reason.is_none() {
                    c.blocked_reason = blocked_reason.clone();
                }
            }
            summary.pending_ctors.insert(name.to_string(), ctor_calls);
        }
        if !helper_calls.is_empty() {
            for h in &mut helper_calls {
                if h.blocked_reason.is_none() {
                    h.blocked_reason = blocked_reason.clone();
                }
            }
            summary.pending_helpers.insert(name.to_string(), helper_calls);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_helper_fn_body<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    name: &str,
    fn_span: Span,
    params: &'a FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    class_ctor_props: &BTreeMap<String, BTreeMap<String, usize>>,
    summary: &mut FileSummary,
) {
    let param_names = collect_param_names(params);
    analyze_helper_stmts(path, text, lines, name, fn_span, &param_names, stmts, class_ctor_props, summary);
}

#[allow(clippy::too_many_arguments)]
fn analyze_helper_stmts<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    name: &str,
    fn_span: Span,
    params: &[String],
    stmts: &'a [Statement<'a>],
    class_ctor_props: &BTreeMap<String, BTreeMap<String, usize>>,
    summary: &mut FileSummary,
) {
    if params.is_empty() {
        return;
    }
    let mut direct_sink: Option<(usize, SinkKind, Span)> = None;
    let mut ctor_calls: Vec<PendingCtorCall> = Vec::new();
    let mut helper_calls: Vec<PendingHelperCall> = Vec::new();
    let mut blocked_reason: Option<String> = None;

    // Also check if this module-level function acts as a range-replace template over one of this file's classes.
    for (cname, props) in class_ctor_props {
        if !summary.class_sinks.contains_key(cname) && !props.is_empty() {
            let mut found = None;
            let mut blk = None;
            find_prop_range_sink_in_stmts(stmts, props, params, false, &mut found, &mut blk);
            if let Some((expr_idx, span)) = found {
                summary.class_sinks.insert(
                    cname.clone(),
                    SinkInfo {
                        expr_arg_index: expr_idx,
                        kind: SinkKind::DependencyRangeReplace,
                        site: make_site(path, text, lines, span, "expression range-replace sink"),
                        inner_site: None,
                        extra_digests: vec![(path.to_string(), summary.digest.clone())],
                        blocked_reason: blk,
                    },
                );
            }
        }
    }

    let helper_site = make_site(path, text, lines, fn_span, format!("replacement helper `{name}`"));
    collect_helper_sink_signals_in_stmts(
        stmts,
        params,
        &helper_site,
        &mut direct_sink,
        &mut ctor_calls,
        &mut helper_calls,
        &mut blocked_reason,
    );

    if let Some((expr_idx, kind, span)) = direct_sink {
        summary.helper_sinks.insert(
            name.to_string(),
            SinkInfo {
                expr_arg_index: expr_idx,
                kind,
                site: make_site(path, text, lines, span, "expression range-replace sink"),
                inner_site: None,
                extra_digests: vec![(path.to_string(), summary.digest.clone())],
                blocked_reason,
            },
        );
    } else {
        if !ctor_calls.is_empty() {
            for c in &mut ctor_calls {
                if c.blocked_reason.is_none() {
                    c.blocked_reason = blocked_reason.clone();
                }
            }
            summary.pending_ctors.insert(name.to_string(), ctor_calls);
        }
        if !helper_calls.is_empty() {
            for h in &mut helper_calls {
                if h.blocked_reason.is_none() {
                    h.blocked_reason = blocked_reason.clone();
                }
            }
            summary.pending_helpers.insert(name.to_string(), helper_calls);
        }
    }
}

fn collect_helper_sink_signals_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    params: &[String],
    helper_site: &CapturedConstantSite,
    direct_sink: &mut Option<(usize, SinkKind, Span)>,
    ctor_calls: &mut Vec<PendingCtorCall>,
    helper_calls: &mut Vec<PendingHelperCall>,
    blocked: &mut Option<String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                collect_helper_sink_signals_in_expr(&es.expression, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    collect_helper_sink_signals_in_expr(arg, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        collect_helper_sink_signals_in_expr(init, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                collect_helper_sink_signals_in_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    params,
                    helper_site,
                    direct_sink,
                    ctor_calls,
                    helper_calls,
                    blocked,
                );
                if let Some(alt) = &ifs.alternate {
                    collect_helper_sink_signals_in_stmts(
                        std::slice::from_ref(alt),
                        params,
                        helper_site,
                        direct_sink,
                        ctor_calls,
                        helper_calls,
                        blocked,
                    );
                }
            }
            Statement::BlockStatement(blk) => {
                collect_helper_sink_signals_in_stmts(&blk.body, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            }
            Statement::TryStatement(ts) => {
                collect_helper_sink_signals_in_stmts(&ts.block.body, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            }
            _ => {}
        }
    }
}

fn collect_helper_sink_signals_in_expr<'a>(
    expr: &'a Expression<'a>,
    params: &[String],
    helper_site: &CapturedConstantSite,
    direct_sink: &mut Option<(usize, SinkKind, Span)>,
    ctor_calls: &mut Vec<PendingCtorCall>,
    helper_calls: &mut Vec<PendingHelperCall>,
    blocked: &mut Option<String>,
) {
    let e = unwrap_expr(expr);
    if is_dynamic_eval_expr(e) {
        *blocked = Some("expression sink invokes dynamic eval or Function".to_string());
    }
    // Check slice-splice: `src.slice(0, s) + p + src.slice(e)` or template `${src.slice(0, s)}${p}${src.slice(e)}`
    if let Some((p_idx, span)) = detect_param_slice_splice(e, params)
        && direct_sink.is_none()
    {
        *direct_sink = Some((p_idx, SinkKind::SliceSplice, span));
    }

    match e {
        // Curried helper returning a function/arrow (webpack `toConstantDependency = (parser, value) => function(expr) { new ConstDependency(value, ...) }`)
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                collect_helper_sink_signals_in_stmts(&body.statements, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                collect_helper_sink_signals_in_stmts(&fb.statements, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            }
            other => {
                if let Some(ae) = other.as_expression() {
                    collect_helper_sink_signals_in_expr(ae, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
                }
            }
        },
        Expression::NewExpression(ne) => {
            if let Some(cref) = extract_callee_ref(&ne.callee) {
                let mut pairs = Vec::new();
                for (arg_i, arg) in ne.arguments.iter().enumerate() {
                    if let Some(ae) = arg.as_expression()
                        && let Expression::Identifier(id) = unwrap_expr(ae)
                        && let Some(p_idx) = params.iter().position(|p| p == id.name.as_str())
                    {
                        pairs.push((arg_i, p_idx));
                    }
                }
                if !pairs.is_empty() {
                    ctor_calls.push(PendingCtorCall {
                        class_ref: cref,
                        arg_to_param: pairs,
                        helper_site: helper_site.clone(),
                        blocked_reason: None,
                    });
                }
            }
            for arg in &ne.arguments {
                if let Some(ae) = arg.as_expression() {
                    collect_helper_sink_signals_in_expr(ae, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Some((p_idx, kind)) = detect_direct_param_sink_call(call, params)
                && direct_sink.is_none()
            {
                *direct_sink = Some((p_idx, kind, call.span));
            } else if let Some(cref) = extract_callee_ref(&call.callee) {
                let mut pairs = Vec::new();
                for (arg_i, arg) in call.arguments.iter().enumerate() {
                    if let Some(ae) = arg.as_expression()
                        && let Expression::Identifier(id) = unwrap_expr(ae)
                        && let Some(p_idx) = params.iter().position(|p| p == id.name.as_str())
                    {
                        pairs.push((arg_i, p_idx));
                    }
                }
                if !pairs.is_empty() {
                    helper_calls.push(PendingHelperCall {
                        callee_ref: cref,
                        arg_to_param: pairs,
                        helper_site: helper_site.clone(),
                        blocked_reason: None,
                    });
                }
            }
            collect_helper_sink_signals_in_expr(&call.callee, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    collect_helper_sink_signals_in_expr(ae, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
                }
            }
        }
        Expression::ConditionalExpression(cond) => {
            collect_helper_sink_signals_in_expr(&cond.consequent, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            collect_helper_sink_signals_in_expr(&cond.alternate, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
        }
        Expression::SequenceExpression(seq) => {
            for item in &seq.expressions {
                collect_helper_sink_signals_in_expr(item, params, helper_site, direct_sink, ctor_calls, helper_calls, blocked);
            }
        }
        _ => {}
    }
}

fn detect_direct_param_sink_call<'a>(call: &'a CallExpression<'a>, params: &[String]) -> Option<(usize, SinkKind)> {
    if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
        let method = mem.property.name.as_str();
        match (method, call.arguments.len()) {
            ("replace" | "overwrite", 3) => {
                if let Some(ae) = call.arguments[2].as_expression()
                    && let Expression::Identifier(id) = unwrap_expr(ae)
                    && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
                {
                    return Some((idx, SinkKind::DirectRangeReplace));
                }
            }
            ("replaceWithSourceString", 1) => {
                if let Some(ae) = call.arguments[0].as_expression()
                    && let Expression::Identifier(id) = unwrap_expr(ae)
                    && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
                {
                    return Some((idx, SinkKind::AstExpressionSplice));
                }
            }
            ("replaceWith", 1) => {
                if let Some(ae) = call.arguments[0].as_expression()
                    && let Some(inner) = unwrap_parse_expression_arg(ae)
                    && let Expression::Identifier(id) = unwrap_expr(inner)
                    && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
                {
                    return Some((idx, SinkKind::AstExpressionSplice));
                }
            }
            _ => {}
        }
    }
    None
}

fn detect_param_slice_splice<'a>(expr: &'a Expression<'a>, params: &[String]) -> Option<(usize, Span)> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            // `(src.slice(0, start) + p) + src.slice(end)`
            if let Expression::BinaryExpression(left_bin) = unwrap_expr(&bin.left)
                && left_bin.operator == BinaryOperator::Addition
                && is_slice_call(&left_bin.left)
                && is_slice_call(&bin.right)
                && let Expression::Identifier(id) = unwrap_expr(&left_bin.right)
                && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
            {
                return Some((idx, bin.span));
            }
            // `src.slice(0, start) + (p + src.slice(end))`
            if let Expression::BinaryExpression(right_bin) = unwrap_expr(&bin.right)
                && right_bin.operator == BinaryOperator::Addition
                && is_slice_call(&bin.left)
                && is_slice_call(&right_bin.right)
                && let Expression::Identifier(id) = unwrap_expr(&right_bin.left)
                && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
            {
                return Some((idx, bin.span));
            }
            None
        }
        Expression::TemplateLiteral(tpl) if tpl.expressions.len() == 3 => {
            if is_slice_call(&tpl.expressions[0])
                && is_slice_call(&tpl.expressions[2])
                && let Expression::Identifier(id) = unwrap_expr(&tpl.expressions[1])
                && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
            {
                return Some((idx, tpl.span));
            }
            None
        }
        _ => None,
    }
}

fn is_slice_call<'a>(expr: &'a Expression<'a>) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
    {
        return matches!(mem.property.name.as_str(), "slice" | "substring");
    }
    false
}

fn unwrap_parse_expression_arg<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let is_parse = match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name.as_str().contains("parse"),
        Expression::StaticMemberExpression(mem) => mem.property.name.as_str().contains("parse"),
        _ => false,
    };
    if is_parse { call.arguments.first().and_then(|a| a.as_expression()) } else { None }
}

fn propagate_sinks(summaries: &mut BTreeMap<FileId, FileSummary>) {
    let fids: Vec<FileId> = summaries.keys().copied().collect();
    for _ in 0..6 {
        let mut changed = false;
        let snapshot = summaries.clone();
        for &fid in &fids {
            let Some(cur) = snapshot.get(&fid) else { continue };
            let mut new_helpers: Vec<(String, SinkInfo)> = Vec::new();

            for (fn_name, ctors) in &cur.pending_ctors {
                if cur.helper_sinks.contains_key(fn_name) {
                    continue;
                }
                for pending in ctors {
                    if let Some(sink) = resolve_class_sink(&snapshot, fid, &pending.class_ref, 0)
                        && let Some(&(_, p_idx)) = pending.arg_to_param.iter().find(|&&(arg_i, _)| arg_i == sink.expr_arg_index)
                    {
                        let mut digests = sink.extra_digests.clone();
                        push_unique_digest(&mut digests, &cur.path, &cur.digest);
                        new_helpers.push((
                            fn_name.clone(),
                            SinkInfo {
                                expr_arg_index: p_idx,
                                kind: sink.kind,
                                site: pending.helper_site.clone(),
                                inner_site: Some(sink.site.clone()),
                                extra_digests: digests,
                                blocked_reason: pending.blocked_reason.clone().or(sink.blocked_reason.clone()),
                            },
                        ));
                        break;
                    }
                }
            }

            for (fn_name, calls) in &cur.pending_helpers {
                if cur.helper_sinks.contains_key(fn_name) || new_helpers.iter().any(|(n, _)| n == fn_name) {
                    continue;
                }
                for pending in calls {
                    if let Some(sink) = resolve_helper_sink(&snapshot, fid, &pending.callee_ref, 0)
                        && let Some(&(_, p_idx)) = pending.arg_to_param.iter().find(|&&(arg_i, _)| arg_i == sink.expr_arg_index)
                    {
                        let mut digests = sink.extra_digests.clone();
                        push_unique_digest(&mut digests, &cur.path, &cur.digest);
                        new_helpers.push((
                            fn_name.clone(),
                            SinkInfo {
                                expr_arg_index: p_idx,
                                kind: sink.kind,
                                site: pending.helper_site.clone(),
                                inner_site: sink.inner_site.clone().or_else(|| Some(sink.site.clone())),
                                extra_digests: digests,
                                blocked_reason: pending.blocked_reason.clone().or(sink.blocked_reason.clone()),
                            },
                        ));
                        break;
                    }
                }
            }

            if !new_helpers.is_empty() {
                changed = true;
                let entry = summaries.get_mut(&fid).unwrap();
                for (name, info) in new_helpers {
                    entry.helper_sinks.insert(name, info);
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn resolve_class_sink(summaries: &BTreeMap<FileId, FileSummary>, fid: FileId, cref: &CalleeRef, depth: usize) -> Option<SinkInfo> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    match cref {
        CalleeRef::Ident(name) => {
            if let Some(s) = summary.class_sinks.get(name) {
                return Some(s.clone());
            }
            if let Some(ImportTarget::File { target, exported_name }) = summary.imports.get(name) {
                return resolve_exported_class_sink(summaries, *target, exported_name, depth + 1);
            }
            None
        }
        CalleeRef::Member(obj, prop) => {
            let target = *summary.ns_imports.get(obj)?;
            resolve_exported_class_sink(summaries, target, prop, depth + 1)
        }
    }
}

fn resolve_exported_class_sink(
    summaries: &BTreeMap<FileId, FileSummary>,
    fid: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<SinkInfo> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    if let Some(local) = summary.exports_map.get(exported_name) {
        if let Some(s) = summary.class_sinks.get(local) {
            return Some(s.clone());
        }
        if let Some(ImportTarget::File { target, exported_name: inner }) = summary.imports.get(local) {
            return resolve_exported_class_sink(summaries, *target, inner, depth + 1);
        }
    }
    if exported_name == "default"
        && let Some(def) = &summary.default_export
        && let Some(s) = summary.class_sinks.get(def)
    {
        return Some(s.clone());
    }
    summary.class_sinks.get(exported_name).cloned()
}

fn resolve_helper_sink(summaries: &BTreeMap<FileId, FileSummary>, fid: FileId, cref: &CalleeRef, depth: usize) -> Option<SinkInfo> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    match cref {
        CalleeRef::Ident(name) => {
            if let Some(s) = summary.helper_sinks.get(name) {
                return Some(s.clone());
            }
            if let Some(ImportTarget::File { target, exported_name }) = summary.imports.get(name) {
                return resolve_exported_helper_sink(summaries, *target, exported_name, depth + 1);
            }
            None
        }
        CalleeRef::Member(obj, prop) => {
            let target = *summary.ns_imports.get(obj)?;
            resolve_exported_helper_sink(summaries, target, prop, depth + 1)
        }
    }
}

fn resolve_exported_helper_sink(
    summaries: &BTreeMap<FileId, FileSummary>,
    fid: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<SinkInfo> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    if let Some(local) = summary.exports_map.get(exported_name) {
        if let Some(s) = summary.helper_sinks.get(local) {
            return Some(s.clone());
        }
        if let Some(ImportTarget::File { target, exported_name: inner }) = summary.imports.get(local) {
            return resolve_exported_helper_sink(summaries, *target, inner, depth + 1);
        }
    }
    if exported_name == "default"
        && let Some(def) = &summary.default_export
        && let Some(s) = summary.helper_sinks.get(def)
    {
        return Some(s.clone());
    }
    summary.helper_sinks.get(exported_name).cloned()
}

// ---------------------------------------------------------------------------
// Pass 2: Link Sink Call Sites -> Emitter Functions & Symbolically Evaluate
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum FnBodyRef<'a> {
    Block(&'a FunctionBody<'a>),
    Arrow(&'a ArrowFunctionBody<'a>),
}

#[derive(Clone, Copy)]
struct ModuleFn<'a> {
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
    span: Span,
}

fn collect_module_fns<'a>(body: &'a [Statement<'a>]) -> BTreeMap<String, ModuleFn<'a>> {
    let mut map = BTreeMap::new();
    for stmt in body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(fb) = &f.body
                {
                    map.insert(id.name.as_str().to_string(), ModuleFn { params: &f.params, body: FnBodyRef::Block(fb), span: f.span });
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_fns(vd, &mut map);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(fb) = &f.body
                    {
                        map.insert(id.name.as_str().to_string(), ModuleFn { params: &f.params, body: FnBodyRef::Block(fb), span: f.span });
                    }
                }
                Declaration::VariableDeclaration(vd) => collect_var_fns(vd, &mut map),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(fb) = &f.body {
                        let name = f.id.as_ref().map(|i| i.name.as_str().to_string()).unwrap_or_else(|| "default".to_string());
                        map.insert(name, ModuleFn { params: &f.params, body: FnBodyRef::Block(fb), span: f.span });
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                    map.insert(
                        "default".to_string(),
                        ModuleFn { params: &arrow.params, body: FnBodyRef::Arrow(&arrow.body), span: arrow.span },
                    );
                }
                _ => {}
            },
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::StaticMemberExpression(mem) = &assign.left
                {
                    let is_exports_prop = match unwrap_expr(&mem.object) {
                        Expression::Identifier(id) => id.name.as_str() == "exports",
                        Expression::StaticMemberExpression(inner) => {
                            matches!(unwrap_expr(&inner.object), Expression::Identifier(id) if id.name.as_str() == "module")
                                && inner.property.name.as_str() == "exports"
                        }
                        _ => false,
                    };
                    if is_exports_prop {
                        let name = mem.property.name.as_str().to_string();
                        insert_expr_fn(&name, &assign.right, &mut map);
                    }
                }
            }
            _ => {}
        }
    }
    map
}

fn collect_var_fns<'a>(vd: &'a VariableDeclaration<'a>, map: &mut BTreeMap<String, ModuleFn<'a>>) {
    for d in &vd.declarations {
        if let Some(name) = binding_ident_name(&d.id)
            && let Some(init) = &d.init
        {
            insert_expr_fn(&name, init, map);
        }
    }
}

fn insert_expr_fn<'a>(name: &str, expr: &'a Expression<'a>, map: &mut BTreeMap<String, ModuleFn<'a>>) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            map.insert(name.to_string(), ModuleFn { params: &arrow.params, body: FnBodyRef::Arrow(&arrow.body), span: arrow.span });
        }
        Expression::FunctionExpression(f) => {
            if let Some(fb) = &f.body {
                map.insert(name.to_string(), ModuleFn { params: &f.params, body: FnBodyRef::Block(fb), span: f.span });
            }
        }
        _ => {}
    }
}

struct SinkCallSite<'a> {
    expr_arg: &'a Expression<'a>,
    call_span: Span,
    sink_kind: SinkKind,
    helper_site: Option<CapturedConstantSite>,
    sink_site: CapturedConstantSite,
    extra_digests: Vec<(String, String)>,
    blocked_reason: Option<String>,
    is_dedicated_sink: bool,
}

#[allow(clippy::too_many_arguments)]
fn extract_linked_cases<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    body: &'a [Statement<'a>],
    summaries: &BTreeMap<FileId, FileSummary>,
    linked_emitters: &mut BTreeSet<(FileId, String)>,
    seen_dedup: &mut BTreeSet<DedupKey>,
    out: &mut Vec<CapturedConstantCaseIr>,
) {
    let module_fns = collect_module_fns(body);
    let mut locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let mut scope_fns = module_fns.clone();
    walk_stmts_for_sinks(
        program,
        fid,
        path,
        text,
        lines,
        summary,
        body,
        summaries,
        &module_fns,
        &mut scope_fns,
        &mut locals,
        linked_emitters,
        seen_dedup,
        out,
    );
}

#[allow(clippy::too_many_arguments)]
fn walk_stmts_for_sinks<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    stmts: &'a [Statement<'a>],
    summaries: &BTreeMap<FileId, FileSummary>,
    module_fns: &BTreeMap<String, ModuleFn<'a>>,
    scope_fns: &mut BTreeMap<String, ModuleFn<'a>>,
    locals: &mut BTreeMap<String, &'a Expression<'a>>,
    linked_emitters: &mut BTreeSet<(FileId, String)>,
    seen_dedup: &mut BTreeSet<DedupKey>,
    out: &mut Vec<CapturedConstantCaseIr>,
) {
    // Hoist local function declarations in this block.
    for stmt in stmts {
        if let Statement::FunctionDeclaration(f) = stmt
            && let Some(id) = &f.id
            && let Some(fb) = &f.body
        {
            scope_fns.insert(id.name.as_str().to_string(), ModuleFn { params: &f.params, body: FnBodyRef::Block(fb), span: f.span });
        }
    }

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        if let Some(name) = binding_ident_name(&d.id) {
                            insert_expr_fn(&name, init, scope_fns);
                            locals.insert(name, init);
                        }
                        walk_expr_for_sinks(
                            program,
                            fid,
                            path,
                            text,
                            lines,
                            summary,
                            init,
                            summaries,
                            module_fns,
                            scope_fns,
                            locals,
                            linked_emitters,
                            seen_dedup,
                            out,
                        );
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                {
                    locals.insert(id.name.as_str().to_string(), &assign.right);
                }
                walk_expr_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    &es.expression,
                    summaries,
                    module_fns,
                    scope_fns,
                    locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    walk_expr_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        arg,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(fb) = &f.body {
                    let mut child_locals = locals.clone();
                    let mut child_fns = scope_fns.clone();
                    walk_stmts_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        &fb.statements,
                        summaries,
                        module_fns,
                        &mut child_fns,
                        &mut child_locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
            Statement::ClassDeclaration(cls) => {
                walk_class_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    cls,
                    summaries,
                    module_fns,
                    scope_fns,
                    locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(fb) = &f.body {
                        let mut child_locals = locals.clone();
                        let mut child_fns = scope_fns.clone();
                        walk_stmts_for_sinks(
                            program,
                            fid,
                            path,
                            text,
                            lines,
                            summary,
                            &fb.statements,
                            summaries,
                            module_fns,
                            &mut child_fns,
                            &mut child_locals,
                            linked_emitters,
                            seen_dedup,
                            out,
                        );
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        if let Some(init) = &d.init {
                            walk_expr_for_sinks(
                                program,
                                fid,
                                path,
                                text,
                                lines,
                                summary,
                                init,
                                summaries,
                                module_fns,
                                scope_fns,
                                locals,
                                linked_emitters,
                                seen_dedup,
                                out,
                            );
                        }
                    }
                }
                Declaration::ClassDeclaration(cls) => {
                    walk_class_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        cls,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(fb) = &f.body {
                        let mut child_locals = locals.clone();
                        let mut child_fns = scope_fns.clone();
                        walk_stmts_for_sinks(
                            program,
                            fid,
                            path,
                            text,
                            lines,
                            summary,
                            &fb.statements,
                            summaries,
                            module_fns,
                            &mut child_fns,
                            &mut child_locals,
                            linked_emitters,
                            seen_dedup,
                            out,
                        );
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    walk_class_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        cls,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                    let mut child_locals = locals.clone();
                    let mut child_fns = scope_fns.clone();
                    match &arrow.body {
                        ArrowFunctionBody::FunctionBody(fb) => {
                            walk_stmts_for_sinks(
                                program,
                                fid,
                                path,
                                text,
                                lines,
                                summary,
                                &fb.statements,
                                summaries,
                                module_fns,
                                &mut child_fns,
                                &mut child_locals,
                                linked_emitters,
                                seen_dedup,
                                out,
                            );
                        }
                        other => {
                            if let Some(ae) = other.as_expression() {
                                walk_expr_for_sinks(
                                    program,
                                    fid,
                                    path,
                                    text,
                                    lines,
                                    summary,
                                    ae,
                                    summaries,
                                    module_fns,
                                    &child_fns,
                                    &child_locals,
                                    linked_emitters,
                                    seen_dedup,
                                    out,
                                );
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::BlockStatement(blk) => {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    &blk.body,
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::IfStatement(ifs) => {
                walk_expr_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    &ifs.test,
                    summaries,
                    module_fns,
                    scope_fns,
                    locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
                let mut then_locals = locals.clone();
                let mut then_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    std::slice::from_ref(&ifs.consequent),
                    summaries,
                    module_fns,
                    &mut then_fns,
                    &mut then_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
                if let Some(alt) = &ifs.alternate {
                    let mut else_locals = locals.clone();
                    let mut else_fns = scope_fns.clone();
                    walk_stmts_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        std::slice::from_ref(alt),
                        summaries,
                        module_fns,
                        &mut else_fns,
                        &mut else_locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
            Statement::ForStatement(fs) => {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    std::slice::from_ref(&fs.body),
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::ForInStatement(fs) => {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    std::slice::from_ref(&fs.body),
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::ForOfStatement(fs) => {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    std::slice::from_ref(&fs.body),
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::WhileStatement(ws) => {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    std::slice::from_ref(&ws.body),
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    let mut child_locals = locals.clone();
                    let mut child_fns = scope_fns.clone();
                    walk_stmts_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        &case.consequent,
                        summaries,
                        module_fns,
                        &mut child_fns,
                        &mut child_locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
            Statement::TryStatement(ts) => {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    &ts.block.body,
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
                if let Some(handler) = &ts.handler {
                    let mut catch_locals = locals.clone();
                    let mut catch_fns = scope_fns.clone();
                    walk_stmts_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        &handler.body.body,
                        summaries,
                        module_fns,
                        &mut catch_fns,
                        &mut catch_locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_class_for_sinks<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    cls: &'a Class<'a>,
    summaries: &BTreeMap<FileId, FileSummary>,
    module_fns: &BTreeMap<String, ModuleFn<'a>>,
    scope_fns: &BTreeMap<String, ModuleFn<'a>>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    linked_emitters: &mut BTreeSet<(FileId, String)>,
    seen_dedup: &mut BTreeSet<DedupKey>,
    out: &mut Vec<CapturedConstantCaseIr>,
) {
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(fb) = &m.value.body
        {
            let mut child_locals = locals.clone();
            let mut child_fns = scope_fns.clone();
            walk_stmts_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &fb.statements,
                summaries,
                module_fns,
                &mut child_fns,
                &mut child_locals,
                linked_emitters,
                seen_dedup,
                out,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_expr_for_sinks<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    expr: &'a Expression<'a>,
    summaries: &BTreeMap<FileId, FileSummary>,
    module_fns: &BTreeMap<String, ModuleFn<'a>>,
    scope_fns: &BTreeMap<String, ModuleFn<'a>>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    linked_emitters: &mut BTreeSet<(FileId, String)>,
    seen_dedup: &mut BTreeSet<DedupKey>,
    out: &mut Vec<CapturedConstantCaseIr>,
) {
    let e = unwrap_expr(expr);

    if let Some(sink_call) = match_sink_call(fid, path, text, lines, e, summaries) {
        handle_sink_call(
            program,
            fid,
            path,
            text,
            lines,
            summary,
            sink_call,
            summaries,
            module_fns,
            scope_fns,
            locals,
            linked_emitters,
            seen_dedup,
            out,
        );
    }

    match e {
        Expression::ArrowFunctionExpression(arrow) => {
            let mut child_locals = locals.clone();
            let mut child_fns = scope_fns.clone();
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(fb) => {
                    walk_stmts_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        &fb.statements,
                        summaries,
                        module_fns,
                        &mut child_fns,
                        &mut child_locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
                other => {
                    if let Some(ae) = other.as_expression() {
                        walk_expr_for_sinks(
                            program,
                            fid,
                            path,
                            text,
                            lines,
                            summary,
                            ae,
                            summaries,
                            module_fns,
                            &child_fns,
                            &child_locals,
                            linked_emitters,
                            seen_dedup,
                            out,
                        );
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(fb) = &f.body {
                let mut child_locals = locals.clone();
                let mut child_fns = scope_fns.clone();
                walk_stmts_for_sinks(
                    program,
                    fid,
                    path,
                    text,
                    lines,
                    summary,
                    &fb.statements,
                    summaries,
                    module_fns,
                    &mut child_fns,
                    &mut child_locals,
                    linked_emitters,
                    seen_dedup,
                    out,
                );
            }
        }
        Expression::ClassExpression(cls) => {
            walk_class_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                cls,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
        }
        Expression::CallExpression(call) => {
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &call.callee,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    walk_expr_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        ae,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(ae) = arg.as_expression() {
                    walk_expr_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        ae,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    walk_expr_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        &p.value,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(ae) = elem.as_expression() {
                    walk_expr_for_sinks(
                        program,
                        fid,
                        path,
                        text,
                        lines,
                        summary,
                        ae,
                        summaries,
                        module_fns,
                        scope_fns,
                        locals,
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                }
            }
        }
        Expression::AssignmentExpression(assign) => {
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &assign.right,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
        }
        Expression::ConditionalExpression(cond) => {
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &cond.consequent,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &cond.alternate,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
        }
        Expression::LogicalExpression(log) => {
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &log.left,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &log.right,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
        }
        Expression::BinaryExpression(bin) => {
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &bin.left,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
            walk_expr_for_sinks(
                program,
                fid,
                path,
                text,
                lines,
                summary,
                &bin.right,
                summaries,
                module_fns,
                scope_fns,
                locals,
                linked_emitters,
                seen_dedup,
                out,
            );
        }
        _ => {}
    }
}

fn match_sink_call<'a>(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    expr: &'a Expression<'a>,
    summaries: &BTreeMap<FileId, FileSummary>,
) -> Option<SinkCallSite<'a>> {
    match expr {
        // `new ConstDependency(strCode, range, ...)`
        Expression::NewExpression(ne) => {
            let cref = extract_callee_ref(&ne.callee)?;
            let sink = resolve_class_sink(summaries, fid, &cref, 0)?;
            let arg = ne.arguments.get(sink.expr_arg_index)?.as_expression()?;
            Some(SinkCallSite {
                expr_arg: arg,
                call_span: ne.span,
                sink_kind: sink.kind,
                helper_site: None,
                sink_site: sink.site,
                extra_digests: sink.extra_digests,
                blocked_reason: sink.blocked_reason,
                is_dedicated_sink: true,
            })
        }
        Expression::CallExpression(call) => {
            // 1. Resolved helper sink (`toConstantDependency(parser, strCode, ...)`).
            if let Some(cref) = extract_callee_ref(&call.callee)
                && let Some(sink) = resolve_helper_sink(summaries, fid, &cref, 0)
                && let Some(arg) = call.arguments.get(sink.expr_arg_index).and_then(|a| a.as_expression())
            {
                let (helper_site, sink_site) = match sink.inner_site {
                    Some(inner) => (Some(sink.site), inner),
                    None => (None, sink.site),
                };
                return Some(SinkCallSite {
                    expr_arg: arg,
                    call_span: call.span,
                    sink_kind: sink.kind,
                    helper_site,
                    sink_site,
                    extra_digests: sink.extra_digests,
                    blocked_reason: sink.blocked_reason,
                    is_dedicated_sink: true,
                });
            }
            // 2. Direct `source.replace(start, end, strCode)` / `source.overwrite(start, end, strCode)` / `path.replaceWithSourceString(strCode)`.
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
                match (mem.property.name.as_str(), call.arguments.len()) {
                    ("replace" | "overwrite", 3) => {
                        let arg = call.arguments[2].as_expression()?;
                        return Some(SinkCallSite {
                            expr_arg: arg,
                            call_span: call.span,
                            sink_kind: SinkKind::DirectRangeReplace,
                            helper_site: None,
                            sink_site: make_site(path, text, lines, call.span, "direct range-replace sink"),
                            extra_digests: Vec::new(),
                            blocked_reason: None,
                            is_dedicated_sink: false,
                        });
                    }
                    ("replaceWithSourceString", 1) => {
                        let arg = call.arguments[0].as_expression()?;
                        return Some(SinkCallSite {
                            expr_arg: arg,
                            call_span: call.span,
                            sink_kind: SinkKind::AstExpressionSplice,
                            helper_site: None,
                            sink_site: make_site(path, text, lines, call.span, "AST expression splice sink"),
                            extra_digests: Vec::new(),
                            blocked_reason: None,
                            is_dedicated_sink: true,
                        });
                    }
                    ("replaceWith", 1) => {
                        if let Some(ae) = call.arguments[0].as_expression()
                            && let Some(inner) = unwrap_parse_expression_arg(ae)
                        {
                            return Some(SinkCallSite {
                                expr_arg: inner,
                                call_span: call.span,
                                sink_kind: SinkKind::AstExpressionSplice,
                                helper_site: None,
                                sink_site: make_site(path, text, lines, call.span, "AST expression splice sink"),
                                extra_digests: Vec::new(),
                                blocked_reason: None,
                                is_dedicated_sink: true,
                            });
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        // 3. Direct slice splice: `src.slice(0, start) + strCode + src.slice(end)` or template literal.
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            if let Expression::BinaryExpression(left_bin) = unwrap_expr(&bin.left)
                && left_bin.operator == BinaryOperator::Addition
                && is_slice_call(&left_bin.left)
                && is_slice_call(&bin.right)
            {
                return Some(SinkCallSite {
                    expr_arg: &left_bin.right,
                    call_span: bin.span,
                    sink_kind: SinkKind::SliceSplice,
                    helper_site: None,
                    sink_site: make_site(path, text, lines, bin.span, "source slice-splice sink"),
                    extra_digests: Vec::new(),
                    blocked_reason: None,
                    is_dedicated_sink: false,
                });
            }
            if let Expression::BinaryExpression(right_bin) = unwrap_expr(&bin.right)
                && right_bin.operator == BinaryOperator::Addition
                && is_slice_call(&bin.left)
                && is_slice_call(&right_bin.right)
            {
                return Some(SinkCallSite {
                    expr_arg: &right_bin.left,
                    call_span: bin.span,
                    sink_kind: SinkKind::SliceSplice,
                    helper_site: None,
                    sink_site: make_site(path, text, lines, bin.span, "source slice-splice sink"),
                    extra_digests: Vec::new(),
                    blocked_reason: None,
                    is_dedicated_sink: false,
                });
            }
            None
        }
        Expression::TemplateLiteral(tpl) if tpl.expressions.len() == 3 => {
            if is_slice_call(&tpl.expressions[0]) && is_slice_call(&tpl.expressions[2]) {
                return Some(SinkCallSite {
                    expr_arg: &tpl.expressions[1],
                    call_span: tpl.span,
                    sink_kind: SinkKind::SliceSplice,
                    helper_site: None,
                    sink_site: make_site(path, text, lines, tpl.span, "source slice-splice sink"),
                    extra_digests: Vec::new(),
                    blocked_reason: None,
                    is_dedicated_sink: false,
                });
            }
            None
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn handle_sink_call<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    sink: SinkCallSite<'a>,
    summaries: &BTreeMap<FileId, FileSummary>,
    module_fns: &BTreeMap<String, ModuleFn<'a>>,
    scope_fns: &BTreeMap<String, ModuleFn<'a>>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    linked_emitters: &mut BTreeSet<(FileId, String)>,
    seen_dedup: &mut BTreeSet<DedupKey>,
    out: &mut Vec<CapturedConstantCaseIr>,
) {
    let traced = trace_local_expr(sink.expr_arg, locals);
    let traced_u = unwrap_expr(traced);

    // Dynamic `eval(...)` or `new Function(...)` feeding a sink -> `Unknown`.
    if is_dynamic_eval_expr(traced_u) {
        let dedup_key = (path.to_string(), "eval".to_string(), None, Some("eval".to_string()));
        if seen_dedup.insert(dedup_key) {
            out.push(CapturedConstantCaseIr {
                path: path.to_string(),
                source_digest: summary.digest.clone(),
                extra_digests: sink.extra_digests,
                fn_name: "eval".to_string(),
                emitted: None,
                sink_kind: Some(sink.sink_kind),
                emitter_site: make_site(path, text, lines, traced_u.span(), "dynamic eval producer"),
                call_site: Some(make_site(path, text, lines, sink.call_span, "expression replacement call")),
                helper_site: sink.helper_site,
                sink_site: Some(sink.sink_site),
                unknown_reasons: vec!["expression replacement uses dynamic eval or Function".to_string()],
            });
        }
        return;
    }

    // Check if `traced_u` is a call to a constant emitter function.
    if let Expression::CallExpression(emitter_call) = traced_u
        && let Some(cref) = extract_callee_ref(&emitter_call.callee)
    {
        let call_args: Vec<SymVal> = emitter_call.arguments.iter().map(infer_call_site_arg_hint).collect();

        // Try local/module scope first.
        if let CalleeRef::Ident(fn_name) = &cref
            && let Some(&mfn) = scope_fns.get(fn_name).or_else(|| module_fns.get(fn_name))
        {
            let eval_res = evaluate_emitter_fn(program, fid, path, text, lines, summary, fn_name, mfn, &call_args, scope_fns, summaries);
            emit_linked_eval_result(
                fid,
                path,
                summary,
                fn_name,
                eval_res,
                sink,
                make_site(path, text, lines, emitter_call.span, format!("emitter call `{fn_name}`")),
                linked_emitters,
                seen_dedup,
                out,
            );
            return;
        }

        // Try cross-file imported/required emitter function.
        if let Some((target_fid, target_name)) = resolve_fn_target(summaries, fid, &cref, 0)
            && let Some(target_summary) = summaries.get(&target_fid)
            && let Some(target_text) = program.snapshot.text(&program.files[target_fid].path)
        {
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(target_summary.path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, target_text, source_type).parse();
            if parsed.diagnostics.is_empty() {
                let target_lines = LineIndex::new(target_text);
                let target_fns = collect_module_fns(&parsed.program.body);
                if let Some(&mfn) = target_fns.get(&target_name) {
                    let mut eval_res = evaluate_emitter_fn(
                        program,
                        target_fid,
                        &target_summary.path,
                        target_text,
                        &target_lines,
                        target_summary,
                        &target_name,
                        mfn,
                        &call_args,
                        &target_fns,
                        summaries,
                    );
                    if !summary.shadowed_intrinsics.is_empty() {
                        eval_res
                            .unknown_reasons
                            .push(format!("intrinsic `{}` is shadowed in caller module", summary.shadowed_intrinsics[0]));
                    }
                    let mut sink_with_caller_digest = sink;
                    push_unique_digest(&mut sink_with_caller_digest.extra_digests, &summary.path, &summary.digest);
                    emit_linked_eval_result(
                        target_fid,
                        &target_summary.path,
                        target_summary,
                        &target_name,
                        eval_res,
                        sink_with_caller_digest,
                        make_site(path, text, lines, emitter_call.span, format!("emitter call `{target_name}`")),
                        linked_emitters,
                        seen_dedup,
                        out,
                    );
                    return;
                }
            }
        }
    }

    // Dedicated sink (`ConstDependency` / `toConstantDependency` / `replaceWithSourceString`) fed by raw code string / `runtimeValue` / opaque call -> `Unknown`.
    if sink.is_dedicated_sink {
        let label_name = match traced_u {
            Expression::Identifier(id) => id.name.as_str().to_string(),
            Expression::CallExpression(c) => match extract_callee_ref(&c.callee) {
                Some(CalleeRef::Ident(n)) => n,
                Some(CalleeRef::Member(o, p)) => format!("{o}.{p}"),
                None => "raw-expression".to_string(),
            },
            _ => "raw-expression".to_string(),
        };
        let dedup_key = (path.to_string(), label_name.clone(), None, Some("raw-code".to_string()));
        if seen_dedup.insert(dedup_key) {
            let mut reasons = vec![
                "expression-replacement sink receives raw user-supplied code or dynamic snippet rather than a primitive constant serializer"
                    .to_string(),
            ];
            if let Some(blk) = sink.blocked_reason {
                reasons.push(blk);
            }
            out.push(CapturedConstantCaseIr {
                path: path.to_string(),
                source_digest: summary.digest.clone(),
                extra_digests: sink.extra_digests,
                fn_name: label_name,
                emitted: None,
                sink_kind: Some(sink.sink_kind),
                emitter_site: make_site(path, text, lines, traced_u.span(), "raw code producer"),
                call_site: Some(make_site(path, text, lines, sink.call_span, "expression replacement call")),
                helper_site: sink.helper_site,
                sink_site: Some(sink.sink_site),
                unknown_reasons: reasons,
            });
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_linked_eval_result(
    emitter_fid: FileId,
    emitter_path: &str,
    emitter_summary: &FileSummary,
    fn_name: &str,
    mut eval_res: EmitterEvalResult,
    mut sink: SinkCallSite<'_>,
    call_site: CapturedConstantSite,
    linked_emitters: &mut BTreeSet<(FileId, String)>,
    seen_dedup: &mut BTreeSet<DedupKey>,
    out: &mut Vec<CapturedConstantCaseIr>,
) {
    if let Some(blk) = sink.blocked_reason.take() {
        eval_res.unknown_reasons.push(blk);
    }
    if !eval_res.is_primitive_serializer && !sink.is_dedicated_sink {
        return;
    }
    linked_emitters.insert((emitter_fid, fn_name.to_string()));
    let reason_tag = eval_res.unknown_reasons.first().cloned();
    let dedup_key = (emitter_path.to_string(), fn_name.to_string(), eval_res.emitted.clone(), reason_tag);
    if !seen_dedup.insert(dedup_key) {
        return;
    }
    let mut extra_digests = sink.extra_digests;
    for (p, d) in eval_res.extra_digests {
        push_unique_digest(&mut extra_digests, &p, &d);
    }
    extra_digests.retain(|(p, _)| p != emitter_path);
    out.push(CapturedConstantCaseIr {
        path: emitter_path.to_string(),
        source_digest: emitter_summary.digest.clone(),
        extra_digests,
        fn_name: fn_name.to_string(),
        emitted: eval_res.emitted,
        sink_kind: Some(sink.sink_kind),
        emitter_site: eval_res.site,
        call_site: Some(call_site),
        helper_site: sink.helper_site,
        sink_site: Some(sink.sink_site),
        unknown_reasons: eval_res.unknown_reasons,
    });
}

fn trace_local_expr<'a>(expr: &'a Expression<'a>, locals: &BTreeMap<String, &'a Expression<'a>>) -> &'a Expression<'a> {
    let mut cur = expr;
    let mut seen = BTreeSet::new();
    for _ in 0..MAX_LOCAL_TRACE_STEPS {
        let u = unwrap_expr(cur);
        if let Expression::Identifier(id) = u {
            let name = id.name.as_str();
            if !seen.insert(name) {
                break;
            }
            if let Some(&init) = locals.get(name) {
                cur = init;
                continue;
            }
        }
        return u;
    }
    unwrap_expr(cur)
}

fn infer_call_site_arg_hint<'a>(arg: &'a Argument<'a>) -> SymVal {
    let Some(expr) = arg.as_expression() else { return SymVal::Unknown };
    match unwrap_expr(expr) {
        Expression::BooleanLiteral(b) => SymVal::Bool(b.value),
        Expression::NullLiteral(_) => SymVal::Null,
        Expression::NumericLiteral(n) => SymVal::Number(n.value),
        Expression::StringLiteral(s) => s.value.as_str().map(|v| SymVal::Str(v.to_string())).unwrap_or(SymVal::Unknown),
        Expression::Identifier(id) if id.name.as_str() == "undefined" => SymVal::Undefined,
        // `!parser.isAsiPosition(expr.range[0])` in non-ASI expression position (`return K`) evaluates to `true`.
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => SymVal::Bool(true),
        _ => SymVal::Unknown,
    }
}

fn resolve_fn_target(summaries: &BTreeMap<FileId, FileSummary>, fid: FileId, cref: &CalleeRef, depth: usize) -> Option<(FileId, String)> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    match cref {
        CalleeRef::Ident(name) => {
            if let Some(ImportTarget::File { target, exported_name }) = summary.imports.get(name) {
                return resolve_exported_fn_target(summaries, *target, exported_name, depth + 1);
            }
            None
        }
        CalleeRef::Member(obj, prop) => {
            let target = *summary.ns_imports.get(obj)?;
            resolve_exported_fn_target(summaries, target, prop, depth + 1)
        }
    }
}

fn resolve_exported_fn_target(
    summaries: &BTreeMap<FileId, FileSummary>,
    fid: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<(FileId, String)> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    if let Some(local) = summary.exports_map.get(exported_name) {
        if let Some(ImportTarget::File { target, exported_name: inner }) = summary.imports.get(local) {
            return resolve_exported_fn_target(summaries, *target, inner, depth + 1);
        }
        return Some((fid, local.clone()));
    }
    if exported_name == "default"
        && let Some(def) = &summary.default_export
    {
        return Some((fid, def.clone()));
    }
    Some((fid, exported_name.to_string()))
}

// ---------------------------------------------------------------------------
// Pass 3: Standalone Emitter Discovery (for `Unknown` when no sink exists)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn collect_standalone_emitters<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    body: &'a [Statement<'a>],
    summaries: &BTreeMap<FileId, FileSummary>,
) -> Vec<RawEmitterCandidate> {
    let module_fns = collect_module_fns(body);
    let mut out = Vec::new();
    for (fn_name, &mfn) in &module_fns {
        let Some(val_idx) = find_value_param_index(mfn) else { continue };
        if !has_js_source_emitter_shape(mfn, val_idx) {
            continue;
        }
        let res = evaluate_emitter_fn(program, fid, path, text, lines, summary, fn_name, mfn, &[], &module_fns, summaries);
        if let Some(emitted) = res.emitted
            && emitted.iter().all(|s| looks_like_js_primitive_expr(s))
        {
            out.push(RawEmitterCandidate {
                fid,
                fn_name: fn_name.clone(),
                emitted,
                site: res.site,
                shadowed_intrinsic: summary.shadowed_intrinsics.first().cloned(),
                has_eval: res.has_eval,
            });
        }
    }
    out
}

fn looks_like_js_primitive_expr(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() || t.len() > 40 {
        return false;
    }
    t.contains("undefined")
        || t.contains("void")
        || t.contains("NaN")
        || t.contains("Infinity")
        || t.contains("0/0")
        || t.contains("1/0")
        || t.contains("0 / 0")
        || t.contains("1 / 0")
}

// ---------------------------------------------------------------------------
// Bounded Symbolic Evaluator over Oxc AST (4 Primitive Inputs)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum SymVal {
    Undefined,
    Null,
    Bool(bool),
    Number(f64),
    Str(String),
    Unknown,
}

impl SymVal {
    fn to_bool(&self) -> Option<bool> {
        match self {
            Self::Undefined | Self::Null => Some(false),
            Self::Bool(b) => Some(*b),
            Self::Number(n) => Some(*n != 0.0 && !n.is_nan()),
            Self::Str(s) => Some(!s.is_empty()),
            Self::Unknown => None,
        }
    }

    fn to_number(&self) -> Option<f64> {
        match self {
            Self::Undefined => Some(f64::NAN),
            Self::Null => Some(0.0),
            Self::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
            Self::Number(n) => Some(*n),
            Self::Str(s) => {
                let t = s.trim();
                if t.is_empty() { Some(0.0) } else { Some(t.parse::<f64>().unwrap_or(f64::NAN)) }
            }
            Self::Unknown => None,
        }
    }

    fn to_js_string(&self) -> Option<String> {
        match self {
            Self::Undefined => Some("undefined".to_string()),
            Self::Null => Some("null".to_string()),
            Self::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
            Self::Number(n) => Some(js_number_to_string(*n)),
            Self::Str(s) => Some(s.clone()),
            Self::Unknown => None,
        }
    }

    fn typeof_str(&self) -> Option<&'static str> {
        match self {
            Self::Undefined => Some("undefined"),
            Self::Null => Some("object"),
            Self::Bool(_) => Some("boolean"),
            Self::Number(_) => Some("number"),
            Self::Str(_) => Some("string"),
            Self::Unknown => None,
        }
    }

    fn is_primitive(&self) -> bool {
        !matches!(self, Self::Unknown)
    }

    fn same_value(&self, other: &Self) -> Option<bool> {
        if matches!(self, Self::Unknown) || matches!(other, Self::Unknown) {
            return None;
        }
        Some(match (self, other) {
            (Self::Undefined, Self::Undefined) | (Self::Null, Self::Null) => true,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Number(a), Self::Number(b)) => a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan()),
            _ => false,
        })
    }

    fn strict_eq(&self, other: &Self) -> Option<bool> {
        if matches!(self, Self::Unknown) || matches!(other, Self::Unknown) {
            return None;
        }
        Some(match (self, other) {
            (Self::Undefined, Self::Undefined) | (Self::Null, Self::Null) => true,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Number(a), Self::Number(b)) => a == b,
            _ => false,
        })
    }

    fn loose_eq(&self, other: &Self) -> Option<bool> {
        if matches!(self, Self::Unknown) || matches!(other, Self::Unknown) {
            return None;
        }
        match (self, other) {
            (Self::Undefined, Self::Null) | (Self::Null, Self::Undefined) => Some(true),
            (Self::Undefined, _) | (_, Self::Undefined) | (Self::Null, _) | (_, Self::Null) => self.strict_eq(other),
            _ if std::mem::discriminant(self) == std::mem::discriminant(other) => self.strict_eq(other),
            _ => Some(self.to_number()? == other.to_number()?),
        }
    }
}

fn js_number_to_string(n: f64) -> String {
    if n.is_nan() {
        return "NaN".to_string();
    }
    if n == f64::INFINITY {
        return "Infinity".to_string();
    }
    if n == f64::NEG_INFINITY {
        return "-Infinity".to_string();
    }
    if n == 0.0 {
        return "0".to_string();
    }
    format!("{n}")
}

struct EmitterEvalResult {
    site: CapturedConstantSite,
    emitted: Option<[String; 4]>,
    is_primitive_serializer: bool,
    has_eval: bool,
    extra_digests: Vec<(String, String)>,
    unknown_reasons: Vec<String>,
}

#[allow(clippy::too_many_arguments)]
fn evaluate_emitter_fn<'a>(
    program: &Program,
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    summary: &FileSummary,
    fn_name: &str,
    mfn: ModuleFn<'a>,
    call_args: &[SymVal],
    scope_fns: &BTreeMap<String, ModuleFn<'a>>,
    summaries: &BTreeMap<FileId, FileSummary>,
) -> EmitterEvalResult {
    let site = make_site(path, text, lines, mfn.span, format!("constant emitter `{fn_name}`"));
    let mut reasons = Vec::new();
    if let Some(intr) = summary.shadowed_intrinsics.first() {
        reasons.push(format!("intrinsic `{intr}` is shadowed in emitter module"));
    }

    let Some(val_idx) = find_value_param_index(mfn) else {
        reasons.push(format!("emitter `{fn_name}` passes raw code rather than inspecting JS primitive constant values"));
        return EmitterEvalResult {
            site,
            emitted: None,
            is_primitive_serializer: false,
            has_eval: false,
            extra_digests: Vec::new(),
            unknown_reasons: reasons,
        };
    };

    let inputs = [SymVal::Undefined, SymVal::Number(f64::NAN), SymVal::Number(f64::INFINITY), SymVal::Number(f64::NEG_INFINITY)];
    let input_labels = ["undefined", "NaN", "+Infinity", "-Infinity"];
    let mut emitted_vec: Vec<String> = Vec::with_capacity(4);
    let mut any_eval = false;
    let mut extra_digests: Vec<(String, String)> = Vec::new();

    for (idx, input) in inputs.into_iter().enumerate() {
        let mut args = vec![SymVal::Unknown; mfn.params.items.len().max(val_idx + 1)];
        for (i, hint) in call_args.iter().enumerate() {
            if i < args.len() {
                args[i] = hint.clone();
            }
        }
        args[val_idx] = input;

        let mut ctx = EvalCtx { program, fid, summaries, fns: scope_fns, steps: 0, has_eval: false, extra_digests: Vec::new() };
        let res = eval_fn_call(&mut ctx, mfn, &args, 0);
        if ctx.has_eval {
            any_eval = true;
        }
        for (p, d) in ctx.extra_digests {
            push_unique_digest(&mut extra_digests, &p, &d);
        }
        match res {
            SymVal::Str(s) => emitted_vec.push(s),
            other => {
                reasons.push(format!(
                    "emitter `{fn_name}` did not produce a statically determined JS source string for `{}` (got `{other:?}`)",
                    input_labels[idx]
                ));
                break;
            }
        }
    }

    if any_eval {
        reasons.push(format!("emitter `{fn_name}` invokes dynamic eval or Function"));
    }

    let emitted = if emitted_vec.len() == 4 {
        Some([emitted_vec[0].clone(), emitted_vec[1].clone(), emitted_vec[2].clone(), emitted_vec[3].clone()])
    } else {
        None
    };

    EmitterEvalResult { site, emitted, is_primitive_serializer: true, has_eval: any_eval, extra_digests, unknown_reasons: reasons }
}

fn find_value_param_index<'a>(mfn: ModuleFn<'a>) -> Option<usize> {
    let params = collect_param_names(mfn.params);
    if params.is_empty() {
        return None;
    }
    for (idx, p) in params.iter().enumerate() {
        let matched = match mfn.body {
            FnBodyRef::Block(b) => stmts_test_primitive_param(&b.statements, p),
            FnBodyRef::Arrow(ArrowFunctionBody::FunctionBody(fb)) => stmts_test_primitive_param(&fb.statements, p),
            FnBodyRef::Arrow(other) => other.as_expression().is_some_and(|e| expr_tests_primitive_param(e, p)),
        };
        if matched {
            return Some(idx);
        }
    }
    None
}

fn has_js_source_emitter_shape<'a>(mfn: ModuleFn<'a>, val_idx: usize) -> bool {
    let params = collect_param_names(mfn.params);
    let Some(param) = params.get(val_idx) else { return false };
    let mut has_undef = false;
    let mut has_num_or_null = false;
    match mfn.body {
        FnBodyRef::Block(b) => scan_serialization_markers(&b.statements, param, &mut has_undef, &mut has_num_or_null),
        FnBodyRef::Arrow(ArrowFunctionBody::FunctionBody(fb)) => {
            scan_serialization_markers(&fb.statements, param, &mut has_undef, &mut has_num_or_null);
        }
        FnBodyRef::Arrow(other) => {
            if let Some(e) = other.as_expression() {
                scan_expr_markers(e, param, &mut has_undef, &mut has_num_or_null);
            }
        }
    }
    has_undef && has_num_or_null
}

fn stmts_test_primitive_param<'a>(stmts: &'a [Statement<'a>], param: &str) -> bool {
    stmts.iter().any(|s| stmt_test_primitive_param(s, param))
}

fn stmt_test_primitive_param<'a>(stmt: &'a Statement<'a>, param: &str) -> bool {
    match stmt {
        Statement::IfStatement(ifs) => {
            expr_tests_primitive_param(&ifs.test, param)
                || stmt_test_primitive_param(&ifs.consequent, param)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_test_primitive_param(a, param))
        }
        Statement::SwitchStatement(sw) => {
            expr_tests_primitive_param(&sw.discriminant, param) || sw.cases.iter().any(|c| stmts_test_primitive_param(&c.consequent, param))
        }
        Statement::BlockStatement(b) => stmts_test_primitive_param(&b.body, param),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_tests_primitive_param(e, param)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_tests_primitive_param(e, param)))
        }
        Statement::ExpressionStatement(es) => expr_tests_primitive_param(&es.expression, param),
        Statement::FunctionDeclaration(f) => f.body.as_ref().is_some_and(|b| stmts_test_primitive_param(&b.statements, param)),
        Statement::TryStatement(ts) => stmts_test_primitive_param(&ts.block.body, param),
        _ => false,
    }
}

fn expr_tests_primitive_param<'a>(expr: &'a Expression<'a>, param: &str) -> bool {
    let e = unwrap_expr(expr);
    match e {
        Expression::BinaryExpression(bin) => {
            let tests_undef_or_null = matches!(
                bin.operator,
                BinaryOperator::StrictEquality | BinaryOperator::StrictInequality | BinaryOperator::Equality | BinaryOperator::Inequality
            ) && ((is_ident(&bin.left, param) && is_undef_or_null_lit(&bin.right))
                || (is_ident(&bin.right, param) && is_undef_or_null_lit(&bin.left))
                || (is_typeof_ident(&bin.left, param) && is_primitive_typeof_str(&bin.right))
                || (is_typeof_ident(&bin.right, param) && is_primitive_typeof_str(&bin.left)));
            tests_undef_or_null || expr_tests_primitive_param(&bin.left, param) || expr_tests_primitive_param(&bin.right, param)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && is_ident(&u.argument, param) => true,
        Expression::UnaryExpression(u) => expr_tests_primitive_param(&u.argument, param),
        Expression::LogicalExpression(log) => expr_tests_primitive_param(&log.left, param) || expr_tests_primitive_param(&log.right, param),
        Expression::ConditionalExpression(c) => {
            expr_tests_primitive_param(&c.test, param)
                || expr_tests_primitive_param(&c.consequent, param)
                || expr_tests_primitive_param(&c.alternate, param)
        }
        Expression::CallExpression(call) => {
            let is_intrinsic_check = match unwrap_expr(&call.callee) {
                Expression::StaticMemberExpression(mem) => {
                    matches!(
                        (extract_ident_name(&mem.object), mem.property.name.as_str()),
                        (Some("Number"), "isFinite" | "isNaN") | (Some("Object"), "is")
                    )
                }
                Expression::Identifier(id) => matches!(id.name.as_str(), "isFinite" | "isNaN"),
                _ => false,
            };
            if is_intrinsic_check && call.arguments.iter().any(|a| a.as_expression().is_some_and(|ae| is_ident(ae, param))) {
                return true;
            }
            call.arguments.iter().any(|a| a.as_expression().is_some_and(|ae| expr_tests_primitive_param(ae, param)))
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => stmts_test_primitive_param(&fb.statements, param),
            other => other.as_expression().is_some_and(|e| expr_tests_primitive_param(e, param)),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| stmts_test_primitive_param(&b.statements, param)),
        _ => false,
    }
}

fn scan_serialization_markers<'a>(stmts: &'a [Statement<'a>], param: &str, has_undef: &mut bool, has_num_or_null: &mut bool) {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                scan_expr_markers(&ifs.test, param, has_undef, has_num_or_null);
                scan_serialization_markers(std::slice::from_ref(&ifs.consequent), param, has_undef, has_num_or_null);
                if let Some(alt) = &ifs.alternate {
                    scan_serialization_markers(std::slice::from_ref(alt), param, has_undef, has_num_or_null);
                }
            }
            Statement::SwitchStatement(sw) => {
                if is_typeof_ident(&sw.discriminant, param) {
                    for case in &sw.cases {
                        if let Some(Expression::StringLiteral(s)) = case.test.as_ref().map(unwrap_expr) {
                            if s.value.as_str() == Some("undefined") {
                                *has_undef = true;
                            }
                            if s.value.as_str() == Some("number") {
                                *has_num_or_null = true;
                            }
                        }
                    }
                }
                for case in &sw.cases {
                    scan_serialization_markers(&case.consequent, param, has_undef, has_num_or_null);
                }
            }
            Statement::BlockStatement(b) => scan_serialization_markers(&b.body, param, has_undef, has_num_or_null),
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        scan_expr_markers(init, param, has_undef, has_num_or_null);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_expr_markers(arg, param, has_undef, has_num_or_null);
                }
            }
            _ => {}
        }
    }
}

fn scan_expr_markers<'a>(expr: &'a Expression<'a>, param: &str, has_undef: &mut bool, has_num_or_null: &mut bool) {
    let e = unwrap_expr(expr);
    match e {
        Expression::BinaryExpression(bin) => {
            if (is_ident(&bin.left, param) && is_ident(&bin.right, "undefined"))
                || (is_ident(&bin.right, param) && is_ident(&bin.left, "undefined"))
                || (is_typeof_ident(&bin.left, param) && is_str_lit(&bin.right, "undefined"))
                || (is_typeof_ident(&bin.right, param) && is_str_lit(&bin.left, "undefined"))
            {
                *has_undef = true;
            }
            if (is_ident(&bin.left, param) && matches!(unwrap_expr(&bin.right), Expression::NullLiteral(_)))
                || (is_ident(&bin.right, param) && matches!(unwrap_expr(&bin.left), Expression::NullLiteral(_)))
                || (is_typeof_ident(&bin.left, param) && is_str_lit(&bin.right, "number"))
                || (is_typeof_ident(&bin.right, param) && is_str_lit(&bin.left, "number"))
            {
                *has_num_or_null = true;
            }
            scan_expr_markers(&bin.left, param, has_undef, has_num_or_null);
            scan_expr_markers(&bin.right, param, has_undef, has_num_or_null);
        }
        Expression::LogicalExpression(log) => {
            scan_expr_markers(&log.left, param, has_undef, has_num_or_null);
            scan_expr_markers(&log.right, param, has_undef, has_num_or_null);
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && matches!(
                    (extract_ident_name(&mem.object), mem.property.name.as_str()),
                    (Some("Number"), "isFinite" | "isNaN") | (Some("Object"), "is")
                )
            {
                *has_num_or_null = true;
            }
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && matches!(id.name.as_str(), "String" | "isFinite" | "isNaN")
            {
                *has_num_or_null = true;
            }
        }
        Expression::TemplateLiteral(tpl) => {
            if tpl.expressions.iter().any(|ex| is_ident(ex, param)) {
                *has_num_or_null = true;
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => scan_serialization_markers(&fb.statements, param, has_undef, has_num_or_null),
            other => {
                if let Some(e) = other.as_expression() {
                    scan_expr_markers(e, param, has_undef, has_num_or_null);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                scan_serialization_markers(&b.statements, param, has_undef, has_num_or_null);
            }
        }
        _ => {}
    }
}

struct EvalCtx<'p, 'a> {
    program: &'p Program,
    fid: FileId,
    summaries: &'p BTreeMap<FileId, FileSummary>,
    fns: &'p BTreeMap<String, ModuleFn<'a>>,
    steps: usize,
    has_eval: bool,
    extra_digests: Vec<(String, String)>,
}

enum StmtFlow {
    Continue,
    Return(SymVal),
    Break,
}

fn eval_fn_call<'p, 'a>(ctx: &mut EvalCtx<'p, 'a>, mfn: ModuleFn<'a>, args: &[SymVal], depth: usize) -> SymVal {
    if depth > MAX_EVAL_DEPTH || ctx.steps > MAX_EVAL_STEPS {
        return SymVal::Unknown;
    }
    let mut env: BTreeMap<String, SymVal> = BTreeMap::new();
    let params = collect_param_names(mfn.params);
    for (idx, p) in params.into_iter().enumerate() {
        env.insert(p, args.get(idx).cloned().unwrap_or(SymVal::Undefined));
    }
    let mut local_fns: BTreeMap<String, ModuleFn<'a>> = BTreeMap::new();
    match mfn.body {
        FnBodyRef::Arrow(ArrowFunctionBody::FunctionBody(fb)) => match eval_stmts(ctx, &fb.statements, &mut env, &mut local_fns, depth) {
            StmtFlow::Return(v) => v,
            StmtFlow::Continue | StmtFlow::Break => SymVal::Undefined,
        },
        FnBodyRef::Arrow(other) => {
            other.as_expression().map(|e| eval_expr(ctx, e, &mut env, &mut local_fns, depth)).unwrap_or(SymVal::Undefined)
        }
        FnBodyRef::Block(fb) => match eval_stmts(ctx, &fb.statements, &mut env, &mut local_fns, depth) {
            StmtFlow::Return(v) => v,
            StmtFlow::Continue | StmtFlow::Break => SymVal::Undefined,
        },
    }
}

fn eval_stmts<'p, 'a>(
    ctx: &mut EvalCtx<'p, 'a>,
    stmts: &'a [Statement<'a>],
    env: &mut BTreeMap<String, SymVal>,
    local_fns: &mut BTreeMap<String, ModuleFn<'a>>,
    depth: usize,
) -> StmtFlow {
    // Hoist function declarations in block.
    for stmt in stmts {
        if let Statement::FunctionDeclaration(f) = stmt
            && let Some(id) = &f.id
            && let Some(fb) = &f.body
        {
            local_fns.insert(id.name.as_str().to_string(), ModuleFn { params: &f.params, body: FnBodyRef::Block(fb), span: f.span });
        }
    }

    for stmt in stmts {
        ctx.steps += 1;
        if ctx.steps > MAX_EVAL_STEPS {
            return StmtFlow::Return(SymVal::Unknown);
        }
        match eval_stmt(ctx, stmt, env, local_fns, depth) {
            StmtFlow::Continue => {}
            other => return other,
        }
    }
    StmtFlow::Continue
}

fn eval_stmt<'p, 'a>(
    ctx: &mut EvalCtx<'p, 'a>,
    stmt: &'a Statement<'a>,
    env: &mut BTreeMap<String, SymVal>,
    local_fns: &mut BTreeMap<String, ModuleFn<'a>>,
    depth: usize,
) -> StmtFlow {
    match stmt {
        Statement::ReturnStatement(ret) => {
            let val = match &ret.argument {
                Some(arg) => eval_expr(ctx, arg, env, local_fns, depth),
                None => SymVal::Undefined,
            };
            StmtFlow::Return(val)
        }
        Statement::BreakStatement(_) => StmtFlow::Break,
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(name) = binding_ident_name(&d.id) {
                    if let Some(init) = &d.init {
                        insert_expr_fn(&name, init, local_fns);
                        let v = eval_expr(ctx, init, env, local_fns, depth);
                        env.insert(name, v);
                    } else {
                        env.insert(name, SymVal::Undefined);
                    }
                }
            }
            StmtFlow::Continue
        }
        Statement::ExpressionStatement(es) => {
            let e = unwrap_expr(&es.expression);
            if is_dynamic_eval_expr(e) {
                ctx.has_eval = true;
            }
            if let Expression::AssignmentExpression(assign) = e
                && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
            {
                let v = eval_expr(ctx, &assign.right, env, local_fns, depth);
                env.insert(id.name.as_str().to_string(), v);
            } else {
                let _ = eval_expr(ctx, e, env, local_fns, depth);
            }
            StmtFlow::Continue
        }
        Statement::BlockStatement(blk) => eval_stmts(ctx, &blk.body, env, local_fns, depth),
        Statement::IfStatement(ifs) => {
            let test_val = eval_expr(ctx, &ifs.test, env, local_fns, depth);
            if let Some(cond) = test_val.to_bool() {
                if cond {
                    eval_stmt(ctx, &ifs.consequent, env, local_fns, depth)
                } else if let Some(alt) = &ifs.alternate {
                    eval_stmt(ctx, alt, env, local_fns, depth)
                } else {
                    StmtFlow::Continue
                }
            } else {
                // Unknown branch condition: skip only if neither branch returns or mutates tracked variables.
                let affects = stmt_has_return_or_tracked_write(&ifs.consequent, env)
                    || ifs.alternate.as_ref().is_some_and(|a| stmt_has_return_or_tracked_write(a, env));
                if !affects {
                    return StmtFlow::Continue;
                }
                let mut then_env = env.clone();
                let mut then_fns = local_fns.clone();
                let then_flow = eval_stmt(ctx, &ifs.consequent, &mut then_env, &mut then_fns, depth);

                let mut else_env = env.clone();
                let mut else_fns = local_fns.clone();
                let else_flow = match &ifs.alternate {
                    Some(alt) => eval_stmt(ctx, alt, &mut else_env, &mut else_fns, depth),
                    None => StmtFlow::Continue,
                };
                match (then_flow, else_flow) {
                    (StmtFlow::Return(a), StmtFlow::Return(b)) if a == b => StmtFlow::Return(a),
                    (StmtFlow::Continue, StmtFlow::Continue) => {
                        for (k, v) in env.iter_mut() {
                            let tv = then_env.get(k);
                            let ev = else_env.get(k);
                            if tv == ev
                                && let Some(same) = tv
                            {
                                *v = same.clone();
                            } else {
                                *v = SymVal::Unknown;
                            }
                        }
                        StmtFlow::Continue
                    }
                    _ => StmtFlow::Return(SymVal::Unknown),
                }
            }
        }
        Statement::SwitchStatement(sw) => {
            let disc = eval_expr(ctx, &sw.discriminant, env, local_fns, depth);
            if matches!(disc, SymVal::Unknown) {
                return StmtFlow::Return(SymVal::Unknown);
            }
            let mut matched_idx: Option<usize> = None;
            let mut default_idx: Option<usize> = None;
            for (i, case) in sw.cases.iter().enumerate() {
                match &case.test {
                    Some(t) => {
                        let tv = eval_expr(ctx, t, env, local_fns, depth);
                        if disc.strict_eq(&tv) == Some(true) {
                            matched_idx = Some(i);
                            break;
                        }
                    }
                    None => default_idx = Some(i),
                }
            }
            let Some(start) = matched_idx.or(default_idx) else {
                return StmtFlow::Continue;
            };
            for case in &sw.cases[start..] {
                match eval_stmts(ctx, &case.consequent, env, local_fns, depth) {
                    StmtFlow::Continue => {}
                    StmtFlow::Break => return StmtFlow::Continue,
                    StmtFlow::Return(v) => return StmtFlow::Return(v),
                }
            }
            StmtFlow::Continue
        }
        Statement::TryStatement(ts) => eval_stmts(ctx, &ts.block.body, env, local_fns, depth),
        Statement::FunctionDeclaration(_) | Statement::EmptyStatement(_) => StmtFlow::Continue,
        _ => StmtFlow::Continue,
    }
}

fn stmt_has_return_or_tracked_write<'a>(stmt: &'a Statement<'a>, env: &BTreeMap<String, SymVal>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_has_return_or_tracked_write(s, env)),
        Statement::IfStatement(ifs) => {
            stmt_has_return_or_tracked_write(&ifs.consequent, env)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_has_return_or_tracked_write(a, env))
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
            {
                return env.contains_key(id.name.as_str());
            }
            false
        }
        Statement::SwitchStatement(sw) => sw.cases.iter().any(|c| c.consequent.iter().any(|s| stmt_has_return_or_tracked_write(s, env))),
        Statement::TryStatement(ts) => ts.block.body.iter().any(|s| stmt_has_return_or_tracked_write(s, env)),
        _ => false,
    }
}

fn eval_expr<'p, 'a>(
    ctx: &mut EvalCtx<'p, 'a>,
    expr: &'a Expression<'a>,
    env: &mut BTreeMap<String, SymVal>,
    local_fns: &mut BTreeMap<String, ModuleFn<'a>>,
    depth: usize,
) -> SymVal {
    ctx.steps += 1;
    if ctx.steps > MAX_EVAL_STEPS || depth > MAX_EVAL_DEPTH {
        return SymVal::Unknown;
    }
    let e = unwrap_expr(expr);
    if is_dynamic_eval_expr(e) {
        ctx.has_eval = true;
        return SymVal::Unknown;
    }

    match e {
        Expression::StringLiteral(s) => s.value.as_str().map(|v| SymVal::Str(v.to_string())).unwrap_or(SymVal::Unknown),
        Expression::NumericLiteral(n) => SymVal::Number(n.value),
        Expression::BooleanLiteral(b) => SymVal::Bool(b.value),
        Expression::NullLiteral(_) => SymVal::Null,
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(v) = env.get(name) {
                return v.clone();
            }
            match name {
                "undefined" => SymVal::Undefined,
                "NaN" => SymVal::Number(f64::NAN),
                "Infinity" => SymVal::Number(f64::INFINITY),
                _ => SymVal::Unknown,
            }
        }
        Expression::TemplateLiteral(tpl) => {
            let mut out = String::new();
            for (i, q) in tpl.quasis.iter().enumerate() {
                let cooked = q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or(q.value.raw.as_str());
                out.push_str(cooked);
                if let Some(ex) = tpl.expressions.get(i) {
                    let v = eval_expr(ctx, ex, env, local_fns, depth);
                    let Some(s) = v.to_js_string() else { return SymVal::Unknown };
                    out.push_str(&s);
                }
            }
            SymVal::Str(out)
        }
        Expression::UnaryExpression(u) => {
            let v = eval_expr(ctx, &u.argument, env, local_fns, depth);
            match u.operator {
                UnaryOperator::LogicalNot => v.to_bool().map(|b| SymVal::Bool(!b)).unwrap_or(SymVal::Unknown),
                UnaryOperator::UnaryNegation => v.to_number().map(|n| SymVal::Number(-n)).unwrap_or(SymVal::Unknown),
                UnaryOperator::UnaryPlus => v.to_number().map(SymVal::Number).unwrap_or(SymVal::Unknown),
                UnaryOperator::Typeof => v.typeof_str().map(|s| SymVal::Str(s.to_string())).unwrap_or(SymVal::Unknown),
                UnaryOperator::Void => SymVal::Undefined,
                _ => SymVal::Unknown,
            }
        }
        Expression::BinaryExpression(bin) => {
            let l = eval_expr(ctx, &bin.left, env, local_fns, depth);
            if bin.operator == BinaryOperator::Instanceof && l.is_primitive() {
                return SymVal::Bool(false);
            }
            let r = eval_expr(ctx, &bin.right, env, local_fns, depth);
            match bin.operator {
                BinaryOperator::StrictEquality => l.strict_eq(&r).map(SymVal::Bool).unwrap_or(SymVal::Unknown),
                BinaryOperator::StrictInequality => l.strict_eq(&r).map(|b| SymVal::Bool(!b)).unwrap_or(SymVal::Unknown),
                BinaryOperator::Equality => l.loose_eq(&r).map(SymVal::Bool).unwrap_or(SymVal::Unknown),
                BinaryOperator::Inequality => l.loose_eq(&r).map(|b| SymVal::Bool(!b)).unwrap_or(SymVal::Unknown),
                BinaryOperator::LessThan => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Bool(a < b),
                    _ => SymVal::Unknown,
                },
                BinaryOperator::LessEqualThan => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Bool(a <= b),
                    _ => SymVal::Unknown,
                },
                BinaryOperator::GreaterThan => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Bool(a > b),
                    _ => SymVal::Unknown,
                },
                BinaryOperator::GreaterEqualThan => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Bool(a >= b),
                    _ => SymVal::Unknown,
                },
                BinaryOperator::Addition => {
                    if matches!(l, SymVal::Str(_)) || matches!(r, SymVal::Str(_)) {
                        match (l.to_js_string(), r.to_js_string()) {
                            (Some(a), Some(b)) => SymVal::Str(format!("{a}{b}")),
                            _ => SymVal::Unknown,
                        }
                    } else {
                        match (l.to_number(), r.to_number()) {
                            (Some(a), Some(b)) => SymVal::Number(a + b),
                            _ => SymVal::Unknown,
                        }
                    }
                }
                BinaryOperator::Subtraction => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Number(a - b),
                    _ => SymVal::Unknown,
                },
                BinaryOperator::Multiplication => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Number(a * b),
                    _ => SymVal::Unknown,
                },
                BinaryOperator::Division => match (l.to_number(), r.to_number()) {
                    (Some(a), Some(b)) => SymVal::Number(a / b),
                    _ => SymVal::Unknown,
                },
                _ => SymVal::Unknown,
            }
        }
        Expression::LogicalExpression(log) => {
            let l = eval_expr(ctx, &log.left, env, local_fns, depth);
            match log.operator {
                LogicalOperator::And => match l.to_bool() {
                    Some(false) => l,
                    Some(true) => eval_expr(ctx, &log.right, env, local_fns, depth),
                    None => SymVal::Unknown,
                },
                LogicalOperator::Or => match l.to_bool() {
                    Some(true) => l,
                    Some(false) => eval_expr(ctx, &log.right, env, local_fns, depth),
                    None => SymVal::Unknown,
                },
                LogicalOperator::Coalesce => match l {
                    SymVal::Null | SymVal::Undefined => eval_expr(ctx, &log.right, env, local_fns, depth),
                    SymVal::Unknown => SymVal::Unknown,
                    other => other,
                },
            }
        }
        Expression::ConditionalExpression(cond) => {
            let test = eval_expr(ctx, &cond.test, env, local_fns, depth);
            match test.to_bool() {
                Some(true) => eval_expr(ctx, &cond.consequent, env, local_fns, depth),
                Some(false) => eval_expr(ctx, &cond.alternate, env, local_fns, depth),
                None => {
                    let a = eval_expr(ctx, &cond.consequent, env, local_fns, depth);
                    let b = eval_expr(ctx, &cond.alternate, env, local_fns, depth);
                    if a == b { a } else { SymVal::Unknown }
                }
            }
        }
        Expression::StaticMemberExpression(mem) => {
            if let Some(obj) = extract_ident_name(&mem.object) {
                match (obj, mem.property.name.as_str()) {
                    ("Number", "POSITIVE_INFINITY") => return SymVal::Number(f64::INFINITY),
                    ("Number", "NEGATIVE_INFINITY") => return SymVal::Number(f64::NEG_INFINITY),
                    ("Number", "NaN") => return SymVal::Number(f64::NAN),
                    ("globalThis", "undefined") => return SymVal::Undefined,
                    ("globalThis", "NaN") => return SymVal::Number(f64::NAN),
                    ("globalThis", "Infinity") => return SymVal::Number(f64::INFINITY),
                    _ => {}
                }
            }
            SymVal::Unknown
        }
        Expression::CallExpression(call) => eval_call_expr(ctx, call, env, local_fns, depth),
        _ => SymVal::Unknown,
    }
}

fn eval_call_expr<'p, 'a>(
    ctx: &mut EvalCtx<'p, 'a>,
    call: &'a CallExpression<'a>,
    env: &mut BTreeMap<String, SymVal>,
    local_fns: &mut BTreeMap<String, ModuleFn<'a>>,
    depth: usize,
) -> SymVal {
    let args: Vec<SymVal> = call
        .arguments
        .iter()
        .map(|a| a.as_expression().map(|ae| eval_expr(ctx, ae, env, local_fns, depth)).unwrap_or(SymVal::Unknown))
        .collect();

    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            match name {
                "String" => {
                    let arg = args.first().cloned().unwrap_or(SymVal::Str(String::new()));
                    return arg.to_js_string().map(SymVal::Str).unwrap_or(SymVal::Unknown);
                }
                "isNaN" => {
                    let arg = args.first().cloned().unwrap_or(SymVal::Undefined);
                    return arg.to_number().map(|n| SymVal::Bool(n.is_nan())).unwrap_or(SymVal::Unknown);
                }
                "isFinite" => {
                    let arg = args.first().cloned().unwrap_or(SymVal::Undefined);
                    return arg.to_number().map(|n| SymVal::Bool(n.is_finite())).unwrap_or(SymVal::Unknown);
                }
                _ => {}
            }
            // Local closure (captures current `env`, e.g., webpack's inner `transformToCode = () => { ... }`).
            if let Some(&lfn) = local_fns.get(name) {
                return eval_closure_call(ctx, lfn, &args, env, local_fns, depth + 1);
            }
            // Same-module pure helper (e.g., `wrapExpression("void 0", asiSafe)`).
            if let Some(&mfn) = ctx.fns.get(name) {
                let mut call_args = args;
                // If an expression-position wrapper receives an Unknown secondary flag (e.g. standalone emitter), default to `true` (expression position).
                if call_args.len() >= 2 && matches!(call_args[0], SymVal::Str(_)) && matches!(call_args[1], SymVal::Unknown) {
                    call_args[1] = SymVal::Bool(true);
                }
                return eval_fn_call(ctx, mfn, &call_args, depth + 1);
            }
            // Cross-file pure helper.
            if let Some((target_fid, target_name)) = resolve_fn_target(ctx.summaries, ctx.fid, &CalleeRef::Ident(name.to_string()), 0) {
                return eval_cross_file_helper(ctx, target_fid, &target_name, &args, depth + 1);
            }
            SymVal::Unknown
        }
        Expression::StaticMemberExpression(mem) => {
            let prop = mem.property.name.as_str();
            if let Some(obj) = extract_ident_name(&mem.object) {
                match (obj, prop) {
                    ("Number", "isFinite") => {
                        let arg = args.first().cloned().unwrap_or(SymVal::Undefined);
                        if matches!(arg, SymVal::Unknown) {
                            return SymVal::Unknown;
                        }
                        return SymVal::Bool(matches!(arg, SymVal::Number(n) if n.is_finite()));
                    }
                    ("Number", "isNaN") => {
                        let arg = args.first().cloned().unwrap_or(SymVal::Undefined);
                        if matches!(arg, SymVal::Unknown) {
                            return SymVal::Unknown;
                        }
                        return SymVal::Bool(matches!(arg, SymVal::Number(n) if n.is_nan()));
                    }
                    ("Object", "is") => {
                        let a = args.first().cloned().unwrap_or(SymVal::Undefined);
                        let b = args.get(1).cloned().unwrap_or(SymVal::Undefined);
                        return a.same_value(&b).map(SymVal::Bool).unwrap_or(SymVal::Unknown);
                    }
                    ("Array", "isArray") => {
                        let arg = args.first().cloned().unwrap_or(SymVal::Undefined);
                        if arg.is_primitive() {
                            return SymVal::Bool(false);
                        }
                        return SymVal::Unknown;
                    }
                    ("JSON", "stringify") => {
                        let arg = args.first().cloned().unwrap_or(SymVal::Undefined);
                        return match arg {
                            SymVal::Undefined => SymVal::Undefined,
                            SymVal::Null => SymVal::Str("null".to_string()),
                            SymVal::Bool(b) => SymVal::Str(if b { "true" } else { "false" }.to_string()),
                            SymVal::Number(n) => {
                                if n.is_finite() {
                                    SymVal::Str(js_number_to_string(n))
                                } else {
                                    SymVal::Str("null".to_string())
                                }
                            }
                            SymVal::Str(s) => SymVal::Str(serde_json::to_string(&s).unwrap_or_default()),
                            SymVal::Unknown => SymVal::Unknown,
                        };
                    }
                    _ => {}
                }
            }
            if prop == "toString" {
                let recv = eval_expr(ctx, &mem.object, env, local_fns, depth);
                return match recv {
                    SymVal::Number(n) => SymVal::Str(js_number_to_string(n)),
                    SymVal::Bool(b) => SymVal::Str(if b { "true" } else { "false" }.to_string()),
                    SymVal::Str(s) => SymVal::Str(s),
                    _ => SymVal::Unknown,
                };
            }
            if let Some(cref) = extract_callee_ref(&call.callee)
                && let Some((target_fid, target_name)) = resolve_fn_target(ctx.summaries, ctx.fid, &cref, 0)
            {
                return eval_cross_file_helper(ctx, target_fid, &target_name, &args, depth + 1);
            }
            SymVal::Unknown
        }
        _ => SymVal::Unknown,
    }
}

fn eval_closure_call<'p, 'a>(
    ctx: &mut EvalCtx<'p, 'a>,
    lfn: ModuleFn<'a>,
    args: &[SymVal],
    captured_env: &BTreeMap<String, SymVal>,
    captured_fns: &BTreeMap<String, ModuleFn<'a>>,
    depth: usize,
) -> SymVal {
    if depth > MAX_EVAL_DEPTH || ctx.steps > MAX_EVAL_STEPS {
        return SymVal::Unknown;
    }
    let mut env = captured_env.clone();
    let params = collect_param_names(lfn.params);
    for (idx, p) in params.into_iter().enumerate() {
        env.insert(p, args.get(idx).cloned().unwrap_or(SymVal::Undefined));
    }
    let mut local_fns = captured_fns.clone();
    match lfn.body {
        FnBodyRef::Arrow(ArrowFunctionBody::FunctionBody(fb)) => match eval_stmts(ctx, &fb.statements, &mut env, &mut local_fns, depth) {
            StmtFlow::Return(v) => v,
            StmtFlow::Continue | StmtFlow::Break => SymVal::Undefined,
        },
        FnBodyRef::Arrow(other) => {
            other.as_expression().map(|e| eval_expr(ctx, e, &mut env, &mut local_fns, depth)).unwrap_or(SymVal::Undefined)
        }
        FnBodyRef::Block(fb) => match eval_stmts(ctx, &fb.statements, &mut env, &mut local_fns, depth) {
            StmtFlow::Return(v) => v,
            StmtFlow::Continue | StmtFlow::Break => SymVal::Undefined,
        },
    }
}

fn eval_cross_file_helper(ctx: &mut EvalCtx<'_, '_>, target_fid: FileId, target_name: &str, args: &[SymVal], depth: usize) -> SymVal {
    if depth > MAX_EVAL_DEPTH || ctx.steps > MAX_EVAL_STEPS {
        return SymVal::Unknown;
    }
    let Some(target_summary) = ctx.summaries.get(&target_fid) else { return SymVal::Unknown };
    let Some(target_text) = ctx.program.snapshot.text(&ctx.program.files[target_fid].path) else {
        return SymVal::Unknown;
    };
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(target_summary.path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, target_text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return SymVal::Unknown;
    }
    let target_fns = collect_module_fns(&parsed.program.body);
    let Some(&mfn) = target_fns.get(target_name) else { return SymVal::Unknown };
    let mut call_args = args.to_vec();
    if call_args.len() >= 2 && matches!(call_args[0], SymVal::Str(_)) && matches!(call_args[1], SymVal::Unknown) {
        call_args[1] = SymVal::Bool(true);
    }
    let mut sub_ctx = EvalCtx {
        program: ctx.program,
        fid: target_fid,
        summaries: ctx.summaries,
        fns: &target_fns,
        steps: ctx.steps,
        has_eval: ctx.has_eval,
        extra_digests: Vec::new(),
    };
    let val = eval_fn_call(&mut sub_ctx, mfn, &call_args, depth);
    ctx.steps = sub_ctx.steps;
    ctx.has_eval |= sub_ctx.has_eval;
    push_unique_digest(&mut ctx.extra_digests, &target_summary.path, &target_summary.digest);
    for (p, d) in sub_ctx.extra_digests {
        push_unique_digest(&mut ctx.extra_digests, &p, &d);
    }
    val
}

// ---------------------------------------------------------------------------
// AST & Utility Helpers
// ---------------------------------------------------------------------------

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn push_unique_digest(list: &mut Vec<(String, String)>, path: &str, digest: &str) {
    if !list.iter().any(|(p, _)| p == path) {
        list.push((path.to_string(), digest.to_string()));
    }
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> CapturedConstantSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    CapturedConstantSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 200) }
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSInstantiationExpression(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn binding_ident_name(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        BindingPattern::AssignmentPattern(ap) => binding_ident_name(&ap.left),
        _ => None,
    }
}

fn collect_param_names(params: &FormalParameters<'_>) -> Vec<String> {
    params.items.iter().map(|item| binding_ident_name(&item.pattern).unwrap_or_default()).collect()
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(lit) => lit.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn extract_ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn extract_callee_ref<'a>(expr: &'a Expression<'a>) -> Option<CalleeRef> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(CalleeRef::Ident(id.name.as_str().to_string())),
        Expression::StaticMemberExpression(mem) => {
            let obj = extract_ident_name(&mem.object)?;
            Some(CalleeRef::Member(obj.to_string(), mem.property.name.as_str().to_string()))
        }
        _ => None,
    }
}

fn is_ident<'a>(expr: &'a Expression<'a>, name: &str) -> bool {
    extract_ident_name(expr) == Some(name)
}

fn is_str_lit<'a>(expr: &'a Expression<'a>, val: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::StringLiteral(s) if s.value.as_str() == Some(val))
}

fn is_undef_or_null_lit<'a>(expr: &'a Expression<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn is_typeof_ident<'a>(expr: &'a Expression<'a>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && is_ident(&u.argument, name))
}

fn is_primitive_typeof_str<'a>(expr: &'a Expression<'a>) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::StringLiteral(s) if matches!(s.value.as_str(), Some("undefined" | "number" | "boolean" | "string" | "bigint" | "object"))
    )
}

fn is_dynamic_eval_expr<'a>(expr: &'a Expression<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => match unwrap_expr(&call.callee) {
            Expression::Identifier(id) => matches!(id.name.as_str(), "eval" | "Function"),
            Expression::StaticMemberExpression(mem) => {
                matches!(extract_ident_name(&mem.object), Some("globalThis" | "window" | "global"))
                    && matches!(mem.property.name.as_str(), "eval" | "Function")
            }
            _ => false,
        },
        Expression::NewExpression(ne) => matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "Function"),
        _ => false,
    }
}
