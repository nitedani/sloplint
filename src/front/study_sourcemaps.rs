//! Front-end Oxc AST extractor for `--study sourcemaps` (Stack-Frame Wrapper Prefix &
//! Source-Map Remap Prover).
//!
//! Extracts module-evaluation wrappers that prepend string/template prefixes onto dynamic
//! module source code (`new AsyncFunction`, `new Function`, `vm.Script`/`vm.runInContext`,
//! `vm.compileFunction`, `eval`, or paired source wrappers), advertised line/column offsets
//! and static calibration functions, explicit source-map literals, and paired stack-frame
//! source-map rewriters (`originalPositionFor`, `findEntry`, or segment lookups) as
//! parser-free plain data. All Oxc AST inspection stays inside `src/front/`.

use crate::front::local::LineIndex;
use crate::model::{ExportSource, FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, ChainElement, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameter,
    ImportDeclarationSpecifier, MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_COMPOSED_MAPS: usize = 4;
pub const MAX_SEGMENTS_PER_MAP: usize = 4_096;
pub const MAX_GENERATED_BYTES: usize = 65_536;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Parser-free IR exported to `src/study/sourcemaps.rs`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourcemapSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvalSinkKind {
    /// `new AsyncFunction(...params, body)`: V8/ECMAScript wrapper adds 2 header lines.
    AsyncFunction,
    /// `new Function(...params, body)`: V8/ECMAScript wrapper adds 2 header lines.
    Function,
    /// `vm.runInThisContext` / `vm.runInNewContext` / `vm.runInContext` / `new vm.Script`: 0 host lines.
    VmScript,
    /// `vm.compileFunction`: 0 host lines.
    VmCompileFunction,
    /// Direct `eval(wrapped)`: 0 host lines.
    DirectEval,
    /// Pure source-wrapping helper paired with an offset/rewriter: 0 host lines.
    SourceWrapper,
}

impl EvalSinkKind {
    pub fn host_extra_lines(self) -> usize {
        match self {
            Self::AsyncFunction | Self::Function => 2,
            Self::VmScript | Self::VmCompileFunction | Self::DirectEval | Self::SourceWrapper => 0,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::AsyncFunction => "new AsyncFunction",
            Self::Function => "new Function",
            Self::VmScript => "vm.Script / vm.runInContext",
            Self::VmCompileFunction => "vm.compileFunction",
            Self::DirectEval => "eval",
            Self::SourceWrapper => "source wrapper",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrefixPieceIr {
    Literal { value: String, site: SourcemapSite },
    Dynamic { reason: String, site: SourcemapSite },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdvertisedOffsetIr {
    Const { value: i64, from_calibration: bool, site: SourcemapSite },
    Unmodeled { reason: String, site: SourcemapSite },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoordExpr {
    StackLine,
    StackCol,
    Const(i64),
    Add(Box<CoordExpr>, Box<CoordExpr>),
    Sub(Box<CoordExpr>, Box<CoordExpr>),
    Max(Box<CoordExpr>, Box<CoordExpr>),
    Min(Box<CoordExpr>, Box<CoordExpr>),
    Cond { lhs: Box<CoordExpr>, op: CmpOp, rhs: Box<CoordExpr>, then_branch: Box<CoordExpr>, else_branch: Box<CoordExpr> },
    Opaque(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LookupApiKind {
    /// ECMA-426 / `originalPositionFor`: 1-based generated line, 0-based generated column.
    OriginalPositionFor,
    /// Node `SourceMap.prototype.findEntry`: 0-based generated line, 0-based generated column.
    FindEntry,
    /// Custom segment lookup helper with known 0-based or 1-based coordinate conventions.
    CustomSegmentLookup { line_one_based: bool, col_one_based: bool },
}

impl LookupApiKind {
    pub fn line_one_based(self) -> bool {
        match self {
            Self::OriginalPositionFor => true,
            Self::FindEntry => false,
            Self::CustomSegmentLookup { line_one_based, .. } => line_one_based,
        }
    }

    pub fn col_one_based(self) -> bool {
        match self {
            Self::OriginalPositionFor | Self::FindEntry => false,
            Self::CustomSegmentLookup { col_one_based, .. } => col_one_based,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::OriginalPositionFor => "originalPositionFor (1-based line, 0-based col)",
            Self::FindEntry => "findEntry (0-based line, 0-based col)",
            Self::CustomSegmentLookup { line_one_based, col_one_based } => match (line_one_based, col_one_based) {
                (true, false) => "segment lookup (1-based line, 0-based col)",
                (false, false) => "segment lookup (0-based line, 0-based col)",
                (true, true) => "segment lookup (1-based line, 1-based col)",
                (false, true) => "segment lookup (0-based line, 1-based col)",
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExplicitSegmentIr {
    pub gen_line: usize,
    pub gen_col: usize,
    pub source_idx: usize,
    pub orig_line: usize,
    pub orig_col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExplicitSourceMapIr {
    Vlq { sources: Vec<String>, mappings: String, site: SourcemapSite },
    Segments { sources: Vec<String>, segments: Vec<ExplicitSegmentIr>, site: SourcemapSite },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WrapperEvaluatorIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub sink_kind: EvalSinkKind,
    pub prefix_pieces: Vec<PrefixPieceIr>,
    pub has_explicit_prefix: bool,
    pub advertised_line_offset: Option<AdvertisedOffsetIr>,
    pub advertised_col_offset: Option<AdvertisedOffsetIr>,
    pub explicit_maps: Vec<ExplicitSourceMapIr>,
    pub eval_site: SourcemapSite,
    pub calibration_site: Option<SourcemapSite>,
    pub opaque_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackRewriterIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub lookup_kind: LookupApiKind,
    pub line_expr: CoordExpr,
    pub col_expr: CoordExpr,
    pub linked_evaluator_paths: Vec<String>,
    pub explicit_maps: Vec<ExplicitSourceMapIr>,
    pub rewriter_site: SourcemapSite,
    pub lookup_site: SourcemapSite,
    pub offset_site: Option<SourcemapSite>,
    pub opaque_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SourcemapProgramIr {
    pub evaluators: Vec<WrapperEvaluatorIr>,
    pub rewriters: Vec<StackRewriterIr>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> SourcemapProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut eligible_files: Vec<(FileId, &str, &str)> = Vec::new();
    for (id, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), id);
        if is_eligible_file(file.kind, file.path.as_str())
            && file.parsed
            && let Some(text) = program.snapshot.text(&file.path)
        {
            eligible_files.push((id, file.path.as_str(), text));
        }
    }
    if eligible_files.is_empty() {
        return SourcemapProgramIr::default();
    }

    // Select candidate files plus any local files they transitively import (up to depth 4).
    let mut candidate_ids: BTreeSet<FileId> = BTreeSet::new();
    for &(id, _, text) in &eligible_files {
        if might_be_sourcemap_candidate(text) {
            candidate_ids.insert(id);
        }
    }
    if candidate_ids.is_empty() {
        return SourcemapProgramIr::default();
    }

    // Build reverse-import adjacency so files importing constants/offsets from a candidate
    // (including alpha-renamed rewriters) are always included.
    let mut reverse_importers: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for &(fid, _, _) in &eligible_files {
        for res in &program.resolutions[fid] {
            if let Resolution::File(target) = res
                && let Some(&tid) = path_to_id.get(target.as_str())
            {
                reverse_importers.entry(tid).or_default().push(fid);
            }
        }
    }

    let mut frontier: Vec<FileId> = candidate_ids.iter().copied().collect();
    for _ in 0..4 {
        let mut next = Vec::new();
        for fid in frontier {
            for res in &program.resolutions[fid] {
                if let Resolution::File(target) = res
                    && let Some(&tid) = path_to_id.get(target.as_str())
                    && candidate_ids.insert(tid)
                {
                    next.push(tid);
                }
            }
            if let Some(importers) = reverse_importers.get(&fid) {
                for &imp_id in importers {
                    if candidate_ids.insert(imp_id) {
                        next.push(imp_id);
                    }
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }

    let eligible_by_id: BTreeMap<FileId, (&str, &str)> = eligible_files.iter().map(|&(id, p, t)| (id, (p, t))).collect();

    // Pass 1: Extract module-level string/number constants, calibration functions, class field
    // offsets, and explicit source maps for each candidate file.
    let mut catalogs: BTreeMap<FileId, FileCatalog> = BTreeMap::new();
    for &fid in &candidate_ids {
        let Some(&(path, text)) = eligible_by_id.get(&fid) else { continue };
        if let Some(cat) = extract_file_catalog(path, text) {
            catalogs.insert(fid, cat);
        }
    }

    // Resolve cross-file imports of constants, calibration functions, and class field offsets.
    let resolved_imports = resolve_all_imports(program, &path_to_id, &catalogs);

    // Pass 2: Extract module-evaluation wrappers and stack-frame source-map rewriters.
    let mut evaluators = Vec::new();
    let mut rewriters = Vec::new();
    let mut seen_eval_keys = BTreeSet::new();
    let mut seen_rewriter_keys = BTreeSet::new();

    for &fid in &candidate_ids {
        let Some(&(path, text)) = eligible_by_id.get(&fid) else { continue };
        let Some(cat) = catalogs.get(&fid) else { continue };
        let imp = resolved_imports.get(&fid);
        extract_file_entities(path, text, cat, imp, &mut seen_eval_keys, &mut seen_rewriter_keys, &mut evaluators, &mut rewriters);
    }

    evaluators.sort_by(|a, b| a.key.cmp(&b.key));
    rewriters.sort_by(|a, b| a.key.cmp(&b.key));
    SourcemapProgramIr { evaluators, rewriters }
}

fn is_eligible_file(kind: FileKind, path: &str) -> bool {
    kind == FileKind::Source && !path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn might_be_sourcemap_candidate(text: &str) -> bool {
    text.contains("Function")
        || text.contains(".constructor")
        || text.contains("runInThisContext")
        || text.contains("runInNewContext")
        || text.contains("runInContext")
        || text.contains("compileFunction")
        || text.contains("vm.Script")
        || text.contains("eval(")
        || text.contains("originalPositionFor")
        || text.contains("findEntry")
        || text.contains("sourceMappingURL")
        || text.contains("mappings")
        || (text.contains("line") && text.contains("column"))
}

// ---------------------------------------------------------------------------
// Pass 1: Per-File Constant, Calibration & Explicit Map Catalog
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum NumConstVal {
    Exact { value: i64, from_calibration: bool, site: SourcemapSite },
    Unmodeled { reason: String, site: SourcemapSite },
}

#[derive(Debug, Clone)]
struct StrConstVal {
    value: String,
    site: SourcemapSite,
}

#[derive(Debug, Clone)]
struct StringWrapperHelper {
    param_idx: usize,
    prefix_pieces: Vec<PrefixPieceIr>,
}

#[derive(Debug, Clone)]
struct FileCatalog {
    path: String,
    digest: String,
    str_consts: BTreeMap<String, StrConstVal>,
    num_consts: BTreeMap<String, NumConstVal>,
    /// Class name -> field name -> numeric offset value (e.g. `ESModulesEvaluator.startOffset`).
    class_field_nums: BTreeMap<String, BTreeMap<String, NumConstVal>>,
    /// Function name -> calibration result (if function computes function-wrapper padding).
    calibrations: BTreeMap<String, NumConstVal>,
    /// Local string-prefix wrapper helpers (`fn(code) => prefix + code`).
    wrapper_helpers: BTreeMap<String, StringWrapperHelper>,
    /// Exported symbol name -> local name.
    exports: BTreeMap<String, String>,
    /// Identifier -> EvalSinkKind (e.g. `AsyncFunction`, imported `runInThisContext`, `Script`).
    sink_aliases: BTreeMap<String, EvalSinkKind>,
    /// Namespace aliases for `node:vm` / `vm` imports.
    vm_namespaces: BTreeSet<String>,
    /// Explicit source maps declared at module scope.
    explicit_maps: Vec<ExplicitSourceMapIr>,
}

#[derive(Debug, Clone, Default)]
struct ResolvedFileImports {
    str_consts: BTreeMap<String, (StrConstVal, String)>,
    num_consts: BTreeMap<String, (NumConstVal, String)>,
    calibrations: BTreeMap<String, (NumConstVal, String)>,
    class_field_nums: BTreeMap<String, (BTreeMap<String, NumConstVal>, String)>,
    wrapper_helpers: BTreeMap<String, StringWrapperHelper>,
}

fn extract_file_catalog(path: &str, text: &str) -> Option<FileCatalog> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = LineIndex::new(text);
    let digest = source_digest(text);
    let stmts = &parsed.program.body;

    let mut cat = FileCatalog {
        path: path.to_string(),
        digest,
        str_consts: BTreeMap::new(),
        num_consts: BTreeMap::new(),
        class_field_nums: BTreeMap::new(),
        calibrations: BTreeMap::new(),
        wrapper_helpers: BTreeMap::new(),
        exports: BTreeMap::new(),
        sink_aliases: BTreeMap::new(),
        vm_namespaces: BTreeSet::new(),
        explicit_maps: Vec::new(),
    };
    cat.sink_aliases.insert("Function".to_string(), EvalSinkKind::Function);

    // 1. Imports (vm bindings) and export specifiers.
    for stmt in stmts {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let spec = imp.source.value.as_str().unwrap_or("");
                if matches!(spec, "vm" | "node:vm")
                    && let Some(specs) = &imp.specifiers
                {
                    for s in specs {
                        match s {
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                cat.vm_namespaces.insert(ns.local.name.to_string());
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                cat.vm_namespaces.insert(def.local.name.to_string());
                            }
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                let imported = named.imported.name();
                                let local = named.local.name.to_string();
                                match imported.as_str() {
                                    "runInThisContext" | "runInNewContext" | "runInContext" | "Script" => {
                                        cat.sink_aliases.insert(local, EvalSinkKind::VmScript);
                                    }
                                    "compileFunction" => {
                                        cat.sink_aliases.insert(local, EvalSinkKind::VmCompileFunction);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    cat.exports.insert(spec.exported.name().to_string(), spec.local.name().to_string());
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::Identifier(id) => {
                    cat.exports.insert("default".to_string(), id.name.to_string());
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    let name = c.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "default".to_string());
                    cat.exports.insert("default".to_string(), name);
                }
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "default".to_string());
                    cat.exports.insert("default".to_string(), name);
                }
                _ => {}
            },
            _ => {}
        }
    }

    // 2. First pass over module-level declarations: sink aliases, simple string/number literals,
    //    and explicit source maps.
    for stmt in stmts {
        let (decl, is_export) = match stmt {
            Statement::ExportDeclaration(e) => (Some(&e.declaration), true),
            Statement::VariableDeclaration(v) => {
                collect_var_catalog(v, false, path, text, &lines, &mut cat);
                (None, false)
            }
            Statement::ClassDeclaration(c) => {
                if let Some(id) = &c.id {
                    let _ = id;
                }
                (None, false)
            }
            _ => (None, false),
        };
        if let Some(Declaration::VariableDeclaration(v)) = decl {
            collect_var_catalog(v, is_export, path, text, &lines, &mut cat);
        } else if let Some(Declaration::FunctionDeclaration(f)) = decl
            && is_export
            && let Some(id) = &f.id
        {
            cat.exports.insert(id.name.to_string(), id.name.to_string());
        } else if let Some(Declaration::ClassDeclaration(c)) = decl
            && is_export
            && let Some(id) = &c.id
        {
            cat.exports.insert(id.name.to_string(), id.name.to_string());
        }
    }

    // 3. Extract calibration functions and pure string-wrapper helpers.
    let fns = collect_file_functions(stmts);
    for f in &fns {
        if let Some(calib) = try_extract_calibration_fn(f, path, text, &lines, &cat) {
            cat.calibrations.insert(f.name.clone(), calib);
        } else if let Some(helper) = try_extract_string_wrapper_helper(f, path, text, &lines, &cat) {
            cat.wrapper_helpers.insert(f.name.clone(), helper);
        }
    }

    // 4. Second pass over module-level variables & class properties now that calibrations are known.
    for stmt in stmts {
        match stmt {
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(v) => collect_var_derived(v, true, path, text, &lines, &mut cat),
                Declaration::ClassDeclaration(c) => collect_class_fields(c, path, text, &lines, &mut cat),
                _ => {}
            },
            Statement::VariableDeclaration(v) => collect_var_derived(v, false, path, text, &lines, &mut cat),
            Statement::ClassDeclaration(c) => collect_class_fields(c, path, text, &lines, &mut cat),
            Statement::ExportDefaultDeclaration(e) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &e.declaration {
                    collect_class_fields(c, path, text, &lines, &mut cat);
                }
            }
            _ => {}
        }
    }

    Some(cat)
}

fn collect_var_catalog(
    var: &VariableDeclaration<'_>,
    is_export: bool,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &mut FileCatalog,
) {
    for d in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let name = id.name.to_string();
        if is_export {
            cat.exports.insert(name.clone(), name.clone());
        }
        let Some(init) = &d.init else { continue };
        if let Some(sink) = detect_sink_alias_expr(init) {
            cat.sink_aliases.insert(name.clone(), sink);
        }
        if let Some(s) = eval_const_string(init, &cat.str_consts, 0) {
            if let Some(map) = extract_inline_data_url_map(&s, path, text, lines, d.span) {
                cat.explicit_maps.push(map);
            }
            cat.str_consts.insert(name.clone(), StrConstVal { value: s, site: make_site(path, text, lines, d.span, "string constant") });
            continue;
        }
        if let Some(n) = eval_const_int(init, &cat.num_consts, &cat.calibrations, 0) {
            cat.num_consts.insert(name.clone(), n.with_site(make_site(path, text, lines, d.span, "offset constant")));
            continue;
        }
        if let Some(map) = extract_explicit_map_expr(init, path, text, lines) {
            cat.explicit_maps.push(map);
        }
    }
}

fn collect_var_derived(
    var: &VariableDeclaration<'_>,
    is_export: bool,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &mut FileCatalog,
) {
    for d in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let name = id.name.to_string();
        if is_export {
            cat.exports.insert(name.clone(), name.clone());
        }
        let Some(init) = &d.init else { continue };
        if !cat.str_consts.contains_key(&name)
            && let Some(s) = eval_const_string(init, &cat.str_consts, 0)
        {
            cat.str_consts.insert(name.clone(), StrConstVal { value: s, site: make_site(path, text, lines, d.span, "string constant") });
        }
        if !cat.num_consts.contains_key(&name)
            && let Some(n) = eval_const_int(init, &cat.num_consts, &cat.calibrations, 0)
        {
            cat.num_consts.insert(name.clone(), n.with_site(make_site(path, text, lines, d.span, "offset constant")));
        }
    }
}

fn collect_class_fields(cls: &Class<'_>, path: &str, text: &str, lines: &LineIndex<'_>, cat: &mut FileCatalog) {
    let cls_name = cls.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "default".to_string());
    let mut fields = BTreeMap::new();
    for elem in &cls.body.body {
        let ClassElement::PropertyDefinition(prop) = elem else { continue };
        let Some(field_name) = prop_key_name(&prop.key) else { continue };
        let Some(init) = &prop.value else { continue };
        if let Some(val) = eval_const_int(init, &cat.num_consts, &cat.calibrations, 0) {
            fields.insert(field_name.to_string(), val.with_site(make_site(path, text, lines, prop.span, "advertised offset field")));
        } else if is_unmodeled_offset_call(init, &cat.calibrations) {
            fields.insert(
                field_name.to_string(),
                NumConstVal::Unmodeled {
                    reason: format!("unmodeled runtime offset/calibration expression in `{cls_name}.{field_name}`"),
                    site: make_site(path, text, lines, prop.span, "unmodeled offset field"),
                },
            );
        }
    }
    if !fields.is_empty() {
        cat.class_field_nums.insert(cls_name, fields);
    }
}

impl NumConstVal {
    fn with_site(self, site: SourcemapSite) -> Self {
        match self {
            Self::Exact { value, from_calibration, .. } => Self::Exact { value, from_calibration, site },
            Self::Unmodeled { reason, .. } => Self::Unmodeled { reason, site },
        }
    }

    fn to_advertised(&self) -> AdvertisedOffsetIr {
        match self {
            Self::Exact { value, from_calibration, site } => {
                AdvertisedOffsetIr::Const { value: *value, from_calibration: *from_calibration, site: site.clone() }
            }
            Self::Unmodeled { reason, site } => AdvertisedOffsetIr::Unmodeled { reason: reason.clone(), site: site.clone() },
        }
    }
}

fn detect_sink_alias_expr(expr: &Expression<'_>) -> Option<EvalSinkKind> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) if id.name.as_str() == "Function" => Some(EvalSinkKind::Function),
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "constructor" => classify_fn_proto_target(&m.object),
        _ => None,
    }
}

fn classify_fn_proto_target(expr: &Expression<'_>) -> Option<EvalSinkKind> {
    match unwrap_expr(expr) {
        Expression::FunctionExpression(f) => Some(if f.r#async { EvalSinkKind::AsyncFunction } else { EvalSinkKind::Function }),
        Expression::ArrowFunctionExpression(a) => Some(if a.r#async { EvalSinkKind::AsyncFunction } else { EvalSinkKind::Function }),
        Expression::CallExpression(call) if member_method_name(&call.callee) == Some("getPrototypeOf") && call.arguments.len() == 1 => {
            call.arguments[0].as_expression().and_then(classify_fn_proto_target)
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Calibration Function Static Evaluator
// ---------------------------------------------------------------------------

/// Detects and statically evaluates function-wrapper line-padding calibration functions, such as:
/// ```ts
/// const body = '/*code*/'
/// const source = new AsyncFunction('a', 'b', "'use strict';\n" + body).toString()
/// return source.slice(0, source.indexOf(body)).split('\n').length - 1
/// ```
fn try_extract_calibration_fn(f: &FnDecl<'_>, path: &str, text: &str, lines: &LineIndex<'_>, cat: &FileCatalog) -> Option<NumConstVal> {
    let mut local_strs: BTreeMap<String, StrConstVal> = cat.str_consts.clone();
    let mut calib_sources: BTreeMap<String, (EvalSinkKind, Option<String>, Option<String>)> = BTreeMap::new();
    let mut saw_to_string_sink = false;
    let mut computed: Option<NumConstVal> = None;

    let stmts = match f.body {
        FnBodyRef::Block(s) => s,
        FnBodyRef::Expr(e) => {
            return eval_calib_expr(e, &local_strs, &calib_sources, path, text, lines, f.span);
        }
    };

    scan_calib_stmts(stmts, path, text, lines, cat, &mut local_strs, &mut calib_sources, &mut saw_to_string_sink, &mut computed);

    if computed.is_some() {
        return computed;
    }
    if saw_to_string_sink {
        return Some(NumConstVal::Unmodeled {
            reason: format!("unmodeled runtime calibration expression in `{}`", f.name),
            site: make_site(path, text, lines, f.span, "unmodeled calibration"),
        });
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn scan_calib_stmts(
    stmts: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    local_strs: &mut BTreeMap<String, StrConstVal>,
    calib_sources: &mut BTreeMap<String, (EvalSinkKind, Option<String>, Option<String>)>,
    saw_to_string_sink: &mut bool,
    computed: &mut Option<NumConstVal>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                    let Some(init) = &d.init else { continue };
                    if let Some(s) = eval_const_string(init, local_strs, 0) {
                        local_strs
                            .insert(id.name.to_string(), StrConstVal { value: s, site: make_site(path, text, lines, d.span, "marker") });
                    } else if let Some(cs) = extract_calib_to_string(init, local_strs, cat) {
                        *saw_to_string_sink = true;
                        calib_sources.insert(id.name.to_string(), cs);
                    } else if let Some(res) = eval_calib_expr(init, local_strs, calib_sources, path, text, lines, d.span) {
                        *computed = Some(res);
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
                    && let Some(res) = eval_calib_expr(&a.right, local_strs, calib_sources, path, text, lines, a.span)
                {
                    *computed = Some(res);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && let Some(res) = eval_calib_expr(arg, local_strs, calib_sources, path, text, lines, r.span)
                {
                    *computed = Some(res);
                }
            }
            Statement::IfStatement(ifs) => {
                scan_calib_stmt_box(&ifs.consequent, path, text, lines, cat, local_strs, calib_sources, saw_to_string_sink, computed);
                if let Some(alt) = &ifs.alternate {
                    scan_calib_stmt_box(alt, path, text, lines, cat, local_strs, calib_sources, saw_to_string_sink, computed);
                }
            }
            Statement::BlockStatement(b) => {
                scan_calib_stmts(&b.body, path, text, lines, cat, local_strs, calib_sources, saw_to_string_sink, computed);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_calib_stmt_box(
    stmt: &Statement<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    local_strs: &mut BTreeMap<String, StrConstVal>,
    calib_sources: &mut BTreeMap<String, (EvalSinkKind, Option<String>, Option<String>)>,
    saw_to_string_sink: &mut bool,
    computed: &mut Option<NumConstVal>,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            scan_calib_stmts(&b.body, path, text, lines, cat, local_strs, calib_sources, saw_to_string_sink, computed);
        }
        other => {
            scan_calib_stmts(std::slice::from_ref(other), path, text, lines, cat, local_strs, calib_sources, saw_to_string_sink, computed);
        }
    }
}

/// Recognizes `(new AsyncFunction(..., body)).toString()` / `(new Function(..., body)).toString()`.
/// Returns `(sink, resolved_body_str, unmodeled_reason)`.
fn extract_calib_to_string(
    expr: &Expression<'_>,
    local_strs: &BTreeMap<String, StrConstVal>,
    cat: &FileCatalog,
) -> Option<(EvalSinkKind, Option<String>, Option<String>)> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    if member_method_name(&call.callee) != Some("toString") {
        return None;
    }
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
    let (sink, body_expr) = match unwrap_expr(&m.object) {
        Expression::NewExpression(n) => {
            let sink = resolve_sink_callee(&n.callee, cat)?;
            if !matches!(sink, EvalSinkKind::AsyncFunction | EvalSinkKind::Function) {
                return None;
            }
            (sink, n.arguments.last()?.as_expression()?)
        }
        Expression::CallExpression(c) => {
            let sink = resolve_sink_callee(&c.callee, cat)?;
            if !matches!(sink, EvalSinkKind::AsyncFunction | EvalSinkKind::Function) {
                return None;
            }
            (sink, c.arguments.last()?.as_expression()?)
        }
        _ => return None,
    };
    match eval_const_string(body_expr, local_strs, 0) {
        Some(body_str) => Some((sink, Some(body_str), None)),
        None => Some((sink, None, Some("dynamic calibration body expression".to_string()))),
    }
}

/// Evaluates `source.slice(0, source.indexOf(marker)).split('\n').length - 1` (or `.split(marker)[0]`).
fn eval_calib_expr(
    expr: &Expression<'_>,
    local_strs: &BTreeMap<String, StrConstVal>,
    calib_sources: &BTreeMap<String, (EvalSinkKind, Option<String>, Option<String>)>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    span: Span,
) -> Option<NumConstVal> {
    // Allow optional `+ k` or `- k` around `.split('\n').length - 1`.
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return None };
    if bin.operator != BinaryOperator::Subtraction {
        return None;
    }
    let sub_rhs = exact_int_lit(&bin.right)?;
    let Expression::StaticMemberExpression(len_mem) = unwrap_expr(&bin.left) else { return None };
    if len_mem.property.name.as_str() != "length" {
        return None;
    }
    let Expression::CallExpression(split_call) = unwrap_expr(&len_mem.object) else { return None };
    if member_method_name(&split_call.callee) != Some("split") || split_call.arguments.len() != 1 {
        return None;
    }
    // Verify split delimiter is newline string `\n` or newline regex.
    let split_arg = split_call.arguments[0].as_expression()?;
    let is_newline_split = match unwrap_expr(split_arg) {
        Expression::StringLiteral(s) => s.value.as_str() == Some("\n"),
        Expression::RegExpLiteral(r) => r.regex.pattern.text.as_str().contains("\\n"),
        _ => false,
    };
    if !is_newline_split {
        return None;
    }
    let Expression::StaticMemberExpression(split_obj) = unwrap_expr(&split_call.callee) else { return None };
    let (source_ident, marker) = extract_prefix_before_marker(&split_obj.object, local_strs)?;
    let (sink, body_opt, reason_opt) = calib_sources.get(&source_ident)?;
    if let Some(reason) = reason_opt {
        return Some(NumConstVal::Unmodeled { reason: reason.clone(), site: make_site(path, text, lines, span, "unmodeled calibration") });
    }
    let body_str = body_opt.as_deref()?;
    let idx = body_str.find(marker.as_str())?;
    let before_marker = &body_str[..idx];
    let body_prefix_lines = count_crlf_lines(before_marker);
    // `.split('\n').length` is `(host_lines + body_prefix_lines + 1)`; subtracting `sub_rhs` (typically 1) gives exact line offset.
    let total_lines = (sink.host_extra_lines() + body_prefix_lines + 1) as i64 - sub_rhs;
    Some(NumConstVal::Exact { value: total_lines, from_calibration: true, site: make_site(path, text, lines, span, "calibration offset") })
}

fn extract_prefix_before_marker(expr: &Expression<'_>, local_strs: &BTreeMap<String, StrConstVal>) -> Option<(String, String)> {
    match unwrap_expr(expr) {
        // `source.slice(0, source.indexOf(marker))` or `source.substring(0, source.indexOf(marker))`
        Expression::CallExpression(call) if matches!(member_method_name(&call.callee), Some("slice" | "substring")) => {
            let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
            let Expression::Identifier(src_id) = unwrap_expr(&m.object) else { return None };
            if call.arguments.len() != 2 || exact_int_lit(call.arguments[0].as_expression()?) != Some(0) {
                return None;
            }
            let Expression::CallExpression(idx_call) = unwrap_expr(call.arguments[1].as_expression()?) else { return None };
            if member_method_name(&idx_call.callee) != Some("indexOf") || idx_call.arguments.len() != 1 {
                return None;
            }
            let marker = eval_const_string(idx_call.arguments[0].as_expression()?, local_strs, 0)?;
            Some((src_id.name.to_string(), marker))
        }
        // `source.split(marker)[0]`
        Expression::ComputedMemberExpression(cm) if exact_int_lit(&cm.expression) == Some(0) => {
            let Expression::CallExpression(split_call) = unwrap_expr(&cm.object) else { return None };
            if member_method_name(&split_call.callee) != Some("split") || split_call.arguments.len() != 1 {
                return None;
            }
            let Expression::StaticMemberExpression(m) = unwrap_expr(&split_call.callee) else { return None };
            let Expression::Identifier(src_id) = unwrap_expr(&m.object) else { return None };
            let marker = eval_const_string(split_call.arguments[0].as_expression()?, local_strs, 0)?;
            Some((src_id.name.to_string(), marker))
        }
        _ => None,
    }
}

fn count_crlf_lines(s: &str) -> usize {
    let mut lines = 0usize;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\r' {
            if chars.peek() == Some(&'\n') {
                chars.next();
            }
            lines += 1;
        } else if c == '\n' {
            lines += 1;
        }
    }
    lines
}

fn try_extract_string_wrapper_helper(
    f: &FnDecl<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
) -> Option<StringWrapperHelper> {
    if f.params.is_empty() {
        return None;
    }
    let ret_expr = match f.body {
        FnBodyRef::Expr(e) => e,
        FnBodyRef::Block(stmts) => {
            let mut found = None;
            for s in stmts {
                if let Statement::ReturnStatement(r) = s
                    && let Some(arg) = &r.argument
                {
                    found = Some(arg);
                }
            }
            found?
        }
    };
    let param_names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
    let local_strs = cat.str_consts.clone();
    let mut pieces = Vec::new();
    let empty_helpers = BTreeMap::new();
    decompose_code_expr(ret_expr, &param_names, &local_strs, &empty_helpers, path, text, lines, &mut pieces, 0);
    let src_idx = locate_source_param(&pieces)?;
    let CodePiece::SourceParam(pname) = &pieces[src_idx] else { return None };
    let param_idx = param_names.iter().position(|n| n == pname)?;
    let fallback_site = make_site(path, text, lines, f.span, "source wrapper");
    let prefix_pieces = extract_prefix_pieces(&pieces[..src_idx], &fallback_site);
    if prefix_pieces.is_empty() {
        return None;
    }
    Some(StringWrapperHelper { param_idx, prefix_pieces })
}

// ---------------------------------------------------------------------------
// Cross-File Import Resolution (Direct + Barrel Re-Exports up to Depth 4)
// ---------------------------------------------------------------------------

fn resolve_all_imports(
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    catalogs: &BTreeMap<FileId, FileCatalog>,
) -> BTreeMap<FileId, ResolvedFileImports> {
    let mut out = BTreeMap::new();
    for (&fid, cat) in catalogs {
        let Some(text) = program.snapshot.text(&program.files[fid].path) else { continue };
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, text, SourceType::from_path(&cat.path).unwrap_or_default()).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let mut res_map = ResolvedFileImports::default();
        let file = &program.files[fid];
        let resolutions = &program.resolutions[fid];
        let mut spec_to_target: BTreeMap<&str, FileId> = BTreeMap::new();
        for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
            if imp.type_only {
                continue;
            }
            if let Resolution::File(target_path) = res
                && let Some(&tid) = path_to_id.get(target_path.as_str())
            {
                spec_to_target.insert(imp.specifier.as_str(), tid);
            }
        }
        for stmt in &parsed.program.body {
            let Statement::ImportDeclaration(imp) = stmt else { continue };
            let spec = imp.source.value.as_str().unwrap_or("");
            let Some(&target_id) = spec_to_target.get(spec) else { continue };
            let Some(specs) = &imp.specifiers else { continue };
            for s in specs {
                let (imported_name, local_name) = match s {
                    ImportDeclarationSpecifier::ImportSpecifier(named) => (named.imported.name().to_string(), named.local.name.to_string()),
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => ("default".to_string(), def.local.name.to_string()),
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => continue,
                };
                if let Some((origin_id, origin_local)) = follow_export_symbol(program, target_id, &imported_name, path_to_id, catalogs, 4)
                    && let Some(origin_cat) = catalogs.get(&origin_id)
                {
                    if let Some(sv) = origin_cat.str_consts.get(&origin_local) {
                        res_map.str_consts.insert(local_name.clone(), (sv.clone(), origin_cat.path.clone()));
                    }
                    if let Some(nv) = origin_cat.num_consts.get(&origin_local) {
                        res_map.num_consts.insert(local_name.clone(), (nv.clone(), origin_cat.path.clone()));
                    }
                    if let Some(cv) = origin_cat.calibrations.get(&origin_local) {
                        res_map.calibrations.insert(local_name.clone(), (cv.clone(), origin_cat.path.clone()));
                    }
                    if let Some(cf) = origin_cat.class_field_nums.get(&origin_local) {
                        res_map.class_field_nums.insert(local_name.clone(), (cf.clone(), origin_cat.path.clone()));
                    }
                    if let Some(wh) = origin_cat.wrapper_helpers.get(&origin_local) {
                        res_map.wrapper_helpers.insert(local_name.clone(), wh.clone());
                    }
                }
            }
        }
        out.insert(fid, res_map);
    }
    out
}

fn follow_export_symbol(
    program: &Program,
    file_id: FileId,
    export_name: &str,
    path_to_id: &BTreeMap<&str, FileId>,
    catalogs: &BTreeMap<FileId, FileCatalog>,
    depth: u8,
) -> Option<(FileId, String)> {
    if let Some(cat) = catalogs.get(&file_id)
        && let Some(local) = cat.exports.get(export_name)
        && (cat.str_consts.contains_key(local)
            || cat.num_consts.contains_key(local)
            || cat.calibrations.contains_key(local)
            || cat.class_field_nums.contains_key(local)
            || cat.wrapper_helpers.contains_key(local))
    {
        return Some((file_id, local.clone()));
    }
    if depth == 0 {
        return None;
    }
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for exp in &file.exports {
        if exp.name != export_name {
            continue;
        }
        if let ExportSource::Reexport { import, name } = &exp.source
            && let Some(Resolution::File(target_path)) = resolutions.get(*import)
            && let Some(&tid) = path_to_id.get(target_path.as_str())
        {
            return follow_export_symbol(program, tid, name.as_str(), path_to_id, catalogs, depth - 1);
        }
    }
    // Star re-exports (`export * from './inner'`).
    for &star_import in &file.stars {
        if let Some(Resolution::File(target_path)) = resolutions.get(star_import)
            && let Some(&tid) = path_to_id.get(target_path.as_str())
            && let Some(found) = follow_export_symbol(program, tid, export_name, path_to_id, catalogs, depth - 1)
        {
            return Some(found);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Pass 2: Module-Evaluation Wrappers & Stack-Frame Source-Map Rewriters
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn extract_file_entities(
    path: &str,
    text: &str,
    cat: &FileCatalog,
    imports: Option<&ResolvedFileImports>,
    seen_eval_keys: &mut BTreeSet<String>,
    seen_rewriter_keys: &mut BTreeSet<String>,
    evaluators: &mut Vec<WrapperEvaluatorIr>,
    rewriters: &mut Vec<StackRewriterIr>,
) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let stmts = &parsed.program.body;
    let fns = collect_file_functions(stmts);

    // Merge local and imported string/number constants & wrapper helpers.
    let mut str_consts = cat.str_consts.clone();
    let mut num_consts: BTreeMap<String, (NumConstVal, Option<String>)> =
        cat.num_consts.iter().map(|(k, v)| (k.clone(), (v.clone(), None))).collect();
    let mut calibrations: BTreeMap<String, (NumConstVal, Option<String>)> =
        cat.calibrations.iter().map(|(k, v)| (k.clone(), (v.clone(), None))).collect();
    let mut class_fields: BTreeMap<String, (BTreeMap<String, NumConstVal>, Option<String>)> =
        cat.class_field_nums.iter().map(|(k, v)| (k.clone(), (v.clone(), None))).collect();
    let mut wrapper_helpers = cat.wrapper_helpers.clone();

    if let Some(imp) = imports {
        for (k, (v, origin)) in &imp.str_consts {
            str_consts.entry(k.clone()).or_insert_with(|| v.clone());
            let _ = origin;
        }
        for (k, (v, origin)) in &imp.num_consts {
            num_consts.entry(k.clone()).or_insert_with(|| (v.clone(), Some(origin.clone())));
        }
        for (k, (v, origin)) in &imp.calibrations {
            calibrations.entry(k.clone()).or_insert_with(|| (v.clone(), Some(origin.clone())));
        }
        for (k, (v, origin)) in &imp.class_field_nums {
            class_fields.entry(k.clone()).or_insert_with(|| (v.clone(), Some(origin.clone())));
        }
        for (k, v) in &imp.wrapper_helpers {
            wrapper_helpers.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }

    // Track module-level `const x = new SomeClass()` instance -> class name mappings so
    // `evaluator.startOffset` resolves cleanly.
    let mut instance_classes: BTreeMap<String, String> = BTreeMap::new();
    for stmt in stmts {
        let var = match stmt {
            Statement::VariableDeclaration(v) => Some(v.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(v) => Some(v.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(v) = var {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && let Expression::NewExpression(ne) = unwrap_expr(init)
                    && let Expression::Identifier(cls_id) = unwrap_expr(&ne.callee)
                    && class_fields.contains_key(cls_id.name.as_str())
                {
                    instance_classes.insert(id.name.to_string(), cls_id.name.to_string());
                }
            }
        }
    }

    // Extract module-evaluation wrappers.
    let mut file_evaluators_added = 0usize;
    for f in &fns {
        if cat.calibrations.contains_key(&f.name) {
            continue;
        }
        let class_offsets = f.class_name.as_deref().and_then(|c| cat.class_field_nums.get(c));
        let (adv_line, adv_col, calib_site) = pick_advertised_offsets(class_offsets, &cat.num_consts);
        let found = extract_fn_evaluators(
            f,
            path,
            text,
            &lines,
            cat,
            &str_consts,
            &wrapper_helpers,
            adv_line.clone(),
            adv_col.clone(),
            calib_site.clone(),
        );
        for ev in found {
            if seen_eval_keys.insert(ev.key.clone()) {
                evaluators.push(ev);
                file_evaluators_added += 1;
            }
        }
    }

    // If no direct eval sink was found in this file, check exported pure string-wrapper helpers
    // that also advertise an offset constant (e.g. `wrapModule(code) { return "'use strict';" + code }`).
    if file_evaluators_added == 0 {
        let (adv_line, adv_col, calib_site) = pick_advertised_offsets(None, &cat.num_consts);
        if adv_line.is_some() || adv_col.is_some() {
            for f in &fns {
                if let Some(helper) = cat.wrapper_helpers.get(&f.name) {
                    let key = format!("{path}::{}", f.name);
                    if seen_eval_keys.insert(key.clone()) {
                        let opaque_reason = first_dynamic_or_oversized_reason(&helper.prefix_pieces);
                        evaluators.push(WrapperEvaluatorIr {
                            key,
                            path: path.to_string(),
                            source_digest: cat.digest.clone(),
                            name: f.name.clone(),
                            sink_kind: EvalSinkKind::SourceWrapper,
                            has_explicit_prefix: !helper.prefix_pieces.is_empty(),
                            prefix_pieces: helper.prefix_pieces.clone(),
                            advertised_line_offset: adv_line.clone(),
                            advertised_col_offset: adv_col.clone(),
                            explicit_maps: cat.explicit_maps.clone(),
                            eval_site: make_site(path, text, &lines, f.span, "source wrapper"),
                            calibration_site: calib_site.clone(),
                            opaque_reason,
                        });
                    }
                }
            }
        }
    }

    // Detect custom segment-lookup helpers in this file so rewriters calling them are recognized.
    let custom_lookup_helpers = detect_custom_lookup_helpers(&fns);

    // Collect same-file calls passing constant/imported offsets into rewriter functions.
    let caller_arg_overrides = collect_caller_offset_overrides(stmts, &num_consts, &calibrations, &class_fields, &instance_classes);

    // Extract stack-frame source-map rewriters.
    for f in &fns {
        if cat.calibrations.contains_key(&f.name) {
            continue;
        }
        if let Some(rw) = extract_fn_rewriter(
            f,
            path,
            text,
            &lines,
            cat,
            &num_consts,
            &calibrations,
            &class_fields,
            &instance_classes,
            &custom_lookup_helpers,
            &caller_arg_overrides,
        ) && seen_rewriter_keys.insert(rw.key.clone())
        {
            rewriters.push(rw);
        }
    }
}

fn pick_advertised_offsets(
    class_fields: Option<&BTreeMap<String, NumConstVal>>,
    module_nums: &BTreeMap<String, NumConstVal>,
) -> (Option<AdvertisedOffsetIr>, Option<AdvertisedOffsetIr>, Option<SourcemapSite>) {
    let mut line_off: Option<AdvertisedOffsetIr> = None;
    let mut col_off: Option<AdvertisedOffsetIr> = None;
    let mut calib_site: Option<SourcemapSite> = None;

    let mut inspect = |name: &str, val: &NumConstVal| {
        let lower = name.to_ascii_lowercase();
        let adv = val.to_advertised();
        if let NumConstVal::Exact { from_calibration: true, site, .. } | NumConstVal::Unmodeled { site, .. } = val
            && calib_site.is_none()
        {
            calib_site = Some(site.clone());
        }
        if lower.contains("col") && (lower.contains("off") || lower.contains("pad") || lower.contains("shift") || lower.contains("len")) {
            if col_off.is_none() {
                col_off = Some(adv);
            }
        } else if (lower.contains("line") || lower.contains("start") || lower.contains("pad") || lower.contains("off"))
            && line_off.is_none()
        {
            line_off = Some(adv);
        }
    };

    if let Some(fields) = class_fields {
        for (k, v) in fields {
            inspect(k, v);
        }
    }
    for (k, v) in module_nums {
        inspect(k, v);
    }
    // If there is exactly one numeric offset/calibration on the class and none matched a hint, use it as line offset.
    if line_off.is_none()
        && let Some(fields) = class_fields
        && fields.len() == 1
        && let Some((_, v)) = fields.iter().next()
    {
        if let NumConstVal::Exact { from_calibration: true, site, .. } | NumConstVal::Unmodeled { site, .. } = v {
            calib_site = Some(site.clone());
        }
        line_off = Some(v.to_advertised());
    }
    (line_off, col_off, calib_site)
}

// ---------------------------------------------------------------------------
// Evaluator Function Body Analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum CodePiece {
    Literal { value: String, site: SourcemapSite },
    SourceParam(String),
    Dynamic { reason: String, site: SourcemapSite },
}

#[allow(clippy::too_many_arguments)]
fn extract_fn_evaluators(
    f: &FnDecl<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    module_strs: &BTreeMap<String, StrConstVal>,
    wrapper_helpers: &BTreeMap<String, StringWrapperHelper>,
    adv_line: Option<AdvertisedOffsetIr>,
    adv_col: Option<AdvertisedOffsetIr>,
    calib_site: Option<SourcemapSite>,
) -> Vec<WrapperEvaluatorIr> {
    let mut local_strs = module_strs.clone();
    let mut local_pieces: BTreeMap<String, Vec<CodePiece>> = BTreeMap::new();
    let mut local_maps = cat.explicit_maps.clone();
    let param_names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
    let mut found = Vec::new();

    match f.body {
        FnBodyRef::Block(stmts) => {
            scan_eval_stmts(
                stmts,
                f,
                &param_names,
                path,
                text,
                lines,
                cat,
                wrapper_helpers,
                &mut local_strs,
                &mut local_pieces,
                &mut local_maps,
                &adv_line,
                &adv_col,
                &calib_site,
                &mut found,
            );
        }
        FnBodyRef::Expr(e) => {
            scan_eval_expr(
                e,
                f,
                &param_names,
                path,
                text,
                lines,
                cat,
                wrapper_helpers,
                &local_strs,
                &local_pieces,
                &local_maps,
                &adv_line,
                &adv_col,
                &calib_site,
                &mut found,
            );
        }
    }
    found
}

#[allow(clippy::too_many_arguments)]
fn scan_eval_stmts(
    stmts: &[Statement<'_>],
    f: &FnDecl<'_>,
    param_names: &[String],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    wrapper_helpers: &BTreeMap<String, StringWrapperHelper>,
    local_strs: &mut BTreeMap<String, StrConstVal>,
    local_pieces: &mut BTreeMap<String, Vec<CodePiece>>,
    local_maps: &mut Vec<ExplicitSourceMapIr>,
    adv_line: &Option<AdvertisedOffsetIr>,
    adv_col: &Option<AdvertisedOffsetIr>,
    calib_site: &Option<SourcemapSite>,
    found: &mut Vec<WrapperEvaluatorIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    scan_eval_expr(
                        init,
                        f,
                        param_names,
                        path,
                        text,
                        lines,
                        cat,
                        wrapper_helpers,
                        local_strs,
                        local_pieces,
                        local_maps,
                        adv_line,
                        adv_col,
                        calib_site,
                        found,
                    );
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        let name = id.name.to_string();
                        if let Some(s) = eval_const_string(init, local_strs, 0) {
                            if let Some(m) = extract_inline_data_url_map(&s, path, text, lines, d.span) {
                                local_maps.push(m);
                            }
                            local_strs
                                .insert(name, StrConstVal { value: s, site: make_site(path, text, lines, d.span, "prefix constant") });
                        } else if let Some(m) = extract_explicit_map_expr(init, path, text, lines) {
                            local_maps.push(m);
                        } else {
                            let mut pieces = Vec::new();
                            decompose_code_expr_with_locals(
                                init,
                                param_names,
                                local_strs,
                                local_pieces,
                                wrapper_helpers,
                                path,
                                text,
                                lines,
                                &mut pieces,
                                0,
                            );
                            if !pieces.is_empty() {
                                local_pieces.insert(name, pieces);
                            }
                        }
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                {
                    let name = id.name.to_string();
                    if a.operator == AssignmentOperator::Assign {
                        if let Some(s) = eval_const_string(&a.right, local_strs, 0) {
                            local_strs.insert(name, StrConstVal { value: s, site: make_site(path, text, lines, a.span, "prefix") });
                        } else {
                            let mut pieces = Vec::new();
                            decompose_code_expr_with_locals(
                                &a.right,
                                param_names,
                                local_strs,
                                local_pieces,
                                wrapper_helpers,
                                path,
                                text,
                                lines,
                                &mut pieces,
                                0,
                            );
                            if !pieces.is_empty() {
                                local_pieces.insert(name, pieces);
                            }
                        }
                    } else if a.operator == AssignmentOperator::Addition {
                        let mut pieces = local_pieces.get(&name).cloned().unwrap_or_else(|| {
                            if let Some(sv) = local_strs.get(&name) {
                                vec![CodePiece::Literal { value: sv.value.clone(), site: sv.site.clone() }]
                            } else if param_names.contains(&name) {
                                vec![CodePiece::SourceParam(name.clone())]
                            } else {
                                Vec::new()
                            }
                        });
                        decompose_code_expr_with_locals(
                            &a.right,
                            param_names,
                            local_strs,
                            local_pieces,
                            wrapper_helpers,
                            path,
                            text,
                            lines,
                            &mut pieces,
                            0,
                        );
                        local_strs.remove(&name);
                        local_pieces.insert(name, pieces);
                    }
                }
                scan_eval_expr(
                    &e.expression,
                    f,
                    param_names,
                    path,
                    text,
                    lines,
                    cat,
                    wrapper_helpers,
                    local_strs,
                    local_pieces,
                    local_maps,
                    adv_line,
                    adv_col,
                    calib_site,
                    found,
                );
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_eval_expr(
                        arg,
                        f,
                        param_names,
                        path,
                        text,
                        lines,
                        cat,
                        wrapper_helpers,
                        local_strs,
                        local_pieces,
                        local_maps,
                        adv_line,
                        adv_col,
                        calib_site,
                        found,
                    );
                }
            }
            Statement::BlockStatement(b) => {
                scan_eval_stmts(
                    &b.body,
                    f,
                    param_names,
                    path,
                    text,
                    lines,
                    cat,
                    wrapper_helpers,
                    local_strs,
                    local_pieces,
                    local_maps,
                    adv_line,
                    adv_col,
                    calib_site,
                    found,
                );
            }
            Statement::IfStatement(ifs) => {
                let mut then_strs = local_strs.clone();
                let mut then_pieces = local_pieces.clone();
                scan_eval_stmt_single(
                    &ifs.consequent,
                    f,
                    param_names,
                    path,
                    text,
                    lines,
                    cat,
                    wrapper_helpers,
                    &mut then_strs,
                    &mut then_pieces,
                    local_maps,
                    adv_line,
                    adv_col,
                    calib_site,
                    found,
                );
                if let Some(alt) = &ifs.alternate {
                    let mut else_strs = local_strs.clone();
                    let mut else_pieces = local_pieces.clone();
                    scan_eval_stmt_single(
                        alt,
                        f,
                        param_names,
                        path,
                        text,
                        lines,
                        cat,
                        wrapper_helpers,
                        &mut else_strs,
                        &mut else_pieces,
                        local_maps,
                        adv_line,
                        adv_col,
                        calib_site,
                        found,
                    );
                }
            }
            Statement::TryStatement(t) => {
                scan_eval_stmts(
                    &t.block.body,
                    f,
                    param_names,
                    path,
                    text,
                    lines,
                    cat,
                    wrapper_helpers,
                    local_strs,
                    local_pieces,
                    local_maps,
                    adv_line,
                    adv_col,
                    calib_site,
                    found,
                );
                if let Some(h) = &t.handler {
                    scan_eval_stmts(
                        &h.body.body,
                        f,
                        param_names,
                        path,
                        text,
                        lines,
                        cat,
                        wrapper_helpers,
                        local_strs,
                        local_pieces,
                        local_maps,
                        adv_line,
                        adv_col,
                        calib_site,
                        found,
                    );
                }
                if let Some(fin) = &t.finalizer {
                    scan_eval_stmts(
                        &fin.body,
                        f,
                        param_names,
                        path,
                        text,
                        lines,
                        cat,
                        wrapper_helpers,
                        local_strs,
                        local_pieces,
                        local_maps,
                        adv_line,
                        adv_col,
                        calib_site,
                        found,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_eval_stmt_single(
    stmt: &Statement<'_>,
    f: &FnDecl<'_>,
    param_names: &[String],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    wrapper_helpers: &BTreeMap<String, StringWrapperHelper>,
    local_strs: &mut BTreeMap<String, StrConstVal>,
    local_pieces: &mut BTreeMap<String, Vec<CodePiece>>,
    local_maps: &mut Vec<ExplicitSourceMapIr>,
    adv_line: &Option<AdvertisedOffsetIr>,
    adv_col: &Option<AdvertisedOffsetIr>,
    calib_site: &Option<SourcemapSite>,
    found: &mut Vec<WrapperEvaluatorIr>,
) {
    match stmt {
        Statement::BlockStatement(b) => scan_eval_stmts(
            &b.body,
            f,
            param_names,
            path,
            text,
            lines,
            cat,
            wrapper_helpers,
            local_strs,
            local_pieces,
            local_maps,
            adv_line,
            adv_col,
            calib_site,
            found,
        ),
        other => scan_eval_stmts(
            std::slice::from_ref(other),
            f,
            param_names,
            path,
            text,
            lines,
            cat,
            wrapper_helpers,
            local_strs,
            local_pieces,
            local_maps,
            adv_line,
            adv_col,
            calib_site,
            found,
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_eval_expr(
    expr: &Expression<'_>,
    f: &FnDecl<'_>,
    param_names: &[String],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    wrapper_helpers: &BTreeMap<String, StringWrapperHelper>,
    local_strs: &BTreeMap<String, StrConstVal>,
    local_pieces: &BTreeMap<String, Vec<CodePiece>>,
    local_maps: &[ExplicitSourceMapIr],
    adv_line: &Option<AdvertisedOffsetIr>,
    adv_col: &Option<AdvertisedOffsetIr>,
    calib_site: &Option<SourcemapSite>,
    found: &mut Vec<WrapperEvaluatorIr>,
) {
    let e = unwrap_expr(expr);
    if let Some((sink, body_expr, call_span)) = match_eval_sink(e, cat) {
        let mut pieces = Vec::new();
        decompose_code_expr_with_locals(
            body_expr,
            param_names,
            local_strs,
            local_pieces,
            wrapper_helpers,
            path,
            text,
            lines,
            &mut pieces,
            0,
        );
        if let Some(src_idx) = locate_source_param(&pieces) {
            let eval_site = make_site(path, text, lines, call_span, "module evaluation wrapper");
            let prefix_pieces = extract_prefix_pieces(&pieces[..src_idx], &eval_site);
            let has_explicit_prefix = !prefix_pieces.is_empty();
            let opaque_reason = first_dynamic_or_oversized_reason(&prefix_pieces);
            let key = format!("{path}::{}@{}:{}", f.name, eval_site.line, eval_site.column);
            found.push(WrapperEvaluatorIr {
                key,
                path: path.to_string(),
                source_digest: cat.digest.clone(),
                name: f.name.clone(),
                sink_kind: sink,
                prefix_pieces,
                has_explicit_prefix,
                advertised_line_offset: adv_line.clone(),
                advertised_col_offset: adv_col.clone(),
                explicit_maps: local_maps.to_vec(),
                eval_site,
                calibration_site: calib_site.clone(),
                opaque_reason,
            });
            return;
        }
    }

    match e {
        Expression::AwaitExpression(a) => scan_eval_expr(
            &a.argument,
            f,
            param_names,
            path,
            text,
            lines,
            cat,
            wrapper_helpers,
            local_strs,
            local_pieces,
            local_maps,
            adv_line,
            adv_col,
            calib_site,
            found,
        ),
        Expression::CallExpression(c) => {
            scan_eval_expr(
                &c.callee,
                f,
                param_names,
                path,
                text,
                lines,
                cat,
                wrapper_helpers,
                local_strs,
                local_pieces,
                local_maps,
                adv_line,
                adv_col,
                calib_site,
                found,
            );
            for arg in &c.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_eval_expr(
                        ae,
                        f,
                        param_names,
                        path,
                        text,
                        lines,
                        cat,
                        wrapper_helpers,
                        local_strs,
                        local_pieces,
                        local_maps,
                        adv_line,
                        adv_col,
                        calib_site,
                        found,
                    );
                }
            }
        }
        Expression::AssignmentExpression(a) => scan_eval_expr(
            &a.right,
            f,
            param_names,
            path,
            text,
            lines,
            cat,
            wrapper_helpers,
            local_strs,
            local_pieces,
            local_maps,
            adv_line,
            adv_col,
            calib_site,
            found,
        ),
        Expression::ConditionalExpression(c) => {
            scan_eval_expr(
                &c.consequent,
                f,
                param_names,
                path,
                text,
                lines,
                cat,
                wrapper_helpers,
                local_strs,
                local_pieces,
                local_maps,
                adv_line,
                adv_col,
                calib_site,
                found,
            );
            scan_eval_expr(
                &c.alternate,
                f,
                param_names,
                path,
                text,
                lines,
                cat,
                wrapper_helpers,
                local_strs,
                local_pieces,
                local_maps,
                adv_line,
                adv_col,
                calib_site,
                found,
            );
        }
        _ => {}
    }
}

fn match_eval_sink<'a>(expr: &'a Expression<'a>, cat: &FileCatalog) -> Option<(EvalSinkKind, &'a Expression<'a>, Span)> {
    match expr {
        Expression::NewExpression(n) => {
            let sink = resolve_sink_callee(&n.callee, cat)?;
            let body = match sink {
                EvalSinkKind::AsyncFunction | EvalSinkKind::Function => n.arguments.last()?.as_expression()?,
                EvalSinkKind::VmScript | EvalSinkKind::VmCompileFunction | EvalSinkKind::DirectEval | EvalSinkKind::SourceWrapper => {
                    n.arguments.first()?.as_expression()?
                }
            };
            Some((sink, body, n.span))
        }
        Expression::CallExpression(c) => {
            if let Some(sink) = resolve_sink_callee(&c.callee, cat) {
                let body = match sink {
                    EvalSinkKind::AsyncFunction | EvalSinkKind::Function => c.arguments.last()?.as_expression()?,
                    EvalSinkKind::VmScript | EvalSinkKind::VmCompileFunction | EvalSinkKind::DirectEval | EvalSinkKind::SourceWrapper => {
                        c.arguments.first()?.as_expression()?
                    }
                };
                return Some((sink, body, c.span));
            }
            // Indirect eval: `(0, eval)(wrapped)`
            if let Expression::SequenceExpression(seq) = unwrap_expr(&c.callee)
                && seq
                    .expressions
                    .last()
                    .is_some_and(|last| matches!(unwrap_expr(last), Expression::Identifier(id) if id.name.as_str() == "eval"))
            {
                let body = c.arguments.first()?.as_expression()?;
                return Some((EvalSinkKind::DirectEval, body, c.span));
            }
            None
        }
        _ => None,
    }
}

fn resolve_sink_callee(callee: &Expression<'_>, cat: &FileCatalog) -> Option<EvalSinkKind> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if name == "eval" {
                return Some(EvalSinkKind::DirectEval);
            }
            cat.sink_aliases.get(name).copied()
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && cat.vm_namespaces.contains(obj.name.as_str())
            {
                return match m.property.name.as_str() {
                    "runInThisContext" | "runInNewContext" | "runInContext" | "Script" => Some(EvalSinkKind::VmScript),
                    "compileFunction" => Some(EvalSinkKind::VmCompileFunction),
                    _ => None,
                };
            }
            detect_sink_alias_expr(callee)
        }
        other => detect_sink_alias_expr(other),
    }
}

#[allow(clippy::too_many_arguments)]
fn decompose_code_expr(
    expr: &Expression<'_>,
    param_names: &[String],
    local_strs: &BTreeMap<String, StrConstVal>,
    wrapper_helpers: &BTreeMap<String, StringWrapperHelper>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut Vec<CodePiece>,
    depth: u8,
) {
    let empty_locals = BTreeMap::new();
    decompose_code_expr_with_locals(expr, param_names, local_strs, &empty_locals, wrapper_helpers, path, text, lines, out, depth);
}

#[allow(clippy::too_many_arguments)]
fn decompose_code_expr_with_locals(
    expr: &Expression<'_>,
    param_names: &[String],
    local_strs: &BTreeMap<String, StrConstVal>,
    local_pieces: &BTreeMap<String, Vec<CodePiece>>,
    wrapper_helpers: &BTreeMap<String, StringWrapperHelper>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut Vec<CodePiece>,
    depth: u8,
) {
    if depth > 8 {
        out.push(CodePiece::Dynamic {
            reason: "wrapper concatenation exceeds recursion depth".to_string(),
            site: make_site(path, text, lines, expr.span(), "dynamic wrapper prefix"),
        });
        return;
    }
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => {
            if let Some(v) = s.value.as_str() {
                if !v.is_empty() {
                    out.push(CodePiece::Literal {
                        value: v.to_string(),
                        site: make_site(path, text, lines, s.span, "wrapper prefix literal"),
                    });
                }
            } else {
                out.push(CodePiece::Dynamic {
                    reason: "unpaired UTF-16 surrogate in string literal".to_string(),
                    site: make_site(path, text, lines, s.span, "surrogate literal"),
                });
            }
        }
        Expression::TemplateLiteral(tpl) => {
            for (i, q) in tpl.quasis.iter().enumerate() {
                let cooked = q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or("");
                if !cooked.is_empty() {
                    out.push(CodePiece::Literal {
                        value: cooked.to_string(),
                        site: make_site(path, text, lines, q.span, "wrapper template prefix"),
                    });
                }
                if let Some(e) = tpl.expressions.get(i) {
                    decompose_code_expr_with_locals(
                        e,
                        param_names,
                        local_strs,
                        local_pieces,
                        wrapper_helpers,
                        path,
                        text,
                        lines,
                        out,
                        depth + 1,
                    );
                }
            }
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            decompose_code_expr_with_locals(
                &b.left,
                param_names,
                local_strs,
                local_pieces,
                wrapper_helpers,
                path,
                text,
                lines,
                out,
                depth + 1,
            );
            decompose_code_expr_with_locals(
                &b.right,
                param_names,
                local_strs,
                local_pieces,
                wrapper_helpers,
                path,
                text,
                lines,
                out,
                depth + 1,
            );
        }
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(sv) = local_strs.get(name) {
                if !sv.value.is_empty() {
                    out.push(CodePiece::Literal { value: sv.value.clone(), site: sv.site.clone() });
                }
            } else if let Some(lp) = local_pieces.get(name) {
                out.extend(lp.iter().cloned());
            } else if param_names.iter().any(|p| p == name) {
                out.push(CodePiece::SourceParam(name.to_string()));
            } else {
                out.push(CodePiece::Dynamic {
                    reason: format!("dynamic non-constant prefix identifier `{name}`"),
                    site: make_site(path, text, lines, id.span, "dynamic prefix"),
                });
            }
        }
        Expression::StaticMemberExpression(m) => {
            if let Some(root) = expr_root_ident(&m.object)
                && param_names.iter().any(|p| p == &root)
            {
                out.push(CodePiece::SourceParam(format!("{root}.{}", m.property.name)));
            } else {
                out.push(CodePiece::Dynamic {
                    reason: format!("dynamic non-constant prefix member `.{}`", m.property.name),
                    site: make_site(path, text, lines, m.span, "dynamic prefix"),
                });
            }
        }
        Expression::CallExpression(c) => {
            // `[a, b, code].join(sep)`
            if member_method_name(&c.callee) == Some("join")
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && let Expression::ArrayExpression(arr) = unwrap_expr(&m.object)
            {
                let sep = c
                    .arguments
                    .first()
                    .and_then(|a| a.as_expression())
                    .and_then(|e| eval_const_string(e, local_strs, 0))
                    .unwrap_or_else(|| ",".to_string());
                for (idx, elem) in arr.elements.iter().enumerate() {
                    if idx > 0 && !sep.is_empty() {
                        out.push(CodePiece::Literal { value: sep.clone(), site: make_site(path, text, lines, c.span, "join separator") });
                    }
                    if let Some(el_expr) = array_elem_expr(elem) {
                        decompose_code_expr_with_locals(
                            el_expr,
                            param_names,
                            local_strs,
                            local_pieces,
                            wrapper_helpers,
                            path,
                            text,
                            lines,
                            out,
                            depth + 1,
                        );
                    }
                }
                return;
            }
            // `prefix.concat(code)`
            if member_method_name(&c.callee) == Some("concat")
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
            {
                decompose_code_expr_with_locals(
                    &m.object,
                    param_names,
                    local_strs,
                    local_pieces,
                    wrapper_helpers,
                    path,
                    text,
                    lines,
                    out,
                    depth + 1,
                );
                for arg in &c.arguments {
                    if let Some(ae) = arg.as_expression() {
                        decompose_code_expr_with_locals(
                            ae,
                            param_names,
                            local_strs,
                            local_pieces,
                            wrapper_helpers,
                            path,
                            text,
                            lines,
                            out,
                            depth + 1,
                        );
                    }
                }
                return;
            }
            // Local/imported string-wrapper helper `wrapCode(code)`
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && let Some(helper) = wrapper_helpers.get(id.name.as_str())
                && let Some(arg) = c.arguments.get(helper.param_idx).and_then(Argument::as_expression)
            {
                for pp in &helper.prefix_pieces {
                    match pp {
                        PrefixPieceIr::Literal { value, site } => {
                            out.push(CodePiece::Literal { value: value.clone(), site: site.clone() });
                        }
                        PrefixPieceIr::Dynamic { reason, site } => {
                            out.push(CodePiece::Dynamic { reason: reason.clone(), site: site.clone() });
                        }
                    }
                }
                decompose_code_expr_with_locals(
                    arg,
                    param_names,
                    local_strs,
                    local_pieces,
                    wrapper_helpers,
                    path,
                    text,
                    lines,
                    out,
                    depth + 1,
                );
                return;
            }
            out.push(CodePiece::Dynamic {
                reason: "dynamic non-constant prefix call expression".to_string(),
                site: make_site(path, text, lines, c.span, "dynamic prefix call"),
            });
        }
        other => {
            out.push(CodePiece::Dynamic {
                reason: "dynamic non-constant wrapper prefix expression".to_string(),
                site: make_site(path, text, lines, other.span(), "dynamic prefix"),
            });
        }
    }
}

fn is_trailing_suffix_literal(value: &str) -> bool {
    let trimmed = value.trim();
    trimmed.contains("sourceURL")
        || trimmed.contains("sourceMappingURL")
        || trimmed.starts_with('}')
        || trimmed.starts_with(')')
        || trimmed.starts_with("*/")
}

/// Locates the index of the wrapped module source parameter in `pieces`.
/// Earlier parameters not separated by a trailing suffix marker (e.g. `banner + code`)
/// are treated as dynamic prefixes before the module source.
fn locate_source_param(pieces: &[CodePiece]) -> Option<usize> {
    let param_indices: Vec<usize> =
        pieces.iter().enumerate().filter_map(|(i, p)| matches!(p, CodePiece::SourceParam(_)).then_some(i)).collect();
    let mut current = *param_indices.first()?;
    for &next_idx in &param_indices[1..] {
        let separated_by_suffix = pieces[current + 1..next_idx]
            .iter()
            .any(|p| matches!(p, CodePiece::Literal { value, .. } if is_trailing_suffix_literal(value)));
        if separated_by_suffix {
            break;
        }
        current = next_idx;
    }
    Some(current)
}

fn extract_prefix_pieces(before_source: &[CodePiece], fallback_site: &SourcemapSite) -> Vec<PrefixPieceIr> {
    let mut out = Vec::new();
    for piece in before_source {
        match piece {
            CodePiece::Literal { value, site } => {
                out.push(PrefixPieceIr::Literal { value: value.clone(), site: site.clone() });
            }
            CodePiece::Dynamic { reason, site } => {
                out.push(PrefixPieceIr::Dynamic { reason: reason.clone(), site: site.clone() });
            }
            CodePiece::SourceParam(name) => {
                out.push(PrefixPieceIr::Dynamic {
                    reason: format!("dynamic non-constant prefix parameter `{name}`"),
                    site: fallback_site.clone(),
                });
            }
        }
    }
    out
}

fn first_dynamic_or_oversized_reason(prefix_pieces: &[PrefixPieceIr]) -> Option<String> {
    let mut total_bytes = 0usize;
    for piece in prefix_pieces {
        match piece {
            PrefixPieceIr::Dynamic { reason, .. } => return Some(reason.clone()),
            PrefixPieceIr::Literal { value, .. } => {
                total_bytes = total_bytes.saturating_add(value.len());
                if total_bytes > MAX_GENERATED_BYTES {
                    return Some(format!("wrapper prefix text exceeds {MAX_GENERATED_BYTES}-byte cap"));
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Stack-Frame / Source-Map Rewriter Extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum SymSlot {
    Var(String),
    Member(String, String),
    Index(String, i64),
}

impl SymSlot {
    fn label(&self) -> String {
        match self {
            Self::Var(v) => v.clone(),
            Self::Member(o, p) => format!("{o}.{p}"),
            Self::Index(o, i) => format!("{o}[{i}]"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SymCoord {
    Slot(SymSlot),
    Const(i64),
    Add(Box<SymCoord>, Box<SymCoord>),
    Sub(Box<SymCoord>, Box<SymCoord>),
    Max(Box<SymCoord>, Box<SymCoord>),
    Min(Box<SymCoord>, Box<SymCoord>),
    Cond { lhs: Box<SymCoord>, op: CmpOp, rhs: Box<SymCoord>, then_branch: Box<SymCoord>, else_branch: Box<SymCoord> },
    Opaque(String),
}

struct RewriterCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    num_consts: &'a BTreeMap<String, (NumConstVal, Option<String>)>,
    calibrations: &'a BTreeMap<String, (NumConstVal, Option<String>)>,
    class_fields: &'a BTreeMap<String, (BTreeMap<String, NumConstVal>, Option<String>)>,
    custom_lookup_helpers: &'a BTreeMap<String, LookupApiKind>,
    linked_paths: BTreeSet<String>,
    offset_site: Option<SourcemapSite>,
}

struct FoundLookup {
    kind: LookupApiKind,
    raw_line: SymCoord,
    raw_col: SymCoord,
    lookup_site: SourcemapSite,
}

#[allow(clippy::too_many_arguments)]
fn extract_fn_rewriter(
    f: &FnDecl<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    cat: &FileCatalog,
    num_consts: &BTreeMap<String, (NumConstVal, Option<String>)>,
    calibrations: &BTreeMap<String, (NumConstVal, Option<String>)>,
    class_fields: &BTreeMap<String, (BTreeMap<String, NumConstVal>, Option<String>)>,
    instance_classes: &BTreeMap<String, String>,
    custom_lookup_helpers: &BTreeMap<String, LookupApiKind>,
    caller_arg_overrides: &BTreeMap<(String, usize), (NumConstVal, Option<String>)>,
) -> Option<StackRewriterIr> {
    let mut ctx = RewriterCtx {
        path,
        text,
        lines,
        num_consts,
        calibrations,
        class_fields,
        custom_lookup_helpers,
        linked_paths: BTreeSet::new(),
        offset_site: None,
    };

    let mut env: BTreeMap<String, SymCoord> = BTreeMap::new();
    let mut local_instances = instance_classes.clone();

    // Seed parameters (with default values or caller-supplied constant/imported offset overrides).
    for (idx, param) in f.params.iter().enumerate() {
        if let Some((val, origin)) = caller_arg_overrides.get(&(f.name.clone(), idx)) {
            if let Some(orig) = origin {
                ctx.linked_paths.insert(orig.clone());
            }
            match val {
                NumConstVal::Exact { value, site, .. } => {
                    ctx.offset_site = Some(site.clone());
                    env.insert(param.name.clone(), SymCoord::Const(*value));
                }
                NumConstVal::Unmodeled { reason, site } => {
                    ctx.offset_site = Some(site.clone());
                    env.insert(param.name.clone(), SymCoord::Opaque(reason.clone()));
                }
            }
        } else if let Some(def_expr) = param.default_expr {
            let lowered = lower_sym_coord(def_expr, &env, &local_instances, &mut ctx, 0);
            if matches!(lowered, SymCoord::Const(_) | SymCoord::Opaque(_)) {
                ctx.offset_site.get_or_insert_with(|| make_site(path, text, lines, param.span, "default offset parameter"));
            }
            env.insert(param.name.clone(), lowered);
        } else {
            env.insert(param.name.clone(), SymCoord::Slot(SymSlot::Var(param.name.clone())));
        }
    }

    let mut lookups = Vec::new();
    let mut local_maps = cat.explicit_maps.clone();
    match f.body {
        FnBodyRef::Block(stmts) => {
            scan_rewriter_stmts(stmts, &mut env, &mut local_instances, &mut local_maps, &mut ctx, &mut lookups);
        }
        FnBodyRef::Expr(e) => {
            scan_rewriter_expr(e, &env, &local_instances, &mut ctx, &mut lookups);
        }
    }

    let lookup = lookups.into_iter().next()?;
    let (line_expr, col_expr, opaque_reason) = finalize_coord_pair(&lookup.raw_line, &lookup.raw_col);
    let key = format!("{path}::{}@{}:{}", f.name, lookup.lookup_site.line, lookup.lookup_site.column);
    Some(StackRewriterIr {
        key,
        path: path.to_string(),
        source_digest: cat.digest.clone(),
        name: f.name.clone(),
        lookup_kind: lookup.kind,
        line_expr,
        col_expr,
        linked_evaluator_paths: ctx.linked_paths.into_iter().collect(),
        explicit_maps: local_maps,
        rewriter_site: make_site(path, text, lines, f.span, "stack-frame source-map rewriter"),
        lookup_site: lookup.lookup_site,
        offset_site: ctx.offset_site,
        opaque_reason,
    })
}

fn scan_rewriter_stmts(
    stmts: &[Statement<'_>],
    env: &mut BTreeMap<String, SymCoord>,
    local_instances: &mut BTreeMap<String, String>,
    local_maps: &mut Vec<ExplicitSourceMapIr>,
    ctx: &mut RewriterCtx<'_>,
    lookups: &mut Vec<FoundLookup>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    scan_rewriter_expr(init, env, local_instances, ctx, lookups);
                    if let Some(m) = extract_explicit_map_expr(init, ctx.path, ctx.text, ctx.lines) {
                        local_maps.push(m);
                    }
                    bind_pattern_coord(&d.id, init, env, local_instances, ctx);
                }
            }
            Statement::ExpressionStatement(e) => {
                let expr = unwrap_expr(&e.expression);
                if let Expression::AssignmentExpression(a) = expr
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                {
                    let name = id.name.to_string();
                    let rhs = lower_sym_coord(&a.right, env, local_instances, ctx, 0);
                    match a.operator {
                        AssignmentOperator::Assign => {
                            env.insert(name, rhs);
                        }
                        AssignmentOperator::Addition => {
                            let prev = env.get(&name).cloned().unwrap_or_else(|| SymCoord::Slot(SymSlot::Var(name.clone())));
                            env.insert(name, SymCoord::Add(Box::new(prev), Box::new(rhs)));
                        }
                        AssignmentOperator::Subtraction => {
                            let prev = env.get(&name).cloned().unwrap_or_else(|| SymCoord::Slot(SymSlot::Var(name.clone())));
                            env.insert(name, SymCoord::Sub(Box::new(prev), Box::new(rhs)));
                        }
                        _ => {}
                    }
                }
                scan_rewriter_expr(expr, env, local_instances, ctx, lookups);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_rewriter_expr(arg, env, local_instances, ctx, lookups);
                }
            }
            Statement::BlockStatement(b) => {
                scan_rewriter_stmts(&b.body, env, local_instances, local_maps, ctx, lookups);
            }
            Statement::IfStatement(ifs) => {
                let mut then_env = env.clone();
                let mut then_inst = local_instances.clone();
                scan_rewriter_stmt_single(&ifs.consequent, &mut then_env, &mut then_inst, local_maps, ctx, lookups);

                let mut else_env = env.clone();
                let mut else_inst = local_instances.clone();
                if let Some(alt) = &ifs.alternate {
                    scan_rewriter_stmt_single(alt, &mut else_env, &mut else_inst, local_maps, ctx, lookups);
                }

                if let Some((lhs, op, rhs)) = lower_condition(&ifs.test, env, local_instances, ctx) {
                    let mut modified_keys: BTreeSet<String> = BTreeSet::new();
                    for (k, v) in &then_env {
                        if env.get(k) != Some(v) {
                            modified_keys.insert(k.clone());
                        }
                    }
                    for (k, v) in &else_env {
                        if env.get(k) != Some(v) {
                            modified_keys.insert(k.clone());
                        }
                    }
                    for k in modified_keys {
                        let tv = then_env.get(&k).cloned().unwrap_or_else(|| SymCoord::Slot(SymSlot::Var(k.clone())));
                        let ev = else_env.get(&k).cloned().unwrap_or_else(|| SymCoord::Slot(SymSlot::Var(k.clone())));
                        if tv != ev {
                            env.insert(
                                k,
                                SymCoord::Cond {
                                    lhs: Box::new(lhs.clone()),
                                    op,
                                    rhs: Box::new(rhs.clone()),
                                    then_branch: Box::new(tv),
                                    else_branch: Box::new(ev),
                                },
                            );
                        }
                    }
                }
            }
            Statement::ForOfStatement(fof) => {
                let mut body_env = env.clone();
                scan_rewriter_stmt_single(&fof.body, &mut body_env, local_instances, local_maps, ctx, lookups);
            }
            Statement::ForStatement(f) => {
                let mut body_env = env.clone();
                scan_rewriter_stmt_single(&f.body, &mut body_env, local_instances, local_maps, ctx, lookups);
            }
            Statement::WhileStatement(w) => {
                let mut body_env = env.clone();
                scan_rewriter_stmt_single(&w.body, &mut body_env, local_instances, local_maps, ctx, lookups);
            }
            Statement::TryStatement(t) => {
                scan_rewriter_stmts(&t.block.body, env, local_instances, local_maps, ctx, lookups);
                if let Some(h) = &t.handler {
                    scan_rewriter_stmts(&h.body.body, env, local_instances, local_maps, ctx, lookups);
                }
            }
            _ => {}
        }
    }
}

fn scan_rewriter_stmt_single(
    stmt: &Statement<'_>,
    env: &mut BTreeMap<String, SymCoord>,
    local_instances: &mut BTreeMap<String, String>,
    local_maps: &mut Vec<ExplicitSourceMapIr>,
    ctx: &mut RewriterCtx<'_>,
    lookups: &mut Vec<FoundLookup>,
) {
    match stmt {
        Statement::BlockStatement(b) => scan_rewriter_stmts(&b.body, env, local_instances, local_maps, ctx, lookups),
        other => scan_rewriter_stmts(std::slice::from_ref(other), env, local_instances, local_maps, ctx, lookups),
    }
}

fn bind_pattern_coord(
    pat: &BindingPattern<'_>,
    init: &Expression<'_>,
    env: &mut BTreeMap<String, SymCoord>,
    local_instances: &mut BTreeMap<String, String>,
    ctx: &mut RewriterCtx<'_>,
) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            let name = id.name.to_string();
            if let Expression::NewExpression(ne) = unwrap_expr(init)
                && let Expression::Identifier(cls_id) = unwrap_expr(&ne.callee)
                && ctx.class_fields.contains_key(cls_id.name.as_str())
            {
                local_instances.insert(name.clone(), cls_id.name.to_string());
                return;
            }
            let lowered = lower_sym_coord(init, env, local_instances, ctx, 0);
            env.insert(name, lowered);
        }
        BindingPattern::ObjectPattern(obj) => {
            let base = expr_root_ident(init).unwrap_or_else(|| "frame".to_string());
            for prop in &obj.properties {
                if let Some(key_name) = prop_key_name(&prop.key)
                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                {
                    env.insert(id.name.to_string(), SymCoord::Slot(SymSlot::Member(base.clone(), key_name.to_string())));
                }
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            let base = expr_root_ident(init).unwrap_or_else(|| "match".to_string());
            for (idx, elem) in arr.elements.iter().enumerate() {
                if let Some(BindingPattern::BindingIdentifier(id)) = elem.as_binding_pattern() {
                    env.insert(id.name.to_string(), SymCoord::Slot(SymSlot::Index(base.clone(), idx as i64)));
                }
            }
        }
        _ => {}
    }
}

fn scan_rewriter_expr(
    expr: &Expression<'_>,
    env: &BTreeMap<String, SymCoord>,
    local_instances: &BTreeMap<String, String>,
    ctx: &mut RewriterCtx<'_>,
    lookups: &mut Vec<FoundLookup>,
) {
    let e = unwrap_expr(expr);
    if let Expression::CallExpression(call) = e {
        if let Some(found) = try_match_lookup_call(call, env, local_instances, ctx) {
            lookups.push(found);
        }
        scan_rewriter_expr(&call.callee, env, local_instances, ctx, lookups);
        for arg in &call.arguments {
            let Some(ae) = arg.as_expression() else { continue };
            // Descend into callback closures like `.map((line) => ...)` or `.replace(re, (_, f, l, c) => ...)`.
            match unwrap_expr(ae) {
                Expression::ArrowFunctionExpression(arrow) => {
                    let mut cb_env = env.clone();
                    for p in extract_params(&arrow.params) {
                        cb_env.insert(p.name.clone(), SymCoord::Slot(SymSlot::Var(p.name)));
                    }
                    let mut cb_inst = local_instances.clone();
                    let mut cb_maps = Vec::new();
                    match arrow_body_ref(&arrow.body) {
                        FnBodyRef::Block(stmts) => {
                            scan_rewriter_stmts(stmts, &mut cb_env, &mut cb_inst, &mut cb_maps, ctx, lookups);
                        }
                        FnBodyRef::Expr(body_e) => scan_rewriter_expr(body_e, &cb_env, &cb_inst, ctx, lookups),
                    }
                }
                Expression::FunctionExpression(fe) => {
                    if let Some(body) = &fe.body {
                        let mut cb_env = env.clone();
                        for p in extract_params(&fe.params) {
                            cb_env.insert(p.name.clone(), SymCoord::Slot(SymSlot::Var(p.name)));
                        }
                        let mut cb_inst = local_instances.clone();
                        let mut cb_maps = Vec::new();
                        scan_rewriter_stmts(&body.statements, &mut cb_env, &mut cb_inst, &mut cb_maps, ctx, lookups);
                    }
                }
                other => scan_rewriter_expr(other, env, local_instances, ctx, lookups),
            }
        }
        return;
    }

    match e {
        Expression::StaticMemberExpression(m) => scan_rewriter_expr(&m.object, env, local_instances, ctx, lookups),
        Expression::ConditionalExpression(c) => {
            scan_rewriter_expr(&c.consequent, env, local_instances, ctx, lookups);
            scan_rewriter_expr(&c.alternate, env, local_instances, ctx, lookups);
        }
        Expression::LogicalExpression(l) => {
            scan_rewriter_expr(&l.left, env, local_instances, ctx, lookups);
            scan_rewriter_expr(&l.right, env, local_instances, ctx, lookups);
        }
        Expression::AwaitExpression(a) => scan_rewriter_expr(&a.argument, env, local_instances, ctx, lookups),
        Expression::ChainExpression(ch) => {
            if let ChainElement::CallExpression(call) = &ch.expression {
                if let Some(found) = try_match_lookup_call(call, env, local_instances, ctx) {
                    lookups.push(found);
                }
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        scan_rewriter_expr(ae, env, local_instances, ctx, lookups);
                    }
                }
            }
        }
        _ => {}
    }
}

fn try_match_lookup_call(
    call: &CallExpression<'_>,
    env: &BTreeMap<String, SymCoord>,
    local_instances: &BTreeMap<String, String>,
    ctx: &mut RewriterCtx<'_>,
) -> Option<FoundLookup> {
    let callee_name = match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    };

    // 1. Standard ECMA-426 / `originalPositionFor(map, { line, column })` or `map.originalPositionFor({ line, column })`
    if callee_name == Some("originalPositionFor") {
        for arg in &call.arguments {
            let Some(ae) = arg.as_expression() else { continue };
            if let Some((l_expr, c_expr)) = extract_line_col_object(ae) {
                let raw_line = lower_sym_coord(l_expr, env, local_instances, ctx, 0);
                let raw_col = lower_sym_coord(c_expr, env, local_instances, ctx, 0);
                return Some(FoundLookup {
                    kind: LookupApiKind::OriginalPositionFor,
                    raw_line,
                    raw_col,
                    lookup_site: make_site(ctx.path, ctx.text, ctx.lines, call.span, "source-map originalPositionFor lookup"),
                });
            }
        }
    }

    // 2. Node `SourceMap.prototype.findEntry(lineOffset, columnOffset)` (0-based line, 0-based col)
    if callee_name == Some("findEntry") && call.arguments.len() >= 2 {
        let l_expr = call.arguments[0].as_expression()?;
        let c_expr = call.arguments[1].as_expression()?;
        let raw_line = lower_sym_coord(l_expr, env, local_instances, ctx, 0);
        let raw_col = lower_sym_coord(c_expr, env, local_instances, ctx, 0);
        return Some(FoundLookup {
            kind: LookupApiKind::FindEntry,
            raw_line,
            raw_col,
            lookup_site: make_site(ctx.path, ctx.text, ctx.lines, call.span, "source-map findEntry lookup"),
        });
    }

    // 3. Same-file custom segment-lookup helper (alpha-renamed pure JS segment lookup).
    if let Some(cname) = callee_name
        && let Some(&kind) = ctx.custom_lookup_helpers.get(cname)
    {
        for arg in &call.arguments {
            let Some(ae) = arg.as_expression() else { continue };
            if let Some((l_expr, c_expr)) = extract_line_col_object(ae) {
                let raw_line = lower_sym_coord(l_expr, env, local_instances, ctx, 0);
                let raw_col = lower_sym_coord(c_expr, env, local_instances, ctx, 0);
                return Some(FoundLookup {
                    kind,
                    raw_line,
                    raw_col,
                    lookup_site: make_site(ctx.path, ctx.text, ctx.lines, call.span, "segment lookup call"),
                });
            }
        }
        if call.arguments.len() >= 3 {
            let l_expr = call.arguments[1].as_expression()?;
            let c_expr = call.arguments[2].as_expression()?;
            let raw_line = lower_sym_coord(l_expr, env, local_instances, ctx, 0);
            let raw_col = lower_sym_coord(c_expr, env, local_instances, ctx, 0);
            return Some(FoundLookup {
                kind,
                raw_line,
                raw_col,
                lookup_site: make_site(ctx.path, ctx.text, ctx.lines, call.span, "segment lookup call"),
            });
        }
    }

    // 4. Generic `{ line: ..., column: ... }` lookup when an imported/local offset constant is already
    //    referenced in the line/column expression (survives renaming `originalPositionFor`).
    for arg in &call.arguments {
        let Some(ae) = arg.as_expression() else { continue };
        if let Some((l_expr, c_expr)) = extract_line_col_object(ae) {
            let prev_links = ctx.linked_paths.len();
            let raw_line = lower_sym_coord(l_expr, env, local_instances, ctx, 0);
            let raw_col = lower_sym_coord(c_expr, env, local_instances, ctx, 0);
            let used_linked = ctx.linked_paths.len() > prev_links;
            let has_line_adjust = matches!(raw_line, SymCoord::Sub(_, _) | SymCoord::Add(_, _));
            let has_col_adjust = matches!(raw_col, SymCoord::Sub(_, _) | SymCoord::Cond { .. } | SymCoord::Max(_, _));
            if used_linked || (has_line_adjust && has_col_adjust && call.arguments.len() <= 2) {
                return Some(FoundLookup {
                    kind: LookupApiKind::OriginalPositionFor,
                    raw_line,
                    raw_col,
                    lookup_site: make_site(ctx.path, ctx.text, ctx.lines, call.span, "source-map coordinate lookup"),
                });
            }
        }
    }

    None
}

fn extract_line_col_object<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a Expression<'a>)> {
    let Expression::ObjectExpression(obj) = unwrap_expr(expr) else { return None };
    let mut line_expr = None;
    let mut col_expr = None;
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        match prop_key_name(&p.key) {
            Some("line") => line_expr = Some(&p.value),
            Some("column" | "col") => col_expr = Some(&p.value),
            _ => {}
        }
    }
    Some((line_expr?, col_expr?))
}

/// Detects helper functions in the same file that perform a `<=` segment lookup over a lines/segments table.
fn detect_custom_lookup_helpers(fns: &[FnDecl<'_>]) -> BTreeMap<String, LookupApiKind> {
    let mut out = BTreeMap::new();
    for f in fns {
        let mut has_le_cmp = false;
        let mut subtracts_one_for_line = false;
        if let FnBodyRef::Block(stmts) = f.body {
            inspect_lookup_helper_stmts(stmts, &mut has_le_cmp, &mut subtracts_one_for_line);
        }
        if has_le_cmp {
            out.insert(f.name.clone(), LookupApiKind::CustomSegmentLookup { line_one_based: subtracts_one_for_line, col_one_based: false });
        }
    }
    out
}

fn inspect_lookup_helper_stmts(stmts: &[Statement<'_>], has_le_cmp: &mut bool, subtracts_one_for_line: &mut bool) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        inspect_lookup_helper_expr(init, has_le_cmp, subtracts_one_for_line);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                inspect_lookup_helper_expr(&ifs.test, has_le_cmp, subtracts_one_for_line);
                if let Statement::BlockStatement(b) = &ifs.consequent {
                    inspect_lookup_helper_stmts(&b.body, has_le_cmp, subtracts_one_for_line);
                }
                if let Some(Statement::BlockStatement(b)) = &ifs.alternate {
                    inspect_lookup_helper_stmts(&b.body, has_le_cmp, subtracts_one_for_line);
                }
            }
            Statement::ForOfStatement(fof) => {
                if let Statement::BlockStatement(b) = &fof.body {
                    inspect_lookup_helper_stmts(&b.body, has_le_cmp, subtracts_one_for_line);
                }
            }
            Statement::ForStatement(f) => {
                if let Statement::BlockStatement(b) = &f.body {
                    inspect_lookup_helper_stmts(&b.body, has_le_cmp, subtracts_one_for_line);
                }
            }
            Statement::WhileStatement(w) => {
                if let Statement::BlockStatement(b) = &w.body {
                    inspect_lookup_helper_stmts(&b.body, has_le_cmp, subtracts_one_for_line);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_lookup_helper_expr(arg, has_le_cmp, subtracts_one_for_line);
                }
            }
            _ => {}
        }
    }
}

fn inspect_lookup_helper_expr(expr: &Expression<'_>, has_le_cmp: &mut bool, subtracts_one_for_line: &mut bool) {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            if matches!(b.operator, BinaryOperator::LessEqualThan | BinaryOperator::GreaterEqualThan)
                && (expr_mentions_segment_col(&b.left) || expr_mentions_segment_col(&b.right))
            {
                *has_le_cmp = true;
            }
            inspect_lookup_helper_expr(&b.left, has_le_cmp, subtracts_one_for_line);
            inspect_lookup_helper_expr(&b.right, has_le_cmp, subtracts_one_for_line);
        }
        Expression::ComputedMemberExpression(cm) => {
            if let Expression::BinaryExpression(b) = unwrap_expr(&cm.expression)
                && b.operator == BinaryOperator::Subtraction
                && exact_int_lit(&b.right) == Some(1)
            {
                *subtracts_one_for_line = true;
            }
            inspect_lookup_helper_expr(&cm.object, has_le_cmp, subtracts_one_for_line);
        }
        Expression::CallExpression(c) => {
            inspect_lookup_helper_expr(&c.callee, has_le_cmp, subtracts_one_for_line);
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    inspect_lookup_helper_expr(ae, has_le_cmp, subtracts_one_for_line);
                }
            }
        }
        _ => {}
    }
}

fn expr_mentions_segment_col(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => {
            let p = m.property.name.as_str().to_ascii_lowercase();
            p.contains("col") || p.contains("gen")
        }
        Expression::ComputedMemberExpression(cm) => exact_int_lit(&cm.expression) == Some(0),
        _ => false,
    }
}

fn collect_caller_offset_overrides(
    stmts: &[Statement<'_>],
    num_consts: &BTreeMap<String, (NumConstVal, Option<String>)>,
    calibrations: &BTreeMap<String, (NumConstVal, Option<String>)>,
    class_fields: &BTreeMap<String, (BTreeMap<String, NumConstVal>, Option<String>)>,
    instance_classes: &BTreeMap<String, String>,
) -> BTreeMap<(String, usize), (NumConstVal, Option<String>)> {
    let mut out = BTreeMap::new();
    for stmt in stmts {
        if let Statement::ExpressionStatement(e) = stmt {
            scan_call_overrides(&e.expression, num_consts, calibrations, class_fields, instance_classes, &mut out);
        }
    }
    out
}

fn scan_call_overrides(
    expr: &Expression<'_>,
    num_consts: &BTreeMap<String, (NumConstVal, Option<String>)>,
    calibrations: &BTreeMap<String, (NumConstVal, Option<String>)>,
    class_fields: &BTreeMap<String, (BTreeMap<String, NumConstVal>, Option<String>)>,
    instance_classes: &BTreeMap<String, String>,
    out: &mut BTreeMap<(String, usize), (NumConstVal, Option<String>)>,
) {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Expression::Identifier(callee) = unwrap_expr(&call.callee)
    {
        for (idx, arg) in call.arguments.iter().enumerate() {
            let Some(ae) = arg.as_expression() else { continue };
            if let Some(resolved) = resolve_static_offset_arg(ae, num_consts, calibrations, class_fields, instance_classes) {
                out.entry((callee.name.to_string(), idx)).or_insert(resolved);
            }
        }
    }
}

fn resolve_static_offset_arg(
    expr: &Expression<'_>,
    num_consts: &BTreeMap<String, (NumConstVal, Option<String>)>,
    calibrations: &BTreeMap<String, (NumConstVal, Option<String>)>,
    class_fields: &BTreeMap<String, (BTreeMap<String, NumConstVal>, Option<String>)>,
    instance_classes: &BTreeMap<String, String>,
) -> Option<(NumConstVal, Option<String>)> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => num_consts.get(id.name.as_str()).cloned(),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                let cls_name = instance_classes.get(obj.name.as_str()).map(String::as_str).unwrap_or(obj.name.as_str());
                if let Some((fields, origin)) = class_fields.get(cls_name)
                    && let Some(val) = fields.get(m.property.name.as_str())
                {
                    return Some((val.clone(), origin.clone()));
                }
            }
            None
        }
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && let Some(cv) = calibrations.get(id.name.as_str())
            {
                return Some(cv.clone());
            }
            None
        }
        _ => None,
    }
}

fn lower_sym_coord(
    expr: &Expression<'_>,
    env: &BTreeMap<String, SymCoord>,
    local_instances: &BTreeMap<String, String>,
    ctx: &mut RewriterCtx<'_>,
    depth: u8,
) -> SymCoord {
    if depth > 12 {
        return SymCoord::Opaque("coordinate expression exceeds recursion depth".to_string());
    }
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 => SymCoord::Const(n.value as i64),
        Expression::UnaryExpression(u) => match u.operator {
            UnaryOperator::UnaryNegation => match lower_sym_coord(&u.argument, env, local_instances, ctx, depth + 1) {
                SymCoord::Const(v) => SymCoord::Const(-v),
                other => SymCoord::Sub(Box::new(SymCoord::Const(0)), Box::new(other)),
            },
            UnaryOperator::UnaryPlus => lower_sym_coord(&u.argument, env, local_instances, ctx, depth + 1),
            _ => SymCoord::Opaque("unsupported unary operator in coordinate expression".to_string()),
        },
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(bound) = env.get(name) {
                return bound.clone();
            }
            if let Some((val, origin)) = ctx.num_consts.get(name) {
                if let Some(orig) = origin {
                    ctx.linked_paths.insert(orig.clone());
                }
                return match val {
                    NumConstVal::Exact { value, site, .. } => {
                        ctx.offset_site.get_or_insert_with(|| site.clone());
                        SymCoord::Const(*value)
                    }
                    NumConstVal::Unmodeled { reason, site } => {
                        ctx.offset_site.get_or_insert_with(|| site.clone());
                        SymCoord::Opaque(reason.clone())
                    }
                };
            }
            SymCoord::Slot(SymSlot::Var(name.to_string()))
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
                let cls_name = local_instances.get(obj.name.as_str()).map(String::as_str).unwrap_or(obj.name.as_str());
                if let Some((fields, origin)) = ctx.class_fields.get(cls_name)
                    && let Some(val) = fields.get(m.property.name.as_str())
                {
                    if let Some(orig) = origin {
                        ctx.linked_paths.insert(orig.clone());
                    }
                    return match val {
                        NumConstVal::Exact { value, site, .. } => {
                            ctx.offset_site.get_or_insert_with(|| site.clone());
                            SymCoord::Const(*value)
                        }
                        NumConstVal::Unmodeled { reason, site } => {
                            ctx.offset_site.get_or_insert_with(|| site.clone());
                            SymCoord::Opaque(reason.clone())
                        }
                    };
                }
                return SymCoord::Slot(SymSlot::Member(obj.name.to_string(), m.property.name.to_string()));
            }
            // `new Evaluator().startOffset`
            if let Expression::NewExpression(ne) = unwrap_expr(&m.object)
                && let Expression::Identifier(cls_id) = unwrap_expr(&ne.callee)
                && let Some((fields, origin)) = ctx.class_fields.get(cls_id.name.as_str())
                && let Some(val) = fields.get(m.property.name.as_str())
            {
                if let Some(orig) = origin {
                    ctx.linked_paths.insert(orig.clone());
                }
                return match val {
                    NumConstVal::Exact { value, site, .. } => {
                        ctx.offset_site.get_or_insert_with(|| site.clone());
                        SymCoord::Const(*value)
                    }
                    NumConstVal::Unmodeled { reason, site } => {
                        ctx.offset_site.get_or_insert_with(|| site.clone());
                        SymCoord::Opaque(reason.clone())
                    }
                };
            }
            SymCoord::Opaque(format!("unmodeled member access `.{}` in coordinate expression", m.property.name))
        }
        Expression::ComputedMemberExpression(cm) => {
            if let Some(base) = expr_root_ident(&cm.object)
                && let Some(idx) = exact_int_lit(&cm.expression)
            {
                return SymCoord::Slot(SymSlot::Index(base, idx));
            }
            SymCoord::Opaque("unmodeled computed index in coordinate expression".to_string())
        }
        Expression::BinaryExpression(b) => {
            let l = lower_sym_coord(&b.left, env, local_instances, ctx, depth + 1);
            let r = lower_sym_coord(&b.right, env, local_instances, ctx, depth + 1);
            match b.operator {
                BinaryOperator::Addition => match (l, r) {
                    (SymCoord::Const(a), SymCoord::Const(c)) => SymCoord::Const(a.saturating_add(c)),
                    (l, r) => SymCoord::Add(Box::new(l), Box::new(r)),
                },
                BinaryOperator::Subtraction => match (l, r) {
                    (SymCoord::Const(a), SymCoord::Const(c)) => SymCoord::Const(a.saturating_sub(c)),
                    (l, r) => SymCoord::Sub(Box::new(l), Box::new(r)),
                },
                _ => SymCoord::Opaque("unmodeled binary operator in coordinate expression".to_string()),
            }
        }
        Expression::ConditionalExpression(c) => {
            if let Some((lhs, op, rhs)) = lower_condition(&c.test, env, local_instances, ctx) {
                let t = lower_sym_coord(&c.consequent, env, local_instances, ctx, depth + 1);
                let e = lower_sym_coord(&c.alternate, env, local_instances, ctx, depth + 1);
                SymCoord::Cond { lhs: Box::new(lhs), op, rhs: Box::new(rhs), then_branch: Box::new(t), else_branch: Box::new(e) }
            } else {
                SymCoord::Opaque("unmodeled conditional test in coordinate expression".to_string())
            }
        }
        Expression::CallExpression(c) => {
            // Transparent numeric coercions: `Number(x)`, `parseInt(x, 10)`, `Number.parseInt(x, 10)`
            if is_numeric_coercion_call(c)
                && let Some(arg0) = c.arguments.first().and_then(Argument::as_expression)
            {
                return lower_sym_coord(arg0, env, local_instances, ctx, depth + 1);
            }
            // `Math.max(a, b)` / `Math.min(a, b)`
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Math")
                && c.arguments.len() == 2
                && let (Some(a0), Some(a1)) = (c.arguments[0].as_expression(), c.arguments[1].as_expression())
            {
                let l = lower_sym_coord(a0, env, local_instances, ctx, depth + 1);
                let r = lower_sym_coord(a1, env, local_instances, ctx, depth + 1);
                match m.property.name.as_str() {
                    "max" => return SymCoord::Max(Box::new(l), Box::new(r)),
                    "min" => return SymCoord::Min(Box::new(l), Box::new(r)),
                    _ => {}
                }
            }
            // Known local/imported calibration function call
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && let Some((val, origin)) = ctx.calibrations.get(id.name.as_str())
            {
                if let Some(orig) = origin {
                    ctx.linked_paths.insert(orig.clone());
                }
                return match val {
                    NumConstVal::Exact { value, site, .. } => {
                        ctx.offset_site.get_or_insert_with(|| site.clone());
                        SymCoord::Const(*value)
                    }
                    NumConstVal::Unmodeled { reason, site } => {
                        ctx.offset_site.get_or_insert_with(|| site.clone());
                        SymCoord::Opaque(reason.clone())
                    }
                };
            }
            SymCoord::Opaque("unmodeled runtime call in coordinate adjustment".to_string())
        }
        _ => SymCoord::Opaque("unmodeled expression in coordinate adjustment".to_string()),
    }
}

fn is_numeric_coercion_call(c: &CallExpression<'_>) -> bool {
    match unwrap_expr(&c.callee) {
        Expression::Identifier(id) => matches!(id.name.as_str(), "Number" | "parseInt" | "parseFloat"),
        Expression::StaticMemberExpression(m) => {
            matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Number")
                && matches!(m.property.name.as_str(), "parseInt" | "parseFloat")
        }
        _ => false,
    }
}

fn lower_condition(
    expr: &Expression<'_>,
    env: &BTreeMap<String, SymCoord>,
    local_instances: &BTreeMap<String, String>,
    ctx: &mut RewriterCtx<'_>,
) -> Option<(SymCoord, CmpOp, SymCoord)> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    let op = match b.operator {
        BinaryOperator::StrictEquality | BinaryOperator::Equality => CmpOp::Eq,
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => CmpOp::Neq,
        BinaryOperator::LessThan => CmpOp::Lt,
        BinaryOperator::LessEqualThan => CmpOp::Le,
        BinaryOperator::GreaterThan => CmpOp::Gt,
        BinaryOperator::GreaterEqualThan => CmpOp::Ge,
        _ => return None,
    };
    let lhs = lower_sym_coord(&b.left, env, local_instances, ctx, 0);
    let rhs = lower_sym_coord(&b.right, env, local_instances, ctx, 0);
    Some((lhs, op, rhs))
}

fn finalize_coord_pair(raw_line: &SymCoord, raw_col: &SymCoord) -> (CoordExpr, CoordExpr, Option<String>) {
    let mut line_slots = Vec::new();
    collect_slots_in_order(raw_line, &mut line_slots);
    let line_slot = line_slots.first().cloned();

    let mut col_slots = Vec::new();
    collect_slots_in_order(raw_col, &mut col_slots);
    let col_slot = col_slots.into_iter().find(|s| line_slot.as_ref() != Some(s));

    let mut opaque = None;
    let line_expr = substitute_slots(raw_line, line_slot.as_ref(), col_slot.as_ref(), &mut opaque);
    let col_expr = substitute_slots(raw_col, line_slot.as_ref(), col_slot.as_ref(), &mut opaque);
    (line_expr, col_expr, opaque)
}

fn collect_slots_in_order(coord: &SymCoord, out: &mut Vec<SymSlot>) {
    match coord {
        SymCoord::Slot(s) => {
            if !out.contains(s) {
                out.push(s.clone());
            }
        }
        SymCoord::Add(a, b) | SymCoord::Sub(a, b) | SymCoord::Max(a, b) | SymCoord::Min(a, b) => {
            collect_slots_in_order(a, out);
            collect_slots_in_order(b, out);
        }
        SymCoord::Cond { lhs, rhs, then_branch, else_branch, .. } => {
            collect_slots_in_order(lhs, out);
            collect_slots_in_order(rhs, out);
            collect_slots_in_order(then_branch, out);
            collect_slots_in_order(else_branch, out);
        }
        SymCoord::Const(_) | SymCoord::Opaque(_) => {}
    }
}

fn substitute_slots(
    coord: &SymCoord,
    line_slot: Option<&SymSlot>,
    col_slot: Option<&SymSlot>,
    first_opaque: &mut Option<String>,
) -> CoordExpr {
    match coord {
        SymCoord::Slot(s) => {
            if line_slot == Some(s) {
                CoordExpr::StackLine
            } else if col_slot == Some(s) {
                CoordExpr::StackCol
            } else {
                let reason = format!("unresolved dynamic offset `{}`", s.label());
                first_opaque.get_or_insert_with(|| reason.clone());
                CoordExpr::Opaque(reason)
            }
        }
        SymCoord::Const(v) => CoordExpr::Const(*v),
        SymCoord::Add(a, b) => CoordExpr::Add(
            Box::new(substitute_slots(a, line_slot, col_slot, first_opaque)),
            Box::new(substitute_slots(b, line_slot, col_slot, first_opaque)),
        ),
        SymCoord::Sub(a, b) => CoordExpr::Sub(
            Box::new(substitute_slots(a, line_slot, col_slot, first_opaque)),
            Box::new(substitute_slots(b, line_slot, col_slot, first_opaque)),
        ),
        SymCoord::Max(a, b) => CoordExpr::Max(
            Box::new(substitute_slots(a, line_slot, col_slot, first_opaque)),
            Box::new(substitute_slots(b, line_slot, col_slot, first_opaque)),
        ),
        SymCoord::Min(a, b) => CoordExpr::Min(
            Box::new(substitute_slots(a, line_slot, col_slot, first_opaque)),
            Box::new(substitute_slots(b, line_slot, col_slot, first_opaque)),
        ),
        SymCoord::Cond { lhs, op, rhs, then_branch, else_branch } => CoordExpr::Cond {
            lhs: Box::new(substitute_slots(lhs, line_slot, col_slot, first_opaque)),
            op: *op,
            rhs: Box::new(substitute_slots(rhs, line_slot, col_slot, first_opaque)),
            then_branch: Box::new(substitute_slots(then_branch, line_slot, col_slot, first_opaque)),
            else_branch: Box::new(substitute_slots(else_branch, line_slot, col_slot, first_opaque)),
        },
        SymCoord::Opaque(r) => {
            first_opaque.get_or_insert_with(|| r.clone());
            CoordExpr::Opaque(r.clone())
        }
    }
}

// ---------------------------------------------------------------------------
// Explicit Source-Map Extraction (Literal v3 Map & Data URLs)
// ---------------------------------------------------------------------------

fn extract_explicit_map_expr(expr: &Expression<'_>, path: &str, text: &str, lines: &LineIndex<'_>) -> Option<ExplicitSourceMapIr> {
    let Expression::ObjectExpression(obj) = unwrap_expr(expr) else { return None };
    let mut version_three = false;
    let mut mappings: Option<String> = None;
    let mut sources: Vec<String> = Vec::new();
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        match prop_key_name(&p.key) {
            Some("version") => {
                if exact_int_lit(&p.value) == Some(3) {
                    version_three = true;
                }
            }
            Some("mappings") => {
                if let Some(s) = string_literal(&p.value) {
                    mappings = Some(s.to_string());
                }
            }
            Some("sources") => {
                if let Expression::ArrayExpression(arr) = unwrap_expr(&p.value) {
                    for el in &arr.elements {
                        if let Some(ae) = array_elem_expr(el)
                            && let Some(s) = string_literal(ae)
                        {
                            sources.push(s.to_string());
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if version_three && let Some(m) = mappings {
        if sources.is_empty() {
            sources.push("source.ts".to_string());
        }
        return Some(ExplicitSourceMapIr::Vlq {
            sources,
            mappings: m,
            site: make_site(path, text, lines, obj.span, "explicit source map literal"),
        });
    }
    None
}

fn extract_inline_data_url_map(s: &str, path: &str, text: &str, lines: &LineIndex<'_>, span: Span) -> Option<ExplicitSourceMapIr> {
    let marker = "sourceMappingURL=data:application/json;";
    let idx = s.find(marker)?;
    let rest = &s[idx + marker.len()..];
    let b64_marker = "base64,";
    let b64_idx = rest.find(b64_marker)?;
    let b64 = rest[b64_idx + b64_marker.len()..].split_whitespace().next()?;
    use base64::{Engine as _, engine::general_purpose::STANDARD};
    let decoded = STANDARD.decode(b64).ok()?;
    let json: serde_json::Value = serde_json::from_slice(&decoded).ok()?;
    if json.get("version").and_then(|v| v.as_u64()) != Some(3) {
        return None;
    }
    let mappings = json.get("mappings").and_then(|v| v.as_str())?.to_string();
    let mut sources: Vec<String> = json
        .get("sources")
        .and_then(|v| v.as_array())
        .map(|arr| arr.iter().filter_map(|v| v.as_str().map(str::to_string)).collect())
        .unwrap_or_default();
    if sources.is_empty() {
        sources.push("source.ts".to_string());
    }
    Some(ExplicitSourceMapIr::Vlq { sources, mappings, site: make_site(path, text, lines, span, "inline data-URL source map") })
}

// ---------------------------------------------------------------------------
// Constant Evaluators & AST Utilities
// ---------------------------------------------------------------------------

fn eval_const_string(expr: &Expression<'_>, consts: &BTreeMap<String, StrConstVal>, depth: u8) -> Option<String> {
    if depth > 8 {
        return None;
    }
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(tpl) => {
            let mut out = String::new();
            for (i, q) in tpl.quasis.iter().enumerate() {
                out.push_str(q.value.cooked.as_ref().and_then(|c| c.as_str())?);
                if let Some(e) = tpl.expressions.get(i) {
                    out.push_str(&eval_const_string(e, consts, depth + 1)?);
                }
            }
            Some(out)
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            let mut out = eval_const_string(&b.left, consts, depth + 1)?;
            out.push_str(&eval_const_string(&b.right, consts, depth + 1)?);
            Some(out)
        }
        Expression::Identifier(id) => consts.get(id.name.as_str()).map(|v| v.value.clone()),
        _ => None,
    }
}

fn eval_const_int(
    expr: &Expression<'_>,
    nums: &BTreeMap<String, NumConstVal>,
    calibs: &BTreeMap<String, NumConstVal>,
    depth: u8,
) -> Option<NumConstVal> {
    if depth > 8 {
        return None;
    }
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 => Some(NumConstVal::Exact {
            value: n.value as i64,
            from_calibration: false,
            site: SourcemapSite { path: String::new(), line: 0, column: 0, label: String::new(), excerpt: String::new() },
        }),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            match eval_const_int(&u.argument, nums, calibs, depth + 1)? {
                NumConstVal::Exact { value, from_calibration, site } => Some(NumConstVal::Exact { value: -value, from_calibration, site }),
                u => Some(u),
            }
        }
        Expression::Identifier(id) => nums.get(id.name.as_str()).cloned(),
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee) {
                return calibs.get(id.name.as_str()).cloned();
            }
            None
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Addition | BinaryOperator::Subtraction) => {
            let l = eval_const_int(&b.left, nums, calibs, depth + 1)?;
            let r = eval_const_int(&b.right, nums, calibs, depth + 1)?;
            match (l, r) {
                (NumConstVal::Unmodeled { reason, site }, _) | (_, NumConstVal::Unmodeled { reason, site }) => {
                    Some(NumConstVal::Unmodeled { reason, site })
                }
                (
                    NumConstVal::Exact { value: lv, from_calibration: lc, site },
                    NumConstVal::Exact { value: rv, from_calibration: rc, .. },
                ) => {
                    let value = if b.operator == BinaryOperator::Addition { lv.saturating_add(rv) } else { lv.saturating_sub(rv) };
                    Some(NumConstVal::Exact { value, from_calibration: lc || rc, site })
                }
            }
        }
        _ => None,
    }
}

fn is_unmodeled_offset_call(expr: &Expression<'_>, calibs: &BTreeMap<String, NumConstVal>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee) {
                !calibs.contains_key(id.name.as_str())
            } else {
                true
            }
        }
        Expression::BinaryExpression(b) => is_unmodeled_offset_call(&b.left, calibs) || is_unmodeled_offset_call(&b.right, calibs),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Function Collection Helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum FnBodyRef<'a> {
    Block(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

#[derive(Clone)]
struct ParamInfo<'a> {
    name: String,
    default_expr: Option<&'a Expression<'a>>,
    span: Span,
}

#[derive(Clone)]
struct FnDecl<'a> {
    name: String,
    class_name: Option<String>,
    params: Vec<ParamInfo<'a>>,
    body: FnBodyRef<'a>,
    span: Span,
}

fn collect_file_functions<'a>(stmts: &'a [Statement<'a>]) -> Vec<FnDecl<'a>> {
    let mut out = Vec::new();
    for stmt in stmts {
        match stmt {
            Statement::ExportDeclaration(e) => collect_decl_fns(&e.declaration, &mut out),
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "anonymous".to_string());
                    out.push(FnDecl {
                        name,
                        class_name: None,
                        params: extract_params(&f.params),
                        body: FnBodyRef::Block(&body.statements),
                        span: f.span,
                    });
                }
            }
            Statement::VariableDeclaration(v) => collect_var_fns(v, &mut out),
            Statement::ClassDeclaration(c) => collect_class_fns(c, &mut out),
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "default".to_string());
                        out.push(FnDecl {
                            name,
                            class_name: None,
                            params: extract_params(&f.params),
                            body: FnBodyRef::Block(&body.statements),
                            span: f.span,
                        });
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    out.push(FnDecl {
                        name: "default".to_string(),
                        class_name: None,
                        params: extract_params(&a.params),
                        body: arrow_body_ref(&a.body),
                        span: a.span,
                    });
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => collect_class_fns(c, &mut out),
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn collect_decl_fns<'a>(decl: &'a Declaration<'a>, out: &mut Vec<FnDecl<'a>>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "anonymous".to_string());
                out.push(FnDecl {
                    name,
                    class_name: None,
                    params: extract_params(&f.params),
                    body: FnBodyRef::Block(&body.statements),
                    span: f.span,
                });
            }
        }
        Declaration::VariableDeclaration(v) => collect_var_fns(v, out),
        Declaration::ClassDeclaration(c) => collect_class_fns(c, out),
        _ => {}
    }
}

fn collect_var_fns<'a>(var: &'a VariableDeclaration<'a>, out: &mut Vec<FnDecl<'a>>) {
    for d in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.to_string();
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                out.push(FnDecl { name, class_name: None, params: extract_params(&a.params), body: arrow_body_ref(&a.body), span: d.span })
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    out.push(FnDecl {
                        name,
                        class_name: None,
                        params: extract_params(&f.params),
                        body: FnBodyRef::Block(&body.statements),
                        span: d.span,
                    });
                }
            }
            _ => {}
        }
    }
}

fn collect_class_fns<'a>(cls: &'a Class<'a>, out: &mut Vec<FnDecl<'a>>) {
    let cls_name = cls.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "default".to_string());
    for elem in &cls.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        if m.kind != MethodDefinitionKind::Method {
            continue;
        }
        let Some(m_name) = prop_key_name(&m.key) else { continue };
        let Some(body) = &m.value.body else { continue };
        out.push(FnDecl {
            name: format!("{cls_name}.{m_name}"),
            class_name: Some(cls_name.clone()),
            params: extract_params(&m.value.params),
            body: FnBodyRef::Block(&body.statements),
            span: m.span,
        });
    }
}

fn extract_params<'a>(params: &'a oxc_ast::ast::FormalParameters<'a>) -> Vec<ParamInfo<'a>> {
    params.items.iter().enumerate().map(|(i, p)| extract_param(p, i)).collect()
}

fn extract_param<'a>(p: &'a FormalParameter<'a>, idx: usize) -> ParamInfo<'a> {
    let init = p.initializer.as_deref();
    match &p.pattern {
        BindingPattern::BindingIdentifier(id) => ParamInfo { name: id.name.to_string(), default_expr: init, span: p.span },
        BindingPattern::AssignmentPattern(ap) => {
            let name = match &ap.left {
                BindingPattern::BindingIdentifier(id) => id.name.to_string(),
                _ => format!("__param_{idx}"),
            };
            ParamInfo { name, default_expr: init.or(Some(&ap.right)), span: p.span }
        }
        _ => ParamInfo { name: format!("__param_{idx}"), default_expr: init, span: p.span },
    }
}

fn arrow_body_ref<'a>(body: &'a ArrowFunctionBody<'a>) -> FnBodyRef<'a> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => FnBodyRef::Block(&b.statements),
        other => other.as_expression().map(FnBodyRef::Expr).unwrap_or(FnBodyRef::Block(&[])),
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            _ => return expr,
        }
    }
}

fn prop_key_name<'a>(key: &'a PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn member_method_name<'a>(callee: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    }
}

fn string_literal<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn exact_int_lit(expr: &Expression<'_>) -> Option<i64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 => Some(n.value as i64),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => exact_int_lit(&u.argument).map(|v| -v),
        _ => None,
    }
}

fn expr_root_ident(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
        Expression::CallExpression(c) => expr_root_ident(&c.callee),
        _ => None,
    }
}

fn array_elem_expr<'a>(elem: &'a ArrayExpressionElement<'a>) -> Option<&'a Expression<'a>> {
    elem.as_expression()
}

fn source_digest(text: &str) -> String {
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: &str) -> SourcemapSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    SourcemapSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.to_string(), excerpt: trim_excerpt(raw, 260) }
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let trimmed = raw.trim();
    if trimmed.chars().count() <= max_chars {
        return trimmed.to_string();
    }
    let mut out: String = trimmed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}
