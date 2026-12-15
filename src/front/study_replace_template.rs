//! Front-end Oxc AST extractor for `replacement-template-drift`: infers literal transport
//! contracts where a serialized value (`JSON.stringify(...)`) flows into `String.prototype.replace`
//! / `replaceAll` paired with a consumer initializer or host template string. All Oxc inspection
//! stays here; `src/study/replace_template.rs` operates exclusively on the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, CallExpression, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, LogicalOperator, ObjectPropertyKind, PropertyKey, RegExpFlags,
    Statement, TSType, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_WORDS: usize = 4_096;
pub const MAX_SUBSTITUTIONS: usize = 8;
pub const MAX_OUTPUT_BYTES: usize = 65_536;

const MAX_RESOLVE_DEPTH: usize = 8;
const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/replace_template.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ReplaceTemplateSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreTransform {
    /// `s.split(needle).join(replacement)` — exact literal split/join.
    SplitJoin { needle: String, replacement: String },
    /// `s.replace(pat, rep)` or `s.replaceAll(pat, rep)` with a literal string or simple literal regex.
    Replace { needle: String, replacement: String, global: bool, replacement_is_callback: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReplacementKind {
    /// Raw serialized string passed directly (e.g., `JSON.stringify(val)`).
    RawString,
    /// Serialized string with explicit string pre-transforms (e.g., `.replace(...)` or `.split().join()`).
    TransformedString,
    /// Factory returns a callback `() => serialized`, but caller eagerly invokes it (`rep()` or `factory(val)()`).
    EagerFactoryCall,
    /// Safe callback `() => serialized`, `function() { return serialized; }`, or un-invoked factory returning one.
    SafeCallback,
}

impl ReplacementKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RawString => "raw-string",
            Self::TransformedString => "transformed-string",
            Self::EagerFactoryCall => "eager-factory-call",
            Self::SafeCallback => "callback",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueDomain {
    /// Path or general string domain admitting `$`, `&`, `'`, `a`, `1`, `/`.
    PathString,
    /// Statically guaranteed not to contain `$` (numeric, boolean, dollar-free constant, `encodeURIComponent`, or `$` guard).
    DollarFree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaceTemplateCaseIr {
    pub path: String,
    pub source_digest: String,
    pub consumer_digest: Option<(String, String)>,
    pub normalizer_digest: Option<(String, String)>,
    pub fn_name: String,
    pub token: String,
    pub host: String,
    pub global: bool,
    pub kind: ReplacementKind,
    pub pre_transforms: Vec<PreTransform>,
    pub domain: ValueDomain,
    pub replace_site: ReplaceTemplateSite,
    pub consumer_site: Option<ReplaceTemplateSite>,
    pub serialize_site: Option<ReplaceTemplateSite>,
    pub normalizer_site: Option<ReplaceTemplateSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReplaceTemplateProgramIr {
    pub cases: Vec<ReplaceTemplateCaseIr>,
}

// ---------------------------------------------------------------------------
// Internal Extraction Data
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ImportTarget {
    File { target: FileId, exported_name: String },
    External,
}

#[derive(Debug, Clone)]
enum HelperSummary {
    /// `function f(v) { const j = JSON.stringify(v); return () => j; }`
    ReturnsCallback {
        param_index: usize,
        pre_transforms: Vec<PreTransform>,
        serialize_site: ReplaceTemplateSite,
        unknown_reasons: Vec<String>,
    },
    /// `function f(v) { return JSON.stringify(v); }` (with optional pre-transforms)
    ReturnsSerializedString {
        param_index: usize,
        pre_transforms: Vec<PreTransform>,
        serialize_site: ReplaceTemplateSite,
        unknown_reasons: Vec<String>,
    },
    /// `function f(s) { return s.replace(/\$/g, '$$$$'); }`
    StringTransform { param_index: usize, pre_transforms: Vec<PreTransform>, unknown_reasons: Vec<String> },
    /// Function known to return a normalized/general string (e.g., `new URL(base, ...).pathname`).
    ReturnsPathString { normalizer_site: Option<ReplaceTemplateSite> },
    /// Function known to return a dollar-free value (e.g., `encodeURIComponent(s)` or number/boolean).
    ReturnsDollarFree,
}

#[derive(Debug, Clone)]
struct ConsumerInitializer {
    path: String,
    digest: String,
    host: String,
    site: ReplaceTemplateSite,
}

#[derive(Debug, Clone)]
struct UrlNormalizerInfo {
    path: String,
    digest: String,
    subject_names: BTreeSet<String>,
    site: ReplaceTemplateSite,
}

#[derive(Debug, Clone, Default)]
struct FileSummary {
    digest: String,
    imports: BTreeMap<String, ImportTarget>,
    ns_imports: BTreeMap<String, FileId>,
    exports_map: BTreeMap<String, String>,
    helpers: BTreeMap<String, HelperSummary>,
    const_strings: BTreeMap<String, (String, ReplaceTemplateSite)>,
    symbol_replace_names: BTreeSet<String>,
    field_types: BTreeMap<String, DomainTypeHint>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DomainTypeHint {
    String,
    DollarFree,
    Uncertain,
}

#[derive(Debug, Clone)]
struct LiteralRegexInfo {
    literal: Option<String>,
    global: bool,
    case_insensitive: bool,
    has_capture_groups: bool,
    has_named_captures: bool,
}

#[derive(Debug, Clone)]
enum PatternInfo {
    Literal { token: String, global: bool },
    Blocked { token: Option<String>, global: bool, reason: String },
    IntentionalCapture,
}

#[derive(Debug, Clone)]
struct TracedReplacement {
    kind: ReplacementKind,
    pre_transforms: Vec<PreTransform>,
    arg_domain: ValueDomain,
    arg_prop_name: Option<String>,
    serialize_site: Option<ReplaceTemplateSite>,
    normalizer_site: Option<ReplaceTemplateSite>,
    unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts all literal-transport `String.prototype.replace`/`replaceAll` contracts across `program`.
pub fn extract_program(program: &Program) -> ReplaceTemplateProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut prod_files: Vec<(FileId, &str, &str)> = Vec::new();
    let mut any_replace = false;
    let mut any_stringify = false;

    for (idx, file) in program.files.iter().enumerate() {
        let fid: FileId = idx;
        path_to_id.insert(file.path.as_str(), fid);
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if text.contains(".replace(") || text.contains(".replaceAll(") {
            any_replace = true;
        }
        if text.contains("JSON.stringify") {
            any_stringify = true;
        }
        prod_files.push((fid, file.path.as_str(), text));
    }

    if !any_replace || !any_stringify {
        return ReplaceTemplateProgramIr::default();
    }

    // Pass 1: Summarize files that define helpers, exports, types, string constants, or URL normalizers.
    let mut summaries: BTreeMap<FileId, FileSummary> = BTreeMap::new();
    let mut normalizers: Vec<UrlNormalizerInfo> = Vec::new();
    let mut producer_files: Vec<(FileId, &str, &str)> = Vec::new();

    for &(fid, path, text) in &prod_files {
        let has_replace = text.contains(".replace(") || text.contains(".replaceAll(");
        let has_helper_signal = text.contains("JSON.stringify")
            || text.contains("Symbol.replace")
            || text.contains("encodeURI")
            || text.contains("new URL")
            || text.contains(".split(")
            || has_replace;
        if has_replace {
            producer_files.push((fid, path, text));
        }
        if !has_helper_signal {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let digest = digest_text(text);
        let summary = build_file_summary(program, fid, path, text, &lines, &digest, &parsed.program.body, &path_to_id);
        collect_url_normalizers(path, text, &lines, &digest, &parsed.program.body, &mut normalizers);
        summaries.insert(fid, summary);
    }

    // Pass 2: Extract raw replacement sites (with serialized arguments) from producer files.
    let mut raw_cases: Vec<(FileId, ReplaceTemplateCaseIr, Option<String>)> = Vec::new();
    let mut candidate_tokens: BTreeSet<String> = BTreeSet::new();

    for &(fid, path, text) in &producer_files {
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let digest = summaries.get(&fid).map(|s| s.digest.clone()).unwrap_or_else(|| digest_text(text));
        let extracted = extract_producer_file(fid, path, text, &lines, &digest, &parsed.program.body, &summaries);
        for (case, prop_name) in extracted {
            if !case.token.is_empty() {
                candidate_tokens.insert(case.token.clone());
            }
            raw_cases.push((fid, case, prop_name));
        }
    }

    if raw_cases.is_empty() {
        return ReplaceTemplateProgramIr::default();
    }

    // Pass 3: Collect consumer initializers across all production files mentioning any candidate token.
    let mut consumers_by_token: BTreeMap<String, Vec<ConsumerInitializer>> = BTreeMap::new();
    if !candidate_tokens.is_empty() {
        for &(_fid, path, text) in &prod_files {
            let matching_tokens: Vec<&str> = candidate_tokens.iter().map(String::as_str).filter(|t| text.contains(*t)).collect();
            if matching_tokens.is_empty() {
                continue;
            }
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(path).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            let lines = LineIndex::new(text);
            let digest = digest_text(text);
            collect_consumer_initializers(path, text, &lines, &digest, &parsed.program.body, &matching_tokens, &mut consumers_by_token);
        }
    }

    for list in consumers_by_token.values_mut() {
        list.sort_by(|a, b| {
            a.path.cmp(&b.path).then_with(|| a.site.line.cmp(&b.site.line)).then_with(|| a.site.column.cmp(&b.site.column))
        });
    }
    normalizers
        .sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.site.line.cmp(&b.site.line)).then_with(|| a.site.column.cmp(&b.site.column)));

    // Pass 4: Pair each producer case with its consumer initializer (if not already paired with a template string)
    // and attach matching URL normalizer evidence.
    let mut final_cases: Vec<ReplaceTemplateCaseIr> = Vec::new();
    for (_fid, mut case, prop_name) in raw_cases {
        if case.host.is_empty()
            && let Some(consumers) = consumers_by_token.get(&case.token)
        {
            let picked = consumers.iter().find(|c| c.path != case.path).or_else(|| consumers.first());
            if let Some(consumer) = picked {
                case.host = consumer.host.clone();
                case.consumer_site = Some(consumer.site.clone());
                case.consumer_digest = Some((consumer.path.clone(), consumer.digest.clone()));
            }
        }

        if case.host.is_empty() && case.unknown_reasons.is_empty() {
            continue;
        }
        if case.host.is_empty() {
            if case.token.is_empty() {
                case.token = "<pattern>".to_string();
            }
            case.host = case.token.clone();
        }

        if case.host.len() > MAX_OUTPUT_BYTES {
            case.unknown_reasons.push(format!("host initializer length {} bytes exceeds {MAX_OUTPUT_BYTES}-byte bound", case.host.len()));
        }

        if case.normalizer_site.is_none()
            && let Some(ref prop) = prop_name
            && let Some(norm) = normalizers.iter().find(|n| n.subject_names.contains(prop))
        {
            case.normalizer_site = Some(norm.site.clone());
            case.normalizer_digest = Some((norm.path.clone(), norm.digest.clone()));
        }

        final_cases.push(case);
    }

    final_cases.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.replace_site.line.cmp(&b.replace_site.line))
            .then_with(|| a.replace_site.column.cmp(&b.replace_site.column))
            .then_with(|| a.token.cmp(&b.token))
    });
    ReplaceTemplateProgramIr { cases: final_cases }
}

// ---------------------------------------------------------------------------
// Pass 1: File Summaries & URL Normalizers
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
    let mut summary = FileSummary { digest: digest.to_string(), ..Default::default() };

    let file = &program.files[fid];
    let mut spec_to_target: BTreeMap<&str, Option<FileId>> = BTreeMap::new();
    for (imp, res) in file.imports.iter().zip(program.resolutions[fid].iter()) {
        if imp.type_only {
            continue;
        }
        let target = match res {
            Resolution::File(p) => path_to_id.get(p.as_str()).copied(),
            _ => None,
        };
        spec_to_target.insert(imp.specifier.as_str(), target);
    }

    for stmt in body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if imp.import_kind.is_type() {
                    continue;
                }
                let Some(spec) = imp.source.value.as_str() else { continue };
                let target = spec_to_target.get(spec).copied().flatten();
                if let Some(specifiers) = &imp.specifiers {
                    for item in specifiers {
                        match item {
                            ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                if s.import_kind.is_type() {
                                    continue;
                                }
                                let local = s.local.name.as_str().to_string();
                                let imported = s.imported.name().as_str().to_string();
                                let entry = match target {
                                    Some(t) => ImportTarget::File { target: t, exported_name: imported },
                                    None => ImportTarget::External,
                                };
                                summary.imports.insert(local, entry);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                let local = s.local.name.as_str().to_string();
                                let entry = match target {
                                    Some(t) => ImportTarget::File { target: t, exported_name: "default".to_string() },
                                    None => ImportTarget::External,
                                };
                                summary.imports.insert(local, entry);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                if let Some(t) = target {
                                    summary.ns_imports.insert(s.local.name.as_str().to_string(), t);
                                }
                            }
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                collect_decl_summary(path, text, lines, &exp.declaration, true, &mut summary);
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    if spec.export_kind.is_type() {
                        continue;
                    }
                    summary.exports_map.insert(spec.exported.name().as_str().to_string(), spec.local.name().as_str().to_string());
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let local = f.id.as_ref().map(|id| id.name.as_str().to_string()).unwrap_or_else(|| "default".to_string());
                    if let Some(h) = summarize_function(path, text, lines, &f.params, f.body.as_deref()) {
                        summary.helpers.insert(local.clone(), h);
                    }
                    summary.exports_map.insert("default".to_string(), local);
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    summary.exports_map.insert("default".to_string(), id.name.as_str().to_string());
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                    if let Some(h) = summarize_arrow(path, text, lines, arrow) {
                        summary.helpers.insert("default".to_string(), h);
                    }
                    summary.exports_map.insert("default".to_string(), "default".to_string());
                }
                _ => {}
            },
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(h) = summarize_function(path, text, lines, &f.params, f.body.as_deref())
                {
                    summary.helpers.insert(id.name.as_str().to_string(), h);
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_decl_summary(path, text, lines, vd, false, &mut summary);
            }
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id
                    && class_has_symbol_replace(&cls.body.body)
                {
                    summary.symbol_replace_names.insert(id.name.as_str().to_string());
                }
            }
            Statement::TSInterfaceDeclaration(iface) => {
                for sig in &iface.body.body {
                    if let oxc_ast::ast::TSSignature::TSPropertySignature(prop) = sig
                        && let Some(name) = prop_key_name(&prop.key)
                        && let Some(ann) = &prop.type_annotation
                    {
                        summary.field_types.insert(name, classify_ts_type(&ann.type_annotation));
                    }
                }
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                if let TSType::TSTypeLiteral(lit) = &alias.type_annotation {
                    for sig in &lit.members {
                        if let oxc_ast::ast::TSSignature::TSPropertySignature(prop) = sig
                            && let Some(name) = prop_key_name(&prop.key)
                            && let Some(ann) = &prop.type_annotation
                        {
                            summary.field_types.insert(name, classify_ts_type(&ann.type_annotation));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    summary
}

fn collect_decl_summary<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    decl: &'a Declaration<'a>,
    exported: bool,
    summary: &mut FileSummary,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                let name = id.name.as_str().to_string();
                if let Some(h) = summarize_function(path, text, lines, &f.params, f.body.as_deref()) {
                    summary.helpers.insert(name.clone(), h);
                }
                if exported {
                    summary.exports_map.insert(name.clone(), name);
                }
            }
        }
        Declaration::VariableDeclaration(vd) => {
            collect_var_decl_summary(path, text, lines, vd, exported, summary);
        }
        Declaration::ClassDeclaration(cls) => {
            if let Some(id) = &cls.id {
                let name = id.name.as_str().to_string();
                if class_has_symbol_replace(&cls.body.body) {
                    summary.symbol_replace_names.insert(name.clone());
                }
                if exported {
                    summary.exports_map.insert(name.clone(), name);
                }
            }
        }
        Declaration::TSInterfaceDeclaration(iface) => {
            for sig in &iface.body.body {
                if let oxc_ast::ast::TSSignature::TSPropertySignature(prop) = sig
                    && let Some(name) = prop_key_name(&prop.key)
                    && let Some(ann) = &prop.type_annotation
                {
                    summary.field_types.insert(name, classify_ts_type(&ann.type_annotation));
                }
            }
        }
        Declaration::TSTypeAliasDeclaration(alias) => {
            if let TSType::TSTypeLiteral(lit) = &alias.type_annotation {
                for sig in &lit.members {
                    if let oxc_ast::ast::TSSignature::TSPropertySignature(prop) = sig
                        && let Some(name) = prop_key_name(&prop.key)
                        && let Some(ann) = &prop.type_annotation
                    {
                        summary.field_types.insert(name, classify_ts_type(&ann.type_annotation));
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_var_decl_summary<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    vd: &'a VariableDeclaration<'a>,
    exported: bool,
    summary: &mut FileSummary,
) {
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let name = id.name.as_str().to_string();
        if exported {
            summary.exports_map.insert(name.clone(), name.clone());
        }
        let Some(init) = &decl.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => {
                if let Some(h) = summarize_arrow(path, text, lines, arrow) {
                    summary.helpers.insert(name, h);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(h) = summarize_function(path, text, lines, &f.params, f.body.as_deref()) {
                    summary.helpers.insert(name, h);
                }
            }
            Expression::ObjectExpression(obj) => {
                if object_has_symbol_replace(obj) {
                    summary.symbol_replace_names.insert(name);
                }
            }
            Expression::NewExpression(ne) => {
                if let Expression::Identifier(cls_id) = unwrap_expr(&ne.callee)
                    && summary.symbol_replace_names.contains(cls_id.name.as_str())
                {
                    summary.symbol_replace_names.insert(name);
                }
            }
            other => {
                if vd.kind.is_const()
                    && let Some(s) = static_string_value(other)
                {
                    summary.const_strings.insert(name, (s, make_site(path, text, lines, init.span(), "template literal")));
                }
            }
        }
    }
}

fn summarize_arrow<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>,
) -> Option<HelperSummary> {
    let params = param_names(&arrow.params);
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(fb) => summarize_block_body(path, text, lines, &params, &fb.statements),
        other => other.as_expression().and_then(|e| summarize_return_expr(path, text, lines, &params, &BTreeMap::new(), e)),
    }
}

fn summarize_function<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    params: &'a FormalParameters<'a>,
    body: Option<&'a FunctionBody<'a>>,
) -> Option<HelperSummary> {
    let body = body?;
    let param_list = param_names(params);
    summarize_block_body(path, text, lines, &param_list, &body.statements)
}

fn summarize_block_body<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    params: &[String],
    stmts: &'a [Statement<'a>],
) -> Option<HelperSummary> {
    let mut locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let mut mutated: BTreeSet<String> = BTreeSet::new();
    collect_mutated_names_in_stmts(stmts, &mut mutated);

    let mut returns: Vec<&'a Expression<'a>> = Vec::new();
    let mut url_norm_site: Option<ReplaceTemplateSite> = None;

    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &decl.id {
                    let name = id.name.as_str().to_string();
                    if !mutated.contains(&name)
                        && let Some(init) = &decl.init
                    {
                        locals.insert(name, init);
                    }
                }
            }
        }
        if url_norm_site.is_none() {
            url_norm_site = find_url_pathname_in_stmt(path, text, lines, stmt);
        }
        collect_return_exprs_in_stmt(stmt, &mut returns);
    }

    if returns.is_empty() {
        return None;
    }

    if returns.len() == 1
        && let Some(h) = summarize_return_expr(path, text, lines, params, &locals, returns[0])
    {
        return Some(h);
    }

    if url_norm_site.is_some() {
        return Some(HelperSummary::ReturnsPathString { normalizer_site: url_norm_site });
    }

    if returns.iter().all(|e| expr_is_encode_uri_component(e) || expr_is_dollar_free_expr(e)) {
        return Some(HelperSummary::ReturnsDollarFree);
    }

    None
}

fn summarize_return_expr<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    params: &[String],
    locals: &BTreeMap<String, &'a Expression<'a>>,
    expr: &'a Expression<'a>,
) -> Option<HelperSummary> {
    let inner = resolve_local_expr(expr, locals, 0);
    if let Some(cb_ret) = extract_callback_return_expr(inner)
        && let Some((param_index, pre_transforms, serialize_site, unknown_reasons)) =
            trace_expr_from_param_stringify(path, text, lines, params, locals, cb_ret)
    {
        return Some(HelperSummary::ReturnsCallback { param_index, pre_transforms, serialize_site, unknown_reasons });
    }
    if let Some((param_index, pre_transforms, serialize_site, unknown_reasons)) =
        trace_expr_from_param_stringify(path, text, lines, params, locals, inner)
    {
        return Some(HelperSummary::ReturnsSerializedString { param_index, pre_transforms, serialize_site, unknown_reasons });
    }
    if let Some((param_index, pre_transforms, unknown_reasons)) = trace_expr_from_param_transform(params, locals, inner)
        && !pre_transforms.is_empty()
    {
        return Some(HelperSummary::StringTransform { param_index, pre_transforms, unknown_reasons });
    }
    None
}

fn trace_expr_from_param_stringify<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    params: &[String],
    locals: &BTreeMap<String, &'a Expression<'a>>,
    expr: &'a Expression<'a>,
) -> Option<(usize, Vec<PreTransform>, ReplaceTemplateSite, Vec<String>)> {
    let mut transforms = Vec::new();
    let mut unknowns = Vec::new();
    let base = peel_pre_transforms(expr, locals, &mut transforms, &mut unknowns, 0);
    let call = match base {
        Expression::CallExpression(c) => c,
        _ => return None,
    };
    if !is_json_stringify_call(call) {
        return None;
    }
    if has_custom_stringify_replacer(call) {
        unknowns.push("custom JSON.stringify replacer prevents exact output proof".to_string());
    }
    let arg0 = call.arguments.first()?.as_expression()?;
    let resolved_arg = resolve_local_expr(arg0, locals, 0);
    let param_index = match resolved_arg {
        Expression::Identifier(id) => params.iter().position(|p| p == id.name.as_str())?,
        _ => return None,
    };
    let site = make_site(path, text, lines, call.span, "JSON.stringify serialization");
    Some((param_index, transforms, site, unknowns))
}

fn trace_expr_from_param_transform<'a>(
    params: &[String],
    locals: &BTreeMap<String, &'a Expression<'a>>,
    expr: &'a Expression<'a>,
) -> Option<(usize, Vec<PreTransform>, Vec<String>)> {
    let mut transforms = Vec::new();
    let mut unknowns = Vec::new();
    let base = peel_pre_transforms(expr, locals, &mut transforms, &mut unknowns, 0);
    if let Expression::Identifier(id) = base
        && let Some(idx) = params.iter().position(|p| p == id.name.as_str())
    {
        return Some((idx, transforms, unknowns));
    }
    None
}

// ---------------------------------------------------------------------------
// Pass 1b: URL Normalizer Collector
// ---------------------------------------------------------------------------

fn collect_url_normalizers<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    stmts: &'a [Statement<'a>],
    out: &mut Vec<UrlNormalizerInfo>,
) {
    for stmt in stmts {
        visit_stmt_for_url_normalizers(path, text, lines, digest, stmt, out);
    }
}

fn visit_stmt_for_url_normalizers<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    stmt: &'a Statement<'a>,
    out: &mut Vec<UrlNormalizerInfo>,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                check_fn_for_url_normalizer(path, text, lines, digest, &f.params, &body.statements, out);
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    check_fn_for_url_normalizer(path, text, lines, digest, &f.params, &body.statements, out);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        visit_expr_for_url_normalizers(path, text, lines, digest, init, out);
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    check_fn_for_url_normalizer(path, text, lines, digest, &f.params, &body.statements, out);
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                check_arrow_for_url_normalizer(path, text, lines, digest, a, out);
            }
            _ => {}
        },
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let Some(init) = &decl.init {
                    visit_expr_for_url_normalizers(path, text, lines, digest, init, out);
                }
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_stmt_for_url_normalizers(path, text, lines, digest, s, out);
            }
        }
        _ => {}
    }
}

fn visit_expr_for_url_normalizers<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    expr: &'a Expression<'a>,
    out: &mut Vec<UrlNormalizerInfo>,
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            check_arrow_for_url_normalizer(path, text, lines, digest, a, out);
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                check_fn_for_url_normalizer(path, text, lines, digest, &f.params, &body.statements, out);
            }
        }
        _ => {}
    }
}

fn check_arrow_for_url_normalizer<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>,
    out: &mut Vec<UrlNormalizerInfo>,
) {
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(fb) => check_fn_for_url_normalizer(path, text, lines, digest, &arrow.params, &fb.statements, out),
        other => {
            if let Some(expr) = other.as_expression()
                && let Some((site, names)) = find_url_pathname_in_expr(path, text, lines, expr)
            {
                let mut subject_names: BTreeSet<String> = param_names(&arrow.params).into_iter().filter(|p| !p.is_empty()).collect();
                subject_names.extend(names);
                out.push(UrlNormalizerInfo { path: path.to_string(), digest: digest.to_string(), subject_names, site });
            }
        }
    }
}

fn check_fn_for_url_normalizer<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    params: &'a FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    out: &mut Vec<UrlNormalizerInfo>,
) {
    let mut url_site: Option<ReplaceTemplateSite> = None;
    let mut subject_names: BTreeSet<String> = BTreeSet::new();
    for p in param_names(params) {
        if !p.is_empty() {
            subject_names.insert(p);
        }
    }
    for stmt in stmts {
        if let Some((site, names)) = find_url_pathname_with_subjects_in_stmt(path, text, lines, stmt) {
            if url_site.is_none() {
                url_site = Some(site);
            }
            subject_names.extend(names);
        }
    }
    if let Some(site) = url_site {
        out.push(UrlNormalizerInfo { path: path.to_string(), digest: digest.to_string(), subject_names, site });
    }
}

fn find_url_pathname_in_stmt<'a>(path: &str, text: &str, lines: &LineIndex<'_>, stmt: &'a Statement<'a>) -> Option<ReplaceTemplateSite> {
    find_url_pathname_with_subjects_in_stmt(path, text, lines, stmt).map(|(site, _)| site)
}

fn find_url_pathname_with_subjects_in_stmt<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    stmt: &'a Statement<'a>,
) -> Option<(ReplaceTemplateSite, Vec<String>)> {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init
                    && let Some((site, mut names)) = find_url_pathname_in_expr(path, text, lines, init)
                {
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        names.push(id.name.as_str().to_string());
                    }
                    return Some((site, names));
                }
            }
            None
        }
        Statement::ExpressionStatement(es) => find_url_pathname_in_expr(path, text, lines, &es.expression),
        Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(|e| find_url_pathname_in_expr(path, text, lines, e)),
        Statement::IfStatement(ifs) => find_url_pathname_with_subjects_in_stmt(path, text, lines, &ifs.consequent)
            .or_else(|| ifs.alternate.as_ref().and_then(|a| find_url_pathname_with_subjects_in_stmt(path, text, lines, a))),
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| find_url_pathname_with_subjects_in_stmt(path, text, lines, s)),
        Statement::TryStatement(ts) => {
            ts.block.body.iter().find_map(|s| find_url_pathname_with_subjects_in_stmt(path, text, lines, s)).or_else(|| {
                ts.handler
                    .as_ref()
                    .and_then(|h| h.body.body.iter().find_map(|s| find_url_pathname_with_subjects_in_stmt(path, text, lines, s)))
            })
        }
        _ => None,
    }
}

fn find_url_pathname_in_expr<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    expr: &'a Expression<'a>,
) -> Option<(ReplaceTemplateSite, Vec<String>)> {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(ae) => {
            let (site, mut names) = find_url_pathname_in_expr(path, text, lines, &ae.right)?;
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left {
                names.push(id.name.as_str().to_string());
            }
            Some((site, names))
        }
        Expression::StaticMemberExpression(sm) if sm.property.name.as_str() == "pathname" => {
            if let Expression::NewExpression(ne) = unwrap_expr(&sm.object)
                && matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "URL")
            {
                let mut names = Vec::new();
                if let Some(arg0) = ne.arguments.first().and_then(Argument::as_expression) {
                    collect_ident_or_prop_names(arg0, &mut names);
                }
                return Some((make_site(path, text, lines, sm.span, "URL pathname normalization preserves `$`"), names));
            }
            find_url_pathname_in_expr(path, text, lines, &sm.object)
        }
        Expression::NewExpression(ne) if matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "URL") => {
            let mut names = Vec::new();
            if let Some(arg0) = ne.arguments.first().and_then(Argument::as_expression) {
                collect_ident_or_prop_names(arg0, &mut names);
            }
            Some((make_site(path, text, lines, ne.span, "URL normalization preserves `$`"), names))
        }
        Expression::CallExpression(call) => {
            if matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == "encodeURI") {
                let mut names = Vec::new();
                if let Some(arg0) = call.arguments.first().and_then(Argument::as_expression) {
                    collect_ident_or_prop_names(arg0, &mut names);
                }
                return Some((make_site(path, text, lines, call.span, "encodeURI preserves `$`"), names));
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression()
                    && let Some(found) = find_url_pathname_in_expr(path, text, lines, e)
                {
                    return Some(found);
                }
            }
            find_url_pathname_in_expr(path, text, lines, &call.callee)
        }
        Expression::LogicalExpression(le) => {
            find_url_pathname_in_expr(path, text, lines, &le.left).or_else(|| find_url_pathname_in_expr(path, text, lines, &le.right))
        }
        Expression::ConditionalExpression(ce) => find_url_pathname_in_expr(path, text, lines, &ce.consequent)
            .or_else(|| find_url_pathname_in_expr(path, text, lines, &ce.alternate)),
        Expression::BinaryExpression(be) => {
            find_url_pathname_in_expr(path, text, lines, &be.left).or_else(|| find_url_pathname_in_expr(path, text, lines, &be.right))
        }
        _ => None,
    }
}

fn collect_ident_or_prop_names<'a>(expr: &'a Expression<'a>, out: &mut Vec<String>) {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => out.push(id.name.as_str().to_string()),
        Expression::StaticMemberExpression(sm) => out.push(sm.property.name.as_str().to_string()),
        Expression::CallExpression(c) => {
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_ident_or_prop_names(e, out);
                }
            }
            collect_ident_or_prop_names(&c.callee, out);
        }
        Expression::BinaryExpression(b) => {
            collect_ident_or_prop_names(&b.left, out);
            collect_ident_or_prop_names(&b.right, out);
        }
        Expression::LogicalExpression(l) => {
            collect_ident_or_prop_names(&l.left, out);
            collect_ident_or_prop_names(&l.right, out);
        }
        Expression::ConditionalExpression(c) => {
            collect_ident_or_prop_names(&c.consequent, out);
            collect_ident_or_prop_names(&c.alternate, out);
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                collect_ident_or_prop_names(e, out);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Producer Extraction
// ---------------------------------------------------------------------------

struct ScopeEnv<'a, 's> {
    fid: FileId,
    path: &'s str,
    text: &'s str,
    lines: &'s LineIndex<'s>,
    digest: &'s str,
    fn_name: String,
    summaries: &'s BTreeMap<FileId, FileSummary>,
    locals: BTreeMap<String, &'a Expression<'a>>,
    mutated: BTreeSet<String>,
    local_helpers: BTreeMap<String, HelperSummary>,
    local_types: BTreeMap<String, DomainTypeHint>,
    dollar_guarded: BTreeSet<String>,
    symbol_replace_names: BTreeSet<String>,
}

impl<'a, 's> ScopeEnv<'a, 's> {
    fn child(&self, fn_name: String) -> Self {
        Self {
            fid: self.fid,
            path: self.path,
            text: self.text,
            lines: self.lines,
            digest: self.digest,
            fn_name,
            summaries: self.summaries,
            locals: self.locals.clone(),
            mutated: self.mutated.clone(),
            local_helpers: self.local_helpers.clone(),
            local_types: self.local_types.clone(),
            dollar_guarded: self.dollar_guarded.clone(),
            symbol_replace_names: self.symbol_replace_names.clone(),
        }
    }

    fn resolve_helper(&self, name: &str) -> Option<HelperSummary> {
        if let Some(h) = self.local_helpers.get(name) {
            return Some(h.clone());
        }
        let summary = self.summaries.get(&self.fid)?;
        if let Some(h) = summary.helpers.get(name) {
            return Some(h.clone());
        }
        if let Some(ImportTarget::File { target, exported_name }) = summary.imports.get(name) {
            return resolve_exported_helper(self.summaries, *target, exported_name, 0);
        }
        None
    }

    fn resolve_member_helper(&self, obj_name: &str, prop_name: &str) -> Option<HelperSummary> {
        let summary = self.summaries.get(&self.fid)?;
        let target = summary.ns_imports.get(obj_name)?;
        resolve_exported_helper(self.summaries, *target, prop_name, 0)
    }

    fn resolve_const_string(&self, name: &str) -> Option<(String, ReplaceTemplateSite)> {
        if !self.mutated.contains(name)
            && let Some(expr) = self.locals.get(name)
            && let Some(s) = static_string_value(expr)
        {
            return Some((s, make_site(self.path, self.text, self.lines, expr.span(), "template literal")));
        }
        let summary = self.summaries.get(&self.fid)?;
        if let Some(pair) = summary.const_strings.get(name) {
            return Some(pair.clone());
        }
        if let Some(ImportTarget::File { target, exported_name }) = summary.imports.get(name) {
            return resolve_exported_const_string(self.summaries, *target, exported_name, 0);
        }
        None
    }

    fn is_symbol_replace_name(&self, name: &str) -> bool {
        if self.symbol_replace_names.contains(name) {
            return true;
        }
        if let Some(summary) = self.summaries.get(&self.fid) {
            if summary.symbol_replace_names.contains(name) {
                return true;
            }
            if let Some(ImportTarget::File { target, exported_name }) = summary.imports.get(name)
                && let Some(t) = self.summaries.get(target)
            {
                let local = t.exports_map.get(exported_name).map(String::as_str).unwrap_or(exported_name.as_str());
                if t.symbol_replace_names.contains(local) {
                    return true;
                }
            }
        }
        false
    }

    fn field_type_hint(&self, field: &str) -> Option<DomainTypeHint> {
        if let Some(summary) = self.summaries.get(&self.fid)
            && let Some(hint) = summary.field_types.get(field)
        {
            return Some(*hint);
        }
        for summary in self.summaries.values() {
            if let Some(hint) = summary.field_types.get(field) {
                return Some(*hint);
            }
        }
        None
    }
}

fn resolve_exported_helper(
    summaries: &BTreeMap<FileId, FileSummary>,
    fid: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<HelperSummary> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    let local = summary.exports_map.get(exported_name).map(String::as_str).unwrap_or(exported_name);
    if let Some(h) = summary.helpers.get(local) {
        return Some(h.clone());
    }
    if let Some(ImportTarget::File { target, exported_name: next }) = summary.imports.get(local) {
        return resolve_exported_helper(summaries, *target, next, depth + 1);
    }
    None
}

fn resolve_exported_const_string(
    summaries: &BTreeMap<FileId, FileSummary>,
    fid: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<(String, ReplaceTemplateSite)> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    let summary = summaries.get(&fid)?;
    let local = summary.exports_map.get(exported_name).map(String::as_str).unwrap_or(exported_name);
    if let Some(s) = summary.const_strings.get(local) {
        return Some(s.clone());
    }
    if let Some(ImportTarget::File { target, exported_name: next }) = summary.imports.get(local) {
        return resolve_exported_const_string(summaries, *target, next, depth + 1);
    }
    None
}

fn extract_producer_file<'a>(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    body: &'a [Statement<'a>],
    summaries: &BTreeMap<FileId, FileSummary>,
) -> Vec<(ReplaceTemplateCaseIr, Option<String>)> {
    let mut env = ScopeEnv {
        fid,
        path,
        text,
        lines,
        digest,
        fn_name: "<module>".to_string(),
        summaries,
        locals: BTreeMap::new(),
        mutated: BTreeSet::new(),
        local_helpers: BTreeMap::new(),
        local_types: BTreeMap::new(),
        dollar_guarded: BTreeSet::new(),
        symbol_replace_names: BTreeSet::new(),
    };
    collect_mutated_names_in_stmts(body, &mut env.mutated);
    let mut out = Vec::new();
    visit_stmts_in_scope(body, &mut env, &mut out);
    out
}

fn visit_stmts_in_scope<'a>(
    stmts: &'a [Statement<'a>],
    env: &mut ScopeEnv<'a, '_>,
    out: &mut Vec<(ReplaceTemplateCaseIr, Option<String>)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(h) = summarize_function(env.path, env.text, env.lines, &f.params, f.body.as_deref())
                {
                    env.local_helpers.insert(id.name.as_str().to_string(), h);
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::FunctionDeclaration(f) = &exp.declaration
                    && let Some(id) = &f.id
                    && let Some(h) = summarize_function(env.path, env.text, env.lines, &f.params, f.body.as_deref())
                {
                    env.local_helpers.insert(id.name.as_str().to_string(), h);
                }
            }
            _ => {}
        }
    }

    for (idx, stmt) in stmts.iter().enumerate() {
        if let Some(guarded_name) = extract_dollar_guard_in_stmt(stmt) {
            env.dollar_guarded.insert(guarded_name);
        }

        match stmt {
            Statement::VariableDeclaration(vd) => {
                register_var_decl_in_env(vd, env);
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(vd) = &exp.declaration {
                    register_var_decl_in_env(vd, env);
                }
            }
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id
                    && class_has_symbol_replace(&cls.body.body)
                {
                    env.symbol_replace_names.insert(id.name.as_str().to_string());
                }
            }
            _ => {}
        }

        let following = &stmts[idx + 1..];
        visit_stmt(stmt, following, env, out);
    }
}

fn register_var_decl_in_env<'a>(vd: &'a VariableDeclaration<'a>, env: &mut ScopeEnv<'a, '_>) {
    for decl in &vd.declarations {
        if let BindingPattern::BindingIdentifier(id) = &decl.id {
            let name = id.name.as_str().to_string();
            if let Some(ann) = &decl.type_annotation {
                env.local_types.insert(name.clone(), classify_ts_type(&ann.type_annotation));
            }
            if let Some(init) = &decl.init {
                if !env.mutated.contains(&name) {
                    env.locals.insert(name.clone(), init);
                }
                match unwrap_expr(init) {
                    Expression::ArrowFunctionExpression(arrow) => {
                        if let Some(h) = summarize_arrow(env.path, env.text, env.lines, arrow) {
                            env.local_helpers.insert(name.clone(), h);
                        }
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(h) = summarize_function(env.path, env.text, env.lines, &f.params, f.body.as_deref()) {
                            env.local_helpers.insert(name.clone(), h);
                        }
                    }
                    Expression::ObjectExpression(obj) => {
                        if object_has_symbol_replace(obj) {
                            env.symbol_replace_names.insert(name);
                        }
                    }
                    Expression::NewExpression(ne) => {
                        if let Expression::Identifier(cls_id) = unwrap_expr(&ne.callee)
                            && env.is_symbol_replace_name(cls_id.name.as_str())
                        {
                            env.symbol_replace_names.insert(name);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn visit_stmt<'a>(
    stmt: &'a Statement<'a>,
    following: &'a [Statement<'a>],
    env: &mut ScopeEnv<'a, '_>,
    out: &mut Vec<(ReplaceTemplateCaseIr, Option<String>)>,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            let name = f.id.as_ref().map(|id| id.name.as_str().to_string()).unwrap_or_else(|| env.fn_name.clone());
            if let Some(body) = &f.body {
                let mut child = env.child(name);
                register_params_in_env(&f.params, &mut child);
                collect_mutated_names_in_stmts(&body.statements, &mut child.mutated);
                visit_stmts_in_scope(&body.statements, &mut child, out);
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map(|id| id.name.as_str().to_string()).unwrap_or_else(|| env.fn_name.clone());
                if let Some(body) = &f.body {
                    let mut child = env.child(name);
                    register_params_in_env(&f.params, &mut child);
                    collect_mutated_names_in_stmts(&body.statements, &mut child.mutated);
                    visit_stmts_in_scope(&body.statements, &mut child, out);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let target_var = match &d.id {
                        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                        _ => None,
                    };
                    if let Some(init) = &d.init {
                        let prev = env.fn_name.clone();
                        if let Some(v) = target_var
                            && matches!(unwrap_expr(init), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                        {
                            env.fn_name = v.to_string();
                        }
                        visit_expr(init, target_var, following, env, out);
                        env.fn_name = prev;
                    }
                }
            }
            Declaration::ClassDeclaration(cls) => {
                visit_class_elements(&cls.body.body, env, out);
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map(|id| id.name.as_str().to_string()).unwrap_or_else(|| "default".to_string());
                if let Some(body) = &f.body {
                    let mut child = env.child(name);
                    register_params_in_env(&f.params, &mut child);
                    collect_mutated_names_in_stmts(&body.statements, &mut child.mutated);
                    visit_stmts_in_scope(&body.statements, &mut child, out);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                visit_class_elements(&cls.body.body, env, out);
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    visit_expr(expr, None, following, env, out);
                }
            }
        },
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                let target_var = match &d.id {
                    BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
                    _ => None,
                };
                if let Some(init) = &d.init {
                    let prev = env.fn_name.clone();
                    if let Some(v) = target_var
                        && matches!(unwrap_expr(init), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                    {
                        env.fn_name = v.to_string();
                    }
                    visit_expr(init, target_var, following, env, out);
                    env.fn_name = prev;
                }
            }
        }
        Statement::ClassDeclaration(cls) => {
            visit_class_elements(&cls.body.body, env, out);
        }
        Statement::ExpressionStatement(es) => {
            let target_var = match unwrap_expr(&es.expression) {
                Expression::AssignmentExpression(ae) => match &ae.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.as_str()),
                    _ => None,
                },
                _ => None,
            };
            visit_expr(&es.expression, target_var, following, env, out);
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                visit_expr(arg, None, &[], env, out);
            }
        }
        Statement::BlockStatement(b) => {
            let mut child = env.child(env.fn_name.clone());
            visit_stmts_in_scope(&b.body, &mut child, out);
        }
        Statement::IfStatement(ifs) => {
            visit_expr(&ifs.test, None, &[], env, out);
            visit_stmt(&ifs.consequent, following, env, out);
            if let Some(alt) = &ifs.alternate {
                visit_stmt(alt, following, env, out);
            }
        }
        Statement::ForStatement(fs) => {
            visit_stmt(&fs.body, &[], env, out);
        }
        Statement::ForOfStatement(fs) => {
            visit_expr(&fs.right, None, &[], env, out);
            visit_stmt(&fs.body, &[], env, out);
        }
        Statement::ForInStatement(fs) => {
            visit_expr(&fs.right, None, &[], env, out);
            visit_stmt(&fs.body, &[], env, out);
        }
        Statement::WhileStatement(ws) => {
            visit_expr(&ws.test, None, &[], env, out);
            visit_stmt(&ws.body, &[], env, out);
        }
        Statement::TryStatement(ts) => {
            let mut child = env.child(env.fn_name.clone());
            visit_stmts_in_scope(&ts.block.body, &mut child, out);
            if let Some(h) = &ts.handler {
                let mut hchild = env.child(env.fn_name.clone());
                visit_stmts_in_scope(&h.body.body, &mut hchild, out);
            }
            if let Some(fin) = &ts.finalizer {
                let mut fchild = env.child(env.fn_name.clone());
                visit_stmts_in_scope(&fin.body, &mut fchild, out);
            }
        }
        Statement::SwitchStatement(sw) => {
            visit_expr(&sw.discriminant, None, &[], env, out);
            for case in &sw.cases {
                let mut child = env.child(env.fn_name.clone());
                visit_stmts_in_scope(&case.consequent, &mut child, out);
            }
        }
        _ => {}
    }
}

fn visit_class_elements<'a>(
    elements: &'a [ClassElement<'a>],
    env: &mut ScopeEnv<'a, '_>,
    out: &mut Vec<(ReplaceTemplateCaseIr, Option<String>)>,
) {
    for el in elements {
        match el {
            ClassElement::MethodDefinition(m) => {
                let name = prop_key_name(&m.key).unwrap_or_else(|| env.fn_name.clone());
                if let Some(body) = &m.value.body {
                    let mut child = env.child(name);
                    register_params_in_env(&m.value.params, &mut child);
                    collect_mutated_names_in_stmts(&body.statements, &mut child.mutated);
                    visit_stmts_in_scope(&body.statements, &mut child, out);
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(val) = &p.value {
                    visit_expr(val, None, &[], env, out);
                }
            }
            _ => {}
        }
    }
}

fn visit_expr<'a>(
    expr: &'a Expression<'a>,
    assigned_var: Option<&str>,
    following: &'a [Statement<'a>],
    env: &mut ScopeEnv<'a, '_>,
    out: &mut Vec<(ReplaceTemplateCaseIr, Option<String>)>,
) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if is_replace_method_call(call).is_some() {
                analyze_replace_chain(call, assigned_var, following, env, out);
                let mut cur = call;
                loop {
                    for arg in &cur.arguments {
                        if let Some(e) = arg.as_expression() {
                            visit_nested_functions_in_expr(e, env, out);
                        }
                    }
                    if let Some(recv) = member_callee_object(&cur.callee) {
                        if let Expression::CallExpression(inner) = unwrap_expr(recv)
                            && is_replace_method_call(inner).is_some()
                        {
                            cur = inner;
                            continue;
                        }
                        visit_expr(recv, None, &[], env, out);
                    }
                    break;
                }
                return;
            }
            visit_expr(&call.callee, None, &[], env, out);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_expr(e, None, &[], env, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(arrow) => {
            let mut child = env.child(env.fn_name.clone());
            register_params_in_env(&arrow.params, &mut child);
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(fb) => {
                    collect_mutated_names_in_stmts(&fb.statements, &mut child.mutated);
                    visit_stmts_in_scope(&fb.statements, &mut child, out);
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        visit_expr(e, None, &[], &mut child, out);
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            let name = f.id.as_ref().map(|id| id.name.as_str().to_string()).unwrap_or_else(|| env.fn_name.clone());
            if let Some(body) = &f.body {
                let mut child = env.child(name);
                register_params_in_env(&f.params, &mut child);
                collect_mutated_names_in_stmts(&body.statements, &mut child.mutated);
                visit_stmts_in_scope(&body.statements, &mut child, out);
            }
        }
        Expression::AssignmentExpression(ae) => {
            visit_expr(&ae.right, assigned_var, following, env, out);
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let prev = env.fn_name.clone();
                        if let Some(name) = prop_key_name(&p.key)
                            && matches!(unwrap_expr(&p.value), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                        {
                            env.fn_name = name;
                        }
                        visit_expr(&p.value, None, &[], env, out);
                        env.fn_name = prev;
                    }
                    ObjectPropertyKind::MethodProperty(mp) => {
                        let name = prop_key_name(&mp.key).unwrap_or_else(|| env.fn_name.clone());
                        if let Some(body) = &mp.value.body {
                            let mut child = env.child(name);
                            register_params_in_env(&mp.value.params, &mut child);
                            collect_mutated_names_in_stmts(&body.statements, &mut child.mutated);
                            visit_stmts_in_scope(&body.statements, &mut child, out);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => visit_expr(&sp.argument, None, &[], env, out),
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    visit_expr(e, None, &[], env, out);
                }
            }
        }
        Expression::ConditionalExpression(ce) => {
            visit_expr(&ce.test, None, &[], env, out);
            visit_expr(&ce.consequent, assigned_var, following, env, out);
            visit_expr(&ce.alternate, assigned_var, following, env, out);
        }
        Expression::LogicalExpression(le) => {
            visit_expr(&le.left, None, &[], env, out);
            visit_expr(&le.right, assigned_var, following, env, out);
        }
        Expression::BinaryExpression(be) => {
            visit_expr(&be.left, None, &[], env, out);
            visit_expr(&be.right, None, &[], env, out);
        }
        Expression::SequenceExpression(se) => {
            for e in &se.expressions {
                visit_expr(e, None, &[], env, out);
            }
        }
        Expression::AwaitExpression(ae) => visit_expr(&ae.argument, assigned_var, following, env, out),
        Expression::UnaryExpression(ue) => visit_expr(&ue.argument, None, &[], env, out),
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_expr(e, None, &[], env, out);
                }
            }
        }
        Expression::TemplateLiteral(tl) => {
            for e in &tl.expressions {
                visit_expr(e, None, &[], env, out);
            }
        }
        _ => {}
    }
}

fn visit_nested_functions_in_expr<'a>(
    expr: &'a Expression<'a>,
    env: &mut ScopeEnv<'a, '_>,
    out: &mut Vec<(ReplaceTemplateCaseIr, Option<String>)>,
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
            visit_expr(expr, None, &[], env, out);
        }
        Expression::CallExpression(c) => {
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_nested_functions_in_expr(e, env, out);
                }
            }
        }
        _ => {}
    }
}

fn analyze_replace_chain<'a>(
    outermost: &'a CallExpression<'a>,
    assigned_var: Option<&str>,
    following: &'a [Statement<'a>],
    env: &ScopeEnv<'a, '_>,
    out: &mut Vec<(ReplaceTemplateCaseIr, Option<String>)>,
) {
    let mut chain: Vec<(&'a CallExpression<'a>, bool)> = Vec::new();
    let mut root_recv: Option<&'a Expression<'a>> = None;
    let mut cur = outermost;
    while let Some(is_replace_all) = is_replace_method_call(cur) {
        chain.push((cur, is_replace_all));
        if let Some(recv) = member_callee_object(&cur.callee) {
            if let Expression::CallExpression(inner) = unwrap_expr(recv)
                && is_replace_method_call(inner).is_some()
            {
                cur = inner;
                continue;
            }
            root_recv = Some(recv);
        }
        break;
    }
    chain.reverse();

    let root_template: Option<(String, ReplaceTemplateSite)> = root_recv.and_then(|r| resolve_template_string(r, env));
    let subsequent_stmt_replaces: Vec<(&'a CallExpression<'a>, bool)> =
        assigned_var.map(|v| collect_following_replaces(v, following)).unwrap_or_default();

    for (idx, &(call, is_replace_all)) in chain.iter().enumerate() {
        let Some(arg0) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        let Some(arg1) = call.arguments.get(1).and_then(Argument::as_expression) else { continue };

        let pat_info = classify_outer_pattern(arg0, is_replace_all, env);
        if matches!(pat_info, PatternInfo::IntentionalCapture) && is_literal_string_or_template(arg1) {
            continue;
        }

        let Some(traced) = trace_replacement_arg(arg1, env, 0) else {
            continue;
        };

        let mut unknown_reasons = traced.unknown_reasons;
        let (token, global) = match pat_info {
            PatternInfo::Literal { token, global } => (token, global),
            PatternInfo::Blocked { token, global, reason } => {
                unknown_reasons.push(reason);
                (token.unwrap_or_default(), global)
            }
            PatternInfo::IntentionalCapture => {
                unknown_reasons.push("unresolved capture semantics for serialized replacement".to_string());
                (String::new(), is_replace_all)
            }
        };

        if traced.pre_transforms.len() > MAX_SUBSTITUTIONS {
            unknown_reasons.push(format!(
                "replacement pre-transform chain length {} exceeds {MAX_SUBSTITUTIONS}-substitution bound",
                traced.pre_transforms.len()
            ));
        }

        let later_calls = chain[idx + 1..].iter().copied().chain(subsequent_stmt_replaces.iter().copied());
        for (later_call, later_all) in later_calls {
            if let Some(later_arg0) = later_call.arguments.first().and_then(Argument::as_expression) {
                match classify_outer_pattern(later_arg0, later_all, env) {
                    PatternInfo::Literal { token: ref t2, .. } if is_disjoint_placeholder_token(&token, t2) => {}
                    _ => {
                        unknown_reasons.push("later unmodeled substitution on target string may alter emitted output".to_string());
                        break;
                    }
                }
            }
        }

        let (host, consumer_site) = match &root_template {
            Some((tpl, site)) if !token.is_empty() && tpl.contains(&token) => (tpl.clone(), Some(site.clone())),
            _ => (String::new(), None),
        };

        let replace_site = make_site(env.path, env.text, env.lines, call.span, "string replacement call");
        let case = ReplaceTemplateCaseIr {
            path: env.path.to_string(),
            source_digest: env.digest.to_string(),
            consumer_digest: None,
            normalizer_digest: None,
            fn_name: env.fn_name.clone(),
            token,
            host,
            global,
            kind: traced.kind,
            pre_transforms: traced.pre_transforms,
            domain: traced.arg_domain,
            replace_site,
            consumer_site,
            serialize_site: traced.serialize_site,
            normalizer_site: traced.normalizer_site,
            unknown_reasons,
        };
        out.push((case, traced.arg_prop_name));
    }
}

fn is_disjoint_placeholder_token(token1: &str, token2: &str) -> bool {
    if token2.is_empty() || token2 == token1 {
        return false;
    }
    const PATH_JSON_CHARS: [char; 8] = ['$', '&', '\'', 'a', '1', '/', '"', '\\'];
    token2.chars().any(|c| !PATH_JSON_CHARS.contains(&c))
}

fn collect_following_replaces<'a>(var_name: &str, following: &'a [Statement<'a>]) -> Vec<(&'a CallExpression<'a>, bool)> {
    let mut out = Vec::new();
    for stmt in following {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(ae) = unwrap_expr(&es.expression)
                    && matches!(&ae.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == var_name)
                {
                    collect_chain_calls_on_var(&ae.right, var_name, &mut out);
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    collect_chain_calls_on_var(arg, var_name, &mut out);
                }
            }
            _ => {}
        }
    }
    out
}

fn collect_chain_calls_on_var<'a>(expr: &'a Expression<'a>, var_name: &str, out: &mut Vec<(&'a CallExpression<'a>, bool)>) {
    let mut calls = Vec::new();
    let mut cur = unwrap_expr(expr);
    while let Expression::CallExpression(call) = cur {
        if let Some(is_all) = is_replace_method_call(call) {
            calls.push((call.as_ref(), is_all));
            if let Some(recv) = member_callee_object(&call.callee) {
                cur = unwrap_expr(recv);
                continue;
            }
        }
        break;
    }
    if matches!(cur, Expression::Identifier(id) if id.name.as_str() == var_name) {
        calls.reverse();
        out.extend(calls);
    }
}

fn resolve_template_string<'a>(expr: &'a Expression<'a>, env: &ScopeEnv<'a, '_>) -> Option<(String, ReplaceTemplateSite)> {
    let u = unwrap_expr(expr);
    if let Some(s) = static_string_value(u) {
        return Some((s, make_site(env.path, env.text, env.lines, u.span(), "template literal")));
    }
    if let Expression::Identifier(id) = u {
        return env.resolve_const_string(id.name.as_str());
    }
    None
}

// ---------------------------------------------------------------------------
// Pattern Classification
// ---------------------------------------------------------------------------

fn classify_outer_pattern<'a>(expr: &'a Expression<'a>, is_replace_all: bool, env: &ScopeEnv<'a, '_>) -> PatternInfo {
    let u = resolve_env_expr(expr, env, 0);
    match u {
        Expression::ObjectExpression(obj) if object_has_symbol_replace(obj) => PatternInfo::Blocked {
            token: None,
            global: is_replace_all,
            reason: "custom `[Symbol.replace]` hook overrides ECMAScript GetSubstitution semantics".to_string(),
        },
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(cls_id) = unwrap_expr(&ne.callee)
                && env.is_symbol_replace_name(cls_id.name.as_str())
            {
                return PatternInfo::Blocked {
                    token: None,
                    global: is_replace_all,
                    reason: "custom `[Symbol.replace]` hook overrides ECMAScript GetSubstitution semantics".to_string(),
                };
            }
            PatternInfo::Blocked {
                token: None,
                global: is_replace_all,
                reason: "dynamic replacement pattern cannot be statically bounded to a literal token".to_string(),
            }
        }
        Expression::Identifier(id) if env.is_symbol_replace_name(id.name.as_str()) => PatternInfo::Blocked {
            token: None,
            global: is_replace_all,
            reason: "custom `[Symbol.replace]` hook overrides ECMAScript GetSubstitution semantics".to_string(),
        },
        Expression::RegExpLiteral(re) => {
            let info = parse_literal_regex(re.regex.pattern.text.as_str(), re.regex.flags);
            if info.has_capture_groups || info.has_named_captures {
                return PatternInfo::IntentionalCapture;
            }
            if info.case_insensitive {
                return PatternInfo::Blocked {
                    token: info.literal,
                    global: info.global || is_replace_all,
                    reason: "case-insensitive replacement regex is outside exact literal-token scope".to_string(),
                };
            }
            match info.literal {
                Some(tok) if !tok.is_empty() => PatternInfo::Literal { token: tok, global: info.global || is_replace_all },
                _ => PatternInfo::Blocked {
                    token: None,
                    global: info.global || is_replace_all,
                    reason: "non-literal regex pattern is outside literal-token scope".to_string(),
                },
            }
        }
        other => {
            if let Some(s) = static_string_value(other)
                && !s.is_empty()
            {
                return PatternInfo::Literal { token: s, global: is_replace_all };
            }
            PatternInfo::Blocked { token: None, global: is_replace_all, reason: "unresolved dynamic replacement pattern".to_string() }
        }
    }
}

fn parse_literal_regex(pattern: &str, flags: RegExpFlags) -> LiteralRegexInfo {
    let global = flags.contains(RegExpFlags::G);
    let case_insensitive = flags.contains(RegExpFlags::I);
    let mut literal = String::with_capacity(pattern.len());
    let mut is_pure_literal = true;
    let mut has_capture_groups = false;
    let mut has_named_captures = false;
    let mut in_char_class = false;

    let chars: Vec<char> = pattern.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let ch = chars[i];
        if in_char_class {
            if ch == '\\' {
                i += 2;
                continue;
            }
            if ch == ']' {
                in_char_class = false;
            }
            i += 1;
            continue;
        }
        match ch {
            '\\' => {
                if i + 1 >= chars.len() {
                    is_pure_literal = false;
                    break;
                }
                let next = chars[i + 1];
                match next {
                    'd' | 'D' | 'w' | 'W' | 's' | 'S' | 'b' | 'B' | 'p' | 'P' | 'k' | 'x' | 'u' | 'c' | '0'..='9' => {
                        is_pure_literal = false;
                    }
                    'n' => literal.push('\n'),
                    'r' => literal.push('\r'),
                    't' => literal.push('\t'),
                    'f' => literal.push('\x0C'),
                    'v' => literal.push('\x0B'),
                    other => literal.push(other),
                }
                i += 2;
            }
            '[' => {
                is_pure_literal = false;
                in_char_class = true;
                i += 1;
            }
            '(' => {
                is_pure_literal = false;
                if i + 1 < chars.len() && chars[i + 1] == '?' {
                    if i + 2 < chars.len() && chars[i + 2] == '<' {
                        let is_lookbehind = i + 3 < chars.len() && matches!(chars[i + 3], '=' | '!');
                        if !is_lookbehind {
                            has_capture_groups = true;
                            has_named_captures = true;
                        }
                    }
                } else {
                    has_capture_groups = true;
                }
                i += 1;
            }
            ')' | '*' | '+' | '?' | '.' | '|' | '^' | '$' | '{' | '}' => {
                is_pure_literal = false;
                i += 1;
            }
            other => {
                literal.push(other);
                i += 1;
            }
        }
    }

    LiteralRegexInfo {
        literal: if is_pure_literal { Some(literal) } else { None },
        global,
        case_insensitive,
        has_capture_groups,
        has_named_captures,
    }
}

// ---------------------------------------------------------------------------
// Replacement Argument Tracing
// ---------------------------------------------------------------------------

fn trace_replacement_arg<'a>(expr: &'a Expression<'a>, env: &ScopeEnv<'a, '_>, depth: usize) -> Option<TracedReplacement> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    let u = unwrap_expr(expr);

    if let Some(cb_ret) = extract_callback_return_expr(u) {
        let mut inner = trace_replacement_arg(cb_ret, env, depth + 1)?;
        inner.kind = ReplacementKind::SafeCallback;
        return Some(inner);
    }

    if let Expression::Identifier(id) = u {
        let name = id.name.as_str();
        if let Some(init) = env.locals.get(name) {
            return trace_replacement_arg(init, env, depth + 1);
        }
        return None;
    }

    if let Expression::CallExpression(call) = u {
        if is_json_stringify_call(call) {
            let mut unknowns = Vec::new();
            if has_custom_stringify_replacer(call) {
                unknowns.push("custom JSON.stringify replacer prevents exact output proof".to_string());
            }
            let arg0 = call.arguments.first()?.as_expression()?;
            let (domain, prop_name, norm_site, mut domain_unknowns) = analyze_value_domain(arg0, env, 0);
            unknowns.append(&mut domain_unknowns);
            return Some(TracedReplacement {
                kind: ReplacementKind::RawString,
                pre_transforms: Vec::new(),
                arg_domain: domain,
                arg_prop_name: prop_name,
                serialize_site: Some(make_site(env.path, env.text, env.lines, call.span, "JSON.stringify serialization")),
                normalizer_site: norm_site,
                unknown_reasons: unknowns,
            });
        }

        if let Some((inner_expr, transform, step_unknown)) = extract_single_pre_transform(call)
            && let Some(mut traced) = trace_replacement_arg(inner_expr, env, depth + 1)
        {
            if let Some(reason) = step_unknown {
                traced.unknown_reasons.push(reason);
            }
            if let Some(tf) = transform {
                traced.pre_transforms.push(tf);
            }
            if traced.kind != ReplacementKind::SafeCallback {
                traced.kind = ReplacementKind::TransformedString;
            }
            return Some(traced);
        }

        if call.arguments.is_empty()
            && let Some(mut inner) = trace_replacement_arg(&call.callee, env, depth + 1)
            && inner.kind == ReplacementKind::SafeCallback
        {
            inner.kind = ReplacementKind::EagerFactoryCall;
            return Some(inner);
        }

        let helper = match unwrap_expr(&call.callee) {
            Expression::Identifier(id) => env.resolve_helper(id.name.as_str()),
            Expression::StaticMemberExpression(sm) => match unwrap_expr(&sm.object) {
                Expression::Identifier(ns) => env.resolve_member_helper(ns.name.as_str(), sm.property.name.as_str()),
                _ => None,
            },
            _ => None,
        };
        if let Some(helper) = helper {
            match helper {
                HelperSummary::ReturnsCallback { param_index, pre_transforms, serialize_site, mut unknown_reasons } => {
                    let arg = call.arguments.get(param_index)?.as_expression()?;
                    let (domain, prop_name, norm_site, mut domain_unknowns) = analyze_value_domain(arg, env, 0);
                    unknown_reasons.append(&mut domain_unknowns);
                    return Some(TracedReplacement {
                        kind: ReplacementKind::SafeCallback,
                        pre_transforms,
                        arg_domain: domain,
                        arg_prop_name: prop_name,
                        serialize_site: Some(serialize_site),
                        normalizer_site: norm_site,
                        unknown_reasons,
                    });
                }
                HelperSummary::ReturnsSerializedString { param_index, pre_transforms, serialize_site, mut unknown_reasons } => {
                    let arg = call.arguments.get(param_index)?.as_expression()?;
                    let (domain, prop_name, norm_site, mut domain_unknowns) = analyze_value_domain(arg, env, 0);
                    unknown_reasons.append(&mut domain_unknowns);
                    let kind = if pre_transforms.is_empty() { ReplacementKind::RawString } else { ReplacementKind::TransformedString };
                    return Some(TracedReplacement {
                        kind,
                        pre_transforms,
                        arg_domain: domain,
                        arg_prop_name: prop_name,
                        serialize_site: Some(serialize_site),
                        normalizer_site: norm_site,
                        unknown_reasons,
                    });
                }
                HelperSummary::StringTransform { param_index, pre_transforms, mut unknown_reasons } => {
                    let arg = call.arguments.get(param_index)?.as_expression()?;
                    let mut inner = trace_replacement_arg(arg, env, depth + 1)?;
                    inner.pre_transforms.extend(pre_transforms);
                    inner.unknown_reasons.append(&mut unknown_reasons);
                    if inner.kind != ReplacementKind::SafeCallback {
                        inner.kind = ReplacementKind::TransformedString;
                    }
                    return Some(inner);
                }
                HelperSummary::ReturnsPathString { .. } | HelperSummary::ReturnsDollarFree => {}
            }
        }
    }

    None
}

fn extract_single_pre_transform<'a>(call: &'a CallExpression<'a>) -> Option<(&'a Expression<'a>, Option<PreTransform>, Option<String>)> {
    let callee = unwrap_expr(&call.callee);
    let Expression::StaticMemberExpression(sm) = callee else { return None };
    let method = sm.property.name.as_str();
    match method {
        "join" => {
            let Expression::CallExpression(split_call) = unwrap_expr(&sm.object) else { return None };
            let Expression::StaticMemberExpression(split_sm) = unwrap_expr(&split_call.callee) else { return None };
            if split_sm.property.name.as_str() != "split" {
                return None;
            }
            let needle_expr = split_call.arguments.first()?.as_expression()?;
            let rep_expr = call.arguments.first()?.as_expression()?;
            match (static_string_value(needle_expr), static_string_value(rep_expr)) {
                (Some(needle), Some(replacement)) => Some((&split_sm.object, Some(PreTransform::SplitJoin { needle, replacement }), None)),
                _ => Some((&split_sm.object, None, Some("non-constant `.split().join()` transform on serialized replacement".to_string()))),
            }
        }
        "replace" | "replaceAll" => {
            let is_all = method == "replaceAll";
            let pat_expr = call.arguments.first()?.as_expression()?;
            let rep_expr = call.arguments.get(1)?.as_expression()?;

            let (needle, global) = match unwrap_expr(pat_expr) {
                Expression::RegExpLiteral(re) => {
                    let info = parse_literal_regex(re.regex.pattern.text.as_str(), re.regex.flags);
                    if info.has_capture_groups || info.case_insensitive || info.literal.is_none() {
                        return Some((&sm.object, None, Some("unmodeled regex pre-transform on serialized replacement".to_string())));
                    }
                    (info.literal.unwrap(), info.global || is_all)
                }
                other => match static_string_value(other) {
                    Some(s) => (s, is_all),
                    None => {
                        return Some((&sm.object, None, Some("dynamic pattern pre-transform on serialized replacement".to_string())));
                    }
                },
            };

            let (replacement, replacement_is_callback) = if let Some(s) = static_string_value(rep_expr) {
                (s, false)
            } else if let Some(cb_ret) = extract_callback_return_expr(unwrap_expr(rep_expr)) {
                match static_string_value(cb_ret) {
                    Some(s) => (s, true),
                    None => {
                        return Some((&sm.object, None, Some("dynamic callback pre-transform on serialized replacement".to_string())));
                    }
                }
            } else {
                return Some((&sm.object, None, Some("dynamic replacement pre-transform on serialized replacement".to_string())));
            };

            Some((&sm.object, Some(PreTransform::Replace { needle, replacement, global, replacement_is_callback }), None))
        }
        _ => None,
    }
}

fn peel_pre_transforms<'a>(
    mut expr: &'a Expression<'a>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    out: &mut Vec<PreTransform>,
    unknowns: &mut Vec<String>,
    depth: usize,
) -> &'a Expression<'a> {
    if depth >= MAX_RESOLVE_DEPTH {
        return unwrap_expr(expr);
    }
    expr = resolve_local_expr(expr, locals, 0);
    let mut stack = Vec::new();
    while let Expression::CallExpression(call) = expr {
        if let Some((inner, tf, unk)) = extract_single_pre_transform(call) {
            if let Some(reason) = unk {
                unknowns.push(reason);
            }
            if let Some(t) = tf {
                stack.push(t);
            }
            expr = resolve_local_expr(inner, locals, 0);
        } else {
            break;
        }
    }
    stack.reverse();
    out.extend(stack);
    expr
}

// ---------------------------------------------------------------------------
// Value Domain Analysis
// ---------------------------------------------------------------------------

fn analyze_value_domain<'a>(
    expr: &'a Expression<'a>,
    env: &ScopeEnv<'a, '_>,
    depth: usize,
) -> (ValueDomain, Option<String>, Option<ReplaceTemplateSite>, Vec<String>) {
    if depth >= MAX_RESOLVE_DEPTH {
        return (ValueDomain::PathString, None, None, Vec::new());
    }
    let u = unwrap_expr(expr);
    match u {
        Expression::NumericLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) | Expression::BigIntLiteral(_) => {
            (ValueDomain::DollarFree, None, None, Vec::new())
        }
        Expression::StringLiteral(s) => {
            let contains_dollar = s.value.as_str().is_some_and(|v| v.contains('$'));
            let domain = if contains_dollar { ValueDomain::PathString } else { ValueDomain::DollarFree };
            (domain, None, None, Vec::new())
        }
        Expression::ObjectExpression(_) | Expression::ArrayExpression(_) => (
            ValueDomain::PathString,
            None,
            None,
            vec!["serialized value is a structured object/array literal outside primitive path domain".to_string()],
        ),
        Expression::ConditionalExpression(ce) => {
            let (d1, p1, n1, mut u1) = analyze_value_domain(&ce.consequent, env, depth + 1);
            let (d2, p2, n2, mut u2) = analyze_value_domain(&ce.alternate, env, depth + 1);
            u1.append(&mut u2);
            let domain = if d1 == ValueDomain::DollarFree && d2 == ValueDomain::DollarFree {
                ValueDomain::DollarFree
            } else {
                ValueDomain::PathString
            };
            (domain, p1.or(p2), n1.or(n2), u1)
        }
        Expression::LogicalExpression(le) if matches!(le.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            let (d1, p1, n1, mut u1) = analyze_value_domain(&le.left, env, depth + 1);
            let (d2, p2, n2, mut u2) = analyze_value_domain(&le.right, env, depth + 1);
            u1.append(&mut u2);
            let domain = if d1 == ValueDomain::DollarFree && d2 == ValueDomain::DollarFree {
                ValueDomain::DollarFree
            } else {
                ValueDomain::PathString
            };
            (domain, p1.or(p2), n1.or(n2), u1)
        }
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if env.dollar_guarded.contains(name) {
                return (ValueDomain::DollarFree, Some(name.to_string()), None, Vec::new());
            }
            if let Some(hint) = env.local_types.get(name) {
                match hint {
                    DomainTypeHint::DollarFree => return (ValueDomain::DollarFree, Some(name.to_string()), None, Vec::new()),
                    DomainTypeHint::Uncertain => {
                        return (
                            ValueDomain::PathString,
                            Some(name.to_string()),
                            None,
                            vec![format!("serialized value `{name}` has uncertain non-string type")],
                        );
                    }
                    DomainTypeHint::String => {}
                }
            }
            if let Some(init) = env.locals.get(name) {
                let (d, p, n, u) = analyze_value_domain(init, env, depth + 1);
                return (d, p.or_else(|| Some(name.to_string())), n, u);
            }
            (ValueDomain::PathString, Some(name.to_string()), None, Vec::new())
        }
        Expression::StaticMemberExpression(sm) => {
            let prop = sm.property.name.as_str().to_string();
            if prop == "pathname"
                && let Expression::NewExpression(ne) = unwrap_expr(&sm.object)
                && matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "URL")
            {
                return (
                    ValueDomain::PathString,
                    Some(prop),
                    Some(make_site(env.path, env.text, env.lines, sm.span, "URL pathname normalization preserves `$`")),
                    Vec::new(),
                );
            }
            if let Some(hint) = env.field_type_hint(&prop) {
                match hint {
                    DomainTypeHint::DollarFree => return (ValueDomain::DollarFree, Some(prop), None, Vec::new()),
                    DomainTypeHint::Uncertain => {
                        return (
                            ValueDomain::PathString,
                            Some(prop.clone()),
                            None,
                            vec![format!("serialized property `.{prop}` has uncertain non-string type")],
                        );
                    }
                    DomainTypeHint::String => {}
                }
            }
            (ValueDomain::PathString, Some(prop), None, Vec::new())
        }
        Expression::CallExpression(call) => {
            if expr_is_encode_uri_component(u) || expr_is_dollar_free_expr(u) {
                return (ValueDomain::DollarFree, None, None, Vec::new());
            }
            if matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == "encodeURI") {
                return (
                    ValueDomain::PathString,
                    None,
                    Some(make_site(env.path, env.text, env.lines, call.span, "encodeURI preserves `$`")),
                    Vec::new(),
                );
            }
            if matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == "String")
                && let Some(a0) = call.arguments.first().and_then(Argument::as_expression)
            {
                return analyze_value_domain(a0, env, depth + 1);
            }
            if let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee)
                && matches!(
                    sm.property.name.as_str(),
                    "trim" | "trimStart" | "trimEnd" | "slice" | "substring" | "toLowerCase" | "toUpperCase" | "normalize"
                )
            {
                return analyze_value_domain(&sm.object, env, depth + 1);
            }
            let helper = match unwrap_expr(&call.callee) {
                Expression::Identifier(id) => env.resolve_helper(id.name.as_str()),
                Expression::StaticMemberExpression(sm) => match unwrap_expr(&sm.object) {
                    Expression::Identifier(ns) => env.resolve_member_helper(ns.name.as_str(), sm.property.name.as_str()),
                    _ => None,
                },
                _ => None,
            };
            match helper {
                Some(HelperSummary::ReturnsPathString { normalizer_site }) => {
                    let prop =
                        call.arguments.first().and_then(Argument::as_expression).and_then(|a| analyze_value_domain(a, env, depth + 1).1);
                    (ValueDomain::PathString, prop, normalizer_site, Vec::new())
                }
                Some(HelperSummary::ReturnsDollarFree) => (ValueDomain::DollarFree, None, None, Vec::new()),
                _ => (ValueDomain::PathString, None, None, vec!["uncertain value domain returned by unmodeled function call".to_string()]),
            }
        }
        Expression::TemplateLiteral(tl) => {
            if tl.expressions.is_empty() {
                let raw = tl.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str())).unwrap_or("");
                let domain = if raw.contains('$') { ValueDomain::PathString } else { ValueDomain::DollarFree };
                return (domain, None, None, Vec::new());
            }
            (ValueDomain::PathString, None, None, Vec::new())
        }
        _ => (ValueDomain::PathString, None, None, Vec::new()),
    }
}

// ---------------------------------------------------------------------------
// Pass 3: Consumer Initializer Collector
// ---------------------------------------------------------------------------

fn collect_consumer_initializers<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    body: &'a [Statement<'a>],
    tokens: &[&str],
    out: &mut BTreeMap<String, Vec<ConsumerInitializer>>,
) {
    let mut locally_defined_values: BTreeSet<String> = BTreeSet::new();
    collect_non_ambient_value_decls(body, &mut locally_defined_values);

    let active_tokens: Vec<&str> = tokens.iter().copied().filter(|t| !locally_defined_values.contains(*t)).collect();
    if active_tokens.is_empty() {
        return;
    }

    for stmt in body {
        visit_stmt_for_consumers(path, text, lines, digest, stmt, &active_tokens, out);
    }
}

fn collect_non_ambient_value_decls<'a>(stmts: &'a [Statement<'a>], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) if !vd.declare => {
                for d in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && d.init.is_some()
                    {
                        out.insert(id.name.as_str().to_string());
                    }
                }
            }
            Statement::FunctionDeclaration(f) if !f.declare => {
                if let Some(id) = &f.id {
                    out.insert(id.name.as_str().to_string());
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(vd) if !vd.declare => {
                    for d in &vd.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && d.init.is_some()
                        {
                            out.insert(id.name.as_str().to_string());
                        }
                    }
                }
                Declaration::FunctionDeclaration(f) if !f.declare => {
                    if let Some(id) = &f.id {
                        out.insert(id.name.as_str().to_string());
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn visit_stmt_for_consumers<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    stmt: &'a Statement<'a>,
    tokens: &[&str],
    out: &mut BTreeMap<String, Vec<ConsumerInitializer>>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) if !vd.declare => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    check_initializer_expr_for_tokens(path, text, lines, digest, init, d.span, tokens, out);
                }
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::VariableDeclaration(vd) if !vd.declare => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        check_initializer_expr_for_tokens(path, text, lines, digest, init, d.span, tokens, out);
                    }
                }
            }
            Declaration::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    for s in &b.statements {
                        visit_stmt_for_consumers(path, text, lines, digest, s, tokens, out);
                    }
                }
            }
            _ => {}
        },
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    visit_stmt_for_consumers(path, text, lines, digest, s, tokens, out);
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(ae) = unwrap_expr(&es.expression) {
                check_initializer_expr_for_tokens(path, text, lines, digest, &ae.right, ae.span, tokens, out);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_stmt_for_consumers(path, text, lines, digest, s, tokens, out);
            }
        }
        Statement::IfStatement(ifs) => {
            visit_stmt_for_consumers(path, text, lines, digest, &ifs.consequent, tokens, out);
            if let Some(alt) = &ifs.alternate {
                visit_stmt_for_consumers(path, text, lines, digest, alt, tokens, out);
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                check_initializer_expr_for_tokens(path, text, lines, digest, arg, ret.span, tokens, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_initializer_expr_for_tokens<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    init: &'a Expression<'a>,
    site_span: Span,
    tokens: &[&str],
    out: &mut BTreeMap<String, Vec<ConsumerInitializer>>,
) {
    let mut found = BTreeSet::new();
    collect_ident_refs_in_expr(init, tokens, &mut found);
    if !found.is_empty() {
        let span = init.span();
        if let Some(raw) = text.get(span.start as usize..span.end as usize) {
            let host = raw.trim().to_string();
            for tok in found {
                if host.contains(tok) {
                    out.entry(tok.to_string()).or_default().push(ConsumerInitializer {
                        path: path.to_string(),
                        digest: digest.to_string(),
                        host: host.clone(),
                        site: make_site(path, text, lines, site_span, format!("consumer initializer reading `{tok}`")),
                    });
                }
            }
        }
        return;
    }

    match unwrap_expr(init) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    visit_stmt_for_consumers(path, text, lines, digest, s, tokens, out);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    check_initializer_expr_for_tokens(path, text, lines, digest, e, a.span, tokens, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    visit_stmt_for_consumers(path, text, lines, digest, s, tokens, out);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        check_initializer_expr_for_tokens(path, text, lines, digest, &p.value, p.span, tokens, out);
                    }
                    ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(b) = &mp.value.body {
                            for s in &b.statements {
                                visit_stmt_for_consumers(path, text, lines, digest, s, tokens, out);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        _ => {}
    }
}

fn collect_ident_refs_in_expr<'a, 't>(expr: &'a Expression<'a>, tokens: &[&'t str], out: &mut BTreeSet<&'t str>) {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            for &tok in tokens {
                if name == tok {
                    out.insert(tok);
                }
            }
        }
        Expression::LogicalExpression(le) => {
            collect_ident_refs_in_expr(&le.left, tokens, out);
            collect_ident_refs_in_expr(&le.right, tokens, out);
        }
        Expression::BinaryExpression(be) => {
            collect_ident_refs_in_expr(&be.left, tokens, out);
            collect_ident_refs_in_expr(&be.right, tokens, out);
        }
        Expression::ConditionalExpression(ce) => {
            collect_ident_refs_in_expr(&ce.test, tokens, out);
            collect_ident_refs_in_expr(&ce.consequent, tokens, out);
            collect_ident_refs_in_expr(&ce.alternate, tokens, out);
        }
        Expression::UnaryExpression(ue) => collect_ident_refs_in_expr(&ue.argument, tokens, out),
        Expression::CallExpression(c) => {
            collect_ident_refs_in_expr(&c.callee, tokens, out);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_ident_refs_in_expr(e, tokens, out);
                }
            }
        }
        Expression::NewExpression(ne) => {
            collect_ident_refs_in_expr(&ne.callee, tokens, out);
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_ident_refs_in_expr(e, tokens, out);
                }
            }
        }
        Expression::StaticMemberExpression(sm) => collect_ident_refs_in_expr(&sm.object, tokens, out),
        Expression::ComputedMemberExpression(cm) => {
            collect_ident_refs_in_expr(&cm.object, tokens, out);
            collect_ident_refs_in_expr(&cm.expression, tokens, out);
        }
        Expression::TemplateLiteral(tl) => {
            for e in &tl.expressions {
                collect_ident_refs_in_expr(e, tokens, out);
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_ident_refs_in_expr(e, tokens, out);
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// AST Utilities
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

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> ReplaceTemplateSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    ReplaceTemplateSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 200) }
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

fn resolve_local_expr<'a>(expr: &'a Expression<'a>, locals: &BTreeMap<String, &'a Expression<'a>>, depth: usize) -> &'a Expression<'a> {
    let u = unwrap_expr(expr);
    if depth >= MAX_RESOLVE_DEPTH {
        return u;
    }
    if let Expression::Identifier(id) = u
        && let Some(init) = locals.get(id.name.as_str())
    {
        return resolve_local_expr(init, locals, depth + 1);
    }
    u
}

fn resolve_env_expr<'a>(expr: &'a Expression<'a>, env: &ScopeEnv<'a, '_>, depth: usize) -> &'a Expression<'a> {
    let u = unwrap_expr(expr);
    if depth >= MAX_RESOLVE_DEPTH {
        return u;
    }
    if let Expression::Identifier(id) = u
        && !env.mutated.contains(id.name.as_str())
        && let Some(init) = env.locals.get(id.name.as_str())
    {
        return resolve_env_expr(init, env, depth + 1);
    }
    u
}

fn is_replace_method_call(call: &CallExpression<'_>) -> Option<bool> {
    let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee) else { return None };
    match sm.property.name.as_str() {
        "replace" => Some(false),
        "replaceAll" => Some(true),
        _ => None,
    }
}

fn member_callee_object<'a>(callee: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(sm) => Some(&sm.object),
        Expression::ComputedMemberExpression(cm) => Some(&cm.object),
        _ => None,
    }
}

fn is_json_stringify_call(call: &CallExpression<'_>) -> bool {
    let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee) else { return false };
    sm.property.name.as_str() == "stringify" && matches!(unwrap_expr(&sm.object), Expression::Identifier(id) if id.name.as_str() == "JSON")
}

fn has_custom_stringify_replacer(call: &CallExpression<'_>) -> bool {
    let Some(arg1) = call.arguments.get(1).and_then(Argument::as_expression) else {
        return false;
    };
    !matches!(unwrap_expr(arg1), Expression::NullLiteral(_))
        && !matches!(unwrap_expr(arg1), Expression::Identifier(id) if id.name.as_str() == "undefined")
}

fn extract_callback_return_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => extract_single_return_from_body(fb),
            other => other.as_expression(),
        },
        Expression::FunctionExpression(f) => f.body.as_deref().and_then(extract_single_return_from_body),
        _ => None,
    }
}

fn extract_single_return_from_body<'a>(body: &'a FunctionBody<'a>) -> Option<&'a Expression<'a>> {
    let mut returns = Vec::new();
    for stmt in &body.statements {
        collect_return_exprs_in_stmt(stmt, &mut returns);
    }
    if returns.len() == 1 { Some(returns[0]) } else { None }
}

fn collect_return_exprs_in_stmt<'a>(stmt: &'a Statement<'a>, out: &mut Vec<&'a Expression<'a>>) {
    match stmt {
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                out.push(arg);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_return_exprs_in_stmt(s, out);
            }
        }
        Statement::IfStatement(ifs) => {
            collect_return_exprs_in_stmt(&ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                collect_return_exprs_in_stmt(alt, out);
            }
        }
        Statement::TryStatement(ts) => {
            for s in &ts.block.body {
                collect_return_exprs_in_stmt(s, out);
            }
            if let Some(h) = &ts.handler {
                for s in &h.body.body {
                    collect_return_exprs_in_stmt(s, out);
                }
            }
        }
        _ => {}
    }
}

fn static_string_value(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(tl) if tl.expressions.is_empty() => {
            tl.quasis.first().and_then(|q| q.value.cooked.as_ref().and_then(|c| c.as_str())).map(str::to_string)
        }
        _ => None,
    }
}

fn is_literal_string_or_template(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::StringLiteral(_) | Expression::TemplateLiteral(_))
}

fn expr_is_encode_uri_component(expr: &Expression<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == "encodeURIComponent")
}

fn expr_is_dollar_free_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) | Expression::BigIntLiteral(_) => true,
        Expression::CallExpression(call) => match unwrap_expr(&call.callee) {
            Expression::Identifier(id) => matches!(id.name.as_str(), "Number" | "Boolean" | "parseInt" | "parseFloat"),
            Expression::StaticMemberExpression(sm) => {
                matches!(unwrap_expr(&sm.object), Expression::Identifier(id) if id.name.as_str() == "Math")
            }
            _ => false,
        },
        _ => false,
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn is_symbol_replace_key(key: &PropertyKey<'_>) -> bool {
    match key {
        PropertyKey::StaticMemberExpression(sm) => {
            sm.property.name.as_str() == "replace"
                && matches!(unwrap_expr(&sm.object), Expression::Identifier(id) if id.name.as_str() == "Symbol")
        }
        _ => false,
    }
}

fn object_has_symbol_replace(obj: &oxc_ast::ast::ObjectExpression<'_>) -> bool {
    obj.properties.iter().any(|prop| match prop {
        ObjectPropertyKind::ObjectProperty(p) => is_symbol_replace_key(&p.key),
        ObjectPropertyKind::MethodProperty(mp) => is_symbol_replace_key(&mp.key),
        ObjectPropertyKind::SpreadProperty(_) => false,
    })
}

fn class_has_symbol_replace(elements: &[ClassElement<'_>]) -> bool {
    elements.iter().any(|el| match el {
        ClassElement::MethodDefinition(m) => is_symbol_replace_key(&m.key),
        ClassElement::PropertyDefinition(p) => is_symbol_replace_key(&p.key),
        _ => false,
    })
}

fn param_names(params: &FormalParameters<'_>) -> Vec<String> {
    params
        .items
        .iter()
        .map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => id.name.as_str().to_string(),
            BindingPattern::AssignmentPattern(ap) => match &ap.left {
                BindingPattern::BindingIdentifier(id) => id.name.as_str().to_string(),
                _ => String::new(),
            },
            _ => String::new(),
        })
        .collect()
}

fn register_params_in_env<'a>(params: &'a FormalParameters<'a>, env: &mut ScopeEnv<'a, '_>) {
    for p in &params.items {
        let (name, ann) = match &p.pattern {
            BindingPattern::BindingIdentifier(id) => (Some(id.name.as_str()), p.type_annotation.as_deref()),
            BindingPattern::AssignmentPattern(ap) => match &ap.left {
                BindingPattern::BindingIdentifier(id) => (Some(id.name.as_str()), p.type_annotation.as_deref()),
                _ => (None, None),
            },
            _ => (None, None),
        };
        if let Some(name) = name
            && let Some(ann) = ann
        {
            env.local_types.insert(name.to_string(), classify_ts_type(&ann.type_annotation));
        }
    }
}

fn classify_ts_type(ty: &TSType<'_>) -> DomainTypeHint {
    match ty {
        TSType::TSStringKeyword(_) => DomainTypeHint::String,
        TSType::TSNumberKeyword(_)
        | TSType::TSBooleanKeyword(_)
        | TSType::TSBigIntKeyword(_)
        | TSType::TSNullKeyword(_)
        | TSType::TSUndefinedKeyword(_) => DomainTypeHint::DollarFree,
        TSType::TSLiteralType(lit) => match &lit.literal {
            oxc_ast::ast::TSLiteral::StringLiteral(s) => {
                if s.value.as_str().is_some_and(|v| v.contains('$')) {
                    DomainTypeHint::String
                } else {
                    DomainTypeHint::DollarFree
                }
            }
            _ => DomainTypeHint::DollarFree,
        },
        TSType::TSUnionType(u) => {
            let mut saw_string = false;
            let mut saw_uncertain = false;
            for t in &u.types {
                match classify_ts_type(t) {
                    DomainTypeHint::String => saw_string = true,
                    DomainTypeHint::Uncertain => saw_uncertain = true,
                    DomainTypeHint::DollarFree => {}
                }
            }
            if saw_string {
                DomainTypeHint::String
            } else if saw_uncertain {
                DomainTypeHint::Uncertain
            } else {
                DomainTypeHint::DollarFree
            }
        }
        TSType::TSParenthesizedType(p) => classify_ts_type(&p.type_annotation),
        TSType::TSUnknownKeyword(_)
        | TSType::TSObjectKeyword(_)
        | TSType::TSTypeLiteral(_)
        | TSType::TSArrayType(_)
        | TSType::TSTupleType(_) => DomainTypeHint::Uncertain,
        TSType::TSTypeReference(tr) => {
            if let oxc_ast::ast::TSTypeName::IdentifierReference(id) = &tr.type_name
                && matches!(id.name.as_str(), "Record" | "Array" | "ReadonlyArray" | "Map" | "Set")
            {
                return DomainTypeHint::Uncertain;
            }
            DomainTypeHint::String
        }
        _ => DomainTypeHint::String,
    }
}

fn extract_dollar_guard_in_stmt(stmt: &Statement<'_>) -> Option<String> {
    let Statement::IfStatement(ifs) = stmt else { return None };
    if !stmt_always_exits(&ifs.consequent) {
        return None;
    }
    match unwrap_expr(&ifs.test) {
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee) else { return None };
            if sm.property.name.as_str() == "includes" {
                let arg0 = call.arguments.first()?.as_expression()?;
                if static_string_value(arg0).as_deref() == Some("$")
                    && let Expression::Identifier(id) = unwrap_expr(&sm.object)
                {
                    return Some(id.name.as_str().to_string());
                }
            }
            None
        }
        Expression::UnaryExpression(ue) if matches!(ue.operator, oxc_ast::ast::UnaryOperator::LogicalNot) => {
            let Expression::CallExpression(call) = unwrap_expr(&ue.argument) else { return None };
            let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee) else { return None };
            if sm.property.name.as_str() == "test"
                && let Expression::RegExpLiteral(re) = unwrap_expr(&sm.object)
            {
                let pat = re.regex.pattern.text.as_str();
                if pat.starts_with("^[")
                    && pat.ends_with("+$")
                    && !pat.contains("\\$")
                    && !pat[2..pat.len() - 1].contains('$')
                    && let Some(Expression::Identifier(id)) = call.arguments.first().and_then(Argument::as_expression).map(unwrap_expr)
                {
                    return Some(id.name.as_str().to_string());
                }
            }
            None
        }
        _ => None,
    }
}

fn stmt_always_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) | Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_always_exits),
        _ => false,
    }
}

fn collect_mutated_names_in_stmts<'a>(stmts: &'a [Statement<'a>], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => collect_mutated_names_in_expr(&es.expression, out),
            Statement::BlockStatement(b) => collect_mutated_names_in_stmts(&b.body, out),
            Statement::IfStatement(ifs) => {
                collect_mutated_names_in_stmts(std::slice::from_ref(&ifs.consequent), out);
                if let Some(alt) = &ifs.alternate {
                    collect_mutated_names_in_stmts(std::slice::from_ref(alt), out);
                }
            }
            Statement::ForStatement(fs) => collect_mutated_names_in_stmts(std::slice::from_ref(&fs.body), out),
            Statement::ForOfStatement(fs) => collect_mutated_names_in_stmts(std::slice::from_ref(&fs.body), out),
            Statement::ForInStatement(fs) => collect_mutated_names_in_stmts(std::slice::from_ref(&fs.body), out),
            Statement::WhileStatement(ws) => collect_mutated_names_in_stmts(std::slice::from_ref(&ws.body), out),
            Statement::TryStatement(ts) => {
                collect_mutated_names_in_stmts(&ts.block.body, out);
                if let Some(h) = &ts.handler {
                    collect_mutated_names_in_stmts(&h.body.body, out);
                }
                if let Some(f) = &ts.finalizer {
                    collect_mutated_names_in_stmts(&f.body, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_mutated_names_in_expr<'a>(expr: &'a Expression<'a>, out: &mut BTreeSet<String>) {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(ae) => {
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left {
                out.insert(id.name.as_str().to_string());
            }
            collect_mutated_names_in_expr(&ae.right, out);
        }
        Expression::SequenceExpression(se) => {
            for e in &se.expressions {
                collect_mutated_names_in_expr(e, out);
            }
        }
        _ => {}
    }
}
