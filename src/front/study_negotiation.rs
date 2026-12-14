//! Front-end Oxc AST extractor for `--study negotiation` (RFC 9110 §12.5.1 HTTP
//! Content-Negotiation Specificity & Quality Prover).
//!
//! Extracts HTTP `Accept` / media-type parsers, specificity helpers, media-type matchers,
//! range-first or offer-first selectors, exact-type shadowing sets/maps, and cross-file
//! parser->selector links as parser-free plain data. All Oxc AST inspection stays inside
//! `src/front/`.

use crate::front::local::LineIndex;
use crate::model::{ExportSource, FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrayExpressionElement, ArrowFunctionBody, BinaryOperator, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind,
    ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Parser-free IR exported to `src/study/negotiation.rs`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NegotiationSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectionStrategy {
    /// Filter/sort ranges first, then select the first offer matching the highest-ranked range.
    RangeFirst,
    /// Score each offer by its most specific matching range, then select the maximum effective quality.
    OfferSpecificityFirst,
}

impl SelectionStrategy {
    pub fn label(self) -> &'static str {
        match self {
            Self::RangeFirst => "range-first ranked search",
            Self::OfferSpecificityFirst => "offer-first specificity resolution",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ZeroFilterStage {
    /// Parser drops q <= 0 before the selector sees ranges.
    InParser,
    /// Selector removes q <= 0 ranges before specificity/wildcard resolution.
    BeforeSpecificity,
    /// Selector resolves specificity (or records exact overrides) before filtering q <= 0.
    AfterSpecificity,
}

impl ZeroFilterStage {
    pub fn label(self) -> &'static str {
        match self {
            Self::InParser => "parser filters q <= 0 before selector",
            Self::BeforeSpecificity => "filters q <= 0 before specificity resolution",
            Self::AfterSpecificity => "resolves specificity before filtering q <= 0",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExactGuardScope {
    /// No exact-type override guard on wildcard matches.
    None,
    /// Tracks only q === 0 / q <= 0 exact types (misses positive-but-inferior exact overrides).
    RejectedOnly,
    /// Tracks exact types collected AFTER filtering q > 0 (misses q === 0 exact rejections).
    PositiveOnly,
    /// Tracks all unfiltered exact types before filtering q > 0.
    AllExact,
}

impl ExactGuardScope {
    pub fn label(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::RejectedOnly => "rejected exact types only (q === 0)",
            Self::PositiveOnly => "positive exact types only (collected after q > 0 filter)",
            Self::AllExact => "all exact types collected before q > 0 filter",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExactOverrideGuard {
    pub scope: ExactGuardScope,
    pub case_insensitive: bool,
    pub blocks_type_wildcard: bool,
    pub blocks_any_wildcard: bool,
}

impl Default for ExactOverrideGuard {
    fn default() -> Self {
        Self { scope: ExactGuardScope::None, case_insensitive: true, blocks_type_wildcard: false, blocks_any_wildcard: false }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SortOrder {
    QualityDescSpecificityDesc,
    QualityDescOnly,
    SpecificityDescQualityDesc,
    HeaderOrder,
}

impl SortOrder {
    pub fn label(self) -> &'static str {
        match self {
            Self::QualityDescSpecificityDesc => "quality desc, specificity desc",
            Self::QualityDescOnly => "quality desc",
            Self::SpecificityDescQualityDesc => "specificity desc, quality desc",
            Self::HeaderOrder => "header order",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FallbackPolicy {
    ConfiguredDefault,
    FirstOffer,
    Undefined,
}

impl FallbackPolicy {
    pub fn label(self) -> &'static str {
        match self {
            Self::ConfiguredDefault => "caller-configured default",
            Self::FirstOffer => "first server offer",
            Self::Undefined => "undefined / no match",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NegotiationModel {
    pub strategy: SelectionStrategy,
    pub zero_filter: ZeroFilterStage,
    /// Exclusive minimum quality threshold in thousandths (`q > 0` => `0`, no filter => `-1`).
    pub min_q_exclusive: i32,
    pub sort_order: SortOrder,
    pub exact_guard: ExactOverrideGuard,
    pub case_insensitive_exact: bool,
    pub case_insensitive_type_wildcard: bool,
    pub type_wildcard_matches: bool,
    pub any_wildcard_matches: bool,
    pub fallback: FallbackPolicy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedParserIr {
    pub name: String,
    pub path: String,
    pub source_digest: String,
    pub retains_zero_quality: bool,
    pub site: NegotiationSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NegotiationSelectorIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub selector_name: String,
    pub wrapper_name: Option<String>,
    pub model: NegotiationModel,
    pub selector_site: NegotiationSite,
    pub filter_site: Option<NegotiationSite>,
    pub match_site: Option<NegotiationSite>,
    pub guard_site: Option<NegotiationSite>,
    pub wrapper_site: Option<NegotiationSite>,
    pub parser: Option<LinkedParserIr>,
    pub opaque_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NegotiationProgramIr {
    pub selectors: Vec<NegotiationSelectorIr>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Extracts all HTTP content-negotiation selectors and their linked header parsers from `program`.
pub fn extract_program(program: &Program) -> NegotiationProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut source_files: Vec<(FileId, &str, &str)> = Vec::new();
    for (id, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), id);
        if is_eligible_file(file.kind, file.path.as_str())
            && file.parsed
            && let Some(text) = program.snapshot.text(&file.path)
        {
            source_files.push((id, file.path.as_str(), text));
        }
    }

    // Pass 1: Extract Accept/media-type header parsers.
    let mut parsers: Vec<ParserDef> = Vec::new();
    for &(file_id, path, text) in &source_files {
        if !might_contain_parser(text) {
            continue;
        }
        extract_file_parsers(file_id, path, text, &mut parsers);
    }

    let mut parser_by_export: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    for (idx, p) in parsers.iter().enumerate() {
        for exp in &p.exported_names {
            parser_by_export.entry((p.file_id, exp.clone())).or_insert(idx);
        }
    }

    // Pass 2: Extract negotiation selectors and link same-file or imported parsers.
    let mut selectors: Vec<NegotiationSelectorIr> = Vec::new();
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();

    for &(file_id, path, text) in &source_files {
        if !might_contain_selector(text) {
            continue;
        }
        let local_parsers: BTreeMap<String, usize> =
            parsers.iter().enumerate().filter(|(_, p)| p.file_id == file_id).map(|(i, p)| (p.local_name.clone(), i)).collect();
        let imported_parsers = resolve_imported_parsers(program, file_id, &path_to_id, &parser_by_export);
        extract_file_selectors(file_id, path, text, &parsers, &local_parsers, &imported_parsers, &mut seen_keys, &mut selectors);
    }

    selectors.sort_by(|a, b| a.key.cmp(&b.key));
    NegotiationProgramIr { selectors }
}

fn is_eligible_file(kind: FileKind, path: &str) -> bool {
    kind == FileKind::Source && !path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn might_contain_parser(text: &str) -> bool {
    text.contains("split(") && text.contains(',') && (text.contains(';') || text.contains("q="))
}

fn might_contain_selector(text: &str) -> bool {
    text.contains("/*") || text.contains("*/*") || (text.contains("split('/')") && text.contains('*'))
}

// ---------------------------------------------------------------------------
// Internal AST Function Collection
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ParserDef {
    file_id: FileId,
    path: String,
    digest: String,
    local_name: String,
    exported_names: Vec<String>,
    retains_zero_quality: bool,
    site: NegotiationSite,
}

#[derive(Clone, Copy)]
enum FnBodyRef<'a> {
    Block(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

#[derive(Clone)]
struct FnDecl<'a> {
    name: String,
    exported_names: Vec<String>,
    params: Vec<String>,
    body: FnBodyRef<'a>,
    span: Span,
}

fn collect_file_functions<'a>(stmts: &'a [Statement<'a>]) -> Vec<FnDecl<'a>> {
    let mut out = Vec::new();
    let mut exported: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for stmt in stmts {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                collect_decl_fns(&exp.declaration, true, &mut out);
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    let local = spec.local.name().to_string();
                    let exported_name = spec.exported.name().to_string();
                    exported.entry(local).or_default().push(exported_name);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|id| id.name.to_string()).unwrap_or_else(|| "default".to_string());
                    if let Some(body) = &f.body {
                        out.push(FnDecl {
                            name,
                            exported_names: vec!["default".to_string()],
                            params: extract_param_names(&f.params),
                            body: FnBodyRef::Block(&body.statements),
                            span: f.span,
                        });
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(arrow) => {
                    out.push(FnDecl {
                        name: "default".to_string(),
                        exported_names: vec!["default".to_string()],
                        params: extract_param_names(&arrow.params),
                        body: arrow_body_ref(&arrow.body),
                        span: arrow.span,
                    });
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    let name = f.id.as_ref().map(|id| id.name.to_string()).unwrap_or_else(|| "default".to_string());
                    if let Some(body) = &f.body {
                        out.push(FnDecl {
                            name,
                            exported_names: vec!["default".to_string()],
                            params: extract_param_names(&f.params),
                            body: FnBodyRef::Block(&body.statements),
                            span: f.span,
                        });
                    }
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    exported.entry(id.name.to_string()).or_default().push("default".to_string());
                }
                _ => {}
            },
            Statement::FunctionDeclaration(_) | Statement::VariableDeclaration(_) | Statement::ClassDeclaration(_) => {
                if let Some(decl) = stmt.as_declaration() {
                    collect_decl_fns(decl, false, &mut out);
                }
            }
            _ => {}
        }
    }

    for f in &mut out {
        if let Some(names) = exported.get(&f.name) {
            for n in names {
                if !f.exported_names.contains(n) {
                    f.exported_names.push(n.clone());
                }
            }
        }
    }
    out
}

fn collect_decl_fns<'a>(decl: &'a Declaration<'a>, is_exported: bool, out: &mut Vec<FnDecl<'a>>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body) {
                let name = id.name.to_string();
                let exported_names = if is_exported { vec![name.clone()] } else { Vec::new() };
                out.push(FnDecl {
                    name,
                    exported_names,
                    params: extract_param_names(&f.params),
                    body: FnBodyRef::Block(&body.statements),
                    span: f.span,
                });
            }
        }
        Declaration::VariableDeclaration(var) => collect_var_fns(var, is_exported, out),
        Declaration::ClassDeclaration(cls) => collect_class_fns(cls, is_exported, out),
        _ => {}
    }
}

fn collect_var_fns<'a>(var: &'a VariableDeclaration<'a>, is_exported: bool, out: &mut Vec<FnDecl<'a>>) {
    for d in &var.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.to_string();
        let exported_names = if is_exported { vec![name.clone()] } else { Vec::new() };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => out.push(FnDecl {
                name,
                exported_names,
                params: extract_param_names(&arrow.params),
                body: arrow_body_ref(&arrow.body),
                span: d.span,
            }),
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    out.push(FnDecl {
                        name,
                        exported_names,
                        params: extract_param_names(&f.params),
                        body: FnBodyRef::Block(&body.statements),
                        span: d.span,
                    });
                }
            }
            _ => {}
        }
    }
}

fn collect_class_fns<'a>(cls: &'a Class<'a>, is_exported: bool, out: &mut Vec<FnDecl<'a>>) {
    let cls_name = cls.id.as_ref().map(|id| id.name.as_str()).unwrap_or("Class");
    for elem in &cls.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        if m.kind != MethodDefinitionKind::Method {
            continue;
        }
        let Some(m_name) = prop_key_name(&m.key) else { continue };
        let Some(body) = &m.value.body else { continue };
        let full = format!("{cls_name}.{m_name}");
        let exported_names = if is_exported { vec![full.clone(), m_name.to_string()] } else { Vec::new() };
        out.push(FnDecl {
            name: full,
            exported_names,
            params: extract_param_names(&m.value.params),
            body: FnBodyRef::Block(&body.statements),
            span: m.span,
        });
    }
}

fn extract_param_names(params: &oxc_ast::ast::FormalParameters<'_>) -> Vec<String> {
    params
        .items
        .iter()
        .enumerate()
        .map(|(i, p)| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => id.name.to_string(),
            BindingPattern::AssignmentPattern(ap) => match &ap.left {
                BindingPattern::BindingIdentifier(id) => id.name.to_string(),
                _ => format!("__param_{i}"),
            },
            _ => format!("__param_{i}"),
        })
        .collect()
}

fn arrow_body_ref<'a>(body: &'a ArrowFunctionBody<'a>) -> FnBodyRef<'a> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => FnBodyRef::Block(&b.statements),
        other => other.as_expression().map(FnBodyRef::Expr).unwrap_or(FnBodyRef::Block(&[])),
    }
}

// ---------------------------------------------------------------------------
// Pass 1: HTTP Accept Header Parser Extraction
// ---------------------------------------------------------------------------

fn extract_file_parsers(file_id: FileId, path: &str, text: &str, out: &mut Vec<ParserDef>) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let digest = source_digest(text);
    let fns = collect_file_functions(&parsed.program.body);

    for f in &fns {
        let mut facts = ParserScanFacts::default();
        scan_parser_body(f.body, &mut facts);
        if facts.splits_comma && facts.splits_semicolon && facts.parses_quality {
            out.push(ParserDef {
                file_id,
                path: path.to_string(),
                digest: digest.clone(),
                local_name: f.name.clone(),
                exported_names: f.exported_names.clone(),
                retains_zero_quality: !facts.drops_zero_quality,
                site: make_site(path, text, &lines, f.span, "Accept header parser"),
            });
        }
    }
}

#[derive(Default)]
struct ParserScanFacts {
    splits_comma: bool,
    splits_semicolon: bool,
    parses_quality: bool,
    drops_zero_quality: bool,
    type_prop: Option<String>,
    quality_prop: Option<String>,
}

fn scan_parser_body(body: FnBodyRef<'_>, facts: &mut ParserScanFacts) {
    match body {
        FnBodyRef::Block(stmts) => {
            for s in stmts {
                scan_parser_stmt(s, facts);
            }
        }
        FnBodyRef::Expr(e) => scan_parser_expr(e, facts),
    }
}

fn scan_parser_stmt(stmt: &Statement<'_>, facts: &mut ParserScanFacts) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    scan_parser_expr(init, facts);
                }
            }
        }
        Statement::ExpressionStatement(e) => scan_parser_expr(&e.expression, facts),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_parser_expr(arg, facts);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_parser_stmt(s, facts);
            }
        }
        Statement::IfStatement(i) => {
            scan_parser_expr(&i.test, facts);
            if expr_tests_zero_or_le_zero(&i.test) && stmt_is_skip_branch(&i.consequent) {
                facts.drops_zero_quality = true;
            }
            scan_parser_stmt(&i.consequent, facts);
            if let Some(alt) = &i.alternate {
                scan_parser_stmt(alt, facts);
            }
        }
        Statement::ForStatement(f) => {
            if let Some(body) = Some(&f.body) {
                scan_parser_stmt(body, facts);
            }
        }
        Statement::ForOfStatement(f) => {
            scan_parser_expr(&f.right, facts);
            scan_parser_stmt(&f.body, facts);
        }
        Statement::ForInStatement(f) => {
            scan_parser_expr(&f.right, facts);
            scan_parser_stmt(&f.body, facts);
        }
        Statement::WhileStatement(w) => {
            scan_parser_expr(&w.test, facts);
            scan_parser_stmt(&w.body, facts);
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_parser_stmt(s, facts);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    scan_parser_stmt(s, facts);
                }
            }
        }
        _ => {}
    }
}

fn scan_parser_expr(expr: &Expression<'_>, facts: &mut ParserScanFacts) {
    let e = unwrap_expr(expr);
    match e {
        Expression::CallExpression(call) => {
            scan_parser_expr(&call.callee, facts);
            if let Some(method) = member_method_name(&call.callee) {
                match method {
                    "split" => {
                        if let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression()) {
                            if let Some(lit) = string_literal(arg0) {
                                if lit.contains(',') {
                                    facts.splits_comma = true;
                                }
                                if lit.contains(';') {
                                    facts.splits_semicolon = true;
                                }
                            } else if let Expression::RegExpLiteral(re) = unwrap_expr(arg0) {
                                let pat = re.regex.pattern.text.as_str();
                                if pat.contains(',') {
                                    facts.splits_comma = true;
                                }
                                if pat.contains(';') {
                                    facts.splits_semicolon = true;
                                }
                            }
                        }
                    }
                    "parseFloat" => facts.parses_quality = true,
                    "filter" => {
                        if let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                            && let Some((param, body)) = extract_callback(cb)
                            && callback_filters_positive_quality(&param, body).is_some()
                        {
                            facts.drops_zero_quality = true;
                        }
                    }
                    _ => {}
                }
            } else if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && matches!(id.name.as_str(), "Number" | "parseFloat")
            {
                facts.parses_quality = true;
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_parser_expr(ae, facts);
                }
            }
        }
        Expression::UnaryExpression(u) => {
            if u.operator == UnaryOperator::UnaryPlus {
                facts.parses_quality = true;
            }
            scan_parser_expr(&u.argument, facts);
        }
        Expression::BinaryExpression(b) => {
            scan_parser_expr(&b.left, facts);
            scan_parser_expr(&b.right, facts);
        }
        Expression::LogicalExpression(l) => {
            // `parseFloat(...) || 1` or `Number(...) || 1` collapses q=0 to 1.
            if l.operator == LogicalOperator::Or && is_num_lit(&l.right, 1.0) && expr_is_numeric_parse(&l.left) {
                facts.drops_zero_quality = true;
            }
            scan_parser_expr(&l.left, facts);
            scan_parser_expr(&l.right, facts);
        }
        Expression::ConditionalExpression(c) => {
            scan_parser_expr(&c.test, facts);
            scan_parser_expr(&c.consequent, facts);
            scan_parser_expr(&c.alternate, facts);
        }
        Expression::ArrowFunctionExpression(a) => scan_parser_body(arrow_body_ref(&a.body), facts),
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                scan_parser_body(FnBodyRef::Block(&body.statements), facts);
            }
        }
        Expression::ObjectExpression(obj) => {
            let mut string_like: Option<String> = None;
            let mut num_like: Option<String> = None;
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    if let Some(k) = prop_key_name(&p.key) {
                        if expr_is_numeric_parse(&p.value) || expr_mentions_default_one(&p.value) {
                            num_like.get_or_insert_with(|| k.to_string());
                            facts.parses_quality = true;
                        } else if string_like.is_none() && !matches!(unwrap_expr(&p.value), Expression::ObjectExpression(_)) {
                            string_like = Some(k.to_string());
                        }
                    }
                    scan_parser_expr(&p.value, facts);
                }
            }
            if num_like.is_some() {
                if facts.quality_prop.is_none() {
                    facts.quality_prop = num_like;
                }
                if facts.type_prop.is_none() {
                    facts.type_prop = string_like;
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(ae) = elem.as_expression() {
                    scan_parser_expr(ae, facts);
                }
            }
        }
        Expression::AssignmentExpression(a) => scan_parser_expr(&a.right, facts),
        Expression::StaticMemberExpression(m) => scan_parser_expr(&m.object, facts),
        Expression::ComputedMemberExpression(m) => {
            scan_parser_expr(&m.object, facts);
            scan_parser_expr(&m.expression, facts);
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                scan_parser_expr(&call.callee, facts);
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        scan_parser_expr(ae, facts);
                    }
                }
            }
            ChainElement::StaticMemberExpression(m) => scan_parser_expr(&m.object, facts),
            ChainElement::ComputedMemberExpression(m) => {
                scan_parser_expr(&m.object, facts);
                scan_parser_expr(&m.expression, facts);
            }
            _ => {}
        },
        _ => {}
    }
}

fn expr_is_numeric_parse(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if matches!(id.name.as_str(), "Number" | "parseFloat"))
                || member_method_name(&call.callee) == Some("parseFloat")
        }
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::UnaryPlus,
        Expression::ConditionalExpression(c) => expr_is_numeric_parse(&c.consequent) || expr_is_numeric_parse(&c.alternate),
        _ => false,
    }
}

fn expr_mentions_default_one(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => is_num_lit(&l.right, 1.0) || expr_mentions_default_one(&l.left),
        Expression::ConditionalExpression(c) => is_num_lit(&c.consequent, 1.0) || is_num_lit(&c.alternate, 1.0),
        Expression::CallExpression(call) => call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_mentions_default_one)),
        _ => false,
    }
}

fn expr_tests_zero_or_le_zero(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::LessEqualThan => is_num_lit(&b.right, 0.0),
            BinaryOperator::GreaterEqualThan => is_num_lit(&b.left, 0.0),
            _ => false,
        },
        Expression::LogicalExpression(l) => expr_tests_zero_or_le_zero(&l.left) || expr_tests_zero_or_le_zero(&l.right),
        _ => false,
    }
}

fn stmt_is_skip_branch(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(|s| matches!(s, Statement::ContinueStatement(_))),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Symbolic Mini-Evaluator for Pure String Specificity & Matcher Helpers
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
enum MiniVal {
    Str(String),
    Num(f64),
    Bool(bool),
    Arr(Vec<MiniVal>),
    Undef,
}

impl MiniVal {
    fn as_bool(&self) -> bool {
        match self {
            Self::Bool(b) => *b,
            Self::Num(n) => *n != 0.0 && !n.is_nan(),
            Self::Str(s) => !s.is_empty(),
            Self::Arr(_) => true,
            Self::Undef => false,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_num(&self) -> Option<f64> {
        match self {
            Self::Num(n) => Some(*n),
            _ => None,
        }
    }
}

struct MiniEnv {
    vars: BTreeMap<String, MiniVal>,
    steps: usize,
}

impl MiniEnv {
    fn new(bindings: Vec<(String, MiniVal)>) -> Self {
        Self { vars: bindings.into_iter().collect(), steps: 0 }
    }

    fn tick(&mut self) -> Option<()> {
        self.steps += 1;
        (self.steps <= 96).then_some(())
    }
}

fn eval_fn_body(body: FnBodyRef<'_>, env: &mut MiniEnv) -> Option<MiniVal> {
    match body {
        FnBodyRef::Expr(e) => eval_expr(e, env),
        FnBodyRef::Block(stmts) => match eval_stmts(stmts, env)? {
            Some(ret) => Some(ret),
            None => Some(MiniVal::Undef),
        },
    }
}

fn eval_stmts(stmts: &[Statement<'_>], env: &mut MiniEnv) -> Option<Option<MiniVal>> {
    for stmt in stmts {
        env.tick()?;
        match stmt {
            Statement::ReturnStatement(r) => {
                let v = match &r.argument {
                    Some(arg) => eval_expr(arg, env)?,
                    None => MiniVal::Undef,
                };
                return Some(Some(v));
            }
            Statement::IfStatement(i) => {
                let cond = eval_expr(&i.test, env)?.as_bool();
                if cond {
                    if let Some(ret) = eval_stmt_one(&i.consequent, env)? {
                        return Some(Some(ret));
                    }
                } else if let Some(alt) = &i.alternate
                    && let Some(ret) = eval_stmt_one(alt, env)?
                {
                    return Some(Some(ret));
                }
            }
            Statement::VariableDeclaration(var) => {
                for d in &var.declarations {
                    let val = match &d.init {
                        Some(init) => eval_expr(init, env)?,
                        None => MiniVal::Undef,
                    };
                    bind_mini_pattern(&d.id, val, env)?;
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(ret) = eval_stmts(&b.body, env)? {
                    return Some(Some(ret));
                }
            }
            Statement::ExpressionStatement(es) => {
                let _ = eval_expr(&es.expression, env)?;
            }
            _ => return None,
        }
    }
    Some(None)
}

fn eval_stmt_one(stmt: &Statement<'_>, env: &mut MiniEnv) -> Option<Option<MiniVal>> {
    match stmt {
        Statement::BlockStatement(b) => eval_stmts(&b.body, env),
        other => eval_stmts(std::slice::from_ref(other), env),
    }
}

fn bind_mini_pattern(pat: &BindingPattern<'_>, val: MiniVal, env: &mut MiniEnv) -> Option<()> {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            env.vars.insert(id.name.to_string(), val);
            Some(())
        }
        BindingPattern::ArrayPattern(arr) => {
            let MiniVal::Arr(elems) = val else { return None };
            for (idx, elem) in arr.elements.iter().enumerate() {
                if let Some(sub) = elem.as_binding_pattern() {
                    let v = elems.get(idx).cloned().unwrap_or(MiniVal::Undef);
                    bind_mini_pattern(sub, v, env)?;
                }
            }
            Some(())
        }
        _ => None,
    }
}

fn eval_expr(expr: &Expression<'_>, env: &mut MiniEnv) -> Option<MiniVal> {
    env.tick()?;
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => Some(MiniVal::Str(s.value.as_str()?.to_string())),
        Expression::NumericLiteral(n) => Some(MiniVal::Num(n.value)),
        Expression::BooleanLiteral(b) => Some(MiniVal::Bool(b.value)),
        Expression::NullLiteral(_) => Some(MiniVal::Undef),
        Expression::Identifier(id) => {
            if id.name.as_str() == "undefined" {
                Some(MiniVal::Undef)
            } else {
                env.vars.get(id.name.as_str()).cloned()
            }
        }
        Expression::UnaryExpression(u) => {
            let v = eval_expr(&u.argument, env)?;
            match u.operator {
                UnaryOperator::LogicalNot => Some(MiniVal::Bool(!v.as_bool())),
                UnaryOperator::UnaryNegation => Some(MiniVal::Num(-v.as_num()?)),
                UnaryOperator::UnaryPlus => Some(MiniVal::Num(v.as_num()?)),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_expr(&b.left, env)?;
            let r = eval_expr(&b.right, env)?;
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(MiniVal::Bool(l == r)),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(MiniVal::Bool(l != r)),
                BinaryOperator::Addition => match (&l, &r) {
                    (MiniVal::Num(a), MiniVal::Num(b)) => Some(MiniVal::Num(a + b)),
                    (MiniVal::Str(a), MiniVal::Str(b)) => Some(MiniVal::Str(format!("{a}{b}"))),
                    _ => None,
                },
                BinaryOperator::Subtraction => Some(MiniVal::Num(l.as_num()? - r.as_num()?)),
                BinaryOperator::LessThan => Some(MiniVal::Bool(l.as_num()? < r.as_num()?)),
                BinaryOperator::LessEqualThan => Some(MiniVal::Bool(l.as_num()? <= r.as_num()?)),
                BinaryOperator::GreaterThan => Some(MiniVal::Bool(l.as_num()? > r.as_num()?)),
                BinaryOperator::GreaterEqualThan => Some(MiniVal::Bool(l.as_num()? >= r.as_num()?)),
                _ => None,
            }
        }
        Expression::LogicalExpression(l) => {
            let lv = eval_expr(&l.left, env)?;
            match l.operator {
                LogicalOperator::And => {
                    if lv.as_bool() {
                        eval_expr(&l.right, env)
                    } else {
                        Some(lv)
                    }
                }
                LogicalOperator::Or => {
                    if lv.as_bool() {
                        Some(lv)
                    } else {
                        eval_expr(&l.right, env)
                    }
                }
                LogicalOperator::Coalesce => {
                    if matches!(lv, MiniVal::Undef) {
                        eval_expr(&l.right, env)
                    } else {
                        Some(lv)
                    }
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            if eval_expr(&c.test, env)?.as_bool() {
                eval_expr(&c.consequent, env)
            } else {
                eval_expr(&c.alternate, env)
            }
        }
        Expression::StaticMemberExpression(m) => {
            let obj = eval_expr(&m.object, env)?;
            if m.property.name.as_str() == "length" {
                return match obj {
                    MiniVal::Str(s) => Some(MiniVal::Num(s.chars().count() as f64)),
                    MiniVal::Arr(a) => Some(MiniVal::Num(a.len() as f64)),
                    _ => None,
                };
            }
            None
        }
        Expression::ComputedMemberExpression(m) => {
            let obj = eval_expr(&m.object, env)?;
            let idx = eval_expr(&m.expression, env)?.as_num()? as isize;
            if idx < 0 {
                return Some(MiniVal::Undef);
            }
            match obj {
                MiniVal::Arr(a) => Some(a.get(idx as usize).cloned().unwrap_or(MiniVal::Undef)),
                MiniVal::Str(s) => Some(s.chars().nth(idx as usize).map(|c| MiniVal::Str(c.to_string())).unwrap_or(MiniVal::Undef)),
                _ => None,
            }
        }
        Expression::CallExpression(call) => eval_method_call(call, env),
        _ => None,
    }
}

fn eval_method_call(call: &CallExpression<'_>, env: &mut MiniEnv) -> Option<MiniVal> {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
    let recv = eval_expr(&mem.object, env)?;
    let method = mem.property.name.as_str();
    let mut args = Vec::with_capacity(call.arguments.len());
    for a in &call.arguments {
        args.push(eval_expr(a.as_expression()?, env)?);
    }
    let s = recv.as_str()?;
    match method {
        "toLowerCase" | "toLocaleLowerCase" => Some(MiniVal::Str(s.to_ascii_lowercase())),
        "toUpperCase" | "toLocaleUpperCase" => Some(MiniVal::Str(s.to_ascii_uppercase())),
        "trim" => Some(MiniVal::Str(s.trim().to_string())),
        "endsWith" => Some(MiniVal::Bool(s.ends_with(args.first()?.as_str()?))),
        "startsWith" => Some(MiniVal::Bool(s.starts_with(args.first()?.as_str()?))),
        "includes" => Some(MiniVal::Bool(s.contains(args.first()?.as_str()?))),
        "split" => {
            let sep = args.first()?.as_str()?;
            Some(MiniVal::Arr(s.split(sep).map(|p| MiniVal::Str(p.to_string())).collect()))
        }
        "slice" => {
            let chars: Vec<char> = s.chars().collect();
            let len = chars.len() as isize;
            let start_raw = args.first().and_then(|v| v.as_num()).unwrap_or(0.0) as isize;
            let end_raw = args.get(1).and_then(|v| v.as_num()).map(|n| n as isize).unwrap_or(len);
            let norm = |i: isize| if i < 0 { (len + i).max(0) } else { i.min(len) } as usize;
            let st = norm(start_raw);
            let en = norm(end_raw);
            let sliced = if st >= en { String::new() } else { chars[st..en].iter().collect() };
            Some(MiniVal::Str(sliced))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Specificity & Matcher Helper Classification
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct SpecificityHelper {
    any_rank: i32,
    type_wild_rank: i32,
    exact_rank: i32,
}

impl SpecificityHelper {
    fn higher_is_more_specific(self) -> bool {
        self.exact_rank > self.type_wild_rank && self.type_wild_rank > self.any_rank
    }

    fn lower_is_more_specific(self) -> bool {
        self.exact_rank < self.type_wild_rank && self.type_wild_rank < self.any_rank
    }
}

#[derive(Debug, Clone, Copy)]
struct MatcherHelper {
    any_wildcard_matches: bool,
    type_wildcard_matches: bool,
    case_insensitive_exact: bool,
    case_insensitive_type_wildcard: bool,
}

fn classify_specificity_helper(f: &FnDecl<'_>) -> Option<SpecificityHelper> {
    if f.params.len() != 1 {
        return None;
    }
    let p = &f.params[0];
    let eval_one = |sample: &str| -> Option<i32> {
        let mut env = MiniEnv::new(vec![(p.clone(), MiniVal::Str(sample.to_string()))]);
        let v = eval_fn_body(f.body, &mut env)?.as_num()?;
        if v.fract() != 0.0 || v.abs() > 100.0 {
            return None;
        }
        Some(v as i32)
    };
    let any_rank = eval_one("*/*")?;
    let type_wild_rank = eval_one("text/*")?;
    let exact_rank = eval_one("text/html")?;
    if any_rank == type_wild_rank || type_wild_rank == exact_rank || any_rank == exact_rank {
        return None;
    }
    // Sanity check: another exact type must agree with exact_rank.
    if eval_one("application/json")? != exact_rank || eval_one("application/*")? != type_wild_rank {
        return None;
    }
    Some(SpecificityHelper { any_rank, type_wild_rank, exact_rank })
}

fn classify_matcher_helper(f: &FnDecl<'_>) -> Option<MatcherHelper> {
    if f.params.len() < 2 {
        return None;
    }
    let p0 = &f.params[0];
    let p1 = &f.params[1];
    let eval_pair = |a: &str, b: &str| -> Option<bool> {
        let mut env = MiniEnv::new(vec![(p0.clone(), MiniVal::Str(a.to_string())), (p1.clone(), MiniVal::Str(b.to_string()))]);
        Some(eval_fn_body(f.body, &mut env)?.as_bool())
    };

    // Check exact match sanity first.
    if !eval_pair("text/html", "text/html")? || eval_pair("text/html", "application/json")? {
        return None;
    }

    // Determine argument order (range_first vs offer_first) by probing `text/*` against `text/html`.
    let wild_first = eval_pair("text/*", "text/html")? && !eval_pair("text/*", "application/json")?;
    let wild_second = eval_pair("text/html", "text/*")? && !eval_pair("application/json", "text/*")?;
    let (range_first, type_wildcard_matches) = match (wild_first, wild_second) {
        (true, false) => (true, true),
        (false, true) => (false, true),
        (true, true) => (true, true),
        (false, false) => {
            // Check if `*/*` distinguishes range vs offer, else still allow exact-only matcher.
            let any_first = eval_pair("*/*", "text/html")?;
            let any_second = eval_pair("text/html", "*/*")?;
            if any_first && !any_second {
                (true, false)
            } else if any_second && !any_first {
                (false, false)
            } else {
                return None;
            }
        }
    };

    let probe = |range: &str, offer: &str| -> Option<bool> { if range_first { eval_pair(range, offer) } else { eval_pair(offer, range) } };

    let any_wildcard_matches = probe("*/*", "text/html")?;
    let case_insensitive_exact = probe("TEXT/HTML", "text/html")? && probe("text/html", "TEXT/HTML")?;
    let case_insensitive_type_wildcard =
        if type_wildcard_matches { probe("TEXT/*", "text/html")? && probe("text/*", "Text/Plain")? } else { case_insensitive_exact };

    Some(MatcherHelper { any_wildcard_matches, type_wildcard_matches, case_insensitive_exact, case_insensitive_type_wildcard })
}

// ---------------------------------------------------------------------------
// Pass 2: Selector & Wrapper Extraction
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn extract_file_selectors(
    file_id: FileId,
    path: &str,
    text: &str,
    parsers: &[ParserDef],
    local_parsers: &BTreeMap<String, usize>,
    imported_parsers: &BTreeMap<(String, String), usize>,
    seen_keys: &mut BTreeSet<String>,
    out: &mut Vec<NegotiationSelectorIr>,
) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, SourceType::from_path(path).unwrap_or_default()).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let digest = source_digest(text);
    let fns = collect_file_functions(&parsed.program.body);

    // Map local import aliases -> parser index.
    let mut parser_aliases: BTreeMap<String, usize> = local_parsers.clone();
    for stmt in &parsed.program.body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(specifiers) = &imp.specifiers else { continue };
        for s in specifiers {
            match s {
                ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    let imported = named.imported.name().to_string();
                    if let Some(&p_idx) = imported_parsers.get(&(spec.to_string(), imported)) {
                        parser_aliases.insert(named.local.name.to_string(), p_idx);
                    }
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                    if let Some(&p_idx) = imported_parsers.get(&(spec.to_string(), "default".to_string())) {
                        parser_aliases.insert(def.local.name.to_string(), p_idx);
                    }
                }
                _ => {}
            }
        }
    }

    // Classify local specificity & matcher helpers.
    let mut spec_helpers: BTreeMap<String, SpecificityHelper> = BTreeMap::new();
    let mut matcher_helpers: BTreeMap<String, MatcherHelper> = BTreeMap::new();
    for f in &fns {
        if let Some(sh) = classify_specificity_helper(f) {
            spec_helpers.insert(f.name.clone(), sh);
        }
        if let Some(mh) = classify_matcher_helper(f) {
            matcher_helpers.insert(f.name.clone(), mh);
        }
    }

    // Analyze selector candidates in this file.
    let mut extracted: Vec<NegotiationSelectorIr> = Vec::new();
    let mut selector_idx_by_name: BTreeMap<String, usize> = BTreeMap::new();

    for f in &fns {
        if spec_helpers.contains_key(&f.name) || matcher_helpers.contains_key(&f.name) {
            continue;
        }
        if let Some(sel) = analyze_selector_fn(path, text, &lines, &digest, f, &spec_helpers, &matcher_helpers, parsers, &parser_aliases) {
            let idx = extracted.len();
            selector_idx_by_name.insert(f.name.clone(), idx);
            extracted.push(sel);
        }
    }

    // Link wrapper entrypoints (e.g. `accepts(c, options)` calling `parseAccept` + `defaultMatch`)
    // and detect opaque wrappers whose parser feeds an unknown/custom matcher with no default.
    for f in &fns {
        if selector_idx_by_name.contains_key(&f.name) || spec_helpers.contains_key(&f.name) || matcher_helpers.contains_key(&f.name) {
            continue;
        }
        let Some((parser_idx, target_sel, opaque_custom)) = analyze_wrapper_fn(f, &parser_aliases, &selector_idx_by_name) else {
            continue;
        };
        let p = &parsers[parser_idx];
        let linked = LinkedParserIr {
            name: p.local_name.clone(),
            path: p.path.clone(),
            source_digest: p.digest.clone(),
            retains_zero_quality: p.retains_zero_quality,
            site: p.site.clone(),
        };
        if let Some(sel_idx) = target_sel {
            let sel = &mut extracted[sel_idx];
            if sel.wrapper_name.is_none() {
                sel.wrapper_name = Some(f.name.clone());
                sel.wrapper_site = Some(make_site(path, text, &lines, f.span, "negotiation entrypoint"));
            }
            if !p.retains_zero_quality {
                sel.model.zero_filter = ZeroFilterStage::InParser;
            }
            if sel.parser.is_none() {
                sel.parser = Some(linked);
            }
        } else if let Some(reason) = opaque_custom {
            let key = format!("{path}::{}::opaque", f.name);
            if seen_keys.insert(key.clone()) {
                out.push(NegotiationSelectorIr {
                    key,
                    path: path.to_string(),
                    source_digest: digest.clone(),
                    selector_name: f.name.clone(),
                    wrapper_name: Some(f.name.clone()),
                    model: NegotiationModel {
                        strategy: SelectionStrategy::RangeFirst,
                        zero_filter: if p.retains_zero_quality { ZeroFilterStage::BeforeSpecificity } else { ZeroFilterStage::InParser },
                        min_q_exclusive: 0,
                        sort_order: SortOrder::QualityDescSpecificityDesc,
                        exact_guard: ExactOverrideGuard::default(),
                        case_insensitive_exact: true,
                        case_insensitive_type_wildcard: true,
                        type_wildcard_matches: true,
                        any_wildcard_matches: false,
                        fallback: FallbackPolicy::ConfiguredDefault,
                    },
                    selector_site: make_site(path, text, &lines, f.span, "negotiation entrypoint"),
                    filter_site: None,
                    match_site: None,
                    guard_site: None,
                    wrapper_site: None,
                    parser: Some(linked),
                    opaque_reason: Some(reason),
                });
            }
        }
    }

    let _ = file_id;
    for sel in extracted {
        if seen_keys.insert(sel.key.clone()) {
            out.push(sel);
        }
    }
}

#[derive(Debug, Clone)]
struct GuardVarInfo {
    scope: ExactGuardScope,
    case_insensitive: bool,
    site_span: Span,
}

#[derive(Debug, Clone)]
struct PipelineState {
    raw_range_vars: BTreeSet<String>,
    filtered_range_vars: BTreeSet<String>,
    filter_min_q: Option<i32>,
    filter_span: Option<Span>,
    sort_order: Option<SortOrder>,
    guard_vars: BTreeMap<String, GuardVarInfo>,
    linked_parser_idx: Option<usize>,
    matcher_used: Option<MatcherHelper>,
    match_span: Option<Span>,
    applied_guard: Option<(ExactOverrideGuard, Span)>,
    fallback: FallbackPolicy,
    offer_first_score_loop: bool,
    offer_first_uses_filtered: bool,
    opaque_reason: Option<String>,
}

impl Default for PipelineState {
    fn default() -> Self {
        Self {
            raw_range_vars: BTreeSet::new(),
            filtered_range_vars: BTreeSet::new(),
            filter_min_q: None,
            filter_span: None,
            sort_order: None,
            guard_vars: BTreeMap::new(),
            linked_parser_idx: None,
            matcher_used: None,
            match_span: None,
            applied_guard: None,
            fallback: FallbackPolicy::Undefined,
            offer_first_score_loop: false,
            offer_first_uses_filtered: false,
            opaque_reason: None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_selector_fn(
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    f: &FnDecl<'_>,
    spec_helpers: &BTreeMap<String, SpecificityHelper>,
    matcher_helpers: &BTreeMap<String, MatcherHelper>,
    parsers: &[ParserDef],
    parser_aliases: &BTreeMap<String, usize>,
) -> Option<NegotiationSelectorIr> {
    let FnBodyRef::Block(stmts) = f.body else { return None };
    let mut st = PipelineState::default();
    if let Some(p0) = f.params.first() {
        st.raw_range_vars.insert(p0.clone());
    }
    if let Some(p1) = f.params.get(1) {
        st.raw_range_vars.insert(p1.clone());
    }

    // Track local inline helper closures declared inside the selector body too.
    let mut local_specs = spec_helpers.clone();
    let mut local_matchers = matcher_helpers.clone();
    for s in stmts {
        if let Some(decl) = s.as_declaration() {
            let mut inner = Vec::new();
            collect_decl_fns(decl, false, &mut inner);
            for inf in &inner {
                if let Some(sh) = classify_specificity_helper(inf) {
                    local_specs.insert(inf.name.clone(), sh);
                }
                if let Some(mh) = classify_matcher_helper(inf) {
                    local_matchers.insert(inf.name.clone(), mh);
                }
            }
        }
    }

    for stmt in stmts {
        visit_selector_stmt(stmt, &mut st, &local_specs, &local_matchers, parser_aliases);
    }

    // Confirm this function actually performs media-type negotiation selection.
    let matcher = st.matcher_used?;
    if !matcher.type_wildcard_matches && !matcher.any_wildcard_matches {
        return None;
    }
    let has_negotiation_structure = st.filter_min_q.is_some()
        || st.sort_order.is_some()
        || st.offer_first_score_loop
        || st.linked_parser_idx.is_some()
        || st.applied_guard.is_some();
    if !has_negotiation_structure {
        return None;
    }

    let parser = st.linked_parser_idx.map(|idx| {
        let p = &parsers[idx];
        LinkedParserIr {
            name: p.local_name.clone(),
            path: p.path.clone(),
            source_digest: p.digest.clone(),
            retains_zero_quality: p.retains_zero_quality,
            site: p.site.clone(),
        }
    });

    let strategy = if st.offer_first_score_loop { SelectionStrategy::OfferSpecificityFirst } else { SelectionStrategy::RangeFirst };

    let (exact_guard, guard_site) = match st.applied_guard {
        Some((g, sp)) => (g, Some(make_site(path, text, lines, sp, "exact-type shadowing guard"))),
        None => (ExactOverrideGuard::default(), None),
    };

    let parser_drops_zero = parser.as_ref().is_some_and(|p| !p.retains_zero_quality);
    let zero_filter = if parser_drops_zero {
        ZeroFilterStage::InParser
    } else if strategy == SelectionStrategy::OfferSpecificityFirst {
        if st.offer_first_uses_filtered { ZeroFilterStage::BeforeSpecificity } else { ZeroFilterStage::AfterSpecificity }
    } else if exact_guard.scope == ExactGuardScope::AllExact {
        ZeroFilterStage::AfterSpecificity
    } else if st.filter_min_q.is_some() {
        ZeroFilterStage::BeforeSpecificity
    } else {
        ZeroFilterStage::AfterSpecificity
    };

    let model = NegotiationModel {
        strategy,
        zero_filter,
        min_q_exclusive: st.filter_min_q.unwrap_or(0),
        sort_order: st.sort_order.unwrap_or(SortOrder::HeaderOrder),
        exact_guard,
        case_insensitive_exact: matcher.case_insensitive_exact,
        case_insensitive_type_wildcard: matcher.case_insensitive_type_wildcard,
        type_wildcard_matches: matcher.type_wildcard_matches,
        any_wildcard_matches: matcher.any_wildcard_matches,
        fallback: st.fallback,
    };

    let key = format!("{path}::{}", f.name);
    Some(NegotiationSelectorIr {
        key,
        path: path.to_string(),
        source_digest: digest.to_string(),
        selector_name: f.name.clone(),
        wrapper_name: None,
        model,
        selector_site: make_site(path, text, lines, f.span, "content-negotiation selector"),
        filter_site: st.filter_span.map(|sp| make_site(path, text, lines, sp, "quality filter / sort pipeline")),
        match_site: st.match_span.map(|sp| make_site(path, text, lines, sp, "offer wildcard match")),
        guard_site,
        wrapper_site: None,
        parser,
        opaque_reason: st.opaque_reason,
    })
}

fn visit_selector_stmt(
    stmt: &Statement<'_>,
    st: &mut PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
    parser_aliases: &BTreeMap<String, usize>,
) {
    match stmt {
        Statement::VariableDeclaration(var) => {
            for d in &var.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                let name = id.name.to_string();
                let init_u = unwrap_expr(init);

                // Direct parser call: `const accepts = parseAccept(header)`
                if let Expression::CallExpression(call) = init_u
                    && let Expression::Identifier(cid) = unwrap_expr(&call.callee)
                    && let Some(&p_idx) = parser_aliases.get(cid.name.as_str())
                {
                    st.linked_parser_idx = Some(p_idx);
                    st.raw_range_vars.insert(name.clone());
                    continue;
                }

                // Exact-override Set/Map construction: `const exactTypes = new Set(...)`
                if let Some(guard_info) = analyze_exact_set_init(init_u, d.span, st, specs) {
                    st.guard_vars.insert(name, guard_info);
                    continue;
                }

                // Range filter / sort pipeline: `const ranked = accepts.filter(...).sort(...)`
                if let Some((is_filtered, min_q, sort_ord, span)) = analyze_range_pipeline(init_u, st, specs) {
                    if is_filtered {
                        st.filtered_range_vars.insert(name.clone());
                        if let Some(mq) = min_q {
                            st.filter_min_q = Some(mq);
                        }
                        st.filter_span.get_or_insert(span);
                    } else {
                        st.raw_range_vars.insert(name.clone());
                    }
                    if let Some(so) = sort_ord {
                        st.sort_order = Some(so);
                        st.filter_span.get_or_insert(span);
                    }
                    continue;
                }

                // Offer-first `.map(...)` or `.reduce(...)` scoring
                inspect_expr_for_match(init_u, st, specs, matchers);
            }
        }
        Statement::ExpressionStatement(es) => {
            let e = unwrap_expr(&es.expression);
            // In-place `.sort(...)` call on a range variable
            if let Expression::CallExpression(call) = e
                && member_method_name(&call.callee) == Some("sort")
                && let Some(so) = analyze_sort_call(call, specs)
            {
                st.sort_order = Some(so);
                st.filter_span.get_or_insert(call.span);
            }
            inspect_expr_for_match(e, st, specs, matchers);
        }
        Statement::ForOfStatement(fo) => {
            let iter_ident = expr_root_ident(&fo.right);
            let iterates_filtered = iter_ident.as_deref().is_some_and(|v| st.filtered_range_vars.contains(v));
            let iterates_raw = iter_ident.as_deref().is_some_and(|v| st.raw_range_vars.contains(v));

            // Check if this loop populates an empty `new Set()` exact-type guard
            if (iterates_raw || iterates_filtered)
                && let Some((set_var, scope, ci)) = detect_loop_guard_population(&fo.body, iterates_filtered, specs)
            {
                st.guard_vars.insert(set_var, GuardVarInfo { scope, case_insensitive: ci, site_span: fo.span });
            }

            // Check if this is an offer-first specificity scoring loop (`for (const offer of offers)`)
            if detect_offer_first_scoring_loop(iter_ident.as_deref(), &fo.body, st, specs, matchers) {
                st.offer_first_score_loop = true;
                st.match_span.get_or_insert(fo.span);
                return;
            }

            // Otherwise inspect body (range-first loop calling `.find(...)` or nested offer loop)
            visit_loop_body(&fo.body, st, specs, matchers, parser_aliases);
        }
        Statement::ForStatement(f) => {
            visit_loop_body(&f.body, st, specs, matchers, parser_aliases);
        }
        Statement::IfStatement(i) => {
            inspect_expr_for_match(&i.test, st, specs, matchers);
            visit_selector_stmt(&i.consequent, st, specs, matchers, parser_aliases);
            if let Some(alt) = &i.alternate {
                visit_selector_stmt(alt, st, specs, matchers, parser_aliases);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_selector_stmt(s, st, specs, matchers, parser_aliases);
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                inspect_expr_for_match(arg, st, specs, matchers);
                if st.matcher_used.is_some() {
                    st.fallback = classify_fallback_return(arg);
                }
            }
        }
        _ => {}
    }
}

fn visit_loop_body(
    body: &Statement<'_>,
    st: &mut PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
    parser_aliases: &BTreeMap<String, usize>,
) {
    match body {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                // Handle `if (accept.q <= 0) continue` inside a range loop
                if let Statement::IfStatement(i) = s
                    && expr_tests_zero_or_le_zero(&i.test)
                    && stmt_is_skip_branch(&i.consequent)
                {
                    st.filter_min_q.get_or_insert(0);
                    st.filter_span.get_or_insert(i.span);
                }
                visit_selector_stmt(s, st, specs, matchers, parser_aliases);
            }
        }
        other => visit_selector_stmt(other, st, specs, matchers, parser_aliases),
    }
}

fn classify_fallback_return(arg: &Expression<'_>) -> FallbackPolicy {
    match unwrap_expr(arg) {
        Expression::StaticMemberExpression(_) | Expression::Identifier(_) => FallbackPolicy::ConfiguredDefault,
        Expression::ComputedMemberExpression(cm) if is_num_lit(&cm.expression, 0.0) => FallbackPolicy::FirstOffer,
        Expression::NullLiteral(_) => FallbackPolicy::Undefined,
        Expression::LogicalExpression(l) => classify_fallback_return(&l.right),
        _ => FallbackPolicy::ConfiguredDefault,
    }
}

// ---------------------------------------------------------------------------
// Exact-Override Set/Map Detection
// ---------------------------------------------------------------------------

fn analyze_exact_set_init(
    expr: &Expression<'_>,
    decl_span: Span,
    st: &PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
) -> Option<GuardVarInfo> {
    let Expression::NewExpression(ne) = unwrap_expr(expr) else { return None };
    let Expression::Identifier(ctor) = unwrap_expr(&ne.callee) else { return None };
    if !matches!(ctor.name.as_str(), "Set" | "Map") {
        return None;
    }
    let Some(arg0) = ne.arguments.first().and_then(|a| a.as_expression()) else {
        // Empty `new Set()` — may be populated by a subsequent loop.
        return None;
    };

    let mut cur = unwrap_expr(arg0);
    let mut case_insensitive = false;
    let mut has_exact_filter = false;
    let mut filters_rejected_only = false;
    let mut filters_positive_only = false;
    let mut from_filtered_var = false;

    // Walk fluent chain: `accepts.filter(...).map(...)`
    for _ in 0..8 {
        let Expression::CallExpression(call) = cur else { break };
        let Some(method) = member_method_name(&call.callee) else { break };
        let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { break };
        match method {
            "map" => {
                if let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                    && expr_calls_case_fold(cb)
                {
                    case_insensitive = true;
                }
            }
            "filter" => {
                if let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Some((param, body)) = extract_callback(cb)
                {
                    if callback_checks_exact_specificity(&param, body, specs) {
                        has_exact_filter = true;
                    }
                    if callback_checks_zero_quality(&param, body) {
                        filters_rejected_only = true;
                    }
                    if callback_filters_positive_quality(&param, body).is_some() {
                        filters_positive_only = true;
                    }
                }
            }
            _ => {}
        }
        cur = unwrap_expr(&mem.object);
    }

    if let Some(root) = expr_root_ident(cur)
        && st.filtered_range_vars.contains(&root)
    {
        from_filtered_var = true;
    }

    if !has_exact_filter && !filters_rejected_only {
        return None;
    }

    let scope = if from_filtered_var || filters_positive_only {
        ExactGuardScope::PositiveOnly
    } else if filters_rejected_only {
        ExactGuardScope::RejectedOnly
    } else {
        ExactGuardScope::AllExact
    };

    Some(GuardVarInfo { scope, case_insensitive, site_span: decl_span })
}

fn detect_loop_guard_population(
    body: &Statement<'_>,
    iterates_filtered: bool,
    specs: &BTreeMap<String, SpecificityHelper>,
) -> Option<(String, ExactGuardScope, bool)> {
    let stmts = match body {
        Statement::BlockStatement(b) => b.body.as_slice(),
        other => std::slice::from_ref(other),
    };
    for stmt in stmts {
        let Statement::IfStatement(i) = stmt else { continue };
        let checks_exact = expr_checks_exact_specificity(&i.test, specs);
        let checks_zero = expr_tests_zero_or_le_zero(&i.test);
        if !checks_exact && !checks_zero {
            continue;
        }
        if let Some((set_name, case_folded)) = find_set_add_call(&i.consequent) {
            let scope = if iterates_filtered {
                ExactGuardScope::PositiveOnly
            } else if checks_zero {
                ExactGuardScope::RejectedOnly
            } else {
                ExactGuardScope::AllExact
            };
            return Some((set_name, scope, case_folded));
        }
    }
    None
}

fn find_set_add_call(stmt: &Statement<'_>) -> Option<(String, bool)> {
    match stmt {
        Statement::ExpressionStatement(es) => {
            let Expression::CallExpression(call) = unwrap_expr(&es.expression) else { return None };
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            if !matches!(mem.property.name.as_str(), "add" | "set") {
                return None;
            }
            let Expression::Identifier(id) = unwrap_expr(&mem.object) else { return None };
            let ci = call.arguments.first().and_then(|a| a.as_expression()).is_some_and(expr_calls_case_fold);
            Some((id.name.to_string(), ci))
        }
        Statement::BlockStatement(b) => b.body.iter().find_map(find_set_add_call),
        _ => None,
    }
}

fn callback_checks_exact_specificity(param: &str, body: FnBodyRef<'_>, specs: &BTreeMap<String, SpecificityHelper>) -> bool {
    let _ = param;
    match body {
        FnBodyRef::Expr(e) => expr_checks_exact_specificity(e, specs),
        FnBodyRef::Block(stmts) => stmts.iter().any(|s| match s {
            Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| expr_checks_exact_specificity(a, specs)),
            _ => false,
        }),
    }
}

fn expr_checks_exact_specificity(expr: &Expression<'_>, specs: &BTreeMap<String, SpecificityHelper>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
                if let Some((sh, num)) = match_spec_call_vs_num(&b.left, &b.right, specs) {
                    return num == sh.exact_rank;
                }
                if let Some((sh, num)) = match_spec_call_vs_num(&b.right, &b.left, specs) {
                    return num == sh.exact_rank;
                }
            }
            false
        }
        Expression::LogicalExpression(l) => expr_checks_exact_specificity(&l.left, specs) || expr_checks_exact_specificity(&l.right, specs),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            // `!item.type.includes('*')` or `!item.type.endsWith('/*')`
            expr_checks_wildcard_string(&u.argument)
        }
        _ => false,
    }
}

fn expr_checks_wildcard_string(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            let m = member_method_name(&call.callee);
            matches!(m, Some("includes" | "endsWith"))
                && call.arguments.first().and_then(|a| a.as_expression()).and_then(string_literal).is_some_and(|s| s.contains('*'))
        }
        _ => false,
    }
}

fn callback_checks_zero_quality(param: &str, body: FnBodyRef<'_>) -> bool {
    let _ = param;
    match body {
        FnBodyRef::Expr(e) => expr_tests_zero_or_le_zero(e),
        FnBodyRef::Block(stmts) => stmts.iter().any(|s| match s {
            Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_tests_zero_or_le_zero),
            _ => false,
        }),
    }
}

// ---------------------------------------------------------------------------
// Range Filter & Sort Pipeline Detection
// ---------------------------------------------------------------------------

fn analyze_range_pipeline(
    expr: &Expression<'_>,
    st: &PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
) -> Option<(bool, Option<i32>, Option<SortOrder>, Span)> {
    let mut cur = unwrap_expr(expr);
    let mut is_filtered = false;
    let mut min_q: Option<i32> = None;
    let mut sort_order: Option<SortOrder> = None;
    let mut touched = false;
    let span = cur.span();

    for _ in 0..8 {
        match cur {
            Expression::CallExpression(call) => {
                let Some(method) = member_method_name(&call.callee) else { break };
                let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { break };
                match method {
                    "filter" => {
                        if let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                            && let Some((param, body)) = extract_callback(cb)
                            && let Some(mq) = callback_filters_positive_quality(&param, body)
                        {
                            is_filtered = true;
                            min_q = Some(mq);
                            touched = true;
                        }
                    }
                    "sort" | "toSorted" => {
                        if let Some(so) = analyze_sort_call(call, specs) {
                            sort_order = Some(so);
                            touched = true;
                        }
                    }
                    "slice" => {}
                    _ => break,
                }
                cur = unwrap_expr(&mem.object);
            }
            Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
                if let ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0] {
                    cur = unwrap_expr(&sp.argument);
                } else {
                    break;
                }
            }
            _ => break,
        }
    }

    if !touched {
        return None;
    }
    if let Some(root) = expr_root_ident(cur)
        && st.filtered_range_vars.contains(&root)
    {
        is_filtered = true;
    }
    Some((is_filtered, min_q, sort_order, span))
}

fn callback_filters_positive_quality(param: &str, body: FnBodyRef<'_>) -> Option<i32> {
    let expr = match body {
        FnBodyRef::Expr(e) => e,
        FnBodyRef::Block(stmts) => stmts.iter().find_map(|s| match s {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            _ => None,
        })?,
    };
    extract_positive_q_threshold(param, expr)
}

fn extract_positive_q_threshold(param: &str, expr: &Expression<'_>) -> Option<i32> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::GreaterThan => {
                if expr_is_member_of(&b.left, param)
                    && let Some(n) = num_lit(&b.right)
                {
                    return Some((n * 1000.0).round() as i32);
                }
                None
            }
            BinaryOperator::LessThan => {
                if expr_is_member_of(&b.right, param)
                    && let Some(n) = num_lit(&b.left)
                {
                    return Some((n * 1000.0).round() as i32);
                }
                None
            }
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                if (expr_is_member_of(&b.left, param) && is_num_lit(&b.right, 0.0))
                    || (expr_is_member_of(&b.right, param) && is_num_lit(&b.left, 0.0))
                {
                    return Some(0);
                }
                None
            }
            BinaryOperator::GreaterEqualThan => {
                if expr_is_member_of(&b.left, param)
                    && let Some(n) = num_lit(&b.right)
                {
                    let t = (n * 1000.0).round() as i32;
                    return Some(t - 1);
                }
                None
            }
            _ => None,
        },
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            extract_positive_q_threshold(param, &l.left).or_else(|| extract_positive_q_threshold(param, &l.right))
        }
        _ => None,
    }
}

fn analyze_sort_call(call: &CallExpression<'_>, specs: &BTreeMap<String, SpecificityHelper>) -> Option<SortOrder> {
    let cb = call.arguments.first()?.as_expression()?;
    let (a, b, body) = extract_binary_callback(cb)?;
    let mut keys: Vec<SortKey> = Vec::new();
    collect_sort_keys(&a, &b, body, specs, &mut keys);
    if keys.is_empty() {
        return None;
    }
    match (keys.first().copied(), keys.get(1).copied()) {
        (Some(SortKey::QualityDesc), Some(SortKey::SpecificityDesc)) => Some(SortOrder::QualityDescSpecificityDesc),
        (Some(SortKey::QualityDesc), _) => Some(SortOrder::QualityDescOnly),
        (Some(SortKey::SpecificityDesc), Some(SortKey::QualityDesc)) => Some(SortOrder::SpecificityDescQualityDesc),
        (Some(SortKey::SpecificityDesc), _) => Some(SortOrder::SpecificityDescQualityDesc),
        (None, _) => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SortKey {
    QualityDesc,
    SpecificityDesc,
}

fn collect_sort_keys(a: &str, b: &str, body: FnBodyRef<'_>, specs: &BTreeMap<String, SpecificityHelper>, out: &mut Vec<SortKey>) {
    match body {
        FnBodyRef::Expr(e) => collect_sort_keys_expr(a, b, e, specs, out),
        FnBodyRef::Block(stmts) => {
            for stmt in stmts {
                match stmt {
                    Statement::IfStatement(i) => {
                        collect_sort_keys(a, b, FnBodyRef::Block(std::slice::from_ref(&i.consequent)), specs, out);
                        if let Some(alt) = &i.alternate {
                            collect_sort_keys(a, b, FnBodyRef::Block(std::slice::from_ref(alt)), specs, out);
                        }
                    }
                    Statement::BlockStatement(bl) => collect_sort_keys(a, b, FnBodyRef::Block(&bl.body), specs, out),
                    Statement::ReturnStatement(r) => {
                        if let Some(arg) = &r.argument {
                            collect_sort_keys_expr(a, b, arg, specs, out);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn collect_sort_keys_expr(a: &str, b: &str, expr: &Expression<'_>, specs: &BTreeMap<String, SpecificityHelper>, out: &mut Vec<SortKey>) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            collect_sort_keys_expr(a, b, &l.left, specs, out);
            collect_sort_keys_expr(a, b, &l.right, specs, out);
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Subtraction => {
            // `spec(b.type) - spec(a.type)` or `spec(a.type) - spec(b.type)` (when lower rank is more specific)
            if let (Some((sh_l, p_l)), Some((_, p_r))) =
                (extract_spec_call_param(&bin.left, a, b, specs), extract_spec_call_param(&bin.right, a, b, specs))
            {
                let is_desc =
                    (sh_l.higher_is_more_specific() && p_l == b && p_r == a) || (sh_l.lower_is_more_specific() && p_l == a && p_r == b);
                if is_desc && !out.contains(&SortKey::SpecificityDesc) {
                    out.push(SortKey::SpecificityDesc);
                }
                return;
            }
            // `b.q - a.q`
            if expr_is_member_of(&bin.left, b) && expr_is_member_of(&bin.right, a) && !out.contains(&SortKey::QualityDesc) {
                out.push(SortKey::QualityDesc);
            }
        }
        Expression::ConditionalExpression(c) => {
            collect_sort_keys_expr(a, b, &c.consequent, specs, out);
            collect_sort_keys_expr(a, b, &c.alternate, specs, out);
        }
        _ => {}
    }
}

fn extract_spec_call_param<'a>(
    expr: &Expression<'_>,
    a: &'a str,
    b: &'a str,
    specs: &BTreeMap<String, SpecificityHelper>,
) -> Option<(SpecificityHelper, &'a str)> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::Identifier(id) = unwrap_expr(&call.callee) else { return None };
    let &sh = specs.get(id.name.as_str())?;
    let arg0 = call.arguments.first()?.as_expression()?;
    if expr_is_member_of(arg0, a) || expr_is_ident(arg0, a) {
        Some((sh, a))
    } else if expr_is_member_of(arg0, b) || expr_is_ident(arg0, b) {
        Some((sh, b))
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Offer Matching & Guard Application Detection
// ---------------------------------------------------------------------------

fn inspect_expr_for_match(
    expr: &Expression<'_>,
    st: &mut PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
) {
    let e = unwrap_expr(expr);
    match e {
        Expression::CallExpression(call) => {
            // Check direct call to a classified matcher helper
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && let Some(&mh) = matchers.get(id.name.as_str())
            {
                st.matcher_used = Some(mh);
                st.match_span.get_or_insert(call.span);
            }
            // Check `.find(support => ...)` / `.filter(support => ...)`
            if let Some(m) = member_method_name(&call.callee)
                && matches!(m, "find" | "some" | "filter")
                && let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some((param, body)) = extract_callback(cb)
            {
                inspect_match_predicate(&param, body, call.span, st, specs, matchers);
            }
            inspect_expr_for_match(&call.callee, st, specs, matchers);
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    inspect_expr_for_match(ae, st, specs, matchers);
                }
            }
        }
        Expression::LogicalExpression(l) => {
            // Check guard conjuncts like `isMediaTypeMatch(a.type, s) && (spec(a.type) !== 2 || !exactTypes.has(s.toLowerCase()))`
            if let Some((guard, span)) = detect_guard_in_expr(e, st, specs) {
                st.applied_guard = Some((guard, span));
            }
            inspect_expr_for_match(&l.left, st, specs, matchers);
            inspect_expr_for_match(&l.right, st, specs, matchers);
        }
        Expression::BinaryExpression(b) => {
            inspect_expr_for_match(&b.left, st, specs, matchers);
            inspect_expr_for_match(&b.right, st, specs, matchers);
        }
        Expression::UnaryExpression(u) => {
            if let Some((guard, span)) = detect_guard_in_expr(e, st, specs) {
                st.applied_guard = Some((guard, span));
            }
            inspect_expr_for_match(&u.argument, st, specs, matchers);
        }
        Expression::ConditionalExpression(c) => {
            inspect_expr_for_match(&c.test, st, specs, matchers);
            inspect_expr_for_match(&c.consequent, st, specs, matchers);
            inspect_expr_for_match(&c.alternate, st, specs, matchers);
        }
        _ => {}
    }
}

fn inspect_match_predicate(
    offer_param: &str,
    body: FnBodyRef<'_>,
    call_span: Span,
    st: &mut PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
) {
    let pred_expr = match body {
        FnBodyRef::Expr(e) => Some(e),
        FnBodyRef::Block(stmts) => stmts.iter().find_map(|s| match s {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            _ => None,
        }),
    };
    if let Some(pe) = pred_expr {
        inspect_expr_for_match(pe, st, specs, matchers);
        if let Some((guard, span)) = detect_guard_in_expr(pe, st, specs) {
            st.applied_guard = Some((guard, span));
        }
        if st.matcher_used.is_none()
            && let Some(inline_mh) = classify_inline_match_expr(offer_param, pe)
        {
            st.matcher_used = Some(inline_mh);
            st.match_span.get_or_insert(call_span);
        }
    }
}

/// Evaluates an inline media-type match expression (e.g. inside `.find(offer => ...)`) when no
/// separate helper function was extracted.
fn classify_inline_match_expr(offer_param: &str, expr: &Expression<'_>) -> Option<MatcherHelper> {
    // Find a member expression like `accept.type` or identifier representing the range type string.
    let mut range_member: Option<(String, String)> = None;
    find_range_member_in_expr(expr, offer_param, &mut range_member);
    let (obj_name, prop_name) = range_member?;

    let probe = |range: &str, offer: &str| -> Option<bool> {
        let mut env = MiniEnv::new(vec![(offer_param.to_string(), MiniVal::Str(offer.to_string()))]);
        let v = eval_inline_with_range(expr, &obj_name, &prop_name, range, &mut env)?;
        Some(v.as_bool())
    };

    if !probe("text/html", "text/html")? || probe("text/html", "application/json")? {
        return None;
    }
    let type_wildcard_matches = probe("text/*", "text/html")? && !probe("text/*", "application/json")?;
    let any_wildcard_matches = probe("*/*", "text/html")?;
    if !type_wildcard_matches && !any_wildcard_matches {
        return None;
    }
    let case_insensitive_exact = probe("TEXT/HTML", "text/html")? && probe("text/html", "TEXT/HTML")?;
    let case_insensitive_type_wildcard =
        if type_wildcard_matches { probe("TEXT/*", "text/html")? && probe("text/*", "Text/Plain")? } else { case_insensitive_exact };
    Some(MatcherHelper { any_wildcard_matches, type_wildcard_matches, case_insensitive_exact, case_insensitive_type_wildcard })
}

fn find_range_member_in_expr(expr: &Expression<'_>, offer_param: &str, out: &mut Option<(String, String)>) {
    if out.is_some() {
        return;
    }
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(id) = unwrap_expr(&m.object)
                && id.name.as_str() != offer_param
                && !matches!(
                    m.property.name.as_str(),
                    "toLowerCase" | "toUpperCase" | "split" | "endsWith" | "startsWith" | "has" | "length"
                )
            {
                *out = Some((id.name.to_string(), m.property.name.to_string()));
                return;
            }
            find_range_member_in_expr(&m.object, offer_param, out);
        }
        Expression::CallExpression(c) => {
            find_range_member_in_expr(&c.callee, offer_param, out);
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    find_range_member_in_expr(ae, offer_param, out);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            find_range_member_in_expr(&b.left, offer_param, out);
            find_range_member_in_expr(&b.right, offer_param, out);
        }
        Expression::LogicalExpression(l) => {
            find_range_member_in_expr(&l.left, offer_param, out);
            find_range_member_in_expr(&l.right, offer_param, out);
        }
        Expression::UnaryExpression(u) => find_range_member_in_expr(&u.argument, offer_param, out),
        Expression::ConditionalExpression(c) => {
            find_range_member_in_expr(&c.test, offer_param, out);
            find_range_member_in_expr(&c.consequent, offer_param, out);
            find_range_member_in_expr(&c.alternate, offer_param, out);
        }
        _ => {}
    }
}

fn eval_inline_with_range(expr: &Expression<'_>, obj_name: &str, prop_name: &str, range_val: &str, env: &mut MiniEnv) -> Option<MiniVal> {
    env.tick()?;
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m)
            if matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == obj_name)
                && m.property.name.as_str() == prop_name =>
        {
            Some(MiniVal::Str(range_val.to_string()))
        }
        Expression::BinaryExpression(b) => {
            let l = eval_inline_with_range(&b.left, obj_name, prop_name, range_val, env)?;
            let r = eval_inline_with_range(&b.right, obj_name, prop_name, range_val, env)?;
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(MiniVal::Bool(l == r)),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(MiniVal::Bool(l != r)),
                _ => None,
            }
        }
        Expression::LogicalExpression(l) => {
            let lv = eval_inline_with_range(&l.left, obj_name, prop_name, range_val, env)?;
            match l.operator {
                LogicalOperator::And => {
                    if lv.as_bool() {
                        eval_inline_with_range(&l.right, obj_name, prop_name, range_val, env)
                    } else {
                        Some(lv)
                    }
                }
                LogicalOperator::Or => {
                    if lv.as_bool() {
                        Some(lv)
                    } else {
                        eval_inline_with_range(&l.right, obj_name, prop_name, range_val, env)
                    }
                }
                LogicalOperator::Coalesce => Some(lv),
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            Some(MiniVal::Bool(!eval_inline_with_range(&u.argument, obj_name, prop_name, range_val, env)?.as_bool()))
        }
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            let recv = eval_inline_with_range(&mem.object, obj_name, prop_name, range_val, env)?;
            let method = mem.property.name.as_str();
            let mut args = Vec::new();
            for a in &call.arguments {
                args.push(eval_inline_with_range(a.as_expression()?, obj_name, prop_name, range_val, env)?);
            }
            let s = recv.as_str()?;
            match method {
                "toLowerCase" | "toLocaleLowerCase" => Some(MiniVal::Str(s.to_ascii_lowercase())),
                "toUpperCase" | "toLocaleUpperCase" => Some(MiniVal::Str(s.to_ascii_uppercase())),
                "endsWith" => Some(MiniVal::Bool(s.ends_with(args.first()?.as_str()?))),
                "startsWith" => Some(MiniVal::Bool(s.starts_with(args.first()?.as_str()?))),
                "split" => Some(MiniVal::Arr(s.split(args.first()?.as_str()?).map(|p| MiniVal::Str(p.to_string())).collect())),
                "slice" => {
                    let chars: Vec<char> = s.chars().collect();
                    let len = chars.len() as isize;
                    let st = args.first().and_then(|v| v.as_num()).unwrap_or(0.0) as isize;
                    let en = args.get(1).and_then(|v| v.as_num()).map(|n| n as isize).unwrap_or(len);
                    let norm = |i: isize| if i < 0 { (len + i).max(0) } else { i.min(len) } as usize;
                    let (a, b) = (norm(st), norm(en));
                    Some(MiniVal::Str(if a >= b { String::new() } else { chars[a..b].iter().collect() }))
                }
                _ => None,
            }
        }
        Expression::ComputedMemberExpression(m) => {
            let obj = eval_inline_with_range(&m.object, obj_name, prop_name, range_val, env)?;
            let idx = eval_expr(&m.expression, env)?.as_num()? as usize;
            match obj {
                MiniVal::Arr(a) => Some(a.get(idx).cloned().unwrap_or(MiniVal::Undef)),
                _ => None,
            }
        }
        other => eval_expr(other, env),
    }
}

fn detect_guard_in_expr(
    expr: &Expression<'_>,
    st: &PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
) -> Option<(ExactOverrideGuard, Span)> {
    // Look for `!exactTypes.has(support.toLowerCase())` combined with specificity check,
    // or standalone `if (spec === 2 && exactTypes.has(...)) continue`.
    let (var_name, lookup_ci, has_span) = find_guard_has_call(expr, &st.guard_vars)?;
    let info = st.guard_vars.get(&var_name)?;
    let (blocks_type_wildcard, blocks_any_wildcard) = infer_guarded_wildcards(expr, specs);
    Some((
        ExactOverrideGuard {
            scope: info.scope,
            case_insensitive: info.case_insensitive && lookup_ci,
            blocks_type_wildcard,
            blocks_any_wildcard,
        },
        if info.site_span.end > info.site_span.start { info.site_span } else { has_span },
    ))
}

fn find_guard_has_call(expr: &Expression<'_>, guards: &BTreeMap<String, GuardVarInfo>) -> Option<(String, bool, Span)> {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && matches!(mem.property.name.as_str(), "has" | "get")
                && let Expression::Identifier(id) = unwrap_expr(&mem.object)
                && guards.contains_key(id.name.as_str())
            {
                let ci = call.arguments.first().and_then(|a| a.as_expression()).is_some_and(expr_calls_case_fold);
                return Some((id.name.to_string(), ci, call.span));
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression()
                    && let Some(found) = find_guard_has_call(ae, guards)
                {
                    return Some(found);
                }
            }
            None
        }
        Expression::UnaryExpression(u) => find_guard_has_call(&u.argument, guards),
        Expression::LogicalExpression(l) => find_guard_has_call(&l.left, guards).or_else(|| find_guard_has_call(&l.right, guards)),
        Expression::BinaryExpression(b) => find_guard_has_call(&b.left, guards).or_else(|| find_guard_has_call(&b.right, guards)),
        Expression::ConditionalExpression(c) => find_guard_has_call(&c.test, guards)
            .or_else(|| find_guard_has_call(&c.consequent, guards))
            .or_else(|| find_guard_has_call(&c.alternate, guards)),
        _ => None,
    }
}

fn infer_guarded_wildcards(expr: &Expression<'_>, specs: &BTreeMap<String, SpecificityHelper>) -> (bool, bool) {
    // Check if the guard explicitly restricts to `type/*` (`spec !== 2 || !exact.has(...)` or `spec === 2 && exact.has(...)`)
    // vs guarding all non-exact wildcards (`spec === 3 || !exact.has(...)` or `type.includes('*')`).
    let mut saw_type_wild_only = false;
    let mut saw_all_wildcards = false;
    scan_guard_wildcard_scope(expr, specs, &mut saw_type_wild_only, &mut saw_all_wildcards);
    if saw_all_wildcards {
        (true, true)
    } else if saw_type_wild_only {
        (true, false)
    } else {
        // Guarded without explicit specificity restriction => protects both wildcard levels.
        (true, true)
    }
}

fn scan_guard_wildcard_scope(
    expr: &Expression<'_>,
    specs: &BTreeMap<String, SpecificityHelper>,
    type_wild_only: &mut bool,
    all_wild: &mut bool,
) {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            if let Some((sh, num)) =
                match_spec_call_vs_num(&b.left, &b.right, specs).or_else(|| match_spec_call_vs_num(&b.right, &b.left, specs))
            {
                match b.operator {
                    BinaryOperator::StrictInequality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::Equality => {
                        if num == sh.type_wild_rank {
                            *type_wild_only = true;
                        } else if num == sh.exact_rank {
                            *all_wild = true;
                        }
                    }
                    BinaryOperator::LessThan
                    | BinaryOperator::LessEqualThan
                    | BinaryOperator::GreaterThan
                    | BinaryOperator::GreaterEqualThan => {
                        *all_wild = true;
                    }
                    _ => {}
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Some(m) = member_method_name(&call.callee)
                && let Some(lit) = call.arguments.first().and_then(|a| a.as_expression()).and_then(string_literal)
            {
                if m == "endsWith" && lit == "/*" {
                    *type_wild_only = true;
                } else if m == "includes" && lit == "*" {
                    *all_wild = true;
                }
            }
        }
        Expression::LogicalExpression(l) => {
            scan_guard_wildcard_scope(&l.left, specs, type_wild_only, all_wild);
            scan_guard_wildcard_scope(&l.right, specs, type_wild_only, all_wild);
        }
        Expression::UnaryExpression(u) => scan_guard_wildcard_scope(&u.argument, specs, type_wild_only, all_wild),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Offer-First Specificity Loop Detection
// ---------------------------------------------------------------------------

fn detect_offer_first_scoring_loop(
    outer_iter: Option<&str>,
    body: &Statement<'_>,
    st: &mut PipelineState,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
) -> bool {
    let stmts = match body {
        Statement::BlockStatement(b) => b.body.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut inner_iterates_ranges = false;
    let mut inner_uses_filtered = false;
    let mut inner_compares_spec = false;
    let mut inner_matcher: Option<MatcherHelper> = None;

    for stmt in stmts {
        if let Statement::ForOfStatement(inner) = stmt {
            if let Some(root) = expr_root_ident(&inner.right) {
                if outer_iter == Some(root.as_str()) {
                    continue;
                }
                if st.filtered_range_vars.contains(&root) {
                    inner_iterates_ranges = true;
                    inner_uses_filtered = true;
                } else if st.raw_range_vars.contains(&root) {
                    inner_iterates_ranges = true;
                }
            }
            scan_offer_inner_stmt(&inner.body, specs, matchers, &mut inner_compares_spec, &mut inner_matcher);
        }
    }

    if inner_iterates_ranges
        && inner_compares_spec
        && let Some(mh) = inner_matcher
    {
        st.matcher_used = Some(mh);
        st.offer_first_uses_filtered = inner_uses_filtered;
        return true;
    }
    false
}

fn scan_offer_inner_stmt(
    stmt: &Statement<'_>,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
    compares_spec: &mut bool,
    found_matcher: &mut Option<MatcherHelper>,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_offer_inner_stmt(s, specs, matchers, compares_spec, found_matcher);
            }
        }
        Statement::IfStatement(i) => {
            scan_offer_inner_expr(&i.test, specs, matchers, compares_spec, found_matcher);
            scan_offer_inner_stmt(&i.consequent, specs, matchers, compares_spec, found_matcher);
            if let Some(alt) = &i.alternate {
                scan_offer_inner_stmt(alt, specs, matchers, compares_spec, found_matcher);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    scan_offer_inner_expr(init, specs, matchers, compares_spec, found_matcher);
                }
            }
        }
        Statement::ExpressionStatement(e) => scan_offer_inner_expr(&e.expression, specs, matchers, compares_spec, found_matcher),
        _ => {}
    }
}

fn scan_offer_inner_expr(
    expr: &Expression<'_>,
    specs: &BTreeMap<String, SpecificityHelper>,
    matchers: &BTreeMap<String, MatcherHelper>,
    compares_spec: &mut bool,
    found_matcher: &mut Option<MatcherHelper>,
) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                if specs.contains_key(id.name.as_str()) {
                    *compares_spec = true;
                }
                if let Some(&mh) = matchers.get(id.name.as_str()) {
                    *found_matcher = Some(mh);
                }
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_offer_inner_expr(ae, specs, matchers, compares_spec, found_matcher);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            scan_offer_inner_expr(&b.left, specs, matchers, compares_spec, found_matcher);
            scan_offer_inner_expr(&b.right, specs, matchers, compares_spec, found_matcher);
        }
        Expression::LogicalExpression(l) => {
            scan_offer_inner_expr(&l.left, specs, matchers, compares_spec, found_matcher);
            scan_offer_inner_expr(&l.right, specs, matchers, compares_spec, found_matcher);
        }
        Expression::UnaryExpression(u) => scan_offer_inner_expr(&u.argument, specs, matchers, compares_spec, found_matcher),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Wrapper Detection (Parser -> Selector Link)
// ---------------------------------------------------------------------------

fn analyze_wrapper_fn(
    f: &FnDecl<'_>,
    parser_aliases: &BTreeMap<String, usize>,
    selectors_by_name: &BTreeMap<String, usize>,
) -> Option<(usize, Option<usize>, Option<String>)> {
    let mut parser_idx: Option<usize> = None;
    let mut selector_idx: Option<usize> = None;
    let mut calls_custom_matcher = false;
    scan_wrapper_body(f.body, parser_aliases, selectors_by_name, &mut parser_idx, &mut selector_idx, &mut calls_custom_matcher);
    let p_idx = parser_idx?;
    if selector_idx.is_some() {
        Some((p_idx, selector_idx, None))
    } else if calls_custom_matcher {
        Some((p_idx, None, Some("wrapper delegates parsed ranges to a custom/external matcher without an analyzable default".to_string())))
    } else {
        None
    }
}

fn scan_wrapper_body(
    body: FnBodyRef<'_>,
    parser_aliases: &BTreeMap<String, usize>,
    selectors_by_name: &BTreeMap<String, usize>,
    parser_idx: &mut Option<usize>,
    selector_idx: &mut Option<usize>,
    calls_custom: &mut bool,
) {
    match body {
        FnBodyRef::Expr(e) => scan_wrapper_expr(e, parser_aliases, selectors_by_name, parser_idx, selector_idx),
        FnBodyRef::Block(stmts) => {
            for stmt in stmts {
                match stmt {
                    Statement::VariableDeclaration(v) => {
                        for d in &v.declarations {
                            if let Some(init) = &d.init {
                                scan_wrapper_expr(init, parser_aliases, selectors_by_name, parser_idx, selector_idx);
                            }
                        }
                    }
                    Statement::ExpressionStatement(e) => {
                        scan_wrapper_expr(&e.expression, parser_aliases, selectors_by_name, parser_idx, selector_idx)
                    }
                    Statement::ReturnStatement(r) => {
                        if let Some(arg) = &r.argument {
                            if matches!(unwrap_expr(arg), Expression::CallExpression(_)) {
                                *calls_custom = true;
                            }
                            scan_wrapper_expr(arg, parser_aliases, selectors_by_name, parser_idx, selector_idx);
                        }
                    }
                    Statement::IfStatement(i) => {
                        scan_wrapper_expr(&i.test, parser_aliases, selectors_by_name, parser_idx, selector_idx);
                        scan_wrapper_body(
                            FnBodyRef::Block(std::slice::from_ref(&i.consequent)),
                            parser_aliases,
                            selectors_by_name,
                            parser_idx,
                            selector_idx,
                            calls_custom,
                        );
                        if let Some(alt) = &i.alternate {
                            scan_wrapper_body(
                                FnBodyRef::Block(std::slice::from_ref(alt)),
                                parser_aliases,
                                selectors_by_name,
                                parser_idx,
                                selector_idx,
                                calls_custom,
                            );
                        }
                    }
                    Statement::BlockStatement(b) => scan_wrapper_body(
                        FnBodyRef::Block(&b.body),
                        parser_aliases,
                        selectors_by_name,
                        parser_idx,
                        selector_idx,
                        calls_custom,
                    ),
                    _ => {}
                }
            }
        }
    }
}

fn scan_wrapper_expr(
    expr: &Expression<'_>,
    parser_aliases: &BTreeMap<String, usize>,
    selectors_by_name: &BTreeMap<String, usize>,
    parser_idx: &mut Option<usize>,
    selector_idx: &mut Option<usize>,
) {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            if let Some(&s_idx) = selectors_by_name.get(id.name.as_str()) {
                *selector_idx = Some(s_idx);
            }
        }
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                if let Some(&p_idx) = parser_aliases.get(id.name.as_str()) {
                    *parser_idx = Some(p_idx);
                }
                if let Some(&s_idx) = selectors_by_name.get(id.name.as_str()) {
                    *selector_idx = Some(s_idx);
                }
            }
            scan_wrapper_expr(&call.callee, parser_aliases, selectors_by_name, parser_idx, selector_idx);
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_wrapper_expr(ae, parser_aliases, selectors_by_name, parser_idx, selector_idx);
                }
            }
        }
        Expression::LogicalExpression(l) => {
            scan_wrapper_expr(&l.left, parser_aliases, selectors_by_name, parser_idx, selector_idx);
            scan_wrapper_expr(&l.right, parser_aliases, selectors_by_name, parser_idx, selector_idx);
        }
        Expression::ConditionalExpression(c) => {
            scan_wrapper_expr(&c.test, parser_aliases, selectors_by_name, parser_idx, selector_idx);
            scan_wrapper_expr(&c.consequent, parser_aliases, selectors_by_name, parser_idx, selector_idx);
            scan_wrapper_expr(&c.alternate, parser_aliases, selectors_by_name, parser_idx, selector_idx);
        }
        Expression::AssignmentExpression(a) => {
            scan_wrapper_expr(&a.right, parser_aliases, selectors_by_name, parser_idx, selector_idx);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Cross-File Import Resolution (Direct + Barrel Re-exports)
// ---------------------------------------------------------------------------

fn resolve_imported_parsers(
    program: &Program,
    file_id: FileId,
    path_to_id: &BTreeMap<&str, FileId>,
    parser_by_export: &BTreeMap<(FileId, String), usize>,
) -> BTreeMap<(String, String), usize> {
    let mut out = BTreeMap::new();
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
        if imp.type_only {
            continue;
        }
        let Resolution::File(target_path) = res else { continue };
        let Some(&target_id) = path_to_id.get(target_path.as_str()) else { continue };
        for ((fid, exp_name), &p_idx) in parser_by_export {
            if *fid == target_id {
                out.insert((imp.specifier.clone(), exp_name.clone()), p_idx);
            }
        }
        let target_file = &program.files[target_id];
        for exp in &target_file.exports {
            if let Some(p_idx) = follow_parser_reexport(program, target_id, &exp.name, path_to_id, parser_by_export, 3) {
                out.entry((imp.specifier.clone(), exp.name.clone())).or_insert(p_idx);
            }
        }
    }
    out
}

fn follow_parser_reexport(
    program: &Program,
    file_id: FileId,
    export_name: &str,
    path_to_id: &BTreeMap<&str, FileId>,
    parser_by_export: &BTreeMap<(FileId, String), usize>,
    depth: u8,
) -> Option<usize> {
    if let Some(&idx) = parser_by_export.get(&(file_id, export_name.to_string())) {
        return Some(idx);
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
            return follow_parser_reexport(program, tid, name.as_str(), path_to_id, parser_by_export, depth - 1);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Small AST Utilities
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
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

fn num_lit(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => num_lit(&u.argument).map(|v| -v),
        _ => None,
    }
}

fn is_num_lit(expr: &Expression<'_>, expected: f64) -> bool {
    num_lit(expr).is_some_and(|v| (v - expected).abs() < f64::EPSILON)
}

fn expr_is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

fn expr_is_member_of(expr: &Expression<'_>, obj_name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::StaticMemberExpression(m) if expr_is_ident(&m.object, obj_name))
}

fn expr_root_ident(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
        Expression::CallExpression(c) => expr_root_ident(&c.callee),
        _ => None,
    }
}

fn expr_calls_case_fold(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if matches!(member_method_name(&call.callee), Some("toLowerCase" | "toUpperCase" | "toLocaleLowerCase" | "toLocaleUpperCase")) {
                return true;
            }
            expr_calls_case_fold(&call.callee) || call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_calls_case_fold))
        }
        Expression::ArrowFunctionExpression(a) => match arrow_body_ref(&a.body) {
            FnBodyRef::Expr(e) => expr_calls_case_fold(e),
            FnBodyRef::Block(stmts) => stmts.iter().any(|s| match s {
                Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_calls_case_fold),
                _ => false,
            }),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| {
            b.statements.iter().any(|s| match s {
                Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_calls_case_fold),
                _ => false,
            })
        }),
        _ => false,
    }
}

fn extract_callback<'a>(expr: &'a Expression<'a>) -> Option<(String, FnBodyRef<'a>)> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let p0 = extract_param_names(&a.params).into_iter().next()?;
            Some((p0, arrow_body_ref(&a.body)))
        }
        Expression::FunctionExpression(f) => {
            let p0 = extract_param_names(&f.params).into_iter().next()?;
            Some((p0, FnBodyRef::Block(&f.body.as_ref()?.statements)))
        }
        _ => None,
    }
}

fn extract_binary_callback<'a>(expr: &'a Expression<'a>) -> Option<(String, String, FnBodyRef<'a>)> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let mut ps = extract_param_names(&a.params).into_iter();
            Some((ps.next()?, ps.next()?, arrow_body_ref(&a.body)))
        }
        Expression::FunctionExpression(f) => {
            let mut ps = extract_param_names(&f.params).into_iter();
            Some((ps.next()?, ps.next()?, FnBodyRef::Block(&f.body.as_ref()?.statements)))
        }
        _ => None,
    }
}

fn match_spec_call_vs_num(
    call_side: &Expression<'_>,
    num_side: &Expression<'_>,
    specs: &BTreeMap<String, SpecificityHelper>,
) -> Option<(SpecificityHelper, i32)> {
    let Expression::CallExpression(call) = unwrap_expr(call_side) else { return None };
    let Expression::Identifier(id) = unwrap_expr(&call.callee) else { return None };
    let &sh = specs.get(id.name.as_str())?;
    let n = num_lit(num_side)?;
    if n.fract() != 0.0 {
        return None;
    }
    Some((sh, n as i32))
}

fn source_digest(text: &str) -> String {
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

fn make_site(path: &str, text: &str, lines: &LineIndex, span: Span, label: &str) -> NegotiationSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    NegotiationSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.to_string(), excerpt: trim_excerpt(raw, 260) }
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
