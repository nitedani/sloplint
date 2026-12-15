//! Front-end Oxc AST + semantic-binding extractor for `cyclic-next-hop-reconstruction`.
//!
//! Structurally extracts all-pairs shortest-path (Floyd-Warshall) relaxation loops and joins them
//! by resolved `SymbolId` to their path-reconstruction loops on the same next-hop / path-witness
//! table. Handles flat row-major (`i * n + j` with optional row-offset / index aliases) and 2D
//! (`mat[i][j]`) layouts, both addition operand orders (`dist[i][k] + dist[k][j]` and
//! `dist[k][j] + dist[i][k]`), stateless next-hop loops, hop-limited or visited-guarded walkers,
//! and immutable path-witness tree stack expansions (detecting left-first vs reversed right-first
//! stack push order without hardcoding property names).
//!
//! Zero repository, file-path, or user-identifier names are hardcoded. All Oxc AST/semantic
//! inspection stays inside `src/front/`; `src/study/cyclic_next_hop.rs` operates strictly on the
//! parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ForStatement, ForStatementInit, FormalParameters, FunctionBody,
    IdentifierReference, IfStatement, LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, TSType, UnaryOperator, UpdateOperator,
    VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 128;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/cyclic_next_hop.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CyclicNextHopSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatrixLayout {
    /// Flat 1D array of length `n * n`, indexed as `row * n + col` (or cached `rowOffset + col`).
    FlatRowMajor,
    /// Nested 2D array `mat[row][col]`.
    Nested2D,
}

impl MatrixLayout {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FlatRowMajor => "flat row-major (i * n + j)",
            Self::Nested2D => "nested 2D (mat[i][j])",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericDomain {
    /// Standard ECMAScript `number` / `Float64Array` (IEEE-754 binary64).
    Binary64,
    /// Integer typed array (`Int32Array`, etc.) or explicit integer coercion (`| 0`, `Math.trunc`).
    Integer,
    /// `BigInt` / `BigInt64Array` / `BigUint64Array`.
    BigInt,
    /// Non-binary64 numeric domain (for example `Float32Array` or custom object arithmetic).
    Other,
}

impl NumericDomain {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Binary64 => "IEEE-754 binary64",
            Self::Integer => "integer",
            Self::BigInt => "BigInt",
            Self::Other => "non-binary64",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AdditionOrder {
    /// `dist[i][k] + dist[k][j]`
    IKPlusKJ,
    /// `dist[k][j] + dist[i][k]`
    KJPlusIK,
}

impl AdditionOrder {
    pub const fn label(self) -> &'static str {
        match self {
            Self::IKPlusKJ => "dist[i][k] + dist[k][j]",
            Self::KJPlusIK => "dist[k][j] + dist[i][k]",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TiePolicy {
    /// Strict `<` (`candidate < dist[i][j]` or `dist[i][j] > candidate`).
    StrictLess,
    /// Non-strict `<=` (`candidate <= dist[i][j]` or `dist[i][j] >= candidate`).
    LessOrEqual,
}

impl TiePolicy {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StrictLess => "strict <",
            Self::LessOrEqual => "non-strict <=",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundedGuardKind {
    HopLimit,
    VisitedSet,
}

impl BoundedGuardKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::HopLimit => "explicit hop limit",
            Self::VisitedSet => "visited-vertex guard",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReconstructionMode {
    /// `while (curr !== dst) { curr = next[curr][dst]; ... }` without visited check or hop limit.
    StatelessNextHopLoop,
    /// Next-hop loop guarded by a visited tracker or explicit hop limit.
    BoundedOrVisitedNextHop { kind: BoundedGuardKind },
    /// Immutable intermediate-node tree stored during relaxation and expanded via an explicit LIFO stack.
    ImmutablePathTreeStack { left_first: bool, prunes_cycles: bool },
}

impl ReconstructionMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StatelessNextHopLoop => "stateless-next-hop-loop",
            Self::BoundedOrVisitedNextHop { kind: BoundedGuardKind::HopLimit } => "hop-bounded-next-hop-loop",
            Self::BoundedOrVisitedNextHop { kind: BoundedGuardKind::VisitedSet } => "visited-guarded-next-hop-loop",
            Self::ImmutablePathTreeStack { left_first: true, prunes_cycles: true } => {
                "immutable-path-tree-stack (left-first, cycle-pruning)"
            }
            Self::ImmutablePathTreeStack { left_first: true, prunes_cycles: false } => "immutable-path-tree-stack (left-first)",
            Self::ImmutablePathTreeStack { left_first: false, .. } => "immutable-path-tree-stack (reversed right-first)",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CyclicNextHopSolverIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub fn_site: CyclicNextHopSite,
    pub dist_init_site: CyclicNextHopSite,
    pub relax_loop_site: CyclicNextHopSite,
    pub relax_update_site: CyclicNextHopSite,
    pub neg_diag_site: Option<CyclicNextHopSite>,
    pub recon_loop_site: Option<CyclicNextHopSite>,
    pub layout: MatrixLayout,
    pub numeric_domain: NumericDomain,
    pub addition_order: AdditionOrder,
    pub tie_policy: TiePolicy,
    pub has_diagonal_zero_init: bool,
    pub has_negative_diagonal_guard: bool,
    pub requires_next_ik_defined: bool,
    pub reconstruction: Option<ReconstructionMode>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CyclicNextHopProgramIr {
    pub solvers: Vec<CyclicNextHopSolverIr>,
}

// ---------------------------------------------------------------------------
// Program Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> CyclicNextHopProgramIr {
    let mut solvers = Vec::new();
    let mut parsed_files = 0usize;

    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else {
            continue;
        };
        if !looks_like_shortest_path_candidate(text) {
            continue;
        }
        parsed_files += 1;
        if parsed_files > MAX_CANDIDATE_FILES {
            break;
        }
        solvers.extend(extract_file(file.path.as_str(), text));
    }

    solvers.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.fn_site.line.cmp(&b.fn_site.line))
            .then_with(|| a.fn_site.column.cmp(&b.fn_site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });

    CyclicNextHopProgramIr { solvers }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_shortest_path_candidate(text: &str) -> bool {
    text.contains("for")
        && (text.contains("Infinity")
            || text.contains("POSITIVE_INFINITY")
            || text.contains("MAX_SAFE_INTEGER")
            || text.contains("BigInt")
            || text.contains("Int32Array")
            || text.contains("Float64Array"))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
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

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> CyclicNextHopSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    CyclicNextHopSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 200) }
}

// ---------------------------------------------------------------------------
// AST & Semantic Helpers
// ---------------------------------------------------------------------------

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

fn ref_symbol(semantic: &Semantic<'_>, id: &IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn expr_symbol(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id),
        _ => None,
    }
}

fn binding_symbol(pat: &BindingPattern<'_>) -> Option<(SymbolId, String)> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some((id.symbol_id.get()?, id.name.as_str().to_string())),
        BindingPattern::AssignmentPattern(a) => binding_symbol(&a.left),
        _ => None,
    }
}

fn collect_param_symbols(params: &FormalParameters<'_>, out: &mut BTreeSet<SymbolId>) {
    for param in &params.items {
        collect_binding_symbols(&param.pattern, out);
    }
    if let Some(rest) = &params.rest {
        collect_binding_symbols(&rest.rest.argument, out);
    }
}

fn collect_binding_symbols(pat: &BindingPattern<'_>, out: &mut BTreeSet<SymbolId>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(sym) = id.symbol_id.get() {
                out.insert(sym);
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_symbols(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_symbols(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in &arr.elements {
                if let Some(pat) = elem.as_binding_pattern() {
                    collect_binding_symbols(pat, out);
                }
            }
            if let Some(rest) = &arr.rest {
                collect_binding_symbols(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(assign) => collect_binding_symbols(&assign.left, out),
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => Some(s.value.as_str()?.to_string()),
        _ => None,
    }
}

fn numeric_literal_value(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => numeric_literal_value(&u.argument).map(|v| -v),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => numeric_literal_value(&u.argument),
        _ => None,
    }
}

fn is_zero_literal(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if n.value == 0.0)
        || matches!(unwrap_expr(expr), Expression::BigIntLiteral(b) if b.value.as_str() == "0")
}

fn is_neg_one_literal(expr: &Expression<'_>) -> bool {
    numeric_literal_value(expr) == Some(-1.0)
}

fn is_sentinel_literal(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) if id.name.as_str() == "undefined" => true,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => is_neg_one_literal(expr),
    }
}

fn is_infinity_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == "Infinity",
        Expression::StaticMemberExpression(m) => {
            m.property.name.as_str() == "POSITIVE_INFINITY"
                && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Number")
        }
        _ => false,
    }
}

fn expr_contains_bigint(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BigIntLiteral(_) => true,
        Expression::CallExpression(c) => {
            matches!(unwrap_expr(&c.callee), Expression::Identifier(id) if id.name.as_str() == "BigInt")
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_bigint))
        }
        Expression::BinaryExpression(b) => expr_contains_bigint(&b.left) || expr_contains_bigint(&b.right),
        Expression::UnaryExpression(u) => expr_contains_bigint(&u.argument),
        Expression::ConditionalExpression(c) => {
            expr_contains_bigint(&c.test) || expr_contains_bigint(&c.consequent) || expr_contains_bigint(&c.alternate)
        }
        _ => false,
    }
}

fn type_annotation_is_bigint(ts_type: &TSType<'_>) -> bool {
    match ts_type {
        TSType::TSBigIntKeyword(_) => true,
        TSType::TSArrayType(arr) => type_annotation_is_bigint(&arr.element_type),
        TSType::TSTypeReference(tr) => {
            let name = match &tr.type_name {
                oxc_ast::ast::TSTypeName::IdentifierReference(id) => id.name.as_str(),
                _ => "",
            };
            matches!(name, "BigInt64Array" | "BigUint64Array" | "BigInt")
                || tr.type_arguments.as_ref().is_some_and(|args| args.params.iter().any(type_annotation_is_bigint))
        }
        TSType::TSUnionType(u) => u.types.iter().any(type_annotation_is_bigint),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Candidate Function Collection
// ---------------------------------------------------------------------------

struct CandidateFn<'a> {
    name: String,
    span: Span,
    params: &'a FormalParameters<'a>,
    body: &'a FunctionBody<'a>,
}

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    digest: String,
    lines: LineIndex<'a>,
    semantic: Semantic<'a>,
}

impl<'a> FileCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> CyclicNextHopSite {
        make_site(self.path, self.text, &self.lines, span, label)
    }

    fn ref_sym(&self, id: &IdentifierReference<'_>) -> Option<SymbolId> {
        ref_symbol(&self.semantic, id)
    }

    fn expr_sym(&self, expr: &Expression<'_>) -> Option<SymbolId> {
        expr_symbol(&self.semantic, expr)
    }
}

fn collect_candidate_fns<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<CandidateFn<'a>>) {
    for stmt in stmts {
        collect_fns_in_stmt(stmt, out);
    }
}

fn collect_fns_in_stmt<'a>(stmt: &'a Statement<'a>, out: &mut Vec<CandidateFn<'a>>) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.as_str().to_string());
                out.push(CandidateFn { name, span: f.span, params: &f.params, body });
                collect_candidate_fns(&body.statements, out);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                let name = binding_symbol(&decl.id).map_or_else(|| "<anonymous>".to_string(), |(_, n)| n);
                if let Some(init) = &decl.init {
                    collect_fns_in_expr(init, Some(&name), out);
                }
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.as_str().to_string());
                    out.push(CandidateFn { name, span: f.span, params: &f.params, body });
                    collect_candidate_fns(&body.statements, out);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let name = binding_symbol(&d.id).map_or_else(|| "<anonymous>".to_string(), |(_, n)| n);
                    if let Some(init) = &d.init {
                        collect_fns_in_expr(init, Some(&name), out);
                    }
                }
            }
            Declaration::ClassDeclaration(c) => {
                for elem in &c.body.body {
                    collect_fns_in_class_elem(elem, out);
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                    out.push(CandidateFn { name, span: f.span, params: &f.params, body });
                    collect_candidate_fns(&body.statements, out);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                for elem in &c.body.body {
                    collect_fns_in_class_elem(elem, out);
                }
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    collect_fns_in_expr(expr, Some("default"), out);
                }
            }
        },
        Statement::ClassDeclaration(c) => {
            for elem in &c.body.body {
                collect_fns_in_class_elem(elem, out);
            }
        }
        Statement::ExpressionStatement(es) => collect_fns_in_expr(&es.expression, None, out),
        Statement::BlockStatement(b) => collect_candidate_fns(&b.body, out),
        Statement::IfStatement(i) => {
            collect_fns_in_stmt(&i.consequent, out);
            if let Some(alt) = &i.alternate {
                collect_fns_in_stmt(alt, out);
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_fns_in_expr(arg, None, out);
            }
        }
        _ => {}
    }
}

fn collect_fns_in_class_elem<'a>(elem: &'a ClassElement<'a>, out: &mut Vec<CandidateFn<'a>>) {
    match elem {
        ClassElement::MethodDefinition(m) => {
            if let Some(body) = &m.value.body {
                let name = prop_key_name(&m.key).unwrap_or_else(|| "<method>".to_string());
                out.push(CandidateFn { name, span: m.span, params: &m.value.params, body });
                collect_candidate_fns(&body.statements, out);
            }
        }
        ClassElement::PropertyDefinition(p) => {
            if let Some(val) = &p.value {
                let name = prop_key_name(&p.key);
                collect_fns_in_expr(val, name.as_deref(), out);
            }
        }
        _ => {}
    }
}

fn collect_fns_in_expr<'a>(expr: &'a Expression<'a>, hint: Option<&str>, out: &mut Vec<CandidateFn<'a>>) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                let name = hint.unwrap_or("<arrow>").to_string();
                out.push(CandidateFn { name, span: a.span, params: &a.params, body });
                collect_candidate_fns(&body.statements, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map(|id| id.name.as_str()).or(hint).unwrap_or("<fn>").to_string();
                out.push(CandidateFn { name, span: f.span, params: &f.params, body });
                collect_candidate_fns(&body.statements, out);
            }
        }
        Expression::CallExpression(c) => {
            // Unwrap wrapper combinators such as `dual(2, (graph, cost) => { ... })`.
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_fns_in_expr(e, hint, out);
                }
            }
            collect_fns_in_expr(&c.callee, None, out);
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let pname = prop_key_name(&p.key);
                        collect_fns_in_expr(&p.value, pname.as_deref(), out);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            let name = prop_key_name(&m.key).unwrap_or_else(|| "<method>".to_string());
                            out.push(CandidateFn { name, span: m.span, params: &m.value.params, body });
                            collect_candidate_fns(&body.statements, out);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        Expression::AssignmentExpression(a) => collect_fns_in_expr(&a.right, hint, out),
        Expression::ConditionalExpression(c) => {
            collect_fns_in_expr(&c.consequent, hint, out);
            collect_fns_in_expr(&c.alternate, hint, out);
        }
        Expression::ClassExpression(c) => {
            for elem in &c.body.body {
                collect_fns_in_class_elem(elem, out);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// File Extraction & Matrix Metadata
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct MatrixDeclInfo {
    sym: SymbolId,
    span: Span,
    layout: MatrixLayout,
    domain: NumericDomain,
    size_sym: Option<SymbolId>,
    has_infinity_fill: bool,
}

fn extract_file(path: &str, text: &str) -> Vec<CyclicNextHopSolverIr> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let ctx = FileCtx { path, text, digest: digest_text(text), lines, semantic };

    let mut candidates = Vec::new();
    collect_candidate_fns(&parsed.program.body, &mut candidates);

    let mut out = Vec::new();
    let mut consumed_spans: Vec<Span> = Vec::new();
    for cand in &candidates {
        // Skip nested closures that live inside an already-extracted Floyd-Warshall solver.
        if consumed_spans.iter().any(|outer| cand.span.start > outer.start && cand.span.end <= outer.end) {
            continue;
        }
        if let Some(solver) = analyze_candidate_fn(&ctx, cand) {
            consumed_spans.push(cand.span);
            out.push(solver);
        }
    }
    out
}

fn analyze_candidate_fn(ctx: &FileCtx<'_>, cand: &CandidateFn<'_>) -> Option<CyclicNextHopSolverIr> {
    let mut param_syms = BTreeSet::new();
    collect_param_symbols(cand.params, &mut param_syms);

    let matrices = collect_matrix_decls(ctx, &cand.body.statements);
    let triple = find_floyd_warshall_triple(ctx, &cand.body.statements, &matrices, &param_syms);

    let Some(triple) = triple else {
        // Check whether this is a non-all-pairs shortest-path walker (single-source Dijkstra /
        // Bellman-Ford) so callers inspecting `Unknown` see an explicit non-all-pairs decline.
        return detect_non_all_pairs_walker(ctx, cand, &matrices);
    };

    let dist_info = matrices.get(&triple.dist_sym);
    let mut numeric_domain = dist_info.map_or(NumericDomain::Binary64, |m| m.domain);
    if triple.domain_override != NumericDomain::Binary64 {
        numeric_domain = triple.domain_override;
    }

    let dist_init_span = dist_info.map_or(triple.loop_span, |m| m.span);
    let layout = triple.layout;

    let mut unknown_reasons = triple.unknown_reasons;
    if numeric_domain != NumericDomain::Binary64 {
        unknown_reasons.push(format!("non-binary64 distance domain ({})", numeric_domain.label()));
    }
    if triple.tie_policy != TiePolicy::StrictLess {
        unknown_reasons.push("non-strict relaxation tie policy (<=)".to_string());
    }

    let has_diagonal_zero_init = has_diagonal_zero_init(ctx, &cand.body.statements, triple.dist_sym, layout);
    let neg_diag_span = find_negative_diagonal_guard(ctx, &cand.body.statements, triple.dist_sym, layout, triple.loop_span);
    let has_negative_diagonal_guard = neg_diag_span.is_some();

    if !has_negative_diagonal_guard {
        unknown_reasons.push("missing negative-diagonal cycle guard `dist[i][i] < 0`".to_string());
    }
    if has_non_negative_weight_precondition(ctx, &cand.body.statements, triple.dist_sym, triple.loop_span) {
        unknown_reasons
            .push("edge weights are constrained to non-negative values; zero-weight negative-edge cycle unreachable".to_string());
    }

    let recon = match &triple.table_write {
        TableWriteKind::NextHop { table_sym } => {
            find_next_hop_reconstruction(ctx, &cand.body.statements, *table_sym, layout, triple.size_sym, &param_syms, triple.loop_span)
        }
        TableWriteKind::ImmutableTree { table_sym, left_prop, right_prop, target_prop } => find_tree_stack_reconstruction(
            ctx,
            &cand.body.statements,
            *table_sym,
            left_prop,
            right_prop,
            target_prop.as_deref(),
            layout,
            &param_syms,
            triple.loop_span,
        ),
    };

    let (reconstruction, recon_loop_site) = match recon {
        Some(r) => {
            unknown_reasons.extend(r.unknown_reasons);
            (r.mode, Some(ctx.site(r.span, "path reconstruction loop")))
        }
        None => {
            unknown_reasons.push("no linked path-reconstruction loop found on the same next-hop/witness table".to_string());
            (None, None)
        }
    };

    // Deduplicate unknown reasons deterministically while preserving order.
    let mut seen_reasons = BTreeSet::new();
    unknown_reasons.retain(|r| seen_reasons.insert(r.clone()));

    Some(CyclicNextHopSolverIr {
        path: ctx.path.to_string(),
        source_digest: ctx.digest.clone(),
        fn_name: cand.name.clone(),
        fn_site: ctx.site(cand.span, format!("all-pairs shortest-path solver `{}`", cand.name)),
        dist_init_site: ctx.site(dist_init_span, "distance matrix initialization"),
        relax_loop_site: ctx.site(triple.loop_span, "Floyd-Warshall triple k/i/j relaxation loop"),
        relax_update_site: ctx.site(triple.update_span, "binary64 relaxation update"),
        neg_diag_site: neg_diag_span.map(|sp| ctx.site(sp, "negative-diagonal cycle check")),
        recon_loop_site,
        layout,
        numeric_domain,
        addition_order: triple.addition_order,
        tie_policy: triple.tie_policy,
        has_diagonal_zero_init,
        has_negative_diagonal_guard,
        requires_next_ik_defined: triple.requires_next_ik_defined,
        reconstruction,
        unknown_reasons,
    })
}

// ---------------------------------------------------------------------------
// Matrix Declaration Scanner
// ---------------------------------------------------------------------------

fn collect_matrix_decls(ctx: &FileCtx<'_>, stmts: &[Statement<'_>]) -> BTreeMap<SymbolId, MatrixDeclInfo> {
    let mut map = BTreeMap::new();
    collect_matrix_decls_in_stmts(ctx, stmts, &mut map);
    // Second pass: catch separate `.fill(Infinity)` statements like `dist.fill(Infinity)`.
    mark_separate_fills(ctx, stmts, &mut map);
    map
}

fn collect_matrix_decls_in_stmts(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], out: &mut BTreeMap<SymbolId, MatrixDeclInfo>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let Some((sym, _)) = binding_symbol(&decl.id) else { continue };
                    let Some(init) = &decl.init else { continue };
                    if let Some(mut info) = classify_matrix_init(ctx, sym, decl.span, init) {
                        if let Some(ann) = &decl.type_annotation
                            && type_annotation_is_bigint(&ann.type_annotation)
                        {
                            info.domain = NumericDomain::BigInt;
                        }
                        out.insert(sym, info);
                    }
                }
            }
            Statement::BlockStatement(b) => collect_matrix_decls_in_stmts(ctx, &b.body, out),
            Statement::IfStatement(i) => {
                collect_matrix_decls_in_stmts(ctx, std::slice::from_ref(&i.consequent), out);
                if let Some(alt) = &i.alternate {
                    collect_matrix_decls_in_stmts(ctx, std::slice::from_ref(alt), out);
                }
            }
            _ => {}
        }
    }
}

fn classify_matrix_init(ctx: &FileCtx<'_>, sym: SymbolId, span: Span, init: &Expression<'_>) -> Option<MatrixDeclInfo> {
    let expr = unwrap_expr(init);
    // Unwrap chained `.fill(...)` call, remembering what it filled with.
    let (base_expr, fill_arg) = match expr {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && m.property.name.as_str() == "fill"
            {
                (unwrap_expr(&m.object), c.arguments.first().and_then(|a| a.as_expression()))
            } else {
                (expr, None)
            }
        }
        _ => (expr, None),
    };

    let has_infinity_fill = fill_arg.is_some_and(is_infinity_expr);
    let fill_is_bigint = fill_arg.is_some_and(expr_contains_bigint);

    // Flat typed array or Array(n * n)
    match base_expr {
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = unwrap_expr(&ne.callee) {
                let ctor = id.name.as_str();
                if let Some(mut domain) = typed_array_domain(ctor) {
                    if fill_is_bigint {
                        domain = NumericDomain::BigInt;
                    }
                    let size_sym = ne.arguments.first().and_then(|a| a.as_expression()).and_then(|e| extract_square_size_sym(ctx, e));
                    return Some(MatrixDeclInfo { sym, span, layout: MatrixLayout::FlatRowMajor, domain, size_sym, has_infinity_fill });
                }
                if ctor == "Array" {
                    let domain = if fill_is_bigint { NumericDomain::BigInt } else { NumericDomain::Binary64 };
                    let size_sym = ne.arguments.first().and_then(|a| a.as_expression()).and_then(|e| extract_square_size_sym(ctx, e));
                    return Some(MatrixDeclInfo { sym, span, layout: MatrixLayout::FlatRowMajor, domain, size_sym, has_infinity_fill });
                }
            }
        }
        Expression::CallExpression(c) => {
            // `Array(n * n)`
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && id.name.as_str() == "Array"
            {
                let domain = if fill_is_bigint { NumericDomain::BigInt } else { NumericDomain::Binary64 };
                let size_sym = c.arguments.first().and_then(|a| a.as_expression()).and_then(|e| extract_square_size_sym(ctx, e));
                return Some(MatrixDeclInfo { sym, span, layout: MatrixLayout::FlatRowMajor, domain, size_sym, has_infinity_fill });
            }
            // `Array.from({ length: n }, () => new Float64Array(n).fill(Infinity))` or `Array(n).fill(null).map(() => ...)`
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee) {
                let method = m.property.name.as_str();
                if (method == "from" && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Array"))
                    || method == "map"
                {
                    let callback_arg = if method == "from" { c.arguments.get(1) } else { c.arguments.first() };
                    if let Some(cb) = callback_arg.and_then(|a| a.as_expression())
                        && let Some((domain, inf)) = classify_row_factory(cb)
                    {
                        let size_sym = if method == "from" {
                            c.arguments.first().and_then(|a| a.as_expression()).and_then(|e| extract_length_prop_sym(ctx, e))
                        } else {
                            None
                        };
                        return Some(MatrixDeclInfo {
                            sym,
                            span,
                            layout: MatrixLayout::Nested2D,
                            domain,
                            size_sym,
                            has_infinity_fill: inf,
                        });
                    }
                }
            }
        }
        Expression::ArrayExpression(_) => {
            // `const dist: number[][] = []` populated in a loop
            return Some(MatrixDeclInfo {
                sym,
                span,
                layout: MatrixLayout::Nested2D,
                domain: NumericDomain::Binary64,
                size_sym: None,
                has_infinity_fill: false,
            });
        }
        _ => {}
    }
    None
}

fn classify_row_factory(cb: &Expression<'_>) -> Option<(NumericDomain, bool)> {
    let body_expr = match unwrap_expr(cb) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().find_map(|s| match s {
                Statement::ReturnStatement(r) => r.argument.as_ref(),
                _ => None,
            }),
            other => other.as_expression(),
        },
        Expression::FunctionExpression(f) => f.body.as_ref().and_then(|b| {
            b.statements.iter().find_map(|s| match s {
                Statement::ReturnStatement(r) => r.argument.as_ref(),
                _ => None,
            })
        }),
        _ => None,
    }?;
    let expr = unwrap_expr(body_expr);
    let (base, fill_arg) = match expr {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && m.property.name.as_str() == "fill"
            {
                (unwrap_expr(&m.object), c.arguments.first().and_then(|a| a.as_expression()))
            } else {
                (expr, None)
            }
        }
        _ => (expr, None),
    };
    let inf = fill_arg.is_some_and(is_infinity_expr);
    let fill_bigint = fill_arg.is_some_and(expr_contains_bigint);
    match base {
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = unwrap_expr(&ne.callee) {
                if let Some(d) = typed_array_domain(id.name.as_str()) {
                    return Some((if fill_bigint { NumericDomain::BigInt } else { d }, inf));
                }
                if id.name.as_str() == "Array" {
                    return Some((if fill_bigint { NumericDomain::BigInt } else { NumericDomain::Binary64 }, inf));
                }
            }
        }
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && id.name.as_str() == "Array"
            {
                return Some((if fill_bigint { NumericDomain::BigInt } else { NumericDomain::Binary64 }, inf));
            }
        }
        Expression::ArrayExpression(_) => {
            return Some((NumericDomain::Binary64, inf));
        }
        _ => {}
    }
    None
}

fn typed_array_domain(ctor: &str) -> Option<NumericDomain> {
    match ctor {
        "Float64Array" => Some(NumericDomain::Binary64),
        "Float32Array" => Some(NumericDomain::Other),
        "Int8Array" | "Uint8Array" | "Uint8ClampedArray" | "Int16Array" | "Uint16Array" | "Int32Array" | "Uint32Array" => {
            Some(NumericDomain::Integer)
        }
        "BigInt64Array" | "BigUint64Array" => Some(NumericDomain::BigInt),
        _ => None,
    }
}

fn extract_square_size_sym(ctx: &FileCtx<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    if let Expression::BinaryExpression(b) = unwrap_expr(expr)
        && b.operator == BinaryOperator::Multiplication
    {
        let l = ctx.expr_sym(&b.left);
        let r = ctx.expr_sym(&b.right);
        if l.is_some() && l == r {
            return l;
        }
    }
    None
}

fn extract_length_prop_sym(ctx: &FileCtx<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    if let Expression::ObjectExpression(o) = unwrap_expr(expr) {
        for prop in &o.properties {
            if let ObjectPropertyKind::ObjectProperty(p) = prop
                && prop_key_name(&p.key).as_deref() == Some("length")
            {
                return ctx.expr_sym(&p.value);
            }
        }
    }
    None
}

fn mark_separate_fills(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], map: &mut BTreeMap<SymbolId, MatrixDeclInfo>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(c) = unwrap_expr(&es.expression)
                    && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                    && let Some(sym) = ctx.expr_sym(&m.object)
                {
                    if m.property.name.as_str() == "fill"
                        && let Some(arg) = c.arguments.first().and_then(|a| a.as_expression())
                        && let Some(info) = map.get_mut(&sym)
                    {
                        if is_infinity_expr(arg) {
                            info.has_infinity_fill = true;
                        }
                        if expr_contains_bigint(arg) {
                            info.domain = NumericDomain::BigInt;
                        }
                    } else if m.property.name.as_str() == "push"
                        && let Some(arg) = c.arguments.first().and_then(|a| a.as_expression())
                        && let Some(info) = map.get_mut(&sym)
                    {
                        // `dist.push(new Int32Array(n))` or `dist.push(new Array(n).fill(Infinity))`
                        if let Some(row_info) = classify_matrix_init(ctx, sym, es.span, arg) {
                            if row_info.domain != NumericDomain::Binary64 {
                                info.domain = row_info.domain;
                            }
                            if row_info.has_infinity_fill {
                                info.has_infinity_fill = true;
                            }
                        }
                    }
                }
            }
            Statement::ForStatement(f) => mark_separate_fills(ctx, std::slice::from_ref(&f.body), map),
            Statement::BlockStatement(b) => mark_separate_fills(ctx, &b.body, map),
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Symbolic Matrix Indexing & Alias Environments
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MatrixCell {
    matrix: SymbolId,
    row: SymbolId,
    col: SymbolId,
    layout: MatrixLayout,
}

#[derive(Default, Clone)]
struct IndexEnv {
    /// `rowOffsetSym -> rowIdxSym` for `const rowOffset = row * size`.
    row_offsets: BTreeMap<SymbolId, SymbolId>,
    /// `flatIdxSym -> (rowIdxSym, colIdxSym)` for `const idx = rowOffset + col` or `row * size + col`.
    flat_indices: BTreeMap<SymbolId, (SymbolId, SymbolId)>,
    /// `rowArrSym -> (matrixSym, rowIdxSym)` for `const rowArr = dist[i]`.
    row_arrays: BTreeMap<SymbolId, (SymbolId, SymbolId)>,
    /// `cellValSym -> MatrixCell` for `const dIK = dist[iOffset + k]` or `dist[i][k]`.
    cell_aliases: BTreeMap<SymbolId, MatrixCell>,
}

impl IndexEnv {
    fn record_var_decl(&mut self, ctx: &FileCtx<'_>, vd: &VariableDeclaration<'_>, size_sym: Option<SymbolId>) {
        for decl in &vd.declarations {
            let Some((sym, _)) = binding_symbol(&decl.id) else { continue };
            let Some(init) = &decl.init else { continue };
            self.record_binding_expr(ctx, sym, init, size_sym);
        }
    }

    fn record_binding_expr(&mut self, ctx: &FileCtx<'_>, sym: SymbolId, init: &Expression<'_>, size_sym: Option<SymbolId>) {
        let e = unwrap_expr(init);
        if let Some(row) = match_row_times_size(ctx, e, size_sym) {
            self.row_offsets.insert(sym, row);
            return;
        }
        if let Some((row, col)) = self.match_flat_index_expr(ctx, e, size_sym) {
            self.flat_indices.insert(sym, (row, col));
            return;
        }
        if let Some(cell) = self.resolve_cell_read(ctx, e, size_sym) {
            self.cell_aliases.insert(sym, cell);
            return;
        }
        if let Expression::ComputedMemberExpression(cm) = e
            && let Some(mat) = ctx.expr_sym(&cm.object)
            && let Some(row) = ctx.expr_sym(&cm.expression)
        {
            self.row_arrays.insert(sym, (mat, row));
        }
    }

    fn match_flat_index_expr(&self, ctx: &FileCtx<'_>, expr: &Expression<'_>, size_sym: Option<SymbolId>) -> Option<(SymbolId, SymbolId)> {
        let e = unwrap_expr(expr);
        if let Some(sym) = ctx.expr_sym(e) {
            return self.flat_indices.get(&sym).copied();
        }
        let Expression::BinaryExpression(b) = e else { return None };
        if b.operator != BinaryOperator::Addition {
            return None;
        }
        // `(row * size) + col` or `rowOffset + col`
        if let Some(row) = self.resolve_row_offset(ctx, &b.left, size_sym)
            && let Some(col) = ctx.expr_sym(&b.right)
        {
            return Some((row, col));
        }
        // `col + (row * size)` or `col + rowOffset`
        if let Some(row) = self.resolve_row_offset(ctx, &b.right, size_sym)
            && let Some(col) = ctx.expr_sym(&b.left)
        {
            return Some((row, col));
        }
        None
    }

    fn resolve_row_offset(&self, ctx: &FileCtx<'_>, expr: &Expression<'_>, size_sym: Option<SymbolId>) -> Option<SymbolId> {
        let e = unwrap_expr(expr);
        if let Some(sym) = ctx.expr_sym(e)
            && let Some(&row) = self.row_offsets.get(&sym)
        {
            return Some(row);
        }
        match_row_times_size(ctx, e, size_sym)
    }

    fn resolve_cell_read(&self, ctx: &FileCtx<'_>, expr: &Expression<'_>, size_sym: Option<SymbolId>) -> Option<MatrixCell> {
        let e = unwrap_expr(expr);
        if let Some(sym) = ctx.expr_sym(e)
            && let Some(&cell) = self.cell_aliases.get(&sym)
        {
            return Some(cell);
        }
        let Expression::ComputedMemberExpression(outer) = e else { return None };
        // Nested 2D: `mat[row][col]`
        if let Expression::ComputedMemberExpression(inner) = unwrap_expr(&outer.object)
            && let Some(mat) = ctx.expr_sym(&inner.object)
            && let Some(row) = ctx.expr_sym(&inner.expression)
            && let Some(col) = ctx.expr_sym(&outer.expression)
        {
            return Some(MatrixCell { matrix: mat, row, col, layout: MatrixLayout::Nested2D });
        }
        // Row-alias 2D: `rowArr[col]` where `rowArr = mat[row]`
        if let Some(arr_sym) = ctx.expr_sym(&outer.object)
            && let Some(&(mat, row)) = self.row_arrays.get(&arr_sym)
            && let Some(col) = ctx.expr_sym(&outer.expression)
        {
            return Some(MatrixCell { matrix: mat, row, col, layout: MatrixLayout::Nested2D });
        }
        // Flat row-major: `mat[row * size + col]` or `mat[rowOffset + col]` or `mat[idx]`
        if let Some(mat) = ctx.expr_sym(&outer.object)
            && let Some((row, col)) = self.match_flat_index_expr(ctx, &outer.expression, size_sym)
        {
            return Some(MatrixCell { matrix: mat, row, col, layout: MatrixLayout::FlatRowMajor });
        }
        None
    }

    fn resolve_cell_target(&self, ctx: &FileCtx<'_>, target: &AssignmentTarget<'_>, size_sym: Option<SymbolId>) -> Option<MatrixCell> {
        let AssignmentTarget::ComputedMemberExpression(outer) = target else { return None };
        if let Expression::ComputedMemberExpression(inner) = unwrap_expr(&outer.object)
            && let Some(mat) = ctx.expr_sym(&inner.object)
            && let Some(row) = ctx.expr_sym(&inner.expression)
            && let Some(col) = ctx.expr_sym(&outer.expression)
        {
            return Some(MatrixCell { matrix: mat, row, col, layout: MatrixLayout::Nested2D });
        }
        if let Some(arr_sym) = ctx.expr_sym(&outer.object)
            && let Some(&(mat, row)) = self.row_arrays.get(&arr_sym)
            && let Some(col) = ctx.expr_sym(&outer.expression)
        {
            return Some(MatrixCell { matrix: mat, row, col, layout: MatrixLayout::Nested2D });
        }
        if let Some(mat) = ctx.expr_sym(&outer.object)
            && let Some((row, col)) = self.match_flat_index_expr(ctx, &outer.expression, size_sym)
        {
            return Some(MatrixCell { matrix: mat, row, col, layout: MatrixLayout::FlatRowMajor });
        }
        None
    }
}

fn match_row_times_size(ctx: &FileCtx<'_>, expr: &Expression<'_>, size_sym: Option<SymbolId>) -> Option<SymbolId> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    if b.operator != BinaryOperator::Multiplication {
        return None;
    }
    let l = ctx.expr_sym(&b.left);
    let r = ctx.expr_sym(&b.right);
    match (l, r, size_sym) {
        (Some(ls), Some(rs), Some(sz)) if rs == sz && ls != sz => Some(ls),
        (Some(ls), Some(rs), Some(sz)) if ls == sz && rs != sz => Some(rs),
        (Some(ls), Some(rs), Some(sz)) if ls == sz && rs == sz => Some(ls),
        // When `size` is a member expression like `nodes.length` rather than a simple identifier:
        (Some(ls), None, _) if is_size_like_expr(&b.right) => Some(ls),
        (None, Some(rs), _) if is_size_like_expr(&b.left) => Some(rs),
        // Fallback when size_sym wasn't recovered yet: left operand of `i * size`
        (Some(ls), Some(_), None) => Some(ls),
        _ => None,
    }
}

fn is_size_like_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "length" | "size"),
        Expression::Identifier(_) => true,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Floyd-Warshall Triple k/i/j Relaxation Extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum TableWriteKind {
    NextHop { table_sym: SymbolId },
    ImmutableTree { table_sym: SymbolId, left_prop: String, right_prop: String, target_prop: Option<String> },
}

struct FloydTriple {
    dist_sym: SymbolId,
    size_sym: Option<SymbolId>,
    layout: MatrixLayout,
    addition_order: AdditionOrder,
    tie_policy: TiePolicy,
    requires_next_ik_defined: bool,
    domain_override: NumericDomain,
    table_write: TableWriteKind,
    loop_span: Span,
    update_span: Span,
    unknown_reasons: Vec<String>,
}

struct LoopVarInfo {
    var_sym: SymbolId,
    bound_sym: Option<SymbolId>,
}

fn extract_counted_for_var(ctx: &FileCtx<'_>, f: &ForStatement<'_>) -> Option<LoopVarInfo> {
    let var_sym = match f.init.as_ref()? {
        ForStatementInit::VariableDeclaration(vd) => {
            let decl = vd.declarations.first()?;
            let (sym, _) = binding_symbol(&decl.id)?;
            let init = decl.init.as_ref()?;
            if !is_zero_literal(init) {
                return None;
            }
            sym
        }
        ForStatementInit::AssignmentExpression(a) => {
            if a.operator != AssignmentOperator::Assign || !is_zero_literal(&a.right) {
                return None;
            }
            match &a.left {
                AssignmentTarget::AssignmentTargetIdentifier(id) => ctx.ref_sym(id)?,
                _ => return None,
            }
        }
        _ => return None,
    };

    let test = f.test.as_ref()?;
    let bound_sym = match unwrap_expr(test) {
        Expression::BinaryExpression(b)
            if matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::LessEqualThan) && ctx.expr_sym(&b.left) == Some(var_sym) =>
        {
            ctx.expr_sym(&b.right)
        }
        _ => return None,
    };

    Some(LoopVarInfo { var_sym, bound_sym })
}

fn find_floyd_warshall_triple(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    matrices: &BTreeMap<SymbolId, MatrixDeclInfo>,
    param_syms: &BTreeSet<SymbolId>,
) -> Option<FloydTriple> {
    for stmt in stmts {
        match stmt {
            Statement::ForStatement(k_loop) => {
                if let Some(triple) = try_match_triple_at(ctx, k_loop, matrices, param_syms) {
                    return Some(triple);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(triple) = find_floyd_warshall_triple(ctx, &b.body, matrices, param_syms) {
                    return Some(triple);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(triple) = find_floyd_warshall_triple(ctx, std::slice::from_ref(&i.consequent), matrices, param_syms) {
                    return Some(triple);
                }
                if let Some(alt) = &i.alternate
                    && let Some(triple) = find_floyd_warshall_triple(ctx, std::slice::from_ref(alt), matrices, param_syms)
                {
                    return Some(triple);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(triple) = find_floyd_warshall_triple(ctx, &t.block.body, matrices, param_syms) {
                    return Some(triple);
                }
            }
            _ => {}
        }
    }
    None
}

fn stmt_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    }
}

fn try_match_triple_at(
    ctx: &FileCtx<'_>,
    k_loop: &ForStatement<'_>,
    matrices: &BTreeMap<SymbolId, MatrixDeclInfo>,
    param_syms: &BTreeSet<SymbolId>,
) -> Option<FloydTriple> {
    let k_info = extract_counted_for_var(ctx, k_loop)?;
    let size_sym = k_info.bound_sym;

    let mut env_k = IndexEnv::default();
    for stmt in stmt_slice(&k_loop.body) {
        if let Statement::VariableDeclaration(vd) = stmt {
            env_k.record_var_decl(ctx, vd, size_sym);
        } else if let Statement::ForStatement(i_loop) = stmt
            && let Some(i_info) = extract_counted_for_var(ctx, i_loop)
        {
            if size_sym.is_some() && i_info.bound_sym.is_some() && i_info.bound_sym != size_sym {
                continue;
            }
            let size_sym = size_sym.or(i_info.bound_sym);
            let mut env_i = env_k.clone();
            for istmt in stmt_slice(&i_loop.body) {
                if let Statement::VariableDeclaration(vd) = istmt {
                    env_i.record_var_decl(ctx, vd, size_sym);
                } else if let Statement::ForStatement(j_loop) = istmt
                    && let Some(j_info) = extract_counted_for_var(ctx, j_loop)
                {
                    if size_sym.is_some() && j_info.bound_sym.is_some() && j_info.bound_sym != size_sym {
                        continue;
                    }
                    let size_sym = size_sym.or(j_info.bound_sym);
                    if let Some(mut triple) = analyze_inner_relaxation(
                        ctx,
                        k_loop.span,
                        k_info.var_sym,
                        i_info.var_sym,
                        j_info.var_sym,
                        size_sym,
                        stmt_slice(&j_loop.body),
                        &env_i,
                        matrices,
                    ) {
                        // Scan the entire k-loop body for user callbacks or unmodeled mutations.
                        let mut cb_reasons = Vec::new();
                        check_relaxation_callbacks(ctx, stmt_slice(&k_loop.body), param_syms, &mut cb_reasons);
                        triple.unknown_reasons.extend(cb_reasons);
                        return Some(triple);
                    }
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy)]
struct CandidateSum {
    dist_sym: SymbolId,
    layout: MatrixLayout,
    order: AdditionOrder,
    domain: NumericDomain,
}

#[allow(clippy::too_many_arguments)]
fn analyze_inner_relaxation(
    ctx: &FileCtx<'_>,
    loop_span: Span,
    k_sym: SymbolId,
    i_sym: SymbolId,
    j_sym: SymbolId,
    size_sym: Option<SymbolId>,
    j_stmts: &[Statement<'_>],
    parent_env: &IndexEnv,
    matrices: &BTreeMap<SymbolId, MatrixDeclInfo>,
) -> Option<FloydTriple> {
    let mut env = parent_env.clone();
    let mut cand_sums: BTreeMap<SymbolId, CandidateSum> = BTreeMap::new();

    for stmt in j_stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                env.record_var_decl(ctx, vd, size_sym);
                for decl in &vd.declarations {
                    let Some((sym, _)) = binding_symbol(&decl.id) else { continue };
                    let Some(init) = &decl.init else { continue };
                    if let Some(cs) = match_candidate_sum(ctx, init, i_sym, k_sym, j_sym, size_sym, &env) {
                        cand_sums.insert(sym, cs);
                    }
                }
            }
            Statement::IfStatement(if_stmt) => {
                if let Some(triple) =
                    match_relaxation_if(ctx, loop_span, if_stmt, k_sym, i_sym, j_sym, size_sym, &env, &cand_sums, matrices)
                {
                    return Some(triple);
                }
            }
            _ => {}
        }
    }
    None
}

fn match_candidate_sum(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    i_sym: SymbolId,
    k_sym: SymbolId,
    j_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
) -> Option<CandidateSum> {
    let (inner, domain_override) = unwrap_numeric_coercion(expr);
    let Expression::BinaryExpression(b) = inner else { return None };
    if b.operator != BinaryOperator::Addition {
        return None;
    }
    let left_cell = env.resolve_cell_read(ctx, &b.left, size_sym)?;
    let right_cell = env.resolve_cell_read(ctx, &b.right, size_sym)?;
    if left_cell.matrix != right_cell.matrix {
        return None;
    }
    let order = if left_cell.row == i_sym && left_cell.col == k_sym && right_cell.row == k_sym && right_cell.col == j_sym {
        AdditionOrder::IKPlusKJ
    } else if left_cell.row == k_sym && left_cell.col == j_sym && right_cell.row == i_sym && right_cell.col == k_sym {
        AdditionOrder::KJPlusIK
    } else {
        return None;
    };
    Some(CandidateSum { dist_sym: left_cell.matrix, layout: left_cell.layout, order, domain: domain_override })
}

fn unwrap_numeric_coercion<'a>(expr: &'a Expression<'a>) -> (&'a Expression<'a>, NumericDomain) {
    let e = unwrap_expr(expr);
    // `(a + b) | 0`, `(a + b) >> 0`, `(a + b) >>> 0`
    if let Expression::BinaryExpression(b) = e
        && matches!(b.operator, BinaryOperator::BitwiseOR | BinaryOperator::ShiftRight | BinaryOperator::ShiftRightZeroFill)
        && is_zero_literal(&b.right)
    {
        return (unwrap_expr(&b.left), NumericDomain::Integer);
    }
    // `Math.trunc(a + b)` / `Math.floor(a + b)` / `Math.ceil(a + b)` / `Math.round(a + b)` / `Math.imul(...)`
    if let Expression::CallExpression(c) = e {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
            && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Math")
            && matches!(m.property.name.as_str(), "trunc" | "floor" | "ceil" | "round")
            && let Some(arg) = c.arguments.first().and_then(|a| a.as_expression())
        {
            return (unwrap_expr(arg), NumericDomain::Integer);
        }
        if let Expression::Identifier(id) = unwrap_expr(&c.callee)
            && id.name.as_str() == "BigInt"
            && let Some(arg) = c.arguments.first().and_then(|a| a.as_expression())
        {
            return (unwrap_expr(arg), NumericDomain::BigInt);
        }
    }
    (e, NumericDomain::Binary64)
}

#[allow(clippy::too_many_arguments)]
fn match_relaxation_if(
    ctx: &FileCtx<'_>,
    loop_span: Span,
    if_stmt: &IfStatement<'_>,
    k_sym: SymbolId,
    i_sym: SymbolId,
    j_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
    cand_sums: &BTreeMap<SymbolId, CandidateSum>,
    matrices: &BTreeMap<SymbolId, MatrixDeclInfo>,
) -> Option<FloydTriple> {
    let mut cond_parts = Vec::new();
    collect_and_terms(&if_stmt.test, &mut cond_parts);

    let mut matched_cmp: Option<(CandidateSum, Option<SymbolId>, TiePolicy)> = None;
    for part in &cond_parts {
        if let Some(m) = match_distance_comparison(ctx, part, i_sym, k_sym, j_sym, size_sym, env, cand_sums) {
            matched_cmp = Some(m);
            break;
        }
    }
    let (cand_sum, cand_sym, tie_policy) = matched_cmp?;

    let mut body_env = env.clone();
    let mut writes_dist = false;
    let mut table_write: Option<TableWriteKind> = None;
    let mut unknown_reasons = Vec::new();

    for stmt in stmt_slice(&if_stmt.consequent) {
        if let Statement::VariableDeclaration(vd) = stmt {
            body_env.record_var_decl(ctx, vd, size_sym);
        }
        scan_relaxation_body_stmt(
            ctx,
            stmt,
            cand_sum.dist_sym,
            cand_sym,
            i_sym,
            k_sym,
            j_sym,
            size_sym,
            &body_env,
            &mut writes_dist,
            &mut table_write,
        );
    }

    if !writes_dist {
        return None;
    }
    let table_write = table_write?;

    let table_sym = match &table_write {
        TableWriteKind::NextHop { table_sym } | TableWriteKind::ImmutableTree { table_sym, .. } => *table_sym,
    };

    let requires_next_ik_defined = cond_parts.iter().any(|p| is_next_ik_defined_guard(ctx, p, table_sym, i_sym, k_sym, size_sym, env));

    let effective_size = size_sym.or_else(|| matrices.get(&cand_sum.dist_sym).and_then(|m| m.size_sym));
    if cand_sum.domain != NumericDomain::Binary64 {
        unknown_reasons.push(format!("relaxation arithmetic coerced to {}", cand_sum.domain.label()));
    }

    Some(FloydTriple {
        dist_sym: cand_sum.dist_sym,
        size_sym: effective_size,
        layout: cand_sum.layout,
        addition_order: cand_sum.order,
        tie_policy,
        requires_next_ik_defined,
        domain_override: cand_sum.domain,
        table_write,
        loop_span,
        update_span: if_stmt.span,
        unknown_reasons,
    })
}

fn collect_and_terms<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            collect_and_terms(&l.left, out);
            collect_and_terms(&l.right, out);
        }
        other => out.push(other),
    }
}

#[allow(clippy::too_many_arguments)]
fn match_distance_comparison(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    i_sym: SymbolId,
    k_sym: SymbolId,
    j_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
    cand_sums: &BTreeMap<SymbolId, CandidateSum>,
) -> Option<(CandidateSum, Option<SymbolId>, TiePolicy)> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    let resolve_cand = |e: &Expression<'_>| -> Option<(CandidateSum, Option<SymbolId>)> {
        if let Some(sym) = ctx.expr_sym(e)
            && let Some(&cs) = cand_sums.get(&sym)
        {
            return Some((cs, Some(sym)));
        }
        match_candidate_sum(ctx, e, i_sym, k_sym, j_sym, size_sym, env).map(|cs| (cs, None))
    };

    match b.operator {
        BinaryOperator::LessThan | BinaryOperator::LessEqualThan => {
            let (cs, csym) = resolve_cand(&b.left)?;
            let rhs = env.resolve_cell_read(ctx, &b.right, size_sym)?;
            if rhs.matrix == cs.dist_sym && rhs.row == i_sym && rhs.col == j_sym {
                let tie = if b.operator == BinaryOperator::LessThan { TiePolicy::StrictLess } else { TiePolicy::LessOrEqual };
                return Some((cs, csym, tie));
            }
        }
        BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan => {
            let lhs = env.resolve_cell_read(ctx, &b.left, size_sym)?;
            let (cs, csym) = resolve_cand(&b.right)?;
            if lhs.matrix == cs.dist_sym && lhs.row == i_sym && lhs.col == j_sym {
                let tie = if b.operator == BinaryOperator::GreaterThan { TiePolicy::StrictLess } else { TiePolicy::LessOrEqual };
                return Some((cs, csym, tie));
            }
        }
        _ => {}
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn scan_relaxation_body_stmt(
    ctx: &FileCtx<'_>,
    stmt: &Statement<'_>,
    dist_sym: SymbolId,
    cand_sym: Option<SymbolId>,
    i_sym: SymbolId,
    k_sym: SymbolId,
    j_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
    writes_dist: &mut bool,
    table_write: &mut Option<TableWriteKind>,
) {
    match stmt {
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                && a.operator == AssignmentOperator::Assign
                && let Some(target_cell) = env.resolve_cell_target(ctx, &a.left, size_sym)
                && target_cell.row == i_sym
                && target_cell.col == j_sym
            {
                if target_cell.matrix == dist_sym {
                    let matches_cand = cand_sym.is_some_and(|cs| ctx.expr_sym(&a.right) == Some(cs))
                        || match_candidate_sum(ctx, &a.right, i_sym, k_sym, j_sym, size_sym, env).is_some_and(|cs| cs.dist_sym == dist_sym);
                    if matches_cand {
                        *writes_dist = true;
                    }
                } else {
                    let t_sym = target_cell.matrix;
                    if let Some(cell) = env.resolve_cell_read(ctx, &a.right, size_sym)
                        && cell.matrix == t_sym
                        && cell.row == i_sym
                        && cell.col == k_sym
                    {
                        *table_write = Some(TableWriteKind::NextHop { table_sym: t_sym });
                    } else if let Some((left_prop, right_prop, target_prop)) =
                        find_tree_join_object(ctx, &a.right, t_sym, i_sym, k_sym, j_sym, size_sym, env)
                    {
                        *table_write = Some(TableWriteKind::ImmutableTree { table_sym: t_sym, left_prop, right_prop, target_prop });
                    }
                }
            }
        }
        Statement::IfStatement(inner_if) => {
            // Handle `if (left && right) { witnesses[i, j] = { target: j, left, right } } else { ... }`
            for s in stmt_slice(&inner_if.consequent) {
                scan_relaxation_body_stmt(ctx, s, dist_sym, cand_sym, i_sym, k_sym, j_sym, size_sym, env, writes_dist, table_write);
            }
            if let Some(alt) = &inner_if.alternate {
                for s in stmt_slice(alt) {
                    scan_relaxation_body_stmt(ctx, s, dist_sym, cand_sym, i_sym, k_sym, j_sym, size_sym, env, writes_dist, table_write);
                }
            }
        }
        Statement::BlockStatement(b) => {
            let mut local_env = env.clone();
            for s in &b.body {
                if let Statement::VariableDeclaration(vd) = s {
                    local_env.record_var_decl(ctx, vd, size_sym);
                }
                scan_relaxation_body_stmt(ctx, s, dist_sym, cand_sym, i_sym, k_sym, j_sym, size_sym, &local_env, writes_dist, table_write);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn find_tree_join_object(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    table_sym: SymbolId,
    i_sym: SymbolId,
    k_sym: SymbolId,
    j_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
) -> Option<(String, String, Option<String>)> {
    match unwrap_expr(expr) {
        Expression::ObjectExpression(obj) => {
            let mut left_prop = None;
            let mut right_prop = None;
            let mut target_prop = None;
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                let Some(pname) = prop_key_name(&p.key) else { continue };
                if let Some(cell) = env.resolve_cell_read(ctx, &p.value, size_sym)
                    && cell.matrix == table_sym
                {
                    if cell.row == i_sym && cell.col == k_sym {
                        left_prop = Some(pname);
                        continue;
                    }
                    if cell.row == k_sym && cell.col == j_sym {
                        right_prop = Some(pname);
                        continue;
                    }
                }
                if ctx.expr_sym(&p.value) == Some(j_sym) {
                    target_prop = Some(pname);
                }
            }
            Some((left_prop?, right_prop?, target_prop))
        }
        Expression::ConditionalExpression(c) => find_tree_join_object(ctx, &c.consequent, table_sym, i_sym, k_sym, j_sym, size_sym, env)
            .or_else(|| find_tree_join_object(ctx, &c.alternate, table_sym, i_sym, k_sym, j_sym, size_sym, env)),
        Expression::LogicalExpression(l) => find_tree_join_object(ctx, &l.left, table_sym, i_sym, k_sym, j_sym, size_sym, env)
            .or_else(|| find_tree_join_object(ctx, &l.right, table_sym, i_sym, k_sym, j_sym, size_sym, env)),
        _ => None,
    }
}

fn is_next_ik_defined_guard(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    table_sym: SymbolId,
    i_sym: SymbolId,
    k_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
) -> bool {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return false };
    if !matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality | BinaryOperator::GreaterEqualThan) {
        return false;
    }
    let check_pair = |cell_expr: &Expression<'_>, lit_expr: &Expression<'_>| -> bool {
        env.resolve_cell_read(ctx, cell_expr, size_sym).is_some_and(|c| c.matrix == table_sym && c.row == i_sym && c.col == k_sym)
            && (is_sentinel_literal(lit_expr) || is_zero_literal(lit_expr))
    };
    check_pair(&b.left, &b.right) || check_pair(&b.right, &b.left)
}

fn check_relaxation_callbacks(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], param_syms: &BTreeSet<SymbolId>, out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => check_expr_callbacks(ctx, &es.expression, param_syms, "relaxation", out),
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        check_expr_callbacks(ctx, init, param_syms, "relaxation", out);
                    }
                }
            }
            Statement::IfStatement(i) => {
                check_expr_callbacks(ctx, &i.test, param_syms, "relaxation", out);
                check_relaxation_callbacks(ctx, stmt_slice(&i.consequent), param_syms, out);
                if let Some(alt) = &i.alternate {
                    check_relaxation_callbacks(ctx, stmt_slice(alt), param_syms, out);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(test) = &f.test {
                    check_expr_callbacks(ctx, test, param_syms, "relaxation", out);
                }
                check_relaxation_callbacks(ctx, stmt_slice(&f.body), param_syms, out);
            }
            Statement::BlockStatement(b) => check_relaxation_callbacks(ctx, &b.body, param_syms, out),
            _ => {}
        }
    }
}

fn check_expr_callbacks(ctx: &FileCtx<'_>, expr: &Expression<'_>, param_syms: &BTreeSet<SymbolId>, phase: &str, out: &mut Vec<String>) {
    match unwrap_expr(expr) {
        Expression::CallExpression(c) => {
            if is_param_callback_callee(ctx, &c.callee, param_syms) {
                out.push(format!("user callback invoked inside {phase} loop"));
            }
            check_expr_callbacks(ctx, &c.callee, param_syms, phase, out);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    check_expr_callbacks(ctx, e, param_syms, phase, out);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            check_expr_callbacks(ctx, &b.left, param_syms, phase, out);
            check_expr_callbacks(ctx, &b.right, param_syms, phase, out);
        }
        Expression::LogicalExpression(l) => {
            check_expr_callbacks(ctx, &l.left, param_syms, phase, out);
            check_expr_callbacks(ctx, &l.right, param_syms, phase, out);
        }
        Expression::AssignmentExpression(a) => check_expr_callbacks(ctx, &a.right, param_syms, phase, out),
        Expression::ConditionalExpression(c) => {
            check_expr_callbacks(ctx, &c.test, param_syms, phase, out);
            check_expr_callbacks(ctx, &c.consequent, param_syms, phase, out);
            check_expr_callbacks(ctx, &c.alternate, param_syms, phase, out);
        }
        Expression::UnaryExpression(u) => check_expr_callbacks(ctx, &u.argument, param_syms, phase, out),
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    check_expr_callbacks(ctx, &p.value, param_syms, phase, out);
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for elem in &a.elements {
                if let Some(e) = elem.as_expression() {
                    check_expr_callbacks(ctx, e, param_syms, phase, out);
                }
            }
        }
        _ => {}
    }
}

fn is_param_callback_callee(ctx: &FileCtx<'_>, callee: &Expression<'_>, param_syms: &BTreeSet<SymbolId>) -> bool {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => ctx.ref_sym(id).is_some_and(|s| param_syms.contains(&s)),
        Expression::StaticMemberExpression(m) => {
            // Allow read-only standard collection reads on a graph/map parameter (e.g. `graph.nodes.get(...)`),
            // while rejecting arbitrary callback properties like `options.onVisit(...)` or `hooks.compare(...)`.
            if let Some(obj_sym) = ctx.expr_sym(&m.object)
                && param_syms.contains(&obj_sym)
            {
                let prop = m.property.name.as_str();
                !matches!(prop, "get" | "has" | "keys" | "values" | "entries" | "size" | "length")
            } else {
                false
            }
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Diagonal Zero Init, Negative-Diagonal Guard & Non-Negative Weight Check
// ---------------------------------------------------------------------------

fn has_diagonal_zero_init(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], dist_sym: SymbolId, layout: MatrixLayout) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ForStatement(f) => {
                if let Some(info) = extract_counted_for_var(ctx, f) {
                    let mut env = IndexEnv::default();
                    for s in stmt_slice(&f.body) {
                        if let Statement::VariableDeclaration(vd) = s {
                            env.record_var_decl(ctx, vd, info.bound_sym);
                        } else if let Statement::ExpressionStatement(es) = s
                            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                            && a.operator == AssignmentOperator::Assign
                            && is_zero_literal(&a.right)
                            && let Some(cell) = env.resolve_cell_target(ctx, &a.left, info.bound_sym)
                            && cell.matrix == dist_sym
                            && cell.layout == layout
                            && cell.row == info.var_sym
                            && cell.col == info.var_sym
                        {
                            return true;
                        }
                    }
                }
            }
            Statement::BlockStatement(b) if has_diagonal_zero_init(ctx, &b.body, dist_sym, layout) => return true,
            _ => {}
        }
    }
    false
}

fn find_negative_diagonal_guard(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    dist_sym: SymbolId,
    layout: MatrixLayout,
    relax_span: Span,
) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ForStatement(f) => {
                if let Some(info) = extract_counted_for_var(ctx, f) {
                    let mut env = IndexEnv::default();
                    if let Some(sp) =
                        find_neg_diag_in_stmts(ctx, stmt_slice(&f.body), dist_sym, layout, info.var_sym, info.bound_sym, &mut env)
                    {
                        return Some(sp);
                    }
                }
                // Also handle inline `if (i === j && candidate < 0)` inside the relaxation loop itself.
                if f.span == relax_span
                    && let Some(sp) = find_inline_neg_diag_check(ctx, stmt_slice(&f.body))
                {
                    return Some(sp);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_negative_diagonal_guard(ctx, &b.body, dist_sym, layout, relax_span) {
                    return Some(sp);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(sp) = find_negative_diagonal_guard(ctx, stmt_slice(&i.consequent), dist_sym, layout, relax_span) {
                    return Some(sp);
                }
                if let Some(alt) = &i.alternate
                    && let Some(sp) = find_negative_diagonal_guard(ctx, stmt_slice(alt), dist_sym, layout, relax_span)
                {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_neg_diag_in_stmts(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    dist_sym: SymbolId,
    layout: MatrixLayout,
    i_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &mut IndexEnv,
) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => env.record_var_decl(ctx, vd, size_sym),
            Statement::IfStatement(i) => {
                if is_diag_lt_zero(ctx, &i.test, dist_sym, layout, i_sym, size_sym, env) && body_aborts(&i.consequent) {
                    return Some(i.span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_neg_diag_in_stmts(ctx, &b.body, dist_sym, layout, i_sym, size_sym, env) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn is_diag_lt_zero(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    dist_sym: SymbolId,
    layout: MatrixLayout,
    i_sym: SymbolId,
    size_sym: Option<SymbolId>,
    env: &IndexEnv,
) -> bool {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return false };
    let is_diag = |e: &Expression<'_>| -> bool {
        env.resolve_cell_read(ctx, e, size_sym)
            .is_some_and(|c| c.matrix == dist_sym && c.layout == layout && c.row == i_sym && c.col == i_sym)
    };
    (b.operator == BinaryOperator::LessThan && is_diag(&b.left) && is_zero_literal(&b.right))
        || (b.operator == BinaryOperator::GreaterThan && is_zero_literal(&b.left) && is_diag(&b.right))
}

fn find_inline_neg_diag_check(ctx: &FileCtx<'_>, stmts: &[Statement<'_>]) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(i) => {
                let mut parts = Vec::new();
                collect_and_terms(&i.test, &mut parts);
                let has_eq = parts.iter().any(|p| {
                    matches!(unwrap_expr(p), Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) && ctx.expr_sym(&b.left).is_some() && ctx.expr_sym(&b.right).is_some())
                });
                let has_lt0 = parts.iter().any(|p| {
                    matches!(unwrap_expr(p), Expression::BinaryExpression(b) if b.operator == BinaryOperator::LessThan && is_zero_literal(&b.right))
                });
                if has_eq && has_lt0 && body_aborts(&i.consequent) {
                    return Some(i.span);
                }
                if let Some(sp) = find_inline_neg_diag_check(ctx, stmt_slice(&i.consequent)) {
                    return Some(sp);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(sp) = find_inline_neg_diag_check(ctx, stmt_slice(&f.body)) {
                    return Some(sp);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_inline_neg_diag_check(ctx, &b.body) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn body_aborts(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) | Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(body_aborts),
        _ => false,
    }
}

fn has_non_negative_weight_precondition(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], dist_sym: SymbolId, relax_span: Span) -> bool {
    for stmt in stmts {
        if stmt.span().start >= relax_span.start {
            break;
        }
        if stmt_rejects_negative_weight_for(ctx, stmt, dist_sym) {
            return true;
        }
    }
    false
}

fn stmt_rejects_negative_weight_for(ctx: &FileCtx<'_>, stmt: &Statement<'_>, dist_sym: SymbolId) -> bool {
    match stmt {
        Statement::ForOfStatement(f) => block_rejects_negative_weight(ctx, stmt_slice(&f.body), dist_sym),
        Statement::ForStatement(f) => block_rejects_negative_weight(ctx, stmt_slice(&f.body), dist_sym),
        Statement::BlockStatement(b) => block_rejects_negative_weight(ctx, &b.body, dist_sym),
        _ => false,
    }
}

fn block_rejects_negative_weight(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], dist_sym: SymbolId) -> bool {
    // Find any variable written into `dist_sym[...]` inside this edge-loading loop.
    let mut weight_syms = BTreeSet::new();
    collect_dist_write_rhs_syms(ctx, stmts, dist_sym, &mut weight_syms);
    if weight_syms.is_empty() {
        return false;
    }
    for stmt in stmts {
        if let Statement::IfStatement(i) = stmt
            && is_weight_lt_zero_check(ctx, &i.test, &weight_syms)
            && (body_aborts(&i.consequent) || body_continues(&i.consequent))
        {
            return true;
        }
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let Some((sym, _)) = binding_symbol(&d.id)
                    && weight_syms.contains(&sym)
                    && let Some(init) = &d.init
                    && is_math_abs_or_max_zero(init)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn collect_dist_write_rhs_syms(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], dist_sym: SymbolId, out: &mut BTreeSet<SymbolId>) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && assignment_targets_matrix(ctx, &a.left, dist_sym)
                    && let Some(sym) = ctx.expr_sym(&a.right)
                {
                    out.insert(sym);
                }
            }
            Statement::IfStatement(i) => {
                collect_dist_write_rhs_syms(ctx, stmt_slice(&i.consequent), dist_sym, out);
                if let Some(alt) = &i.alternate {
                    collect_dist_write_rhs_syms(ctx, stmt_slice(alt), dist_sym, out);
                }
            }
            Statement::BlockStatement(b) => collect_dist_write_rhs_syms(ctx, &b.body, dist_sym, out),
            Statement::ForStatement(f) => collect_dist_write_rhs_syms(ctx, stmt_slice(&f.body), dist_sym, out),
            Statement::ForOfStatement(f) => collect_dist_write_rhs_syms(ctx, stmt_slice(&f.body), dist_sym, out),
            _ => {}
        }
    }
}

fn assignment_targets_matrix(ctx: &FileCtx<'_>, target: &AssignmentTarget<'_>, matrix_sym: SymbolId) -> bool {
    let AssignmentTarget::ComputedMemberExpression(outer) = target else { return false };
    if ctx.expr_sym(&outer.object) == Some(matrix_sym) {
        return true;
    }
    if let Expression::ComputedMemberExpression(inner) = unwrap_expr(&outer.object) {
        return ctx.expr_sym(&inner.object) == Some(matrix_sym);
    }
    false
}

fn is_weight_lt_zero_check(ctx: &FileCtx<'_>, expr: &Expression<'_>, weight_syms: &BTreeSet<SymbolId>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            is_weight_lt_zero_check(ctx, &l.left, weight_syms) || is_weight_lt_zero_check(ctx, &l.right, weight_syms)
        }
        Expression::BinaryExpression(b) => {
            (b.operator == BinaryOperator::LessThan
                && ctx.expr_sym(&b.left).is_some_and(|s| weight_syms.contains(&s))
                && is_zero_literal(&b.right))
                || (b.operator == BinaryOperator::GreaterThan
                    && is_zero_literal(&b.left)
                    && ctx.expr_sym(&b.right).is_some_and(|s| weight_syms.contains(&s)))
        }
        _ => false,
    }
}

fn is_math_abs_or_max_zero(expr: &Expression<'_>) -> bool {
    if let Expression::CallExpression(c) = unwrap_expr(expr)
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
        && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Math")
    {
        if m.property.name.as_str() == "abs" {
            return true;
        }
        if m.property.name.as_str() == "max" && c.arguments.iter().any(|a| a.as_expression().is_some_and(is_zero_literal)) {
            return true;
        }
    }
    false
}

fn body_continues(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(body_continues),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Path Reconstruction Extraction (Next-Hop Loop & Immutable Tree Stack)
// ---------------------------------------------------------------------------

struct ReconResult {
    mode: Option<ReconstructionMode>,
    span: Span,
    unknown_reasons: Vec<String>,
}

fn find_next_hop_reconstruction(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    table_sym: SymbolId,
    layout: MatrixLayout,
    size_sym: Option<SymbolId>,
    param_syms: &BTreeSet<SymbolId>,
    relax_span: Span,
) -> Option<ReconResult> {
    let mut env = IndexEnv::default();
    let mut pre_loop_sets = BTreeSet::new();
    let mut pre_loop_visited_arrays = BTreeSet::new();
    search_next_hop_in_stmts(
        ctx,
        stmts,
        table_sym,
        layout,
        size_sym,
        param_syms,
        relax_span,
        &mut env,
        &mut pre_loop_sets,
        &mut pre_loop_visited_arrays,
    )
}

#[allow(clippy::too_many_arguments)]
fn search_next_hop_in_stmts(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    table_sym: SymbolId,
    layout: MatrixLayout,
    size_sym: Option<SymbolId>,
    param_syms: &BTreeSet<SymbolId>,
    relax_span: Span,
    env: &mut IndexEnv,
    local_sets: &mut BTreeSet<SymbolId>,
    local_visited_arrays: &mut BTreeSet<SymbolId>,
) -> Option<ReconResult> {
    for stmt in stmts {
        if stmt.span().end <= relax_span.end {
            continue;
        }
        match stmt {
            Statement::VariableDeclaration(vd) => {
                env.record_var_decl(ctx, vd, size_sym);
                for d in &vd.declarations {
                    if let Some((sym, _)) = binding_symbol(&d.id)
                        && let Some(init) = &d.init
                    {
                        record_tracker_decl(init, sym, local_sets, local_visited_arrays);
                        if let Some(res) = search_next_hop_in_expr(ctx, init, table_sym, layout, size_sym, param_syms) {
                            return Some(res);
                        }
                    }
                }
            }
            Statement::WhileStatement(w) => {
                if let Some(res) = classify_next_hop_loop(
                    ctx,
                    w.span,
                    Some(&w.test),
                    stmt_slice(&w.body),
                    false,
                    table_sym,
                    layout,
                    size_sym,
                    param_syms,
                    local_sets,
                    local_visited_arrays,
                ) {
                    return Some(res);
                }
            }
            Statement::ForStatement(f) => {
                let is_counted = extract_counted_for_var(ctx, f).is_some();
                if let Some(res) = classify_next_hop_loop(
                    ctx,
                    f.span,
                    f.test.as_ref(),
                    stmt_slice(&f.body),
                    is_counted,
                    table_sym,
                    layout,
                    size_sym,
                    param_syms,
                    local_sets,
                    local_visited_arrays,
                ) {
                    return Some(res);
                }
                let mut inner_env = env.clone();
                let mut inner_sets = local_sets.clone();
                let mut inner_vis = local_visited_arrays.clone();
                if let Some(res) = search_next_hop_in_stmts(
                    ctx,
                    stmt_slice(&f.body),
                    table_sym,
                    layout,
                    size_sym,
                    param_syms,
                    relax_span,
                    &mut inner_env,
                    &mut inner_sets,
                    &mut inner_vis,
                ) {
                    return Some(res);
                }
            }
            Statement::ForOfStatement(f) => {
                let mut inner_env = env.clone();
                let mut inner_sets = local_sets.clone();
                let mut inner_vis = local_visited_arrays.clone();
                if let Some(res) = search_next_hop_in_stmts(
                    ctx,
                    stmt_slice(&f.body),
                    table_sym,
                    layout,
                    size_sym,
                    param_syms,
                    relax_span,
                    &mut inner_env,
                    &mut inner_sets,
                    &mut inner_vis,
                ) {
                    return Some(res);
                }
            }
            Statement::IfStatement(i) => {
                let mut inner_env = env.clone();
                let mut inner_sets = local_sets.clone();
                let mut inner_vis = local_visited_arrays.clone();
                if let Some(res) = search_next_hop_in_stmts(
                    ctx,
                    stmt_slice(&i.consequent),
                    table_sym,
                    layout,
                    size_sym,
                    param_syms,
                    relax_span,
                    &mut inner_env,
                    &mut inner_sets,
                    &mut inner_vis,
                ) {
                    return Some(res);
                }
                if let Some(alt) = &i.alternate {
                    let mut alt_env = env.clone();
                    let mut alt_sets = local_sets.clone();
                    let mut alt_vis = local_visited_arrays.clone();
                    if let Some(res) = search_next_hop_in_stmts(
                        ctx,
                        stmt_slice(alt),
                        table_sym,
                        layout,
                        size_sym,
                        param_syms,
                        relax_span,
                        &mut alt_env,
                        &mut alt_sets,
                        &mut alt_vis,
                    ) {
                        return Some(res);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                let mut inner_env = env.clone();
                let mut inner_sets = local_sets.clone();
                let mut inner_vis = local_visited_arrays.clone();
                if let Some(res) = search_next_hop_in_stmts(
                    ctx,
                    &b.body,
                    table_sym,
                    layout,
                    size_sym,
                    param_syms,
                    relax_span,
                    &mut inner_env,
                    &mut inner_sets,
                    &mut inner_vis,
                ) {
                    return Some(res);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let mut inner_params = param_syms.clone();
                    collect_param_symbols(&f.params, &mut inner_params);
                    let mut inner_env = IndexEnv::default();
                    let mut inner_sets = BTreeSet::new();
                    let mut inner_vis = BTreeSet::new();
                    if let Some(res) = search_next_hop_in_stmts(
                        ctx,
                        &body.statements,
                        table_sym,
                        layout,
                        size_sym,
                        &inner_params,
                        Span::new(0, 0),
                        &mut inner_env,
                        &mut inner_sets,
                        &mut inner_vis,
                    ) {
                        return Some(res);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && let Some(res) = search_next_hop_in_expr(ctx, arg, table_sym, layout, size_sym, param_syms)
                {
                    return Some(res);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(res) = search_next_hop_in_expr(ctx, &es.expression, table_sym, layout, size_sym, param_syms) {
                    return Some(res);
                }
            }
            _ => {}
        }
    }
    None
}

fn search_next_hop_in_expr(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    table_sym: SymbolId,
    layout: MatrixLayout,
    size_sym: Option<SymbolId>,
    param_syms: &BTreeSet<SymbolId>,
) -> Option<ReconResult> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let ArrowFunctionBody::FunctionBody(body) = &a.body else { return None };
            let mut inner_params = param_syms.clone();
            collect_param_symbols(&a.params, &mut inner_params);
            let mut inner_env = IndexEnv::default();
            let mut inner_sets = BTreeSet::new();
            let mut inner_vis = BTreeSet::new();
            search_next_hop_in_stmts(
                ctx,
                &body.statements,
                table_sym,
                layout,
                size_sym,
                &inner_params,
                Span::new(0, 0),
                &mut inner_env,
                &mut inner_sets,
                &mut inner_vis,
            )
        }
        Expression::FunctionExpression(f) => {
            let body = f.body.as_ref()?;
            let mut inner_params = param_syms.clone();
            collect_param_symbols(&f.params, &mut inner_params);
            let mut inner_env = IndexEnv::default();
            let mut inner_sets = BTreeSet::new();
            let mut inner_vis = BTreeSet::new();
            search_next_hop_in_stmts(
                ctx,
                &body.statements,
                table_sym,
                layout,
                size_sym,
                &inner_params,
                Span::new(0, 0),
                &mut inner_env,
                &mut inner_sets,
                &mut inner_vis,
            )
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if let Some(res) = search_next_hop_in_expr(ctx, &p.value, table_sym, layout, size_sym, param_syms) {
                            return Some(res);
                        }
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            let mut inner_params = param_syms.clone();
                            collect_param_symbols(&m.value.params, &mut inner_params);
                            let mut inner_env = IndexEnv::default();
                            let mut inner_sets = BTreeSet::new();
                            let mut inner_vis = BTreeSet::new();
                            if let Some(res) = search_next_hop_in_stmts(
                                ctx,
                                &body.statements,
                                table_sym,
                                layout,
                                size_sym,
                                &inner_params,
                                Span::new(0, 0),
                                &mut inner_env,
                                &mut inner_sets,
                                &mut inner_vis,
                            ) {
                                return Some(res);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
            None
        }
        _ => None,
    }
}

fn record_tracker_decl(
    init: &Expression<'_>,
    sym: SymbolId,
    local_sets: &mut BTreeSet<SymbolId>,
    local_visited_arrays: &mut BTreeSet<SymbolId>,
) {
    let e = unwrap_expr(init);
    let base = match e {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && m.property.name.as_str() == "fill"
            {
                unwrap_expr(&m.object)
            } else {
                e
            }
        }
        _ => e,
    };
    if let Expression::NewExpression(ne) = base
        && let Expression::Identifier(id) = unwrap_expr(&ne.callee)
    {
        match id.name.as_str() {
            "Set" => {
                local_sets.insert(sym);
            }
            "Uint8Array" | "Int8Array" | "Int32Array" | "Uint32Array" | "Array" => {
                local_visited_arrays.insert(sym);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_next_hop_loop(
    ctx: &FileCtx<'_>,
    span: Span,
    test: Option<&Expression<'_>>,
    body: &[Statement<'_>],
    is_counted_for: bool,
    table_sym: SymbolId,
    layout: MatrixLayout,
    size_sym: Option<SymbolId>,
    param_syms: &BTreeSet<SymbolId>,
    local_sets: &BTreeSet<SymbolId>,
    local_visited_arrays: &BTreeSet<SymbolId>,
) -> Option<ReconResult> {
    // Check that the loop body reads `table_sym[curr, dst]` and updates `curr = next`.
    let mut env = IndexEnv::default();
    let mut step_read: Option<(SymbolId /* curr */, SymbolId /* dst */, Option<SymbolId> /* next_var */)> = None;
    let mut updated_curr = false;

    for stmt in body {
        if let Statement::VariableDeclaration(vd) = stmt {
            env.record_var_decl(ctx, vd, size_sym);
            for d in &vd.declarations {
                if let Some((sym, _)) = binding_symbol(&d.id)
                    && let Some(init) = &d.init
                    && let Some(cell) = env.resolve_cell_read(ctx, init, size_sym)
                    && cell.matrix == table_sym
                    && cell.layout == layout
                {
                    step_read = Some((cell.row, cell.col, Some(sym)));
                }
            }
        } else if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && a.operator == AssignmentOperator::Assign
            && let AssignmentTarget::AssignmentTargetIdentifier(lhs_id) = &a.left
            && let Some(lhs_sym) = ctx.ref_sym(lhs_id)
        {
            if let Some((curr, _, Some(nxt))) = step_read
                && lhs_sym == curr
                && ctx.expr_sym(&a.right) == Some(nxt)
            {
                updated_curr = true;
            } else if let Some(cell) = env.resolve_cell_read(ctx, &a.right, size_sym)
                && cell.matrix == table_sym
                && cell.layout == layout
                && cell.row == lhs_sym
            {
                step_read = Some((cell.row, cell.col, None));
                updated_curr = true;
            }
        }
    }

    let (curr_sym, dst_sym, next_var_sym) = step_read?;
    if !updated_curr {
        return None;
    }

    // Confirm the loop condition (or an explicit `if (curr === dst) break`) terminates at `dst_sym`.
    let mut test_terms = Vec::new();
    if let Some(t) = test {
        collect_and_terms(t, &mut test_terms);
    }
    let test_checks_ne_dst = test_terms.iter().any(|t| is_sym_ne_sym(ctx, t, curr_sym, dst_sym));
    let body_checks_eq_dst = body.iter().any(|s| is_if_sym_eq_dst_exit(ctx, s, curr_sym, dst_sym));
    if !test_checks_ne_dst && !body_checks_eq_dst {
        return None;
    }

    // Check soundness blockers inside the reconstruction loop.
    let mut unknown_reasons = Vec::new();
    if body_mutates_matrix(ctx, body, table_sym) {
        unknown_reasons.push("next-hop table is mutated during path reconstruction".to_string());
    }
    check_relaxation_callbacks(ctx, body, param_syms, &mut unknown_reasons);

    // Check for visited-vertex guard or hop limit.
    let mut has_visited_guard = false;
    let mut has_hop_limit = is_counted_for;

    if let Some(t) = test {
        if expr_has_visited_check(ctx, t, curr_sym, next_var_sym, local_sets, local_visited_arrays) {
            has_visited_guard = true;
        }
        if expr_has_hop_limit(ctx, t, curr_sym, dst_sym, next_var_sym) {
            has_hop_limit = true;
        }
    }

    let mut unmodeled_exit = false;
    inspect_next_hop_body_guards(
        ctx,
        body,
        curr_sym,
        dst_sym,
        next_var_sym,
        local_sets,
        local_visited_arrays,
        &mut has_visited_guard,
        &mut has_hop_limit,
        &mut unmodeled_exit,
    );

    if has_hop_limit {
        unknown_reasons.push("explicit hop limit caps reconstruction steps".to_string());
        return Some(ReconResult {
            mode: Some(ReconstructionMode::BoundedOrVisitedNextHop { kind: BoundedGuardKind::HopLimit }),
            span,
            unknown_reasons,
        });
    }
    if has_visited_guard {
        unknown_reasons.push("visited-vertex guard prevents unbounded recurrence on cyclic next-hop entries".to_string());
        return Some(ReconResult {
            mode: Some(ReconstructionMode::BoundedOrVisitedNextHop { kind: BoundedGuardKind::VisitedSet }),
            span,
            unknown_reasons,
        });
    }
    if unmodeled_exit {
        unknown_reasons.push("unmodeled early-exit guard inside next-hop reconstruction loop".to_string());
    }

    Some(ReconResult { mode: Some(ReconstructionMode::StatelessNextHopLoop), span, unknown_reasons })
}

fn is_sym_ne_sym(ctx: &FileCtx<'_>, expr: &Expression<'_>, a: SymbolId, b: SymbolId) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return false };
    if !matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) {
        return false;
    }
    let l = ctx.expr_sym(&bin.left);
    let r = ctx.expr_sym(&bin.right);
    (l == Some(a) && r == Some(b)) || (l == Some(b) && r == Some(a))
}

fn is_if_sym_eq_dst_exit(ctx: &FileCtx<'_>, stmt: &Statement<'_>, curr: SymbolId, dst: SymbolId) -> bool {
    let Statement::IfStatement(i) = stmt else { return false };
    let Expression::BinaryExpression(bin) = unwrap_expr(&i.test) else { return false };
    if !matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return false;
    }
    let l = ctx.expr_sym(&bin.left);
    let r = ctx.expr_sym(&bin.right);
    ((l == Some(curr) && r == Some(dst)) || (l == Some(dst) && r == Some(curr))) && body_exits_loop(&i.consequent)
}

fn body_exits_loop(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BreakStatement(_) | Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(body_exits_loop),
        _ => false,
    }
}

fn body_mutates_matrix(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], matrix_sym: SymbolId) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && assignment_targets_matrix(ctx, &a.left, matrix_sym)
                {
                    return true;
                }
            }
            Statement::IfStatement(i) => {
                if body_mutates_matrix(ctx, stmt_slice(&i.consequent), matrix_sym) {
                    return true;
                }
                if let Some(alt) = &i.alternate
                    && body_mutates_matrix(ctx, stmt_slice(alt), matrix_sym)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if body_mutates_matrix(ctx, &b.body, matrix_sym) => return true,
            _ => {}
        }
    }
    false
}

fn expr_has_visited_check(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    curr_sym: SymbolId,
    next_sym: Option<SymbolId>,
    local_sets: &BTreeSet<SymbolId>,
    local_visited_arrays: &BTreeSet<SymbolId>,
) -> bool {
    let matches_node = |e: &Expression<'_>| -> bool {
        let s = ctx.expr_sym(e);
        s == Some(curr_sym) || (next_sym.is_some() && s == next_sym)
    };
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            expr_has_visited_check(ctx, &u.argument, curr_sym, next_sym, local_sets, local_visited_arrays)
        }
        Expression::LogicalExpression(l) => {
            expr_has_visited_check(ctx, &l.left, curr_sym, next_sym, local_sets, local_visited_arrays)
                || expr_has_visited_check(ctx, &l.right, curr_sym, next_sym, local_sets, local_visited_arrays)
        }
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee) {
                let method = m.property.name.as_str();
                if matches!(method, "has" | "includes" | "indexOf")
                    && c.arguments.first().and_then(|a| a.as_expression()).is_some_and(matches_node)
                {
                    let _ = local_sets;
                    return true;
                }
            }
            false
        }
        Expression::ComputedMemberExpression(cm) => {
            ctx.expr_sym(&cm.object).is_some_and(|s| local_visited_arrays.contains(&s)) && matches_node(&cm.expression)
        }
        Expression::BinaryExpression(b) => {
            expr_has_visited_check(ctx, &b.left, curr_sym, next_sym, local_sets, local_visited_arrays)
                || expr_has_visited_check(ctx, &b.right, curr_sym, next_sym, local_sets, local_visited_arrays)
        }
        _ => false,
    }
}

fn expr_has_hop_limit(ctx: &FileCtx<'_>, expr: &Expression<'_>, curr_sym: SymbolId, dst_sym: SymbolId, next_sym: Option<SymbolId>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => {
            expr_has_hop_limit(ctx, &l.left, curr_sym, dst_sym, next_sym) || expr_has_hop_limit(ctx, &l.right, curr_sym, dst_sym, next_sym)
        }
        Expression::BinaryExpression(b) => {
            if !matches!(
                b.operator,
                BinaryOperator::LessThan | BinaryOperator::LessEqualThan | BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan
            ) {
                return false;
            }
            // Exclude sentinel checks like `next < 0` or `curr >= 0`.
            let l_is_node = ctx.expr_sym(&b.left).is_some_and(|s| s == curr_sym || s == dst_sym || Some(s) == next_sym);
            let r_is_node = ctx.expr_sym(&b.right).is_some_and(|s| s == curr_sym || s == dst_sym || Some(s) == next_sym);
            if (l_is_node && is_zero_literal(&b.right)) || (r_is_node && is_zero_literal(&b.left)) {
                return false;
            }
            // Match `path.length < size`, `steps < n`, `steps++ < n`, `remaining-- > 0`, `hops <= size`.
            is_length_or_counter_expr(&b.left) || is_length_or_counter_expr(&b.right)
        }
        Expression::UpdateExpression(u) => matches!(u.operator, UpdateOperator::Increment | UpdateOperator::Decrement),
        _ => false,
    }
}

fn is_length_or_counter_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "length" | "size"),
        Expression::UpdateExpression(_) => true,
        Expression::Identifier(_) => true,
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_next_hop_body_guards(
    ctx: &FileCtx<'_>,
    body: &[Statement<'_>],
    curr_sym: SymbolId,
    dst_sym: SymbolId,
    next_sym: Option<SymbolId>,
    local_sets: &BTreeSet<SymbolId>,
    local_visited_arrays: &BTreeSet<SymbolId>,
    has_visited: &mut bool,
    has_hop_limit: &mut bool,
    unmodeled_exit: &mut bool,
) {
    for stmt in body {
        match stmt {
            Statement::IfStatement(i) => {
                if expr_has_visited_check(ctx, &i.test, curr_sym, next_sym, local_sets, local_visited_arrays) {
                    *has_visited = true;
                } else if expr_has_hop_limit(ctx, &i.test, curr_sym, dst_sym, next_sym) && body_exits_loop(&i.consequent) {
                    *has_hop_limit = true;
                } else if body_exits_loop(&i.consequent)
                    && !is_missing_hop_sentinel_check(ctx, &i.test, curr_sym, next_sym)
                    && !is_if_sym_eq_dst_exit(ctx, stmt, curr_sym, dst_sym)
                {
                    *unmodeled_exit = true;
                }
            }
            Statement::BlockStatement(b) => inspect_next_hop_body_guards(
                ctx,
                &b.body,
                curr_sym,
                dst_sym,
                next_sym,
                local_sets,
                local_visited_arrays,
                has_visited,
                has_hop_limit,
                unmodeled_exit,
            ),
            _ => {}
        }
    }
}

fn is_missing_hop_sentinel_check(ctx: &FileCtx<'_>, expr: &Expression<'_>, curr_sym: SymbolId, next_sym: Option<SymbolId>) -> bool {
    let matches_node = |e: &Expression<'_>| -> bool {
        let s = ctx.expr_sym(e);
        s == Some(curr_sym) || (next_sym.is_some() && s == next_sym)
    };
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
                (matches_node(&b.left) && is_sentinel_literal(&b.right)) || (matches_node(&b.right) && is_sentinel_literal(&b.left))
            } else if b.operator == BinaryOperator::LessThan {
                matches_node(&b.left) && is_zero_literal(&b.right)
            } else {
                false
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => matches_node(&u.argument),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Immutable Path-Witness Tree Stack Extraction
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn find_tree_stack_reconstruction(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    table_sym: SymbolId,
    left_prop: &str,
    right_prop: &str,
    target_prop: Option<&str>,
    layout: MatrixLayout,
    param_syms: &BTreeSet<SymbolId>,
    relax_span: Span,
) -> Option<ReconResult> {
    let mut stack_syms = BTreeSet::new();
    let mut witness_vars = BTreeSet::new();
    search_tree_stack_in_stmts(
        ctx,
        stmts,
        table_sym,
        left_prop,
        right_prop,
        target_prop,
        layout,
        param_syms,
        relax_span,
        &mut stack_syms,
        &mut witness_vars,
    )
}

#[allow(clippy::too_many_arguments)]
fn search_tree_stack_in_stmts(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    table_sym: SymbolId,
    left_prop: &str,
    right_prop: &str,
    target_prop: Option<&str>,
    layout: MatrixLayout,
    param_syms: &BTreeSet<SymbolId>,
    relax_span: Span,
    stack_syms: &mut BTreeSet<SymbolId>,
    witness_vars: &mut BTreeSet<SymbolId>,
) -> Option<ReconResult> {
    for stmt in stmts {
        if stmt.span().end <= relax_span.end {
            continue;
        }
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let Some((sym, _)) = binding_symbol(&d.id) else { continue };
                    let Some(init) = &d.init else { continue };
                    if expr_reads_matrix(ctx, init, table_sym) {
                        if let Expression::ArrayExpression(_) = unwrap_expr(init) {
                            stack_syms.insert(sym);
                        } else {
                            witness_vars.insert(sym);
                        }
                    } else if let Expression::ArrayExpression(arr) = unwrap_expr(init) {
                        let seeds_witness = arr.elements.iter().any(|el| {
                            el.as_expression().is_some_and(|e| {
                                expr_reads_matrix(ctx, e, table_sym) || ctx.expr_sym(e).is_some_and(|s| witness_vars.contains(&s))
                            })
                        });
                        if seeds_witness || arr.elements.is_empty() {
                            stack_syms.insert(sym);
                        }
                    }
                    if let Some(res) =
                        search_tree_stack_in_expr(ctx, init, table_sym, left_prop, right_prop, target_prop, layout, param_syms)
                    {
                        return Some(res);
                    }
                }
            }
            Statement::WhileStatement(w) => {
                if let Some(res) = classify_tree_stack_loop(
                    ctx,
                    w.span,
                    &w.test,
                    stmt_slice(&w.body),
                    table_sym,
                    left_prop,
                    right_prop,
                    target_prop,
                    param_syms,
                    stack_syms,
                ) {
                    return Some(res);
                }
            }
            Statement::ForStatement(f) => {
                let mut s_syms = stack_syms.clone();
                let mut w_vars = witness_vars.clone();
                if let Some(res) = search_tree_stack_in_stmts(
                    ctx,
                    stmt_slice(&f.body),
                    table_sym,
                    left_prop,
                    right_prop,
                    target_prop,
                    layout,
                    param_syms,
                    relax_span,
                    &mut s_syms,
                    &mut w_vars,
                ) {
                    return Some(res);
                }
            }
            Statement::ForOfStatement(f) => {
                let mut s_syms = stack_syms.clone();
                let mut w_vars = witness_vars.clone();
                if let Some(res) = search_tree_stack_in_stmts(
                    ctx,
                    stmt_slice(&f.body),
                    table_sym,
                    left_prop,
                    right_prop,
                    target_prop,
                    layout,
                    param_syms,
                    relax_span,
                    &mut s_syms,
                    &mut w_vars,
                ) {
                    return Some(res);
                }
            }
            Statement::IfStatement(i) => {
                let mut s_syms = stack_syms.clone();
                let mut w_vars = witness_vars.clone();
                if let Some(res) = search_tree_stack_in_stmts(
                    ctx,
                    stmt_slice(&i.consequent),
                    table_sym,
                    left_prop,
                    right_prop,
                    target_prop,
                    layout,
                    param_syms,
                    relax_span,
                    &mut s_syms,
                    &mut w_vars,
                ) {
                    return Some(res);
                }
                if let Some(alt) = &i.alternate {
                    let mut s_syms = stack_syms.clone();
                    let mut w_vars = witness_vars.clone();
                    if let Some(res) = search_tree_stack_in_stmts(
                        ctx,
                        stmt_slice(alt),
                        table_sym,
                        left_prop,
                        right_prop,
                        target_prop,
                        layout,
                        param_syms,
                        relax_span,
                        &mut s_syms,
                        &mut w_vars,
                    ) {
                        return Some(res);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                let mut s_syms = stack_syms.clone();
                let mut w_vars = witness_vars.clone();
                if let Some(res) = search_tree_stack_in_stmts(
                    ctx,
                    &b.body,
                    table_sym,
                    left_prop,
                    right_prop,
                    target_prop,
                    layout,
                    param_syms,
                    relax_span,
                    &mut s_syms,
                    &mut w_vars,
                ) {
                    return Some(res);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let mut inner_params = param_syms.clone();
                    collect_param_symbols(&f.params, &mut inner_params);
                    let mut s_syms = BTreeSet::new();
                    let mut w_vars = BTreeSet::new();
                    if let Some(res) = search_tree_stack_in_stmts(
                        ctx,
                        &body.statements,
                        table_sym,
                        left_prop,
                        right_prop,
                        target_prop,
                        layout,
                        &inner_params,
                        Span::new(0, 0),
                        &mut s_syms,
                        &mut w_vars,
                    ) {
                        return Some(res);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && let Some(res) =
                        search_tree_stack_in_expr(ctx, arg, table_sym, left_prop, right_prop, target_prop, layout, param_syms)
                {
                    return Some(res);
                }
            }
            _ => {}
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn search_tree_stack_in_expr(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    table_sym: SymbolId,
    left_prop: &str,
    right_prop: &str,
    target_prop: Option<&str>,
    layout: MatrixLayout,
    param_syms: &BTreeSet<SymbolId>,
) -> Option<ReconResult> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let ArrowFunctionBody::FunctionBody(body) = &a.body else { return None };
            let mut inner_params = param_syms.clone();
            collect_param_symbols(&a.params, &mut inner_params);
            let mut s_syms = BTreeSet::new();
            let mut w_vars = BTreeSet::new();
            search_tree_stack_in_stmts(
                ctx,
                &body.statements,
                table_sym,
                left_prop,
                right_prop,
                target_prop,
                layout,
                &inner_params,
                Span::new(0, 0),
                &mut s_syms,
                &mut w_vars,
            )
        }
        Expression::FunctionExpression(f) => {
            let body = f.body.as_ref()?;
            let mut inner_params = param_syms.clone();
            collect_param_symbols(&f.params, &mut inner_params);
            let mut s_syms = BTreeSet::new();
            let mut w_vars = BTreeSet::new();
            search_tree_stack_in_stmts(
                ctx,
                &body.statements,
                table_sym,
                left_prop,
                right_prop,
                target_prop,
                layout,
                &inner_params,
                Span::new(0, 0),
                &mut s_syms,
                &mut w_vars,
            )
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if let Some(res) =
                            search_tree_stack_in_expr(ctx, &p.value, table_sym, left_prop, right_prop, target_prop, layout, param_syms)
                        {
                            return Some(res);
                        }
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            let mut inner_params = param_syms.clone();
                            collect_param_symbols(&m.value.params, &mut inner_params);
                            let mut s_syms = BTreeSet::new();
                            let mut w_vars = BTreeSet::new();
                            if let Some(res) = search_tree_stack_in_stmts(
                                ctx,
                                &body.statements,
                                table_sym,
                                left_prop,
                                right_prop,
                                target_prop,
                                layout,
                                &inner_params,
                                Span::new(0, 0),
                                &mut s_syms,
                                &mut w_vars,
                            ) {
                                return Some(res);
                            }
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
            None
        }
        _ => None,
    }
}

fn expr_reads_matrix(ctx: &FileCtx<'_>, expr: &Expression<'_>, matrix_sym: SymbolId) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(cm) => {
            ctx.expr_sym(&cm.object) == Some(matrix_sym) || expr_reads_matrix(ctx, &cm.object, matrix_sym)
        }
        Expression::ArrayExpression(arr) => arr.elements.iter().any(|el| {
            matches!(el, ArrayExpressionElement::SpreadElement(s) if expr_reads_matrix(ctx, &s.argument, matrix_sym))
                || el.as_expression().is_some_and(|e| expr_reads_matrix(ctx, e, matrix_sym))
        }),
        Expression::ConditionalExpression(c) => {
            expr_reads_matrix(ctx, &c.consequent, matrix_sym) || expr_reads_matrix(ctx, &c.alternate, matrix_sym)
        }
        Expression::LogicalExpression(l) => expr_reads_matrix(ctx, &l.left, matrix_sym) || expr_reads_matrix(ctx, &l.right, matrix_sym),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_tree_stack_loop(
    ctx: &FileCtx<'_>,
    span: Span,
    test: &Expression<'_>,
    body: &[Statement<'_>],
    table_sym: SymbolId,
    left_prop: &str,
    right_prop: &str,
    target_prop: Option<&str>,
    param_syms: &BTreeSet<SymbolId>,
    stack_syms: &BTreeSet<SymbolId>,
) -> Option<ReconResult> {
    let stack_sym = extract_stack_length_sym(ctx, test)?;
    if !stack_syms.contains(&stack_sym) {
        return None;
    }

    // Find `const node = stack.pop()` (LIFO). Reject `.shift()` (FIFO) as unknown.
    let mut popped_sym: Option<SymbolId> = None;
    let mut uses_shift = false;
    let mut prop_aliases: BTreeMap<SymbolId, String> = BTreeMap::new();

    for stmt in body {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                let Some(init) = &d.init else { continue };
                if let Expression::CallExpression(c) = unwrap_expr(init)
                    && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                    && ctx.expr_sym(&m.object) == Some(stack_sym)
                {
                    if m.property.name.as_str() == "pop"
                        && let Some((sym, _)) = binding_symbol(&d.id)
                    {
                        popped_sym = Some(sym);
                    } else if m.property.name.as_str() == "shift" {
                        uses_shift = true;
                    }
                }
                // Support `const { left, right } = witness` or `const l = witness.left`.
                if let Some(p_sym) = popped_sym {
                    record_witness_prop_aliases(ctx, &d.id, init, p_sym, &mut prop_aliases);
                }
            }
        }
    }

    if uses_shift {
        return Some(ReconResult {
            mode: None,
            span,
            unknown_reasons: vec!["path-witness traversal uses FIFO `shift()` instead of LIFO `pop()`".to_string()],
        });
    }
    let popped_sym = popped_sym?;

    // Find push order of `(left_prop, right_prop)` onto `stack_sym`.
    let push_order = find_stack_push_order(ctx, body, stack_sym, popped_sym, left_prop, right_prop, &prop_aliases)?;
    let prunes_cycles = body_has_cycle_pruning(ctx, body, popped_sym, target_prop);

    let mut unknown_reasons = Vec::new();
    if body_mutates_matrix(ctx, body, table_sym) {
        unknown_reasons.push("path-witness table is mutated during stack reconstruction".to_string());
    }
    check_relaxation_callbacks(ctx, body, param_syms, &mut unknown_reasons);

    Some(ReconResult {
        mode: Some(ReconstructionMode::ImmutablePathTreeStack { left_first: push_order, prunes_cycles }),
        span,
        unknown_reasons,
    })
}

fn extract_stack_length_sym(ctx: &FileCtx<'_>, test: &Expression<'_>) -> Option<SymbolId> {
    match unwrap_expr(test) {
        Expression::BinaryExpression(b) => {
            if matches!(b.operator, BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                && is_zero_literal(&b.right)
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&b.left)
                && m.property.name.as_str() == "length"
            {
                return ctx.expr_sym(&m.object);
            }
            if matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                && is_zero_literal(&b.left)
                && let Expression::StaticMemberExpression(m) = unwrap_expr(&b.right)
                && m.property.name.as_str() == "length"
            {
                return ctx.expr_sym(&m.object);
            }
            None
        }
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "length" => ctx.expr_sym(&m.object),
        _ => None,
    }
}

fn record_witness_prop_aliases(
    ctx: &FileCtx<'_>,
    pat: &BindingPattern<'_>,
    init: &Expression<'_>,
    popped_sym: SymbolId,
    out: &mut BTreeMap<SymbolId, String>,
) {
    if ctx.expr_sym(init) == Some(popped_sym)
        && let BindingPattern::ObjectPattern(obj) = pat
    {
        for prop in &obj.properties {
            if let Some(kname) = prop_key_name(&prop.key)
                && let Some((sym, _)) = binding_symbol(&prop.value)
            {
                out.insert(sym, kname);
            }
        }
        return;
    }
    if let Expression::StaticMemberExpression(m) = unwrap_expr(init)
        && ctx.expr_sym(&m.object) == Some(popped_sym)
        && let Some((sym, _)) = binding_symbol(pat)
    {
        out.insert(sym, m.property.name.as_str().to_string());
    }
}

/// Returns `Some(true)` if `right` is pushed before `left` (so LIFO `pop()` expands `left` first),
/// or `Some(false)` if `left` is pushed before `right` (so LIFO `pop()` expands `right` first).
fn find_stack_push_order(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    stack_sym: SymbolId,
    popped_sym: SymbolId,
    left_prop: &str,
    right_prop: &str,
    prop_aliases: &BTreeMap<SymbolId, String>,
) -> Option<bool> {
    let mut seq_pushes: Vec<bool> = Vec::new(); // true = left, false = right
    let mut local_aliases = prop_aliases.clone();

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        record_witness_prop_aliases(ctx, &d.id, init, popped_sym, &mut local_aliases);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(c) = unwrap_expr(&es.expression)
                    && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                    && m.property.name.as_str() == "push"
                    && ctx.expr_sym(&m.object) == Some(stack_sym)
                {
                    let mut args_kind = Vec::new();
                    for arg in &c.arguments {
                        if let Some(e) = arg.as_expression()
                            && let Some(is_left) = classify_child_arg(ctx, e, popped_sym, left_prop, right_prop, &local_aliases)
                        {
                            args_kind.push(is_left);
                        }
                    }
                    // Single call `stack.push(w.right, w.left)` -> `[false, true]` => left_first = true!
                    // Single call `stack.push(w.left, w.right)` -> `[true, false]` => left_first = false!
                    if args_kind.len() == 2 && args_kind[0] != args_kind[1] {
                        return Some(!args_kind[0]);
                    }
                    if args_kind.len() == 1 {
                        seq_pushes.push(args_kind[0]);
                        if seq_pushes.len() == 2 && seq_pushes[0] != seq_pushes[1] {
                            return Some(!seq_pushes[0]);
                        }
                    }
                }
            }
            Statement::IfStatement(i) => {
                if let Some(order) =
                    find_stack_push_order(ctx, stmt_slice(&i.consequent), stack_sym, popped_sym, left_prop, right_prop, &local_aliases)
                {
                    return Some(order);
                }
                if let Some(alt) = &i.alternate
                    && let Some(order) =
                        find_stack_push_order(ctx, stmt_slice(alt), stack_sym, popped_sym, left_prop, right_prop, &local_aliases)
                {
                    return Some(order);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(order) = find_stack_push_order(ctx, &b.body, stack_sym, popped_sym, left_prop, right_prop, &local_aliases) {
                    return Some(order);
                }
            }
            _ => {}
        }
    }
    None
}

fn classify_child_arg(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    popped_sym: SymbolId,
    left_prop: &str,
    right_prop: &str,
    prop_aliases: &BTreeMap<SymbolId, String>,
) -> Option<bool> {
    let prop_name = match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if ctx.expr_sym(&m.object) == Some(popped_sym) => Some(m.property.name.as_str()),
        Expression::Identifier(id) => ctx.ref_sym(id).and_then(|s| prop_aliases.get(&s).map(String::as_str)),
        _ => None,
    }?;
    if prop_name == left_prop {
        Some(true)
    } else if prop_name == right_prop {
        Some(false)
    } else {
        None
    }
}

fn body_has_cycle_pruning(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], popped_sym: SymbolId, target_prop: Option<&str>) -> bool {
    let mut target_pos_syms = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some((sym, _)) = binding_symbol(&d.id)
                        && let Some(init) = &d.init
                        && expr_reads_witness_target_position(ctx, init, popped_sym, target_prop)
                    {
                        target_pos_syms.insert(sym);
                    }
                }
            }
            Statement::IfStatement(i) => {
                if expr_checks_target_revisit(ctx, &i.test, popped_sym, target_prop, &target_pos_syms)
                    && stmt_contains_continue(&i.consequent)
                {
                    return true;
                }
                if body_has_cycle_pruning(ctx, stmt_slice(&i.consequent), popped_sym, target_prop) {
                    return true;
                }
            }
            Statement::BlockStatement(b) if body_has_cycle_pruning(ctx, &b.body, popped_sym, target_prop) => return true,
            _ => {}
        }
    }
    false
}

fn expr_is_witness_target(ctx: &FileCtx<'_>, expr: &Expression<'_>, popped_sym: SymbolId, target_prop: Option<&str>) -> bool {
    if let Expression::StaticMemberExpression(m) = unwrap_expr(expr)
        && ctx.expr_sym(&m.object) == Some(popped_sym)
    {
        return target_prop.is_none_or(|tp| m.property.name.as_str() == tp);
    }
    false
}

fn expr_reads_witness_target_position(ctx: &FileCtx<'_>, expr: &Expression<'_>, popped_sym: SymbolId, target_prop: Option<&str>) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(cm) => expr_is_witness_target(ctx, &cm.expression, popped_sym, target_prop),
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && matches!(m.property.name.as_str(), "indexOf" | "get" | "has")
                && c.arguments
                    .first()
                    .and_then(|a| a.as_expression())
                    .is_some_and(|e| expr_is_witness_target(ctx, e, popped_sym, target_prop))
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn expr_checks_target_revisit(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    popped_sym: SymbolId,
    target_prop: Option<&str>,
    target_pos_syms: &BTreeSet<SymbolId>,
) -> bool {
    if expr_reads_witness_target_position(ctx, expr, popped_sym, target_prop) {
        return true;
    }
    if let Expression::BinaryExpression(b) = unwrap_expr(expr) {
        let is_pos = |e: &Expression<'_>| -> bool {
            ctx.expr_sym(e).is_some_and(|s| target_pos_syms.contains(&s))
                || expr_reads_witness_target_position(ctx, e, popped_sym, target_prop)
        };
        if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) {
            return (is_pos(&b.left) && is_sentinel_literal(&b.right)) || (is_pos(&b.right) && is_sentinel_literal(&b.left));
        }
        if b.operator == BinaryOperator::GreaterEqualThan {
            return is_pos(&b.left) && is_zero_literal(&b.right);
        }
    }
    false
}

fn stmt_contains_continue(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_continue),
        Statement::IfStatement(i) => {
            stmt_contains_continue(&i.consequent) || i.alternate.as_ref().is_some_and(|a| stmt_contains_continue(a))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Non-All-Pairs Shortest-Path Walker Detection (Unknown decline, 0 CLI findings)
// ---------------------------------------------------------------------------

fn detect_non_all_pairs_walker(
    ctx: &FileCtx<'_>,
    cand: &CandidateFn<'_>,
    matrices: &BTreeMap<SymbolId, MatrixDeclInfo>,
) -> Option<CyclicNextHopSolverIr> {
    // Only emit an Unknown case for a function that unmistakably looks like a single-source
    // shortest-path algorithm (Infinity distance array + relaxation `<` + `while` path walker)
    // without a Floyd-Warshall triple k/i/j loop.
    let dist = matrices.values().find(|m| m.has_infinity_fill)?;
    let (relax_span, has_1d_relax) = find_single_source_relaxation(ctx, &cand.body.statements, dist.sym)?;
    if !has_1d_relax {
        return None;
    }
    let recon_span = find_any_while_walker(&cand.body.statements, relax_span)?;

    Some(CyclicNextHopSolverIr {
        path: ctx.path.to_string(),
        source_digest: ctx.digest.clone(),
        fn_name: cand.name.clone(),
        fn_site: ctx.site(cand.span, format!("shortest-path walker `{}`", cand.name)),
        dist_init_site: ctx.site(dist.span, "distance array initialization"),
        relax_loop_site: ctx.site(relax_span, "non-all-pairs relaxation"),
        relax_update_site: ctx.site(relax_span, "non-all-pairs relaxation update"),
        neg_diag_site: None,
        recon_loop_site: Some(ctx.site(recon_span, "path reconstruction loop")),
        layout: dist.layout,
        numeric_domain: dist.domain,
        addition_order: AdditionOrder::IKPlusKJ,
        tie_policy: TiePolicy::StrictLess,
        has_diagonal_zero_init: false,
        has_negative_diagonal_guard: false,
        requires_next_ik_defined: false,
        reconstruction: None,
        unknown_reasons: vec!["non-all-pairs shortest-path walker (missing triple k/i/j Floyd-Warshall relaxation)".to_string()],
    })
}

fn find_single_source_relaxation(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], dist_sym: SymbolId) -> Option<(Span, bool)> {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(i) => {
                if let Expression::BinaryExpression(b) = unwrap_expr(&i.test)
                    && matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::GreaterThan)
                    && (expr_reads_matrix(ctx, &b.left, dist_sym) || expr_reads_matrix(ctx, &b.right, dist_sym))
                    && body_mutates_matrix(ctx, stmt_slice(&i.consequent), dist_sym)
                {
                    return Some((i.span, true));
                }
                if let Some(found) = find_single_source_relaxation(ctx, stmt_slice(&i.consequent), dist_sym) {
                    return Some(found);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(found) = find_single_source_relaxation(ctx, stmt_slice(&f.body), dist_sym) {
                    return Some(found);
                }
            }
            Statement::ForOfStatement(f) => {
                if let Some(found) = find_single_source_relaxation(ctx, stmt_slice(&f.body), dist_sym) {
                    return Some(found);
                }
            }
            Statement::WhileStatement(w) => {
                if let Some(found) = find_single_source_relaxation(ctx, stmt_slice(&w.body), dist_sym) {
                    return Some(found);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_single_source_relaxation(ctx, &b.body, dist_sym) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_any_while_walker(stmts: &[Statement<'_>], after_span: Span) -> Option<Span> {
    for stmt in stmts {
        if stmt.span().end <= after_span.end {
            continue;
        }
        match stmt {
            Statement::WhileStatement(w) => {
                if matches!(unwrap_expr(&w.test), Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality))
                {
                    return Some(w.span);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(sp) = find_any_while_walker(stmt_slice(&f.body), after_span) {
                    return Some(sp);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(sp) = find_any_while_walker(stmt_slice(&i.consequent), after_span) {
                    return Some(sp);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_any_while_walker(&b.body, after_span) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}
