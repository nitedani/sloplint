//! Front-end Oxc AST + semantic-binding extractor for `same-value-zero-folding`.
//!
//! Structurally locates constant-value-set evaluators / abstract interpreters that collect possible
//! evaluated expression values in an ECMAScript `Set` (`SameValueZero` key canonicalization, which
//! collapses `-0` to `+0`) and read back a singleton known constant (`size === 1` / `size > 1`).
//!
//! Tracks each numeric insertion path (`Literal`, `UnaryExpression`, `BinaryExpression`,
//! `LogicalExpression`, `CallExpression`, plus `MemberExpression` constants), whether `-0` is
//! tagged via `Object.is(v, -0)` (in either operand order) with a resolved sentinel `Symbol`,
//! whether `ConditionalExpression` joins merge candidate sets, and whether singleton readback
//! restores that exact sentinel `Symbol` back to `-0`.
//!
//! Zero repository, file-path, or identifier names are hardcoded. All Oxc AST/semantic inspection
//! stays inside `src/front/`; `src/study/same_value.rs` operates strictly on the parser-free IR.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ClassElement,
    ConditionalExpression, Declaration, ExportDefaultDeclarationKind, Expression, ForOfStatement, FormalParameters, FunctionBody,
    IfStatement, LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, SwitchStatement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 128;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/same_value.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SameValueSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprSlot {
    Literal = 0,
    Unary = 1,
    Binary = 2,
    Logical = 3,
    Call = 4,
}

impl ExprSlot {
    pub const ALL: [Self; 5] = [Self::Literal, Self::Unary, Self::Binary, Self::Logical, Self::Call];

    pub const fn index(self) -> usize {
        self as usize
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Literal => "Literal",
            Self::Unary => "UnaryExpression",
            Self::Binary => "BinaryExpression",
            Self::Logical => "LogicalExpression",
            Self::Call => "CallExpression",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TagPolicy {
    /// Raw insertion into `Set` (ECMAScript `SameValueZero` converts `-0` to `+0`).
    Untagged,
    /// Exact `-0` check (`Object.is(v, -0)` in either operand order, or `v === 0 && 1 / v < 0`)
    /// substituting a distinct sentinel `Symbol`.
    ExactNegZeroSymbol,
    /// Broken `v === -0` / `v == -0` check that tags BOTH `+0` and `-0` as the sentinel.
    BrokenEqZeroSymbol,
    /// Unmodeled custom tagging or transformation.
    Unmodeled(String),
}

impl TagPolicy {
    pub fn label(&self) -> String {
        match self {
            Self::Untagged => "untagged (raw Set.add)".to_string(),
            Self::ExactNegZeroSymbol => "Object.is(-0) sentinel symbol".to_string(),
            Self::BrokenEqZeroSymbol => "broken === -0 sentinel (matches +0 too)".to_string(),
            Self::Unmodeled(reason) => format!("unmodeled tag ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotExtractionIr {
    pub slot: ExprSlot,
    pub present: bool,
    pub tag: TagPolicy,
    pub supported_ops: Vec<String>,
    pub site: Option<SameValueSite>,
}

impl SlotExtractionIr {
    fn absent(slot: ExprSlot) -> Self {
        Self { slot, present: false, tag: TagPolicy::Untagged, supported_ops: Vec::new(), site: None }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CollectionKind {
    /// Fresh built-in `new Set()` (`SameValueZero` key canonicalization).
    BuiltInSet,
    /// Parameterized / injected collection constructor or unverified collection parameter.
    Parameterized { detail: String },
    /// Custom or non-`Set` collection (e.g. `Map` or custom class).
    Custom { detail: String },
}

impl CollectionKind {
    pub fn label(&self) -> String {
        match self {
            Self::BuiltInSet => "built-in Set (SameValueZero)".to_string(),
            Self::Parameterized { detail } => format!("parameterized collection ({detail})"),
            Self::Custom { detail } => format!("custom collection ({detail})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReadbackKind {
    /// Iterates the set to read `value`, then checks `size > 1` / `size === 1` for known constant.
    LoopAndSizeCheck { restores_sentinel: bool, sentinel_matches_tagger: bool, rejects_symbol_as_unknown: bool },
    /// Checks `size === 1` and directly reads the singleton element (`[v] = set`, `next().value`, etc.).
    DirectSingleton { restores_sentinel: bool, sentinel_matches_tagger: bool },
    /// No singleton constant-result readback found.
    None,
}

impl ReadbackKind {
    pub fn has_constant_contract(&self) -> bool {
        !matches!(self, Self::None)
    }

    pub fn restores_matching_sentinel(&self) -> bool {
        match self {
            Self::LoopAndSizeCheck { restores_sentinel, sentinel_matches_tagger, .. }
            | Self::DirectSingleton { restores_sentinel, sentinel_matches_tagger } => *restores_sentinel && *sentinel_matches_tagger,
            Self::None => false,
        }
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::LoopAndSizeCheck { restores_sentinel: true, sentinel_matches_tagger: true, .. } => {
                "loop readback + size check (restores -0 sentinel)"
            }
            Self::LoopAndSizeCheck { .. } => "loop readback + size check (no -0 sentinel restore)",
            Self::DirectSingleton { restores_sentinel: true, sentinel_matches_tagger: true } => {
                "direct size === 1 readback (restores -0 sentinel)"
            }
            Self::DirectSingleton { .. } => "direct size === 1 readback (no -0 sentinel restore)",
            Self::None => "no singleton constant readback",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SameValueEvaluatorIr {
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub site: SameValueSite,
    pub collection_site: Option<SameValueSite>,
    pub tagger_site: Option<SameValueSite>,
    pub readback_site: Option<SameValueSite>,
    pub join_site: Option<SameValueSite>,
    pub collection: CollectionKind,
    pub slots: [SlotExtractionIr; 5],
    pub has_member_constant_slot: bool,
    pub member_constant_tag: TagPolicy,
    pub has_conditional_join: bool,
    pub conditional_merges_sets: bool,
    pub readback: ReadbackKind,
    pub has_sensitive_observer: bool,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SameValueProgramIr {
    pub evaluators: Vec<SameValueEvaluatorIr>,
}

// ---------------------------------------------------------------------------
// Program Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> SameValueProgramIr {
    let mut evaluators = Vec::new();
    let mut candidate_files = 0usize;

    let mut paths: Vec<_> = program.snapshot.paths().iter().collect();
    paths.sort();

    for path in paths {
        if candidate_files >= MAX_CANDIDATE_FILES {
            break;
        }
        let path_str = path.as_str();
        if !is_js_ts_file(path_str) || is_non_prod_path(path_str) {
            continue;
        }
        if let Some(file) = program.files.iter().find(|f| &f.path == path)
            && !matches!(file.kind, FileKind::Source)
        {
            continue;
        }
        let Some(text) = program.snapshot.text(path) else { continue };
        if !quick_prefilter(text) {
            continue;
        }
        candidate_files += 1;
        extract_file(path_str, text, &mut evaluators);
    }

    evaluators.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.site.line.cmp(&b.site.line)).then_with(|| a.name.cmp(&b.name)));
    SameValueProgramIr { evaluators }
}

fn is_js_ts_file(path: &str) -> bool {
    matches!(path.rsplit('.').next(), Some("js" | "mjs" | "cjs" | "jsx" | "ts" | "mts" | "cts" | "tsx")) && !path.ends_with(".d.ts")
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

/// Fast lexical prefilter: skips files that cannot possibly contain an AST constant-value-set
/// evaluator before invoking the Oxc parser.
fn quick_prefilter(text: &str) -> bool {
    if !text.contains(".add(") || !text.contains(".size") {
        return false;
    }
    let ast_markers = [
        "UnaryExpression",
        "BinaryExpression",
        "LogicalExpression",
        "ConditionalExpression",
        "CallExpression",
        "Literal",
        "NumericLiteral",
    ];
    let hits = ast_markers.iter().filter(|m| text.contains(**m)).count();
    hits >= 2
}

// ---------------------------------------------------------------------------
// Internal Module-Level Extracted Facts
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct TaggerInfo {
    policy: TagPolicy,
    sentinel_sym: Option<SymbolId>,
    span: Span,
}

#[derive(Debug, Clone)]
struct RestorerInfo {
    sentinel_sym: SymbolId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum OpBehavior {
    Exact,
    Unmodeled(String),
}

#[derive(Debug, Clone, Default)]
struct OpTableInfo {
    ops: BTreeMap<String, OpBehavior>,
}

#[derive(Debug, Clone, Default)]
struct GlobalTableInfo {
    has_math_trunc: bool,
    impure_entries: Vec<String>,
    bigint_entries: Vec<String>,
}

#[derive(Debug, Clone)]
enum SetTarget {
    ThisField(String),
    LocalVar(SymbolId),
}

struct FileContext<'a> {
    path: &'a str,
    text: &'a str,
    lines: LineIndex<'a>,
    semantic: &'a Semantic<'a>,
    digest: String,
    symbol_sentinels: BTreeSet<SymbolId>,
    taggers: BTreeMap<SymbolId, TaggerInfo>,
    restorers: BTreeMap<SymbolId, RestorerInfo>,
    op_tables: BTreeMap<SymbolId, OpTableInfo>,
    global_tables: BTreeMap<SymbolId, GlobalTableInfo>,
    class_arg_collections: BTreeMap<(SymbolId, usize), (CollectionKind, Span)>,
    has_file_sensitive_observer: bool,
}

impl<'a> FileContext<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> SameValueSite {
        let s = self.lines.span(span.start, span.end);
        let excerpt = self.excerpt(span);
        SameValueSite { path: self.path.to_string(), line: s.line, column: s.column, label: label.into(), excerpt }
    }

    fn excerpt(&self, span: Span) -> String {
        let start = (span.start as usize).min(self.text.len());
        let end = (span.end as usize).min(self.text.len());
        let slice = self.text.get(start..end).unwrap_or("");
        let first_line = slice.lines().next().unwrap_or("").trim();
        let mut chars = first_line.chars();
        let prefix: String = chars.by_ref().take(96).collect();
        if chars.next().is_some() { format!("{prefix}…") } else { prefix }
    }

    fn resolve_ident_symbol(&self, ident: &oxc_ast::ast::IdentifierReference<'a>) -> Option<SymbolId> {
        let ref_id = ident.reference_id.get()?;
        self.semantic.scoping().get_reference(ref_id).symbol_id()
    }

    fn is_unshadowed_global(&self, ident: &oxc_ast::ast::IdentifierReference<'a>, expected: &str) -> bool {
        ident.name.as_str() == expected && self.resolve_ident_symbol(ident).is_none()
    }
}

fn fnv1a_hex(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

// ---------------------------------------------------------------------------
// File-Level Extraction
// ---------------------------------------------------------------------------

fn extract_file(path: &str, text: &str, out: &mut Vec<SameValueEvaluatorIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);

    let mut ctx = FileContext {
        path,
        text,
        lines,
        semantic: &semantic,
        digest: fnv1a_hex(text),
        symbol_sentinels: BTreeSet::new(),
        taggers: BTreeMap::new(),
        restorers: BTreeMap::new(),
        op_tables: BTreeMap::new(),
        global_tables: BTreeMap::new(),
        class_arg_collections: BTreeMap::new(),
        has_file_sensitive_observer: false,
    };

    // Pass 1: collect Symbol sentinels, operator tables, and globals tables across the whole file.
    let pass1 = scan_pass1(&ctx, &parsed.program.body);
    ctx.symbol_sentinels = pass1.symbol_sentinels;
    ctx.op_tables = pass1.op_tables;
    ctx.global_tables = pass1.global_tables;
    ctx.has_file_sensitive_observer = pass1.has_sensitive_observer;

    // Pass 2: collect tagger/restorer helpers (using resolved symbol_sentinels) and `new Class(...)` providers.
    let pass2 = scan_pass2(&ctx, &parsed.program.body);
    ctx.taggers = pass2.taggers;
    ctx.restorers = pass2.restorers;
    ctx.class_arg_collections = pass2.class_arg_collections;

    // Pass 3: extract class-based and function-based evaluators.
    extract_evaluators_from_stmts(&ctx, &parsed.program.body, out);
}

#[derive(Default)]
struct Pass1Data {
    symbol_sentinels: BTreeSet<SymbolId>,
    op_tables: BTreeMap<SymbolId, OpTableInfo>,
    global_tables: BTreeMap<SymbolId, GlobalTableInfo>,
    has_sensitive_observer: bool,
}

#[derive(Default)]
struct Pass2Data {
    taggers: BTreeMap<SymbolId, TaggerInfo>,
    restorers: BTreeMap<SymbolId, RestorerInfo>,
    class_arg_collections: BTreeMap<(SymbolId, usize), (CollectionKind, Span)>,
}

fn scan_pass1<'a>(ctx: &FileContext<'a>, stmts: &[Statement<'a>]) -> Pass1Data {
    let mut data = Pass1Data::default();
    for stmt in stmts {
        scan_stmt_pass1(ctx, stmt, &mut data);
    }
    data
}

fn scan_stmt_pass1<'a>(ctx: &FileContext<'a>, stmt: &Statement<'a>, data: &mut Pass1Data) {
    match stmt {
        Statement::VariableDeclaration(decl) => scan_var_decl_pass1(ctx, decl, data),
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::VariableDeclaration(decl) => scan_var_decl_pass1(ctx, decl, data),
            Declaration::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    for s in &body.statements {
                        scan_stmt_pass1(ctx, s, data);
                    }
                }
            }
            Declaration::ClassDeclaration(cls) => {
                for el in &cls.body.body {
                    if let ClassElement::MethodDefinition(m) = el
                        && let Some(body) = &m.value.body
                    {
                        for s in &body.statements {
                            scan_stmt_pass1(ctx, s, data);
                        }
                    }
                }
            }
            _ => {}
        },
        Statement::FunctionDeclaration(func) => {
            if let Some(body) = &func.body {
                for s in &body.statements {
                    scan_stmt_pass1(ctx, s, data);
                }
            }
        }
        Statement::ClassDeclaration(cls) => {
            for el in &cls.body.body {
                if let ClassElement::MethodDefinition(m) = el
                    && let Some(body) = &m.value.body
                {
                    for s in &body.statements {
                        scan_stmt_pass1(ctx, s, data);
                    }
                }
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                scan_stmt_pass1(ctx, s, data);
            }
        }
        Statement::ExpressionStatement(es) => {
            if expr_has_sensitive_observer(&es.expression) {
                data.has_sensitive_observer = true;
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument
                && expr_has_sensitive_observer(arg)
            {
                data.has_sensitive_observer = true;
            }
        }
        _ => {}
    }
}

fn scan_var_decl_pass1<'a>(ctx: &FileContext<'a>, decl: &VariableDeclaration<'a>, data: &mut Pass1Data) {
    for declarator in &decl.declarations {
        let Some(init) = &declarator.init else { continue };
        let init = unwrap_expr(init);
        if expr_has_sensitive_observer(init) {
            data.has_sensitive_observer = true;
        }
        let BindingPattern::BindingIdentifier(bi) = &declarator.id else { continue };
        let Some(sym_id) = bi.symbol_id.get() else { continue };

        if is_symbol_creation_expr(ctx, init) {
            data.symbol_sentinels.insert(sym_id);
        } else if let Expression::ObjectExpression(obj) = init {
            if let Some(op_table) = try_extract_op_table(ctx, obj) {
                data.op_tables.insert(sym_id, op_table);
            }
            if let Some(global_table) = try_extract_global_table(ctx, obj) {
                data.global_tables.insert(sym_id, global_table);
            }
        }
    }
}

fn is_symbol_creation_expr<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => ctx.is_unshadowed_global(id, "Symbol"),
        Expression::StaticMemberExpression(mem) => {
            matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Symbol"))
                && mem.property.name.as_str() == "for"
        }
        _ => false,
    }
}

fn try_extract_op_table<'a>(ctx: &FileContext<'a>, obj: &oxc_ast::ast::ObjectExpression<'a>) -> Option<OpTableInfo> {
    let mut ops = BTreeMap::new();
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(key) = property_key_name(&p.key) else { continue };
        if !matches!(key.as_str(), "-" | "+" | "!" | "~" | "*" | "/" | "%" | "**" | "&&" | "||" | "??") {
            continue;
        }
        let behavior = classify_op_handler(ctx, &key, unwrap_expr(&p.value));
        ops.insert(key, behavior);
    }
    if ops.is_empty() { None } else { Some(OpTableInfo { ops }) }
}

fn classify_op_handler<'a>(ctx: &FileContext<'a>, op_key: &str, expr: &Expression<'a>) -> OpBehavior {
    let (params, ret_expr) = match expr {
        Expression::ArrowFunctionExpression(arrow) => {
            let ret = single_return_expr_arrow(&arrow.body);
            (&arrow.params, ret)
        }
        Expression::FunctionExpression(func) => {
            let ret = func.body.as_deref().and_then(single_return_expr_body);
            (&func.params, ret)
        }
        _ => return OpBehavior::Unmodeled(format!("non-function handler for operator `{op_key}`")),
    };
    let Some(ret_expr) = ret_expr else {
        return OpBehavior::Unmodeled(format!("multi-statement handler for operator `{op_key}`"));
    };
    let ret_expr = unwrap_expr(ret_expr);
    let param_syms: Vec<Option<SymbolId>> = params
        .items
        .iter()
        .map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(bi) => bi.symbol_id.get(),
            _ => None,
        })
        .collect();

    if expr_uses_bigint(ctx, ret_expr) {
        return OpBehavior::Unmodeled(format!("BigInt arithmetic in operator `{op_key}`"));
    }

    match op_key {
        "-" => match ret_expr {
            Expression::UnaryExpression(u)
                if u.operator == UnaryOperator::UnaryNegation && expr_is_param(ctx, &u.argument, param_syms.first().copied().flatten()) =>
            {
                OpBehavior::Exact
            }
            _ => OpBehavior::Unmodeled(format!("non-standard unary `-` implementation: {}", ctx.excerpt(ret_expr.span()))),
        },
        "*" | "/" | "%" => {
            let expected = match op_key {
                "*" => BinaryOperator::Multiplication,
                "/" => BinaryOperator::Division,
                "%" => BinaryOperator::Remainder,
                _ => unreachable!(),
            };
            match ret_expr {
                Expression::BinaryExpression(b)
                    if b.operator == expected
                        && expr_is_param(ctx, &b.left, param_syms.first().copied().flatten())
                        && expr_is_param(ctx, &b.right, param_syms.get(1).copied().flatten()) =>
                {
                    OpBehavior::Exact
                }
                _ => OpBehavior::Unmodeled(format!("non-standard binary `{op_key}` implementation: {}", ctx.excerpt(ret_expr.span()))),
            }
        }
        "&&" | "??" | "||" => {
            let expected = match op_key {
                "&&" => LogicalOperator::And,
                "??" => LogicalOperator::Coalesce,
                "||" => LogicalOperator::Or,
                _ => unreachable!(),
            };
            match ret_expr {
                Expression::LogicalExpression(l)
                    if l.operator == expected
                        && expr_is_param(ctx, &l.left, param_syms.first().copied().flatten())
                        && expr_is_param(ctx, &l.right, param_syms.get(1).copied().flatten()) =>
                {
                    OpBehavior::Exact
                }
                _ => OpBehavior::Unmodeled(format!("non-standard logical `{op_key}` implementation: {}", ctx.excerpt(ret_expr.span()))),
            }
        }
        _ => OpBehavior::Exact,
    }
}

fn try_extract_global_table<'a>(ctx: &FileContext<'a>, obj: &oxc_ast::ast::ObjectExpression<'a>) -> Option<GlobalTableInfo> {
    let mut info = GlobalTableInfo::default();
    let mut saw_global_entry = false;
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let val = unwrap_expr(&p.value);
        // Either `[TYPE, Math.trunc]` tuple or direct `Math.trunc`.
        let fn_expr = match val {
            Expression::ArrayExpression(arr) => {
                if arr.elements.len() >= 2 {
                    arr.elements.get(1).and_then(|el| el.as_expression()).map(unwrap_expr)
                } else {
                    None
                }
            }
            other => Some(other),
        };
        let Some(fn_expr) = fn_expr else { continue };
        if is_math_member(ctx, fn_expr, "trunc") {
            info.has_math_trunc = true;
            saw_global_entry = true;
        } else if is_math_member(ctx, fn_expr, "random") || is_impure_builtin_ref(ctx, fn_expr) {
            info.impure_entries.push(ctx.excerpt(fn_expr.span()));
            saw_global_entry = true;
        } else if matches!(fn_expr, Expression::Identifier(id) if ctx.is_unshadowed_global(id, "BigInt")) {
            info.bigint_entries.push("BigInt".to_string());
            saw_global_entry = true;
        } else if is_any_math_or_number_member(ctx, fn_expr) {
            saw_global_entry = true;
        }
    }
    if saw_global_entry { Some(info) } else { None }
}

fn scan_pass2<'a>(ctx: &FileContext<'a>, stmts: &[Statement<'a>]) -> Pass2Data {
    let mut data = Pass2Data::default();
    for stmt in stmts {
        scan_stmt_pass2(ctx, stmt, &mut data);
    }
    data
}

fn scan_stmt_pass2<'a>(ctx: &FileContext<'a>, stmt: &Statement<'a>, data: &mut Pass2Data) {
    match stmt {
        Statement::FunctionDeclaration(func) => {
            if let Some(id) = &func.id
                && let Some(sym_id) = id.symbol_id.get()
                && let Some(body) = &func.body
            {
                classify_helper_fn(ctx, sym_id, &func.params, body, func.span, data);
            }
            if let Some(body) = &func.body {
                scan_fn_body_for_new_set_providers(ctx, &func.params, body, data);
                for s in &body.statements {
                    scan_stmt_pass2(ctx, s, data);
                }
            }
        }
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                let Some(init) = &d.init else { continue };
                let init = unwrap_expr(init);
                if let BindingPattern::BindingIdentifier(bi) = &d.id
                    && let Some(sym_id) = bi.symbol_id.get()
                {
                    match init {
                        Expression::ArrowFunctionExpression(arrow) => {
                            classify_helper_arrow(ctx, sym_id, &arrow.params, &arrow.body, arrow.span, data);
                            scan_arrow_for_new_set_providers(ctx, &arrow.params, &arrow.body, data);
                        }
                        Expression::FunctionExpression(func) => {
                            if let Some(body) = &func.body {
                                classify_helper_fn(ctx, sym_id, &func.params, body, func.span, data);
                                scan_fn_body_for_new_set_providers(ctx, &func.params, body, data);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        Statement::ClassDeclaration(cls) => {
            for el in &cls.body.body {
                if let ClassElement::MethodDefinition(m) = el
                    && let Some(body) = &m.value.body
                {
                    scan_fn_body_for_new_set_providers(ctx, &m.value.params, body, data);
                    for s in &body.statements {
                        scan_stmt_pass2(ctx, s, data);
                    }
                }
            }
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(func) => {
                if let Some(id) = &func.id
                    && let Some(sym_id) = id.symbol_id.get()
                    && let Some(body) = &func.body
                {
                    classify_helper_fn(ctx, sym_id, &func.params, body, func.span, data);
                }
                if let Some(body) = &func.body {
                    scan_fn_body_for_new_set_providers(ctx, &func.params, body, data);
                }
            }
            Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    let init = unwrap_expr(init);
                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                        && let Some(sym_id) = bi.symbol_id.get()
                    {
                        match init {
                            Expression::ArrowFunctionExpression(arrow) => {
                                classify_helper_arrow(ctx, sym_id, &arrow.params, &arrow.body, arrow.span, data);
                                scan_arrow_for_new_set_providers(ctx, &arrow.params, &arrow.body, data);
                            }
                            Expression::FunctionExpression(func) => {
                                if let Some(body) = &func.body {
                                    classify_helper_fn(ctx, sym_id, &func.params, body, func.span, data);
                                    scan_fn_body_for_new_set_providers(ctx, &func.params, body, data);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            Declaration::ClassDeclaration(cls) => {
                for el in &cls.body.body {
                    if let ClassElement::MethodDefinition(m) = el
                        && let Some(body) = &m.value.body
                    {
                        scan_fn_body_for_new_set_providers(ctx, &m.value.params, body, data);
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                for el in &cls.body.body {
                    if let ClassElement::MethodDefinition(m) = el
                        && let Some(body) = &m.value.body
                    {
                        scan_fn_body_for_new_set_providers(ctx, &m.value.params, body, data);
                    }
                }
            }
            ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                if let Some(body) = &func.body {
                    scan_fn_body_for_new_set_providers(ctx, &func.params, body, data);
                }
            }
            _ => {}
        },
        Statement::BlockStatement(block) => {
            for s in &block.body {
                scan_stmt_pass2(ctx, s, data);
            }
        }
        _ => {}
    }
}

fn classify_helper_fn<'a>(
    ctx: &FileContext<'a>,
    sym_id: SymbolId,
    params: &FormalParameters<'a>,
    body: &FunctionBody<'a>,
    span: Span,
    data: &mut Pass2Data,
) {
    if params.items.len() != 1 {
        return;
    }
    let BindingPattern::BindingIdentifier(param_bi) = &params.items[0].pattern else { return };
    let Some(param_sym) = param_bi.symbol_id.get() else { return };

    if let Some(ret) = single_return_expr_body(body) {
        classify_helper_return_expr(ctx, sym_id, param_sym, unwrap_expr(ret), span, data);
        return;
    }
    // Also support `if (Object.is(v, -0)) return SENTINEL; return v;`
    if body.statements.len() == 2
        && let Statement::IfStatement(if_stmt) = &body.statements[0]
        && let Statement::ReturnStatement(ret2) = &body.statements[1]
        && let Some(ret2_arg) = &ret2.argument
        && let Some(then_ret) = single_return_in_stmt(&if_stmt.consequent)
    {
        classify_conditional_tag_or_restore(
            ctx,
            sym_id,
            param_sym,
            unwrap_expr(&if_stmt.test),
            unwrap_expr(then_ret),
            unwrap_expr(ret2_arg),
            span,
            data,
        );
    }
}

fn classify_helper_arrow<'a>(
    ctx: &FileContext<'a>,
    sym_id: SymbolId,
    params: &FormalParameters<'a>,
    body: &ArrowFunctionBody<'a>,
    span: Span,
    data: &mut Pass2Data,
) {
    if params.items.len() != 1 {
        return;
    }
    let BindingPattern::BindingIdentifier(param_bi) = &params.items[0].pattern else { return };
    let Some(param_sym) = param_bi.symbol_id.get() else { return };

    if let Some(ret) = single_return_expr_arrow(body) {
        classify_helper_return_expr(ctx, sym_id, param_sym, unwrap_expr(ret), span, data);
    }
}

fn classify_helper_return_expr<'a>(
    ctx: &FileContext<'a>,
    sym_id: SymbolId,
    param_sym: SymbolId,
    expr: &Expression<'a>,
    span: Span,
    data: &mut Pass2Data,
) {
    if let Expression::ConditionalExpression(cond) = expr {
        classify_conditional_tag_or_restore(
            ctx,
            sym_id,
            param_sym,
            unwrap_expr(&cond.test),
            unwrap_expr(&cond.consequent),
            unwrap_expr(&cond.alternate),
            span,
            data,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_conditional_tag_or_restore<'a>(
    ctx: &FileContext<'a>,
    fn_sym: SymbolId,
    param_sym: SymbolId,
    test: &Expression<'a>,
    consequent: &Expression<'a>,
    alternate: &Expression<'a>,
    span: Span,
    data: &mut Pass2Data,
) {
    // Check tagger: `test(param) ? SENTINEL : param` or `!test(param) ? param : SENTINEL`
    let (negated, inner_test) = unwrap_logical_not(test);
    let (true_branch, false_branch) = if negated { (alternate, consequent) } else { (consequent, alternate) };

    if let Some(sent_sym) = expr_sentinel_symbol(ctx, true_branch)
        && expr_is_param(ctx, false_branch, Some(param_sym))
    {
        if is_exact_neg_zero_test_on_sym(ctx, inner_test, param_sym) {
            data.taggers.insert(fn_sym, TaggerInfo { policy: TagPolicy::ExactNegZeroSymbol, sentinel_sym: Some(sent_sym), span });
            return;
        }
        if is_broken_eq_zero_test_on_sym(ctx, inner_test, param_sym) {
            data.taggers.insert(fn_sym, TaggerInfo { policy: TagPolicy::BrokenEqZeroSymbol, sentinel_sym: Some(sent_sym), span });
            return;
        }
    }

    // Check restorer: `param === SENTINEL ? -0 : param` or `Object.is(param, SENTINEL) ? -0 : param`
    if is_neg_zero_literal(true_branch)
        && expr_is_param(ctx, false_branch, Some(param_sym))
        && let Some(sent_sym) = sentinel_eq_test_on_sym(ctx, inner_test, param_sym)
    {
        data.restorers.insert(fn_sym, RestorerInfo { sentinel_sym: sent_sym });
    }
}

fn scan_fn_body_for_new_set_providers<'a>(
    ctx: &FileContext<'a>,
    params: &FormalParameters<'a>,
    body: &FunctionBody<'a>,
    data: &mut Pass2Data,
) {
    let mut local_collections = BTreeMap::<SymbolId, (CollectionKind, Span)>::new();
    let mut param_syms = BTreeSet::<SymbolId>::new();
    for p in &params.items {
        if let Some(bi) = p.pattern.get_binding_identifier()
            && let Some(sym) = bi.symbol_id.get()
        {
            param_syms.insert(sym);
            if let Some(init) = &p.initializer
                && let Some(kind) = classify_collection_expr(ctx, init, &BTreeMap::new(), &BTreeSet::new())
            {
                local_collections.insert(sym, (kind, init.span()));
            }
        } else if let BindingPattern::AssignmentPattern(ap) = &p.pattern
            && let BindingPattern::BindingIdentifier(bi) = &ap.left
            && let Some(sym) = bi.symbol_id.get()
        {
            param_syms.insert(sym);
            if let Some(kind) = classify_collection_expr(ctx, &ap.right, &BTreeMap::new(), &BTreeSet::new()) {
                local_collections.insert(sym, (kind, ap.right.span()));
            }
        }
    }
    for stmt in &body.statements {
        scan_stmt_for_new_calls(ctx, stmt, &mut local_collections, &param_syms, data);
    }
}

fn scan_arrow_for_new_set_providers<'a>(
    ctx: &FileContext<'a>,
    params: &FormalParameters<'a>,
    body: &ArrowFunctionBody<'a>,
    data: &mut Pass2Data,
) {
    let mut local_collections = BTreeMap::<SymbolId, (CollectionKind, Span)>::new();
    let mut param_syms = BTreeSet::<SymbolId>::new();
    for p in &params.items {
        if let Some(bi) = p.pattern.get_binding_identifier()
            && let Some(sym) = bi.symbol_id.get()
        {
            param_syms.insert(sym);
            if let Some(init) = &p.initializer
                && let Some(kind) = classify_collection_expr(ctx, init, &BTreeMap::new(), &BTreeSet::new())
            {
                local_collections.insert(sym, (kind, init.span()));
            }
        } else if let BindingPattern::AssignmentPattern(ap) = &p.pattern
            && let BindingPattern::BindingIdentifier(bi) = &ap.left
            && let Some(sym) = bi.symbol_id.get()
        {
            param_syms.insert(sym);
            if let Some(kind) = classify_collection_expr(ctx, &ap.right, &BTreeMap::new(), &BTreeSet::new()) {
                local_collections.insert(sym, (kind, ap.right.span()));
            }
        }
    }
    match body {
        ArrowFunctionBody::FunctionBody(fb) => {
            for stmt in &fb.statements {
                scan_stmt_for_new_calls(ctx, stmt, &mut local_collections, &param_syms, data);
            }
        }
        _ => {
            if let Some(expr) = body.as_expression() {
                scan_expr_for_new_calls(ctx, expr, &local_collections, &param_syms, data);
            }
        }
    }
}

fn scan_stmt_for_new_calls<'a>(
    ctx: &FileContext<'a>,
    stmt: &Statement<'a>,
    locals: &mut BTreeMap<SymbolId, (CollectionKind, Span)>,
    param_syms: &BTreeSet<SymbolId>,
    data: &mut Pass2Data,
) {
    match stmt {
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                if let Some(init) = &d.init {
                    scan_expr_for_new_calls(ctx, init, locals, param_syms, data);
                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                        && let Some(sym) = bi.symbol_id.get()
                        && let Some(kind) = classify_collection_expr(ctx, init, locals, param_syms)
                    {
                        locals.insert(sym, (kind, init.span()));
                    }
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                scan_expr_for_new_calls(ctx, arg, locals, param_syms, data);
            }
        }
        Statement::ExpressionStatement(es) => scan_expr_for_new_calls(ctx, &es.expression, locals, param_syms, data),
        Statement::IfStatement(i) => {
            scan_stmt_for_new_calls(ctx, &i.consequent, locals, param_syms, data);
            if let Some(alt) = &i.alternate {
                scan_stmt_for_new_calls(ctx, alt, locals, param_syms, data);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_for_new_calls(ctx, s, locals, param_syms, data);
            }
        }
        _ => {}
    }
}

fn scan_expr_for_new_calls<'a>(
    ctx: &FileContext<'a>,
    expr: &Expression<'a>,
    locals: &BTreeMap<SymbolId, (CollectionKind, Span)>,
    param_syms: &BTreeSet<SymbolId>,
    data: &mut Pass2Data,
) {
    match unwrap_expr(expr) {
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = unwrap_expr(&ne.callee)
                && let Some(cls_sym) = ctx.resolve_ident_symbol(id)
            {
                for (idx, arg) in ne.arguments.iter().enumerate() {
                    if let Some(arg_expr) = arg.as_expression()
                        && let Some(kind) = classify_collection_expr(ctx, arg_expr, locals, param_syms)
                    {
                        data.class_arg_collections.entry((cls_sym, idx)).or_insert((kind, arg_expr.span()));
                    }
                }
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_for_new_calls(ctx, e, locals, param_syms, data);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            scan_expr_for_new_calls(ctx, &c.consequent, locals, param_syms, data);
            scan_expr_for_new_calls(ctx, &c.alternate, locals, param_syms, data);
        }
        _ => {}
    }
}

fn classify_collection_expr<'a>(
    ctx: &FileContext<'a>,
    expr: &Expression<'a>,
    locals: &BTreeMap<SymbolId, (CollectionKind, Span)>,
    param_syms: &BTreeSet<SymbolId>,
) -> Option<CollectionKind> {
    match unwrap_expr(expr) {
        Expression::NewExpression(ne) => match unwrap_expr(&ne.callee) {
            Expression::Identifier(id) => {
                if ctx.is_unshadowed_global(id, "Set") {
                    Some(CollectionKind::BuiltInSet)
                } else if let Some(sym) = ctx.resolve_ident_symbol(id)
                    && param_syms.contains(&sym)
                {
                    Some(CollectionKind::Parameterized { detail: format!("new {}() from parameter", id.name) })
                } else {
                    Some(CollectionKind::Custom { detail: format!("new {}()", id.name) })
                }
            }
            _ => Some(CollectionKind::Parameterized { detail: format!("dynamic constructor {}", ctx.excerpt(ne.span)) }),
        },
        Expression::Identifier(id) => {
            if let Some(sym) = ctx.resolve_ident_symbol(id)
                && let Some((kind, _)) = locals.get(&sym)
            {
                return Some(kind.clone());
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Pass 3: Extract Evaluators from Classes and Functions
// ---------------------------------------------------------------------------

fn extract_evaluators_from_stmts<'a>(ctx: &FileContext<'a>, stmts: &'a [Statement<'a>], out: &mut Vec<SameValueEvaluatorIr>) {
    for stmt in stmts {
        match stmt {
            Statement::ClassDeclaration(cls) => extract_from_class(ctx, cls, out),
            Statement::FunctionDeclaration(func) => {
                let name = func.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |i| i.name.to_string());
                if let Some(body) = &func.body
                    && let Some(ev) = extract_evaluator_from_body(ctx, &name, None, &func.params, &body.statements, func.span)
                {
                    out.push(ev);
                }
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    let Some(init) = &d.init else { continue };
                    let name = match &d.id {
                        BindingPattern::BindingIdentifier(bi) => bi.name.to_string(),
                        _ => "<anonymous>".to_string(),
                    };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            if let ArrowFunctionBody::FunctionBody(fb) = &arrow.body
                                && let Some(ev) = extract_evaluator_from_body(ctx, &name, None, &arrow.params, &fb.statements, arrow.span)
                            {
                                out.push(ev);
                            }
                        }
                        Expression::FunctionExpression(func) => {
                            if let Some(body) = &func.body
                                && let Some(ev) = extract_evaluator_from_body(ctx, &name, None, &func.params, &body.statements, func.span)
                            {
                                out.push(ev);
                            }
                        }
                        Expression::ClassExpression(cls) => extract_from_class(ctx, cls, out),
                        _ => {}
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::ClassDeclaration(cls) => extract_from_class(ctx, cls, out),
                Declaration::FunctionDeclaration(func) => {
                    let name = func.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |i| i.name.to_string());
                    if let Some(body) = &func.body
                        && let Some(ev) = extract_evaluator_from_body(ctx, &name, None, &func.params, &body.statements, func.span)
                    {
                        out.push(ev);
                    }
                }
                Declaration::VariableDeclaration(decl) => {
                    for d in &decl.declarations {
                        let Some(init) = &d.init else { continue };
                        let name = match &d.id {
                            BindingPattern::BindingIdentifier(bi) => bi.name.to_string(),
                            _ => "<anonymous>".to_string(),
                        };
                        match unwrap_expr(init) {
                            Expression::ArrowFunctionExpression(arrow) => {
                                if let ArrowFunctionBody::FunctionBody(fb) = &arrow.body
                                    && let Some(ev) =
                                        extract_evaluator_from_body(ctx, &name, None, &arrow.params, &fb.statements, arrow.span)
                                {
                                    out.push(ev);
                                }
                            }
                            Expression::FunctionExpression(func) => {
                                if let Some(body) = &func.body
                                    && let Some(ev) =
                                        extract_evaluator_from_body(ctx, &name, None, &func.params, &body.statements, func.span)
                                {
                                    out.push(ev);
                                }
                            }
                            Expression::ClassExpression(cls) => extract_from_class(ctx, cls, out),
                            _ => {}
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => extract_from_class(ctx, cls, out),
                ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                    let name = func.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    if let Some(body) = &func.body
                        && let Some(ev) = extract_evaluator_from_body(ctx, &name, None, &func.params, &body.statements, func.span)
                    {
                        out.push(ev);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn extract_from_class<'a>(ctx: &FileContext<'a>, cls: &'a oxc_ast::ast::Class<'a>, out: &mut Vec<SameValueEvaluatorIr>) {
    let class_name = cls.id.as_ref().map_or_else(|| "<class>".to_string(), |i| i.name.to_string());
    let class_sym = cls.id.as_ref().and_then(|i| i.symbol_id.get());

    // Collect class property initializers like `values = new Set()`.
    let mut field_collections = BTreeMap::<String, (CollectionKind, Span)>::new();
    for el in &cls.body.body {
        if let ClassElement::PropertyDefinition(prop) = el
            && let Some(prop_name) = property_key_name(&prop.key)
            && let Some(val) = &prop.value
            && let Some(kind) = classify_collection_expr(ctx, val, &BTreeMap::new(), &BTreeSet::new())
        {
            field_collections.insert(prop_name, (kind, val.span()));
        }
    }

    for el in &cls.body.body {
        let ClassElement::MethodDefinition(m) = el else { continue };
        let Some(body) = &m.value.body else { continue };
        let method_name = property_key_name(&m.key).unwrap_or_else(|| "constructor".to_string());
        let label = if method_name == "constructor" { class_name.clone() } else { format!("{class_name}.{method_name}") };
        if let Some(ev) = extract_evaluator_from_body_with_fields(
            ctx,
            &label,
            if method_name == "constructor" { class_sym } else { None },
            &field_collections,
            &m.value.params,
            &body.statements,
            m.span,
        ) {
            out.push(ev);
        }
    }
}

fn extract_evaluator_from_body<'a>(
    ctx: &FileContext<'a>,
    name: &str,
    class_sym: Option<SymbolId>,
    params: &FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    fn_span: Span,
) -> Option<SameValueEvaluatorIr> {
    extract_evaluator_from_body_with_fields(ctx, name, class_sym, &BTreeMap::new(), params, stmts, fn_span)
}

fn extract_evaluator_from_body_with_fields<'a>(
    ctx: &FileContext<'a>,
    name: &str,
    class_sym: Option<SymbolId>,
    field_collections: &BTreeMap<String, (CollectionKind, Span)>,
    params: &FormalParameters<'a>,
    stmts: &'a [Statement<'a>],
    _fn_span: Span,
) -> Option<SameValueEvaluatorIr> {
    // Locate the AST expression switch (`switch (expr.type)` / `switch (expr.kind)`).
    let (switch_idx, switch_stmt, expr_sym) = find_ast_expression_switch(ctx, stmts)?;

    // Build parameter map: param SymbolId -> (param index, optional default CollectionKind).
    let mut param_indices = BTreeMap::<SymbolId, usize>::new();
    let mut param_syms = BTreeSet::<SymbolId>::new();
    let mut local_collections = BTreeMap::<SymbolId, (CollectionKind, Span)>::new();
    for (idx, p) in params.items.iter().enumerate() {
        if let Some(bi) = p.pattern.get_binding_identifier()
            && let Some(sym) = bi.symbol_id.get()
        {
            param_indices.insert(sym, idx);
            param_syms.insert(sym);
            if let Some(init) = &p.initializer
                && let Some(kind) = classify_collection_expr(ctx, init, &BTreeMap::new(), &param_syms)
            {
                local_collections.insert(sym, (kind, init.span()));
            } else if let Some(cs) = class_sym
                && let Some((kind, sp)) = ctx.class_arg_collections.get(&(cs, idx))
            {
                local_collections.insert(sym, (kind.clone(), *sp));
            }
        } else if let BindingPattern::AssignmentPattern(ap) = &p.pattern
            && let BindingPattern::BindingIdentifier(bi) = &ap.left
            && let Some(sym) = bi.symbol_id.get()
        {
            param_indices.insert(sym, idx);
            param_syms.insert(sym);
            if let Some(kind) = classify_collection_expr(ctx, &ap.right, &BTreeMap::new(), &param_syms) {
                local_collections.insert(sym, (kind, ap.right.span()));
            } else if let Some(cs) = class_sym
                && let Some((kind, sp)) = ctx.class_arg_collections.get(&(cs, idx))
            {
                local_collections.insert(sym, (kind.clone(), *sp));
            }
        }
    }

    // Identify the Set target (`this.<field>` or local variable) and how its collection is constructed.
    let (set_target, collection_kind, collection_span) =
        identify_set_target(ctx, stmts, switch_stmt, field_collections, &param_indices, &param_syms, &mut local_collections)?;

    // Inspect each switch case for the 5 expression slots + MemberExpression + ConditionalExpression.
    let mut slots = [
        SlotExtractionIr::absent(ExprSlot::Literal),
        SlotExtractionIr::absent(ExprSlot::Unary),
        SlotExtractionIr::absent(ExprSlot::Binary),
        SlotExtractionIr::absent(ExprSlot::Logical),
        SlotExtractionIr::absent(ExprSlot::Call),
    ];
    let mut has_member_constant_slot = false;
    let mut member_constant_tag = TagPolicy::Untagged;
    let mut has_conditional_join = false;
    let mut conditional_merges_sets = false;
    let mut join_span: Option<Span> = None;
    let mut tagger_span: Option<Span> = None;
    let mut tagger_sentinels = BTreeSet::<SymbolId>::new();
    let mut unknown_reasons = Vec::<String>::new();

    if let CollectionKind::Parameterized { ref detail } = collection_kind {
        unknown_reasons.push(format!("parameterized collection: {detail}"));
    } else if let CollectionKind::Custom { ref detail } = collection_kind {
        unknown_reasons.push(format!("non-Set collection: {detail}"));
    }

    for case in &switch_stmt.cases {
        let Some(test) = &case.test else { continue };
        let Some(case_name) = string_literal_value(unwrap_expr(test)) else { continue };
        match case_name {
            "Literal" | "NumericLiteral" => {
                analyze_slot_case(
                    ctx,
                    ExprSlot::Literal,
                    &case.consequent,
                    &set_target,
                    expr_sym,
                    &mut slots[ExprSlot::Literal.index()],
                    &mut tagger_sentinels,
                    &mut tagger_span,
                    &mut unknown_reasons,
                );
            }
            "UnaryExpression" => {
                analyze_slot_case(
                    ctx,
                    ExprSlot::Unary,
                    &case.consequent,
                    &set_target,
                    expr_sym,
                    &mut slots[ExprSlot::Unary.index()],
                    &mut tagger_sentinels,
                    &mut tagger_span,
                    &mut unknown_reasons,
                );
            }
            "BinaryExpression" => {
                analyze_slot_case(
                    ctx,
                    ExprSlot::Binary,
                    &case.consequent,
                    &set_target,
                    expr_sym,
                    &mut slots[ExprSlot::Binary.index()],
                    &mut tagger_sentinels,
                    &mut tagger_span,
                    &mut unknown_reasons,
                );
            }
            "LogicalExpression" => {
                analyze_slot_case(
                    ctx,
                    ExprSlot::Logical,
                    &case.consequent,
                    &set_target,
                    expr_sym,
                    &mut slots[ExprSlot::Logical.index()],
                    &mut tagger_sentinels,
                    &mut tagger_span,
                    &mut unknown_reasons,
                );
            }
            "CallExpression" => {
                analyze_slot_case(
                    ctx,
                    ExprSlot::Call,
                    &case.consequent,
                    &set_target,
                    expr_sym,
                    &mut slots[ExprSlot::Call.index()],
                    &mut tagger_sentinels,
                    &mut tagger_span,
                    &mut unknown_reasons,
                );
            }
            "MemberExpression" => {
                if let Some((tag, sent, tsp)) = find_member_constant_add(ctx, &case.consequent, &set_target) {
                    has_member_constant_slot = true;
                    member_constant_tag = tag;
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        tagger_span = tsp;
                    }
                }
            }
            "ConditionalExpression" => {
                has_conditional_join = true;
                join_span = Some(case.span);
                if case_merges_two_sets(ctx, &case.consequent, &set_target) {
                    conditional_merges_sets = true;
                }
            }
            _ => {}
        }
    }

    // Must actually evaluate at least one numeric operator slot (Unary or Binary) into the Set,
    // otherwise this is not a numeric constant-folding evaluator (prevents FPs on AST walkers).
    let has_numeric_eval = slots[ExprSlot::Unary.index()].present || slots[ExprSlot::Binary.index()].present;
    if !has_numeric_eval {
        return None;
    }

    // Analyze singleton readback after the switch statement.
    let (readback, readback_span) = analyze_readback(ctx, &stmts[switch_idx + 1..], &set_target, &tagger_sentinels);

    // Require a constant-result readback contract or reachable sensitive observer.
    // Never flag ordinary Set collection without a constant-result / sensitive-observer contract.
    if !readback.has_constant_contract() && !ctx.has_file_sensitive_observer {
        return None;
    }

    let primary_span = readback_span.unwrap_or(switch_stmt.span);
    let primary_site = ctx.site(primary_span, format!("constant-value Set evaluator `{name}`"));

    Some(SameValueEvaluatorIr {
        path: ctx.path.to_string(),
        source_digest: ctx.digest.clone(),
        name: name.to_string(),
        site: primary_site,
        collection_site: collection_span.map(|sp| ctx.site(sp, "Set allocation / storage")),
        tagger_site: tagger_span.map(|sp| ctx.site(sp, "-0 sentinel tagger")),
        readback_site: readback_span.map(|sp| ctx.site(sp, "singleton readback / size check")),
        join_site: join_span.map(|sp| ctx.site(sp, "ConditionalExpression set union")),
        collection: collection_kind,
        slots,
        has_member_constant_slot,
        member_constant_tag,
        has_conditional_join,
        conditional_merges_sets,
        readback,
        has_sensitive_observer: ctx.has_file_sensitive_observer,
        unknown_reasons,
    })
}

fn find_ast_expression_switch<'a, 'b>(
    ctx: &FileContext<'a>,
    stmts: &'b [Statement<'a>],
) -> Option<(usize, &'b SwitchStatement<'a>, Option<SymbolId>)> {
    for (idx, stmt) in stmts.iter().enumerate() {
        let Statement::SwitchStatement(sw) = stmt else { continue };
        let expr_sym = match unwrap_expr(&sw.discriminant) {
            Expression::StaticMemberExpression(mem) if matches!(mem.property.name.as_str(), "type" | "kind") => {
                match unwrap_expr(&mem.object) {
                    Expression::Identifier(id) => ctx.resolve_ident_symbol(id),
                    _ => None,
                }
            }
            _ => continue,
        };
        let mut ast_cases = 0usize;
        for case in &sw.cases {
            if let Some(test) = &case.test
                && let Some(s) = string_literal_value(unwrap_expr(test))
                && matches!(
                    s,
                    "Literal"
                        | "NumericLiteral"
                        | "UnaryExpression"
                        | "BinaryExpression"
                        | "LogicalExpression"
                        | "ConditionalExpression"
                        | "CallExpression"
                        | "MemberExpression"
                )
            {
                ast_cases += 1;
            }
        }
        if ast_cases >= 2 {
            return Some((idx, sw, expr_sym));
        }
    }
    None
}

fn identify_set_target<'a>(
    ctx: &FileContext<'a>,
    stmts: &[Statement<'a>],
    switch_stmt: &SwitchStatement<'a>,
    field_collections: &BTreeMap<String, (CollectionKind, Span)>,
    param_indices: &BTreeMap<SymbolId, usize>,
    param_syms: &BTreeSet<SymbolId>,
    local_collections: &mut BTreeMap<SymbolId, (CollectionKind, Span)>,
) -> Option<(SetTarget, CollectionKind, Option<Span>)> {
    // 1. Scan statements before/around switch for `this.<field> = <expr>` or `const <v> = new ...()`.
    let mut this_field_init: BTreeMap<String, (CollectionKind, Span)> = field_collections.clone();

    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                        && let Some(sym) = bi.symbol_id.get()
                        && let Some(init) = &d.init
                        && let Some(kind) = classify_collection_expr(ctx, init, local_collections, param_syms)
                    {
                        local_collections.insert(sym, (kind, init.span()));
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && assign.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::StaticMemberExpression(mem) = &assign.left
                    && matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_))
                {
                    let field = mem.property.name.to_string();
                    if let Some(kind) = classify_collection_expr(ctx, &assign.right, local_collections, param_syms) {
                        this_field_init.insert(field, (kind, assign.right.span()));
                    } else if let Expression::Identifier(id) = unwrap_expr(&assign.right)
                        && let Some(sym) = ctx.resolve_ident_symbol(id)
                        && param_indices.contains_key(&sym)
                    {
                        this_field_init.insert(
                            field,
                            (CollectionKind::Parameterized { detail: format!("unverified parameter `{}`", id.name) }, assign.right.span()),
                        );
                    }
                }
            }
            _ => {}
        }
    }

    // 2. Find which receiver is actually targeted by `<target>.add(...)` inside the switch cases.
    let mut this_counts = BTreeMap::<String, usize>::new();
    let mut var_counts = BTreeMap::<SymbolId, usize>::new();
    for case in &switch_stmt.cases {
        count_add_targets_in_stmts(ctx, &case.consequent, &mut this_counts, &mut var_counts);
    }

    if let Some((field, _)) = this_counts.into_iter().max_by_key(|(_, c)| *c) {
        let (kind, span) = this_field_init
            .get(&field)
            .cloned()
            .map_or_else(|| (CollectionKind::Parameterized { detail: format!("unverified `this.{field}`") }, None), |(k, s)| (k, Some(s)));
        return Some((SetTarget::ThisField(field), kind, span));
    }
    if let Some((sym, _)) = var_counts.into_iter().max_by_key(|(_, c)| *c) {
        let (kind, span) = local_collections.get(&sym).cloned().map_or_else(
            || (CollectionKind::Parameterized { detail: "unverified set parameter".to_string() }, None),
            |(k, s)| (k, Some(s)),
        );
        return Some((SetTarget::LocalVar(sym), kind, span));
    }
    None
}

fn count_add_targets_in_stmts<'a>(
    ctx: &FileContext<'a>,
    stmts: &[Statement<'a>],
    this_counts: &mut BTreeMap<String, usize>,
    var_counts: &mut BTreeMap<SymbolId, usize>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => count_add_targets_in_stmts(ctx, &b.body, this_counts, var_counts),
            Statement::IfStatement(i) => {
                count_add_targets_in_stmts(ctx, std::slice::from_ref(&i.consequent), this_counts, var_counts);
                if let Some(alt) = &i.alternate {
                    count_add_targets_in_stmts(ctx, std::slice::from_ref(alt), this_counts, var_counts);
                }
            }
            Statement::SwitchStatement(sw) => {
                for c in &sw.cases {
                    count_add_targets_in_stmts(ctx, &c.consequent, this_counts, var_counts);
                }
            }
            Statement::ForOfStatement(f) => count_add_targets_in_stmts(ctx, std::slice::from_ref(&f.body), this_counts, var_counts),
            Statement::ForStatement(f) => count_add_targets_in_stmts(ctx, std::slice::from_ref(&f.body), this_counts, var_counts),
            Statement::TryStatement(t) => {
                count_add_targets_in_stmts(ctx, &t.block.body, this_counts, var_counts);
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                    && mem.property.name.as_str() == "add"
                    && call.arguments.len() == 1
                {
                    match unwrap_expr(&mem.object) {
                        Expression::StaticMemberExpression(inner)
                            if matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_)) =>
                        {
                            *this_counts.entry(inner.property.name.to_string()).or_default() += 1;
                        }
                        Expression::Identifier(id) => {
                            if let Some(sym) = ctx.resolve_ident_symbol(id) {
                                *var_counts.entry(sym).or_default() += 1;
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Per-Slot AST Case Analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct AddCallSite<'a> {
    arg: &'a Expression<'a>,
    span: Span,
    in_neg_zero_branch: bool,
    sentinel_sym_from_branch: Option<SymbolId>,
}

#[allow(clippy::too_many_arguments)]
fn analyze_slot_case<'a>(
    ctx: &FileContext<'a>,
    slot: ExprSlot,
    stmts: &'a [Statement<'a>],
    target: &SetTarget,
    expr_sym: Option<SymbolId>,
    out_slot: &mut SlotExtractionIr,
    tagger_sentinels: &mut BTreeSet<SymbolId>,
    tagger_span: &mut Option<Span>,
    unknown_reasons: &mut Vec<String>,
) {
    // Collect local variable initializers in this case block for simple 1-hop binding resolution.
    let mut local_inits = BTreeMap::<SymbolId, &Expression<'a>>::new();
    collect_local_inits(stmts, &mut local_inits);

    let mut add_calls = Vec::<AddCallSite<'a>>::new();
    collect_target_add_calls(ctx, stmts, target, &mut add_calls);

    // Check for soundness blockers inside this case (BigInt, symbolic user values, impure calls).
    check_case_blockers(ctx, slot, stmts, &local_inits, unknown_reasons);

    match slot {
        ExprSlot::Literal => {
            for call in &add_calls {
                let (tag, inner, sent, tsp) = peel_tag(ctx, call.arg, &local_inits, call.in_neg_zero_branch, call.sentinel_sym_from_branch);
                if is_literal_value_expr(ctx, inner, expr_sym) {
                    out_slot.present = true;
                    out_slot.tag = tag;
                    out_slot.site = Some(ctx.site(call.span, "Literal set insertion"));
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                    return;
                }
            }
        }
        ExprSlot::Unary => {
            // Pattern A: dispatch table `unary[expr.operator](arg.value)`
            for call in &add_calls {
                let (tag, inner, sent, tsp) = peel_tag(ctx, call.arg, &local_inits, call.in_neg_zero_branch, call.sentinel_sym_from_branch);
                if let Some((table_sym, ops_checked)) = match_op_table_call(ctx, inner, expr_sym, &["-"]) {
                    if let Some(reason) = ops_checked {
                        push_unique(unknown_reasons, reason);
                    }
                    out_slot.present = true;
                    out_slot.tag = tag;
                    out_slot.supported_ops = vec!["-".to_string()];
                    out_slot.site = Some(ctx.site(call.span, "UnaryExpression set insertion"));
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                    let _ = table_sym;
                    return;
                }
                // Pattern B: direct inline unary `-x` added inside `case '-':` or `if (expr.operator === '-')`
                if is_inline_unary_neg_expr(inner, &local_inits) {
                    out_slot.present = true;
                    out_slot.tag = tag;
                    out_slot.supported_ops = vec!["-".to_string()];
                    out_slot.site = Some(ctx.site(call.span, "UnaryExpression set insertion"));
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                    return;
                }
            }
        }
        ExprSlot::Binary => {
            let mut found_ops = BTreeSet::<String>::new();
            let mut combined_tag: Option<TagPolicy> = None;
            let mut first_span: Option<Span> = None;
            for call in &add_calls {
                let (tag, inner, sent, tsp) = peel_tag(ctx, call.arg, &local_inits, call.in_neg_zero_branch, call.sentinel_sym_from_branch);
                if let Some((_, ops_checked)) = match_op_table_call(ctx, inner, expr_sym, &["*", "/", "%"]) {
                    if let Some(reason) = ops_checked {
                        push_unique(unknown_reasons, reason);
                    }
                    for op in ["*", "/", "%"] {
                        found_ops.insert(op.to_string());
                    }
                    combined_tag = Some(tag);
                    first_span = Some(call.span);
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                    break;
                }
                if let Some(op_str) = inline_binary_op_str(inner, &local_inits) {
                    found_ops.insert(op_str.to_string());
                    combined_tag = Some(merge_tag_policy(combined_tag, tag));
                    first_span.get_or_insert(call.span);
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                }
            }
            if !found_ops.is_empty() {
                out_slot.present = true;
                out_slot.tag = combined_tag.unwrap_or(TagPolicy::Untagged);
                out_slot.supported_ops = found_ops.into_iter().collect();
                out_slot.site = first_span.map(|sp| ctx.site(sp, "BinaryExpression set insertion"));
            }
        }
        ExprSlot::Logical => {
            let mut found_ops = BTreeSet::<String>::new();
            let mut combined_tag: Option<TagPolicy> = None;
            let mut first_span: Option<Span> = None;
            for call in &add_calls {
                let (tag, inner, sent, tsp) = peel_tag(ctx, call.arg, &local_inits, call.in_neg_zero_branch, call.sentinel_sym_from_branch);
                if let Some((_, ops_checked)) = match_op_table_call(ctx, inner, expr_sym, &["&&", "??"]) {
                    if let Some(reason) = ops_checked {
                        push_unique(unknown_reasons, reason);
                    }
                    for op in ["&&", "??"] {
                        found_ops.insert(op.to_string());
                    }
                    combined_tag = Some(tag);
                    first_span = Some(call.span);
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                    break;
                }
                if let Some(op_str) = inline_logical_op_str(inner, &local_inits) {
                    found_ops.insert(op_str.to_string());
                    combined_tag = Some(merge_tag_policy(combined_tag, tag));
                    first_span.get_or_insert(call.span);
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                }
            }
            if !found_ops.is_empty() {
                out_slot.present = true;
                out_slot.tag = combined_tag.unwrap_or(TagPolicy::Untagged);
                out_slot.supported_ops = found_ops.into_iter().collect();
                out_slot.site = first_span.map(|sp| ctx.site(sp, "LogicalExpression set insertion"));
            }
        }
        ExprSlot::Call => {
            // Check whether a global table in this file provides Math.trunc or impure entries.
            let any_global_has_trunc = ctx.global_tables.values().any(|g| g.has_math_trunc);
            for g in ctx.global_tables.values() {
                for imp in &g.impure_entries {
                    push_unique(unknown_reasons, format!("impure global function `{imp}` in executable CallExpression table"));
                }
                for bi in &g.bigint_entries {
                    push_unique(unknown_reasons, format!("BigInt function `{bi}` in executable CallExpression table"));
                }
            }
            for call in &add_calls {
                let (tag, inner, sent, tsp) = peel_tag(ctx, call.arg, &local_inits, call.in_neg_zero_branch, call.sentinel_sym_from_branch);
                if is_call_result_expr(ctx, inner, any_global_has_trunc, &local_inits) {
                    out_slot.present = true;
                    out_slot.tag = tag;
                    out_slot.supported_ops = vec!["Math.trunc".to_string()];
                    out_slot.site = Some(ctx.site(call.span, "CallExpression set insertion"));
                    if let Some(s) = sent {
                        tagger_sentinels.insert(s);
                    }
                    if tagger_span.is_none() {
                        *tagger_span = tsp;
                    }
                    return;
                }
            }
        }
    }
}

fn merge_tag_policy(existing: Option<TagPolicy>, next: TagPolicy) -> TagPolicy {
    match (existing, next) {
        (None, n) => n,
        (Some(TagPolicy::Untagged), _) | (_, TagPolicy::Untagged) => TagPolicy::Untagged,
        (Some(TagPolicy::BrokenEqZeroSymbol), _) | (_, TagPolicy::BrokenEqZeroSymbol) => TagPolicy::BrokenEqZeroSymbol,
        (Some(TagPolicy::Unmodeled(r)), _) => TagPolicy::Unmodeled(r),
        (_, TagPolicy::Unmodeled(r)) => TagPolicy::Unmodeled(r),
        (Some(TagPolicy::ExactNegZeroSymbol), TagPolicy::ExactNegZeroSymbol) => TagPolicy::ExactNegZeroSymbol,
    }
}

fn check_case_blockers<'a>(
    ctx: &FileContext<'a>,
    slot: ExprSlot,
    stmts: &[Statement<'a>],
    _local_inits: &BTreeMap<SymbolId, &Expression<'a>>,
    unknown_reasons: &mut Vec<String>,
) {
    for stmt in stmts {
        scan_stmt_for_blockers(ctx, slot, stmt, unknown_reasons);
    }
}

fn scan_stmt_for_blockers<'a>(ctx: &FileContext<'a>, slot: ExprSlot, stmt: &Statement<'a>, unknown_reasons: &mut Vec<String>) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_for_blockers(ctx, slot, s, unknown_reasons);
            }
        }
        Statement::IfStatement(i) => {
            scan_expr_for_blockers(ctx, slot, &i.test, unknown_reasons);
            scan_stmt_for_blockers(ctx, slot, &i.consequent, unknown_reasons);
            if let Some(alt) = &i.alternate {
                scan_stmt_for_blockers(ctx, slot, alt, unknown_reasons);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    scan_expr_for_blockers(ctx, slot, init, unknown_reasons);
                }
            }
        }
        Statement::ExpressionStatement(es) => scan_expr_for_blockers(ctx, slot, &es.expression, unknown_reasons),
        Statement::SwitchStatement(sw) => {
            for c in &sw.cases {
                for s in &c.consequent {
                    scan_stmt_for_blockers(ctx, slot, s, unknown_reasons);
                }
            }
        }
        _ => {}
    }
}

fn scan_expr_for_blockers<'a>(ctx: &FileContext<'a>, slot: ExprSlot, expr: &Expression<'a>, unknown_reasons: &mut Vec<String>) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            let callee = unwrap_expr(&call.callee);
            if let Expression::Identifier(id) = callee {
                if ctx.is_unshadowed_global(id, "BigInt") {
                    push_unique(unknown_reasons, format!("BigInt conversion in {} case", slot.label()));
                } else if ctx.is_unshadowed_global(id, "eval") || ctx.is_unshadowed_global(id, "Function") {
                    push_unique(unknown_reasons, format!("impure `{}` call in {} case", id.name, slot.label()));
                } else if matches!(slot, ExprSlot::Unary | ExprSlot::Binary | ExprSlot::Logical)
                    && (ctx.is_unshadowed_global(id, "parseInt")
                        || ctx.is_unshadowed_global(id, "parseFloat")
                        || ctx.is_unshadowed_global(id, "String"))
                {
                    push_unique(unknown_reasons, format!("unmodeled `{}` coercion in {} case", id.name, slot.label()));
                }
            } else if is_impure_builtin_ref(ctx, callee) {
                push_unique(unknown_reasons, format!("impure method `{}` in {} case", ctx.excerpt(callee.span()), slot.label()));
            } else if matches!(callee, Expression::StaticMemberExpression(m) if m.property.name.as_str() == "valueOf" || m.property.name.as_str() == "toPrimitive")
            {
                push_unique(unknown_reasons, format!("unmodeled coercion `{}` in {} case", ctx.excerpt(callee.span()), slot.label()));
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_for_blockers(ctx, slot, e, unknown_reasons);
                }
            }
        }
        Expression::NewExpression(ne) => {
            // Boxed symbolic user value constructed inside numeric evaluation case.
            if matches!(slot, ExprSlot::Literal | ExprSlot::Unary | ExprSlot::Binary)
                && let Expression::Identifier(id) = unwrap_expr(&ne.callee)
                && !ctx.is_unshadowed_global(id, "Set")
                && !ctx.is_unshadowed_global(id, "Error")
                && !ctx.is_unshadowed_global(id, "TypeError")
                && !ctx.is_unshadowed_global(id, "RangeError")
            {
                push_unique(unknown_reasons, format!("symbolic boxed value `new {}()` in {} case", id.name, slot.label()));
            }
        }
        Expression::BinaryExpression(b) => {
            // Detect `typeof x === 'bigint'` inside arithmetic cases.
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && ((is_typeof_expr(&b.left) && string_literal_value(unwrap_expr(&b.right)) == Some("bigint"))
                    || (is_typeof_expr(&b.right) && string_literal_value(unwrap_expr(&b.left)) == Some("bigint")))
            {
                push_unique(unknown_reasons, format!("BigInt branch in {} case", slot.label()));
            }
            scan_expr_for_blockers(ctx, slot, &b.left, unknown_reasons);
            scan_expr_for_blockers(ctx, slot, &b.right, unknown_reasons);
        }
        Expression::BigIntLiteral(_) => {
            push_unique(unknown_reasons, format!("BigInt literal in {} case", slot.label()));
        }
        Expression::ConditionalExpression(c) => {
            scan_expr_for_blockers(ctx, slot, &c.test, unknown_reasons);
            scan_expr_for_blockers(ctx, slot, &c.consequent, unknown_reasons);
            scan_expr_for_blockers(ctx, slot, &c.alternate, unknown_reasons);
        }
        _ => {}
    }
}

fn collect_local_inits<'a>(stmts: &'a [Statement<'a>], map: &mut BTreeMap<SymbolId, &'a Expression<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let BindingPattern::BindingIdentifier(bi) = &d.id
                        && let Some(sym) = bi.symbol_id.get()
                        && let Some(init) = &d.init
                    {
                        map.insert(sym, unwrap_expr(init));
                    }
                }
            }
            Statement::BlockStatement(b) => collect_local_inits(b.body.as_slice(), map),
            Statement::IfStatement(i) => {
                collect_local_inits(std::slice::from_ref(&i.consequent), map);
                if let Some(alt) = &i.alternate {
                    collect_local_inits(std::slice::from_ref(alt), map);
                }
            }
            Statement::SwitchStatement(sw) => {
                for c in &sw.cases {
                    collect_local_inits(&c.consequent, map);
                }
            }
            _ => {}
        }
    }
}

fn collect_target_add_calls<'a>(ctx: &FileContext<'a>, stmts: &'a [Statement<'a>], target: &SetTarget, out: &mut Vec<AddCallSite<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => collect_target_add_calls(ctx, &b.body, target, out),
            Statement::IfStatement(i) => {
                // Recognize `if (Object.is(res, -0)) set.add(SENTINEL); else set.add(res);`
                if let Some((tested_expr, sent_sym, raw_arg, add_span)) = match_branching_neg_zero_add(ctx, i, target) {
                    let _ = tested_expr;
                    out.push(AddCallSite {
                        arg: raw_arg,
                        span: add_span,
                        in_neg_zero_branch: true,
                        sentinel_sym_from_branch: Some(sent_sym),
                    });
                    continue;
                }
                collect_target_add_calls(ctx, std::slice::from_ref(&i.consequent), target, out);
                if let Some(alt) = &i.alternate {
                    collect_target_add_calls(ctx, std::slice::from_ref(alt), target, out);
                }
            }
            Statement::SwitchStatement(sw) => {
                for c in &sw.cases {
                    collect_target_add_calls(ctx, &c.consequent, target, out);
                }
            }
            Statement::TryStatement(t) => {
                collect_target_add_calls(ctx, &t.block.body, target, out);
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Some(arg) = extract_target_add_arg(ctx, call, target)
                {
                    out.push(AddCallSite { arg, span: call.span, in_neg_zero_branch: false, sentinel_sym_from_branch: None });
                }
            }
            _ => {}
        }
    }
}

fn match_branching_neg_zero_add<'a>(
    ctx: &FileContext<'a>,
    if_stmt: &'a IfStatement<'a>,
    target: &SetTarget,
) -> Option<(&'a Expression<'a>, SymbolId, &'a Expression<'a>, Span)> {
    let alt = if_stmt.alternate.as_ref()?;
    let (then_arg, then_span) = single_target_add_in_stmt(ctx, &if_stmt.consequent, target)?;
    let (else_arg, _) = single_target_add_in_stmt(ctx, alt, target)?;
    let (negated, test) = unwrap_logical_not(unwrap_expr(&if_stmt.test));
    let (sent_arg, raw_arg) = if negated { (else_arg, then_arg) } else { (then_arg, else_arg) };
    let sent_sym = expr_sentinel_symbol(ctx, sent_arg)?;
    let tested = exact_neg_zero_test_subject(ctx, test)?;
    if exprs_same_ident(ctx, tested, raw_arg) {
        return Some((tested, sent_sym, raw_arg, then_span));
    }
    None
}

fn single_target_add_in_stmt<'a>(ctx: &FileContext<'a>, stmt: &'a Statement<'a>, target: &SetTarget) -> Option<(&'a Expression<'a>, Span)> {
    match stmt {
        Statement::BlockStatement(b) if b.body.len() == 1 => single_target_add_in_stmt(ctx, &b.body[0], target),
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                extract_target_add_arg(ctx, call, target).map(|arg| (arg, call.span))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_target_add_arg<'a>(ctx: &FileContext<'a>, call: &'a CallExpression<'a>, target: &SetTarget) -> Option<&'a Expression<'a>> {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
    if mem.property.name.as_str() != "add" || call.arguments.len() != 1 {
        return None;
    }
    if !expr_matches_set_target(ctx, &mem.object, target) {
        return None;
    }
    call.arguments[0].as_expression().map(unwrap_expr)
}

fn expr_matches_set_target<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, target: &SetTarget) -> bool {
    match (unwrap_expr(expr), target) {
        (Expression::StaticMemberExpression(inner), SetTarget::ThisField(field)) => {
            matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_)) && inner.property.name.as_str() == field
        }
        (Expression::Identifier(id), SetTarget::LocalVar(sym)) => ctx.resolve_ident_symbol(id) == Some(*sym),
        _ => false,
    }
}

/// Peels an outer tagger call (`normalize(inner)`) or inline conditional (`Object.is(inner, -0) ? S : inner`),
/// returning `(TagPolicy, unwrapped_inner_expr, sentinel_symbol, tagger_span)`.
fn peel_tag<'a>(
    ctx: &FileContext<'a>,
    arg: &'a Expression<'a>,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
    in_neg_zero_branch: bool,
    sentinel_sym_from_branch: Option<SymbolId>,
) -> (TagPolicy, &'a Expression<'a>, Option<SymbolId>, Option<Span>) {
    let arg = unwrap_expr(arg);
    if in_neg_zero_branch {
        let resolved = resolve_local_one_hop(ctx, arg, local_inits);
        return (TagPolicy::ExactNegZeroSymbol, resolved, sentinel_sym_from_branch, None);
    }

    // Check resolved tagger call: `tagFn(inner)`
    if let Expression::CallExpression(call) = arg
        && call.arguments.len() == 1
        && let Expression::Identifier(id) = unwrap_expr(&call.callee)
        && let Some(sym) = ctx.resolve_ident_symbol(id)
        && let Some(tagger) = ctx.taggers.get(&sym)
        && let Some(inner_arg) = call.arguments[0].as_expression()
    {
        let inner = resolve_local_one_hop(ctx, unwrap_expr(inner_arg), local_inits);
        return (tagger.policy.clone(), inner, tagger.sentinel_sym, Some(tagger.span));
    }

    // Check inline ternary: `Object.is(x, -0) ? SENTINEL : x` (either operand order, or negated)
    if let Expression::ConditionalExpression(cond) = arg
        && let Some((policy, inner, sent)) = peel_inline_conditional_tag(ctx, cond)
    {
        let inner = resolve_local_one_hop(ctx, inner, local_inits);
        return (policy, inner, Some(sent), Some(cond.span));
    }

    // Check 1-hop local variable initialized to a tagged expression: `const t = normalize(x); set.add(t);`
    if let Expression::Identifier(id) = arg
        && let Some(sym) = ctx.resolve_ident_symbol(id)
        && let Some(&init) = local_inits.get(&sym)
    {
        let (policy, inner, sent, tsp) = peel_tag(ctx, init, local_inits, false, None);
        if policy != TagPolicy::Untagged {
            return (policy, inner, sent, tsp);
        }
        return (TagPolicy::Untagged, init, None, None);
    }

    (TagPolicy::Untagged, arg, None, None)
}

fn peel_inline_conditional_tag<'a>(
    ctx: &FileContext<'a>,
    cond: &'a ConditionalExpression<'a>,
) -> Option<(TagPolicy, &'a Expression<'a>, SymbolId)> {
    let (negated, test) = unwrap_logical_not(unwrap_expr(&cond.test));
    let (true_branch, false_branch) = if negated {
        (unwrap_expr(&cond.alternate), unwrap_expr(&cond.consequent))
    } else {
        (unwrap_expr(&cond.consequent), unwrap_expr(&cond.alternate))
    };
    let sent_sym = expr_sentinel_symbol(ctx, true_branch)?;
    if let Some(subj) = exact_neg_zero_test_subject(ctx, test)
        && exprs_same_ident(ctx, subj, false_branch)
    {
        return Some((TagPolicy::ExactNegZeroSymbol, false_branch, sent_sym));
    }
    if let Some(subj) = broken_eq_zero_test_subject(ctx, test)
        && exprs_same_ident(ctx, subj, false_branch)
    {
        return Some((TagPolicy::BrokenEqZeroSymbol, false_branch, sent_sym));
    }
    None
}

fn resolve_local_one_hop<'a>(
    ctx: &FileContext<'a>,
    expr: &'a Expression<'a>,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
) -> &'a Expression<'a> {
    if let Expression::Identifier(id) = unwrap_expr(expr)
        && let Some(sym) = ctx.resolve_ident_symbol(id)
        && let Some(&init) = local_inits.get(&sym)
    {
        return init;
    }
    unwrap_expr(expr)
}

fn is_literal_value_expr<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, expr_sym: Option<SymbolId>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(mem) => {
            mem.property.name.as_str() == "value"
                && (expr_sym.is_none()
                    || matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if ctx.resolve_ident_symbol(id) == expr_sym))
        }
        _ => false,
    }
}

fn match_op_table_call<'a>(
    ctx: &FileContext<'a>,
    expr: &Expression<'a>,
    expr_sym: Option<SymbolId>,
    required_ops: &[&str],
) -> Option<(SymbolId, Option<String>)> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::ComputedMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
    let Expression::Identifier(table_id) = unwrap_expr(&mem.object) else { return None };
    let table_sym = ctx.resolve_ident_symbol(table_id)?;
    let table = ctx.op_tables.get(&table_sym)?;

    // Verify computed index reads `<expr>.operator`.
    let Expression::StaticMemberExpression(op_mem) = unwrap_expr(&mem.expression) else { return None };
    if op_mem.property.name.as_str() != "operator" {
        return None;
    }
    if let Some(es) = expr_sym
        && let Expression::Identifier(id) = unwrap_expr(&op_mem.object)
        && ctx.resolve_ident_symbol(id) != Some(es)
    {
        return None;
    }

    let mut blocker: Option<String> = None;
    for &op in required_ops {
        match table.ops.get(op) {
            Some(OpBehavior::Exact) => {}
            Some(OpBehavior::Unmodeled(reason)) => {
                blocker = Some(reason.clone());
            }
            None => return None,
        }
    }
    Some((table_sym, blocker))
}

fn is_inline_unary_neg_expr<'a>(expr: &Expression<'a>, local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>) -> bool {
    let _ = local_inits;
    matches!(unwrap_expr(expr), Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation)
}

fn inline_binary_op_str<'a>(expr: &Expression<'a>, _local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>) -> Option<&'static str> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::Multiplication => Some("*"),
            BinaryOperator::Division => Some("/"),
            BinaryOperator::Remainder => Some("%"),
            _ => None,
        },
        _ => None,
    }
}

fn inline_logical_op_str<'a>(expr: &Expression<'a>, _local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>) -> Option<&'static str> {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => match l.operator {
            LogicalOperator::And => Some("&&"),
            LogicalOperator::Coalesce => Some("??"),
            _ => None,
        },
        _ => None,
    }
}

fn is_call_result_expr<'a>(
    ctx: &FileContext<'a>,
    expr: &Expression<'a>,
    any_global_has_trunc: bool,
    _local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    // Direct `Math.trunc(...)` call inside CallExpression case
    if is_math_member(ctx, unwrap_expr(&call.callee), "trunc") {
        return true;
    }
    // Dispatch call `fn(...args.map(...))` or `fn.apply(null, ...)` backed by a globals table containing `Math.trunc`.
    if any_global_has_trunc {
        let has_spread_or_apply = call.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_)))
            || matches!(unwrap_expr(&call.callee), Expression::StaticMemberExpression(m) if m.property.name.as_str() == "apply");
        if has_spread_or_apply {
            return true;
        }
    }
    false
}

fn find_member_constant_add<'a>(
    ctx: &FileContext<'a>,
    stmts: &'a [Statement<'a>],
    target: &SetTarget,
) -> Option<(TagPolicy, Option<SymbolId>, Option<Span>)> {
    let mut local_inits = BTreeMap::new();
    collect_local_inits(stmts, &mut local_inits);
    let mut add_calls = Vec::new();
    collect_target_add_calls(ctx, stmts, target, &mut add_calls);
    for call in &add_calls {
        let (tag, inner, sent, tsp) = peel_tag(ctx, call.arg, &local_inits, call.in_neg_zero_branch, call.sentinel_sym_from_branch);
        if matches!(unwrap_expr(inner), Expression::ComputedMemberExpression(_)) {
            return Some((tag, sent, tsp));
        }
    }
    None
}

fn case_merges_two_sets<'a>(ctx: &FileContext<'a>, stmts: &'a [Statement<'a>], target: &SetTarget) -> bool {
    let mut loop_adds = 0usize;
    count_for_of_target_adds(ctx, stmts, target, &mut loop_adds);
    loop_adds >= 2
}

fn count_for_of_target_adds<'a>(ctx: &FileContext<'a>, stmts: &'a [Statement<'a>], target: &SetTarget, count: &mut usize) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => count_for_of_target_adds(ctx, &b.body, target, count),
            Statement::IfStatement(i) => {
                count_for_of_target_adds(ctx, std::slice::from_ref(&i.consequent), target, count);
                if let Some(alt) = &i.alternate {
                    count_for_of_target_adds(ctx, std::slice::from_ref(alt), target, count);
                }
            }
            Statement::ForOfStatement(fo) => {
                let mut adds = Vec::new();
                collect_target_add_calls(ctx, std::slice::from_ref(&fo.body), target, &mut adds);
                if !adds.is_empty() {
                    *count += 1;
                }
            }
            Statement::ExpressionStatement(es) => {
                // Also support `consequent.values.forEach((v) => this.values.add(v))`
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                    && mem.property.name.as_str() == "forEach"
                    && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    let mut adds = Vec::new();
                    match unwrap_expr(arg) {
                        Expression::ArrowFunctionExpression(a) => match &a.body {
                            ArrowFunctionBody::FunctionBody(fb) => {
                                collect_target_add_calls(ctx, &fb.statements, target, &mut adds);
                            }
                            _ => {
                                if let Some(expr) = a.body.as_expression()
                                    && let Expression::CallExpression(inner_call) = unwrap_expr(expr)
                                    && let Some(add_arg) = extract_target_add_arg(ctx, inner_call, target)
                                {
                                    adds.push(AddCallSite {
                                        arg: add_arg,
                                        span: inner_call.span,
                                        in_neg_zero_branch: false,
                                        sentinel_sym_from_branch: None,
                                    });
                                }
                            }
                        },
                        Expression::FunctionExpression(f) => {
                            if let Some(fb) = &f.body {
                                collect_target_add_calls(ctx, &fb.statements, target, &mut adds);
                            }
                        }
                        _ => {}
                    }
                    if !adds.is_empty() {
                        *count += 1;
                    }
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Readback & Singleton Decision Analysis
// ---------------------------------------------------------------------------

fn analyze_readback<'a>(
    ctx: &FileContext<'a>,
    tail_stmts: &[Statement<'a>],
    target: &SetTarget,
    tagger_sentinels: &BTreeSet<SymbolId>,
) -> (ReadbackKind, Option<Span>) {
    let mut saw_loop_over_target = false;
    let mut loop_restores = false;
    let mut loop_restore_sentinel: Option<SymbolId> = None;
    let mut saw_size_gt_or_ne_one = false;
    let mut rejects_symbol_as_unknown = false;
    let mut readback_span: Option<Span> = None;

    for stmt in tail_stmts {
        match stmt {
            Statement::ForOfStatement(fo) if expr_matches_set_target(ctx, &fo.right, target) => {
                saw_loop_over_target = true;
                readback_span.get_or_insert(fo.span);
                let (restores, sent) = inspect_for_of_restore(ctx, fo);
                if restores {
                    loop_restores = true;
                    loop_restore_sentinel = sent;
                }
            }
            Statement::IfStatement(if_stmt) => {
                if expr_checks_target_size_gt_or_ne_one(ctx, &if_stmt.test, target) {
                    saw_size_gt_or_ne_one = true;
                    readback_span = Some(if_stmt.span);
                    if expr_checks_typeof_symbol(&if_stmt.test) {
                        rejects_symbol_as_unknown = true;
                    }
                } else if expr_checks_target_size_eq_one(ctx, &if_stmt.test, target) {
                    let (restores, sent) = inspect_direct_singleton_block(ctx, &if_stmt.consequent);
                    let matches = sent.is_some_and(|s| tagger_sentinels.contains(&s));
                    return (
                        ReadbackKind::DirectSingleton { restores_sentinel: restores, sentinel_matches_tagger: matches },
                        Some(if_stmt.span),
                    );
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::ConditionalExpression(cond) = unwrap_expr(arg)
                    && expr_checks_target_size_eq_one(ctx, &cond.test, target)
                {
                    let (restores, sent) = inspect_expr_restore(ctx, &cond.consequent);
                    let matches = sent.is_some_and(|s| tagger_sentinels.contains(&s));
                    return (
                        ReadbackKind::DirectSingleton { restores_sentinel: restores, sentinel_matches_tagger: matches },
                        Some(ret.span),
                    );
                }
            }
            _ => {}
        }
    }

    if saw_loop_over_target && saw_size_gt_or_ne_one {
        let matches = loop_restore_sentinel.is_some_and(|s| tagger_sentinels.contains(&s));
        return (
            ReadbackKind::LoopAndSizeCheck {
                restores_sentinel: loop_restores,
                sentinel_matches_tagger: matches,
                rejects_symbol_as_unknown,
            },
            readback_span,
        );
    }

    (ReadbackKind::None, None)
}

fn inspect_for_of_restore<'a>(ctx: &FileContext<'a>, fo: &ForOfStatement<'a>) -> (bool, Option<SymbolId>) {
    let loop_var_sym = match &fo.left {
        oxc_ast::ast::ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| match &d.id {
            BindingPattern::BindingIdentifier(bi) => bi.symbol_id.get(),
            _ => None,
        }),
        _ => None,
    };
    let stmts: &[Statement<'a>] = match &fo.body {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    for stmt in stmts {
        // Pattern 1: `if (value === NEGATIVE_ZERO) value = -0;` or `if (Object.is(value, NEGATIVE_ZERO)) value = -0;`
        if let Statement::IfStatement(i) = stmt
            && let Some(lv) = loop_var_sym
            && let Some(sent) = sentinel_eq_test_on_sym(ctx, unwrap_expr(&i.test), lv)
            && stmt_assigns_neg_zero(ctx, &i.consequent, lv)
        {
            return (true, Some(sent));
        }
        // Pattern 2: `this.value = value === NEGATIVE_ZERO ? -0 : value;` or `this.value = restore(value);`
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
            && assign.operator == AssignmentOperator::Assign
        {
            let (restores, sent) = inspect_expr_restore(ctx, &assign.right);
            if restores {
                return (true, sent);
            }
        }
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    let (restores, sent) = inspect_expr_restore(ctx, init);
                    if restores {
                        return (true, sent);
                    }
                }
            }
        }
    }
    (false, None)
}

fn inspect_direct_singleton_block<'a>(ctx: &FileContext<'a>, stmt: &Statement<'a>) -> (bool, Option<SymbolId>) {
    let stmts: &[Statement<'a>] = match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    for s in stmts {
        match s {
            Statement::IfStatement(i) => {
                if let Some(sent) = any_sentinel_eq_test(ctx, unwrap_expr(&i.test))
                    && stmt_returns_or_assigns_neg_zero(&i.consequent)
                {
                    return (true, Some(sent));
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    let (r, sent) = inspect_expr_restore(ctx, arg);
                    if r {
                        return (true, sent);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression) {
                    let (r, sent) = inspect_expr_restore(ctx, &a.right);
                    if r {
                        return (true, sent);
                    }
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        let (r, sent) = inspect_expr_restore(ctx, init);
                        if r {
                            return (true, sent);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    (false, None)
}

fn inspect_expr_restore<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> (bool, Option<SymbolId>) {
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(cond) => {
            let (negated, test) = unwrap_logical_not(unwrap_expr(&cond.test));
            let true_b = if negated { unwrap_expr(&cond.alternate) } else { unwrap_expr(&cond.consequent) };
            if is_neg_zero_literal(true_b)
                && let Some(sent) = any_sentinel_eq_test(ctx, test)
            {
                return (true, Some(sent));
            }
        }
        Expression::CallExpression(call) => {
            if call.arguments.len() == 1
                && let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && let Some(sym) = ctx.resolve_ident_symbol(id)
                && let Some(restorer) = ctx.restorers.get(&sym)
            {
                return (true, Some(restorer.sentinel_sym));
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    let (r, sent) = inspect_expr_restore(ctx, &p.value);
                    if r {
                        return (true, sent);
                    }
                }
            }
        }
        _ => {}
    }
    (false, None)
}

fn stmt_assigns_neg_zero<'a>(ctx: &FileContext<'a>, stmt: &Statement<'a>, var_sym: SymbolId) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_assigns_neg_zero(ctx, s, var_sym)),
        Statement::ExpressionStatement(es) => match unwrap_expr(&es.expression) {
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
                matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if ctx.resolve_ident_symbol(id) == Some(var_sym))
                    && is_neg_zero_literal(unwrap_expr(&a.right))
            }
            _ => false,
        },
        _ => false,
    }
}

fn stmt_returns_or_assigns_neg_zero<'a>(stmt: &Statement<'a>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(stmt_returns_or_assigns_neg_zero),
        Statement::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(|a| is_neg_zero_literal(unwrap_expr(a))),
        Statement::ExpressionStatement(es) => {
            matches!(
                unwrap_expr(&es.expression),
                Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && is_neg_zero_literal(unwrap_expr(&a.right))
            )
        }
        _ => false,
    }
}

fn expr_checks_target_size_gt_or_ne_one<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, target: &SetTarget) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => {
            expr_checks_target_size_gt_or_ne_one(ctx, &l.left, target) || expr_checks_target_size_gt_or_ne_one(ctx, &l.right, target)
        }
        Expression::BinaryExpression(b) => {
            let lhs_size = is_target_size(ctx, &b.left, target);
            let rhs_size = is_target_size(ctx, &b.right, target);
            (lhs_size
                && matches!(b.operator, BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                && is_numeric_literal(&b.right, 1.0))
                || (rhs_size
                    && matches!(b.operator, BinaryOperator::LessThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                    && is_numeric_literal(&b.left, 1.0))
        }
        _ => false,
    }
}

fn expr_checks_target_size_eq_one<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, target: &SetTarget) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => {
            expr_checks_target_size_eq_one(ctx, &l.left, target) || expr_checks_target_size_eq_one(ctx, &l.right, target)
        }
        Expression::BinaryExpression(b) => {
            matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && ((is_target_size(ctx, &b.left, target) && is_numeric_literal(&b.right, 1.0))
                    || (is_target_size(ctx, &b.right, target) && is_numeric_literal(&b.left, 1.0)))
        }
        _ => false,
    }
}

fn is_target_size<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, target: &SetTarget) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::StaticMemberExpression(mem) if mem.property.name.as_str() == "size" && expr_matches_set_target(ctx, &mem.object, target)
    )
}

fn expr_checks_typeof_symbol<'a>(expr: &Expression<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => expr_checks_typeof_symbol(&l.left) || expr_checks_typeof_symbol(&l.right),
        Expression::BinaryExpression(b) => {
            matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && ((is_typeof_expr(&b.left) && string_literal_value(unwrap_expr(&b.right)) == Some("symbol"))
                    || (is_typeof_expr(&b.right) && string_literal_value(unwrap_expr(&b.left)) == Some("symbol")))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Low-Level AST Predicates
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

fn unwrap_logical_not<'a>(expr: &'a Expression<'a>) -> (bool, &'a Expression<'a>) {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => (true, unwrap_expr(&u.argument)),
        other => (false, other),
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    key.static_name().and_then(|n| n.as_str().map(String::from))
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn is_numeric_literal(expr: &Expression<'_>, expected: f64) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if n.value == expected)
}

fn is_neg_zero_literal(expr: &Expression<'_>) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation && is_numeric_literal(&u.argument, 0.0)
    )
}

fn is_typeof_expr(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof)
}

fn expr_is_param<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, param_sym: Option<SymbolId>) -> bool {
    let Some(ps) = param_sym else { return false };
    matches!(unwrap_expr(expr), Expression::Identifier(id) if ctx.resolve_ident_symbol(id) == Some(ps))
}

fn exprs_same_ident<'a>(ctx: &FileContext<'a>, a: &Expression<'a>, b: &Expression<'a>) -> bool {
    match (unwrap_expr(a), unwrap_expr(b)) {
        (Expression::Identifier(ia), Expression::Identifier(ib)) => {
            if let (Some(sa), Some(sb)) = (ctx.resolve_ident_symbol(ia), ctx.resolve_ident_symbol(ib)) {
                sa == sb
            } else {
                ia.name == ib.name
            }
        }
        _ => false,
    }
}

fn expr_sentinel_symbol<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> Option<SymbolId> {
    let Expression::Identifier(id) = unwrap_expr(expr) else { return None };
    let sym = ctx.resolve_ident_symbol(id)?;
    ctx.symbol_sentinels.contains(&sym).then_some(sym)
}

fn is_exact_neg_zero_test_on_sym<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, sym: SymbolId) -> bool {
    exact_neg_zero_test_subject(ctx, expr).is_some_and(|subj| expr_is_param(ctx, subj, Some(sym)))
}

fn exact_neg_zero_test_subject<'a>(ctx: &FileContext<'a>, expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    match unwrap_expr(expr) {
        // `Object.is(x, -0)` OR `Object.is(-0, x)`
        Expression::CallExpression(call) if call.arguments.len() == 2 => {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            if mem.property.name.as_str() != "is" {
                return None;
            }
            let Expression::Identifier(obj_id) = unwrap_expr(&mem.object) else { return None };
            if !ctx.is_unshadowed_global(obj_id, "Object") {
                return None;
            }
            let a0 = call.arguments[0].as_expression().map(unwrap_expr)?;
            let a1 = call.arguments[1].as_expression().map(unwrap_expr)?;
            if is_neg_zero_literal(a1) {
                Some(a0)
            } else if is_neg_zero_literal(a0) {
                Some(a1)
            } else {
                None
            }
        }
        // `x === 0 && 1 / x < 0` or `x === 0 && 1 / x === -Infinity`
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            let zero_subj = eq_zero_subject(&l.left).or_else(|| eq_zero_subject(&l.right))?;
            let recip_subj = neg_recip_subject(ctx, &l.right).or_else(|| neg_recip_subject(ctx, &l.left))?;
            if exprs_same_ident(ctx, zero_subj, recip_subj) { Some(zero_subj) } else { None }
        }
        _ => None,
    }
}

fn eq_zero_subject<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return None;
    }
    if is_numeric_literal(&b.right, 0.0) || is_neg_zero_literal(&b.right) {
        Some(unwrap_expr(&b.left))
    } else if is_numeric_literal(&b.left, 0.0) || is_neg_zero_literal(&b.left) {
        Some(unwrap_expr(&b.right))
    } else {
        None
    }
}

fn neg_recip_subject<'a>(ctx: &FileContext<'a>, expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    match b.operator {
        BinaryOperator::LessThan => {
            if is_numeric_literal(&b.right, 0.0) {
                one_div_subject(&b.left)
            } else {
                None
            }
        }
        BinaryOperator::StrictEquality | BinaryOperator::Equality => {
            if is_neg_infinity(ctx, &b.right) {
                one_div_subject(&b.left)
            } else if is_neg_infinity(ctx, &b.left) {
                one_div_subject(&b.right)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn one_div_subject<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    if b.operator == BinaryOperator::Division && is_numeric_literal(&b.left, 1.0) { Some(unwrap_expr(&b.right)) } else { None }
}

fn is_neg_infinity<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::UnaryExpression(u)
            if u.operator == UnaryOperator::UnaryNegation
                && matches!(unwrap_expr(&u.argument), Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Infinity"))
    )
}

fn is_broken_eq_zero_test_on_sym<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, sym: SymbolId) -> bool {
    broken_eq_zero_test_subject(ctx, expr).is_some_and(|subj| expr_is_param(ctx, subj, Some(sym)))
}

fn broken_eq_zero_test_subject<'a>(_ctx: &FileContext<'a>, expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return None;
    }
    if is_neg_zero_literal(&b.right) {
        Some(unwrap_expr(&b.left))
    } else if is_neg_zero_literal(&b.left) {
        Some(unwrap_expr(&b.right))
    } else {
        None
    }
}

fn sentinel_eq_test_on_sym<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, var_sym: SymbolId) -> Option<SymbolId> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if expr_is_param(ctx, &b.left, Some(var_sym)) {
                expr_sentinel_symbol(ctx, &b.right)
            } else if expr_is_param(ctx, &b.right, Some(var_sym)) {
                expr_sentinel_symbol(ctx, &b.left)
            } else {
                None
            }
        }
        Expression::CallExpression(call) if call.arguments.len() == 2 => {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            if mem.property.name.as_str() != "is" {
                return None;
            }
            let Expression::Identifier(obj_id) = unwrap_expr(&mem.object) else { return None };
            if !ctx.is_unshadowed_global(obj_id, "Object") {
                return None;
            }
            let a0 = call.arguments[0].as_expression().map(unwrap_expr)?;
            let a1 = call.arguments[1].as_expression().map(unwrap_expr)?;
            if expr_is_param(ctx, a0, Some(var_sym)) {
                expr_sentinel_symbol(ctx, a1)
            } else if expr_is_param(ctx, a1, Some(var_sym)) {
                expr_sentinel_symbol(ctx, a0)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn any_sentinel_eq_test<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> Option<SymbolId> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            expr_sentinel_symbol(ctx, &b.left).or_else(|| expr_sentinel_symbol(ctx, &b.right))
        }
        Expression::CallExpression(call) if call.arguments.len() == 2 => {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            if mem.property.name.as_str() != "is" {
                return None;
            }
            let Expression::Identifier(obj_id) = unwrap_expr(&mem.object) else { return None };
            if !ctx.is_unshadowed_global(obj_id, "Object") {
                return None;
            }
            let a0 = call.arguments[0].as_expression().map(unwrap_expr)?;
            let a1 = call.arguments[1].as_expression().map(unwrap_expr)?;
            expr_sentinel_symbol(ctx, a0).or_else(|| expr_sentinel_symbol(ctx, a1))
        }
        _ => None,
    }
}

fn single_return_expr_body<'a>(body: &'a FunctionBody<'a>) -> Option<&'a Expression<'a>> {
    if body.statements.len() == 1
        && let Statement::ReturnStatement(ret) = &body.statements[0]
    {
        return ret.argument.as_ref();
    }
    None
}

fn single_return_expr_arrow<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<&'a Expression<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => single_return_expr_body(fb),
        _ => body.as_expression(),
    }
}

fn single_return_in_stmt<'a>(stmt: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
    match stmt {
        Statement::ReturnStatement(ret) => ret.argument.as_ref(),
        Statement::BlockStatement(b) if b.body.len() == 1 => single_return_in_stmt(&b.body[0]),
        _ => None,
    }
}

fn is_math_member<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>, prop: &str) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::StaticMemberExpression(mem)
            if mem.property.name.as_str() == prop
                && matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Math"))
    )
}

fn is_any_math_or_number_member<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::StaticMemberExpression(mem)
            if matches!(
                unwrap_expr(&mem.object),
                Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Math") || ctx.is_unshadowed_global(id, "Number")
            )
    )
}

fn is_impure_builtin_ref<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(mem) => {
            let prop = mem.property.name.as_str();
            match unwrap_expr(&mem.object) {
                Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Math") => prop == "random",
                Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Date") => prop == "now",
                Expression::Identifier(id) if ctx.is_unshadowed_global(id, "performance") => prop == "now",
                Expression::Identifier(id) if ctx.is_unshadowed_global(id, "Reflect") => prop == "apply" || prop == "construct",
                _ => false,
            }
        }
        _ => false,
    }
}

fn expr_uses_bigint<'a>(ctx: &FileContext<'a>, expr: &Expression<'a>) -> bool {
    match unwrap_expr(expr) {
        Expression::BigIntLiteral(_) => true,
        Expression::CallExpression(call) => {
            matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if ctx.is_unshadowed_global(id, "BigInt"))
                || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_uses_bigint(ctx, e)))
        }
        Expression::BinaryExpression(b) => expr_uses_bigint(ctx, &b.left) || expr_uses_bigint(ctx, &b.right),
        Expression::UnaryExpression(u) => expr_uses_bigint(ctx, &u.argument),
        _ => false,
    }
}

fn expr_has_sensitive_observer(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            (b.operator == BinaryOperator::Division && is_numeric_literal(&b.left, 1.0) && !is_numeric_literal(&b.right, 0.0))
                || expr_has_sensitive_observer(&b.left)
                || expr_has_sensitive_observer(&b.right)
        }
        Expression::CallExpression(call) => call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_has_sensitive_observer)),
        _ => false,
    }
}

fn push_unique(list: &mut Vec<String>, item: String) {
    if !list.contains(&item) {
        list.push(item);
    }
}
