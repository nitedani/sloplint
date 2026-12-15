//! Front-end Oxc AST + semantic extractor for `reused-equality-match`.
//!
//! Structurally extracts `Set` and `Map` equality comparators (public entry, identity check,
//! optional hash precheck, equal-size guard, outer loop over left entries, inner search over
//! right entries, recursive/resolved structural element/key-value comparison, and right-hand
//! consumption policy) into a parser-free IR (`EqualityMatchProgramIr`).
//!
//! Zero repository, file-path, or user-identifier names are hardcoded. All Oxc AST inspection
//! stays in `src/front/`; `src/study/equality_match.rs` consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, AssignmentTargetMaybeDefault,
    BinaryOperator, BindingPattern, CallExpression, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ForStatementInit,
    ForStatementLeft, FormalParameters, FunctionBody, IdentifierReference, LogicalOperator, ObjectPropertyKind, PropertyKey,
    SimpleAssignmentTarget, Statement, TSLiteral, TSType, TSTypeName, TSTypeParameterDeclaration, UnaryOperator, UpdateOperator,
    VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/equality_match.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EqualityMatchSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CollectionKind {
    Set,
    Map,
}

impl CollectionKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Set => "Set",
            Self::Map => "Map",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConsumptionPolicy {
    /// Re-iterates the right collection (or an unmutated snapshot) without removing or marking
    /// matched right entries, letting multiple left entries reuse the same right entry.
    RestartUnconsumed,
    /// Snapshots the right collection into an array, overwrites the matched index with the tail,
    /// and pops (or decrements the active length bound).
    SwapAndPop,
    /// Removes the exact matched index (`splice(i, 1)`), deletes the matched entry from a cloned
    /// `Set`/`Map`, or marks the matched index/entry in a local per-call visited tracker.
    SpliceMatched,
    /// Snapshots the right collection into an array and calls `pop()` on match without moving the
    /// tail element into the matched index.
    PopTailWithoutSwap,
}

impl ConsumptionPolicy {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RestartUnconsumed => "restart-unconsumed",
            Self::SwapAndPop => "swap-and-pop",
            Self::SpliceMatched => "splice-matched",
            Self::PopTailWithoutSwap => "pop-tail-without-swap",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionComparatorIr {
    pub kind: CollectionKind,
    pub fn_name: String,
    pub site: EqualityMatchSite,
    pub size_guard_site: Option<EqualityMatchSite>,
    pub outer_loop_site: EqualityMatchSite,
    pub inner_loop_site: EqualityMatchSite,
    pub match_call_site: EqualityMatchSite,
    pub mutation_site: Option<EqualityMatchSite>,
    pub policy: ConsumptionPolicy,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EqualityUnitIr {
    pub path: String,
    pub source_digest: String,
    pub entry_name: String,
    pub entry_site: EqualityMatchSite,
    pub identity_guard_site: Option<EqualityMatchSite>,
    pub hash_guard_site: Option<EqualityMatchSite>,
    pub comparators: Vec<CollectionComparatorIr>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EqualityMatchProgramIr {
    pub units: Vec<EqualityUnitIr>,
}

/// Extracts all structural `Set`/`Map` equality comparator units from `program` deterministically.
pub fn extract_program(program: &Program) -> EqualityMatchProgramIr {
    let mut units = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_equality_candidate(text) {
            continue;
        }
        units.extend(extract_file(file.path.as_str(), text));
    }
    units.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.entry_site.line.cmp(&b.entry_site.line))
            .then_with(|| a.entry_site.column.cmp(&b.entry_site.column))
            .then_with(|| a.entry_name.cmp(&b.entry_name))
    });
    EqualityMatchProgramIr { units }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_equality_candidate(text: &str) -> bool {
    text.contains(".size") && (text.contains("Set") || text.contains("Map"))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> EqualityMatchSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    EqualityMatchSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 200) }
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

fn is_global_ident(semantic: &Semantic<'_>, id: &IdentifierReference<'_>, name: &str) -> bool {
    id.name.as_str() == name && ref_symbol(semantic, id).is_none()
}

// ---------------------------------------------------------------------------
// Internal File & Callable Indexing
// ---------------------------------------------------------------------------

enum CallableBody<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

struct CallableDecl<'a> {
    sym: Option<SymbolId>,
    name: String,
    span: Span,
    type_params: Option<&'a TSTypeParameterDeclaration<'a>>,
    params: &'a FormalParameters<'a>,
    body: CallableBody<'a>,
}

struct ModuleCacheInfo {
    pre_seeded: bool,
}

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    digest: String,
    lines: LineIndex<'a>,
    semantic: Semantic<'a>,
    callables: Vec<CallableDecl<'a>>,
    by_sym: BTreeMap<SymbolId, usize>,
    type_predicates: BTreeMap<SymbolId, CollectionKind>,
    module_caches: BTreeMap<SymbolId, ModuleCacheInfo>,
    inconsistent_hash_syms: BTreeMap<SymbolId, String>,
}

impl<'a> FileCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> EqualityMatchSite {
        make_site(self.path, self.text, &self.lines, span, label)
    }

    fn ref_sym(&self, id: &IdentifierReference<'_>) -> Option<SymbolId> {
        ref_symbol(&self.semantic, id)
    }

    fn expr_sym(&self, expr: &Expression<'_>) -> Option<SymbolId> {
        expr_symbol(&self.semantic, expr)
    }

    fn is_global(&self, id: &IdentifierReference<'_>, name: &str) -> bool {
        is_global_ident(&self.semantic, id, name)
    }

    fn callable_by_sym(&self, sym: SymbolId) -> Option<&CallableDecl<'a>> {
        self.by_sym.get(&sym).map(|&idx| &self.callables[idx])
    }
}

fn extract_file(path: &str, text: &str) -> Vec<EqualityUnitIr> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let mut ctx = FileCtx {
        path,
        text,
        digest: digest_text(text),
        lines,
        semantic,
        callables: Vec::new(),
        by_sym: BTreeMap::new(),
        type_predicates: BTreeMap::new(),
        module_caches: BTreeMap::new(),
        inconsistent_hash_syms: BTreeMap::new(),
    };

    collect_module_decls(&parsed.program.body, &mut ctx);
    analyze_module_caches(&parsed.program.body, &mut ctx);
    classify_helpers(&mut ctx);

    let mut units = Vec::new();
    let mut consumed_helpers: BTreeSet<SymbolId> = BTreeSet::new();

    for idx in 0..ctx.callables.len() {
        if let Some((unit, used)) = analyze_unified_entry(&ctx, &ctx.callables[idx]) {
            consumed_helpers.extend(used);
            units.push(unit);
        }
    }

    for idx in 0..ctx.callables.len() {
        let decl = &ctx.callables[idx];
        if decl.sym.is_some_and(|s| consumed_helpers.contains(&s)) {
            continue;
        }
        if let Some(unit) = analyze_standalone_comparator(&ctx, decl) {
            units.push(unit);
        }
    }

    units
}

fn collect_module_decls<'a>(stmts: &'a [Statement<'a>], ctx: &mut FileCtx<'a>) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => register_function_decl(f, ctx),
            Statement::VariableDeclaration(v) => register_var_decl(v, ctx),
            Statement::ClassDeclaration(c) => {
                let cname = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("class");
                register_class_methods(cname, &c.body.body, ctx);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => register_function_decl(f, ctx),
                Declaration::VariableDeclaration(v) => register_var_decl(v, ctx),
                Declaration::ClassDeclaration(c) => {
                    let cname = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("class");
                    register_class_methods(cname, &c.body.body, ctx);
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => register_function_decl(f, ctx),
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    let cname = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("default");
                    register_class_methods(cname, &c.body.body, ctx);
                }
                kind => {
                    if let Some(expr) = kind.as_expression()
                        && let Some((params, type_params, body, span)) = unwrap_callable_expr(expr)
                    {
                        ctx.callables.push(CallableDecl { sym: None, name: "default".to_string(), span, type_params, params, body });
                    }
                }
            },
            _ => {}
        }
    }
}

fn register_function_decl<'a>(f: &'a oxc_ast::ast::Function<'a>, ctx: &mut FileCtx<'a>) {
    let Some(body) = f.body.as_deref() else { return };
    let sym = f.id.as_ref().and_then(|id| id.symbol_id.get());
    let name = f.id.as_ref().map(|id| id.name.as_str().to_string()).unwrap_or_else(|| "anonymous".to_string());
    let idx = ctx.callables.len();
    ctx.callables.push(CallableDecl {
        sym,
        name,
        span: f.span,
        type_params: f.type_parameters.as_deref(),
        params: &f.params,
        body: CallableBody::Block(body),
    });
    if let Some(s) = sym {
        ctx.by_sym.insert(s, idx);
    }
}

fn register_var_decl<'a>(v: &'a VariableDeclaration<'a>, ctx: &mut FileCtx<'a>) {
    for decl in &v.declarations {
        let Some(init) = decl.init.as_ref() else { continue };
        let Some((sym, name)) = binding_symbol(&decl.id) else { continue };
        if let Some((params, type_params, body, span)) = unwrap_callable_expr(init) {
            let idx = ctx.callables.len();
            ctx.callables.push(CallableDecl { sym: Some(sym), name, span, type_params, params, body });
            ctx.by_sym.insert(sym, idx);
        } else if let Expression::ObjectExpression(obj) = unwrap_expr(init) {
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                let Some(key_name) = property_key_name(&p.key) else { continue };
                if let Some((params, type_params, body, span)) = unwrap_callable_expr(&p.value) {
                    ctx.callables.push(CallableDecl { sym: None, name: format!("{name}.{key_name}"), span, type_params, params, body });
                }
            }
        }
    }
}

fn register_class_methods<'a>(cname: &str, elements: &'a [ClassElement<'a>], ctx: &mut FileCtx<'a>) {
    for el in elements {
        if let ClassElement::MethodDefinition(m) = el
            && let Some(body) = m.value.body.as_deref()
            && let Some(mname) = property_key_name(&m.key)
        {
            ctx.callables.push(CallableDecl {
                sym: None,
                name: format!("{cname}.{mname}"),
                span: m.span,
                type_params: m.value.type_parameters.as_deref(),
                params: &m.value.params,
                body: CallableBody::Block(body),
            });
        }
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => Some(s.value.as_str()?.to_string()),
        _ => None,
    }
}

/// Unwraps a callable expression, including common currying/dual wrappers (`dual(2, (a, b) => ...)`).
fn unwrap_callable_expr<'a>(
    expr: &'a Expression<'a>,
) -> Option<(&'a FormalParameters<'a>, Option<&'a TSTypeParameterDeclaration<'a>>, CallableBody<'a>, Span)> {
    let e = unwrap_expr(expr);
    match e {
        Expression::ArrowFunctionExpression(a) => {
            let body = match &a.body {
                ArrowFunctionBody::FunctionBody(b) => CallableBody::Block(b),
                other => CallableBody::Expr(other.as_expression()?),
            };
            Some((&a.params, a.type_parameters.as_deref(), body, a.span))
        }
        Expression::FunctionExpression(f) => {
            let body = f.body.as_deref()?;
            Some((&f.params, f.type_parameters.as_deref(), CallableBody::Block(body), f.span))
        }
        Expression::CallExpression(call) if !call.arguments.is_empty() && call.arguments.len() <= 3 => {
            let last = call.arguments.last()?.as_expression()?;
            let (params, tp, body, span) = unwrap_callable_expr(last)?;
            if params.items.len() >= 2 { Some((params, tp, body, span)) } else { None }
        }
        _ => None,
    }
}

/// Detects module-level `Map`/`WeakMap` caches and whether they are pre-seeded at module init.
fn analyze_module_caches<'a>(stmts: &'a [Statement<'a>], ctx: &mut FileCtx<'a>) {
    for stmt in stmts {
        let var_decl = match stmt {
            Statement::VariableDeclaration(v) => Some(v.as_ref()),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(v) => Some(v.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(v) = var_decl {
            for d in &v.declarations {
                let Some((sym, _)) = binding_symbol(&d.id) else { continue };
                let Some(init) = d.init.as_ref() else { continue };
                if let Expression::NewExpression(ne) = unwrap_expr(init)
                    && let Expression::Identifier(id) = unwrap_expr(&ne.callee)
                    && (ctx.is_global(id, "Map") || ctx.is_global(id, "WeakMap"))
                {
                    let pre_seeded = !ne.arguments.is_empty();
                    ctx.module_caches.insert(sym, ModuleCacheInfo { pre_seeded });
                }
            }
        }
    }

    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
            && let Some((obj, method)) = static_member_call(call)
            && method == "set"
            && let Some(sym) = ctx.expr_sym(obj)
            && let Some(info) = ctx.module_caches.get_mut(&sym)
        {
            info.pre_seeded = true;
        }
    }
}

/// Identifies helper type guards (`isSet`, `isMap`) and local inconsistent hash functions purely from AST.
fn classify_helpers<'a>(ctx: &mut FileCtx<'a>) {
    let mut predicates = BTreeMap::new();
    let mut bad_hashes = BTreeMap::new();

    for decl in &ctx.callables {
        let Some(sym) = decl.sym else { continue };
        if decl.params.items.len() == 1
            && let Some((p_sym, _)) = binding_symbol(&decl.params.items[0].pattern)
        {
            if let Some(kind) = detect_single_param_collection_predicate(ctx, p_sym, &decl.body) {
                predicates.insert(sym, kind);
            }
            if let Some(reason) = detect_inconsistent_hash_body(ctx, p_sym, &decl.body) {
                bad_hashes.insert(sym, reason);
            }
        }
    }

    ctx.type_predicates = predicates;
    ctx.inconsistent_hash_syms = bad_hashes;
}

fn detect_single_param_collection_predicate(ctx: &FileCtx<'_>, param: SymbolId, body: &CallableBody<'_>) -> Option<CollectionKind> {
    let expr = match body {
        CallableBody::Expr(e) => Some(*e),
        CallableBody::Block(b) => {
            if b.statements.len() == 1
                && let Statement::ReturnStatement(r) = &b.statements[0]
            {
                r.argument.as_ref()
            } else {
                None
            }
        }
    }?;
    match_collection_instanceof(ctx, expr, param)
}

/// Detects local hash functions that unconditionally use non-deterministic sources (`Math.random`,
/// `Date.now`, `performance.now`) or monotonic counters without any custom hash protocol dispatch.
fn detect_inconsistent_hash_body(ctx: &FileCtx<'_>, param: SymbolId, body: &CallableBody<'_>) -> Option<String> {
    let mut uses_random_or_time = false;
    let mut uses_counter_mutation = false;
    let mut has_custom_hash_protocol = false;

    let mut visit_expr = |e: &Expression<'_>| {
        walk_expr(e, &mut |sub| match sub {
            Expression::CallExpression(call) => {
                if let Some((obj, method)) = static_member_call(call)
                    && let Expression::Identifier(id) = unwrap_expr(obj)
                    && ((ctx.is_global(id, "Math") && method == "random")
                        || (ctx.is_global(id, "Date") && method == "now")
                        || (id.name.as_str() == "performance" && method == "now")
                        || (id.name.as_str() == "crypto" && method == "randomUUID"))
                {
                    uses_random_or_time = true;
                }
                if let Expression::ComputedMemberExpression(cm) = unwrap_expr(&call.callee)
                    && ctx.expr_sym(&cm.object) == Some(param)
                {
                    has_custom_hash_protocol = true;
                }
                if let Some((obj, _)) = static_member_call(call)
                    && ctx.expr_sym(obj) == Some(param)
                {
                    has_custom_hash_protocol = true;
                }
            }
            Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::In => {
                if ctx.expr_sym(&bin.right) == Some(param) {
                    has_custom_hash_protocol = true;
                }
            }
            Expression::UpdateExpression(u) => {
                if let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument
                    && let Some(s) = ctx.ref_sym(id)
                    && s != param
                {
                    uses_counter_mutation = true;
                }
            }
            Expression::AssignmentExpression(a) if a.operator != AssignmentOperator::Assign => {
                if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                    && let Some(s) = ctx.ref_sym(id)
                    && s != param
                {
                    uses_counter_mutation = true;
                }
            }
            _ => {}
        });
    };

    match body {
        CallableBody::Expr(e) => visit_expr(e),
        CallableBody::Block(b) => {
            for s in &b.statements {
                walk_stmt_exprs(s, &mut visit_expr);
            }
        }
    }

    if !has_custom_hash_protocol && uses_random_or_time {
        return Some("inconsistent hashing: hash guard uses non-deterministic randomness or wall-clock time".to_string());
    }
    if !has_custom_hash_protocol && uses_counter_mutation {
        return Some("inconsistent hashing: hash guard assigns monotonic per-object counter without custom hash protocol".to_string());
    }
    None
}

// ---------------------------------------------------------------------------
// Entry & Dispatch Analysis
// ---------------------------------------------------------------------------

struct EntryContext {
    callback_param_syms: BTreeSet<SymbolId>,
}

fn analyze_unified_entry<'a>(ctx: &FileCtx<'a>, decl: &CallableDecl<'a>) -> Option<(EqualityUnitIr, BTreeSet<SymbolId>)> {
    if decl.params.items.len() < 2 {
        return None;
    }
    let (param_a, _) = binding_symbol(&decl.params.items[0].pattern)?;
    let (param_b, _) = binding_symbol(&decl.params.items[1].pattern)?;
    let CallableBody::Block(block) = decl.body else { return None };

    let mut callback_param_syms = BTreeSet::new();
    let mut entry_unknowns = Vec::new();
    for p in decl.params.items.iter().skip(2) {
        if let Some((psym, _)) = binding_symbol(&p.pattern) {
            if is_cache_or_visited_param(ctx, p) {
                if !matches!(p.pattern, BindingPattern::AssignmentPattern(_)) {
                    entry_unknowns.push("pre-seeded cache or visited-pair parameter supplied by caller".to_string());
                }
            } else {
                callback_param_syms.insert(psym);
            }
        }
    }

    let entry_ctx = EntryContext { callback_param_syms };

    let identity_guard_site = find_identity_guard(ctx, &block.statements, param_a, param_b);
    let (hash_guard_site, hash_unknown) = find_hash_guard(ctx, &block.statements, param_a, param_b);
    if let Some(reason) = hash_unknown {
        entry_unknowns.push(reason);
    }
    if let Some(reason) = detect_entry_cache_or_cycle_blocker(ctx, &block.statements, param_a, param_b) {
        entry_unknowns.push(reason);
    }

    let mut comparators = Vec::new();
    let mut consumed_helpers = BTreeSet::new();

    collect_dispatched_comparators(
        ctx,
        &block.statements,
        param_a,
        param_b,
        &entry_ctx,
        &decl.name,
        None,
        &mut comparators,
        &mut consumed_helpers,
    );

    if comparators.is_empty() {
        return None;
    }

    comparators.sort_by_key(|c| (c.kind, c.site.line, c.site.column));
    dedup_reasons(&mut entry_unknowns);

    Some((
        EqualityUnitIr {
            path: ctx.path.to_string(),
            source_digest: ctx.digest.clone(),
            entry_name: decl.name.clone(),
            entry_site: ctx.site(decl.span, format!("structural equality entry `{}`", decl.name)),
            identity_guard_site,
            hash_guard_site,
            comparators,
            unknown_reasons: entry_unknowns,
        },
        consumed_helpers,
    ))
}

fn is_cache_or_visited_param(ctx: &FileCtx<'_>, p: &oxc_ast::ast::FormalParameter<'_>) -> bool {
    let Some(ann) = p.type_annotation.as_ref() else { return false };
    let TSType::TSTypeReference(tr) = &ann.type_annotation else { return false };
    let TSTypeName::IdentifierReference(id) = &tr.type_name else { return false };
    matches!(id.name.as_str(), "WeakMap" | "Map" | "WeakSet" | "Set") && ctx.ref_sym(id).is_none()
}

#[allow(clippy::too_many_arguments)]
fn collect_dispatched_comparators<'a>(
    ctx: &FileCtx<'a>,
    stmts: &'a [Statement<'a>],
    param_a: SymbolId,
    param_b: SymbolId,
    entry_ctx: &EntryContext,
    entry_name: &str,
    enclosing_size_guard: Option<EqualityMatchSite>,
    out: &mut Vec<CollectionComparatorIr>,
    consumed: &mut BTreeSet<SymbolId>,
) {
    let mut current_size_guard = enclosing_size_guard;

    for stmt in stmts {
        if current_size_guard.is_none()
            && let Some(sg) = match_early_return_size_guard(ctx, stmt, param_a, param_b)
        {
            current_size_guard = Some(sg);
        }

        match stmt {
            Statement::IfStatement(if_stmt) => {
                if let Some(kind) = match_pair_collection_guard(ctx, &if_stmt.test, param_a, param_b) {
                    let branch_sg = current_size_guard.clone().or_else(|| match_positive_size_guard(ctx, &if_stmt.test, param_a, param_b));
                    let branch_stmts = stmt_slice(&if_stmt.consequent);
                    extract_comparator_from_branch(
                        ctx,
                        branch_stmts,
                        param_a,
                        param_b,
                        kind,
                        entry_ctx,
                        entry_name,
                        if_stmt.span,
                        branch_sg,
                        out,
                        consumed,
                    );
                } else if let Some((kind, checked_param)) = match_single_collection_guard(ctx, &if_stmt.test, param_a, param_b) {
                    let other = if checked_param == param_a { param_b } else { param_a };
                    for inner in stmt_slice(&if_stmt.consequent) {
                        if let Statement::IfStatement(inner_if) = inner
                            && match_collection_instanceof(ctx, &inner_if.test, other) == Some(kind)
                        {
                            let branch_sg =
                                current_size_guard.clone().or_else(|| match_positive_size_guard(ctx, &inner_if.test, param_a, param_b));
                            let branch_stmts = stmt_slice(&inner_if.consequent);
                            extract_comparator_from_branch(
                                ctx,
                                branch_stmts,
                                param_a,
                                param_b,
                                kind,
                                entry_ctx,
                                entry_name,
                                inner_if.span,
                                branch_sg,
                                out,
                                consumed,
                            );
                        }
                    }
                } else {
                    let next_sg = current_size_guard.clone().or_else(|| match_positive_size_guard(ctx, &if_stmt.test, param_a, param_b));
                    collect_dispatched_comparators(
                        ctx,
                        stmt_slice(&if_stmt.consequent),
                        param_a,
                        param_b,
                        entry_ctx,
                        entry_name,
                        next_sg,
                        out,
                        consumed,
                    );
                }

                if let Some(alt) = if_stmt.alternate.as_ref() {
                    collect_dispatched_comparators(
                        ctx,
                        stmt_slice(alt),
                        param_a,
                        param_b,
                        entry_ctx,
                        entry_name,
                        current_size_guard.clone(),
                        out,
                        consumed,
                    );
                }
            }
            Statement::BlockStatement(b) => {
                collect_dispatched_comparators(
                    ctx,
                    &b.body,
                    param_a,
                    param_b,
                    entry_ctx,
                    entry_name,
                    current_size_guard.clone(),
                    out,
                    consumed,
                );
            }
            Statement::TryStatement(t) => {
                collect_dispatched_comparators(
                    ctx,
                    &t.block.body,
                    param_a,
                    param_b,
                    entry_ctx,
                    entry_name,
                    current_size_guard.clone(),
                    out,
                    consumed,
                );
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_comparator_from_branch<'a>(
    ctx: &FileCtx<'a>,
    stmts: &'a [Statement<'a>],
    param_a: SymbolId,
    param_b: SymbolId,
    kind: CollectionKind,
    entry_ctx: &EntryContext,
    entry_name: &str,
    branch_span: Span,
    enclosing_size_guard: Option<EqualityMatchSite>,
    out: &mut Vec<CollectionComparatorIr>,
    consumed: &mut BTreeSet<SymbolId>,
) {
    if let Some((helper_sym, arg_syms)) = find_delegated_helper_call(ctx, stmts, param_a, param_b)
        && let Some(helper_decl) = ctx.callable_by_sym(helper_sym)
        && helper_decl.params.items.len() >= 2
        && let (Some((ha, _)), Some((hb, _))) =
            (binding_symbol(&helper_decl.params.items[0].pattern), binding_symbol(&helper_decl.params.items[1].pattern))
    {
        let mut helper_cb_params = entry_ctx.callback_param_syms.clone();
        for (idx, p) in helper_decl.params.items.iter().enumerate().skip(2) {
            if let Some((psym, _)) = binding_symbol(&p.pattern) {
                if let Some(Some(passed_sym)) = arg_syms.get(idx) {
                    if entry_ctx.callback_param_syms.contains(passed_sym) {
                        helper_cb_params.insert(psym);
                    }
                } else if !matches!(p.pattern, BindingPattern::AssignmentPattern(_)) && !is_cache_or_visited_param(ctx, p) {
                    helper_cb_params.insert(psym);
                }
            }
        }
        let helper_entry_ctx = EntryContext { callback_param_syms: helper_cb_params };
        if let Some(comp) = analyze_comparator_body(
            ctx,
            &helper_decl.body,
            ha,
            hb,
            kind,
            &helper_decl.name,
            helper_decl.span,
            enclosing_size_guard.clone(),
            &helper_entry_ctx,
        ) {
            consumed.insert(helper_sym);
            out.push(comp);
            return;
        }
    }

    if let Some(comp) =
        analyze_comparator_stmts(ctx, stmts, param_a, param_b, kind, entry_name, branch_span, enclosing_size_guard, entry_ctx)
    {
        out.push(comp);
    }
}

fn find_delegated_helper_call(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    param_a: SymbolId,
    param_b: SymbolId,
) -> Option<(SymbolId, Vec<Option<SymbolId>>)> {
    for stmt in stmts {
        let expr = match stmt {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            Statement::ExpressionStatement(es) => Some(&es.expression),
            _ => None,
        };
        let Some(Expression::CallExpression(call)) = expr.map(unwrap_expr) else { continue };
        let Some(callee_sym) = ctx.expr_sym(&call.callee) else { continue };
        if call.arguments.len() < 2 {
            continue;
        }
        let a0 = call.arguments[0].as_expression().and_then(|e| ctx.expr_sym(e));
        let a1 = call.arguments[1].as_expression().and_then(|e| ctx.expr_sym(e));
        if (a0 == Some(param_a) && a1 == Some(param_b)) || (a0 == Some(param_b) && a1 == Some(param_a)) {
            let arg_syms = call.arguments.iter().map(|a| a.as_expression().and_then(|e| ctx.expr_sym(e))).collect();
            return Some((callee_sym, arg_syms));
        }
    }
    None
}

fn analyze_standalone_comparator<'a>(ctx: &FileCtx<'a>, decl: &CallableDecl<'a>) -> Option<EqualityUnitIr> {
    if decl.params.items.len() < 2 {
        return None;
    }
    let p0 = &decl.params.items[0];
    let p1 = &decl.params.items[1];
    let (param_a, _) = binding_symbol(&p0.pattern)?;
    let (param_b, _) = binding_symbol(&p1.pattern)?;

    let (kind_a, unique_a) = param_collection_type(p0, decl.type_params)?;
    let (kind_b, unique_b) = param_collection_type(p1, decl.type_params)?;
    if kind_a != kind_b || unique_a || unique_b {
        return None;
    }

    let mut callback_param_syms = BTreeSet::new();
    let mut entry_unknowns = Vec::new();
    for p in decl.params.items.iter().skip(2) {
        if let Some((psym, _)) = binding_symbol(&p.pattern) {
            if is_cache_or_visited_param(ctx, p) {
                if !matches!(p.pattern, BindingPattern::AssignmentPattern(_)) {
                    entry_unknowns.push("pre-seeded cache or visited-pair parameter supplied by caller".to_string());
                }
            } else {
                callback_param_syms.insert(psym);
            }
        }
    }

    let entry_ctx = EntryContext { callback_param_syms };

    let (identity_guard_site, hash_guard_site) = match decl.body {
        CallableBody::Block(block) => {
            let id_site = find_identity_guard(ctx, &block.statements, param_a, param_b);
            let (h_site, h_unknown) = find_hash_guard(ctx, &block.statements, param_a, param_b);
            if let Some(reason) = h_unknown {
                entry_unknowns.push(reason);
            }
            if let Some(reason) = detect_entry_cache_or_cycle_blocker(ctx, &block.statements, param_a, param_b) {
                entry_unknowns.push(reason);
            }
            (id_site, h_site)
        }
        CallableBody::Expr(_) => (None, None),
    };

    let comp = analyze_comparator_body(ctx, &decl.body, param_a, param_b, kind_a, &decl.name, decl.span, None, &entry_ctx)?;
    dedup_reasons(&mut entry_unknowns);

    Some(EqualityUnitIr {
        path: ctx.path.to_string(),
        source_digest: ctx.digest.clone(),
        entry_name: decl.name.clone(),
        entry_site: ctx.site(decl.span, format!("structural {} equality comparator `{}`", kind_a.label(), decl.name)),
        identity_guard_site,
        hash_guard_site,
        comparators: vec![comp],
        unknown_reasons: entry_unknowns,
    })
}

/// Returns `(CollectionKind, keys_proven_unique_by_primitive_type)`.
fn param_collection_type(
    param: &oxc_ast::ast::FormalParameter<'_>,
    type_params: Option<&TSTypeParameterDeclaration<'_>>,
) -> Option<(CollectionKind, bool)> {
    let ann = param.type_annotation.as_ref()?;
    let TSType::TSTypeReference(tr) = &ann.type_annotation else { return None };
    let TSTypeName::IdentifierReference(id) = &tr.type_name else { return None };
    let kind = match id.name.as_str() {
        "Set" | "ReadonlySet" => CollectionKind::Set,
        "Map" | "ReadonlyMap" => CollectionKind::Map,
        _ => return None,
    };
    let key_ty = tr.type_arguments.as_ref().and_then(|args| args.params.first());
    let proven_unique = key_ty.is_some_and(|ty| is_primitive_only_type(ty, type_params));
    Some((kind, proven_unique))
}

fn is_primitive_only_type(ty: &TSType<'_>, type_params: Option<&TSTypeParameterDeclaration<'_>>) -> bool {
    match ty {
        TSType::TSStringKeyword(_)
        | TSType::TSNumberKeyword(_)
        | TSType::TSBooleanKeyword(_)
        | TSType::TSBigIntKeyword(_)
        | TSType::TSSymbolKeyword(_)
        | TSType::TSNullKeyword(_)
        | TSType::TSUndefinedKeyword(_)
        | TSType::TSVoidKeyword(_)
        | TSType::TSNeverKeyword(_) => true,
        TSType::TSLiteralType(lit) => matches!(
            lit.literal,
            TSLiteral::StringLiteral(_)
                | TSLiteral::NumericLiteral(_)
                | TSLiteral::BooleanLiteral(_)
                | TSLiteral::BigIntLiteral(_)
                | TSLiteral::TemplateLiteral(_)
                | TSLiteral::UnaryExpression(_)
        ),
        TSType::TSUnionType(u) => !u.types.is_empty() && u.types.iter().all(|t| is_primitive_only_type(t, type_params)),
        TSType::TSParenthesizedType(p) => is_primitive_only_type(&p.type_annotation, type_params),
        TSType::TSTypeReference(tr) => {
            if let TSTypeName::IdentifierReference(id) = &tr.type_name
                && let Some(tps) = type_params
                && let Some(tp) = tps.params.iter().find(|p| p.name.name.as_str() == id.name.as_str())
                && let Some(constraint) = tp.constraint.as_ref()
            {
                return is_primitive_only_type(constraint, None);
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Guard & Blocker Detectors (Identity, Hash, Cache, Cycle, Collection Type)
// ---------------------------------------------------------------------------

fn find_identity_guard(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], a: SymbolId, b: SymbolId) -> Option<EqualityMatchSite> {
    for stmt in stmts {
        let Statement::IfStatement(if_stmt) = stmt else { continue };
        if is_identity_equality(ctx, &if_stmt.test, a, b) && returns_bool_literal(&if_stmt.consequent, true) {
            return Some(ctx.site(if_stmt.span, "identity fast-path guard"));
        }
    }
    None
}

fn is_identity_equality(ctx: &FileCtx<'_>, expr: &Expression<'_>, a: SymbolId, b: SymbolId) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            matches_pair_syms(ctx, &bin.left, &bin.right, a, b)
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = static_member_call(call)
                && method == "is"
                && let Expression::Identifier(id) = unwrap_expr(obj)
                && ctx.is_global(id, "Object")
                && call.arguments.len() == 2
                && let (Some(e0), Some(e1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            {
                return matches_pair_syms(ctx, e0, e1, a, b);
            }
            false
        }
        _ => false,
    }
}

fn find_hash_guard(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], a: SymbolId, b: SymbolId) -> (Option<EqualityMatchSite>, Option<String>) {
    let mut found_site = None;
    let mut found_unknown = None;
    for stmt in stmts {
        walk_if_conditions(stmt, &mut |test, span| {
            if found_site.is_some() {
                return;
            }
            if let Some((site, unknown)) = inspect_hash_comparison(ctx, test, span, a, b) {
                found_site = Some(site);
                found_unknown = unknown;
            }
        });
        if found_site.is_some() {
            break;
        }
    }
    (found_site, found_unknown)
}

fn inspect_hash_comparison(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    span: Span,
    a: SymbolId,
    b: SymbolId,
) -> Option<(EqualityMatchSite, Option<String>)> {
    let e = unwrap_expr(expr);
    match e {
        Expression::BinaryExpression(bin)
            if matches!(
                bin.operator,
                BinaryOperator::StrictInequality | BinaryOperator::Inequality | BinaryOperator::StrictEquality | BinaryOperator::Equality
            ) =>
        {
            let Expression::CallExpression(c1) = unwrap_expr(&bin.left) else { return None };
            let Expression::CallExpression(c2) = unwrap_expr(&bin.right) else { return None };
            if c1.arguments.len() != 1 || c2.arguments.len() != 1 {
                return None;
            }
            let (Some(arg1), Some(arg2)) = (c1.arguments[0].as_expression(), c2.arguments[0].as_expression()) else { return None };
            if !matches_pair_syms(ctx, arg1, arg2, a, b) {
                return None;
            }
            if is_type_tag_call(c1) || is_type_tag_call(c2) {
                return None;
            }
            let site = ctx.site(span, "hash precheck guard");
            let k1 = callee_key(ctx, &c1.callee);
            let k2 = callee_key(ctx, &c2.callee);
            if k1 != k2 {
                return Some((site, Some("inconsistent hashing: left and right use different hash functions".to_string())));
            }
            if let Some(sym) = ctx.expr_sym(&c1.callee)
                && let Some(reason) = ctx.inconsistent_hash_syms.get(&sym)
            {
                return Some((site, Some(reason.clone())));
            }
            if let Some((obj, method)) = static_member_call(c1)
                && let Expression::Identifier(id) = unwrap_expr(obj)
                && ((ctx.is_global(id, "Math") && method == "random") || (ctx.is_global(id, "Date") && method == "now"))
            {
                return Some((site, Some("inconsistent hashing: non-deterministic hash guard".to_string())));
            }
            Some((site, None))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => inspect_hash_comparison(ctx, &u.argument, span, a, b),
        Expression::LogicalExpression(l) => {
            inspect_hash_comparison(ctx, &l.left, span, a, b).or_else(|| inspect_hash_comparison(ctx, &l.right, span, a, b))
        }
        _ => None,
    }
}

fn is_type_tag_call(call: &CallExpression<'_>) -> bool {
    if let Some((_, method)) = static_member_call(call)
        && matches!(method, "isArray" | "isView" | "getPrototypeOf" | "keys" | "call" | "apply")
    {
        return true;
    }
    false
}

fn callee_key(ctx: &FileCtx<'_>, callee: &Expression<'_>) -> String {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => match ctx.ref_sym(id) {
            Some(sym) => format!("sym:{}", sym.index()),
            None => format!("glob:{}", id.name),
        },
        Expression::StaticMemberExpression(m) => format!("{}.{}", callee_key(ctx, &m.object), m.property.name),
        _ => format!("span:{}:{}", callee.span().start, callee.span().end),
    }
}

fn detect_entry_cache_or_cycle_blocker(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], a: SymbolId, b: SymbolId) -> Option<String> {
    let mut module_cache_read = false;
    let mut module_cache_preseeded = false;
    let mut module_cache_cleared = false;
    let mut cyclic_mutation = false;

    for stmt in stmts {
        walk_stmt_exprs(stmt, &mut |e| {
            walk_expr(e, &mut |sub| match sub {
                Expression::CallExpression(call) => {
                    if let Some((obj, method)) = static_member_call(call)
                        && let Some(sym) = ctx.expr_sym(obj)
                        && let Some(info) = ctx.module_caches.get(&sym)
                    {
                        if matches!(method, "get" | "has") {
                            module_cache_read = true;
                            if info.pre_seeded {
                                module_cache_preseeded = true;
                            }
                        } else if method == "clear" {
                            module_cache_cleared = true;
                        }
                    }
                }
                Expression::AssignmentExpression(assign) => {
                    if let AssignmentTarget::StaticMemberExpression(m) = &assign.left
                        && let Some(lhs_sym) = ctx.expr_sym(&m.object)
                        && (lhs_sym == a || lhs_sym == b)
                        && ctx.expr_sym(&assign.right) == Some(lhs_sym)
                    {
                        cyclic_mutation = true;
                    }
                }
                _ => {}
            });
        });
    }

    if module_cache_preseeded {
        return Some("pre-seeded module-level equality cache may short-circuit fresh comparisons".to_string());
    }
    if module_cache_read && !module_cache_cleared {
        return Some("persistent module-level equality cache across calls may be seeded by earlier comparisons".to_string());
    }
    if cyclic_mutation {
        return Some("cyclic input mutation inside comparator".to_string());
    }
    None
}

fn match_pair_collection_guard(ctx: &FileCtx<'_>, expr: &Expression<'_>, a: SymbolId, b: SymbolId) -> Option<CollectionKind> {
    let Expression::LogicalExpression(log) = unwrap_expr(expr) else { return None };
    if log.operator != LogicalOperator::And {
        return None;
    }
    let mut checks = Vec::new();
    collect_and_terms(&log.left, &mut checks);
    collect_and_terms(&log.right, &mut checks);
    let mut kind_a = None;
    let mut kind_b = None;
    for term in checks {
        if let Some(k) = match_collection_instanceof(ctx, term, a) {
            kind_a = Some(k);
        } else if let Some(k) = match_collection_instanceof(ctx, term, b) {
            kind_b = Some(k);
        }
    }
    match (kind_a, kind_b) {
        (Some(ka), Some(kb)) if ka == kb => Some(ka),
        _ => None,
    }
}

fn match_single_collection_guard(ctx: &FileCtx<'_>, expr: &Expression<'_>, a: SymbolId, b: SymbolId) -> Option<(CollectionKind, SymbolId)> {
    if let Some(k) = match_collection_instanceof(ctx, expr, a) {
        return Some((k, a));
    }
    if let Some(k) = match_collection_instanceof(ctx, expr, b) {
        return Some((k, b));
    }
    None
}

fn match_collection_instanceof(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId) -> Option<CollectionKind> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Instanceof => {
            if ctx.expr_sym(&bin.left) != Some(target) {
                return None;
            }
            let Expression::Identifier(rhs) = unwrap_expr(&bin.right) else { return None };
            if ctx.is_global(rhs, "Set") {
                Some(CollectionKind::Set)
            } else if ctx.is_global(rhs, "Map") {
                Some(CollectionKind::Map)
            } else {
                None
            }
        }
        Expression::CallExpression(call) if call.arguments.len() == 1 => {
            let arg = call.arguments[0].as_expression()?;
            if ctx.expr_sym(arg) != Some(target) {
                return None;
            }
            let callee_sym = ctx.expr_sym(&call.callee)?;
            ctx.type_predicates.get(&callee_sym).copied()
        }
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            let (call_side, str_side) = match (unwrap_expr(&bin.left), unwrap_expr(&bin.right)) {
                (Expression::CallExpression(c), Expression::StringLiteral(s)) => (c, s.value.as_str()),
                (Expression::StringLiteral(s), Expression::CallExpression(c)) => (c, s.value.as_str()),
                _ => return None,
            };
            if call_side.arguments.len() != 1 || ctx.expr_sym(call_side.arguments[0].as_expression()?) != Some(target) {
                return None;
            }
            match str_side {
                Some("[object Set]") => Some(CollectionKind::Set),
                Some("[object Map]") => Some(CollectionKind::Map),
                _ => None,
            }
        }
        _ => None,
    }
}

fn collect_and_terms<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    let e = unwrap_expr(expr);
    if let Expression::LogicalExpression(l) = e
        && l.operator == LogicalOperator::And
    {
        collect_and_terms(&l.left, out);
        collect_and_terms(&l.right, out);
    } else {
        out.push(e);
    }
}

// ---------------------------------------------------------------------------
// Core Set / Map Comparator Body Analyzer
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn analyze_comparator_body<'a>(
    ctx: &FileCtx<'a>,
    body: &CallableBody<'a>,
    param_a: SymbolId,
    param_b: SymbolId,
    kind: CollectionKind,
    fn_name: &str,
    fn_span: Span,
    enclosing_size_guard: Option<EqualityMatchSite>,
    entry_ctx: &EntryContext,
) -> Option<CollectionComparatorIr> {
    match body {
        CallableBody::Block(block) => {
            analyze_comparator_stmts(ctx, &block.statements, param_a, param_b, kind, fn_name, fn_span, enclosing_size_guard, entry_ctx)
        }
        CallableBody::Expr(expr) => {
            analyze_comparator_expr(ctx, expr, param_a, param_b, kind, fn_name, fn_span, enclosing_size_guard, entry_ctx)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_comparator_expr<'a>(
    ctx: &FileCtx<'a>,
    expr: &'a Expression<'a>,
    param_a: SymbolId,
    param_b: SymbolId,
    kind: CollectionKind,
    fn_name: &str,
    fn_span: Span,
    enclosing_size_guard: Option<EqualityMatchSite>,
    entry_ctx: &EntryContext,
) -> Option<CollectionComparatorIr> {
    let mut terms = Vec::new();
    collect_and_terms(expr, &mut terms);
    let mut size_guard = enclosing_size_guard;
    let mut every_expr = None;

    for term in terms {
        if size_guard.is_none()
            && let Some(sg) = match_positive_size_guard(ctx, term, param_a, param_b)
        {
            size_guard = Some(sg);
            continue;
        }
        if is_every_over_collection(ctx, term, param_a, &BTreeSet::new()) {
            every_expr = Some(term);
        }
    }

    let size_guard = size_guard?;
    let every_call = match unwrap_expr(every_expr?) {
        Expression::CallExpression(c) => c,
        _ => return None,
    };
    analyze_every_search(ctx, every_call, param_a, param_b, kind, fn_name, fn_span, size_guard, &BTreeMap::new(), entry_ctx)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RightSourceKind {
    DirectB,
    ArraySnapshot(SymbolId),
    ClonedCollection(SymbolId),
}

#[derive(Debug, Clone)]
struct SnapshotInfo {
    is_array: bool,
}

#[derive(Debug, Clone)]
struct UsedTracker {
    is_set: bool,
}

#[allow(clippy::too_many_arguments)]
fn analyze_comparator_stmts<'a>(
    ctx: &FileCtx<'a>,
    stmts: &'a [Statement<'a>],
    param_a: SymbolId,
    param_b: SymbolId,
    kind: CollectionKind,
    fn_name: &str,
    fn_span: Span,
    enclosing_size_guard: Option<EqualityMatchSite>,
    entry_ctx: &EntryContext,
) -> Option<CollectionComparatorIr> {
    let mut size_aliases_a: BTreeSet<SymbolId> = BTreeSet::new();
    let mut size_aliases_b: BTreeSet<SymbolId> = BTreeSet::new();
    let mut size_guard = enclosing_size_guard;
    let mut effective_stmts: &'a [Statement<'a>] = stmts;

    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                if let (Some((sym, _)), Some(init)) = (binding_symbol(&d.id), d.init.as_ref()) {
                    if is_size_access(ctx, init, param_a) {
                        size_aliases_a.insert(sym);
                    } else if is_size_access(ctx, init, param_b) {
                        size_aliases_b.insert(sym);
                    }
                }
            }
        }
        if size_guard.is_none()
            && let Some(sg) = match_early_return_size_guard_with_aliases(ctx, stmt, param_a, param_b, &size_aliases_a, &size_aliases_b)
        {
            size_guard = Some(sg);
        }
        if size_guard.is_none()
            && let Statement::IfStatement(if_stmt) = stmt
            && let Some(sg) = match_positive_size_guard_with_aliases(ctx, &if_stmt.test, param_a, param_b, &size_aliases_a, &size_aliases_b)
        {
            size_guard = Some(sg);
            effective_stmts = stmt_slice(&if_stmt.consequent);
            break;
        }
    }

    // Without an equal-size guard, skip (subset/containment query, not multiset equality).
    let size_guard_site = size_guard?;

    let mut left_snapshots: BTreeSet<SymbolId> = BTreeSet::new();
    let mut right_snapshots: BTreeMap<SymbolId, SnapshotInfo> = BTreeMap::new();
    let mut logical_len_syms: BTreeSet<SymbolId> = BTreeSet::new();
    let mut used_trackers: BTreeMap<SymbolId, UsedTracker> = BTreeMap::new();
    let mut left_iter_vars: BTreeSet<SymbolId> = BTreeSet::new();
    let mut unknown_reasons: Vec<String> = Vec::new();

    for stmt in effective_stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                let Some((sym, _)) = binding_symbol(&d.id) else { continue };
                let Some(init) = d.init.as_ref() else { continue };
                if is_collection_array_snapshot(ctx, init, param_a) {
                    left_snapshots.insert(sym);
                } else if is_collection_array_snapshot(ctx, init, param_b) {
                    right_snapshots.insert(sym, SnapshotInfo { is_array: true });
                } else if is_collection_clone(ctx, init, param_b, kind) {
                    right_snapshots.insert(sym, SnapshotInfo { is_array: false });
                } else if is_collection_iterator(ctx, init, param_a) {
                    left_iter_vars.insert(sym);
                } else if is_snapshot_length_expr(ctx, init, &right_snapshots, param_b) {
                    logical_len_syms.insert(sym);
                } else if let Some(is_set) = is_used_tracker_init(ctx, init) {
                    used_trackers.insert(sym, UsedTracker { is_set });
                }
            }
        }
    }

    if detects_input_collection_mutation(ctx, effective_stmts, param_a, param_b) {
        unknown_reasons.push("iterator mutation: comparator mutates caller input collection during traversal".to_string());
    }

    if let Some(reason) = detect_entry_cache_or_cycle_blocker(ctx, effective_stmts, param_a, param_b) {
        unknown_reasons.push(reason);
    }

    for stmt in effective_stmts {
        let maybe_expr = match stmt {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            Statement::ExpressionStatement(es) => Some(&es.expression),
            _ => None,
        };
        if let Some(e) = maybe_expr
            && is_every_over_collection(ctx, e, param_a, &left_snapshots)
            && let Expression::CallExpression(call) = unwrap_expr(e)
            && let Some(mut comp) = analyze_every_search(
                ctx,
                call,
                param_a,
                param_b,
                kind,
                fn_name,
                fn_span,
                size_guard_site.clone(),
                &right_snapshots,
                entry_ctx,
            )
        {
            comp.unknown_reasons.extend(unknown_reasons);
            dedup_reasons(&mut comp.unknown_reasons);
            return Some(comp);
        }
    }

    for stmt in effective_stmts {
        let (loop_stmt, outer_label) = match stmt {
            Statement::LabeledStatement(ls) => (&ls.body, Some(ls.label.name.as_str())),
            other => (other, None),
        };
        let Some(outer) = match_outer_loop(ctx, loop_stmt, param_a, &left_snapshots, &left_iter_vars, kind) else {
            continue;
        };
        if let Some(mut comp) = analyze_outer_loop_body(
            ctx,
            &outer,
            outer_label,
            param_b,
            kind,
            fn_name,
            fn_span,
            size_guard_site.clone(),
            &right_snapshots,
            &logical_len_syms,
            &used_trackers,
            entry_ctx,
        ) {
            comp.unknown_reasons.extend(unknown_reasons);
            dedup_reasons(&mut comp.unknown_reasons);
            return Some(comp);
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Outer & Inner Loop Matching
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ElemRef {
    Sym(SymbolId),
    TupleElem { base: SymbolId, index: u8 },
    Indexed { arr: SymbolId, idx: SymbolId, tuple_idx: Option<u8> },
    IterValue { iter_result: SymbolId, tuple_idx: Option<u8> },
}

#[derive(Debug, Clone)]
enum PairOrSingle {
    Single(ElemRef),
    Pair { key: ElemRef, val: ElemRef },
}

struct OuterLoop<'a> {
    span: Span,
    body: &'a [Statement<'a>],
    left: PairOrSingle,
}

fn match_outer_loop<'a>(
    ctx: &FileCtx<'a>,
    stmt: &'a Statement<'a>,
    param_a: SymbolId,
    left_snapshots: &BTreeSet<SymbolId>,
    left_iter_vars: &BTreeSet<SymbolId>,
    kind: CollectionKind,
) -> Option<OuterLoop<'a>> {
    match stmt {
        Statement::ForOfStatement(f) => {
            if !is_iterating_collection(ctx, &f.right, param_a, left_snapshots) {
                return None;
            }
            let left = extract_for_of_binding(&f.left, kind)?;
            Some(OuterLoop { span: f.span, body: stmt_slice(&f.body), left })
        }
        Statement::ForStatement(f) => {
            let (idx_sym, arr_sym) = match_indexed_for_header(ctx, f, left_snapshots)?;
            let body = stmt_slice(&f.body);
            let left = resolve_indexed_binding(ctx, body, arr_sym, idx_sym, kind);
            Some(OuterLoop { span: f.span, body, left })
        }
        Statement::WhileStatement(w) => {
            let body = stmt_slice(&w.body);
            let res_sym = match_while_iter_next(ctx, &w.test, body, left_iter_vars)?;
            let left = resolve_iter_value_binding(ctx, body, res_sym, kind);
            Some(OuterLoop { span: w.span, body, left })
        }
        _ => None,
    }
}

struct InnerLoop<'a> {
    span: Span,
    body: &'a [Statement<'a>],
    source: RightSourceKind,
    index_sym: Option<SymbolId>,
    right: PairOrSingle,
}

#[allow(clippy::too_many_arguments)]
fn analyze_outer_loop_body<'a>(
    ctx: &FileCtx<'a>,
    outer: &OuterLoop<'a>,
    outer_label: Option<&str>,
    param_b: SymbolId,
    kind: CollectionKind,
    fn_name: &str,
    fn_span: Span,
    size_guard_site: EqualityMatchSite,
    right_snapshots: &BTreeMap<SymbolId, SnapshotInfo>,
    logical_len_syms: &BTreeSet<SymbolId>,
    used_trackers: &BTreeMap<SymbolId, UsedTracker>,
    entry_ctx: &EntryContext,
) -> Option<CollectionComparatorIr> {
    if !contains_return_bool(outer.body, false) {
        return None;
    }

    let mut right_iter_vars = BTreeSet::new();
    for s in outer.body {
        if let Statement::VariableDeclaration(v) = s {
            for d in &v.declarations {
                if let (Some((sym, _)), Some(init)) = (binding_symbol(&d.id), d.init.as_ref())
                    && is_collection_iterator(ctx, init, param_b)
                {
                    right_iter_vars.insert(sym);
                }
            }
        }
    }

    if let Some(comp) = analyze_inner_array_method(
        ctx,
        outer,
        param_b,
        kind,
        fn_name,
        fn_span,
        &size_guard_site,
        right_snapshots,
        logical_len_syms,
        used_trackers,
        entry_ctx,
    ) {
        return Some(comp);
    }

    for stmt in outer.body {
        let Some(inner) = match_inner_loop(ctx, stmt, param_b, right_snapshots, logical_len_syms, &right_iter_vars, kind) else {
            continue;
        };

        let Some(match_info) = find_inner_match_branch(ctx, &inner, &outer.left, kind, entry_ctx) else {
            continue;
        };

        if !match_branch_exits_search(&match_info.then_stmts, outer_label) {
            continue;
        }

        let mut unknown_reasons = match_info.unknown_reasons;
        if detects_cyclic_visited_check(ctx, inner.body, &inner.right, used_trackers) {
            unknown_reasons.push("cyclic-input visited check on right-hand element inside inner loop".to_string());
        }

        let (policy, mutation_site, policy_unknown) = classify_consumption_policy(
            ctx,
            inner.source,
            inner.index_sym,
            &inner.right,
            inner.body,
            &match_info.then_stmts,
            &match_info.guard_exprs,
            logical_len_syms,
            used_trackers,
        );
        if let Some(u) = policy_unknown {
            unknown_reasons.push(u);
        }
        dedup_reasons(&mut unknown_reasons);

        return Some(CollectionComparatorIr {
            kind,
            fn_name: fn_name.to_string(),
            site: ctx.site(fn_span, format!("{} equality comparator `{fn_name}`", kind.label())),
            size_guard_site: Some(size_guard_site),
            outer_loop_site: ctx.site(outer.span, "outer loop over left collection"),
            inner_loop_site: ctx.site(inner.span, "inner search over right collection"),
            match_call_site: ctx.site(match_info.call_span, "structural element comparison"),
            mutation_site,
            policy,
            unknown_reasons,
        });
    }

    None
}

fn match_inner_loop<'a>(
    ctx: &FileCtx<'a>,
    stmt: &'a Statement<'a>,
    param_b: SymbolId,
    right_snapshots: &BTreeMap<SymbolId, SnapshotInfo>,
    logical_len_syms: &BTreeSet<SymbolId>,
    right_iter_vars: &BTreeSet<SymbolId>,
    kind: CollectionKind,
) -> Option<InnerLoop<'a>> {
    match stmt {
        Statement::ForOfStatement(f) => {
            let source = if is_iterating_collection(ctx, &f.right, param_b, &BTreeSet::new()) {
                RightSourceKind::DirectB
            } else {
                let sym = matching_snapshot_iter(ctx, &f.right, right_snapshots)?;
                if right_snapshots[&sym].is_array { RightSourceKind::ArraySnapshot(sym) } else { RightSourceKind::ClonedCollection(sym) }
            };
            let right = extract_for_of_binding(&f.left, kind)?;
            Some(InnerLoop { span: f.span, body: stmt_slice(&f.body), source, index_sym: None, right })
        }
        Statement::ForStatement(f) => {
            let arr_syms: BTreeSet<SymbolId> = right_snapshots.iter().filter(|(_, v)| v.is_array).map(|(&k, _)| k).collect();
            let (idx_sym, arr_sym) = match_indexed_for_header_with_len(ctx, f, &arr_syms, logical_len_syms)?;
            let body = stmt_slice(&f.body);
            let right = resolve_indexed_binding(ctx, body, arr_sym, idx_sym, kind);
            Some(InnerLoop { span: f.span, body, source: RightSourceKind::ArraySnapshot(arr_sym), index_sym: Some(idx_sym), right })
        }
        Statement::WhileStatement(w) => {
            let body = stmt_slice(&w.body);
            let res_sym = match_while_iter_next(ctx, &w.test, body, right_iter_vars)?;
            let right = resolve_iter_value_binding(ctx, body, res_sym, kind);
            Some(InnerLoop { span: w.span, body, source: RightSourceKind::DirectB, index_sym: None, right })
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_inner_array_method<'a>(
    ctx: &FileCtx<'a>,
    outer: &OuterLoop<'a>,
    param_b: SymbolId,
    kind: CollectionKind,
    fn_name: &str,
    fn_span: Span,
    size_guard_site: &EqualityMatchSite,
    right_snapshots: &BTreeMap<SymbolId, SnapshotInfo>,
    logical_len_syms: &BTreeSet<SymbolId>,
    used_trackers: &BTreeMap<SymbolId, UsedTracker>,
    entry_ctx: &EntryContext,
) -> Option<CollectionComparatorIr> {
    for (stmt_i, stmt) in outer.body.iter().enumerate() {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                let Some((idx_sym, _)) = binding_symbol(&d.id) else { continue };
                let Some(Expression::CallExpression(call)) = d.init.as_ref().map(unwrap_expr) else { continue };
                let Some((recv, method)) = static_member_call(call) else { continue };
                if method != "findIndex" {
                    continue;
                }
                let source = match_right_method_receiver(ctx, recv, param_b, right_snapshots)?;
                let pred = call.arguments.first()?.as_expression()?;
                let (right_binding, pred_expr) = extract_callback_predicate(pred, kind)?;
                let match_res = evaluate_match_condition(ctx, pred_expr, &outer.left, &right_binding, kind, entry_ctx)?;

                let after_stmts = &outer.body[(stmt_i + 1)..];
                let after_refs: Vec<&Statement<'_>> = after_stmts.iter().collect();
                let (policy, mutation_site, policy_unknown) = classify_consumption_policy(
                    ctx,
                    source,
                    Some(idx_sym),
                    &right_binding,
                    after_stmts,
                    &after_refs,
                    &[],
                    logical_len_syms,
                    used_trackers,
                );
                let mut unknown_reasons = match_res.unknown_reasons;
                if let Some(u) = policy_unknown {
                    unknown_reasons.push(u);
                }
                dedup_reasons(&mut unknown_reasons);

                return Some(CollectionComparatorIr {
                    kind,
                    fn_name: fn_name.to_string(),
                    site: ctx.site(fn_span, format!("{} equality comparator `{fn_name}`", kind.label())),
                    size_guard_site: Some(size_guard_site.clone()),
                    outer_loop_site: ctx.site(outer.span, "outer loop over left collection"),
                    inner_loop_site: ctx.site(call.span, "inner findIndex search over right collection"),
                    match_call_site: ctx.site(match_res.call_span, "structural element comparison"),
                    mutation_site,
                    policy,
                    unknown_reasons,
                });
            }
        }

        if let Statement::IfStatement(if_stmt) = stmt
            && let Expression::UnaryExpression(u) = unwrap_expr(&if_stmt.test)
            && u.operator == UnaryOperator::LogicalNot
            && let Expression::CallExpression(call) = unwrap_expr(&u.argument)
            && let Some((recv, method)) = static_member_call(call)
            && method == "some"
            && returns_bool_literal(&if_stmt.consequent, false)
            && match_right_method_receiver(ctx, recv, param_b, right_snapshots).is_some()
        {
            let pred = call.arguments.first()?.as_expression()?;
            let (right_binding, pred_expr) = extract_callback_predicate(pred, kind)?;
            let match_res = evaluate_match_condition(ctx, pred_expr, &outer.left, &right_binding, kind, entry_ctx)?;
            return Some(CollectionComparatorIr {
                kind,
                fn_name: fn_name.to_string(),
                site: ctx.site(fn_span, format!("{} equality comparator `{fn_name}`", kind.label())),
                size_guard_site: Some(size_guard_site.clone()),
                outer_loop_site: ctx.site(outer.span, "outer loop over left collection"),
                inner_loop_site: ctx.site(call.span, "inner `.some()` search over right collection"),
                match_call_site: ctx.site(match_res.call_span, "structural element comparison"),
                mutation_site: None,
                policy: ConsumptionPolicy::RestartUnconsumed,
                unknown_reasons: match_res.unknown_reasons,
            });
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn analyze_every_search<'a>(
    ctx: &FileCtx<'a>,
    every_call: &'a CallExpression<'a>,
    _param_a: SymbolId,
    param_b: SymbolId,
    kind: CollectionKind,
    fn_name: &str,
    fn_span: Span,
    size_guard_site: EqualityMatchSite,
    right_snapshots: &BTreeMap<SymbolId, SnapshotInfo>,
    entry_ctx: &EntryContext,
) -> Option<CollectionComparatorIr> {
    let cb = every_call.arguments.first()?.as_expression()?;
    let (params, _, cb_body, _) = unwrap_callable_expr(cb)?;
    let p0 = params.items.first()?;
    let left = extract_pattern_binding(&p0.pattern, kind)?;

    match cb_body {
        CallableBody::Expr(expr) => {
            let Expression::CallExpression(inner_call) = unwrap_expr(expr) else { return None };
            let (recv, method) = static_member_call(inner_call)?;
            if method != "some" {
                return None;
            }
            let _source = match_right_method_receiver(ctx, recv, param_b, right_snapshots)?;
            let pred = inner_call.arguments.first()?.as_expression()?;
            let (right, pred_expr) = extract_callback_predicate(pred, kind)?;
            let match_res = evaluate_match_condition(ctx, pred_expr, &left, &right, kind, entry_ctx)?;
            Some(CollectionComparatorIr {
                kind,
                fn_name: fn_name.to_string(),
                site: ctx.site(fn_span, format!("{} equality comparator `{fn_name}`", kind.label())),
                size_guard_site: Some(size_guard_site),
                outer_loop_site: ctx.site(every_call.span, "outer `.every()` loop over left collection"),
                inner_loop_site: ctx.site(inner_call.span, "inner `.some()` search over right collection"),
                match_call_site: ctx.site(match_res.call_span, "structural element comparison"),
                mutation_site: None,
                policy: ConsumptionPolicy::RestartUnconsumed,
                unknown_reasons: match_res.unknown_reasons,
            })
        }
        CallableBody::Block(block) => {
            let outer = OuterLoop { span: every_call.span, body: &block.statements, left };
            analyze_outer_loop_body(
                ctx,
                &outer,
                None,
                param_b,
                kind,
                fn_name,
                fn_span,
                size_guard_site,
                right_snapshots,
                &BTreeSet::new(),
                &BTreeMap::new(),
                entry_ctx,
            )
        }
    }
}

fn match_right_method_receiver(
    ctx: &FileCtx<'_>,
    recv: &Expression<'_>,
    param_b: SymbolId,
    right_snapshots: &BTreeMap<SymbolId, SnapshotInfo>,
) -> Option<RightSourceKind> {
    if is_collection_array_snapshot(ctx, recv, param_b) {
        return Some(RightSourceKind::DirectB);
    }
    if let Some(sym) = ctx.expr_sym(recv) {
        if sym == param_b {
            return Some(RightSourceKind::DirectB);
        }
        if let Some(info) = right_snapshots.get(&sym) {
            return Some(if info.is_array { RightSourceKind::ArraySnapshot(sym) } else { RightSourceKind::ClonedCollection(sym) });
        }
    }
    None
}

fn extract_callback_predicate<'a>(pred: &'a Expression<'a>, kind: CollectionKind) -> Option<(PairOrSingle, &'a Expression<'a>)> {
    let (params, _, body, _) = unwrap_callable_expr(pred)?;
    let p0 = params.items.first()?;
    let binding = extract_pattern_binding(&p0.pattern, kind)?;
    let expr = match body {
        CallableBody::Expr(e) => e,
        CallableBody::Block(b) => {
            if b.statements.len() == 1
                && let Statement::ReturnStatement(r) = &b.statements[0]
            {
                r.argument.as_ref()?
            } else {
                return None;
            }
        }
    };
    Some((binding, expr))
}

// ---------------------------------------------------------------------------
// Match Condition & Structural Comparator Classification
// ---------------------------------------------------------------------------

struct MatchBranchInfo<'a> {
    call_span: Span,
    then_stmts: Vec<&'a Statement<'a>>,
    guard_exprs: Vec<&'a Expression<'a>>,
    unknown_reasons: Vec<String>,
}

struct MatchConditionResult {
    call_span: Span,
    unknown_reasons: Vec<String>,
}

fn find_inner_match_branch<'a>(
    ctx: &FileCtx<'a>,
    inner: &InnerLoop<'a>,
    left: &PairOrSingle,
    kind: CollectionKind,
    entry_ctx: &EntryContext,
) -> Option<MatchBranchInfo<'a>> {
    for stmt in inner.body {
        let Statement::IfStatement(if_stmt) = stmt else { continue };
        if let Some(res) = evaluate_match_condition(ctx, &if_stmt.test, left, &inner.right, kind, entry_ctx) {
            return Some(MatchBranchInfo {
                call_span: res.call_span,
                then_stmts: stmt_slice(&if_stmt.consequent).iter().collect(),
                guard_exprs: vec![&if_stmt.test],
                unknown_reasons: res.unknown_reasons,
            });
        }
        if kind == CollectionKind::Map
            && let (PairOrSingle::Pair { key: lk, val: lv }, PairOrSingle::Pair { key: rk, val: rv }) = (left, &inner.right)
            && let Some(key_res) = match_structural_call_expr(ctx, &if_stmt.test, lk, rk, entry_ctx)
        {
            let nested = stmt_slice(&if_stmt.consequent);
            for inner_s in nested {
                if let Statement::IfStatement(val_if) = inner_s {
                    if let Some(val_res) = match_structural_call_expr(ctx, &val_if.test, lv, rv, entry_ctx) {
                        let mut unknown_reasons = key_res.unknown_reasons;
                        unknown_reasons.extend(val_res.unknown_reasons);
                        return Some(MatchBranchInfo {
                            call_span: key_res.call_span,
                            then_stmts: stmt_slice(&val_if.consequent).iter().collect(),
                            guard_exprs: vec![&if_stmt.test, &val_if.test],
                            unknown_reasons,
                        });
                    }
                    if let Expression::UnaryExpression(u) = unwrap_expr(&val_if.test)
                        && u.operator == UnaryOperator::LogicalNot
                        && match_structural_call_expr(ctx, &u.argument, lv, rv, entry_ctx).is_some()
                        && returns_bool_literal(&val_if.consequent, false)
                    {
                        let mut unknown_reasons = key_res.unknown_reasons;
                        unknown_reasons
                            .push("key-only early return on value mismatch diverges from pair-matching multiset search".to_string());
                        return Some(MatchBranchInfo {
                            call_span: key_res.call_span,
                            then_stmts: nested.iter().collect(),
                            guard_exprs: vec![&if_stmt.test],
                            unknown_reasons,
                        });
                    }
                }
            }
        }
    }
    None
}

fn evaluate_match_condition(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    left: &PairOrSingle,
    right: &PairOrSingle,
    kind: CollectionKind,
    entry_ctx: &EntryContext,
) -> Option<MatchConditionResult> {
    let mut terms = Vec::new();
    collect_and_terms(expr, &mut terms);

    match (kind, left, right) {
        (CollectionKind::Set, PairOrSingle::Single(le), PairOrSingle::Single(re)) => {
            for term in terms {
                if let Some(res) = match_structural_call_expr(ctx, term, le, re, entry_ctx) {
                    return Some(res);
                }
            }
            None
        }
        (CollectionKind::Map, PairOrSingle::Pair { key: lk, val: lv }, PairOrSingle::Pair { key: rk, val: rv }) => {
            let mut key_match: Option<MatchConditionResult> = None;
            let mut val_matched = false;
            let mut extra_unknowns = Vec::new();

            for term in terms {
                if key_match.is_none()
                    && let Some(res) = match_structural_call_expr(ctx, term, lk, rk, entry_ctx)
                {
                    key_match = Some(res);
                    continue;
                }
                if !val_matched {
                    if let Some(res) = match_structural_call_expr(ctx, term, lv, rv, entry_ctx) {
                        val_matched = true;
                        extra_unknowns.extend(res.unknown_reasons);
                    } else if is_identity_elem_eq(ctx, term, lv, rv) {
                        val_matched = true;
                    }
                }
            }

            let mut res = key_match?;
            if !val_matched {
                return None;
            }
            res.unknown_reasons.extend(extra_unknowns);
            Some(res)
        }
        _ => None,
    }
}

fn match_structural_call_expr(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    a: &ElemRef,
    b: &ElemRef,
    entry_ctx: &EntryContext,
) -> Option<MatchConditionResult> {
    let e = unwrap_expr(expr);
    if let Expression::LogicalExpression(log) = e
        && log.operator == LogicalOperator::Or
    {
        return match_structural_call_expr(ctx, &log.left, a, b, entry_ctx)
            .or_else(|| match_structural_call_expr(ctx, &log.right, a, b, entry_ctx));
    }

    let Expression::CallExpression(call) = e else { return None };

    if let Some((obj, method)) = static_member_call(call)
        && method == "is"
        && let Expression::Identifier(id) = unwrap_expr(obj)
        && ctx.is_global(id, "Object")
    {
        return None;
    }

    if call.arguments.len() >= 2
        && let (Some(arg0), Some(arg1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
        && matches_elem_pair(ctx, arg0, arg1, a, b)
    {
        let mut unknown_reasons = Vec::new();
        if is_arbitrary_callback_callee(ctx, &call.callee, entry_ctx) {
            unknown_reasons.push("arbitrary user comparator callback cannot be proved to form a grouping equivalence relation".to_string());
        }
        return Some(MatchConditionResult { call_span: call.span, unknown_reasons });
    }

    if call.arguments.len() == 1
        && let Some(arg0) = call.arguments[0].as_expression()
    {
        let recv = match unwrap_expr(&call.callee) {
            Expression::StaticMemberExpression(m) => Some(&m.object),
            Expression::ComputedMemberExpression(m) => Some(&m.object),
            _ => None,
        };
        if let Some(recv) = recv
            && matches_elem_pair(ctx, recv, arg0, a, b)
        {
            return Some(MatchConditionResult { call_span: call.span, unknown_reasons: Vec::new() });
        }
    }

    None
}

fn is_arbitrary_callback_callee(ctx: &FileCtx<'_>, callee: &Expression<'_>, entry_ctx: &EntryContext) -> bool {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => ctx.ref_sym(id).is_some_and(|s| entry_ctx.callback_param_syms.contains(&s)),
        Expression::StaticMemberExpression(m) => is_arbitrary_callback_callee(ctx, &m.object, entry_ctx),
        Expression::ComputedMemberExpression(m) => is_arbitrary_callback_callee(ctx, &m.object, entry_ctx),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => is_arbitrary_callback_callee(ctx, &m.object, entry_ctx),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => is_arbitrary_callback_callee(ctx, &m.object, entry_ctx),
            _ => false,
        },
        _ => false,
    }
}

fn is_identity_elem_eq(ctx: &FileCtx<'_>, expr: &Expression<'_>, a: &ElemRef, b: &ElemRef) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            matches_elem_pair(ctx, &bin.left, &bin.right, a, b)
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = static_member_call(call)
                && method == "is"
                && let Expression::Identifier(id) = unwrap_expr(obj)
                && ctx.is_global(id, "Object")
                && call.arguments.len() == 2
                && let (Some(e0), Some(e1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            {
                return matches_elem_pair(ctx, e0, e1, a, b);
            }
            false
        }
        _ => false,
    }
}

fn matches_elem_pair(ctx: &FileCtx<'_>, e0: &Expression<'_>, e1: &Expression<'_>, a: &ElemRef, b: &ElemRef) -> bool {
    (expr_matches_elem(ctx, e0, a) && expr_matches_elem(ctx, e1, b)) || (expr_matches_elem(ctx, e0, b) && expr_matches_elem(ctx, e1, a))
}

fn expr_matches_elem(ctx: &FileCtx<'_>, expr: &Expression<'_>, elem: &ElemRef) -> bool {
    let e = unwrap_expr(expr);
    match elem {
        ElemRef::Sym(sym) => ctx.expr_sym(e) == Some(*sym),
        ElemRef::TupleElem { base, index } => {
            let Expression::ComputedMemberExpression(cm) = e else { return false };
            ctx.expr_sym(&cm.object) == Some(*base) && exact_small_int(&cm.expression) == Some(*index)
        }
        ElemRef::Indexed { arr, idx, tuple_idx } => match tuple_idx {
            None => {
                let Expression::ComputedMemberExpression(cm) = e else { return false };
                ctx.expr_sym(&cm.object) == Some(*arr) && ctx.expr_sym(&cm.expression) == Some(*idx)
            }
            Some(ti) => {
                let Expression::ComputedMemberExpression(outer) = e else { return false };
                if exact_small_int(&outer.expression) != Some(*ti) {
                    return false;
                }
                let Expression::ComputedMemberExpression(inner) = unwrap_expr(&outer.object) else { return false };
                ctx.expr_sym(&inner.object) == Some(*arr) && ctx.expr_sym(&inner.expression) == Some(*idx)
            }
        },
        ElemRef::IterValue { iter_result, tuple_idx } => match tuple_idx {
            None => {
                let Expression::StaticMemberExpression(m) = e else { return false };
                m.property.name.as_str() == "value" && ctx.expr_sym(&m.object) == Some(*iter_result)
            }
            Some(ti) => {
                let Expression::ComputedMemberExpression(outer) = e else { return false };
                if exact_small_int(&outer.expression) != Some(*ti) {
                    return false;
                }
                let Expression::StaticMemberExpression(m) = unwrap_expr(&outer.object) else { return false };
                m.property.name.as_str() == "value" && ctx.expr_sym(&m.object) == Some(*iter_result)
            }
        },
    }
}

// ---------------------------------------------------------------------------
// Consumption Policy Classification
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn classify_consumption_policy(
    ctx: &FileCtx<'_>,
    source: RightSourceKind,
    index_sym: Option<SymbolId>,
    right_elem: &PairOrSingle,
    inner_body: &[Statement<'_>],
    match_stmts: &[&Statement<'_>],
    guard_exprs: &[&Expression<'_>],
    logical_len_syms: &BTreeSet<SymbolId>,
    used_trackers: &BTreeMap<SymbolId, UsedTracker>,
) -> (ConsumptionPolicy, Option<EqualityMatchSite>, Option<String>) {
    if let Some((site, _)) =
        detect_used_tracker_consumption(ctx, index_sym, right_elem, inner_body, match_stmts, guard_exprs, used_trackers)
    {
        return (ConsumptionPolicy::SpliceMatched, Some(site), None);
    }

    match source {
        RightSourceKind::DirectB => (ConsumptionPolicy::RestartUnconsumed, None, None),

        RightSourceKind::ClonedCollection(clone_sym) => {
            if let Some(site) = detect_cloned_collection_delete(ctx, clone_sym, right_elem, match_stmts) {
                (ConsumptionPolicy::SpliceMatched, Some(site), None)
            } else {
                (ConsumptionPolicy::RestartUnconsumed, None, None)
            }
        }

        RightSourceKind::ArraySnapshot(arr_sym) => {
            if let Some(idx) = index_sym
                && let Some(site) = detect_splice_matched(ctx, arr_sym, idx, match_stmts)
            {
                return (ConsumptionPolicy::SpliceMatched, Some(site), None);
            }

            let pop_site = detect_array_pop_or_len_shrink(ctx, arr_sym, match_stmts, logical_len_syms);
            let swap_site = index_sym.and_then(|idx| detect_swap_with_tail(ctx, arr_sym, idx, match_stmts, logical_len_syms));

            match (swap_site, pop_site) {
                (Some(sw), Some(_)) => (ConsumptionPolicy::SwapAndPop, Some(sw), None),
                (Some(sw), None) => {
                    if has_inline_len_decrement(ctx, match_stmts, logical_len_syms) {
                        (ConsumptionPolicy::SwapAndPop, Some(sw), None)
                    } else {
                        (
                            ConsumptionPolicy::RestartUnconsumed,
                            Some(sw),
                            Some("array snapshot overwrites matched index without shrinking active length".to_string()),
                        )
                    }
                }
                (None, Some(pop)) => (ConsumptionPolicy::PopTailWithoutSwap, Some(pop), None),
                (None, None) => {
                    if let Some(idx) = index_sym
                        && let Some(site) = detect_sentinel_consumption(ctx, arr_sym, idx, inner_body, match_stmts)
                    {
                        return (ConsumptionPolicy::SpliceMatched, Some(site), None);
                    }
                    if let Some(bad) = detect_unrecognized_array_mutation(ctx, arr_sym, match_stmts) {
                        return (
                            ConsumptionPolicy::RestartUnconsumed,
                            Some(bad),
                            Some("unrecognized right-hand array snapshot mutation policy".to_string()),
                        );
                    }
                    (ConsumptionPolicy::RestartUnconsumed, None, None)
                }
            }
        }
    }
}

fn detect_used_tracker_consumption(
    ctx: &FileCtx<'_>,
    index_sym: Option<SymbolId>,
    right_elem: &PairOrSingle,
    inner_body: &[Statement<'_>],
    match_stmts: &[&Statement<'_>],
    guard_exprs: &[&Expression<'_>],
    used_trackers: &BTreeMap<SymbolId, UsedTracker>,
) -> Option<(EqualityMatchSite, SymbolId)> {
    for (&tracker_sym, tracker) in used_trackers {
        let mut checked = false;
        let check_expr = |e: &Expression<'_>, checked_flag: &mut bool| {
            walk_expr(e, &mut |sub| match sub {
                Expression::CallExpression(call) if tracker.is_set => {
                    if let Some((obj, method)) = static_member_call(call)
                        && method == "has"
                        && ctx.expr_sym(obj) == Some(tracker_sym)
                        && call.arguments.len() == 1
                        && let Some(arg) = call.arguments[0].as_expression()
                        && matches_tracker_key(ctx, arg, index_sym, right_elem)
                    {
                        *checked_flag = true;
                    }
                }
                Expression::ComputedMemberExpression(cm)
                    if !tracker.is_set
                        && ctx.expr_sym(&cm.object) == Some(tracker_sym)
                        && matches_tracker_key(ctx, &cm.expression, index_sym, right_elem) =>
                {
                    *checked_flag = true;
                }
                _ => {}
            });
        };

        for s in inner_body {
            if let Statement::IfStatement(if_stmt) = s {
                check_expr(&if_stmt.test, &mut checked);
            }
        }
        for g in guard_exprs {
            check_expr(g, &mut checked);
        }
        if !checked {
            continue;
        }

        let mut mark_span: Option<Span> = None;
        for s in match_stmts {
            walk_stmt_exprs(s, &mut |e| {
                walk_expr(e, &mut |sub| match sub {
                    Expression::CallExpression(call) if tracker.is_set => {
                        if let Some((obj, method)) = static_member_call(call)
                            && method == "add"
                            && ctx.expr_sym(obj) == Some(tracker_sym)
                            && call.arguments.len() == 1
                            && let Some(arg) = call.arguments[0].as_expression()
                            && matches_tracker_key(ctx, arg, index_sym, right_elem)
                        {
                            mark_span = Some(call.span);
                        }
                    }
                    Expression::AssignmentExpression(assign) if !tracker.is_set => {
                        if let AssignmentTarget::ComputedMemberExpression(cm) = &assign.left
                            && ctx.expr_sym(&cm.object) == Some(tracker_sym)
                            && matches_tracker_key(ctx, &cm.expression, index_sym, right_elem)
                        {
                            mark_span = Some(assign.span);
                        }
                    }
                    _ => {}
                });
            });
        }
        if let Some(span) = mark_span {
            return Some((ctx.site(span, "marks matched right-hand entry as consumed"), tracker_sym));
        }
    }
    None
}

fn matches_tracker_key(ctx: &FileCtx<'_>, arg: &Expression<'_>, index_sym: Option<SymbolId>, right_elem: &PairOrSingle) -> bool {
    if let Some(idx) = index_sym
        && ctx.expr_sym(arg) == Some(idx)
    {
        return true;
    }
    match right_elem {
        PairOrSingle::Single(e) => expr_matches_elem(ctx, arg, e),
        PairOrSingle::Pair { key, .. } => expr_matches_elem(ctx, arg, key),
    }
}

fn detect_cloned_collection_delete(
    ctx: &FileCtx<'_>,
    clone_sym: SymbolId,
    right_elem: &PairOrSingle,
    match_stmts: &[&Statement<'_>],
) -> Option<EqualityMatchSite> {
    let mut found = None;
    for s in match_stmts {
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if found.is_some() {
                    return;
                }
                if let Expression::CallExpression(call) = sub
                    && let Some((obj, method)) = static_member_call(call)
                    && method == "delete"
                    && ctx.expr_sym(obj) == Some(clone_sym)
                    && call.arguments.len() == 1
                    && let Some(arg) = call.arguments[0].as_expression()
                {
                    let matches_item = match right_elem {
                        PairOrSingle::Single(er) => expr_matches_elem(ctx, arg, er),
                        PairOrSingle::Pair { key, .. } => expr_matches_elem(ctx, arg, key),
                    };
                    if matches_item {
                        found = Some(ctx.site(call.span, "deletes matched entry from cloned right collection"));
                    }
                }
            });
        });
    }
    found
}

fn detect_splice_matched(
    ctx: &FileCtx<'_>,
    arr_sym: SymbolId,
    idx_sym: SymbolId,
    match_stmts: &[&Statement<'_>],
) -> Option<EqualityMatchSite> {
    let mut found = None;
    for s in match_stmts {
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if found.is_some() {
                    return;
                }
                if let Expression::CallExpression(call) = sub
                    && let Some((obj, method)) = static_member_call(call)
                    && method == "splice"
                    && ctx.expr_sym(obj) == Some(arr_sym)
                    && call.arguments.len() == 2
                    && let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
                    && ctx.expr_sym(a0) == Some(idx_sym)
                    && exact_small_int(a1) == Some(1)
                {
                    found = Some(ctx.site(call.span, "removes matched index via `splice(i, 1)`"));
                }
            });
        });
    }
    found
}

fn detect_array_pop_or_len_shrink(
    ctx: &FileCtx<'_>,
    arr_sym: SymbolId,
    match_stmts: &[&Statement<'_>],
    logical_len_syms: &BTreeSet<SymbolId>,
) -> Option<EqualityMatchSite> {
    let mut found = None;
    for s in match_stmts {
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if found.is_some() {
                    return;
                }
                match sub {
                    Expression::CallExpression(call) => {
                        if let Some((obj, method)) = static_member_call(call)
                            && method == "pop"
                            && ctx.expr_sym(obj) == Some(arr_sym)
                            && call.arguments.is_empty()
                        {
                            found = Some(ctx.site(call.span, "pops tail element from right-hand snapshot"));
                        }
                    }
                    Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => match &u.argument {
                        SimpleAssignmentTarget::StaticMemberExpression(m)
                            if m.property.name.as_str() == "length" && ctx.expr_sym(&m.object) == Some(arr_sym) =>
                        {
                            found = Some(ctx.site(u.span, "decrements snapshot length"));
                        }
                        SimpleAssignmentTarget::AssignmentTargetIdentifier(id)
                            if ctx.ref_sym(id).is_some_and(|s| logical_len_syms.contains(&s)) =>
                        {
                            found = Some(ctx.site(u.span, "decrements logical remaining length"));
                        }
                        _ => {}
                    },
                    Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Subtraction => match &a.left {
                        AssignmentTarget::StaticMemberExpression(m)
                            if m.property.name.as_str() == "length"
                                && ctx.expr_sym(&m.object) == Some(arr_sym)
                                && exact_small_int(&a.right) == Some(1) =>
                        {
                            found = Some(ctx.site(a.span, "shrinks snapshot length by 1"));
                        }
                        AssignmentTarget::AssignmentTargetIdentifier(id)
                            if ctx.ref_sym(id).is_some_and(|s| logical_len_syms.contains(&s)) && exact_small_int(&a.right) == Some(1) =>
                        {
                            found = Some(ctx.site(a.span, "shrinks logical remaining length by 1"));
                        }
                        _ => {}
                    },
                    _ => {}
                }
            });
        });
    }
    found
}

fn detect_swap_with_tail(
    ctx: &FileCtx<'_>,
    arr_sym: SymbolId,
    idx_sym: SymbolId,
    match_stmts: &[&Statement<'_>],
    logical_len_syms: &BTreeSet<SymbolId>,
) -> Option<EqualityMatchSite> {
    let mut tail_index_vars = logical_len_syms.clone();
    let mut tail_vars: BTreeSet<SymbolId> = BTreeSet::new();

    for s in match_stmts {
        if let Statement::VariableDeclaration(v) = s {
            for d in &v.declarations {
                if let (Some((sym, _)), Some(init)) = (binding_symbol(&d.id), d.init.as_ref()) {
                    if is_tail_index_expr(ctx, init, arr_sym, &tail_index_vars) {
                        tail_index_vars.insert(sym);
                    } else if is_tail_element_expr(ctx, init, arr_sym, &tail_index_vars, &tail_vars) {
                        tail_vars.insert(sym);
                    }
                }
            }
        }
    }

    let mut found = None;
    for s in match_stmts {
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if found.is_some() {
                    return;
                }
                let Expression::AssignmentExpression(assign) = sub else { return };
                if assign.operator != AssignmentOperator::Assign {
                    return;
                }
                match &assign.left {
                    AssignmentTarget::ComputedMemberExpression(cm) => {
                        if ctx.expr_sym(&cm.object) == Some(arr_sym)
                            && ctx.expr_sym(&cm.expression) == Some(idx_sym)
                            && is_tail_element_expr(ctx, &assign.right, arr_sym, &tail_index_vars, &tail_vars)
                        {
                            found = Some(ctx.site(assign.span, "replaces matched index with tail element"));
                        }
                    }
                    AssignmentTarget::ArrayAssignmentTarget(arr_t) => {
                        let writes_idx = arr_t.elements.iter().any(|el| {
                            if let Some(AssignmentTargetMaybeDefault::ComputedMemberExpression(cm)) =
                                el.as_assignment_target_maybe_default()
                            {
                                ctx.expr_sym(&cm.object) == Some(arr_sym) && ctx.expr_sym(&cm.expression) == Some(idx_sym)
                            } else {
                                false
                            }
                        });
                        let reads_tail = if let Expression::ArrayExpression(rhs_arr) = unwrap_expr(&assign.right) {
                            rhs_arr.elements.iter().any(|el| {
                                el.as_expression().is_some_and(|ex| is_tail_element_expr(ctx, ex, arr_sym, &tail_index_vars, &tail_vars))
                            })
                        } else {
                            false
                        };
                        if writes_idx && reads_tail {
                            found = Some(ctx.site(assign.span, "swaps matched index with tail element"));
                        }
                    }
                    _ => {}
                }
            });
        });
    }
    found
}

fn is_tail_element_expr(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    arr_sym: SymbolId,
    tail_index_vars: &BTreeSet<SymbolId>,
    tail_vars: &BTreeSet<SymbolId>,
) -> bool {
    let e = unwrap_expr(expr);
    if let Some(sym) = ctx.expr_sym(e)
        && tail_vars.contains(&sym)
    {
        return true;
    }
    match e {
        Expression::ComputedMemberExpression(cm) if ctx.expr_sym(&cm.object) == Some(arr_sym) => {
            is_tail_index_expr(ctx, &cm.expression, arr_sym, tail_index_vars)
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = static_member_call(call)
                && ctx.expr_sym(obj) == Some(arr_sym)
            {
                if method == "pop" && call.arguments.is_empty() {
                    return true;
                }
                if method == "at"
                    && call.arguments.len() == 1
                    && let Some(arg) = call.arguments[0].as_expression()
                    && is_neg_one(arg)
                {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

fn is_tail_index_expr(ctx: &FileCtx<'_>, expr: &Expression<'_>, arr_sym: SymbolId, tail_index_vars: &BTreeSet<SymbolId>) -> bool {
    let e = unwrap_expr(expr);
    match e {
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Subtraction && exact_small_int(&bin.right) == Some(1) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&bin.left)
                && m.property.name.as_str() == "length"
                && ctx.expr_sym(&m.object) == Some(arr_sym)
            {
                return true;
            }
            ctx.expr_sym(&bin.left).is_some_and(|s| tail_index_vars.contains(&s))
        }
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => {
            matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if ctx.ref_sym(id).is_some_and(|s| tail_index_vars.contains(&s)))
        }
        Expression::Identifier(id) => ctx.ref_sym(id).is_some_and(|s| tail_index_vars.contains(&s)),
        _ => false,
    }
}

fn has_inline_len_decrement(ctx: &FileCtx<'_>, match_stmts: &[&Statement<'_>], logical_len_syms: &BTreeSet<SymbolId>) -> bool {
    let mut found = false;
    for s in match_stmts {
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if let Expression::UpdateExpression(u) = sub
                    && u.operator == UpdateOperator::Decrement
                    && let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument
                    && ctx.ref_sym(id).is_some_and(|sym| logical_len_syms.contains(&sym))
                {
                    found = true;
                }
            });
        });
    }
    found
}

fn detect_sentinel_consumption(
    ctx: &FileCtx<'_>,
    arr_sym: SymbolId,
    idx_sym: SymbolId,
    inner_body: &[Statement<'_>],
    match_stmts: &[&Statement<'_>],
) -> Option<EqualityMatchSite> {
    let mut skipped_sentinel = false;
    for s in inner_body {
        if let Statement::IfStatement(if_stmt) = s
            && matches!(if_stmt.consequent, Statement::ContinueStatement(_))
            && let Expression::BinaryExpression(bin) = unwrap_expr(&if_stmt.test)
            && matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
        {
            let accesses = matches!(unwrap_expr(&bin.left), Expression::ComputedMemberExpression(cm) if ctx.expr_sym(&cm.object) == Some(arr_sym) && ctx.expr_sym(&cm.expression) == Some(idx_sym))
                || matches!(unwrap_expr(&bin.right), Expression::ComputedMemberExpression(cm) if ctx.expr_sym(&cm.object) == Some(arr_sym) && ctx.expr_sym(&cm.expression) == Some(idx_sym));
            if accesses {
                skipped_sentinel = true;
            }
        }
    }
    if !skipped_sentinel {
        return None;
    }
    for s in match_stmts {
        let mut span = None;
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if let Expression::AssignmentExpression(a) = sub
                    && a.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::ComputedMemberExpression(cm) = &a.left
                    && ctx.expr_sym(&cm.object) == Some(arr_sym)
                    && ctx.expr_sym(&cm.expression) == Some(idx_sym)
                {
                    span = Some(a.span);
                }
            });
        });
        if let Some(sp) = span {
            return Some(ctx.site(sp, "marks matched snapshot slot with sentinel"));
        }
    }
    None
}

fn detect_unrecognized_array_mutation(ctx: &FileCtx<'_>, arr_sym: SymbolId, match_stmts: &[&Statement<'_>]) -> Option<EqualityMatchSite> {
    let mut found = None;
    for s in match_stmts {
        walk_stmt_exprs(s, &mut |e| {
            walk_expr(e, &mut |sub| {
                if found.is_some() {
                    return;
                }
                if let Expression::CallExpression(call) = sub
                    && let Some((obj, method)) = static_member_call(call)
                    && ctx.expr_sym(obj) == Some(arr_sym)
                    && matches!(method, "shift" | "splice" | "unshift" | "reverse" | "sort" | "copyWithin" | "fill")
                {
                    found = Some(ctx.site(call.span, format!("unrecognized snapshot mutation `.{method}()`")));
                }
            });
        });
    }
    found
}

fn detects_input_collection_mutation(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], a: SymbolId, b: SymbolId) -> bool {
    let mut mutated = false;
    for stmt in stmts {
        walk_stmt_exprs(stmt, &mut |e| {
            walk_expr(e, &mut |sub| match sub {
                Expression::CallExpression(call) => {
                    if let Some((obj, method)) = static_member_call(call)
                        && matches!(method, "delete" | "add" | "set" | "clear")
                        && ctx.expr_sym(obj).is_some_and(|s| s == a || s == b)
                    {
                        mutated = true;
                    }
                }
                Expression::AssignmentExpression(assign) => {
                    if let AssignmentTarget::ComputedMemberExpression(cm) = &assign.left
                        && ctx.expr_sym(&cm.object).is_some_and(|s| s == a || s == b)
                    {
                        mutated = true;
                    }
                }
                _ => {}
            });
        });
    }
    mutated
}

fn detects_cyclic_visited_check(
    ctx: &FileCtx<'_>,
    inner_body: &[Statement<'_>],
    right_elem: &PairOrSingle,
    used_trackers: &BTreeMap<SymbolId, UsedTracker>,
) -> bool {
    let mut cyclic = false;
    for s in inner_body {
        if let Statement::IfStatement(if_stmt) = s
            && returns_bool_literal(&if_stmt.consequent, true)
        {
            walk_expr(&if_stmt.test, &mut |sub| {
                if let Expression::CallExpression(call) = sub
                    && let Some((obj, method)) = static_member_call(call)
                    && method == "has"
                    && !ctx.expr_sym(obj).is_some_and(|sym| used_trackers.contains_key(&sym))
                    && call.arguments.len() == 1
                    && let Some(arg) = call.arguments[0].as_expression()
                    && matches_tracker_key(ctx, arg, None, right_elem)
                {
                    cyclic = true;
                }
            });
        }
    }
    cyclic
}

// ---------------------------------------------------------------------------
// AST Helper Utilities (Size Guards, Loops, Bindings, Traversals)
// ---------------------------------------------------------------------------

fn match_early_return_size_guard(ctx: &FileCtx<'_>, stmt: &Statement<'_>, a: SymbolId, b: SymbolId) -> Option<EqualityMatchSite> {
    match_early_return_size_guard_with_aliases(ctx, stmt, a, b, &BTreeSet::new(), &BTreeSet::new())
}

fn match_early_return_size_guard_with_aliases(
    ctx: &FileCtx<'_>,
    stmt: &Statement<'_>,
    a: SymbolId,
    b: SymbolId,
    aliases_a: &BTreeSet<SymbolId>,
    aliases_b: &BTreeSet<SymbolId>,
) -> Option<EqualityMatchSite> {
    let Statement::IfStatement(if_stmt) = stmt else { return None };
    if !returns_bool_literal(&if_stmt.consequent, false) {
        return None;
    }
    if is_size_inequality(ctx, &if_stmt.test, a, b, aliases_a, aliases_b) { Some(ctx.site(if_stmt.span, "equal-size guard")) } else { None }
}

fn match_positive_size_guard(ctx: &FileCtx<'_>, test: &Expression<'_>, a: SymbolId, b: SymbolId) -> Option<EqualityMatchSite> {
    match_positive_size_guard_with_aliases(ctx, test, a, b, &BTreeSet::new(), &BTreeSet::new())
}

fn match_positive_size_guard_with_aliases(
    ctx: &FileCtx<'_>,
    test: &Expression<'_>,
    a: SymbolId,
    b: SymbolId,
    aliases_a: &BTreeSet<SymbolId>,
    aliases_b: &BTreeSet<SymbolId>,
) -> Option<EqualityMatchSite> {
    let mut terms = Vec::new();
    collect_and_terms(test, &mut terms);
    for term in terms {
        if is_size_equality(ctx, term, a, b, aliases_a, aliases_b) {
            return Some(ctx.site(term.span(), "equal-size guard"));
        }
    }
    None
}

fn is_size_inequality(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    a: SymbolId,
    b: SymbolId,
    aliases_a: &BTreeSet<SymbolId>,
    aliases_b: &BTreeSet<SymbolId>,
) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            matches_size_pair(ctx, &bin.left, &bin.right, a, b, aliases_a, aliases_b)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            is_size_equality(ctx, &u.argument, a, b, aliases_a, aliases_b)
        }
        _ => false,
    }
}

fn is_size_equality(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    a: SymbolId,
    b: SymbolId,
    aliases_a: &BTreeSet<SymbolId>,
    aliases_b: &BTreeSet<SymbolId>,
) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return false };
    if !matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return false;
    }
    matches_size_pair(ctx, &bin.left, &bin.right, a, b, aliases_a, aliases_b)
}

fn matches_size_pair(
    ctx: &FileCtx<'_>,
    l: &Expression<'_>,
    r: &Expression<'_>,
    a: SymbolId,
    b: SymbolId,
    aliases_a: &BTreeSet<SymbolId>,
    aliases_b: &BTreeSet<SymbolId>,
) -> bool {
    let la = is_size_or_alias(ctx, l, a, aliases_a);
    let lb = is_size_or_alias(ctx, l, b, aliases_b);
    let ra = is_size_or_alias(ctx, r, a, aliases_a);
    let rb = is_size_or_alias(ctx, r, b, aliases_b);
    (la && rb) || (lb && ra)
}

fn is_size_or_alias(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId, aliases: &BTreeSet<SymbolId>) -> bool {
    is_size_access(ctx, expr, target) || ctx.expr_sym(expr).is_some_and(|s| aliases.contains(&s))
}

fn is_size_access(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId) -> bool {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return false };
    m.property.name.as_str() == "size" && ctx.expr_sym(&m.object) == Some(target)
}

fn is_collection_array_snapshot(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = static_member_call(call) {
                if method == "from"
                    && let Expression::Identifier(id) = unwrap_expr(obj)
                    && ctx.is_global(id, "Array")
                    && !call.arguments.is_empty()
                    && let Some(arg) = call.arguments[0].as_expression()
                {
                    return is_collection_or_view(ctx, arg, target);
                }
                if method == "toArray" && call.arguments.is_empty() {
                    return is_collection_or_view(ctx, obj, target);
                }
            }
            false
        }
        Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
            if let ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0] {
                return is_collection_or_view(ctx, &sp.argument, target);
            }
            false
        }
        _ => false,
    }
}

fn is_collection_clone(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId, kind: CollectionKind) -> bool {
    let Expression::NewExpression(ne) = unwrap_expr(expr) else { return false };
    let Expression::Identifier(id) = unwrap_expr(&ne.callee) else { return false };
    let expected = match kind {
        CollectionKind::Set => "Set",
        CollectionKind::Map => "Map",
    };
    if !ctx.is_global(id, expected) || ne.arguments.len() != 1 {
        return false;
    }
    ne.arguments[0].as_expression().is_some_and(|arg| is_collection_or_view(ctx, arg, target))
}

fn is_collection_iterator(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    if !call.arguments.is_empty() {
        return false;
    }
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            matches!(m.property.name.as_str(), "values" | "entries" | "keys") && ctx.expr_sym(&m.object) == Some(target)
        }
        Expression::ComputedMemberExpression(cm) => {
            ctx.expr_sym(&cm.object) == Some(target)
                && matches!(unwrap_expr(&cm.expression), Expression::StaticMemberExpression(sm) if sm.property.name.as_str() == "iterator")
        }
        _ => false,
    }
}

fn is_collection_or_view(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId) -> bool {
    ctx.expr_sym(expr) == Some(target) || is_collection_iterator(ctx, expr, target)
}

fn is_iterating_collection(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId, snapshots: &BTreeSet<SymbolId>) -> bool {
    is_collection_or_view(ctx, expr, target)
        || is_collection_array_snapshot(ctx, expr, target)
        || ctx.expr_sym(expr).is_some_and(|s| snapshots.contains(&s))
}

fn matching_snapshot_iter(ctx: &FileCtx<'_>, expr: &Expression<'_>, snapshots: &BTreeMap<SymbolId, SnapshotInfo>) -> Option<SymbolId> {
    if let Some(sym) = ctx.expr_sym(expr)
        && snapshots.contains_key(&sym)
    {
        return Some(sym);
    }
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Some((obj, method)) = static_member_call(call)
        && matches!(method, "values" | "entries")
        && let Some(sym) = ctx.expr_sym(obj)
        && snapshots.contains_key(&sym)
    {
        return Some(sym);
    }
    None
}

fn is_snapshot_length_expr(
    ctx: &FileCtx<'_>,
    expr: &Expression<'_>,
    snapshots: &BTreeMap<SymbolId, SnapshotInfo>,
    param_b: SymbolId,
) -> bool {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return false };
    if m.property.name.as_str() == "length"
        && let Some(sym) = ctx.expr_sym(&m.object)
        && snapshots.get(&sym).is_some_and(|info| info.is_array)
    {
        return true;
    }
    m.property.name.as_str() == "size" && ctx.expr_sym(&m.object) == Some(param_b)
}

fn is_used_tracker_init(ctx: &FileCtx<'_>, expr: &Expression<'_>) -> Option<bool> {
    match unwrap_expr(expr) {
        Expression::NewExpression(ne) => {
            let Expression::Identifier(id) = unwrap_expr(&ne.callee) else { return None };
            if ctx.is_global(id, "Set") && ne.arguments.is_empty() {
                return Some(true);
            }
            if matches!(id.name.as_str(), "Uint8Array" | "Int8Array" | "Array") && ctx.ref_sym(id).is_none() {
                return Some(false);
            }
            None
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = static_member_call(call)
                && method == "fill"
                && is_used_tracker_init(ctx, obj) == Some(false)
            {
                return Some(false);
            }
            None
        }
        Expression::ArrayExpression(arr) if arr.elements.is_empty() => Some(false),
        _ => None,
    }
}

fn is_every_over_collection(ctx: &FileCtx<'_>, expr: &Expression<'_>, target: SymbolId, snapshots: &BTreeSet<SymbolId>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Some((recv, method)) = static_member_call(call) else { return false };
    method == "every" && is_iterating_collection(ctx, recv, target, snapshots)
}

fn extract_for_of_binding(left: &ForStatementLeft<'_>, kind: CollectionKind) -> Option<PairOrSingle> {
    let pat = match left {
        ForStatementLeft::VariableDeclaration(vd) => &vd.declarations.first()?.id,
        _ => return None,
    };
    extract_pattern_binding(pat, kind)
}

fn extract_pattern_binding(pat: &BindingPattern<'_>, kind: CollectionKind) -> Option<PairOrSingle> {
    match kind {
        CollectionKind::Set => {
            let (sym, _) = binding_symbol(pat)?;
            Some(PairOrSingle::Single(ElemRef::Sym(sym)))
        }
        CollectionKind::Map => match pat {
            BindingPattern::ArrayPattern(arr) if arr.elements.len() >= 2 => {
                let (ks, _) = binding_symbol(arr.elements[0].as_binding_pattern()?)?;
                let (vs, _) = binding_symbol(arr.elements[1].as_binding_pattern()?)?;
                Some(PairOrSingle::Pair { key: ElemRef::Sym(ks), val: ElemRef::Sym(vs) })
            }
            _ => {
                let (sym, _) = binding_symbol(pat)?;
                Some(PairOrSingle::Pair {
                    key: ElemRef::TupleElem { base: sym, index: 0 },
                    val: ElemRef::TupleElem { base: sym, index: 1 },
                })
            }
        },
    }
}

fn match_indexed_for_header(
    ctx: &FileCtx<'_>,
    f: &oxc_ast::ast::ForStatement<'_>,
    arr_syms: &BTreeSet<SymbolId>,
) -> Option<(SymbolId, SymbolId)> {
    match_indexed_for_header_with_len(ctx, f, arr_syms, &BTreeSet::new())
}

fn match_indexed_for_header_with_len(
    ctx: &FileCtx<'_>,
    f: &oxc_ast::ast::ForStatement<'_>,
    arr_syms: &BTreeSet<SymbolId>,
    logical_len_syms: &BTreeSet<SymbolId>,
) -> Option<(SymbolId, SymbolId)> {
    let idx_sym = match f.init.as_ref()? {
        ForStatementInit::VariableDeclaration(v) => binding_symbol(&v.declarations.first()?.id)?.0,
        _ => return None,
    };
    if let Some(test) = f.test.as_ref()
        && let Expression::BinaryExpression(bin) = unwrap_expr(test)
        && matches!(bin.operator, BinaryOperator::LessThan | BinaryOperator::LessEqualThan)
        && ctx.expr_sym(&bin.left) == Some(idx_sym)
    {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&bin.right)
            && m.property.name.as_str() == "length"
            && let Some(arr) = ctx.expr_sym(&m.object)
            && arr_syms.contains(&arr)
        {
            return Some((idx_sym, arr));
        }
        if let Some(len_sym) = ctx.expr_sym(&bin.right)
            && logical_len_syms.contains(&len_sym)
            && arr_syms.len() == 1
        {
            return Some((idx_sym, *arr_syms.iter().next().unwrap()));
        }
    }
    if let ForStatementInit::VariableDeclaration(v) = f.init.as_ref()?
        && let Some(init_e) = v.declarations.first()?.init.as_ref()
        && let Expression::BinaryExpression(bin) = unwrap_expr(init_e)
        && bin.operator == BinaryOperator::Subtraction
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&bin.left)
        && m.property.name.as_str() == "length"
        && let Some(arr) = ctx.expr_sym(&m.object)
        && arr_syms.contains(&arr)
    {
        return Some((idx_sym, arr));
    }
    None
}

fn resolve_indexed_binding(
    ctx: &FileCtx<'_>,
    body: &[Statement<'_>],
    arr_sym: SymbolId,
    idx_sym: SymbolId,
    kind: CollectionKind,
) -> PairOrSingle {
    for stmt in body {
        let Statement::VariableDeclaration(v) = stmt else { continue };
        for d in &v.declarations {
            let Some(init) = d.init.as_ref() else { continue };
            let Expression::ComputedMemberExpression(cm) = unwrap_expr(init) else { continue };
            if ctx.expr_sym(&cm.object) == Some(arr_sym)
                && ctx.expr_sym(&cm.expression) == Some(idx_sym)
                && let Some(binding) = extract_pattern_binding(&d.id, kind)
            {
                return binding;
            }
        }
    }
    match kind {
        CollectionKind::Set => PairOrSingle::Single(ElemRef::Indexed { arr: arr_sym, idx: idx_sym, tuple_idx: None }),
        CollectionKind::Map => PairOrSingle::Pair {
            key: ElemRef::Indexed { arr: arr_sym, idx: idx_sym, tuple_idx: Some(0) },
            val: ElemRef::Indexed { arr: arr_sym, idx: idx_sym, tuple_idx: Some(1) },
        },
    }
}

fn match_while_iter_next(
    ctx: &FileCtx<'_>,
    test: &Expression<'_>,
    body: &[Statement<'_>],
    iter_vars: &BTreeSet<SymbolId>,
) -> Option<SymbolId> {
    if let Expression::UnaryExpression(u) = unwrap_expr(test)
        && u.operator == UnaryOperator::LogicalNot
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&u.argument)
        && m.property.name.as_str() == "done"
        && let Expression::AssignmentExpression(a) = unwrap_expr(&m.object)
        && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
        && let Some(res_sym) = ctx.ref_sym(id)
        && is_iter_next_call(ctx, &a.right, iter_vars)
    {
        return Some(res_sym);
    }
    for s in body {
        if let Statement::VariableDeclaration(v) = s {
            for d in &v.declarations {
                if let (Some((sym, _)), Some(init)) = (binding_symbol(&d.id), d.init.as_ref())
                    && is_iter_next_call(ctx, init, iter_vars)
                {
                    return Some(sym);
                }
            }
        }
    }
    None
}

fn is_iter_next_call(ctx: &FileCtx<'_>, expr: &Expression<'_>, iter_vars: &BTreeSet<SymbolId>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Some((obj, method)) = static_member_call(call) else { return false };
    method == "next" && ctx.expr_sym(obj).is_some_and(|s| iter_vars.contains(&s))
}

fn resolve_iter_value_binding(ctx: &FileCtx<'_>, body: &[Statement<'_>], res_sym: SymbolId, kind: CollectionKind) -> PairOrSingle {
    for stmt in body {
        let Statement::VariableDeclaration(v) = stmt else { continue };
        for d in &v.declarations {
            let Some(init) = d.init.as_ref() else { continue };
            let Expression::StaticMemberExpression(m) = unwrap_expr(init) else { continue };
            if m.property.name.as_str() == "value"
                && ctx.expr_sym(&m.object) == Some(res_sym)
                && let Some(binding) = extract_pattern_binding(&d.id, kind)
            {
                return binding;
            }
        }
    }
    match kind {
        CollectionKind::Set => PairOrSingle::Single(ElemRef::IterValue { iter_result: res_sym, tuple_idx: None }),
        CollectionKind::Map => PairOrSingle::Pair {
            key: ElemRef::IterValue { iter_result: res_sym, tuple_idx: Some(0) },
            val: ElemRef::IterValue { iter_result: res_sym, tuple_idx: Some(1) },
        },
    }
}

fn match_branch_exits_search(stmts: &[&Statement<'_>], outer_label: Option<&str>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::BreakStatement(_) | Statement::ReturnStatement(_) => return true,
            Statement::ContinueStatement(c) => {
                if outer_label.is_some() && c.label.as_ref().map(|l| l.name.as_str()) == outer_label {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                let inner: Vec<&Statement<'_>> = b.body.iter().collect();
                if match_branch_exits_search(&inner, outer_label) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn contains_return_bool(stmts: &[Statement<'_>], expected: bool) -> bool {
    for s in stmts {
        if returns_bool_literal(s, expected) {
            return true;
        }
        match s {
            Statement::IfStatement(i) => {
                if contains_return_bool(stmt_slice(&i.consequent), expected) {
                    return true;
                }
                if let Some(alt) = i.alternate.as_ref()
                    && contains_return_bool(stmt_slice(alt), expected)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if contains_return_bool(&b.body, expected) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn returns_bool_literal(stmt: &Statement<'_>, expected: bool) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => {
            matches!(r.argument.as_ref().map(unwrap_expr), Some(Expression::BooleanLiteral(b)) if b.value == expected)
        }
        Statement::BlockStatement(b) => b.body.iter().any(|s| returns_bool_literal(s, expected)),
        _ => false,
    }
}

fn stmt_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    }
}

fn static_member_call<'a>(call: &'a CallExpression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        _ => None,
    }
}

fn matches_pair_syms(ctx: &FileCtx<'_>, e0: &Expression<'_>, e1: &Expression<'_>, a: SymbolId, b: SymbolId) -> bool {
    let s0 = ctx.expr_sym(e0);
    let s1 = ctx.expr_sym(e1);
    (s0 == Some(a) && s1 == Some(b)) || (s0 == Some(b) && s1 == Some(a))
}

fn exact_small_int(expr: &Expression<'_>) -> Option<u8> {
    if let Expression::NumericLiteral(n) = unwrap_expr(expr)
        && n.value.fract() == 0.0
        && (0.0..=16.0).contains(&n.value)
    {
        return Some(n.value as u8);
    }
    None
}

fn is_neg_one(expr: &Expression<'_>) -> bool {
    let Expression::UnaryExpression(u) = unwrap_expr(expr) else { return false };
    u.operator == UnaryOperator::UnaryNegation && exact_small_int(&u.argument) == Some(1)
}

fn dedup_reasons(reasons: &mut Vec<String>) {
    let mut seen = BTreeSet::new();
    reasons.retain(|r| seen.insert(r.clone()));
}

fn walk_if_conditions<'a>(stmt: &'a Statement<'a>, f: &mut impl FnMut(&'a Expression<'a>, Span)) {
    match stmt {
        Statement::IfStatement(i) => {
            f(&i.test, i.span);
            for s in stmt_slice(&i.consequent) {
                walk_if_conditions(s, f);
            }
            if let Some(alt) = i.alternate.as_ref() {
                for s in stmt_slice(alt) {
                    walk_if_conditions(s, f);
                }
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_if_conditions(s, f);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                walk_if_conditions(s, f);
            }
        }
        _ => {}
    }
}

fn walk_stmt_exprs<'a>(stmt: &'a Statement<'a>, f: &mut impl FnMut(&'a Expression<'a>)) {
    match stmt {
        Statement::ExpressionStatement(e) => f(&e.expression),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = r.argument.as_ref() {
                f(arg);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = d.init.as_ref() {
                    f(init);
                }
            }
        }
        Statement::IfStatement(i) => {
            f(&i.test);
            walk_stmt_exprs(&i.consequent, f);
            if let Some(alt) = i.alternate.as_ref() {
                walk_stmt_exprs(alt, f);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_stmt_exprs(s, f);
            }
        }
        Statement::ForOfStatement(fo) => {
            f(&fo.right);
            walk_stmt_exprs(&fo.body, f);
        }
        Statement::ForStatement(fs) => {
            if let Some(ForStatementInit::VariableDeclaration(v)) = &fs.init {
                for d in &v.declarations {
                    if let Some(init) = d.init.as_ref() {
                        f(init);
                    }
                }
            }
            if let Some(t) = fs.test.as_ref() {
                f(t);
            }
            if let Some(u) = fs.update.as_ref() {
                f(u);
            }
            walk_stmt_exprs(&fs.body, f);
        }
        Statement::WhileStatement(w) => {
            f(&w.test);
            walk_stmt_exprs(&w.body, f);
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                walk_stmt_exprs(s, f);
            }
            if let Some(h) = t.handler.as_ref() {
                for s in &h.body.body {
                    walk_stmt_exprs(s, f);
                }
            }
            if let Some(fin) = t.finalizer.as_ref() {
                for s in &fin.body {
                    walk_stmt_exprs(s, f);
                }
            }
        }
        Statement::LabeledStatement(l) => walk_stmt_exprs(&l.body, f),
        Statement::SwitchStatement(sw) => {
            f(&sw.discriminant);
            for case in &sw.cases {
                if let Some(t) = case.test.as_ref() {
                    f(t);
                }
                for s in &case.consequent {
                    walk_stmt_exprs(s, f);
                }
            }
        }
        _ => {}
    }
}

fn walk_expr<'a>(expr: &'a Expression<'a>, f: &mut impl FnMut(&'a Expression<'a>)) {
    f(expr);
    match expr {
        Expression::ParenthesizedExpression(p) => walk_expr(&p.expression, f),
        Expression::TSAsExpression(t) => walk_expr(&t.expression, f),
        Expression::TSTypeAssertion(t) => walk_expr(&t.expression, f),
        Expression::TSNonNullExpression(t) => walk_expr(&t.expression, f),
        Expression::TSSatisfiesExpression(t) => walk_expr(&t.expression, f),
        Expression::TSInstantiationExpression(t) => walk_expr(&t.expression, f),
        Expression::UnaryExpression(u) => walk_expr(&u.argument, f),
        Expression::BinaryExpression(b) => {
            walk_expr(&b.left, f);
            walk_expr(&b.right, f);
        }
        Expression::LogicalExpression(l) => {
            walk_expr(&l.left, f);
            walk_expr(&l.right, f);
        }
        Expression::ConditionalExpression(c) => {
            walk_expr(&c.test, f);
            walk_expr(&c.consequent, f);
            walk_expr(&c.alternate, f);
        }
        Expression::AssignmentExpression(a) => {
            walk_assign_target(&a.left, f);
            walk_expr(&a.right, f);
        }
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                walk_expr(e, f);
            }
        }
        Expression::StaticMemberExpression(m) => walk_expr(&m.object, f),
        Expression::ComputedMemberExpression(m) => {
            walk_expr(&m.object, f);
            walk_expr(&m.expression, f);
        }
        Expression::CallExpression(c) => {
            walk_expr(&c.callee, f);
            for a in &c.arguments {
                match a {
                    Argument::SpreadElement(s) => walk_expr(&s.argument, f),
                    other => {
                        if let Some(e) = other.as_expression() {
                            walk_expr(e, f);
                        }
                    }
                }
            }
        }
        Expression::NewExpression(n) => {
            walk_expr(&n.callee, f);
            for a in &n.arguments {
                if let Some(e) = a.as_expression() {
                    walk_expr(e, f);
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for el in &a.elements {
                match el {
                    ArrayExpressionElement::SpreadElement(s) => walk_expr(&s.argument, f),
                    other => {
                        if let Some(e) = other.as_expression() {
                            walk_expr(e, f);
                        }
                    }
                }
            }
        }
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                walk_expr(&call.callee, f);
                for a in &call.arguments {
                    if let Some(e) = a.as_expression() {
                        walk_expr(e, f);
                    }
                }
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => walk_expr(&m.object, f),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                walk_expr(&m.object, f);
                walk_expr(&m.expression, f);
            }
            _ => {}
        },
        _ => {}
    }
}

fn walk_assign_target<'a>(target: &'a AssignmentTarget<'a>, f: &mut impl FnMut(&'a Expression<'a>)) {
    match target {
        AssignmentTarget::StaticMemberExpression(m) => walk_expr(&m.object, f),
        AssignmentTarget::ComputedMemberExpression(m) => {
            walk_expr(&m.object, f);
            walk_expr(&m.expression, f);
        }
        AssignmentTarget::ArrayAssignmentTarget(a) => {
            for el in &a.elements {
                if let Some(AssignmentTargetMaybeDefault::ComputedMemberExpression(cm)) = el.as_assignment_target_maybe_default() {
                    walk_expr(&cm.object, f);
                    walk_expr(&cm.expression, f);
                }
            }
        }
        _ => {}
    }
}
