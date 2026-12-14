//! Front-end Oxc AST extractor for `--study scopes`: extracts ambient active-scope /
//! context-stack protocols (module-level active binding or stack array, enter/exit methods
//! or functions, predecessor-chain vs array-stack restoration strategy, optional reference
//! counts, cleanup-registration consumers, and async overlap evidence) as parser-free plain data.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, Function, FunctionBody, MethodDefinitionKind, PropertyKey, SimpleAssignmentTarget, Statement,
    UnaryOperator, UpdateOperator, VariableDeclaration, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_span::{SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorageKind {
    PredecessorChain,
    ArrayStack,
}

impl StorageKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::PredecessorChain => "predecessor-pointer chain",
            Self::ArrayStack => "explicit array stack",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefCountKind {
    None,
    Guarded,
    UnguardedReentry,
}

impl RefCountKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::None => "none (single-activation)",
            Self::Guarded => "ref-counted (0->1 enter, 1->0 exit)",
            Self::UnguardedReentry => "ref-counted with unguarded re-entry overwrite",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExitStrategy {
    UnconditionalRestore,
    SplicePredecessorChain,
    StackTopOnlyGuarded,
    ArrayStackSplice,
    ArrayStackPop,
    ArrayStackTopOnlyGuarded,
    Opaque { reason: String },
}

impl ExitStrategy {
    pub fn id(&self) -> &'static str {
        match self {
            Self::UnconditionalRestore => "unconditional_restore",
            Self::SplicePredecessorChain => "splice_predecessor_chain",
            Self::StackTopOnlyGuarded => "stack_top_only_guarded",
            Self::ArrayStackSplice => "array_stack_splice",
            Self::ArrayStackPop => "array_stack_pop",
            Self::ArrayStackTopOnlyGuarded => "array_stack_top_only_guarded",
            Self::Opaque { .. } => "opaque",
        }
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::UnconditionalRestore => "unconditional restore (active = this.prev)",
            Self::SplicePredecessorChain => "predecessor-chain splice on non-current exit",
            Self::StackTopOnlyGuarded => "stack-top-only guard (skips non-current unlink)",
            Self::ArrayStackSplice => "array-stack splice by identity",
            Self::ArrayStackPop => "unconditional array stack.pop()",
            Self::ArrayStackTopOnlyGuarded => "array-stack top-only pop guard",
            Self::Opaque { .. } => "opaque external/dynamic restoration",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OverlapEvidence {
    pub path: String,
    pub digest: String,
    pub caller_name: String,
    pub mechanism: String,
    pub site: ScopeSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeProtocolIr {
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub owner_name: String,
    pub active_var: String,
    pub stack_var: Option<String>,
    pub prev_prop: Option<String>,
    pub enter_name: String,
    pub exit_name: String,
    pub storage: StorageKind,
    pub ref_counted: RefCountKind,
    pub clears_prev_on_exit: bool,
    pub exit_strategy: ExitStrategy,
    pub binding_site: ScopeSite,
    pub enter_site: ScopeSite,
    pub exit_site: ScopeSite,
    pub consumer_name: Option<String>,
    pub consumer_site: Option<ScopeSite>,
    pub getter_name: Option<String>,
    pub stop_site: Option<ScopeSite>,
    pub overlap_evidence: Vec<OverlapEvidence>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ScopeProgramIr {
    pub protocols: Vec<ScopeProtocolIr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TargetMatcher {
    This { aliases: Vec<String> },
    Ident(String),
}

impl TargetMatcher {
    fn matches(&self, expr: &Expression<'_>) -> bool {
        let e = unwrap_expr(expr);
        match self {
            Self::This { aliases } => match e {
                Expression::ThisExpression(_) => true,
                Expression::Identifier(id) => aliases.iter().any(|a| a == id.name.as_str()),
                _ => false,
            },
            Self::Ident(name) => matches!(e, Expression::Identifier(id) if id.name.as_str() == name),
        }
    }

    fn member_prop<'a>(&self, expr: &'a Expression<'a>) -> Option<&'a str> {
        let e = unwrap_expr(expr);
        match e {
            Expression::StaticMemberExpression(m) if self.matches(&m.object) => Some(m.property.name.as_str()),
            Expression::LogicalExpression(l) if is_nullish_lit(&l.right) => self.member_prop(&l.left),
            _ => None,
        }
    }

    fn target_member_prop<'a>(&self, target: &'a AssignmentTarget<'a>) -> Option<&'a str> {
        match target {
            AssignmentTarget::StaticMemberExpression(m) if self.matches(&m.object) => Some(m.property.name.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
struct ModuleBindings {
    active_vars: BTreeMap<String, Span>,
    stack_vars: BTreeMap<String, Span>,
    getters: BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
struct EnterInfo {
    name: String,
    span: Span,
    active_var: Option<String>,
    stack_var: Option<String>,
    prev_prop: Option<String>,
    storage: StorageKind,
    ref_counted: RefCountKind,
    opaque_reason: Option<String>,
}

#[derive(Debug, Clone)]
struct ExitInfo {
    name: String,
    span: Span,
    active_var: Option<String>,
    stack_var: Option<String>,
    prev_prop: Option<String>,
    strategy: ExitStrategy,
    clears_prev_on_exit: bool,
    has_refcount_guard: bool,
}

#[derive(Debug, Clone)]
struct ConsumerInfo {
    name: String,
    target_var: String,
    span: Span,
    cleanup_prop: Option<String>,
}

/// Extracts all ambient active-scope / context-stack protocols from `program` deterministically.
pub fn extract_program(program: &Program) -> ScopeProgramIr {
    let mut source_files: Vec<(FileId, &str, &str)> = Vec::new();
    let mut text_by_id: BTreeMap<FileId, (&str, &str)> = BTreeMap::new();
    for (id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        source_files.push((id, file.path.as_str(), text));
        text_by_id.insert(id, (file.path.as_str(), text));
    }

    let mut protocols = Vec::new();
    let mut protocol_file_ids: Vec<(usize, FileId)> = Vec::new();

    for &(id, path, text) in &source_files {
        if !looks_like_scope_candidate(text) {
            continue;
        }
        let extracted = extract_file_protocols(path, text);
        for proto in extracted {
            let idx = protocols.len();
            protocols.push(proto);
            protocol_file_ids.push((idx, id));
        }
    }

    if protocols.is_empty() {
        return ScopeProgramIr::default();
    }

    // Build reverse import map: target FileId -> importing FileIds (up to 2 hops).
    let mut reverse_imports: BTreeMap<FileId, BTreeSet<FileId>> = BTreeMap::new();
    for &(fid, _, _) in &source_files {
        for (_, target, _) in program.imports.of(fid) {
            reverse_imports.entry(target).or_default().insert(fid);
        }
    }

    // Enrich each protocol with cross-file cleanup consumers (if missing locally) and async overlap evidence.
    for (proto_idx, def_fid) in protocol_file_ids {
        let mut candidate_fids: BTreeSet<FileId> = BTreeSet::new();
        candidate_fids.insert(def_fid);
        if let Some(importers) = reverse_imports.get(&def_fid) {
            for &imp in importers {
                candidate_fids.insert(imp);
                if let Some(hop2) = reverse_imports.get(&imp) {
                    candidate_fids.extend(hop2.iter().copied());
                }
            }
        }

        let proto = &mut protocols[proto_idx];
        let mut tracked_symbols: BTreeSet<String> = BTreeSet::new();
        tracked_symbols.insert(proto.active_var.clone());
        if let Some(sv) = &proto.stack_var {
            tracked_symbols.insert(sv.clone());
        }
        if let Some(gn) = &proto.getter_name {
            tracked_symbols.insert(gn.clone());
        }
        tracked_symbols.insert(proto.enter_name.clone());
        tracked_symbols.insert(proto.exit_name.clone());
        if !proto.owner_name.contains(' ') {
            tracked_symbols.insert(proto.owner_name.clone());
        }

        let mut overlaps: Vec<OverlapEvidence> = Vec::new();
        for fid in candidate_fids {
            let Some(&(cpath, ctext)) = text_by_id.get(&fid) else { continue };
            if fid != def_fid
                && proto.consumer_site.is_none()
                && let Some(consumer) = find_cross_file_consumer(cpath, ctext, proto)
            {
                proto.consumer_name = Some(consumer.0);
                proto.consumer_site = Some(consumer.1);
            }
            if looks_like_async_overlap_file(ctext) {
                overlaps.extend(extract_overlap_evidence(cpath, ctext, proto, &tracked_symbols));
            }
        }
        overlaps.sort_by(|a, b| {
            a.path
                .cmp(&b.path)
                .then_with(|| a.site.line.cmp(&b.site.line))
                .then_with(|| a.site.column.cmp(&b.site.column))
                .then_with(|| a.caller_name.cmp(&b.caller_name))
        });
        overlaps.dedup_by(|a, b| a.path == b.path && a.site.line == b.site.line && a.caller_name == b.caller_name);
        overlaps.truncate(4);
        proto.overlap_evidence = overlaps;
    }

    protocols.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.binding_site.line.cmp(&b.binding_site.line))
            .then_with(|| a.active_var.cmp(&b.active_var))
            .then_with(|| a.owner_name.cmp(&b.owner_name))
    });

    ScopeProgramIr { protocols }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_scope_candidate(text: &str) -> bool {
    let has_binding = text.contains("let ") || text.contains(".push(");
    let has_callable = text.contains("class ") || text.contains("function ") || text.contains("=>");
    has_binding && has_callable
}

fn looks_like_async_overlap_file(text: &str) -> bool {
    text.contains("async ")
        || text.contains("await ")
        || text.contains(".then(")
        || text.contains(".finally(")
        || text.contains("Promise")
        || text.contains("queueMicrotask")
        || text.contains("setTimeout")
}

fn extract_file_protocols(path: &str, text: &str) -> Vec<ScopeProtocolIr> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));

    let mut bindings = collect_module_bindings(&parsed.program.body);
    if bindings.active_vars.is_empty() && bindings.stack_vars.is_empty() {
        return Vec::new();
    }

    collect_getters(&parsed.program.body, &mut bindings);
    let consumers = collect_consumers(&parsed.program.body, &bindings);

    let mut out = Vec::new();
    let mut claimed_vars: BTreeSet<String> = BTreeSet::new();

    // 1. Class-based scope managers (`class Foo { on() ... off() ... }`).
    for stmt in &parsed.program.body {
        for (class_name, class) in extract_classes_from_stmt(stmt) {
            let class_protos = extract_class_protocols(path, text, &lines, &digest, &class_name, class, &bindings, &consumers);
            for p in class_protos {
                claimed_vars.insert(p.active_var.clone());
                if let Some(sv) = &p.stack_var {
                    claimed_vars.insert(sv.clone());
                }
                out.push(p);
            }
        }
    }

    // 2. Function-pair scope managers (`function enter(s) { ... } function exit(s) { ... }`).
    let fn_protos =
        extract_function_pair_protocols(path, text, &lines, &digest, &parsed.program.body, &bindings, &consumers, &claimed_vars);
    out.extend(fn_protos);

    out
}

fn collect_module_bindings(stmts: &[Statement<'_>]) -> ModuleBindings {
    let mut active_vars = BTreeMap::new();
    let mut stack_vars = BTreeMap::new();
    for stmt in stmts {
        let decl = match stmt {
            Statement::VariableDeclaration(v) => Some(v.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(v) => Some(v.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(v) = decl else { continue };
        for declarator in &v.declarations {
            let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
            let name = id.name.as_str().to_string();
            let is_empty_array = declarator
                .init
                .as_ref()
                .is_some_and(|init| matches!(unwrap_expr(init), Expression::ArrayExpression(arr) if arr.elements.is_empty()));
            if is_empty_array {
                stack_vars.insert(name, declarator.span);
            } else if matches!(v.kind, VariableDeclarationKind::Let | VariableDeclarationKind::Var) {
                let valid_active_init = declarator.init.as_ref().is_none_or(|init| is_nullish_lit(init));
                if valid_active_init {
                    active_vars.insert(name, declarator.span);
                }
            }
        }
    }
    ModuleBindings { active_vars, stack_vars, getters: BTreeMap::new() }
}

fn collect_getters(stmts: &[Statement<'_>], bindings: &mut ModuleBindings) {
    for stmt in stmts {
        for (name, body_stmts, expr_return) in top_level_callables(stmt) {
            if let Some(expr) = expr_return {
                if let Some(var) = returned_scope_var(expr, bindings) {
                    bindings.getters.insert(name, var);
                }
                continue;
            }
            if let Some(body) = body_stmts
                && body.len() == 1
                && let Statement::ReturnStatement(ret) = &body[0]
                && let Some(arg) = &ret.argument
                && let Some(var) = returned_scope_var(arg, bindings)
            {
                bindings.getters.insert(name, var);
            }
        }
    }
}

fn returned_scope_var(expr: &Expression<'_>, bindings: &ModuleBindings) -> Option<String> {
    let e = unwrap_expr(expr);
    if let Expression::Identifier(id) = e
        && bindings.active_vars.contains_key(id.name.as_str())
    {
        return Some(id.name.as_str().to_string());
    }
    if let Some(sv) = stack_top_read_var(e, &bindings.stack_vars) {
        return Some(sv);
    }
    if let Expression::ConditionalExpression(c) = e {
        return returned_scope_var(&c.consequent, bindings).or_else(|| returned_scope_var(&c.alternate, bindings));
    }
    if let Expression::LogicalExpression(l) = e {
        return returned_scope_var(&l.left, bindings);
    }
    None
}

fn stack_top_read_var(expr: &Expression<'_>, stack_vars: &BTreeMap<String, Span>) -> Option<String> {
    let e = unwrap_expr(expr);
    match e {
        Expression::ComputedMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && stack_vars.contains_key(obj.name.as_str())
            {
                return Some(obj.name.as_str().to_string());
            }
            None
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "at"
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && stack_vars.contains_key(obj.name.as_str())
            {
                return Some(obj.name.as_str().to_string());
            }
            None
        }
        Expression::LogicalExpression(l) if is_nullish_lit(&l.right) => stack_top_read_var(&l.left, stack_vars),
        Expression::ConditionalExpression(c) => {
            stack_top_read_var(&c.consequent, stack_vars).or_else(|| stack_top_read_var(&c.alternate, stack_vars))
        }
        _ => None,
    }
}

fn collect_consumers(stmts: &[Statement<'_>], bindings: &ModuleBindings) -> Vec<ConsumerInfo> {
    let mut out = Vec::new();
    for stmt in stmts {
        for (name, params, body_stmts, span) in top_level_functions_with_params(stmt) {
            let Some(first_param) = params.first() else { continue };
            let Some(body) = body_stmts else { continue };
            if let Some((target_var, cleanup_prop)) = inspect_consumer_body(body, first_param, bindings) {
                out.push(ConsumerInfo { name, target_var, span, cleanup_prop });
            }
        }
    }
    out
}

fn inspect_consumer_body(stmts: &[Statement<'_>], callback_param: &str, bindings: &ModuleBindings) -> Option<(String, Option<String>)> {
    let mut local_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut found: Option<(String, Option<String>)> = None;
    scan_consumer_stmts(stmts, callback_param, bindings, &mut local_aliases, &mut found);
    found
}

fn resolve_scope_var_expr(expr: &Expression<'_>, bindings: &ModuleBindings, local_aliases: &BTreeMap<String, String>) -> Option<String> {
    let e = unwrap_expr(expr);
    match e {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if bindings.active_vars.contains_key(name) {
                return Some(name.to_string());
            }
            if let Some(mapped) = local_aliases.get(name) {
                return Some(mapped.clone());
            }
            None
        }
        Expression::CallExpression(call) => {
            if let Expression::Identifier(callee) = unwrap_expr(&call.callee)
                && let Some(var) = bindings.getters.get(callee.name.as_str())
            {
                return Some(var.clone());
            }
            stack_top_read_var(e, &bindings.stack_vars)
        }
        _ => stack_top_read_var(e, &bindings.stack_vars),
    }
}

fn scan_consumer_stmts(
    stmts: &[Statement<'_>],
    cb_param: &str,
    bindings: &ModuleBindings,
    aliases: &mut BTreeMap<String, String>,
    found: &mut Option<(String, Option<String>)>,
) {
    for stmt in stmts {
        if found.is_some() {
            return;
        }
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && let Some(var) = resolve_scope_var_expr(init, bindings, aliases)
                    {
                        aliases.insert(id.name.as_str().to_string(), var);
                    }
                    if let Some(init) = &d.init {
                        scan_consumer_expr(init, cb_param, bindings, aliases, found);
                    }
                }
            }
            Statement::ExpressionStatement(e) => scan_consumer_expr(&e.expression, cb_param, bindings, aliases, found),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_consumer_expr(arg, cb_param, bindings, aliases, found);
                }
            }
            Statement::IfStatement(ifs) => {
                scan_consumer_stmt(&ifs.consequent, cb_param, bindings, aliases, found);
                if let Some(alt) = &ifs.alternate {
                    scan_consumer_stmt(alt, cb_param, bindings, aliases, found);
                }
            }
            Statement::BlockStatement(b) => scan_consumer_stmts(&b.body, cb_param, bindings, aliases, found),
            Statement::TryStatement(t) => {
                scan_consumer_stmts(&t.block.body, cb_param, bindings, aliases, found);
                if let Some(h) = &t.handler {
                    scan_consumer_stmts(&h.body.body, cb_param, bindings, aliases, found);
                }
                if let Some(f) = &t.finalizer {
                    scan_consumer_stmts(&f.body, cb_param, bindings, aliases, found);
                }
            }
            _ => {}
        }
    }
}

fn scan_consumer_stmt(
    stmt: &Statement<'_>,
    cb_param: &str,
    bindings: &ModuleBindings,
    aliases: &mut BTreeMap<String, String>,
    found: &mut Option<(String, Option<String>)>,
) {
    scan_consumer_stmts(std::slice::from_ref(stmt), cb_param, bindings, aliases, found);
}

fn scan_consumer_expr(
    expr: &Expression<'_>,
    cb_param: &str,
    bindings: &ModuleBindings,
    aliases: &mut BTreeMap<String, String>,
    found: &mut Option<(String, Option<String>)>,
) {
    if found.is_some() {
        return;
    }
    let e = unwrap_expr(expr);
    match e {
        Expression::CallExpression(call) => {
            let passes_cb = call.arguments.iter().any(|arg| expr_mentions_ident_arg(arg, cb_param));
            if passes_cb && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                if let Expression::StaticMemberExpression(inner) = unwrap_expr(&m.object)
                    && let Some(var) = resolve_scope_var_expr(&inner.object, bindings, aliases)
                {
                    *found = Some((var, Some(inner.property.name.as_str().to_string())));
                    return;
                }
                if let Some(var) = resolve_scope_var_expr(&m.object, bindings, aliases) {
                    *found = Some((var, Some(m.property.name.as_str().to_string())));
                    return;
                }
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_consumer_expr(ae, cb_param, bindings, aliases, found);
                }
            }
        }
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression {
                let passes_cb = call.arguments.iter().any(|arg| expr_mentions_ident_arg(arg, cb_param));
                if passes_cb && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                    if let Expression::StaticMemberExpression(inner) = unwrap_expr(&m.object)
                        && let Some(var) = resolve_scope_var_expr(&inner.object, bindings, aliases)
                    {
                        *found = Some((var, Some(inner.property.name.as_str().to_string())));
                        return;
                    }
                    if let Some(var) = resolve_scope_var_expr(&m.object, bindings, aliases) {
                        *found = Some((var, Some(m.property.name.as_str().to_string())));
                    }
                }
            }
        }
        Expression::LogicalExpression(l) => {
            scan_consumer_expr(&l.left, cb_param, bindings, aliases, found);
            scan_consumer_expr(&l.right, cb_param, bindings, aliases, found);
        }
        Expression::ConditionalExpression(c) => {
            scan_consumer_expr(&c.consequent, cb_param, bindings, aliases, found);
            scan_consumer_expr(&c.alternate, cb_param, bindings, aliases, found);
        }
        Expression::SequenceExpression(s) => {
            for item in &s.expressions {
                scan_consumer_expr(item, cb_param, bindings, aliases, found);
            }
        }
        _ => {}
    }
}

fn expr_mentions_ident_arg(arg: &Argument<'_>, name: &str) -> bool {
    arg.as_expression().is_some_and(|e| expr_mentions_ident(e, name))
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    let e = unwrap_expr(expr);
    match e {
        Expression::Identifier(id) => id.name.as_str() == name,
        Expression::CallExpression(c) => {
            expr_mentions_ident(&c.callee, name) || c.arguments.iter().any(|a| expr_mentions_ident_arg(a, name))
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(body) => match body.statements.first() {
                Some(Statement::ExpressionStatement(es)) => expr_mentions_ident(&es.expression, name),
                Some(Statement::ReturnStatement(r)) => r.argument.as_ref().is_some_and(|e| expr_mentions_ident(e, name)),
                _ => false,
            },
            other => other.as_expression().is_some_and(|expr| expr_mentions_ident(expr, name)),
        },
        _ => false,
    }
}

fn extract_classes_from_stmt<'a>(stmt: &'a Statement<'a>) -> Vec<(String, &'a Class<'a>)> {
    let mut out = Vec::new();
    match stmt {
        Statement::ClassDeclaration(c) => {
            let name = c.id.as_ref().map_or_else(|| "AnonymousScope".to_string(), |id| id.name.as_str().to_string());
            out.push((name, c.as_ref()));
        }
        Statement::ExportDeclaration(e) => {
            if let Declaration::ClassDeclaration(c) = &e.declaration {
                let name = c.id.as_ref().map_or_else(|| "AnonymousScope".to_string(), |id| id.name.as_str().to_string());
                out.push((name, c.as_ref()));
            }
        }
        Statement::ExportDefaultDeclaration(e) => {
            if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &e.declaration {
                let name = c.id.as_ref().map_or_else(|| "DefaultScope".to_string(), |id| id.name.as_str().to_string());
                out.push((name, c.as_ref()));
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && let Expression::ClassExpression(c) = unwrap_expr(init)
                {
                    out.push((id.name.as_str().to_string(), c.as_ref()));
                }
            }
        }
        _ => {}
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn extract_class_protocols(
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    class_name: &str,
    class: &Class<'_>,
    bindings: &ModuleBindings,
    consumers: &[ConsumerInfo],
) -> Vec<ScopeProtocolIr> {
    let mut enters: Vec<EnterInfo> = Vec::new();
    let mut exits: Vec<ExitInfo> = Vec::new();
    let mut method_bodies: Vec<(String, Span, &[Statement<'_>])> = Vec::new();

    for elem in &class.body.body {
        let (method_name, span, body_stmts) = match elem {
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Method => {
                let Some(name) = property_key_name(&m.key) else { continue };
                let Some(body) = &m.value.body else { continue };
                (name, m.span, body.statements.as_slice())
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(name) = property_key_name(&p.key) else { continue };
                let Some(val) = &p.value else { continue };
                match unwrap_expr(val) {
                    Expression::ArrowFunctionExpression(a) => match &a.body {
                        ArrowFunctionBody::FunctionBody(body) => (name, p.span, body.statements.as_slice()),
                        _ => continue,
                    },
                    Expression::FunctionExpression(f) => {
                        let Some(body) = &f.body else { continue };
                        (name, p.span, body.statements.as_slice())
                    }
                    _ => continue,
                }
            }
            _ => continue,
        };
        method_bodies.push((method_name.clone(), span, body_stmts));
        let aliases = collect_this_aliases(body_stmts);
        let target = TargetMatcher::This { aliases };

        if is_lexical_try_finally_run(body_stmts, &target, bindings) {
            continue;
        }

        if let Some(enter) = analyze_enter(&method_name, span, body_stmts, &target, bindings) {
            enters.push(enter);
            continue;
        }
        if let Some(exit) = analyze_exit(&method_name, span, body_stmts, &target, bindings) {
            exits.push(exit);
        }
    }

    let mut out = Vec::new();
    for enter in &enters {
        let primary_var = enter.active_var.as_deref().or(enter.stack_var.as_deref());
        let Some(primary_var) = primary_var else { continue };

        let matching_exit = exits.iter().find(|ex| {
            ex.name != enter.name
                && ((enter.active_var.is_some() && ex.active_var == enter.active_var)
                    || (enter.stack_var.is_some() && ex.stack_var == enter.stack_var))
        });
        let Some(exit) = matching_exit else { continue };

        let consumer = consumers.iter().find(|c| {
            c.target_var == primary_var
                || enter.active_var.as_deref() == Some(c.target_var.as_str())
                || enter.stack_var.as_deref() == Some(c.target_var.as_str())
        });
        let getter_name = bindings
            .getters
            .iter()
            .find(|(_, v)| {
                v.as_str() == primary_var
                    || enter.active_var.as_deref() == Some(v.as_str())
                    || enter.stack_var.as_deref() == Some(v.as_str())
            })
            .map(|(k, _)| k.clone());

        let stop_site = find_stop_method(path, text, lines, &method_bodies, &exit.name, consumer.and_then(|c| c.cleanup_prop.as_deref()));

        if consumer.is_none() && (getter_name.is_none() || stop_site.is_none()) {
            continue;
        }

        let binding_span =
            bindings.active_vars.get(primary_var).or_else(|| bindings.stack_vars.get(primary_var)).copied().unwrap_or(enter.span);

        let effective_strategy =
            if let Some(reason) = &enter.opaque_reason { ExitStrategy::Opaque { reason: reason.clone() } } else { exit.strategy.clone() };

        let ref_counted =
            if enter.ref_counted == RefCountKind::Guarded && !exit.has_refcount_guard { RefCountKind::None } else { enter.ref_counted };

        let prev_prop = enter.prev_prop.clone().or_else(|| exit.prev_prop.clone());
        let active_var = enter.active_var.clone().unwrap_or_else(|| primary_var.to_string());
        let stack_var = enter.stack_var.clone().or_else(|| exit.stack_var.clone());

        let key = format!("{path}::{class_name}::{active_var}");
        out.push(ScopeProtocolIr {
            key,
            path: path.to_string(),
            source_digest: digest.to_string(),
            owner_name: class_name.to_string(),
            active_var,
            stack_var,
            prev_prop,
            enter_name: enter.name.clone(),
            exit_name: exit.name.clone(),
            storage: enter.storage,
            ref_counted,
            clears_prev_on_exit: exit.clears_prev_on_exit,
            exit_strategy: effective_strategy,
            binding_site: make_site(path, text, lines, binding_span, "ambient active-scope binding"),
            enter_site: make_site(path, text, lines, enter.span, &format!("scope activation ({class_name}.{})", enter.name)),
            exit_site: make_site(path, text, lines, exit.span, &format!("scope deactivation ({class_name}.{})", exit.name)),
            consumer_name: consumer.map(|c| c.name.clone()),
            consumer_site: consumer.map(|c| make_site(path, text, lines, c.span, &format!("cleanup registration ({})", c.name))),
            getter_name,
            stop_site,
            overlap_evidence: Vec::new(),
        });
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn extract_function_pair_protocols(
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    stmts: &[Statement<'_>],
    bindings: &ModuleBindings,
    consumers: &[ConsumerInfo],
    claimed_vars: &BTreeSet<String>,
) -> Vec<ScopeProtocolIr> {
    let mut enters: Vec<EnterInfo> = Vec::new();
    let mut exits: Vec<ExitInfo> = Vec::new();

    for stmt in stmts {
        for (fn_name, params, body_stmts, span) in top_level_functions_with_params(stmt) {
            let Some(first_param) = params.first() else { continue };
            let Some(body) = body_stmts else { continue };
            let target = TargetMatcher::Ident(first_param.clone());
            if is_lexical_try_finally_run(body, &target, bindings) {
                continue;
            }
            if let Some(enter) = analyze_enter(&fn_name, span, body, &target, bindings) {
                enters.push(enter);
                continue;
            }
            if let Some(exit) = analyze_exit(&fn_name, span, body, &target, bindings) {
                exits.push(exit);
            }
        }
    }

    let mut out = Vec::new();
    for enter in &enters {
        let Some(primary_var) = enter.active_var.as_deref().or(enter.stack_var.as_deref()) else { continue };
        if claimed_vars.contains(primary_var) {
            continue;
        }
        let matching_exit = exits.iter().find(|ex| {
            ex.name != enter.name
                && ((enter.active_var.is_some() && ex.active_var == enter.active_var)
                    || (enter.stack_var.is_some() && ex.stack_var == enter.stack_var))
        });
        let Some(exit) = matching_exit else { continue };

        let consumer = consumers.iter().find(|c| {
            c.target_var == primary_var
                || enter.active_var.as_deref() == Some(c.target_var.as_str())
                || enter.stack_var.as_deref() == Some(c.target_var.as_str())
        });
        let getter_name = bindings
            .getters
            .iter()
            .find(|(_, v)| {
                v.as_str() == primary_var
                    || enter.active_var.as_deref() == Some(v.as_str())
                    || enter.stack_var.as_deref() == Some(v.as_str())
            })
            .map(|(k, _)| k.clone());

        if consumer.is_none() && getter_name.is_none() {
            continue;
        }

        let binding_span =
            bindings.active_vars.get(primary_var).or_else(|| bindings.stack_vars.get(primary_var)).copied().unwrap_or(enter.span);

        let owner_name = format!("{} / {}", enter.name, exit.name);
        let active_var = enter.active_var.clone().unwrap_or_else(|| primary_var.to_string());
        let stack_var = enter.stack_var.clone().or_else(|| exit.stack_var.clone());
        let effective_strategy =
            if let Some(reason) = &enter.opaque_reason { ExitStrategy::Opaque { reason: reason.clone() } } else { exit.strategy.clone() };

        out.push(ScopeProtocolIr {
            key: format!("{path}::{owner_name}::{active_var}"),
            path: path.to_string(),
            source_digest: digest.to_string(),
            owner_name,
            active_var,
            stack_var,
            prev_prop: enter.prev_prop.clone().or_else(|| exit.prev_prop.clone()),
            enter_name: enter.name.clone(),
            exit_name: exit.name.clone(),
            storage: enter.storage,
            ref_counted: enter.ref_counted,
            clears_prev_on_exit: exit.clears_prev_on_exit,
            exit_strategy: effective_strategy,
            binding_site: make_site(path, text, lines, binding_span, "ambient active-scope binding"),
            enter_site: make_site(path, text, lines, enter.span, &format!("scope activation ({})", enter.name)),
            exit_site: make_site(path, text, lines, exit.span, &format!("scope deactivation ({})", exit.name)),
            consumer_name: consumer.map(|c| c.name.clone()),
            consumer_site: consumer.map(|c| make_site(path, text, lines, c.span, &format!("cleanup registration ({})", c.name))),
            getter_name,
            stop_site: None,
            overlap_evidence: Vec::new(),
        });
    }
    out
}

fn find_stop_method(
    path: &str,
    text: &str,
    lines: &LineIndex,
    methods: &[(String, Span, &[Statement<'_>])],
    exit_name: &str,
    cleanup_prop: Option<&str>,
) -> Option<ScopeSite> {
    for (name, span, body) in methods {
        if name == exit_name {
            continue;
        }
        if body_invokes_cleanup_collection(body, cleanup_prop) {
            return Some(make_site(path, text, lines, *span, &format!("scope disposal ({name})")));
        }
    }
    None
}

fn body_invokes_cleanup_collection(stmts: &[Statement<'_>], cleanup_prop: Option<&str>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ForStatement(f) => {
                if stmt_invokes_cleanup_collection(&f.body, cleanup_prop) {
                    return true;
                }
            }
            Statement::ForOfStatement(f) => {
                if let Expression::StaticMemberExpression(m) = unwrap_expr(&f.right)
                    && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                    && cleanup_prop.is_none_or(|p| m.property.name.as_str() == p)
                {
                    return true;
                }
                if stmt_invokes_cleanup_collection(&f.body, cleanup_prop) {
                    return true;
                }
            }
            Statement::WhileStatement(w) => {
                if stmt_invokes_cleanup_collection(&w.body, cleanup_prop) {
                    return true;
                }
            }
            Statement::IfStatement(ifs) => {
                if stmt_invokes_cleanup_collection(&ifs.consequent, cleanup_prop)
                    || ifs.alternate.as_ref().is_some_and(|a| stmt_invokes_cleanup_collection(a, cleanup_prop))
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if body_invokes_cleanup_collection(&b.body, cleanup_prop) {
                    return true;
                }
            }
            Statement::ExpressionStatement(es) if expr_invokes_this_collection(&es.expression, cleanup_prop) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmt_invokes_cleanup_collection(stmt: &Statement<'_>, cleanup_prop: Option<&str>) -> bool {
    body_invokes_cleanup_collection(std::slice::from_ref(stmt), cleanup_prop)
}

fn expr_invokes_this_collection(expr: &Expression<'_>, cleanup_prop: Option<&str>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    match unwrap_expr(&call.callee) {
        Expression::ComputedMemberExpression(cm) => {
            matches!(unwrap_expr(&cm.object), Expression::StaticMemberExpression(sm)
                if matches!(unwrap_expr(&sm.object), Expression::ThisExpression(_))
                    && cleanup_prop.is_none_or(|p| sm.property.name.as_str() == p))
        }
        Expression::StaticMemberExpression(sm) => {
            matches!(sm.property.name.as_str(), "forEach" | "splice" | "clear")
                && matches!(unwrap_expr(&sm.object), Expression::StaticMemberExpression(inner)
                    if matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_))
                        && cleanup_prop.is_none_or(|p| inner.property.name.as_str() == p))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Lexical try/finally run(fn) detector (excluded from enter/exit)
// ---------------------------------------------------------------------------

fn is_lexical_try_finally_run(stmts: &[Statement<'_>], target: &TargetMatcher, bindings: &ModuleBindings) -> bool {
    let mut local_saved: BTreeMap<String, String> = BTreeMap::new();
    check_lexical_try_finally(stmts, target, bindings, &mut local_saved)
}

fn check_lexical_try_finally(
    stmts: &[Statement<'_>],
    target: &TargetMatcher,
    bindings: &ModuleBindings,
    local_saved: &mut BTreeMap<String, String>,
) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && let Expression::Identifier(rhs) = unwrap_expr(init)
                        && bindings.active_vars.contains_key(rhs.name.as_str())
                    {
                        local_saved.insert(id.name.as_str().to_string(), rhs.name.as_str().to_string());
                    }
                }
            }
            Statement::TryStatement(t) => {
                if let Some(fin) = &t.finalizer {
                    let sets_in_try = block_assigns_active_to_target(&t.block.body, target, bindings);
                    let restores_in_fin = block_restores_active_from_locals(&fin.body, local_saved);
                    if sets_in_try && restores_in_fin {
                        return true;
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                if check_lexical_try_finally(std::slice::from_ref(&ifs.consequent), target, bindings, local_saved) {
                    return true;
                }
                if let Some(alt) = &ifs.alternate
                    && check_lexical_try_finally(std::slice::from_ref(alt), target, bindings, local_saved)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if check_lexical_try_finally(&b.body, target, bindings, local_saved) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn block_assigns_active_to_target(stmts: &[Statement<'_>], target: &TargetMatcher, bindings: &ModuleBindings) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(e) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
                    && a.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &a.left
                    && bindings.active_vars.contains_key(lhs.name.as_str())
                    && target.matches(&a.right)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if block_assigns_active_to_target(&b.body, target, bindings) => return true,
            _ => {}
        }
    }
    false
}

fn block_restores_active_from_locals(stmts: &[Statement<'_>], local_saved: &BTreeMap<String, String>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(e) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
                    && a.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &a.left
                    && let Expression::Identifier(rhs) = unwrap_expr(&a.right)
                    && local_saved.get(rhs.name.as_str()).is_some_and(|v| v == lhs.name.as_str())
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if block_restores_active_from_locals(&b.body, local_saved) => return true,
            _ => {}
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Enter analysis
// ---------------------------------------------------------------------------

#[derive(Default)]
struct EnterScan {
    saved_prev: Option<(String, String)>,
    set_active: Option<String>,
    pushed_stack: Option<String>,
    guarded_by_refcount: bool,
    has_any_refcount_inc: bool,
    opaque_reason: Option<String>,
}

fn analyze_enter(name: &str, span: Span, stmts: &[Statement<'_>], target: &TargetMatcher, bindings: &ModuleBindings) -> Option<EnterInfo> {
    let mut scan = EnterScan::default();
    scan_enter_stmts(stmts, target, bindings, false, &mut scan);

    if let Some(stack_var) = scan.pushed_stack {
        let ref_counted = if scan.guarded_by_refcount {
            RefCountKind::Guarded
        } else if scan.has_any_refcount_inc {
            RefCountKind::UnguardedReentry
        } else {
            RefCountKind::None
        };
        return Some(EnterInfo {
            name: name.to_string(),
            span,
            active_var: scan.set_active,
            stack_var: Some(stack_var),
            prev_prop: None,
            storage: StorageKind::ArrayStack,
            ref_counted,
            opaque_reason: scan.opaque_reason,
        });
    }

    if let (Some((prev_prop, saved_var)), Some(set_var)) = (scan.saved_prev, scan.set_active)
        && saved_var == set_var
    {
        let ref_counted = if scan.guarded_by_refcount {
            RefCountKind::Guarded
        } else if scan.has_any_refcount_inc {
            RefCountKind::UnguardedReentry
        } else {
            RefCountKind::None
        };
        return Some(EnterInfo {
            name: name.to_string(),
            span,
            active_var: Some(set_var),
            stack_var: None,
            prev_prop: Some(prev_prop),
            storage: StorageKind::PredecessorChain,
            ref_counted,
            opaque_reason: scan.opaque_reason,
        });
    }

    None
}

fn scan_enter_stmts(
    stmts: &[Statement<'_>],
    target: &TargetMatcher,
    bindings: &ModuleBindings,
    in_refcount_guard: bool,
    scan: &mut EnterScan,
) {
    let mut early_return_guarded = in_refcount_guard;
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                let is_rc_test = is_refcount_enter_guard(&ifs.test, target);
                if expr_has_refcount_inc(&ifs.test, target) {
                    scan.has_any_refcount_inc = true;
                }
                if is_refcount_skip_early_return(&ifs.test, &ifs.consequent, target) {
                    scan.has_any_refcount_inc = true;
                    early_return_guarded = true;
                    continue;
                }
                scan_enter_stmts(std::slice::from_ref(&ifs.consequent), target, bindings, early_return_guarded || is_rc_test, scan);
                if let Some(alt) = &ifs.alternate {
                    scan_enter_stmts(std::slice::from_ref(alt), target, bindings, early_return_guarded, scan);
                }
            }
            Statement::BlockStatement(b) => {
                scan_enter_stmts(&b.body, target, bindings, early_return_guarded, scan);
            }
            Statement::ExpressionStatement(e) => {
                scan_enter_expr(&e.expression, target, bindings, early_return_guarded, scan);
            }
            _ => {}
        }
    }
}

fn scan_enter_expr(
    expr: &Expression<'_>,
    target: &TargetMatcher,
    bindings: &ModuleBindings,
    in_refcount_guard: bool,
    scan: &mut EnterScan,
) {
    let e = unwrap_expr(expr);
    match e {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
            if is_target_member_simple(&u.argument, target) {
                scan.has_any_refcount_inc = true;
            }
        }
        Expression::AssignmentExpression(a) => {
            if matches!(a.operator, AssignmentOperator::Addition) && target.target_member_prop(&a.left).is_some() {
                scan.has_any_refcount_inc = true;
            }
            if a.operator == AssignmentOperator::Assign {
                if let Some(prev_prop) = target.target_member_prop(&a.left)
                    && let Expression::Identifier(rhs) = unwrap_expr(&a.right)
                    && bindings.active_vars.contains_key(rhs.name.as_str())
                {
                    scan.saved_prev = Some((prev_prop.to_string(), rhs.name.as_str().to_string()));
                    if in_refcount_guard {
                        scan.guarded_by_refcount = true;
                    }
                }
                if let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &a.left
                    && bindings.active_vars.contains_key(lhs.name.as_str())
                {
                    if target.matches(&a.right) {
                        scan.set_active = Some(lhs.name.as_str().to_string());
                        if in_refcount_guard {
                            scan.guarded_by_refcount = true;
                        }
                    } else if is_opaque_rhs_expr(&a.right) {
                        scan.opaque_reason = Some(format!("active scope `{}` assigned from opaque expression", lhs.name));
                    }
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "push"
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && bindings.stack_vars.contains_key(obj.name.as_str())
                && call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| target.matches(a))
            {
                scan.pushed_stack = Some(obj.name.as_str().to_string());
                if in_refcount_guard {
                    scan.guarded_by_refcount = true;
                }
            }
        }
        Expression::SequenceExpression(s) => {
            for item in &s.expressions {
                scan_enter_expr(item, target, bindings, in_refcount_guard, scan);
            }
        }
        _ => {}
    }
}

fn is_target_member_simple(arg: &SimpleAssignmentTarget<'_>, target: &TargetMatcher) -> bool {
    matches!(arg, SimpleAssignmentTarget::StaticMemberExpression(m) if target.matches(&m.object))
}

fn expr_has_refcount_inc(expr: &Expression<'_>, target: &TargetMatcher) -> bool {
    let e = unwrap_expr(expr);
    match e {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => is_target_member_simple(&u.argument, target),
        Expression::BinaryExpression(b) => expr_has_refcount_inc(&b.left, target) || expr_has_refcount_inc(&b.right, target),
        Expression::LogicalExpression(l) => expr_has_refcount_inc(&l.left, target) || expr_has_refcount_inc(&l.right, target),
        _ => false,
    }
}

fn is_refcount_enter_guard(test: &Expression<'_>, target: &TargetMatcher) -> bool {
    let e = unwrap_expr(test);
    match e {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            let lhs_rc = expr_has_refcount_inc(&b.left, target) || target.member_prop(&b.left).is_some();
            let rhs_zero_or_one = is_num_lit(&b.right, 0.0) || is_num_lit(&b.right, 1.0);
            let rhs_rc = expr_has_refcount_inc(&b.right, target) || target.member_prop(&b.right).is_some();
            let lhs_zero_or_one = is_num_lit(&b.left, 0.0) || is_num_lit(&b.left, 1.0);
            (lhs_rc && rhs_zero_or_one) || (rhs_rc && lhs_zero_or_one)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            expr_has_refcount_inc(&u.argument, target) || target.member_prop(&u.argument).is_some()
        }
        Expression::LogicalExpression(l) => is_refcount_enter_guard(&l.left, target) || is_refcount_enter_guard(&l.right, target),
        _ => false,
    }
}

fn is_refcount_skip_early_return(test: &Expression<'_>, consequent: &Statement<'_>, target: &TargetMatcher) -> bool {
    if !stmt_ends_with_return(consequent) {
        return false;
    }
    let e = unwrap_expr(test);
    match e {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan) => {
            (expr_has_refcount_inc(&b.left, target) || target.member_prop(&b.left).is_some())
                && (is_num_lit(&b.right, 0.0) || is_num_lit(&b.right, 1.0))
        }
        _ => false,
    }
}

fn stmt_ends_with_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_ends_with_return),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Exit analysis
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ExitScan {
    active_var: Option<String>,
    stack_var: Option<String>,
    prev_prop: Option<String>,
    has_restore_assign: bool,
    has_current_check: bool,
    has_predecessor_splice: bool,
    has_doubly_linked_splice: bool,
    clears_prev_on_exit: bool,
    has_refcount_guard: bool,
    has_stack_splice: bool,
    has_stack_pop: bool,
    has_stack_top_check: bool,
    opaque_reason: Option<String>,
}

fn analyze_exit(name: &str, span: Span, stmts: &[Statement<'_>], target: &TargetMatcher, bindings: &ModuleBindings) -> Option<ExitInfo> {
    let mut scan = ExitScan::default();
    let mut cursor_vars: BTreeMap<String, String> = BTreeMap::new();
    let mut index_vars: BTreeMap<String, String> = BTreeMap::new();
    scan_exit_stmts(stmts, target, bindings, &mut cursor_vars, &mut index_vars, false, &mut scan);

    if let Some(reason) = scan.opaque_reason {
        let active_or_stack = scan.active_var.clone().or_else(|| scan.stack_var.clone());
        if active_or_stack.is_some() {
            return Some(ExitInfo {
                name: name.to_string(),
                span,
                active_var: scan.active_var,
                stack_var: scan.stack_var,
                prev_prop: scan.prev_prop,
                strategy: ExitStrategy::Opaque { reason },
                clears_prev_on_exit: scan.clears_prev_on_exit,
                has_refcount_guard: scan.has_refcount_guard,
            });
        }
    }

    if scan.stack_var.is_some() && (scan.has_stack_splice || scan.has_stack_pop) {
        let strategy = if scan.has_stack_splice {
            ExitStrategy::ArrayStackSplice
        } else if scan.has_stack_top_check || scan.has_current_check {
            ExitStrategy::ArrayStackTopOnlyGuarded
        } else {
            ExitStrategy::ArrayStackPop
        };
        return Some(ExitInfo {
            name: name.to_string(),
            span,
            active_var: scan.active_var,
            stack_var: scan.stack_var,
            prev_prop: None,
            strategy,
            clears_prev_on_exit: scan.clears_prev_on_exit,
            has_refcount_guard: scan.has_refcount_guard,
        });
    }

    if scan.active_var.is_some() && scan.has_restore_assign {
        let strategy = if scan.has_predecessor_splice || scan.has_doubly_linked_splice {
            ExitStrategy::SplicePredecessorChain
        } else if scan.has_current_check {
            ExitStrategy::StackTopOnlyGuarded
        } else {
            ExitStrategy::UnconditionalRestore
        };
        return Some(ExitInfo {
            name: name.to_string(),
            span,
            active_var: scan.active_var,
            stack_var: scan.stack_var,
            prev_prop: scan.prev_prop,
            strategy,
            clears_prev_on_exit: scan.clears_prev_on_exit,
            has_refcount_guard: scan.has_refcount_guard,
        });
    }

    None
}

fn scan_exit_stmts(
    stmts: &[Statement<'_>],
    target: &TargetMatcher,
    bindings: &ModuleBindings,
    cursor_vars: &mut BTreeMap<String, String>,
    index_vars: &mut BTreeMap<String, String>,
    in_loop: bool,
    scan: &mut ExitScan,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                    {
                        let init_u = unwrap_expr(init);
                        if let Expression::Identifier(rhs) = init_u
                            && bindings.active_vars.contains_key(rhs.name.as_str())
                        {
                            cursor_vars.insert(id.name.as_str().to_string(), rhs.name.as_str().to_string());
                        }
                        if let Some(sv) = stack_search_call_var(init_u, target, bindings) {
                            index_vars.insert(id.name.as_str().to_string(), sv);
                        }
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                if is_refcount_exit_guard(&ifs.test, target) {
                    scan.has_refcount_guard = true;
                }
                if let Some(av) = is_active_equals_target_test(&ifs.test, target, bindings) {
                    scan.has_current_check = true;
                    scan.active_var.get_or_insert(av);
                }
                if let Some(sv) = is_stack_top_equals_target_test(&ifs.test, target, bindings) {
                    scan.has_stack_top_check = true;
                    scan.stack_var.get_or_insert(sv);
                }
                scan_exit_stmts(std::slice::from_ref(&ifs.consequent), target, bindings, cursor_vars, index_vars, in_loop, scan);
                if let Some(alt) = &ifs.alternate {
                    scan_exit_stmts(std::slice::from_ref(alt), target, bindings, cursor_vars, index_vars, in_loop, scan);
                }
            }
            Statement::WhileStatement(w) => {
                scan_exit_stmts(std::slice::from_ref(&w.body), target, bindings, cursor_vars, index_vars, true, scan);
            }
            Statement::ForStatement(f) => {
                if let Some(oxc_ast::ast::ForStatementInit::VariableDeclaration(v)) = &f.init {
                    for d in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(init) = &d.init
                            && let Expression::Identifier(rhs) = unwrap_expr(init)
                            && bindings.active_vars.contains_key(rhs.name.as_str())
                        {
                            cursor_vars.insert(id.name.as_str().to_string(), rhs.name.as_str().to_string());
                        }
                    }
                }
                scan_exit_stmts(std::slice::from_ref(&f.body), target, bindings, cursor_vars, index_vars, true, scan);
            }
            Statement::BlockStatement(b) => {
                scan_exit_stmts(&b.body, target, bindings, cursor_vars, index_vars, in_loop, scan);
            }
            Statement::ExpressionStatement(e) => {
                scan_exit_expr(&e.expression, target, bindings, cursor_vars, index_vars, in_loop, scan);
            }
            Statement::TryStatement(t) => {
                scan_exit_stmts(&t.block.body, target, bindings, cursor_vars, index_vars, in_loop, scan);
                if let Some(h) = &t.handler {
                    scan_exit_stmts(&h.body.body, target, bindings, cursor_vars, index_vars, in_loop, scan);
                }
                if let Some(f) = &t.finalizer {
                    scan_exit_stmts(&f.body, target, bindings, cursor_vars, index_vars, in_loop, scan);
                }
            }
            _ => {}
        }
    }
}

fn scan_exit_expr(
    expr: &Expression<'_>,
    target: &TargetMatcher,
    bindings: &ModuleBindings,
    cursor_vars: &BTreeMap<String, String>,
    index_vars: &BTreeMap<String, String>,
    in_loop: bool,
    scan: &mut ExitScan,
) {
    let e = unwrap_expr(expr);
    match e {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => {
            if is_target_member_simple(&u.argument, target) {
                scan.has_refcount_guard = true;
            }
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Subtraction => {
            if target.target_member_prop(&a.left).is_some() {
                scan.has_refcount_guard = true;
            }
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            if let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &a.left {
                let lhs_name = lhs.name.as_str();
                if bindings.active_vars.contains_key(lhs_name) {
                    if let Some(prop) = target.member_prop(&a.right) {
                        scan.active_var = Some(lhs_name.to_string());
                        scan.prev_prop = Some(prop.to_string());
                        scan.has_restore_assign = true;
                    } else if let Some(sv) = stack_top_read_var(&a.right, &bindings.stack_vars) {
                        scan.active_var = Some(lhs_name.to_string());
                        scan.stack_var = Some(sv);
                    } else if is_opaque_rhs_expr(&a.right) {
                        scan.active_var = Some(lhs_name.to_string());
                        scan.opaque_reason = Some(format!("active scope `{lhs_name}` restored through opaque expression"));
                    }
                } else if bindings.stack_vars.contains_key(lhs_name) && is_stack_filter_remove(&a.right, lhs_name, target) {
                    scan.stack_var = Some(lhs_name.to_string());
                    scan.has_stack_splice = true;
                }
            }

            if let Some(prop) = target.target_member_prop(&a.left)
                && is_nullish_lit(&a.right)
                && scan.prev_prop.as_deref().is_none_or(|p| p == prop)
            {
                scan.clears_prev_on_exit = true;
            }

            if let AssignmentTarget::StaticMemberExpression(lhs_mem) = &a.left
                && let Expression::Identifier(cur_id) = unwrap_expr(&lhs_mem.object)
                && cursor_vars.contains_key(cur_id.name.as_str())
                && let Some(rhs_prop) = target.member_prop(&a.right)
                && lhs_mem.property.name.as_str() == rhs_prop
            {
                scan.has_predecessor_splice = true;
                scan.prev_prop.get_or_insert_with(|| rhs_prop.to_string());
            }

            if let AssignmentTarget::StaticMemberExpression(lhs_mem) = &a.left
                && let Expression::StaticMemberExpression(inner_mem) = unwrap_expr(&lhs_mem.object)
                && target.matches(&inner_mem.object)
                && let Some(rhs_prop) = target.member_prop(&a.right)
                && lhs_mem.property.name.as_str() == rhs_prop
                && inner_mem.property.name.as_str() != rhs_prop
            {
                scan.has_doubly_linked_splice = true;
            }
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && bindings.stack_vars.contains_key(obj.name.as_str())
            {
                let sv = obj.name.as_str();
                match m.property.name.as_str() {
                    "splice" => {
                        let first_is_search = call.arguments.first().and_then(Argument::as_expression).is_some_and(|arg| {
                            let u = unwrap_expr(arg);
                            let from_var =
                                matches!(u, Expression::Identifier(id) if index_vars.get(id.name.as_str()).is_some_and(|s| s == sv));
                            let inline = stack_search_call_var(u, target, bindings).is_some_and(|s| s == sv);
                            from_var || inline || in_loop
                        });
                        if first_is_search {
                            scan.stack_var = Some(sv.to_string());
                            scan.has_stack_splice = true;
                        }
                    }
                    "pop" => {
                        scan.stack_var = Some(sv.to_string());
                        scan.has_stack_pop = true;
                    }
                    _ => {}
                }
            } else if is_reflective_or_eval_call(call) && (scan.active_var.is_some() || scan.stack_var.is_some()) {
                scan.opaque_reason = Some("deactivation invokes opaque reflective or dynamic code operation".to_string());
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
            if target.member_prop(&u.argument).is_some() {
                scan.clears_prev_on_exit = true;
            }
        }
        Expression::SequenceExpression(s) => {
            for item in &s.expressions {
                scan_exit_expr(item, target, bindings, cursor_vars, index_vars, in_loop, scan);
            }
        }
        _ => {}
    }
}

fn is_refcount_exit_guard(test: &Expression<'_>, target: &TargetMatcher) -> bool {
    let e = unwrap_expr(test);
    match e {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => is_target_member_simple(&u.argument, target),
        Expression::BinaryExpression(b) => is_refcount_exit_guard(&b.left, target) || is_refcount_exit_guard(&b.right, target),
        Expression::LogicalExpression(l) => is_refcount_exit_guard(&l.left, target) || is_refcount_exit_guard(&l.right, target),
        Expression::UnaryExpression(u) => is_refcount_exit_guard(&u.argument, target),
        _ => false,
    }
}

fn is_active_equals_target_test(test: &Expression<'_>, target: &TargetMatcher, bindings: &ModuleBindings) -> Option<String> {
    let e = unwrap_expr(test);
    match e {
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            ) =>
        {
            if let Expression::Identifier(lhs) = unwrap_expr(&b.left)
                && bindings.active_vars.contains_key(lhs.name.as_str())
                && target.matches(&b.right)
            {
                return Some(lhs.name.as_str().to_string());
            }
            if let Expression::Identifier(rhs) = unwrap_expr(&b.right)
                && bindings.active_vars.contains_key(rhs.name.as_str())
                && target.matches(&b.left)
            {
                return Some(rhs.name.as_str().to_string());
            }
            None
        }
        Expression::LogicalExpression(l) => {
            is_active_equals_target_test(&l.left, target, bindings).or_else(|| is_active_equals_target_test(&l.right, target, bindings))
        }
        _ => None,
    }
}

fn is_stack_top_equals_target_test(test: &Expression<'_>, target: &TargetMatcher, bindings: &ModuleBindings) -> Option<String> {
    let e = unwrap_expr(test);
    match e {
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            ) =>
        {
            if let Some(sv) = stack_top_read_var(&b.left, &bindings.stack_vars)
                && target.matches(&b.right)
            {
                return Some(sv);
            }
            if let Some(sv) = stack_top_read_var(&b.right, &bindings.stack_vars)
                && target.matches(&b.left)
            {
                return Some(sv);
            }
            None
        }
        Expression::LogicalExpression(l) => is_stack_top_equals_target_test(&l.left, target, bindings)
            .or_else(|| is_stack_top_equals_target_test(&l.right, target, bindings)),
        _ => None,
    }
}

fn stack_search_call_var(expr: &Expression<'_>, target: &TargetMatcher, bindings: &ModuleBindings) -> Option<String> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
    let Expression::Identifier(obj) = unwrap_expr(&m.object) else { return None };
    if !bindings.stack_vars.contains_key(obj.name.as_str()) {
        return None;
    }
    match m.property.name.as_str() {
        "lastIndexOf" | "indexOf" => call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .is_some_and(|a| target.matches(a))
            .then(|| obj.name.as_str().to_string()),
        "findLastIndex" | "findIndex" => Some(obj.name.as_str().to_string()),
        _ => None,
    }
}

fn is_stack_filter_remove(expr: &Expression<'_>, stack_var: &str, target: &TargetMatcher) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return false };
    if m.property.name.as_str() != "filter" {
        return false;
    }
    if !matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == stack_var) {
        return false;
    }
    let Some(cb) = call.arguments.first().and_then(Argument::as_expression) else { return false };
    let Expression::ArrowFunctionExpression(arrow) = unwrap_expr(cb) else { return false };
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(body) => body.statements.iter().any(|s| match s {
            Statement::ExpressionStatement(es) => matches_target_comparison(&es.expression, target),
            Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| matches_target_comparison(a, target)),
            _ => false,
        }),
        other => other.as_expression().is_some_and(|expr| matches_target_comparison(expr, target)),
    }
}

fn matches_target_comparison(expr: &Expression<'_>, target: &TargetMatcher) -> bool {
    if let Expression::BinaryExpression(b) = unwrap_expr(expr) {
        return target.matches(&b.left) || target.matches(&b.right);
    }
    false
}

fn is_opaque_rhs_expr(expr: &Expression<'_>) -> bool {
    let e = unwrap_expr(expr);
    match e {
        Expression::NewExpression(n) => {
            matches!(unwrap_expr(&n.callee), Expression::Identifier(id) if matches!(id.name.as_str(), "Proxy" | "Function"))
        }
        Expression::CallExpression(_) => true,
        _ => false,
    }
}

fn is_reflective_or_eval_call(call: &oxc_ast::ast::CallExpression<'_>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => matches!(id.name.as_str(), "eval" | "Function"),
        Expression::StaticMemberExpression(m) => {
            matches!(unwrap_expr(&m.object), Expression::Identifier(obj) if obj.name.as_str() == "Reflect")
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Cross-file consumer & async overlap evidence
// ---------------------------------------------------------------------------

fn find_cross_file_consumer(path: &str, text: &str, proto: &ScopeProtocolIr) -> Option<(String, ScopeSite)> {
    let mut tracked_names: BTreeSet<&str> = BTreeSet::new();
    tracked_names.insert(proto.active_var.as_str());
    if let Some(g) = proto.getter_name.as_deref() {
        tracked_names.insert(g);
    }
    if !tracked_names.iter().any(|n| text.contains(n)) {
        return None;
    }
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let lines = LineIndex::new(text);
    let mut synthetic = ModuleBindings { active_vars: BTreeMap::new(), stack_vars: BTreeMap::new(), getters: BTreeMap::new() };
    synthetic.active_vars.insert(proto.active_var.clone(), Span::default());
    if let Some(g) = &proto.getter_name {
        synthetic.getters.insert(g.clone(), proto.active_var.clone());
    }
    let found = collect_consumers(&parsed.program.body, &synthetic);
    found.into_iter().next().map(|c| {
        let site = make_site(path, text, &lines, c.span, &format!("cleanup registration ({})", c.name));
        (c.name, site)
    })
}

fn extract_overlap_evidence(path: &str, text: &str, proto: &ScopeProtocolIr, tracked: &BTreeSet<String>) -> Vec<OverlapEvidence> {
    if !tracked.iter().any(|sym| text.contains(sym.as_str())) {
        return Vec::new();
    }
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));
    let mut out = Vec::new();

    for stmt in &parsed.program.body {
        for (fn_name, _params, body_stmts, span) in top_level_functions_with_params(stmt) {
            if fn_name == proto.enter_name || fn_name == proto.exit_name {
                continue;
            }
            let Some(body) = body_stmts else { continue };
            let mut flags = OverlapScan::default();
            scan_overlap_stmts(body, proto, &mut flags);
            let touches_scope = flags.calls_enter_or_exit || flags.returns_deferred_restore;
            if touches_scope && flags.has_async_suspension {
                let mechanism = if flags.has_await && flags.has_finally {
                    "async/await with finally restoration".to_string()
                } else if flags.has_then_or_finally {
                    "Promise .then/.finally deferred scope restoration".to_string()
                } else if flags.returns_deferred_restore {
                    "async context helper returning deferred restore callback".to_string()
                } else {
                    "async suspension across scope activation".to_string()
                };
                out.push(OverlapEvidence {
                    path: path.to_string(),
                    digest: digest.clone(),
                    caller_name: fn_name.clone(),
                    mechanism,
                    site: make_site(path, text, &lines, span, &format!("async overlap caller ({fn_name})")),
                });
            }
        }
    }
    out
}

#[derive(Default)]
struct OverlapScan {
    has_await: bool,
    has_finally: bool,
    has_then_or_finally: bool,
    calls_enter_or_exit: bool,
    returns_deferred_restore: bool,
    has_async_suspension: bool,
}

fn scan_overlap_stmts(stmts: &[Statement<'_>], proto: &ScopeProtocolIr, scan: &mut OverlapScan) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(e) => scan_overlap_expr(&e.expression, proto, scan),
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        scan_overlap_expr(init, proto, scan);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    if let Expression::ArrayExpression(arr) = unwrap_expr(arg)
                        && arr.elements.iter().any(|el| {
                            el.as_expression().is_some_and(|e| {
                                matches!(unwrap_expr(e), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                            })
                        })
                    {
                        scan.returns_deferred_restore = true;
                    }
                    scan_overlap_expr(arg, proto, scan);
                }
            }
            Statement::TryStatement(t) => {
                scan_overlap_stmts(&t.block.body, proto, scan);
                if let Some(h) = &t.handler {
                    scan_overlap_stmts(&h.body.body, proto, scan);
                }
                if let Some(f) = &t.finalizer {
                    scan.has_finally = true;
                    scan_overlap_stmts(&f.body, proto, scan);
                }
            }
            Statement::IfStatement(ifs) => {
                scan_overlap_expr(&ifs.test, proto, scan);
                scan_overlap_stmts(std::slice::from_ref(&ifs.consequent), proto, scan);
                if let Some(alt) = &ifs.alternate {
                    scan_overlap_stmts(std::slice::from_ref(alt), proto, scan);
                }
            }
            Statement::BlockStatement(b) => scan_overlap_stmts(&b.body, proto, scan),
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    scan_overlap_stmts(&body.statements, proto, scan);
                }
            }
            _ => {}
        }
    }
}

fn scan_overlap_expr(expr: &Expression<'_>, proto: &ScopeProtocolIr, scan: &mut OverlapScan) {
    let e = unwrap_expr(expr);
    match e {
        Expression::AwaitExpression(a) => {
            scan.has_await = true;
            scan.has_async_suspension = true;
            scan_overlap_expr(&a.argument, proto, scan);
        }
        Expression::CallExpression(c) => {
            match unwrap_expr(&c.callee) {
                Expression::StaticMemberExpression(m) => {
                    let prop = m.property.name.as_str();
                    if matches!(prop, "then" | "finally" | "catch") {
                        scan.has_then_or_finally = true;
                        scan.has_async_suspension = true;
                    }
                    if prop == proto.enter_name || prop == proto.exit_name {
                        scan.calls_enter_or_exit = true;
                    }
                    scan_overlap_expr(&m.object, proto, scan);
                }
                Expression::Identifier(id) => {
                    let n = id.name.as_str();
                    if n == proto.enter_name || n == proto.exit_name || proto.getter_name.as_deref() == Some(n) {
                        scan.calls_enter_or_exit = true;
                    }
                    if matches!(n, "queueMicrotask" | "setTimeout") {
                        scan.has_async_suspension = true;
                    }
                }
                other => scan_overlap_expr(other, proto, scan),
            }
            for arg in &c.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_overlap_expr(ae, proto, scan);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(body) => scan_overlap_stmts(&body.statements, proto, scan),
            other => {
                if let Some(expr) = other.as_expression() {
                    scan_overlap_expr(expr, proto, scan);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                scan_overlap_stmts(&body.statements, proto, scan);
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(ae) = el.as_expression() {
                    scan_overlap_expr(ae, proto, scan);
                }
            }
        }
        Expression::LogicalExpression(l) => {
            scan_overlap_expr(&l.left, proto, scan);
            scan_overlap_expr(&l.right, proto, scan);
        }
        Expression::ConditionalExpression(c) => {
            scan_overlap_expr(&c.test, proto, scan);
            scan_overlap_expr(&c.consequent, proto, scan);
            scan_overlap_expr(&c.alternate, proto, scan);
        }
        Expression::AssignmentExpression(a) => scan_overlap_expr(&a.right, proto, scan),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// AST helpers
// ---------------------------------------------------------------------------

fn collect_this_aliases(stmts: &[Statement<'_>]) -> Vec<String> {
    let mut aliases = Vec::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && matches!(unwrap_expr(init), Expression::ThisExpression(_))
                {
                    aliases.push(id.name.as_str().to_string());
                }
            }
        }
    }
    aliases
}

type TopLevelCallable<'a> = (String, Option<&'a [Statement<'a>]>, Option<&'a Expression<'a>>);
type TopLevelFunction<'a> = (String, Vec<String>, Option<&'a [Statement<'a>]>, Span);

fn top_level_callables<'a>(stmt: &'a Statement<'a>) -> Vec<TopLevelCallable<'a>> {
    let mut out = Vec::new();
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                out.push((id.name.as_str().to_string(), f.body.as_deref().map(|b| b.statements.as_slice()), None));
            }
        }
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    out.push((id.name.as_str().to_string(), f.body.as_deref().map(|b| b.statements.as_slice()), None));
                }
            }
            Declaration::VariableDeclaration(v) => collect_var_callables(v, &mut out),
            _ => {}
        },
        Statement::VariableDeclaration(v) => collect_var_callables(v, &mut out),
        _ => {}
    }
    out
}

fn collect_var_callables<'a>(v: &'a VariableDeclaration<'a>, out: &mut Vec<TopLevelCallable<'a>>) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    out.push((id.name.as_str().to_string(), Some(body.statements.as_slice()), None));
                }
                other => {
                    if let Some(expr) = other.as_expression() {
                        out.push((id.name.as_str().to_string(), None, Some(expr)));
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                out.push((id.name.as_str().to_string(), f.body.as_deref().map(|b| b.statements.as_slice()), None));
            }
            _ => {}
        }
    }
}

fn top_level_functions_with_params<'a>(stmt: &'a Statement<'a>) -> Vec<TopLevelFunction<'a>> {
    let mut out = Vec::new();
    match stmt {
        Statement::FunctionDeclaration(f) => push_fn_decl(f, &mut out),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => push_fn_decl(f, &mut out),
            Declaration::VariableDeclaration(v) => push_var_fns(v, &mut out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => {
            if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration {
                push_fn_decl(f, &mut out);
            }
        }
        Statement::VariableDeclaration(v) => push_var_fns(v, &mut out),
        _ => {}
    }
    out
}

fn push_fn_decl<'a>(f: &'a Function<'a>, out: &mut Vec<TopLevelFunction<'a>>) {
    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
    let params = extract_param_names(&f.params);
    let body = f.body.as_deref().map(|b: &FunctionBody<'a>| b.statements.as_slice());
    out.push((name, params, body, f.span));
}

fn push_var_fns<'a>(v: &'a VariableDeclaration<'a>, out: &mut Vec<TopLevelFunction<'a>>) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                let params = extract_param_names(&a.params);
                if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                    out.push((id.name.as_str().to_string(), params, Some(body.statements.as_slice()), d.span));
                }
            }
            Expression::FunctionExpression(f) => {
                let params = extract_param_names(&f.params);
                let body = f.body.as_deref().map(|b| b.statements.as_slice());
                out.push((id.name.as_str().to_string(), params, body, d.span));
            }
            _ => {}
        }
    }
}

fn extract_param_names(params: &oxc_ast::ast::FormalParameters<'_>) -> Vec<String> {
    params
        .items
        .iter()
        .filter_map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
            BindingPattern::AssignmentPattern(ap) => match &ap.left {
                BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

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

fn is_num_lit(expr: &Expression<'_>, val: f64) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if (n.value - val).abs() < f64::EPSILON)
}

fn is_nullish_lit(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn make_site(path: &str, text: &str, lines: &LineIndex, span: Span, label: &str) -> ScopeSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let excerpt = trim_excerpt(raw, 260);
    ScopeSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.to_string(), excerpt }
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
