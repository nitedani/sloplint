//! Extract SQL transaction-token lifecycle, prepared-query sinks, and session call sites from Oxc ASTs.

use super::extract::ImportBindings;
use super::local::{self, Cx};
use crate::model::{
    BeginSpawnFact, CallArgState, CtorFieldFact, FileKind, PreparedQueryFact, PreparedTxSlot, QueryMethodFact, QuerySinkFact,
    QuerySinkKind, ReceiverHint, SessionCallFact, TransactionFacts, TxClassFact, TxForwardExpr, TxRewriteSite,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryExpression, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, FormalParameter, FormalParameters, FunctionBody, MethodDefinitionKind,
    ObjectExpression, ObjectPropertyKind, PropertyKey, Statement, TSType, TSTypeName, UnaryOperator, VariableDeclaration,
};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, LogicalOperator};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
enum BodyRef<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

#[derive(Clone, Debug)]
enum LocalOrigin {
    ThisField(String),
    ParamWithFallback { param_index: usize, param_name: String, fallback_field: String },
    BareParam { param_index: usize, param_name: String },
    LiteralUndefined,
}

#[derive(Clone, Debug)]
enum LocalType {
    Typed(String),
    NewInstance(String),
}

struct ExtractEnv<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    bindings: &'s ImportBindings,
    facts: &'s mut TransactionFacts,
}

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> TransactionFacts {
    if cx.kind != FileKind::Source {
        return TransactionFacts::default();
    }
    let Some(AstKind::Program(program)) = cx.nodes().next().map(|n| n.kind()) else {
        return TransactionFacts::default();
    };
    let mut facts = TransactionFacts::default();
    let mut env = ExtractEnv { cx, bindings, facts: &mut facts };
    let mut top_types: BTreeMap<SymbolId, LocalType> = BTreeMap::new();
    for stmt in &program.body {
        extract_top_stmt(&mut env, stmt, &mut top_types);
    }
    facts
}

fn extract_top_stmt<'a>(env: &mut ExtractEnv<'_, 'a>, stmt: &'a Statement<'a>, top_types: &mut BTreeMap<SymbolId, LocalType>) {
    match stmt {
        Statement::ClassDeclaration(c) => extract_class(env, c, top_types),
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map(|id| id.name.to_string());
                extract_callable_calls(env, None, name.as_deref(), &f.params, BodyRef::Block(body), &BTreeMap::new(), top_types);
            }
        }
        Statement::VariableDeclaration(v) => extract_top_var(env, v, top_types),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::ClassDeclaration(c) => extract_class(env, c, top_types),
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map(|id| id.name.to_string());
                    extract_callable_calls(env, None, name.as_deref(), &f.params, BodyRef::Block(body), &BTreeMap::new(), top_types);
                }
            }
            Declaration::VariableDeclaration(v) => extract_top_var(env, v, top_types),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(c) => extract_class(env, c, top_types),
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or("default", |id| id.name.as_str());
                    extract_callable_calls(env, None, Some(name), &f.params, BodyRef::Block(body), &BTreeMap::new(), top_types);
                }
            }
            ExportDefaultDeclarationKind::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or("default", |id| id.name.as_str());
                    extract_callable_calls(env, None, Some(name), &f.params, BodyRef::Block(body), &BTreeMap::new(), top_types);
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                if let Some(body) = arrow_body(&a.body) {
                    extract_callable_calls(env, None, Some("default"), &a.params, body, &BTreeMap::new(), top_types);
                }
            }
            _ => {}
        },
        _ => {
            let empty_params = BTreeMap::new();
            let empty_fields = BTreeMap::new();
            let mut call_cx = CallCollectCx {
                env,
                enclosing_class: None,
                enclosing_method: None,
                field_types: &empty_fields,
                params: &empty_params,
                locals: top_types,
            };
            call_cx.walk_stmt(stmt);
        }
    }
}

fn extract_top_var<'a>(env: &mut ExtractEnv<'_, 'a>, v: &'a VariableDeclaration<'a>, top_types: &mut BTreeMap<SymbolId, LocalType>) {
    for d in &v.declarations {
        record_var_type(d, top_types);
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let var_name = id.name.to_string();
        let Some(init) = d.init.as_ref().map(unwrap_expr) else { continue };
        match init {
            Expression::ClassExpression(c) => extract_class_named(env, &var_name, c, top_types),
            Expression::ArrowFunctionExpression(a) => {
                if let Some(body) = arrow_body(&a.body) {
                    extract_callable_calls(env, None, Some(&var_name), &a.params, body, &BTreeMap::new(), top_types);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    extract_callable_calls(env, None, Some(&var_name), &f.params, BodyRef::Block(body), &BTreeMap::new(), top_types);
                }
            }
            _ => {
                let empty_params = BTreeMap::new();
                let empty_fields = BTreeMap::new();
                let mut call_cx = CallCollectCx {
                    env,
                    enclosing_class: None,
                    enclosing_method: None,
                    field_types: &empty_fields,
                    params: &empty_params,
                    locals: top_types,
                };
                call_cx.walk_expr(init);
            }
        }
    }
}

fn extract_class<'a>(env: &mut ExtractEnv<'_, 'a>, c: &'a Class<'a>, top_types: &BTreeMap<SymbolId, LocalType>) {
    let class_name = c.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
    extract_class_named(env, &class_name, c, top_types);
}

fn extract_class_named<'a>(env: &mut ExtractEnv<'_, 'a>, class_name: &str, c: &'a Class<'a>, top_types: &BTreeMap<SymbolId, LocalType>) {
    let superclass = c.heritage.as_ref().and_then(|h| expr_ident_name(&h.expression));
    let implements: Vec<String> = c.implements.iter().filter_map(|i| ts_type_name_str(&i.expression)).collect();

    let mut field_types: BTreeMap<String, String> = BTreeMap::new();
    let mut ctor_fields: Vec<CtorFieldFact> = Vec::new();
    let mut ctor_param_syms: BTreeMap<SymbolId, (usize, String)> = BTreeMap::new();
    let mut ctor_field_map: BTreeMap<String, (usize, String)> = BTreeMap::new();

    // Pass 1: collect declared properties and constructor parameter-to-field mappings.
    for elem in &c.body.body {
        match elem {
            ClassElement::PropertyDefinition(p) => {
                if let Some(fname) = property_key_name(&p.key)
                    && let Some(ty) = p.type_annotation.as_ref().and_then(|a| ts_type_name(&a.type_annotation))
                {
                    field_types.insert(fname, ty);
                }
            }
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                for (idx, param) in m.value.params.items.iter().enumerate() {
                    let Some((sym, name, ty)) = param_binding_info(param) else { continue };
                    if let Some(s) = sym {
                        ctor_param_syms.insert(s, (idx, name.clone()));
                    }
                    if param.accessibility.is_some() || param.readonly || param.r#override {
                        if let Some(t) = ty {
                            field_types.insert(name.clone(), t);
                        }
                        ctor_field_map.insert(name.clone(), (idx, name.clone()));
                        ctor_fields.push(CtorFieldFact { field_name: name, ctor_param_index: idx });
                    }
                }
                if let Some(body) = &m.value.body {
                    collect_ctor_assigns(
                        env.cx,
                        &body.statements,
                        &ctor_param_syms,
                        &mut ctor_fields,
                        &mut ctor_field_map,
                        &mut field_types,
                    );
                }
            }
            _ => {}
        }
    }

    let mut begin_spawns: Vec<BeginSpawnFact> = Vec::new();
    let mut terminal_fields: Vec<String> = Vec::new();
    let mut query_methods: Vec<QueryMethodFact> = Vec::new();
    let mut prepared_slots: Vec<PreparedTxSlot> = Vec::new();

    // Pass 2: inspect constructor body and every method / arrow property on the class.
    for elem in &c.body.body {
        match elem {
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                if let Some(body) = &m.value.body {
                    collect_prepared_slots_in_body(
                        env.cx,
                        class_name,
                        &ctor_param_syms,
                        &ctor_field_map,
                        BodyRef::Block(body),
                        &mut prepared_slots,
                    );
                    extract_callable_calls(
                        env,
                        Some(class_name),
                        Some("constructor"),
                        &m.value.params,
                        BodyRef::Block(body),
                        &field_types,
                        top_types,
                    );
                }
            }
            ClassElement::MethodDefinition(m) => {
                let Some(method_name) = local::key_name(&m.key) else { continue };
                let Some(body) = &m.value.body else { continue };
                analyze_tx_lifecycle(env.cx, class_name, method_name, BodyRef::Block(body), &mut begin_spawns, &mut terminal_fields);
                collect_prepared_slots_in_body(
                    env.cx,
                    class_name,
                    &BTreeMap::new(),
                    &ctor_field_map,
                    BodyRef::Block(body),
                    &mut prepared_slots,
                );
                if let Some(qm) = analyze_query_method(env.cx, env.bindings, class_name, method_name, &m.value.params, BodyRef::Block(body))
                {
                    query_methods.push(qm);
                }
                extract_callable_calls(
                    env,
                    Some(class_name),
                    Some(method_name),
                    &m.value.params,
                    BodyRef::Block(body),
                    &field_types,
                    top_types,
                );
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(method_name) = local::key_name(&p.key) else { continue };
                let Some(val) = p.value.as_ref().map(unwrap_expr) else { continue };
                match val {
                    Expression::ArrowFunctionExpression(a) => {
                        if let Some(body) = arrow_body(&a.body) {
                            analyze_tx_lifecycle(env.cx, class_name, method_name, body, &mut begin_spawns, &mut terminal_fields);
                            collect_prepared_slots_in_body(
                                env.cx,
                                class_name,
                                &BTreeMap::new(),
                                &ctor_field_map,
                                body,
                                &mut prepared_slots,
                            );
                            if let Some(qm) = analyze_query_method(env.cx, env.bindings, class_name, method_name, &a.params, body) {
                                query_methods.push(qm);
                            }
                            extract_callable_calls(env, Some(class_name), Some(method_name), &a.params, body, &field_types, top_types);
                        }
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            analyze_tx_lifecycle(
                                env.cx,
                                class_name,
                                method_name,
                                BodyRef::Block(body),
                                &mut begin_spawns,
                                &mut terminal_fields,
                            );
                            collect_prepared_slots_in_body(
                                env.cx,
                                class_name,
                                &BTreeMap::new(),
                                &ctor_field_map,
                                BodyRef::Block(body),
                                &mut prepared_slots,
                            );
                            if let Some(qm) =
                                analyze_query_method(env.cx, env.bindings, class_name, method_name, &f.params, BodyRef::Block(body))
                            {
                                query_methods.push(qm);
                            }
                            extract_callable_calls(
                                env,
                                Some(class_name),
                                Some(method_name),
                                &f.params,
                                BodyRef::Block(body),
                                &field_types,
                                top_types,
                            );
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    if !prepared_slots.is_empty() {
        env.facts.prepared_classes.push(PreparedQueryFact { class_name: class_name.to_string(), tx_slots: prepared_slots });
    }

    env.facts.classes.push(TxClassFact {
        name: class_name.to_string(),
        superclass,
        implements,
        ctor_fields,
        begin_spawns,
        terminal_fields,
        query_methods,
    });
}

fn collect_ctor_assigns(
    cx: &Cx,
    stmts: &[Statement],
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    ctor_fields: &mut Vec<CtorFieldFact>,
    ctor_field_map: &mut BTreeMap<String, (usize, String)>,
    field_types: &mut BTreeMap<String, String>,
) {
    for stmt in stmts {
        let Statement::ExpressionStatement(es) = stmt else { continue };
        let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression) else { continue };
        if assign.operator != AssignmentOperator::Assign {
            continue;
        }
        let Some(field) = this_assignment_field(&assign.left) else { continue };
        let rhs = unwrap_expr(&assign.right);
        if let Expression::Identifier(id) = rhs
            && let Some(sym) = cx.index().symbol(id)
            && let Some((idx, param_name)) = ctor_params.get(&sym)
        {
            if !ctor_field_map.contains_key(&field) {
                ctor_field_map.insert(field.clone(), (*idx, param_name.clone()));
                ctor_fields.push(CtorFieldFact { field_name: field.clone(), ctor_param_index: *idx });
            }
        } else if let Expression::NewExpression(ne) = rhs
            && let Some(cls) = expr_ident_name(&ne.callee)
        {
            field_types.entry(field).or_insert(cls);
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Transaction Lifecycle Extractor (begin -> child session -> commit/rollback)
// ---------------------------------------------------------------------------

struct LifecycleTracker<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    class_name: &'s str,
    method_name: &'s str,
    /// Symbols holding a transaction token directly (e.g. `const { transactionId } = await ...` or `const txId = await begin()`).
    token_syms: BTreeSet<SymbolId>,
    /// Symbols holding a begin result object (e.g. `const res = await begin()`, so `res.transactionId` is a token).
    begin_obj_syms: BTreeSet<SymbolId>,
    spawns: Vec<BeginSpawnFact>,
    has_token_terminal: bool,
    terminal_fields: &'s mut Vec<String>,
}

fn analyze_tx_lifecycle<'a>(
    cx: &Cx<'_, 'a>,
    class_name: &str,
    method_name: &str,
    body: BodyRef<'a>,
    begin_spawns: &mut Vec<BeginSpawnFact>,
    terminal_fields: &mut Vec<String>,
) {
    let mut tracker = LifecycleTracker {
        cx,
        class_name,
        method_name,
        token_syms: BTreeSet::new(),
        begin_obj_syms: BTreeSet::new(),
        spawns: Vec::new(),
        has_token_terminal: false,
        terminal_fields,
    };
    match body {
        BodyRef::Block(b) => tracker.walk_stmts(&b.statements),
        BodyRef::Expr(e) => tracker.walk_expr(e),
    }
    let has_terminal = tracker.has_token_terminal;
    for mut sp in tracker.spawns {
        sp.has_commit_or_rollback = has_terminal;
        begin_spawns.push(sp);
    }
}

impl<'s, 'a> LifecycleTracker<'s, 'a> {
    fn walk_stmts(&mut self, stmts: &'a [Statement<'a>]) {
        for stmt in stmts {
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        self.walk_expr(init);
                        let unwrapped = unwrap_await_expr(init);
                        if is_begin_expr(unwrapped) {
                            self.bind_begin_pattern(&d.id, unwrapped);
                        } else if self.is_token_expr(unwrapped) {
                            self.bind_token_pattern(&d.id);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(e) => self.walk_expr(&e.expression),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg);
                }
            }
            Statement::BlockStatement(b) => self.walk_stmts(&b.body),
            Statement::IfStatement(i) => {
                self.walk_expr(&i.test);
                self.walk_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.walk_stmt(alt);
                }
            }
            Statement::TryStatement(t) => {
                self.walk_stmts(&t.block.body);
                if let Some(h) = &t.handler {
                    self.walk_stmts(&h.body.body);
                }
                if let Some(f) = &t.finalizer {
                    self.walk_stmts(&f.body);
                }
            }
            Statement::ForStatement(f) => {
                self.walk_stmt(&f.body);
            }
            Statement::ForOfStatement(f) => {
                self.walk_stmt(&f.body);
            }
            Statement::WhileStatement(w) => {
                self.walk_stmt(&w.body);
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    self.walk_stmts(&case.consequent);
                }
            }
            _ => {}
        }
    }

    fn bind_begin_pattern(&mut self, pat: &BindingPattern, init: &Expression) {
        match pat {
            BindingPattern::BindingIdentifier(id) => {
                if let Some(sym) = id.symbol_id.get() {
                    self.token_syms.insert(sym);
                    // Also allow property extraction (`const res = await begin(); res.transactionId`)
                    // unless the init was already a direct property access.
                    if !matches!(init, Expression::StaticMemberExpression(_)) {
                        self.begin_obj_syms.insert(sym);
                    }
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    self.bind_token_pattern(&prop.value);
                }
            }
            BindingPattern::AssignmentPattern(a) => self.bind_begin_pattern(&a.left, init),
            _ => {}
        }
    }

    fn bind_token_pattern(&mut self, pat: &BindingPattern) {
        match pat {
            BindingPattern::BindingIdentifier(id) => {
                if let Some(sym) = id.symbol_id.get() {
                    self.token_syms.insert(sym);
                }
            }
            BindingPattern::AssignmentPattern(a) => self.bind_token_pattern(&a.left),
            _ => {}
        }
    }

    fn is_token_expr(&self, expr: &Expression) -> bool {
        let e = unwrap_await_expr(expr);
        match e {
            Expression::Identifier(id) => self.cx.index().symbol(id).is_some_and(|s| self.token_syms.contains(&s)),
            Expression::StaticMemberExpression(mem) => {
                if let Expression::Identifier(id) = unwrap_expr(&mem.object)
                    && let Some(sym) = self.cx.index().symbol(id)
                {
                    return self.begin_obj_syms.contains(&sym);
                }
                false
            }
            Expression::LogicalExpression(l) => self.is_token_expr(&l.left) || self.is_token_expr(&l.right),
            Expression::ConditionalExpression(c) => self.is_token_expr(&c.consequent) || self.is_token_expr(&c.alternate),
            _ => false,
        }
    }

    fn walk_expr(&mut self, expr: &'a Expression<'a>) {
        match expr {
            Expression::AssignmentExpression(a) => {
                self.walk_expr(&a.right);
                let rhs = unwrap_await_expr(&a.right);
                if a.operator == AssignmentOperator::Assign {
                    if let Some(field) = this_assignment_field(&a.left) {
                        if is_begin_expr(rhs) || self.is_token_expr(rhs) {
                            self.spawns.push(BeginSpawnFact {
                                method_name: self.method_name.to_string(),
                                target_ctor_arg: None,
                                target_field: Some(field),
                                has_commit_or_rollback: false,
                                span: self.cx.span(a.span.start, a.span.end),
                            });
                        }
                    } else if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                        && let Some(sym) = self.cx.index().symbol(id)
                    {
                        if is_begin_expr(rhs) {
                            self.token_syms.insert(sym);
                            self.begin_obj_syms.insert(sym);
                        } else if self.is_token_expr(rhs) {
                            self.token_syms.insert(sym);
                        }
                    }
                }
            }
            Expression::NewExpression(ne) => {
                if expr_ident_name(&ne.callee).as_deref() == Some(self.class_name) {
                    for (idx, arg) in ne.arguments.iter().enumerate() {
                        if let Some(e) = arg.as_expression()
                            && (self.is_token_expr(e) || is_begin_expr(unwrap_await_expr(e)))
                        {
                            self.spawns.push(BeginSpawnFact {
                                method_name: self.method_name.to_string(),
                                target_ctor_arg: Some(idx),
                                target_field: None,
                                has_commit_or_rollback: false,
                                span: self.cx.span(ne.span.start, ne.span.end),
                            });
                        }
                    }
                }
                if is_terminal_name(&expr_callee_name(&ne.callee)) {
                    self.record_terminal_args(&ne.arguments, ne.span);
                }
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::CallExpression(call) => {
                let callee_name = expr_callee_name(&call.callee);
                let is_terminal = is_terminal_name(&callee_name)
                    || call.arguments.iter().any(|a| {
                        a.as_expression()
                            .map(unwrap_expr)
                            .is_some_and(|e| matches!(e, Expression::NewExpression(ne) if is_terminal_name(&expr_callee_name(&ne.callee))))
                    });
                if is_terminal {
                    self.record_terminal_args(&call.arguments, call.span);
                }
                self.walk_expr(&call.callee);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::AwaitExpression(a) => self.walk_expr(&a.argument),
            Expression::ParenthesizedExpression(p) => self.walk_expr(&p.expression),
            Expression::TSAsExpression(t) => self.walk_expr(&t.expression),
            Expression::TSSatisfiesExpression(t) => self.walk_expr(&t.expression),
            Expression::TSNonNullExpression(t) => self.walk_expr(&t.expression),
            Expression::SequenceExpression(s) => {
                for e in &s.expressions {
                    self.walk_expr(e);
                }
            }
            Expression::ConditionalExpression(c) => {
                self.walk_expr(&c.test);
                self.walk_expr(&c.consequent);
                self.walk_expr(&c.alternate);
            }
            Expression::LogicalExpression(l) => {
                self.walk_expr(&l.left);
                self.walk_expr(&l.right);
            }
            Expression::BinaryExpression(b) => {
                self.walk_expr(&b.left);
                self.walk_expr(&b.right);
            }
            Expression::ArrowFunctionExpression(a) => match arrow_body(&a.body) {
                Some(BodyRef::Block(b)) => self.walk_stmts(&b.statements),
                Some(BodyRef::Expr(e)) => self.walk_expr(e),
                None => {}
            },
            Expression::FunctionExpression(f) => {
                if let Some(b) = &f.body {
                    self.walk_stmts(&b.statements);
                }
            }
            Expression::StaticMemberExpression(m) => self.walk_expr(&m.object),
            Expression::ChainExpression(c) => {
                if let ChainElement::CallExpression(call) = &c.expression {
                    let callee_name = expr_callee_name(&call.callee);
                    if is_terminal_name(&callee_name) {
                        self.record_terminal_args(&call.arguments, call.span);
                    }
                    self.walk_expr(&call.callee);
                    for arg in &call.arguments {
                        if let Some(e) = arg.as_expression() {
                            self.walk_expr(e);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn record_terminal_args(&mut self, args: &[Argument], span: oxc_span::Span) {
        for arg in args {
            let Some(e) = arg.as_expression() else { continue };
            self.scan_terminal_expr(e, span);
        }
    }

    fn scan_terminal_expr(&mut self, expr: &Expression, span: oxc_span::Span) {
        let e = unwrap_expr(expr);
        if self.is_token_expr(e) {
            self.has_token_terminal = true;
            return;
        }
        if let Some(field) = this_field_name(e) {
            if !self.terminal_fields.contains(&field) {
                self.terminal_fields.push(field);
            }
            return;
        }
        match e {
            Expression::NewExpression(ne) => self.record_terminal_args(&ne.arguments, span),
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => self.scan_terminal_expr(&p.value, span),
                        ObjectPropertyKind::SpreadProperty(sp) => self.scan_terminal_expr(&sp.argument, span),
                        ObjectPropertyKind::MethodProperty(_) => {}
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(inner) = el.as_expression() {
                        self.scan_terminal_expr(inner, span);
                    }
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 2. PreparedQuery Slot Extractor (ctor param / this.<field> -> driver sink)
// ---------------------------------------------------------------------------

fn collect_prepared_slots_in_body<'a>(
    cx: &Cx<'_, 'a>,
    class_name: &str,
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    ctor_field_map: &BTreeMap<String, (usize, String)>,
    body: BodyRef<'a>,
    out: &mut Vec<PreparedTxSlot>,
) {
    let mut local_slots: BTreeMap<SymbolId, (usize, String)> = BTreeMap::new();
    match body {
        BodyRef::Block(b) => {
            walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, &mut local_slots, &b.statements, out);
        }
        BodyRef::Expr(e) => {
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, &local_slots, e, out);
        }
    }
}

fn resolve_prepared_slot(
    cx: &Cx,
    expr: &Expression,
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    ctor_field_map: &BTreeMap<String, (usize, String)>,
    local_slots: &BTreeMap<SymbolId, (usize, String)>,
) -> Option<(usize, String)> {
    let e = unwrap_expr(expr);
    if let Some(field) = this_field_name(e) {
        return ctor_field_map.get(&field).cloned();
    }
    if let Expression::Identifier(id) = e
        && let Some(sym) = cx.index().symbol(id)
    {
        return ctor_params.get(&sym).or_else(|| local_slots.get(&sym)).cloned();
    }
    None
}

fn walk_prepared_stmts<'a>(
    cx: &Cx<'_, 'a>,
    class_name: &str,
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    ctor_field_map: &BTreeMap<String, (usize, String)>,
    local_slots: &mut BTreeMap<SymbolId, (usize, String)>,
    stmts: &'a [Statement<'a>],
    out: &mut Vec<PreparedTxSlot>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, init, out);
                        let rhs = unwrap_expr(init);
                        if matches!(rhs, Expression::ThisExpression(_))
                            && let BindingPattern::ObjectPattern(obj) = &d.id
                        {
                            for prop in &obj.properties {
                                if let Some(key) = property_key_name(&prop.key)
                                    && let Some(slot) = ctor_field_map.get(&key)
                                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                                    && let Some(sym) = id.symbol_id.get()
                                {
                                    local_slots.insert(sym, slot.clone());
                                }
                            }
                        } else if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(sym) = id.symbol_id.get()
                            && let Some(slot) = resolve_prepared_slot(cx, rhs, ctor_params, ctor_field_map, local_slots)
                        {
                            local_slots.insert(sym, slot);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &e.expression, out);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, arg, out);
                }
            }
            Statement::BlockStatement(b) => {
                walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, local_slots, &b.body, out);
            }
            Statement::IfStatement(i) => {
                walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, local_slots, std::slice::from_ref(&i.consequent), out);
                if let Some(alt) = &i.alternate {
                    walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, local_slots, std::slice::from_ref(alt), out);
                }
            }
            Statement::TryStatement(t) => {
                walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, local_slots, &t.block.body, out);
                if let Some(h) = &t.handler {
                    walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, local_slots, &h.body.body, out);
                }
                if let Some(f) = &t.finalizer {
                    walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, local_slots, &f.body, out);
                }
            }
            _ => {}
        }
    }
}

fn walk_prepared_expr<'a>(
    cx: &Cx<'_, 'a>,
    class_name: &str,
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    ctor_field_map: &BTreeMap<String, (usize, String)>,
    local_slots: &BTreeMap<SymbolId, (usize, String)>,
    expr: &'a Expression<'a>,
    out: &mut Vec<PreparedTxSlot>,
) {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(a) => {
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &a.right, out);
        }
        Expression::AwaitExpression(a) => {
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &a.argument, out);
        }
        Expression::NewExpression(ne) => {
            if let Some(cmd_name) = expr_ident_name(&ne.callee)
                && cmd_name != class_name
                && !is_builtin_ctor(&cmd_name)
            {
                record_driver_args_for_prepared(cx, &cmd_name, &ne.arguments, ctor_params, ctor_field_map, local_slots, out);
            }
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, e, out);
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Some(sink_name) = driver_call_sink_name(&call.callee) {
                record_driver_args_for_prepared(cx, &sink_name, &call.arguments, ctor_params, ctor_field_map, local_slots, out);
            }
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &call.callee, out);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, e, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match arrow_body(&a.body) {
            Some(BodyRef::Block(b)) => {
                let mut inner = local_slots.clone();
                walk_prepared_stmts(cx, class_name, ctor_params, ctor_field_map, &mut inner, &b.statements, out);
            }
            Some(BodyRef::Expr(e)) => {
                walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, e, out);
            }
            None => {}
        },
        Expression::ConditionalExpression(c) => {
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &c.consequent, out);
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &c.alternate, out);
        }
        Expression::LogicalExpression(l) => {
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &l.left, out);
            walk_prepared_expr(cx, class_name, ctor_params, ctor_field_map, local_slots, &l.right, out);
        }
        _ => {}
    }
}

fn record_driver_args_for_prepared(
    cx: &Cx,
    sink_name: &str,
    args: &[Argument],
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    ctor_field_map: &BTreeMap<String, (usize, String)>,
    local_slots: &BTreeMap<SymbolId, (usize, String)>,
    out: &mut Vec<PreparedTxSlot>,
) {
    for arg in args {
        let Some(e) = arg.as_expression() else { continue };
        match unwrap_expr(e) {
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                    let Some(key) = property_key_name(&p.key) else { continue };
                    if let Some((idx, pname)) = resolve_prepared_slot(cx, &p.value, ctor_params, ctor_field_map, local_slots) {
                        push_unique_prepared_slot(
                            out,
                            PreparedTxSlot {
                                ctor_param_index: idx,
                                ctor_param_name: pname,
                                command_prop: Some(key),
                                driver_sink: sink_name.to_string(),
                                span: cx.span(p.span.start, p.span.end),
                            },
                        );
                    }
                }
            }
            other => {
                if let Some((idx, pname)) = resolve_prepared_slot(cx, other, ctor_params, ctor_field_map, local_slots) {
                    let sp = other.span();
                    push_unique_prepared_slot(
                        out,
                        PreparedTxSlot {
                            ctor_param_index: idx,
                            ctor_param_name: pname,
                            command_prop: None,
                            driver_sink: sink_name.to_string(),
                            span: cx.span(sp.start, sp.end),
                        },
                    );
                }
            }
        }
    }
}

fn push_unique_prepared_slot(out: &mut Vec<PreparedTxSlot>, slot: PreparedTxSlot) {
    if !out
        .iter()
        .any(|s| s.ctor_param_index == slot.ctor_param_index && s.command_prop == slot.command_prop && s.driver_sink == slot.driver_sink)
    {
        out.push(slot);
    }
}

// ---------------------------------------------------------------------------
// 3. Query Method Sink Extractor (prepareQuery / prepare / execute / query / run)
// ---------------------------------------------------------------------------

struct QueryMethodAnalyzer<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    bindings: &'s ImportBindings,
    class_name: &'s str,
    params: BTreeMap<SymbolId, (usize, String)>,
    /// Parameters guaranteed to fall back to `this.<field>` via default value or guard (`param ??= this.txId`).
    param_fallbacks: BTreeMap<usize, String>,
    locals: BTreeMap<SymbolId, LocalOrigin>,
    sinks: Vec<QuerySinkFact>,
}

fn analyze_query_method<'a>(
    cx: &Cx<'_, 'a>,
    bindings: &ImportBindings,
    class_name: &str,
    method_name: &str,
    formal_params: &'a FormalParameters<'a>,
    body: BodyRef<'a>,
) -> Option<QueryMethodFact> {
    let mut params = BTreeMap::new();
    let mut param_fallbacks = BTreeMap::new();
    for (idx, param) in formal_params.items.iter().enumerate() {
        let (sym, name, pattern_default) = match &param.pattern {
            BindingPattern::BindingIdentifier(id) => (id.symbol_id.get(), id.name.to_string(), None),
            BindingPattern::AssignmentPattern(ap) => {
                let BindingPattern::BindingIdentifier(id) = &ap.left else { continue };
                let def = this_field_name(unwrap_expr(&ap.right));
                (id.symbol_id.get(), id.name.to_string(), def)
            }
            _ => continue,
        };
        let init_default = param.initializer.as_deref().and_then(|e| this_field_name(unwrap_expr(e)));
        if let Some(s) = sym {
            params.insert(s, (idx, name));
        }
        if let Some(field) = init_default.or(pattern_default) {
            param_fallbacks.insert(idx, field);
        }
    }

    let mut analyzer =
        QueryMethodAnalyzer { cx, bindings, class_name, params, param_fallbacks, locals: BTreeMap::new(), sinks: Vec::new() };
    match body {
        BodyRef::Block(b) => analyzer.walk_stmts(&b.statements),
        BodyRef::Expr(e) => analyzer.walk_expr(e),
    }

    if analyzer.sinks.is_empty() {
        return None;
    }

    Some(QueryMethodFact {
        method_name: method_name.to_string(),
        total_params: formal_params.items.len(),
        anchor: format!("{class_name}.{method_name}"),
        sinks: analyzer.sinks,
    })
}

impl<'s, 'a> QueryMethodAnalyzer<'s, 'a> {
    fn walk_stmts(&mut self, stmts: &'a [Statement<'a>]) {
        for stmt in stmts {
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        self.walk_expr(init);
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(sym) = id.symbol_id.get()
                            && let Some(origin) = self.classify_origin(init)
                        {
                            self.locals.insert(sym, origin);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                self.record_fallback_assignment(&e.expression);
                self.walk_expr(&e.expression);
            }
            Statement::IfStatement(i) => {
                self.record_if_fallback(i);
                self.walk_expr(&i.test);
                self.walk_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.walk_stmt(alt);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg);
                }
            }
            Statement::BlockStatement(b) => self.walk_stmts(&b.body),
            Statement::TryStatement(t) => {
                self.walk_stmts(&t.block.body);
                if let Some(h) = &t.handler {
                    self.walk_stmts(&h.body.body);
                }
                if let Some(f) = &t.finalizer {
                    self.walk_stmts(&f.body);
                }
            }
            Statement::ForStatement(f) => self.walk_stmt(&f.body),
            Statement::ForOfStatement(f) => self.walk_stmt(&f.body),
            Statement::WhileStatement(w) => self.walk_stmt(&w.body),
            _ => {}
        }
    }

    fn record_fallback_assignment(&mut self, expr: &Expression) {
        let Expression::AssignmentExpression(a) = unwrap_expr(expr) else { return };
        let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else { return };
        let Some(sym) = self.cx.index().symbol(id) else { return };
        let rhs = unwrap_expr(&a.right);
        match a.operator {
            AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr => {
                if let Some(field) = this_field_name(rhs) {
                    self.mark_fallback(sym, field);
                }
            }
            AssignmentOperator::Assign => {
                if let Some((idx, name, field)) = self.match_fallback_expr(rhs) {
                    if let Some((pidx, _)) = self.params.get(&sym)
                        && *pidx == idx
                    {
                        self.param_fallbacks.insert(idx, field);
                    } else {
                        self.locals
                            .insert(sym, LocalOrigin::ParamWithFallback { param_index: idx, param_name: name, fallback_field: field });
                    }
                }
            }
            _ => {}
        }
    }

    fn record_if_fallback(&mut self, if_stmt: &oxc_ast::ast::IfStatement) {
        // Handle `if (!txId) txId = this.txId;` / `if (txId === undefined) { txId = this.txId; }`.
        let Some(tested_sym) = self.is_absent_test(&if_stmt.test) else { return };
        let assign = match &if_stmt.consequent {
            Statement::ExpressionStatement(e) => unwrap_expr(&e.expression),
            Statement::BlockStatement(b) if b.body.len() == 1 => match &b.body[0] {
                Statement::ExpressionStatement(e) => unwrap_expr(&e.expression),
                _ => return,
            },
            _ => return,
        };
        if let Expression::AssignmentExpression(a) = assign
            && a.operator == AssignmentOperator::Assign
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
            && self.cx.index().symbol(id) == Some(tested_sym)
            && let Some(field) = this_field_name(unwrap_expr(&a.right))
        {
            self.mark_fallback(tested_sym, field);
        }
    }

    fn mark_fallback(&mut self, sym: SymbolId, field: String) {
        if let Some((idx, _)) = self.params.get(&sym) {
            self.param_fallbacks.insert(*idx, field);
        } else if let Some(LocalOrigin::BareParam { param_index, param_name }) = self.locals.get(&sym).cloned() {
            self.locals.insert(sym, LocalOrigin::ParamWithFallback { param_index, param_name, fallback_field: field });
        }
    }

    fn is_absent_test(&self, expr: &Expression) -> Option<SymbolId> {
        match unwrap_expr(expr) {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                if let Expression::Identifier(id) = unwrap_expr(&u.argument) {
                    return self.cx.index().symbol(id);
                }
                None
            }
            Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
                is_nullish_compare(self.cx, b)
            }
            _ => None,
        }
    }

    fn classify_origin(&self, expr: &Expression) -> Option<LocalOrigin> {
        let e = unwrap_expr(expr);
        if let Some(field) = this_field_name(e) {
            return Some(LocalOrigin::ThisField(field));
        }
        if is_undefined_expr(e) {
            return Some(LocalOrigin::LiteralUndefined);
        }
        if let Some((param_index, param_name, fallback_field)) = self.match_fallback_expr(e) {
            return Some(LocalOrigin::ParamWithFallback { param_index, param_name, fallback_field });
        }
        if let Expression::Identifier(id) = e
            && let Some(sym) = self.cx.index().symbol(id)
        {
            if let Some((idx, name)) = self.params.get(&sym) {
                if let Some(field) = self.param_fallbacks.get(idx) {
                    return Some(LocalOrigin::ParamWithFallback {
                        param_index: *idx,
                        param_name: name.clone(),
                        fallback_field: field.clone(),
                    });
                }
                return Some(LocalOrigin::BareParam { param_index: *idx, param_name: name.clone() });
            }
            return self.locals.get(&sym).cloned();
        }
        None
    }

    fn match_fallback_expr(&self, expr: &Expression) -> Option<(usize, String, String)> {
        match unwrap_expr(expr) {
            Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
                if let Some((idx, name)) = self.resolve_param_like(&l.left)
                    && let Some(field) = self.resolve_this_field(&l.right)
                {
                    return Some((idx, name, field));
                }
                if let Some((idx, name)) = self.resolve_param_like(&l.right)
                    && let Some(field) = self.resolve_this_field(&l.left)
                {
                    return Some((idx, name, field));
                }
                None
            }
            Expression::ConditionalExpression(c) => {
                // `param !== undefined ? param : this.txId` / `param ? param : this.txId` / `param === undefined ? this.txId : param`
                if let Some((idx, name)) = self.resolve_param_like(&c.consequent)
                    && let Some(field) = self.resolve_this_field(&c.alternate)
                {
                    return Some((idx, name, field));
                }
                if let Some((idx, name)) = self.resolve_param_like(&c.alternate)
                    && let Some(field) = self.resolve_this_field(&c.consequent)
                {
                    return Some((idx, name, field));
                }
                None
            }
            _ => None,
        }
    }

    fn resolve_param_like(&self, expr: &Expression) -> Option<(usize, String)> {
        let Expression::Identifier(id) = unwrap_expr(expr) else { return None };
        let sym = self.cx.index().symbol(id)?;
        if let Some((idx, name)) = self.params.get(&sym) {
            return Some((*idx, name.clone()));
        }
        match self.locals.get(&sym) {
            Some(LocalOrigin::BareParam { param_index, param_name })
            | Some(LocalOrigin::ParamWithFallback { param_index, param_name, .. }) => Some((*param_index, param_name.clone())),
            _ => None,
        }
    }

    fn resolve_this_field(&self, expr: &Expression) -> Option<String> {
        let e = unwrap_expr(expr);
        if let Some(field) = this_field_name(e) {
            return Some(field);
        }
        if let Expression::Identifier(id) = e
            && let Some(sym) = self.cx.index().symbol(id)
            && let Some(LocalOrigin::ThisField(field)) = self.locals.get(&sym)
        {
            return Some(field.clone());
        }
        None
    }

    fn classify_forward(&self, expr: &Expression, shorthand_prop: Option<(&str, oxc_span::Span)>) -> Option<TxForwardExpr> {
        let origin = self.classify_origin(expr)?;
        let (edit_span, sh_prop) = match shorthand_prop {
            Some((key, prop_span)) => (prop_span, Some(key.to_string())),
            None => (expr.span(), None),
        };
        let expr_text = self.cx.text().get(expr.span().start as usize..expr.span().end as usize).unwrap_or_default().trim().to_string();
        match origin {
            LocalOrigin::ThisField(field) => Some(TxForwardExpr::ThisField(field)),
            LocalOrigin::ParamWithFallback { param_index, param_name, fallback_field } => {
                Some(TxForwardExpr::ParamWithFallback { param_index, param_name, fallback_field })
            }
            LocalOrigin::BareParam { param_index, param_name } => Some(TxForwardExpr::BareParam {
                param_index,
                param_name,
                rewrite: TxRewriteSite { start: edit_span.start, end: edit_span.end, expr_text, shorthand_prop: sh_prop },
            }),
            LocalOrigin::LiteralUndefined => Some(TxForwardExpr::LiteralUndefined {
                rewrite: TxRewriteSite { start: edit_span.start, end: edit_span.end, expr_text: String::new(), shorthand_prop: sh_prop },
            }),
        }
    }

    fn walk_expr(&mut self, expr: &'a Expression<'a>) {
        match unwrap_expr(expr) {
            Expression::NewExpression(ne) => {
                if let Some(target_name) = expr_ident_name(&ne.callee)
                    && target_name != self.class_name
                    && !is_builtin_ctor(&target_name)
                {
                    let import = match unwrap_expr(&ne.callee) {
                        Expression::Identifier(id) => self.cx.index().symbol(id).and_then(|s| self.bindings.get(&s).cloned()),
                        _ => None,
                    };
                    for (arg_idx, arg) in ne.arguments.iter().enumerate() {
                        let Some(e) = arg.as_expression() else { continue };
                        if let Expression::ObjectExpression(obj) = unwrap_expr(e) {
                            self.record_object_driver_props(&target_name, obj);
                        } else if let Some(forwarding) = self.classify_forward(e, None) {
                            let sp = e.span();
                            self.sinks.push(QuerySinkFact {
                                kind: QuerySinkKind::PreparedCtor {
                                    class_name: target_name.clone(),
                                    import: import.clone(),
                                    arg_index: arg_idx,
                                },
                                forwarding,
                                span: self.cx.span(sp.start, sp.end),
                            });
                        }
                    }
                }
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::CallExpression(call) => {
                if let Some(sink_name) = driver_call_sink_name(&call.callee) {
                    for arg in &call.arguments {
                        let Some(e) = arg.as_expression() else { continue };
                        if let Expression::ObjectExpression(obj) = unwrap_expr(e) {
                            self.record_object_driver_props(&sink_name, obj);
                        } else if !matches!(unwrap_expr(e), Expression::NewExpression(_))
                            && let Some(forwarding) = self.classify_forward(e, None)
                        {
                            let sp = e.span();
                            self.sinks.push(QuerySinkFact {
                                kind: QuerySinkKind::DirectDriver { driver_sink: sink_name.clone(), command_prop: None },
                                forwarding,
                                span: self.cx.span(sp.start, sp.end),
                            });
                        }
                    }
                }
                self.walk_expr(&call.callee);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::AwaitExpression(a) => self.walk_expr(&a.argument),
            Expression::AssignmentExpression(a) => self.walk_expr(&a.right),
            Expression::ConditionalExpression(c) => {
                self.walk_expr(&c.test);
                self.walk_expr(&c.consequent);
                self.walk_expr(&c.alternate);
            }
            Expression::LogicalExpression(l) => {
                self.walk_expr(&l.left);
                self.walk_expr(&l.right);
            }
            Expression::ArrowFunctionExpression(a) => match arrow_body(&a.body) {
                Some(BodyRef::Block(b)) => self.walk_stmts(&b.statements),
                Some(BodyRef::Expr(e)) => self.walk_expr(e),
                None => {}
            },
            Expression::StaticMemberExpression(m) => self.walk_expr(&m.object),
            _ => {}
        }
    }

    fn record_object_driver_props(&mut self, sink_name: &str, obj: &ObjectExpression) {
        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
            let Some(key) = property_key_name(&p.key) else { continue };
            let sh = p.shorthand.then_some((key.as_str(), p.span));
            if let Some(forwarding) = self.classify_forward(&p.value, sh) {
                let sp = p.span;
                self.sinks.push(QuerySinkFact {
                    kind: QuerySinkKind::DirectDriver { driver_sink: sink_name.to_string(), command_prop: Some(key) },
                    forwarding,
                    span: self.cx.span(sp.start, sp.end),
                });
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Session / Builder Method Call Collector
// ---------------------------------------------------------------------------

struct CallCollectCx<'e, 's, 'a> {
    env: &'e mut ExtractEnv<'s, 'a>,
    enclosing_class: Option<&'e str>,
    enclosing_method: Option<&'e str>,
    field_types: &'e BTreeMap<String, String>,
    params: &'e BTreeMap<SymbolId, (usize, String)>,
    locals: &'e mut BTreeMap<SymbolId, LocalType>,
}

fn extract_callable_calls<'a>(
    env: &mut ExtractEnv<'_, 'a>,
    enclosing_class: Option<&str>,
    enclosing_method: Option<&str>,
    formal_params: &'a FormalParameters<'a>,
    body: BodyRef<'a>,
    field_types: &BTreeMap<String, String>,
    outer_types: &BTreeMap<SymbolId, LocalType>,
) {
    let mut locals = outer_types.clone();
    let mut params = BTreeMap::new();
    for (idx, param) in formal_params.items.iter().enumerate() {
        let Some((sym, name, ty)) = param_binding_info(param) else { continue };
        if let Some(s) = sym {
            params.insert(s, (idx, name));
            if let Some(t) = ty {
                locals.insert(s, LocalType::Typed(t));
            }
        }
    }
    let mut cx = CallCollectCx { env, enclosing_class, enclosing_method, field_types, params: &params, locals: &mut locals };
    match body {
        BodyRef::Block(b) => cx.walk_stmts(&b.statements),
        BodyRef::Expr(e) => cx.walk_expr(e),
    }
}

impl<'e, 's, 'a> CallCollectCx<'e, 's, 'a> {
    fn walk_stmts(&mut self, stmts: &'a [Statement<'a>]) {
        for stmt in stmts {
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    record_var_type(d, self.locals);
                    if let Some(init) = &d.init {
                        self.walk_expr(init);
                    }
                }
            }
            Statement::ExpressionStatement(e) => self.walk_expr(&e.expression),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.walk_expr(arg);
                }
            }
            Statement::BlockStatement(b) => self.walk_stmts(&b.body),
            Statement::IfStatement(i) => {
                self.walk_expr(&i.test);
                self.walk_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.walk_stmt(alt);
                }
            }
            Statement::TryStatement(t) => {
                self.walk_stmts(&t.block.body);
                if let Some(h) = &t.handler {
                    self.walk_stmts(&h.body.body);
                }
                if let Some(f) = &t.finalizer {
                    self.walk_stmts(&f.body);
                }
            }
            Statement::ForStatement(f) => {
                if let Some(t) = &f.test {
                    self.walk_expr(t);
                }
                if let Some(u) = &f.update {
                    self.walk_expr(u);
                }
                self.walk_stmt(&f.body);
            }
            Statement::ForOfStatement(f) => {
                self.walk_expr(&f.right);
                self.walk_stmt(&f.body);
            }
            Statement::ForInStatement(f) => {
                self.walk_expr(&f.right);
                self.walk_stmt(&f.body);
            }
            Statement::WhileStatement(w) => {
                self.walk_expr(&w.test);
                self.walk_stmt(&w.body);
            }
            Statement::SwitchStatement(sw) => {
                self.walk_expr(&sw.discriminant);
                for case in &sw.cases {
                    self.walk_stmts(&case.consequent);
                }
            }
            Statement::ThrowStatement(t) => self.walk_expr(&t.argument),
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map(|id| id.name.to_string());
                    let outer = self.locals.clone();
                    extract_callable_calls(self.env, None, name.as_deref(), &f.params, BodyRef::Block(body), &BTreeMap::new(), &outer);
                }
            }
            _ => {}
        }
    }

    fn walk_expr(&mut self, expr: &'a Expression<'a>) {
        match expr {
            Expression::CallExpression(call) => {
                self.record_member_call(call);
                self.walk_expr(&call.callee);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::NewExpression(ne) => {
                self.walk_expr(&ne.callee);
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::AwaitExpression(a) => self.walk_expr(&a.argument),
            Expression::ParenthesizedExpression(p) => self.walk_expr(&p.expression),
            Expression::TSAsExpression(t) => self.walk_expr(&t.expression),
            Expression::TSSatisfiesExpression(t) => self.walk_expr(&t.expression),
            Expression::TSNonNullExpression(t) => self.walk_expr(&t.expression),
            Expression::AssignmentExpression(a) => self.walk_expr(&a.right),
            Expression::BinaryExpression(b) => {
                self.walk_expr(&b.left);
                self.walk_expr(&b.right);
            }
            Expression::LogicalExpression(l) => {
                self.walk_expr(&l.left);
                self.walk_expr(&l.right);
            }
            Expression::ConditionalExpression(c) => {
                self.walk_expr(&c.test);
                self.walk_expr(&c.consequent);
                self.walk_expr(&c.alternate);
            }
            Expression::SequenceExpression(s) => {
                for e in &s.expressions {
                    self.walk_expr(e);
                }
            }
            Expression::UnaryExpression(u) => self.walk_expr(&u.argument),
            Expression::StaticMemberExpression(m) => self.walk_expr(&m.object),
            Expression::ComputedMemberExpression(m) => {
                self.walk_expr(&m.object);
                self.walk_expr(&m.expression);
            }
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(e) = el.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => self.walk_expr(&p.value),
                        ObjectPropertyKind::SpreadProperty(sp) => self.walk_expr(&sp.argument),
                        ObjectPropertyKind::MethodProperty(m) => {
                            if let Some(body) = &m.value.body {
                                let outer = self.locals.clone();
                                extract_callable_calls(
                                    self.env,
                                    self.enclosing_class,
                                    self.enclosing_method,
                                    &m.value.params,
                                    BodyRef::Block(body),
                                    self.field_types,
                                    &outer,
                                );
                            }
                        }
                    }
                }
            }
            Expression::ArrowFunctionExpression(a) => {
                // Arrow functions inherit `this`, `enclosing_class`, `enclosing_method`, and outer `params`
                // (e.g. `tracer.startActiveSpan('...', () => this.session.prepareQuery(..., name))`).
                for param in &a.params.items {
                    if let Some((Some(sym), _, Some(ty))) = param_binding_info(param) {
                        self.locals.insert(sym, LocalType::Typed(ty));
                    }
                }
                match arrow_body(&a.body) {
                    Some(BodyRef::Block(b)) => self.walk_stmts(&b.statements),
                    Some(BodyRef::Expr(e)) => self.walk_expr(e),
                    None => {}
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let outer = self.locals.clone();
                    extract_callable_calls(
                        self.env,
                        None,
                        f.id.as_ref().map(|i| i.name.as_str()),
                        &f.params,
                        BodyRef::Block(body),
                        &BTreeMap::new(),
                        &outer,
                    );
                }
            }
            Expression::ChainExpression(c) => {
                if let ChainElement::CallExpression(call) = &c.expression {
                    self.record_member_call(call);
                    self.walk_expr(&call.callee);
                    for arg in &call.arguments {
                        if let Some(e) = arg.as_expression() {
                            self.walk_expr(e);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn record_member_call(&mut self, call: &CallExpression) {
        let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return };
        let method_name = mem.property.name.as_str();
        if is_ignored_method(method_name) {
            return;
        }
        let Some(receiver) = self.classify_receiver(&mem.object) else { return };

        let mut args = Vec::with_capacity(call.arguments.len());
        let mut has_spread = false;
        for arg in &call.arguments {
            match arg {
                Argument::SpreadElement(_) => {
                    has_spread = true;
                    break;
                }
                _ => {
                    let Some(e) = arg.as_expression() else {
                        args.push(CallArgState::Other);
                        continue;
                    };
                    args.push(self.classify_call_arg(e));
                }
            }
        }

        self.env.facts.method_calls.push(SessionCallFact {
            method_name: method_name.to_string(),
            receiver,
            enclosing_class: self.enclosing_class.map(str::to_string),
            enclosing_method: self.enclosing_method.map(str::to_string),
            args,
            has_spread,
            span: self.env.cx.span(call.span.start, call.span.end),
        });
    }

    fn classify_receiver(&self, obj: &Expression) -> Option<ReceiverHint> {
        match unwrap_expr(obj) {
            Expression::ThisExpression(_) => Some(ReceiverHint::This { enclosing_class: self.enclosing_class.map(str::to_string) }),
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if is_builtin_receiver(name) {
                    return None;
                }
                if let Some(sym) = self.env.cx.index().symbol(id)
                    && let Some(lt) = self.locals.get(&sym)
                {
                    return Some(match lt {
                        LocalType::Typed(t) => ReceiverHint::Typed(t.clone()),
                        LocalType::NewInstance(t) => ReceiverHint::NewInstance(t.clone()),
                    });
                }
                Some(ReceiverHint::Untyped { name: name.to_string() })
            }
            Expression::StaticMemberExpression(mem) => {
                let prop = mem.property.name.as_str();
                if matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) {
                    if let Some(ty) = self.field_types.get(prop) {
                        return Some(ReceiverHint::Typed(ty.clone()));
                    }
                    return Some(ReceiverHint::Untyped { name: prop.to_string() });
                }
                Some(ReceiverHint::Untyped { name: prop.to_string() })
            }
            Expression::PrivateFieldExpression(pf) => {
                let field = format!("#{}", pf.field.name);
                if matches!(unwrap_expr(&pf.object), Expression::ThisExpression(_))
                    && let Some(ty) = self.field_types.get(&field)
                {
                    return Some(ReceiverHint::Typed(ty.clone()));
                }
                Some(ReceiverHint::Untyped { name: field })
            }
            Expression::NewExpression(ne) => expr_ident_name(&ne.callee).map(ReceiverHint::NewInstance),
            _ => None,
        }
    }

    fn classify_call_arg(&self, expr: &Expression) -> CallArgState {
        let e = unwrap_expr(expr);
        if is_undefined_expr(e) {
            return CallArgState::ExplicitUndefined;
        }
        if let Expression::StringLiteral(s) = e
            && let Some(val) = s.value.as_str()
        {
            return CallArgState::StringLiteral(val.to_string());
        }
        if let Some(field) = this_field_name(e) {
            return CallArgState::ThisField(field);
        }
        if let Expression::Identifier(id) = e
            && let Some(sym) = self.env.cx.index().symbol(id)
            && let Some((param_index, param_name)) = self.params.get(&sym)
        {
            return CallArgState::ForwardedParam { param_index: *param_index, param_name: param_name.clone() };
        }
        CallArgState::Other
    }
}

// ---------------------------------------------------------------------------
// AST helpers
// ---------------------------------------------------------------------------

fn arrow_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<BodyRef<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(BodyRef::Block(b)),
        other => other.as_expression().map(BodyRef::Expr),
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn unwrap_await_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        expr = unwrap_expr(expr);
        if let Expression::AwaitExpression(a) = expr {
            expr = &a.argument;
        } else {
            return expr;
        }
    }
}

fn is_undefined_expr(expr: &Expression) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name == "undefined",
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void,
        _ => false,
    }
}

fn is_nullish_compare(cx: &Cx, b: &BinaryExpression) -> Option<SymbolId> {
    let left = unwrap_expr(&b.left);
    let right = unwrap_expr(&b.right);
    if (is_undefined_expr(right) || matches!(right, Expression::NullLiteral(_)))
        && let Expression::Identifier(id) = left
    {
        return cx.index().symbol(id);
    }
    if (is_undefined_expr(left) || matches!(left, Expression::NullLiteral(_)))
        && let Expression::Identifier(id) = right
    {
        return cx.index().symbol(id);
    }
    None
}

fn this_field_name(expr: &Expression) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        Expression::PrivateFieldExpression(pf) if matches!(unwrap_expr(&pf.object), Expression::ThisExpression(_)) => {
            Some(format!("#{}", pf.field.name))
        }
        _ => None,
    }
}

fn this_assignment_field(target: &AssignmentTarget) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(m.property.name.to_string())
        }
        AssignmentTarget::PrivateFieldExpression(pf) if matches!(unwrap_expr(&pf.object), Expression::ThisExpression(_)) => {
            Some(format!("#{}", pf.field.name))
        }
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey) -> Option<String> {
    match key {
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        _ => local::key_name(key).map(str::to_string),
    }
}

fn expr_ident_name(expr: &Expression) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    }
}

fn expr_callee_name(expr: &Expression) -> String {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.to_string(),
        Expression::StaticMemberExpression(m) => m.property.name.to_string(),
        Expression::PrivateFieldExpression(pf) => pf.field.name.to_string(),
        _ => String::new(),
    }
}

fn ts_type_name(ty: &TSType) -> Option<String> {
    match ty {
        TSType::TSTypeReference(tr) => {
            let name = ts_type_name_str(&tr.type_name)?;
            if matches!(name.as_str(), "Record" | "Partial" | "Required" | "Readonly" | "Pick" | "Omit" | "Promise" | "Array") {
                return None;
            }
            Some(name)
        }
        TSType::TSParenthesizedType(p) => ts_type_name(&p.type_annotation),
        TSType::TSUnionType(u) => {
            let mut found: Option<String> = None;
            for member in &u.types {
                if matches!(member, TSType::TSUndefinedKeyword(_) | TSType::TSNullKeyword(_)) {
                    continue;
                }
                let name = ts_type_name(member)?;
                if found.is_some() {
                    return None;
                }
                found = Some(name);
            }
            found
        }
        _ => None,
    }
}

fn ts_type_name_str(name: &TSTypeName) -> Option<String> {
    match name {
        TSTypeName::IdentifierReference(id) => Some(id.name.to_string()),
        TSTypeName::QualifiedName(q) => Some(q.right.name.to_string()),
        TSTypeName::ThisExpression(_) => None,
    }
}

fn param_binding_info(param: &FormalParameter) -> Option<(Option<SymbolId>, String, Option<String>)> {
    match &param.pattern {
        BindingPattern::BindingIdentifier(id) => {
            let ty = param.type_annotation.as_ref().and_then(|a| ts_type_name(&a.type_annotation));
            Some((id.symbol_id.get(), id.name.to_string(), ty))
        }
        BindingPattern::AssignmentPattern(ap) => {
            let BindingPattern::BindingIdentifier(id) = &ap.left else { return None };
            let ty = param.type_annotation.as_ref().and_then(|a| ts_type_name(&a.type_annotation));
            Some((id.symbol_id.get(), id.name.to_string(), ty))
        }
        _ => None,
    }
}

fn record_var_type(d: &oxc_ast::ast::VariableDeclarator, locals: &mut BTreeMap<SymbolId, LocalType>) {
    let BindingPattern::BindingIdentifier(id) = &d.id else { return };
    let Some(sym) = id.symbol_id.get() else { return };
    if let Some(ty) = d.type_annotation.as_ref().and_then(|a| ts_type_name(&a.type_annotation)) {
        locals.insert(sym, LocalType::Typed(ty));
        return;
    }
    if let Some(init) = d.init.as_ref().map(unwrap_await_expr)
        && let Expression::NewExpression(ne) = init
        && let Some(cls) = expr_ident_name(&ne.callee)
    {
        locals.insert(sym, LocalType::NewInstance(cls));
    }
}

fn is_begin_expr(expr: &Expression) -> bool {
    match unwrap_await_expr(expr) {
        Expression::NewExpression(ne) => is_begin_name(&expr_callee_name(&ne.callee)),
        Expression::CallExpression(call) => {
            if is_begin_name(&expr_callee_name(&call.callee)) {
                return true;
            }
            call.arguments.iter().any(|a| {
                a.as_expression()
                    .map(unwrap_expr)
                    .is_some_and(|e| matches!(e, Expression::NewExpression(ne) if is_begin_name(&expr_callee_name(&ne.callee))))
            })
        }
        Expression::StaticMemberExpression(m) => is_begin_expr(&m.object),
        _ => false,
    }
}

fn is_begin_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower == "begin"
        || lower.contains("begintrans")
        || lower.contains("starttrans")
        || lower.contains("begintx")
        || lower.contains("starttx")
}

fn is_terminal_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("commit") || lower.contains("rollback") || lower.contains("aborttrans") || lower.contains("aborttx")
}

fn driver_call_sink_name(callee: &Expression) -> Option<String> {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(callee) else { return None };
    let method = mem.property.name.as_str();
    let is_driver_method = matches!(
        method,
        "send" | "execute" | "executeStatement" | "query" | "run" | "exec" | "request" | "dispatch" | "invoke" | "raw" | "batch"
    );
    if !is_driver_method {
        return None;
    }
    // Exclude direct `this.execute(...)` / `this.query(...)` on the session itself (those are recursive/peer session methods).
    if matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) {
        return None;
    }
    let obj_name = match unwrap_expr(&mem.object) {
        Expression::Identifier(id) => id.name.as_str(),
        Expression::StaticMemberExpression(m) => m.property.name.as_str(),
        Expression::PrivateFieldExpression(pf) => pf.field.name.as_str(),
        _ => "driver",
    };
    Some(format!("{obj_name}.{method}"))
}

fn is_builtin_ctor(name: &str) -> bool {
    matches!(
        name,
        "Error"
            | "TypeError"
            | "RangeError"
            | "SyntaxError"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Date"
            | "URL"
            | "URLSearchParams"
            | "RegExp"
            | "Promise"
            | "Array"
            | "Uint8Array"
            | "Int8Array"
            | "Uint16Array"
            | "Uint32Array"
            | "Int32Array"
            | "ArrayBuffer"
            | "DataView"
            | "Headers"
            | "Request"
            | "Response"
            | "TextEncoder"
            | "TextDecoder"
            | "AbortController"
            | "FormData"
    )
}

fn is_builtin_receiver(name: &str) -> bool {
    matches!(
        name,
        "console"
            | "Math"
            | "Object"
            | "Array"
            | "JSON"
            | "Promise"
            | "Number"
            | "String"
            | "Boolean"
            | "Symbol"
            | "Reflect"
            | "Date"
            | "Buffer"
            | "process"
            | "window"
            | "document"
            | "globalThis"
            | "Error"
            | "RegExp"
            | "Intl"
    )
}

fn is_ignored_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter"
            | "forEach"
            | "reduce"
            | "flatMap"
            | "some"
            | "every"
            | "find"
            | "findIndex"
            | "includes"
            | "indexOf"
            | "lastIndexOf"
            | "slice"
            | "splice"
            | "push"
            | "pop"
            | "shift"
            | "unshift"
            | "concat"
            | "join"
            | "split"
            | "trim"
            | "trimStart"
            | "trimEnd"
            | "replace"
            | "replaceAll"
            | "match"
            | "test"
            | "startsWith"
            | "endsWith"
            | "toLowerCase"
            | "toUpperCase"
            | "toString"
            | "valueOf"
            | "has"
            | "set"
            | "clear"
            | "keys"
            | "entries"
            | "add"
            | "then"
            | "catch"
            | "finally"
            | "log"
            | "warn"
            | "error"
            | "info"
            | "debug"
            | "trace"
            | "bind"
            | "call"
            | "apply"
            | "assign"
            | "freeze"
            | "parse"
            | "stringify"
            | "resolve"
            | "reject"
            | "allSettled"
            | "race"
            | "any"
            | "emit"
            | "on"
            | "off"
            | "once"
            | "addEventListener"
            | "removeEventListener"
    )
}
