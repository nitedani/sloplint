//! Extract wire-protocol binary encoders, admission guards, and identity flow links from Oxc ASTs.

use super::extract::ImportBindings;
use super::local::{self, Cx};
use crate::finding::Span;
use crate::model::{
    AdmissionCheck, CallableKey, CheckedTarget, ClassFieldAssign, ClassFieldUse, ConstraintExpr, FileKind, FlowSink, GuardRewriteKind,
    GuardRewriteSite, IntConstraint, PredicateGuardSite, ValueFlowSite, WireCallRef, WireEncoderFact, WireForwardEdge, WireIdentityFacts,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentExpression, AssignmentTarget, BinaryExpression, BindingPattern, CallExpression, Class,
    ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ForStatementInit, FormalParameters, FunctionBody,
    MethodDefinitionKind, NewExpression, ObjectPropertyKind, Statement, TSType, TSTypeName, VariableDeclaration, VariableDeclarationKind,
};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, LogicalOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};

const MAX_SAFE_INT: i128 = 9_007_199_254_740_991; // 2^53 - 1

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BufKind {
    Uint8,
    Uint16,
    DataView,
}

#[derive(Clone, Debug)]
struct AliasEntry {
    target: CheckedTarget,
    wrapped: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum EncodedKey {
    Param(usize, String),
    ThisField(String),
    Local(String),
    Property { prop: String, object_hint: Option<String> },
}

#[derive(Default, Clone, Debug)]
struct BitUse {
    /// Bitmask of byte shifts observed: bit 0 = shift 0, bit 1 = shift 8, bit 2 = shift 16, bit 3 = shift 24.
    shift_mask: u8,
    /// Explicit typed API width (`setUint8` / `setUint16` / `Uint16Array` / `setUint32`).
    direct_width: Option<u8>,
    /// True if 32-bit encoding was observed on this target.
    is_wide: bool,
    /// Representative span where the encoding occurs.
    span: Option<oxc_span::Span>,
}

impl BitUse {
    fn record_shift(&mut self, shift: u8, span: oxc_span::Span) {
        match shift {
            0 => self.shift_mask |= 1 << 0,
            8 => self.shift_mask |= 1 << 1,
            16 => {
                self.shift_mask |= 1 << 2;
                self.is_wide = true;
            }
            24 => {
                self.shift_mask |= 1 << 3;
                self.is_wide = true;
            }
            _ => self.is_wide = true,
        }
        self.span.get_or_insert(span);
    }

    fn record_direct(&mut self, width: u8, span: oxc_span::Span) {
        if width >= 24 {
            self.is_wide = true;
            return;
        }
        self.direct_width = Some(self.direct_width.map_or(width, |prev| prev.max(width)));
        self.span.get_or_insert(span);
    }

    fn inferred_width(&self) -> Option<u8> {
        if self.is_wide {
            return None;
        }
        if let Some(w) = self.direct_width {
            return matches!(w, 8 | 16).then_some(w);
        }
        match self.shift_mask {
            0b0011 => Some(16),
            0b0001 => Some(8),
            _ => None,
        }
    }
}

enum BodyRef<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

struct ExtractEnv<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    bindings: &'s ImportBindings,
    top_consts: &'s BTreeMap<SymbolId, i128>,
    facts: &'s mut WireIdentityFacts,
}

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> WireIdentityFacts {
    if cx.kind != FileKind::Source {
        return WireIdentityFacts::default();
    }
    let Some(AstKind::Program(program)) = cx.nodes().next().map(|n| n.kind()) else {
        return WireIdentityFacts::default();
    };
    let top_consts = collect_top_consts(cx, &program.body);
    let mut facts = WireIdentityFacts::default();
    let mut env = ExtractEnv { cx, bindings, top_consts: &top_consts, facts: &mut facts };

    for stmt in &program.body {
        extract_top_stmt(&mut env, stmt);
    }
    facts
}

fn extract_top_stmt<'a>(env: &mut ExtractEnv<'_, 'a>, stmt: &'a Statement<'a>) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body) {
                let key = CallableKey::Function(id.name.to_string());
                analyze_callable(env, key, None, &f.params, BodyRef::Block(body));
            }
        }
        Statement::ClassDeclaration(c) => {
            extract_class(env, c);
        }
        Statement::VariableDeclaration(v) => {
            extract_var_decl(env, v);
        }
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    let key = CallableKey::Function(id.name.to_string());
                    analyze_callable(env, key, None, &f.params, BodyRef::Block(body));
                }
            }
            Declaration::ClassDeclaration(c) => {
                extract_class(env, c);
            }
            Declaration::VariableDeclaration(v) => {
                extract_var_decl(env, v);
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    analyze_callable(env, CallableKey::Function(name), None, &f.params, BodyRef::Block(body));
                }
            }
            ExportDefaultDeclarationKind::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    analyze_callable(env, CallableKey::Function(name), None, &f.params, BodyRef::Block(body));
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                if let Some(body) = arrow_body(&a.body) {
                    analyze_callable(env, CallableKey::Function("default".to_string()), None, &a.params, body);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                extract_class(env, c);
            }
            _ => {}
        },
        _ => {}
    }
}

fn extract_var_decl<'a>(env: &mut ExtractEnv<'_, 'a>, v: &'a VariableDeclaration<'a>) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = d.init.as_ref().map(unwrap_expr) else { continue };
        let var_name = id.name.to_string();
        match init {
            Expression::ArrowFunctionExpression(a) => {
                if let Some(body) = arrow_body(&a.body) {
                    analyze_callable(env, CallableKey::Function(var_name), None, &a.params, body);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    analyze_callable(env, CallableKey::Function(var_name), None, &f.params, BodyRef::Block(body));
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            let Some(method) = local::key_name(&p.key) else { continue };
                            let val = unwrap_expr(&p.value);
                            let key = CallableKey::ObjectMethod { object: var_name.clone(), method: method.to_string() };
                            match val {
                                Expression::ArrowFunctionExpression(a) => {
                                    if let Some(body) = arrow_body(&a.body) {
                                        analyze_callable(env, key, None, &a.params, body);
                                    }
                                }
                                Expression::FunctionExpression(f) => {
                                    if let Some(body) = &f.body {
                                        analyze_callable(env, key, None, &f.params, BodyRef::Block(body));
                                    }
                                }
                                _ => {}
                            }
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            let Some(method) = local::key_name(&m.key) else { continue };
                            let Some(body) = &m.value.body else { continue };
                            let key = CallableKey::ObjectMethod { object: var_name.clone(), method: method.to_string() };
                            analyze_callable(env, key, None, &m.value.params, BodyRef::Block(body));
                        }
                        ObjectPropertyKind::SpreadProperty(_) => {}
                    }
                }
            }
            Expression::ClassExpression(c) => {
                extract_class_named(env, &var_name, c);
            }
            _ => {}
        }
    }
}

fn extract_class<'a>(env: &mut ExtractEnv<'_, 'a>, c: &'a Class<'a>) {
    let class_name = c.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
    extract_class_named(env, &class_name, c);
}

fn extract_class_named<'a>(env: &mut ExtractEnv<'_, 'a>, class_name: &str, c: &'a Class<'a>) {
    for elem in &c.body.body {
        match elem {
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                let mut ctor_params: BTreeMap<SymbolId, (usize, String)> = BTreeMap::new();
                for (idx, param) in m.value.params.items.iter().enumerate() {
                    let BindingPattern::BindingIdentifier(id) = &param.pattern else { continue };
                    let name = id.name.to_string();
                    if let Some(sym) = id.symbol_id.get() {
                        ctor_params.insert(sym, (idx, name.clone()));
                    }
                    if param.accessibility.is_some() || param.readonly || param.r#override {
                        env.facts.class_field_assigns.push(ClassFieldAssign {
                            class: class_name.to_string(),
                            param_index: idx,
                            param_name: name.clone(),
                            field_name: name,
                        });
                    }
                }
                if let Some(body) = &m.value.body {
                    collect_ctor_this_assigns(env.cx, class_name, &ctor_params, &body.statements, env.facts);
                    analyze_callable(
                        env,
                        CallableKey::ClassCtor(class_name.to_string()),
                        Some(class_name),
                        &m.value.params,
                        BodyRef::Block(body),
                    );
                }
            }
            ClassElement::MethodDefinition(m) => {
                let Some(method) = local::key_name(&m.key) else { continue };
                let Some(body) = &m.value.body else { continue };
                analyze_callable(
                    env,
                    CallableKey::ClassMethod { class: class_name.to_string(), method: method.to_string() },
                    Some(class_name),
                    &m.value.params,
                    BodyRef::Block(body),
                );
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(method) = local::key_name(&p.key) else { continue };
                let Some(val) = p.value.as_ref().map(unwrap_expr) else { continue };
                let key = CallableKey::ClassMethod { class: class_name.to_string(), method: method.to_string() };
                match val {
                    Expression::ArrowFunctionExpression(a) => {
                        if let Some(body) = arrow_body(&a.body) {
                            analyze_callable(env, key, Some(class_name), &a.params, body);
                        }
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            analyze_callable(env, key, Some(class_name), &f.params, BodyRef::Block(body));
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

fn collect_ctor_this_assigns(
    cx: &Cx,
    class_name: &str,
    ctor_params: &BTreeMap<SymbolId, (usize, String)>,
    stmts: &[Statement],
    facts: &mut WireIdentityFacts,
) {
    for stmt in stmts {
        let Statement::ExpressionStatement(es) = stmt else { continue };
        let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression) else { continue };
        if assign.operator != AssignmentOperator::Assign {
            continue;
        }
        let Some(field) = this_field_from_assign_target(&assign.left) else { continue };
        let Expression::Identifier(id) = unwrap_expr(&assign.right) else { continue };
        let Some(sym) = cx.index().symbol(id) else { continue };
        if let Some((param_index, param_name)) = ctor_params.get(&sym) {
            facts.class_field_assigns.push(ClassFieldAssign {
                class: class_name.to_string(),
                param_index: *param_index,
                param_name: param_name.clone(),
                field_name: field,
            });
        }
    }
}

fn arrow_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<BodyRef<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(BodyRef::Block(b)),
        other => other.as_expression().map(BodyRef::Expr),
    }
}

struct CallableState<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    bindings: &'s ImportBindings,
    consts: BTreeMap<SymbolId, i128>,
    enclosing: CallableKey,
    enclosing_class: Option<String>,
    anchor: String,
    params: BTreeMap<SymbolId, (usize, String)>,
    buf_kinds: BTreeMap<SymbolId, BufKind>,
    aliases: BTreeMap<SymbolId, AliasEntry>,
    wrapped_syms: BTreeSet<SymbolId>,
    bit_uses: BTreeMap<EncodedKey, BitUse>,
    facts: &'s mut WireIdentityFacts,
}

fn analyze_callable<'a>(
    env: &mut ExtractEnv<'_, 'a>,
    enclosing: CallableKey,
    enclosing_class: Option<&str>,
    params: &'a FormalParameters<'a>,
    body: BodyRef<'a>,
) {
    let mut param_map = BTreeMap::new();
    let mut buf_kinds = BTreeMap::new();
    for (idx, p) in params.items.iter().enumerate() {
        let BindingPattern::BindingIdentifier(id) = &p.pattern else { continue };
        let Some(sym) = id.symbol_id.get() else { continue };
        param_map.insert(sym, (idx, id.name.to_string()));
        if let Some(ann) = &p.type_annotation
            && let Some(bk) = buf_kind_from_ts_type(&ann.type_annotation)
        {
            buf_kinds.insert(sym, bk);
        }
    }
    let anchor = callable_anchor(&enclosing);
    let mut state = CallableState {
        cx: env.cx,
        bindings: env.bindings,
        consts: env.top_consts.clone(),
        enclosing,
        enclosing_class: enclosing_class.map(str::to_string),
        anchor,
        params: param_map,
        buf_kinds,
        aliases: BTreeMap::new(),
        wrapped_syms: BTreeSet::new(),
        bit_uses: BTreeMap::new(),
        facts: env.facts,
    };

    match body {
        BodyRef::Block(block) => {
            state.walk_stmt_list(&block.statements, block.span);
        }
        BodyRef::Expr(expr) => {
            state.walk_expr(expr);
            state.record_return_predicate(expr, expr.span());
        }
    }

    state.flush_bit_uses();
}

fn callable_anchor(key: &CallableKey) -> String {
    match key {
        CallableKey::Function(name) => name.clone(),
        CallableKey::ObjectMethod { object, method } => format!("{object}.{method}"),
        CallableKey::ClassCtor(class) => format!("{class}.constructor"),
        CallableKey::ClassMethod { class, method } => format!("{class}.{method}"),
    }
}

impl<'s, 'a> CallableState<'s, 'a> {
    fn flush_bit_uses(&mut self) {
        let bit_uses = std::mem::take(&mut self.bit_uses);
        for (key, bit_use) in bit_uses {
            let Some(width_bits) = bit_use.inferred_width() else { continue };
            let span = bit_use.span.map_or(Span::default(), |s| self.cx.span(s.start, s.end));
            match key {
                EncodedKey::Param(param_index, param_name) => {
                    self.facts.encoders.push(WireEncoderFact {
                        callable: self.enclosing.clone(),
                        param_index,
                        param_name: param_name.clone(),
                        width_bits,
                        span,
                        anchor: self.anchor.clone(),
                    });
                    self.facts.value_flows.push(ValueFlowSite {
                        enclosing: self.enclosing.clone(),
                        target: CheckedTarget::Local { name: param_name, param_index: Some(param_index) },
                        sink: FlowSink::DirectEncode { width_bits, anchor: self.anchor.clone() },
                        wrapped: false,
                        span,
                    });
                }
                EncodedKey::ThisField(field_name) => {
                    if let Some(class) = &self.enclosing_class {
                        self.facts.class_field_uses.push(ClassFieldUse {
                            class: class.clone(),
                            field_name,
                            sink: FlowSink::DirectEncode { width_bits, anchor: self.anchor.clone() },
                            wrapped: false,
                            span,
                        });
                    }
                }
                EncodedKey::Local(name) => {
                    self.facts.value_flows.push(ValueFlowSite {
                        enclosing: self.enclosing.clone(),
                        target: CheckedTarget::Local { name, param_index: None },
                        sink: FlowSink::DirectEncode { width_bits, anchor: self.anchor.clone() },
                        wrapped: false,
                        span,
                    });
                }
                EncodedKey::Property { prop, object_hint } => {
                    self.facts.value_flows.push(ValueFlowSite {
                        enclosing: self.enclosing.clone(),
                        target: CheckedTarget::Property { prop, object_hint },
                        sink: FlowSink::DirectEncode { width_bits, anchor: self.anchor.clone() },
                        wrapped: false,
                        span,
                    });
                }
            }
        }
    }

    fn walk_stmt_list(&mut self, stmts: &'a [Statement<'a>], block_span: oxc_span::Span) {
        for (idx, stmt) in stmts.iter().enumerate() {
            let tail_span = oxc_span::Span::new(stmt.span().end, block_span.end);
            self.walk_stmt(stmt, tail_span, idx + 1 < stmts.len());
        }
    }

    fn walk_stmt(&mut self, stmt: &'a Statement<'a>, tail_span: oxc_span::Span, has_following: bool) {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    self.handle_var_declarator(d);
                }
            }
            Statement::ExpressionStatement(es) => {
                self.walk_expr(&es.expression);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    self.walk_expr(arg);
                    self.record_return_predicate(arg, ret.span);
                }
            }
            Statement::ThrowStatement(t) => {
                self.walk_expr(&t.argument);
            }
            Statement::BlockStatement(b) => {
                self.walk_stmt_list(&b.body, b.span);
            }
            Statement::IfStatement(if_stmt) => {
                self.walk_expr(&if_stmt.test);
                let rejects = stmt_rejects(&if_stmt.consequent);
                if rejects {
                    let scope = if has_following { tail_span } else { if_stmt.span };
                    self.record_guard_if(&if_stmt.test, if_stmt.span, scope, true);
                } else {
                    self.record_guard_if(&if_stmt.test, if_stmt.span, if_stmt.consequent.span(), false);
                }
                self.walk_stmt(&if_stmt.consequent, if_stmt.consequent.span(), false);
                if let Some(alt) = &if_stmt.alternate {
                    if !rejects && stmt_rejects(alt) {
                        let scope = if has_following { tail_span } else { if_stmt.span };
                        self.record_guard_if(&if_stmt.test, if_stmt.span, scope, false);
                    }
                    self.walk_stmt(alt, alt.span(), false);
                }
            }
            Statement::ForOfStatement(f) => {
                self.walk_expr(&f.right);
                self.walk_stmt(&f.body, f.body.span(), false);
            }
            Statement::ForInStatement(f) => {
                self.walk_expr(&f.right);
                self.walk_stmt(&f.body, f.body.span(), false);
            }
            Statement::ForStatement(f) => {
                if let Some(ForStatementInit::VariableDeclaration(v)) = &f.init {
                    for d in &v.declarations {
                        self.handle_var_declarator(d);
                    }
                }
                if let Some(test) = &f.test {
                    self.walk_expr(test);
                }
                if let Some(update) = &f.update {
                    self.walk_expr(update);
                }
                self.walk_stmt(&f.body, f.body.span(), false);
            }
            Statement::WhileStatement(w) => {
                self.walk_expr(&w.test);
                self.walk_stmt(&w.body, w.body.span(), false);
            }
            Statement::DoWhileStatement(w) => {
                self.walk_stmt(&w.body, w.body.span(), false);
                self.walk_expr(&w.test);
            }
            Statement::TryStatement(t) => {
                self.walk_stmt_list(&t.block.body, t.block.span);
                if let Some(h) = &t.handler {
                    self.walk_stmt_list(&h.body.body, h.body.span);
                }
                if let Some(f) = &t.finalizer {
                    self.walk_stmt_list(&f.body, f.span);
                }
            }
            Statement::SwitchStatement(sw) => {
                self.walk_expr(&sw.discriminant);
                for case in &sw.cases {
                    if let Some(test) = &case.test {
                        self.walk_expr(test);
                    }
                    self.walk_stmt_list(&case.consequent, case.span);
                }
            }
            Statement::LabeledStatement(l) => {
                self.walk_stmt(&l.body, l.body.span(), false);
            }
            _ => {}
        }
    }

    fn handle_var_declarator(&mut self, d: &'a oxc_ast::ast::VariableDeclarator<'a>) {
        if let Some(init) = &d.init {
            self.walk_expr(init);
        }
        match &d.id {
            BindingPattern::BindingIdentifier(id) => {
                let Some(sym) = id.symbol_id.get() else { return };
                if let Some(ann) = &d.type_annotation
                    && let Some(bk) = buf_kind_from_ts_type(&ann.type_annotation)
                {
                    self.buf_kinds.insert(sym, bk);
                }
                let Some(init) = d.init.as_ref() else { return };
                if let Some(bk) = buf_kind_from_expr(init) {
                    self.buf_kinds.insert(sym, bk);
                }
                if let Some(val) = eval_int_const(self.cx, init, &self.consts) {
                    self.consts.insert(sym, val);
                }
                let (inner, wrapped) = strip_wraparound(init, self.cx, &self.consts);
                if wrapped {
                    self.wrapped_syms.insert(sym);
                }
                if let Some(target) = self.expr_to_checked_target(inner) {
                    self.aliases.insert(sym, AliasEntry { target, wrapped });
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                let obj_hint = d.init.as_ref().and_then(|e| ident_name(unwrap_expr(e)));
                for prop in &obj.properties {
                    let Some(prop_name) = local::key_name(&prop.key) else { continue };
                    if let BindingPattern::BindingIdentifier(id) = &prop.value
                        && let Some(sym) = id.symbol_id.get()
                    {
                        self.aliases.insert(
                            sym,
                            AliasEntry {
                                target: CheckedTarget::Property { prop: prop_name.to_string(), object_hint: obj_hint.clone() },
                                wrapped: false,
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }

    fn walk_expr(&mut self, expr: &'a Expression<'a>) {
        let expr = unwrap_expr(expr);
        match expr {
            Expression::AssignmentExpression(assign) => {
                self.handle_assignment(assign);
                self.walk_expr(&assign.right);
            }
            Expression::CallExpression(call) => {
                self.handle_call(call);
                self.walk_expr(&call.callee);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::NewExpression(new_expr) => {
                self.handle_new(new_expr);
                self.walk_expr(&new_expr.callee);
                for arg in &new_expr.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.walk_expr(e);
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    if let Some(e) = elem.as_expression() {
                        self.check_masked_byte_expr(e, e.span());
                        self.walk_expr(e);
                    }
                }
            }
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
            Expression::UnaryExpression(u) => self.walk_expr(&u.argument),
            Expression::AwaitExpression(a) => self.walk_expr(&a.argument),
            Expression::SequenceExpression(s) => {
                for e in &s.expressions {
                    self.walk_expr(e);
                }
            }
            Expression::ObjectExpression(obj) => {
                for p in &obj.properties {
                    match p {
                        ObjectPropertyKind::ObjectProperty(prop) => self.walk_expr(&prop.value),
                        ObjectPropertyKind::SpreadProperty(sp) => self.walk_expr(&sp.argument),
                        ObjectPropertyKind::MethodProperty(_) => {}
                    }
                }
            }
            Expression::StaticMemberExpression(m) => self.walk_expr(&m.object),
            Expression::ComputedMemberExpression(m) => {
                self.walk_expr(&m.object);
                self.walk_expr(&m.expression);
            }
            Expression::ChainExpression(c) => match &c.expression {
                oxc_ast::ast::ChainElement::CallExpression(call) => {
                    self.handle_call(call);
                    self.walk_expr(&call.callee);
                    for arg in &call.arguments {
                        if let Some(e) = arg.as_expression() {
                            self.walk_expr(e);
                        }
                    }
                }
                oxc_ast::ast::ChainElement::StaticMemberExpression(m) => self.walk_expr(&m.object),
                oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                    self.walk_expr(&m.object);
                    self.walk_expr(&m.expression);
                }
                _ => {}
            },
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => self.walk_stmt_list(&b.statements, b.span),
                other => {
                    if let Some(e) = other.as_expression() {
                        self.walk_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(b) = &f.body {
                    self.walk_stmt_list(&b.statements, b.span);
                }
            }
            _ => {}
        }
    }

    fn handle_assignment(&mut self, assign: &'a AssignmentExpression<'a>) {
        if let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
            && let Some(sym) = self.cx.index().symbol(id)
        {
            if matches!(assign.operator, AssignmentOperator::Remainder | AssignmentOperator::BitwiseAnd)
                || strip_wraparound(&assign.right, self.cx, &self.consts).1
            {
                self.wrapped_syms.insert(sym);
            }
            return;
        }
        let AssignmentTarget::ComputedMemberExpression(mem) = &assign.left else { return };
        if assign.operator != AssignmentOperator::Assign {
            return;
        }
        let buf_kind = self.expr_buf_kind(&mem.object);
        let rhs = unwrap_expr(&assign.right);
        match buf_kind {
            Some(BufKind::Uint16) => {
                if let Some(key) = self.expr_to_encoded_key(rhs) {
                    self.bit_uses.entry(key).or_default().record_direct(16, assign.span);
                }
            }
            Some(BufKind::Uint8) => {
                if let Some((key, shift)) = self.extract_byte_shift(rhs, true) {
                    self.bit_uses.entry(key).or_default().record_shift(shift, assign.span);
                }
            }
            _ => {
                self.check_masked_byte_expr(rhs, assign.span);
            }
        }
    }

    fn check_masked_byte_expr(&mut self, expr: &'a Expression<'a>, span: oxc_span::Span) {
        if let Some((key, shift)) = self.extract_byte_shift(expr, false) {
            self.bit_uses.entry(key).or_default().record_shift(shift, span);
        }
    }

    /// Extract `(target, byte_shift)` from expressions like `v & 0xff`, `(v >> 8) & 0xff`, `(v >>> 8) & 0xff`.
    /// When `allow_unmasked` is true (e.g. storing into a `Uint8Array`), also accepts bare `v` (shift 0)
    /// and `v >> 8` / `v >>> 8` (shift 8).
    fn extract_byte_shift(&self, expr: &'a Expression<'a>, allow_unmasked: bool) -> Option<(EncodedKey, u8)> {
        let expr = unwrap_expr(expr);
        if let Expression::BinaryExpression(bin) = expr
            && bin.operator == BinaryOperator::BitwiseAnd
        {
            let (val_expr, mask_expr) = if eval_int_const(self.cx, &bin.right, &self.consts) == Some(0xff) {
                (&bin.left, &bin.right)
            } else if eval_int_const(self.cx, &bin.left, &self.consts) == Some(0xff) {
                (&bin.right, &bin.left)
            } else {
                return None;
            };
            let _ = mask_expr;
            return self.extract_shifted_target(unwrap_expr(val_expr));
        }
        if allow_unmasked {
            return self.extract_shifted_target(expr);
        }
        None
    }

    fn extract_shifted_target(&self, expr: &'a Expression<'a>) -> Option<(EncodedKey, u8)> {
        let expr = unwrap_expr(expr);
        if let Expression::BinaryExpression(bin) = expr
            && matches!(bin.operator, BinaryOperator::ShiftRight | BinaryOperator::ShiftRightZeroFill)
            && let Some(shift) = eval_int_const(self.cx, &bin.right, &self.consts)
            && matches!(shift, 0 | 8 | 16 | 24)
        {
            let key = self.expr_to_encoded_key(unwrap_expr(&bin.left))?;
            return Some((key, shift as u8));
        }
        let key = self.expr_to_encoded_key(expr)?;
        Some((key, 0))
    }

    fn handle_call(&mut self, call: &'a CallExpression<'a>) {
        // Check typed binary APIs first: DataView.setUint16/setUint8, Buffer.writeUInt16BE/LE, writeUInt8, etc.
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
            let method = mem.property.name.as_str();
            match method {
                "setUint16" | "setInt16" => {
                    if let Some(arg) = call.arguments.get(1).and_then(Argument::as_expression)
                        && !self.is_arg_wrapped(arg)
                        && let Some(key) = self.expr_to_encoded_key(unwrap_expr(arg))
                    {
                        self.bit_uses.entry(key).or_default().record_direct(16, call.span);
                    }
                    return;
                }
                "setUint8" | "setInt8" => {
                    if let Some(arg) = call.arguments.get(1).and_then(Argument::as_expression)
                        && !self.is_arg_wrapped(arg)
                        && let Some(key) = self.expr_to_encoded_key(unwrap_expr(arg))
                    {
                        self.bit_uses.entry(key).or_default().record_direct(8, call.span);
                    }
                    return;
                }
                "setUint32" | "setInt32" => {
                    if let Some(arg) = call.arguments.get(1).and_then(Argument::as_expression)
                        && let Some(key) = self.expr_to_encoded_key(unwrap_expr(arg))
                    {
                        self.bit_uses.entry(key).or_default().record_direct(32, call.span);
                    }
                    return;
                }
                "writeUInt16BE" | "writeUInt16LE" | "writeUint16BE" | "writeUint16LE" | "writeInt16BE" | "writeInt16LE" => {
                    if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                        && !self.is_arg_wrapped(arg)
                        && let Some(key) = self.expr_to_encoded_key(unwrap_expr(arg))
                    {
                        self.bit_uses.entry(key).or_default().record_direct(16, call.span);
                    }
                    return;
                }
                "writeUInt8" | "writeUint8" | "writeInt8" => {
                    if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                        && !self.is_arg_wrapped(arg)
                        && let Some(key) = self.expr_to_encoded_key(unwrap_expr(arg))
                    {
                        self.bit_uses.entry(key).or_default().record_direct(8, call.span);
                    }
                    return;
                }
                "writeUInt32BE" | "writeUInt32LE" | "writeUint32BE" | "writeUint32LE" => {
                    if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                        && let Some(key) = self.expr_to_encoded_key(unwrap_expr(arg))
                    {
                        self.bit_uses.entry(key).or_default().record_direct(32, call.span);
                    }
                    return;
                }
                "from" => {
                    if let Some(obj_name) = ident_name(unwrap_expr(&mem.object)) {
                        match obj_name.as_str() {
                            "Uint8Array" | "Buffer" => {
                                self.inspect_typed_array_literal_arg(&call.arguments, 8, call.span);
                                return;
                            }
                            "Uint16Array" => {
                                self.inspect_typed_array_literal_arg(&call.arguments, 16, call.span);
                                return;
                            }
                            _ => {}
                        }
                    }
                }
                "of" => {
                    if let Some(obj_name) = ident_name(unwrap_expr(&mem.object)) {
                        match obj_name.as_str() {
                            "Uint8Array" => {
                                self.inspect_typed_array_of_args(&call.arguments, 8, call.span);
                                return;
                            }
                            "Uint16Array" => {
                                self.inspect_typed_array_of_args(&call.arguments, 16, call.span);
                                return;
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }

        let Some(callee_ref) = self.call_ref_from_callee(unwrap_expr(&call.callee), false) else {
            return;
        };
        self.record_call_args(&callee_ref, &call.arguments, call.span);
    }

    fn handle_new(&mut self, new_expr: &'a NewExpression<'a>) {
        if let Some(name) = ident_name(unwrap_expr(&new_expr.callee)) {
            match name.as_str() {
                "Uint8Array" => {
                    self.inspect_typed_array_literal_arg(&new_expr.arguments, 8, new_expr.span);
                    return;
                }
                "Uint16Array" => {
                    self.inspect_typed_array_literal_arg(&new_expr.arguments, 16, new_expr.span);
                    return;
                }
                _ => {}
            }
        }
        let Some(callee_ref) = self.call_ref_from_callee(unwrap_expr(&new_expr.callee), true) else {
            return;
        };
        self.record_call_args(&callee_ref, &new_expr.arguments, new_expr.span);
    }

    fn inspect_typed_array_literal_arg(&mut self, args: &'a [Argument<'a>], elem_width: u8, span: oxc_span::Span) {
        let Some(Expression::ArrayExpression(arr)) = args.first().and_then(Argument::as_expression).map(unwrap_expr) else {
            return;
        };
        for elem in &arr.elements {
            let Some(e) = elem.as_expression() else { continue };
            self.record_typed_array_elem(e, elem_width, span);
        }
    }

    fn inspect_typed_array_of_args(&mut self, args: &'a [Argument<'a>], elem_width: u8, span: oxc_span::Span) {
        for arg in args {
            let Some(expr) = arg.as_expression() else { continue };
            self.record_typed_array_elem(expr, elem_width, span);
        }
    }

    fn record_typed_array_elem(&mut self, elem: &'a Expression<'a>, elem_width: u8, span: oxc_span::Span) {
        if elem_width == 16 {
            if !self.is_arg_wrapped(elem)
                && let Some(key) = self.expr_to_encoded_key(unwrap_expr(elem))
            {
                self.bit_uses.entry(key).or_default().record_direct(16, span);
            }
        } else if let Some((key, shift)) = self.extract_byte_shift(elem, true) {
            self.bit_uses.entry(key).or_default().record_shift(shift, span);
        }
    }

    fn record_call_args(&mut self, callee: &WireCallRef, args: &'a [Argument<'a>], span: oxc_span::Span) {
        let span_model = self.cx.span(span.start, span.end);
        for (arg_index, arg) in args.iter().enumerate() {
            let Some(arg_expr) = arg.as_expression() else { continue };
            let (inner, wrapped_here) = strip_wraparound(arg_expr, self.cx, &self.consts);
            let inner = unwrap_expr(inner);
            if let Some(field_name) = this_field_from_expr(inner) {
                if let Some(class) = &self.enclosing_class {
                    self.facts.class_field_uses.push(ClassFieldUse {
                        class: class.clone(),
                        field_name,
                        sink: FlowSink::CallArg { callee: callee.clone(), arg_index },
                        wrapped: wrapped_here,
                        span: span_model,
                    });
                }
                continue;
            }
            if let Expression::Identifier(id) = inner
                && let Some(sym) = self.cx.index().symbol(id)
            {
                let wrapped = wrapped_here || self.wrapped_syms.contains(&sym);
                if let Some((caller_param, _)) = self.params.get(&sym) {
                    self.facts.forward_edges.push(WireForwardEdge {
                        caller: self.enclosing.clone(),
                        caller_param: *caller_param,
                        callee: callee.clone(),
                        callee_arg: arg_index,
                        wrapped,
                    });
                    self.facts.value_flows.push(ValueFlowSite {
                        enclosing: self.enclosing.clone(),
                        target: CheckedTarget::Local { name: id.name.to_string(), param_index: Some(*caller_param) },
                        sink: FlowSink::CallArg { callee: callee.clone(), arg_index },
                        wrapped,
                        span: span_model,
                    });
                    continue;
                }
                if let Some(alias) = self.aliases.get(&sym) {
                    self.facts.value_flows.push(ValueFlowSite {
                        enclosing: self.enclosing.clone(),
                        target: alias.target.clone(),
                        sink: FlowSink::CallArg { callee: callee.clone(), arg_index },
                        wrapped: wrapped || alias.wrapped,
                        span: span_model,
                    });
                    continue;
                }
                self.facts.value_flows.push(ValueFlowSite {
                    enclosing: self.enclosing.clone(),
                    target: CheckedTarget::Local { name: id.name.to_string(), param_index: None },
                    sink: FlowSink::CallArg { callee: callee.clone(), arg_index },
                    wrapped,
                    span: span_model,
                });
                continue;
            }
            if let Some(target) = self.expr_to_checked_target(inner) {
                self.facts.value_flows.push(ValueFlowSite {
                    enclosing: self.enclosing.clone(),
                    target,
                    sink: FlowSink::CallArg { callee: callee.clone(), arg_index },
                    wrapped: wrapped_here,
                    span: span_model,
                });
            }
        }
    }

    fn record_guard_if(&mut self, test: &'a Expression<'a>, guard_span: oxc_span::Span, scope_span: oxc_span::Span, is_reject: bool) {
        // Also check predicate calls like `if (!isValidSlot(slotId)) throw` or `if (isValidSlot(slotId)) { ... }`.
        self.record_predicate_guard_calls(test, scope_span, is_reject);

        let targets = self.collect_targets_in_expr(test);
        for (target, expr_text) in targets {
            let (parsed, has_numeric) = self.parse_constraint_for_target(test, &target);
            if !has_real_constraint(&parsed) {
                continue;
            }
            let accepted = if is_reject { ConstraintExpr::Not(Box::new(parsed)) } else { parsed };
            let rewrite = self.extract_rewrite_site(test, &target, is_reject);
            self.facts.admissions.push(AdmissionCheck {
                enclosing: self.enclosing.clone(),
                target,
                expr_text,
                accepted,
                is_return_predicate: false,
                has_numeric_check: has_numeric,
                span: self.cx.span(guard_span.start, guard_span.end),
                anchor: self.anchor.clone(),
                rewrite,
                scope_span: self.cx.span(scope_span.start, scope_span.end),
            });
        }
    }

    fn record_return_predicate(&mut self, expr: &'a Expression<'a>, stmt_span: oxc_span::Span) {
        let targets = self.collect_targets_in_expr(expr);
        for (target, expr_text) in targets {
            let (parsed, has_numeric) = self.parse_constraint_for_target(expr, &target);
            if !has_numeric || !has_real_constraint(&parsed) {
                continue;
            }
            let rewrite = self.extract_rewrite_site(expr, &target, false);
            self.facts.admissions.push(AdmissionCheck {
                enclosing: self.enclosing.clone(),
                target,
                expr_text,
                accepted: parsed,
                is_return_predicate: true,
                has_numeric_check: true,
                span: self.cx.span(stmt_span.start, stmt_span.end),
                anchor: self.anchor.clone(),
                rewrite,
                scope_span: self.cx.span(stmt_span.start, stmt_span.end),
            });
        }
    }

    fn record_predicate_guard_calls(&mut self, test: &'a Expression<'a>, scope_span: oxc_span::Span, is_reject: bool) {
        let expr = unwrap_expr(test);
        let call = match (is_reject, expr) {
            (true, Expression::UnaryExpression(u)) if u.operator == UnaryOperator::LogicalNot => match unwrap_expr(&u.argument) {
                Expression::CallExpression(c) => Some(c),
                _ => None,
            },
            (false, Expression::CallExpression(c)) => Some(c),
            (true, Expression::LogicalExpression(l)) if l.operator == LogicalOperator::Or => {
                self.record_predicate_guard_calls(&l.left, scope_span, true);
                self.record_predicate_guard_calls(&l.right, scope_span, true);
                return;
            }
            (false, Expression::LogicalExpression(l)) if l.operator == LogicalOperator::And => {
                self.record_predicate_guard_calls(&l.left, scope_span, false);
                self.record_predicate_guard_calls(&l.right, scope_span, false);
                return;
            }
            _ => None,
        };
        let Some(call) = call else { return };
        let Some(callee) = self.call_ref_from_callee(unwrap_expr(&call.callee), false) else { return };
        for (arg_index, arg) in call.arguments.iter().enumerate() {
            let Some(arg_expr) = arg.as_expression() else { continue };
            let Some(target) = self.expr_to_checked_target(unwrap_expr(arg_expr)) else { continue };
            self.facts.predicate_guards.push(PredicateGuardSite {
                enclosing: self.enclosing.clone(),
                callee: callee.clone(),
                arg_index,
                target,
                scope_span: self.cx.span(scope_span.start, scope_span.end),
            });
        }
    }

    fn extract_rewrite_site(&self, test: &'a Expression<'a>, target: &CheckedTarget, is_reject: bool) -> Option<GuardRewriteSite> {
        let test_unwrapped = unwrap_expr(test);
        if is_reject {
            // `!(Number.isInteger(x) && x >= 0)` -> append `&& x <= 0xffff` inside the negated `&&`.
            if let Expression::UnaryExpression(u) = test_unwrapped
                && u.operator == UnaryOperator::LogicalNot
            {
                let inner = unwrap_expr(&u.argument);
                if let Some(value_expr) = self.find_value_expr_in_accept_and(inner, target) {
                    return Some(GuardRewriteSite { kind: GuardRewriteKind::AcceptAnd, insert_at: inner.span().end, value_expr });
                }
            }
            // `!Number.isInteger(x) || x < 0` -> append `|| x > 0xffff` at end of the `||` chain.
            if let Some(value_expr) = self.find_value_expr_in_reject_or(test_unwrapped, target) {
                return Some(GuardRewriteSite { kind: GuardRewriteKind::RejectOr, insert_at: test_unwrapped.span().end, value_expr });
            }
        } else {
            // `Number.isInteger(x) && x >= 0` -> append `&& x <= 0xffff` at end of the `&&` chain.
            if let Some(value_expr) = self.find_value_expr_in_accept_and(test_unwrapped, target) {
                return Some(GuardRewriteSite { kind: GuardRewriteKind::AcceptAnd, insert_at: test_unwrapped.span().end, value_expr });
            }
        }
        None
    }

    fn find_value_expr_in_reject_or(&self, expr: &'a Expression<'a>, target: &CheckedTarget) -> Option<String> {
        let mut parts = Vec::new();
        collect_logical_chain(expr, LogicalOperator::Or, &mut parts);
        let mut fallback = None;
        for part in parts {
            let p = unwrap_expr(part);
            // Prefer the exact LHS/RHS expression from a numeric comparison (`x < 0`) so casts like `(x as number)` are preserved.
            if let Expression::BinaryExpression(b) = p {
                if self.expr_matches_target(&b.left, target) {
                    return Some(self.source_slice(b.left.span()));
                }
                if self.expr_matches_target(&b.right, target) {
                    return Some(self.source_slice(b.right.span()));
                }
            }
            if let Expression::UnaryExpression(u) = p
                && u.operator == UnaryOperator::LogicalNot
                && let Some(arg) = number_is_integer_arg(unwrap_expr(&u.argument))
                && self.expr_matches_target(arg, target)
            {
                fallback.get_or_insert_with(|| self.source_slice(arg.span()));
            }
        }
        fallback
    }

    fn find_value_expr_in_accept_and(&self, expr: &'a Expression<'a>, target: &CheckedTarget) -> Option<String> {
        let mut parts = Vec::new();
        collect_logical_chain(expr, LogicalOperator::And, &mut parts);
        let mut fallback = None;
        for part in parts {
            let p = unwrap_expr(part);
            if let Expression::BinaryExpression(b) = p {
                if self.expr_matches_target(&b.left, target) {
                    return Some(self.source_slice(b.left.span()));
                }
                if self.expr_matches_target(&b.right, target) {
                    return Some(self.source_slice(b.right.span()));
                }
            }
            if let Some(arg) = number_is_integer_arg(p)
                && self.expr_matches_target(arg, target)
            {
                fallback.get_or_insert_with(|| self.source_slice(arg.span()));
            }
        }
        fallback
    }

    fn source_slice(&self, span: oxc_span::Span) -> String {
        self.cx.text().get(span.start as usize..span.end as usize).unwrap_or_default().trim().to_string()
    }

    fn parse_constraint_for_target(&self, expr: &'a Expression<'a>, target: &CheckedTarget) -> (ConstraintExpr, bool) {
        let expr = unwrap_expr(expr);
        match expr {
            Expression::LogicalExpression(l) => {
                let (lc, ln) = self.parse_constraint_for_target(&l.left, target);
                let (rc, rn) = self.parse_constraint_for_target(&l.right, target);
                let node = match l.operator {
                    LogicalOperator::And => ConstraintExpr::And(vec![lc, rc]),
                    LogicalOperator::Or => ConstraintExpr::Or(vec![lc, rc]),
                    LogicalOperator::Coalesce => ConstraintExpr::Unknown,
                };
                (node, ln || rn)
            }
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                let (inner, hn) = self.parse_constraint_for_target(&u.argument, target);
                if matches!(inner, ConstraintExpr::Unknown) {
                    (ConstraintExpr::Unknown, false)
                } else {
                    (ConstraintExpr::Not(Box::new(inner)), hn)
                }
            }
            Expression::CallExpression(_) => {
                if let Some((kind, arg)) = number_check_call(expr)
                    && self.expr_matches_target(arg, target)
                {
                    return (ConstraintExpr::Atom(kind), true);
                }
                (ConstraintExpr::Unknown, false)
            }
            Expression::BinaryExpression(b) => self.parse_binary_constraint(b, target),
            _ => (ConstraintExpr::Unknown, false),
        }
    }

    fn parse_binary_constraint(&self, b: &'a BinaryExpression<'a>, target: &CheckedTarget) -> (ConstraintExpr, bool) {
        // `typeof x === 'number'` or `typeof x !== 'number'`
        if let Some((is_eq, subject)) = typeof_number_check(b)
            && self.expr_matches_target(subject, target)
        {
            let atom = ConstraintExpr::Atom(IntConstraint::IsNumber);
            return (if is_eq { atom } else { ConstraintExpr::Not(Box::new(atom)) }, true);
        }

        // `(x & 0xffff) === x` / `(x & 0xffff) !== x`
        if matches!(
            b.operator,
            BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
        ) && let Some(mask) = self.bitwise_mask_identity(&b.left, &b.right, target)
        {
            let range =
                ConstraintExpr::And(vec![ConstraintExpr::Atom(IntConstraint::Ge(0)), ConstraintExpr::Atom(IntConstraint::Le(mask))]);
            let is_eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
            return (if is_eq { range } else { ConstraintExpr::Not(Box::new(range)) }, false);
        }

        // `(x >>> 0) > k` / `(x >>> 0) <= k` unsigned range idiom
        if let Some(res) = self.unsigned_shift_range_check(b, target) {
            return (res, false);
        }

        // Standard comparisons: `x < k`, `x <= k`, `x > k`, `x >= k`, `x === k`, `x !== k` (and reversed).
        if self.expr_matches_target(&b.left, target)
            && let Some(k) = eval_int_const(self.cx, &b.right, &self.consts)
            && let Some(atom) = cmp_op_to_constraint(b.operator, k, false)
        {
            return (ConstraintExpr::Atom(atom), false);
        }
        if self.expr_matches_target(&b.right, target)
            && let Some(k) = eval_int_const(self.cx, &b.left, &self.consts)
            && let Some(atom) = cmp_op_to_constraint(b.operator, k, true)
        {
            return (ConstraintExpr::Atom(atom), false);
        }

        (ConstraintExpr::Unknown, false)
    }

    fn bitwise_mask_identity(&self, left: &'a Expression<'a>, right: &'a Expression<'a>, target: &CheckedTarget) -> Option<i128> {
        let check = |masked: &'a Expression<'a>, plain: &'a Expression<'a>| -> Option<i128> {
            if !self.expr_matches_target(plain, target) {
                return None;
            }
            let Expression::BinaryExpression(bin) = unwrap_expr(masked) else { return None };
            if bin.operator != BinaryOperator::BitwiseAnd {
                return None;
            }
            let mask = if self.expr_matches_target(&bin.left, target) {
                eval_int_const(self.cx, &bin.right, &self.consts)?
            } else if self.expr_matches_target(&bin.right, target) {
                eval_int_const(self.cx, &bin.left, &self.consts)?
            } else {
                return None;
            };
            (mask > 0 && ((mask + 1) & mask) == 0).then_some(mask)
        };
        check(left, right).or_else(|| check(right, left))
    }

    fn unsigned_shift_range_check(&self, b: &'a BinaryExpression<'a>, target: &CheckedTarget) -> Option<ConstraintExpr> {
        let is_u32_shift = |e: &'a Expression<'a>| -> bool {
            let Expression::BinaryExpression(bin) = unwrap_expr(e) else { return false };
            bin.operator == BinaryOperator::ShiftRightZeroFill
                && self.expr_matches_target(&bin.left, target)
                && eval_int_const(self.cx, &bin.right, &self.consts) == Some(0)
        };
        let (k, op_is_lt_or_le, strict) = if is_u32_shift(&b.left) {
            let k = eval_int_const(self.cx, &b.right, &self.consts)?;
            match b.operator {
                BinaryOperator::LessThan => (k, true, true),
                BinaryOperator::LessEqualThan => (k, true, false),
                BinaryOperator::GreaterThan => (k, false, true),
                BinaryOperator::GreaterEqualThan => (k, false, false),
                _ => return None,
            }
        } else if is_u32_shift(&b.right) {
            let k = eval_int_const(self.cx, &b.left, &self.consts)?;
            match b.operator {
                BinaryOperator::GreaterThan => (k, true, true),
                BinaryOperator::GreaterEqualThan => (k, true, false),
                BinaryOperator::LessThan => (k, false, true),
                BinaryOperator::LessEqualThan => (k, false, false),
                _ => return None,
            }
        } else {
            return None;
        };
        if !(0..=0xffff_ffff).contains(&k) {
            return None;
        }
        let hi = if op_is_lt_or_le {
            if strict { k - 1 } else { k }
        } else if strict {
            k
        } else {
            k - 1
        };
        let in_range = ConstraintExpr::And(vec![ConstraintExpr::Atom(IntConstraint::Ge(0)), ConstraintExpr::Atom(IntConstraint::Le(hi))]);
        Some(if op_is_lt_or_le { in_range } else { ConstraintExpr::Not(Box::new(in_range)) })
    }

    fn collect_targets_in_expr(&self, expr: &'a Expression<'a>) -> Vec<(CheckedTarget, String)> {
        let mut out = BTreeMap::new();
        self.collect_targets_rec(expr, &mut out);
        out.into_iter().collect()
    }

    fn collect_targets_rec(&self, expr: &'a Expression<'a>, out: &mut BTreeMap<CheckedTarget, String>) {
        let expr = unwrap_expr(expr);
        match expr {
            Expression::LogicalExpression(l) => {
                self.collect_targets_rec(&l.left, out);
                self.collect_targets_rec(&l.right, out);
            }
            Expression::UnaryExpression(u) => self.collect_targets_rec(&u.argument, out),
            Expression::BinaryExpression(b) => {
                if let Some((_, subj)) = typeof_number_check(b) {
                    if let Some(t) = self.expr_to_checked_target(subj) {
                        out.entry(t).or_insert_with(|| self.display_expr(subj));
                    }
                    return;
                }
                for side in [&b.left, &b.right] {
                    if let Some(t) = self.expr_to_checked_target(side) {
                        out.entry(t).or_insert_with(|| self.display_expr(side));
                    } else {
                        self.collect_targets_rec(side, out);
                    }
                }
            }
            Expression::CallExpression(_) => {
                if let Some((_, arg)) = number_check_call(expr)
                    && let Some(t) = self.expr_to_checked_target(arg)
                {
                    out.entry(t).or_insert_with(|| self.display_expr(arg));
                }
            }
            _ => {}
        }
    }

    fn display_expr(&self, expr: &'a Expression<'a>) -> String {
        let inner = unwrap_expr(expr);
        let raw = self.source_slice(inner.span());
        if raw.is_empty() { self.source_slice(expr.span()) } else { raw }
    }

    fn expr_matches_target(&self, expr: &'a Expression<'a>, target: &CheckedTarget) -> bool {
        self.expr_to_checked_target(expr).as_ref() == Some(target)
    }

    fn expr_to_checked_target(&self, expr: &'a Expression<'a>) -> Option<CheckedTarget> {
        let expr = unwrap_expr(expr);
        match expr {
            Expression::Identifier(id) => {
                let sym = self.cx.index().symbol(id)?;
                if let Some(alias) = self.aliases.get(&sym) {
                    return Some(alias.target.clone());
                }
                let param_index = self.params.get(&sym).map(|(i, _)| *i);
                Some(CheckedTarget::Local { name: id.name.to_string(), param_index })
            }
            Expression::StaticMemberExpression(mem) => {
                let obj = unwrap_expr(&mem.object);
                if matches!(obj, Expression::ThisExpression(_)) {
                    return None;
                }
                let prop = mem.property.name.to_string();
                let object_hint = ident_name(obj);
                Some(CheckedTarget::Property { prop, object_hint })
            }
            Expression::ChainExpression(c) => match &c.expression {
                oxc_ast::ast::ChainElement::StaticMemberExpression(mem) => {
                    let obj = unwrap_expr(&mem.object);
                    if matches!(obj, Expression::ThisExpression(_)) {
                        return None;
                    }
                    Some(CheckedTarget::Property { prop: mem.property.name.to_string(), object_hint: ident_name(obj) })
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn expr_to_encoded_key(&self, expr: &'a Expression<'a>) -> Option<EncodedKey> {
        let expr = unwrap_expr(expr);
        if let Some(field) = this_field_from_expr(expr) {
            return Some(EncodedKey::ThisField(field));
        }
        match expr {
            Expression::Identifier(id) => {
                let sym = self.cx.index().symbol(id)?;
                if self.wrapped_syms.contains(&sym) {
                    return None;
                }
                if let Some((idx, name)) = self.params.get(&sym) {
                    return Some(EncodedKey::Param(*idx, name.clone()));
                }
                if let Some(alias) = self.aliases.get(&sym) {
                    if alias.wrapped {
                        return None;
                    }
                    return match &alias.target {
                        CheckedTarget::Local { name, param_index: Some(idx) } => Some(EncodedKey::Param(*idx, name.clone())),
                        CheckedTarget::Local { name, param_index: None } => Some(EncodedKey::Local(name.clone())),
                        CheckedTarget::Property { prop, object_hint } => {
                            Some(EncodedKey::Property { prop: prop.clone(), object_hint: object_hint.clone() })
                        }
                    };
                }
                Some(EncodedKey::Local(id.name.to_string()))
            }
            Expression::StaticMemberExpression(mem) => {
                let obj = unwrap_expr(&mem.object);
                Some(EncodedKey::Property { prop: mem.property.name.to_string(), object_hint: ident_name(obj) })
            }
            _ => None,
        }
    }

    fn is_arg_wrapped(&self, expr: &'a Expression<'a>) -> bool {
        let (inner, wrapped) = strip_wraparound(expr, self.cx, &self.consts);
        if wrapped {
            return true;
        }
        if let Expression::Identifier(id) = unwrap_expr(inner)
            && let Some(sym) = self.cx.index().symbol(id)
        {
            return self.wrapped_syms.contains(&sym) || self.aliases.get(&sym).is_some_and(|a| a.wrapped);
        }
        false
    }

    fn expr_buf_kind(&self, expr: &'a Expression<'a>) -> Option<BufKind> {
        let expr = unwrap_expr(expr);
        if let Expression::Identifier(id) = expr
            && let Some(sym) = self.cx.index().symbol(id)
        {
            return self.buf_kinds.get(&sym).copied();
        }
        buf_kind_from_expr(expr)
    }

    fn call_ref_from_callee(&self, callee: &'a Expression<'a>, is_new: bool) -> Option<WireCallRef> {
        let callee = unwrap_expr(callee);
        match callee {
            Expression::Identifier(id) => {
                let import = self.cx.index().symbol(id).and_then(|s| self.bindings.get(&s).cloned());
                if is_new {
                    Some(WireCallRef::New { class_name: id.name.to_string(), import })
                } else {
                    Some(WireCallRef::Direct { name: id.name.to_string(), import })
                }
            }
            Expression::StaticMemberExpression(mem) if !is_new => {
                let obj = unwrap_expr(&mem.object);
                let method = mem.property.name.to_string();
                match obj {
                    Expression::ThisExpression(_) => {
                        let class = self.enclosing_class.clone()?;
                        Some(WireCallRef::Member { object: class, is_this: true, method, import: None })
                    }
                    Expression::Identifier(id) => {
                        let import = self.cx.index().symbol(id).and_then(|s| self.bindings.get(&s).cloned());
                        Some(WireCallRef::Member { object: id.name.to_string(), is_this: false, method, import })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

fn collect_top_consts(cx: &Cx, body: &[Statement]) -> BTreeMap<SymbolId, i128> {
    let mut map = BTreeMap::new();
    for stmt in body {
        let decl = match stmt {
            Statement::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => &**v,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => &**v,
                _ => continue,
            },
            _ => continue,
        };
        for d in &decl.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
            let Some(sym) = id.symbol_id.get() else { continue };
            if cx.semantic.scoping().symbol_is_mutated(sym) {
                continue;
            }
            if let Some(val) = d.init.as_ref().and_then(|e| eval_int_const(cx, e, &map)) {
                map.insert(sym, val);
            }
        }
    }
    map
}

fn eval_int_const(cx: &Cx, expr: &Expression, consts: &BTreeMap<SymbolId, i128>) -> Option<i128> {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::NumericLiteral(n) => {
            let v = n.value;
            if v.is_finite() && v.fract() == 0.0 && v.abs() <= MAX_SAFE_INT as f64 { Some(v as i128) } else { None }
        }
        Expression::Identifier(id) => cx.index().symbol(id).and_then(|s| consts.get(&s).copied()),
        Expression::StaticMemberExpression(mem) => {
            if ident_name(unwrap_expr(&mem.object)).as_deref() == Some("Number") && mem.property.name.as_str() == "MAX_SAFE_INTEGER" {
                Some(MAX_SAFE_INT)
            } else {
                None
            }
        }
        Expression::UnaryExpression(u) => {
            let v = eval_int_const(cx, &u.argument, consts)?;
            match u.operator {
                UnaryOperator::UnaryNegation => v.checked_neg(),
                UnaryOperator::UnaryPlus => Some(v),
                UnaryOperator::BitwiseNot => Some(!(v as i32) as i128),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_int_const(cx, &b.left, consts)?;
            let r = eval_int_const(cx, &b.right, consts)?;
            match b.operator {
                BinaryOperator::Addition => l.checked_add(r),
                BinaryOperator::Subtraction => l.checked_sub(r),
                BinaryOperator::Multiplication => l.checked_mul(r),
                BinaryOperator::Division => (r != 0 && l % r == 0).then(|| l / r),
                BinaryOperator::ShiftLeft => (0..62).contains(&r).then(|| l.checked_shl(r as u32)).flatten(),
                BinaryOperator::ShiftRight => (0..62).contains(&r).then(|| l >> (r as u32)),
                BinaryOperator::ShiftRightZeroFill => (0..32).contains(&r).then(|| ((l as u32) >> (r as u32)) as i128),
                BinaryOperator::Exponential => (0..=53).contains(&r).then(|| l.checked_pow(r as u32)).flatten(),
                BinaryOperator::BitwiseOR => Some(l | r),
                BinaryOperator::BitwiseAnd => Some(l & r),
                _ => None,
            }
        }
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

/// Detect explicit caller wraparound (`v & 0xffff`, `v % 65536`, `v & 0xff`, `v % 256`).
fn strip_wraparound<'a>(expr: &'a Expression<'a>, cx: &Cx, consts: &BTreeMap<SymbolId, i128>) -> (&'a Expression<'a>, bool) {
    let e = unwrap_expr(expr);
    if let Expression::BinaryExpression(b) = e {
        if b.operator == BinaryOperator::BitwiseAnd {
            if let Some(m) = eval_int_const(cx, &b.right, consts)
                && matches!(m, 0xff | 0xffff)
            {
                return (unwrap_expr(&b.left), true);
            }
            if let Some(m) = eval_int_const(cx, &b.left, consts)
                && matches!(m, 0xff | 0xffff)
            {
                return (unwrap_expr(&b.right), true);
            }
        }
        if b.operator == BinaryOperator::Remainder
            && let Some(m) = eval_int_const(cx, &b.right, consts)
            && matches!(m, 256 | 65536)
        {
            return (unwrap_expr(&b.left), true);
        }
    }
    (e, false)
}

fn ident_name(expr: &Expression) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn this_field_from_expr(expr: &Expression) -> Option<String> {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(expr) else { return None };
    matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)).then(|| mem.property.name.to_string())
}

fn this_field_from_assign_target(target: &AssignmentTarget) -> Option<String> {
    let AssignmentTarget::StaticMemberExpression(mem) = target else { return None };
    matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)).then(|| mem.property.name.to_string())
}

fn buf_kind_from_ts_type(ty: &TSType) -> Option<BufKind> {
    let TSType::TSTypeReference(r) = ty else { return None };
    let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
    match id.name.as_str() {
        "Uint8Array" | "Uint8ClampedArray" | "Buffer" => Some(BufKind::Uint8),
        "Uint16Array" => Some(BufKind::Uint16),
        "DataView" => Some(BufKind::DataView),
        _ => None,
    }
}

fn buf_kind_from_expr(expr: &Expression) -> Option<BufKind> {
    match unwrap_expr(expr) {
        Expression::NewExpression(n) => match ident_name(&n.callee).as_deref() {
            Some("Uint8Array" | "Uint8ClampedArray") => Some(BufKind::Uint8),
            Some("Uint16Array") => Some(BufKind::Uint16),
            Some("DataView") => Some(BufKind::DataView),
            _ => None,
        },
        Expression::CallExpression(c) => {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&c.callee) else { return None };
            match (ident_name(&mem.object).as_deref(), mem.property.name.as_str()) {
                (Some("Buffer"), "alloc" | "allocUnsafe" | "allocUnsafeSlow" | "from" | "concat") => Some(BufKind::Uint8),
                (Some("Uint8Array"), "from" | "of") => Some(BufKind::Uint8),
                (Some("Uint16Array"), "from" | "of") => Some(BufKind::Uint16),
                _ => None,
            }
        }
        _ => None,
    }
}

fn stmt_rejects(stmt: &Statement) -> bool {
    match stmt {
        Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => true,
        Statement::ReturnStatement(r) => match &r.argument {
            None => true,
            Some(arg) => is_rejection_return_value(arg),
        },
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_rejects),
        _ => false,
    }
}

fn is_rejection_return_value(expr: &Expression) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::BooleanLiteral(b) => !b.value,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        Expression::NewExpression(n) => ident_name(&n.callee).is_some_and(|s| s.ends_with("Error")),
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => {
                let key = local::key_name(&prop.key);
                (key == Some("ok") && matches!(unwrap_expr(&prop.value), Expression::BooleanLiteral(b) if !b.value)) || key == Some("error")
            }
            _ => false,
        }),
        _ => false,
    }
}

fn number_check_call<'a>(expr: &'a Expression<'a>) -> Option<(IntConstraint, &'a Expression<'a>)> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
    if ident_name(&mem.object).as_deref() != Some("Number") {
        return None;
    }
    let kind = match mem.property.name.as_str() {
        "isInteger" => IntConstraint::IsInteger,
        "isSafeInteger" => IntConstraint::IsSafeInteger,
        _ => return None,
    };
    let arg = call.arguments.first()?.as_expression()?;
    Some((kind, arg))
}

fn number_is_integer_arg<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    number_check_call(expr).map(|(_, arg)| arg)
}

fn typeof_number_check<'a>(b: &'a BinaryExpression<'a>) -> Option<(bool, &'a Expression<'a>)> {
    let is_eq = match b.operator {
        BinaryOperator::StrictEquality | BinaryOperator::Equality => true,
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => false,
        _ => return None,
    };
    let check = |u_side: &'a Expression<'a>, lit_side: &'a Expression<'a>| -> Option<&'a Expression<'a>> {
        let Expression::UnaryExpression(u) = unwrap_expr(u_side) else { return None };
        if u.operator != UnaryOperator::Typeof {
            return None;
        }
        let Expression::StringLiteral(s) = unwrap_expr(lit_side) else { return None };
        (s.value.as_str() == Some("number")).then_some(&u.argument)
    };
    let subject = check(&b.left, &b.right).or_else(|| check(&b.right, &b.left))?;
    Some((is_eq, subject))
}

fn cmp_op_to_constraint(op: BinaryOperator, k: i128, reversed: bool) -> Option<IntConstraint> {
    let op = if reversed {
        match op {
            BinaryOperator::LessThan => BinaryOperator::GreaterThan,
            BinaryOperator::LessEqualThan => BinaryOperator::GreaterEqualThan,
            BinaryOperator::GreaterThan => BinaryOperator::LessThan,
            BinaryOperator::GreaterEqualThan => BinaryOperator::LessEqualThan,
            other => other,
        }
    } else {
        op
    };
    match op {
        BinaryOperator::GreaterEqualThan => Some(IntConstraint::Ge(k)),
        BinaryOperator::GreaterThan => Some(IntConstraint::Gt(k)),
        BinaryOperator::LessEqualThan => Some(IntConstraint::Le(k)),
        BinaryOperator::LessThan => Some(IntConstraint::Lt(k)),
        BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(IntConstraint::Eq(k)),
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(IntConstraint::Ne(k)),
        _ => None,
    }
}

fn collect_logical_chain<'a>(expr: &'a Expression<'a>, op: LogicalOperator, out: &mut Vec<&'a Expression<'a>>) {
    let e = unwrap_expr(expr);
    if let Expression::LogicalExpression(l) = e
        && l.operator == op
    {
        collect_logical_chain(&l.left, op, out);
        collect_logical_chain(&l.right, op, out);
    } else {
        out.push(e);
    }
}

fn has_real_constraint(expr: &ConstraintExpr) -> bool {
    match expr {
        ConstraintExpr::Atom(_) => true,
        ConstraintExpr::Not(inner) => has_real_constraint(inner),
        ConstraintExpr::And(parts) | ConstraintExpr::Or(parts) => parts.iter().any(has_real_constraint),
        ConstraintExpr::Unknown => false,
    }
}
