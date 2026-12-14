//! Extract candidate synchronous listener-dispatch loops from Oxc ASTs.
//!
//! All `oxc_*` AST inspection stays inside `src/front/`; `src/rules/listener_dispatch.rs`
//! consumes only plain-data `ListenerDispatchFacts`.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{
    CompletionAfterLoop, ErrorAbortMode, FileKind, IndexTransformCall, ListenerDispatchFacts, ListenerDispatchLoop, PrefixListDecl,
    PromiseHandling, PromisePredicate,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, BinaryOperator, BindingPattern, CallExpression, CatchParameter, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, ForOfStatement, ForStatement, ForStatementInit, ForStatementLeft, FunctionBody,
    LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, TryStatement, UnaryOperator, VariableDeclaration, VariableDeclarationKind,
};
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span as OxcSpan};

/// Extract all candidate synchronous listener-dispatch loops from one source file.
pub fn extract(cx: &Cx, bindings: &ImportBindings) -> ListenerDispatchFacts {
    if cx.kind != FileKind::Source {
        return ListenerDispatchFacts::default();
    }
    let Some(AstKind::Program(program)) = cx.nodes().next().map(|n| n.kind()) else {
        return ListenerDispatchFacts::default();
    };
    let text = cx.semantic.source_text();
    // Fast pre-filter: a dispatch loop must contain `for` and `try` and `catch`.
    if !text.contains("for") || !text.contains("try") || !text.contains("catch") {
        return ListenerDispatchFacts::default();
    }
    let mut facts = ListenerDispatchFacts::default();
    let mut env = Env { cx, bindings, text, facts: &mut facts };
    let top_ctx = FnCtx::top();
    visit_stmts(&mut env, &program.body, &top_ctx, false);
    facts
}

struct Env<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    bindings: &'s ImportBindings,
    text: &'a str,
    facts: &'s mut ListenerDispatchFacts,
}

#[derive(Clone)]
struct FnCtx {
    anchor: String,
    is_async: bool,
    is_generator: bool,
}

impl FnCtx {
    fn top() -> Self {
        Self { anchor: String::new(), is_async: false, is_generator: false }
    }
}

fn visit_function<'a>(env: &mut Env<'_, 'a>, anchor: String, is_async: bool, is_generator: bool, body: &'a FunctionBody<'a>) {
    let ctx = FnCtx { anchor, is_async, is_generator };
    visit_stmts(env, &body.statements, &ctx, false);
}

fn visit_class<'a>(env: &mut Env<'_, 'a>, class: &'a Class<'a>, fallback_name: Option<&str>) {
    let class_name = class.id.as_ref().map(|id| id.name.as_str()).or(fallback_name).unwrap_or("class");
    for elem in &class.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                let Some(body) = m.value.body.as_deref() else { continue };
                let method_name = prop_key_name(&m.key).unwrap_or("method");
                let anchor = format!("{class_name}.{method_name}");
                visit_function(env, anchor, m.value.r#async, m.value.generator, body);
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(val) = &p.value {
                    let prop_name = prop_key_name(&p.key).unwrap_or("prop");
                    visit_expr_for_fns(env, val, &format!("{class_name}.{prop_name}"));
                }
            }
            _ => {}
        }
    }
}

fn visit_stmts<'a>(env: &mut Env<'_, 'a>, stmts: &'a [Statement<'a>], ctx: &FnCtx, parent_has_following: bool) {
    let mut i = 0;
    while i < stmts.len() {
        let has_following = (i + 1 < stmts.len()) || parent_has_following;
        if !ctx.is_generator {
            match &stmts[i] {
                Statement::ForOfStatement(for_of) => {
                    if let Some((fact, consumed_next)) = try_extract_for_of(env, stmts, i, for_of, ctx, parent_has_following) {
                        env.facts.loops.push(fact);
                        i += 1 + usize::from(consumed_next);
                        continue;
                    }
                }
                Statement::ForStatement(for_stmt) => {
                    if let Some((fact, consumed_next)) = try_extract_for_classic(env, stmts, i, for_stmt, ctx, parent_has_following) {
                        env.facts.loops.push(fact);
                        i += 1 + usize::from(consumed_next);
                        continue;
                    }
                }
                _ => {}
            }
        }
        visit_stmt_children(env, &stmts[i], ctx, has_following);
        i += 1;
    }
}

fn visit_stmt_children<'a>(env: &mut Env<'_, 'a>, stmt: &'a Statement<'a>, ctx: &FnCtx, has_following: bool) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = f.body.as_deref() {
                let name = f.id.as_ref().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
                visit_function(env, name, f.r#async, f.generator, body);
            }
        }
        Statement::ClassDeclaration(c) => visit_class(env, c, None),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = f.body.as_deref() {
                    let name = f.id.as_ref().map_or_else(|| "anonymous".to_string(), |id| id.name.to_string());
                    visit_function(env, name, f.r#async, f.generator, body);
                }
            }
            Declaration::ClassDeclaration(c) => visit_class(env, c, None),
            Declaration::VariableDeclaration(v) => visit_var_decl(env, v),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = f.body.as_deref() {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    visit_function(env, name, f.r#async, f.generator, body);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => visit_class(env, c, Some("default")),
            _ => {
                if let Some(expr) = e.declaration.as_expression() {
                    visit_expr_for_fns(env, expr, "default");
                }
            }
        },
        Statement::VariableDeclaration(v) => visit_var_decl(env, v),
        Statement::BlockStatement(b) => visit_stmts(env, &b.body, ctx, has_following),
        Statement::IfStatement(if_s) => {
            visit_branch_stmt(env, &if_s.consequent, ctx, has_following);
            if let Some(alt) = &if_s.alternate {
                visit_branch_stmt(env, alt, ctx, has_following);
            }
        }
        Statement::TryStatement(t) => {
            let try_has_following = has_following || t.finalizer.is_some();
            visit_stmts(env, &t.block.body, ctx, try_has_following);
            if let Some(h) = &t.handler {
                visit_stmts(env, &h.body.body, ctx, try_has_following);
            }
            if let Some(fin) = &t.finalizer {
                visit_stmts(env, &fin.body, ctx, has_following);
            }
        }
        Statement::SwitchStatement(s) => {
            for case in &s.cases {
                visit_stmts(env, &case.consequent, ctx, has_following);
            }
        }
        Statement::WhileStatement(w) => visit_branch_stmt(env, &w.body, ctx, has_following),
        Statement::DoWhileStatement(w) => visit_branch_stmt(env, &w.body, ctx, has_following),
        Statement::ForStatement(f) => visit_branch_stmt(env, &f.body, ctx, has_following),
        Statement::ForOfStatement(f) => visit_branch_stmt(env, &f.body, ctx, has_following),
        Statement::ForInStatement(f) => visit_branch_stmt(env, &f.body, ctx, has_following),
        Statement::ExpressionStatement(e) => visit_expr_for_fns(env, &e.expression, &ctx.anchor),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                visit_expr_for_fns(env, arg, &ctx.anchor);
            }
        }
        _ => {}
    }
}

fn visit_branch_stmt<'a>(env: &mut Env<'_, 'a>, stmt: &'a Statement<'a>, ctx: &FnCtx, has_following: bool) {
    if let Statement::BlockStatement(b) = stmt {
        visit_stmts(env, &b.body, ctx, has_following);
    } else {
        visit_stmt_children(env, stmt, ctx, has_following);
    }
}

fn visit_var_decl<'a>(env: &mut Env<'_, 'a>, v: &'a VariableDeclaration<'a>) {
    for d in &v.declarations {
        let name = d.id.get_binding_identifier().map_or("var", |id| id.name.as_str());
        if let Some(init) = &d.init {
            visit_expr_for_fns(env, init, name);
        }
    }
}

fn visit_expr_for_fns<'a>(env: &mut Env<'_, 'a>, expr: &'a Expression<'a>, hint: &str) {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(arr) => {
            if let ArrowFunctionBody::FunctionBody(body) = &arr.body {
                visit_function(env, hint.to_string(), arr.r#async, false, body);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = f.body.as_deref() {
                let name = f.id.as_ref().map_or(hint, |id| id.name.as_str()).to_string();
                visit_function(env, name, f.r#async, f.generator, body);
            }
        }
        Expression::ClassExpression(c) => visit_class(env, c, Some(hint)),
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let key = prop_key_name(&p.key).unwrap_or("prop");
                        let child_hint = if hint.is_empty() { key.to_string() } else { format!("{hint}.{key}") };
                        visit_expr_for_fns(env, &p.value, &child_hint);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = m.value.body.as_deref() {
                            let key = prop_key_name(&m.key).unwrap_or("method");
                            let child_hint = if hint.is_empty() { key.to_string() } else { format!("{hint}.{key}") };
                            visit_function(env, child_hint, m.value.r#async, m.value.generator, body);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_expr_for_fns(env, e, hint);
                }
            }
        }
        _ => {}
    }
}

struct LoopHeader<'a> {
    loop_span: OxcSpan,
    cb_var: String,
    index_var: Option<String>,
    list_expr_node: &'a Expression<'a>,
    try_stmt: &'a TryStatement<'a>,
}

fn try_extract_for_of<'a>(
    env: &Env<'_, 'a>,
    stmts: &'a [Statement<'a>],
    idx: usize,
    for_of: &'a ForOfStatement<'a>,
    ctx: &FnCtx,
    parent_has_following: bool,
) -> Option<(ListenerDispatchLoop, bool)> {
    if for_of.r#await {
        return None;
    }
    let ForStatementLeft::VariableDeclaration(var_decl) = &for_of.left else { return None };
    if var_decl.declarations.len() != 1 {
        return None;
    }
    let pat = &var_decl.declarations[0].id;
    let (cb_var, index_var, list_expr_node) = match pat {
        BindingPattern::BindingIdentifier(cb_id) => (cb_id.name.to_string(), None, for_of.right.get_inner_expression()),
        BindingPattern::ArrayPattern(arr) if arr.elements.len() == 2 && arr.rest.is_none() => {
            let i_id = arr.elements[0].as_binding_pattern()?.get_binding_identifier()?;
            let cb_id = arr.elements[1].as_binding_pattern()?.get_binding_identifier()?;
            // Must iterate `<list>.entries()`.
            let Expression::CallExpression(call) = for_of.right.get_inner_expression() else { return None };
            if !call.arguments.is_empty() {
                return None;
            }
            let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { return None };
            if mem.property.name.as_str() != "entries" {
                return None;
            }
            (cb_id.name.to_string(), Some(i_id.name.to_string()), mem.object.get_inner_expression())
        }
        _ => return None,
    };

    let try_stmt = single_try_stmt(&for_of.body)?;
    let header = LoopHeader { loop_span: for_of.span, cb_var, index_var, list_expr_node, try_stmt };
    analyze_loop(env, stmts, idx, header, ctx, parent_has_following)
}

fn try_extract_for_classic<'a>(
    env: &Env<'_, 'a>,
    stmts: &'a [Statement<'a>],
    idx: usize,
    for_stmt: &'a ForStatement<'a>,
    ctx: &FnCtx,
    parent_has_following: bool,
) -> Option<(ListenerDispatchLoop, bool)> {
    // Match `for (let i = 0; i < <list>.length; i++)`.
    let ForStatementInit::VariableDeclaration(init_decl) = for_stmt.init.as_ref()? else { return None };
    if init_decl.declarations.len() != 1 {
        return None;
    }
    let idx_decl = &init_decl.declarations[0];
    let idx_id = idx_decl.id.get_binding_identifier()?;
    let index_var = idx_id.name.to_string();
    match idx_decl.init.as_ref()?.get_inner_expression() {
        Expression::NumericLiteral(n) if n.value == 0.0 => {}
        _ => return None,
    }

    let Expression::BinaryExpression(test) = for_stmt.test.as_ref()?.get_inner_expression() else { return None };
    if test.operator != BinaryOperator::LessThan {
        return None;
    }
    if !is_ident(&test.left, &index_var) {
        return None;
    }
    let Expression::StaticMemberExpression(len_mem) = test.right.get_inner_expression() else { return None };
    if len_mem.property.name.as_str() != "length" {
        return None;
    }
    let list_expr_node = len_mem.object.get_inner_expression();

    let update = for_stmt.update.as_ref()?.get_inner_expression();
    if !is_simple_increment(update, &index_var) {
        return None;
    }

    // Body must be `{ const cb = list[i]; try { ... } catch (e) { ... } }`.
    let Statement::BlockStatement(block) = &for_stmt.body else { return None };
    if block.body.len() != 2 {
        return None;
    }
    let Statement::VariableDeclaration(cb_decl) = &block.body[0] else { return None };
    if cb_decl.declarations.len() != 1 {
        return None;
    }
    let cb_var = cb_decl.declarations[0].id.get_binding_identifier()?.name.to_string();
    let Expression::ComputedMemberExpression(elem) = cb_decl.declarations[0].init.as_ref()?.get_inner_expression() else {
        return None;
    };
    if !is_ident(&elem.expression, &index_var) {
        return None;
    }
    if env.slice(elem.object.span()).trim() != env.slice(list_expr_node.span()).trim() {
        return None;
    }
    let Statement::TryStatement(try_stmt) = &block.body[1] else { return None };

    let header = LoopHeader { loop_span: for_stmt.span, cb_var, index_var: Some(index_var), list_expr_node, try_stmt };
    analyze_loop(env, stmts, idx, header, ctx, parent_has_following)
}

fn single_try_stmt<'a>(stmt: &'a Statement<'a>) -> Option<&'a TryStatement<'a>> {
    match stmt {
        Statement::TryStatement(t) => Some(t),
        Statement::BlockStatement(b) if b.body.len() == 1 => match &b.body[0] {
            Statement::TryStatement(t) => Some(t),
            _ => None,
        },
        _ => None,
    }
}

fn is_simple_increment(expr: &Expression<'_>, var: &str) -> bool {
    match expr {
        Expression::UpdateExpression(u) if matches!(u.operator, oxc_syntax::operator::UpdateOperator::Increment) => {
            matches!(&u.argument, oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == var)
        }
        Expression::AssignmentExpression(a) if a.operator == oxc_syntax::operator::AssignmentOperator::Addition => {
            matches!(&a.left, oxc_ast::ast::AssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == var)
                && matches!(a.right.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0)
        }
        _ => false,
    }
}

struct PrefixBindings<'a> {
    pending: Option<PendingDecl>,
    list: Option<ListDecl<'a>>,
}

struct PendingDecl {
    span: OxcSpan,
    var_name: String,
    symbol: Option<SymbolId>,
}

struct ListDecl<'a> {
    span: OxcSpan,
    var_name: String,
    symbol: Option<SymbolId>,
    init: &'a Expression<'a>,
}

fn scan_prefix_bindings<'a>(
    env: &Env<'_, 'a>,
    stmts: &'a [Statement<'a>],
    idx: usize,
    list_expr_node: &'a Expression<'a>,
) -> PrefixBindings<'a> {
    let list_ident = match list_expr_node {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    };
    let mut pending: Option<PendingDecl> = None;
    let mut list: Option<ListDecl<'a>> = None;

    // Inspect up to 2 immediately preceding `const` declarations (in either order: `pending` then `list`, or `list` then `pending`).
    for back in 1..=2 {
        let Some(pos) = idx.checked_sub(back) else { break };
        let Statement::VariableDeclaration(var_decl) = &stmts[pos] else { break };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declarations.len() != 1 {
            break;
        }
        let d = &var_decl.declarations[0];
        let Some(id) = d.id.get_binding_identifier() else { break };
        let Some(init) = d.init.as_ref().map(Expression::get_inner_expression) else { break };
        let sym = id.symbol_id.get();
        if sym.is_some_and(|s| env.cx.semantic.scoping().symbol_is_mutated(s)) {
            break;
        }
        if pending.is_none() && matches!(init, Expression::ArrayExpression(arr) if arr.elements.is_empty()) {
            pending = Some(PendingDecl { span: var_decl.span, var_name: id.name.to_string(), symbol: sym });
            continue;
        }
        if list.is_none() && list_ident == Some(id.name.as_str()) {
            list = Some(ListDecl { span: var_decl.span, var_name: id.name.to_string(), symbol: sym, init });
            continue;
        }
        break;
    }

    PrefixBindings { pending, list }
}

fn analyze_loop<'a>(
    env: &Env<'_, 'a>,
    stmts: &'a [Statement<'a>],
    idx: usize,
    header: LoopHeader<'a>,
    ctx: &FnCtx,
    parent_has_following: bool,
) -> Option<(ListenerDispatchLoop, bool)> {
    let try_stmt = header.try_stmt;
    if try_stmt.finalizer.is_some() {
        return None;
    }
    let catch_clause = try_stmt.handler.as_deref()?;
    let catch_param = catch_clause.param.as_ref()?;
    let err_var = catch_param_ident(catch_param)?;

    // Reject any unsafe/incompatible construct anywhere inside the try/catch body.
    if has_disallowed_body_construct(env, &try_stmt.block.body, &catch_clause.body.body, &header.cb_var) {
        return None;
    }

    let prefix = scan_prefix_bindings(env, stmts, idx, header.list_expr_node);

    // Determine effective snapshot expression and validate it is a safe snapshot/array (never a live iterator).
    let (snapshot_node, prefix_list_valid) = if let Some(ref ld) = prefix.list {
        let only_in_loop = ld.symbol.is_none_or(|sym| all_refs_within(env, sym, header.loop_span));
        if only_in_loop && is_valid_snapshot_expr(ld.init) {
            (ld.init, true)
        } else if is_valid_snapshot_expr(header.list_expr_node) {
            (header.list_expr_node, false)
        } else {
            return None;
        }
    } else if is_valid_snapshot_expr(header.list_expr_node) {
        (header.list_expr_node, false)
    } else {
        return None;
    };

    // Parse catch block: extract ErrorAbortMode and sync fail expression.
    let (error_abort, sync_fail_node) = parse_catch_body(&catch_clause.body.body)?;
    let fail_expr = env.slice(sync_fail_node.span()).trim().to_string();
    // Reject if the error handler references loop-local variables (`cb`, `i`, `list`, `pending`).
    if expr_references_any(
        sync_fail_node,
        &header.cb_var,
        header.index_var.as_deref(),
        prefix.list.as_ref().map(|l| l.var_name.as_str()),
        prefix.pending.as_ref().map(|p| p.var_name.as_str()),
    ) {
        return None;
    }

    // Parse try block: extract callback invocation, promise handling, and async error handler.
    let pending_name = prefix.pending.as_ref().map(|p| p.var_name.as_str());
    let parsed_try = parse_try_body(env, &try_stmt.block.body, &header.cb_var, pending_name)?;

    // When handling promises, verify the `.catch(...)` handler matches the synchronous `catch` handler.
    if let Some((async_err_var, async_fail_node)) = parsed_try.async_fail {
        let sync_norm = normalize_with_err(env.slice(sync_fail_node.span()), &err_var);
        let async_norm = normalize_with_err(env.slice(async_fail_node.span()), &async_err_var);
        if sync_norm != async_norm {
            return None;
        }
    }

    // Validate pending wait + trailing `PromiseAllFinally` completion pattern.
    let has_pending_wait = parsed_try.promise_handling == PromiseHandling::CatchAndCollect;
    let (completion_after_loop, done_expr, done_is_callable, consumed_next, trailing_end) = if has_pending_wait {
        let pend = prefix.pending.as_ref()?;
        let next_stmt = stmts.get(idx + 1)?;
        let (done_e, is_callable) = parse_promise_all_finally(env, next_stmt, &pend.var_name)?;
        let covered = OxcSpan::new(pend.span.start, next_stmt.span().end);
        if let Some(sym) = pend.symbol
            && !all_refs_within(env, sym, covered)
        {
            return None;
        }
        (CompletionAfterLoop::PromiseAllFinally, Some(done_e), is_callable, true, next_stmt.span().end)
    } else {
        let comp = match stmts.get(idx + 1) {
            Some(Statement::IfStatement(if_s)) if stmt_has_return(&if_s.consequent) => CompletionAfterLoop::ConditionalPostLoop,
            _ => CompletionAfterLoop::Immediate,
        };
        (comp, None, false, false, header.loop_span.end)
    };

    let after_idx = idx + 1 + usize::from(consumed_next);
    let has_post_loop_continuation = (after_idx < stmts.len()) || parent_has_following;

    // Detect byte-view copies inside `try` and index-aware payload transforms (`forListener(value, list, i)`).
    let copies_payload_inside_try = parsed_try.prep_inits.iter().any(|e| expr_copies_payload(e))
        || parsed_try.call.arguments.iter().filter_map(Argument::as_expression).any(expr_copies_payload);

    let list_var_name = prefix.list.as_ref().filter(|_| prefix_list_valid).map(|l| l.var_name.as_str());
    let uses_index = header.index_var.as_deref().is_some_and(|iv| {
        parsed_try.prep_inits.iter().any(|e| expr_references_ident(e, iv))
            || parsed_try.call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_references_ident(e, iv))
    });
    let index_var_used = if uses_index { header.index_var.clone() } else { None };

    let list_used_in_invoke = list_var_name.is_some_and(|lv| {
        parsed_try.prep_inits.iter().any(|e| expr_references_ident(e, lv))
            || parsed_try.call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_references_ident(e, lv))
    });

    let index_transform = if uses_index && parsed_try.prep_stmts.is_empty() {
        extract_index_transform(
            env,
            parsed_try.call,
            list_var_name.or_else(|| ident_name(header.list_expr_node)),
            index_var_used.as_deref(),
        )
    } else {
        None
    };

    let list_expr = env.slice(snapshot_node.span()).trim().to_string();
    let list_receiver_call = extract_zero_arg_method_call(env, snapshot_node);

    let prefix_list = prefix.list.filter(|_| prefix_list_valid).map(|ld| PrefixListDecl {
        span: env.cx.span(ld.span.start, ld.span.end),
        var_name: ld.var_name,
        init_expr: env.slice(ld.init.span()).trim().to_string(),
        used_in_invoke: list_used_in_invoke,
    });

    // Compute full replacement span:
    // - Always starts at `const pending = []` when `has_pending_wait`.
    // - Starts at `const list = ...` when present and either `PromiseAllFinally` (subsumed by `deliver`)
    //   or `!list_used_in_invoke` (subsumed directly into `visit(<init>, ...)`).
    let mut replace_start = header.loop_span.start;
    if has_pending_wait && let Some(ref pend) = prefix.pending {
        replace_start = replace_start.min(pend.span.start);
    }
    if let Some(ref pl) = prefix_list
        && (has_pending_wait || !pl.used_in_invoke)
    {
        replace_start = replace_start.min(pl.span.start);
    }

    let invoke_expr = if parsed_try.prep_stmts.is_empty() {
        env.slice(parsed_try.call.span).trim().to_string()
    } else {
        let mut pieces: Vec<String> = parsed_try.prep_stmts.iter().map(|s| env.slice(s.span()).trim().to_string()).collect();
        pieces.push(format!("return {}", env.slice(parsed_try.call.span).trim()));
        format!("{{ {} }}", pieces.join(" "))
    };

    let fact = ListenerDispatchLoop {
        span: env.cx.span(header.loop_span.start, header.loop_span.end),
        replace_span: env.cx.span(replace_start, trailing_end),
        anchor: ctx.anchor.clone(),
        is_async_enclosing: ctx.is_async,
        has_pending_wait,
        pending_var: if has_pending_wait { prefix.pending.as_ref().map(|p| p.var_name.clone()) } else { None },
        promise_handling: parsed_try.promise_handling,
        completion_after_loop,
        has_post_loop_continuation,
        error_abort,
        copies_payload_inside_try,
        uses_index_aware_payload_transform: uses_index,
        index_transform,
        promise_predicate: parsed_try.promise_predicate,
        list_expr,
        prefix_list,
        list_receiver_call,
        cb_var: header.cb_var,
        index_var: index_var_used,
        invoke_expr,
        err_var,
        fail_expr,
        done_expr,
        done_is_callable,
    };

    Some((fact, consumed_next))
}

fn catch_param_ident(param: &CatchParameter<'_>) -> Option<String> {
    param.pattern.get_binding_identifier().map(|id| id.name.to_string())
}

fn parse_catch_body<'a>(stmts: &'a [Statement<'a>]) -> Option<(ErrorAbortMode, &'a Expression<'a>)> {
    match stmts {
        [Statement::IfStatement(if_s)] if if_s.alternate.is_none() && is_bare_return(&if_s.consequent) => {
            Some((ErrorAbortMode::Conditional, if_s.test.get_inner_expression()))
        }
        [Statement::ExpressionStatement(e), Statement::ReturnStatement(r)] if r.argument.is_none() => {
            Some((ErrorAbortMode::Always, e.expression.get_inner_expression()))
        }
        [Statement::ExpressionStatement(e)] => Some((ErrorAbortMode::Never, e.expression.get_inner_expression())),
        _ => None,
    }
}

fn is_bare_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.is_none(),
        Statement::BlockStatement(b) => matches!(b.body.as_slice(), [Statement::ReturnStatement(r)] if r.argument.is_none()),
        _ => false,
    }
}

fn stmt_has_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_has_return),
        _ => false,
    }
}

struct ParsedTry<'a> {
    prep_stmts: Vec<&'a Statement<'a>>,
    prep_inits: Vec<&'a Expression<'a>>,
    call: &'a CallExpression<'a>,
    promise_handling: PromiseHandling,
    promise_predicate: PromisePredicate,
    async_fail: Option<(String, &'a Expression<'a>)>,
}

fn parse_try_body<'a>(env: &Env<'_, 'a>, stmts: &'a [Statement<'a>], cb_var: &str, pending_var: Option<&str>) -> Option<ParsedTry<'a>> {
    if stmts.is_empty() {
        return None;
    }

    // Collect optional leading pure `const` setup statements (at most 2, e.g. `const copy = new Uint8Array(data)`).
    let mut prep_stmts = Vec::new();
    let mut prep_inits = Vec::new();
    let mut pos = 0usize;
    while pos + 1 < stmts.len() && prep_stmts.len() < 2 {
        let Statement::VariableDeclaration(v) = &stmts[pos] else { break };
        if v.kind != VariableDeclarationKind::Const || v.declarations.len() != 1 {
            break;
        }
        let d = &v.declarations[0];
        let Some(init) = d.init.as_ref().map(Expression::get_inner_expression) else { break };
        // Stop when we reach `const result = cb(...)`.
        if let Expression::CallExpression(call) = init
            && is_ident(call.callee.get_inner_expression(), cb_var)
        {
            break;
        }
        prep_stmts.push(&stmts[pos]);
        prep_inits.push(init);
        pos += 1;
    }

    let rest = &stmts[pos..];
    match rest {
        // Sync-only: `cb(...)`
        [Statement::ExpressionStatement(es)] => {
            let Expression::CallExpression(call) = es.expression.get_inner_expression() else { return None };
            if !is_ident(call.callee.get_inner_expression(), cb_var) {
                return None;
            }
            Some(ParsedTry {
                prep_stmts,
                prep_inits,
                call,
                promise_handling: PromiseHandling::SyncOnly,
                promise_predicate: PromisePredicate::None,
                async_fail: None,
            })
        }
        // Promise-checked: `const result = cb(...); if (isPromise(result)) { ... }`
        [Statement::VariableDeclaration(res_decl), Statement::IfStatement(if_s)] => {
            if res_decl.declarations.len() != 1 || if_s.alternate.is_some() {
                return None;
            }
            let d = &res_decl.declarations[0];
            let res_id = d.id.get_binding_identifier()?;
            let res_name = res_id.name.as_str();
            let Expression::CallExpression(call) = d.init.as_ref()?.get_inner_expression() else { return None };
            if !is_ident(call.callee.get_inner_expression(), cb_var) {
                return None;
            }
            // Ensure `result` is only referenced inside `if_s`.
            if let Some(sym) = res_id.symbol_id.get()
                && !all_refs_within(env, sym, if_s.span)
            {
                return None;
            }
            let promise_predicate = parse_promise_predicate(env, if_s.test.get_inner_expression(), res_name)?;
            let (promise_handling, async_fail) = parse_promise_consequent(&if_s.consequent, res_name, pending_var)?;
            Some(ParsedTry { prep_stmts, prep_inits, call, promise_handling, promise_predicate, async_fail: Some(async_fail) })
        }
        _ => None,
    }
}

fn parse_promise_predicate(env: &Env<'_, '_>, test: &Expression<'_>, res_name: &str) -> Option<PromisePredicate> {
    match test {
        // `isPromise(result)`
        Expression::CallExpression(call) if call.arguments.len() == 1 => {
            let arg = call.arguments[0].as_expression()?.get_inner_expression();
            if !is_ident(arg, res_name) {
                return None;
            }
            let Expression::Identifier(callee) = call.callee.get_inner_expression() else { return None };
            let local_name = callee.name.to_string();
            if let Some(sym) = env.cx.index().symbol(callee)
                && let Some((import_idx, exported_name)) = env.bindings.get(&sym)
            {
                return Some(PromisePredicate::Imported { import_idx: *import_idx, exported_name: exported_name.clone(), local_name });
            }
            Some(PromisePredicate::LocalFn { name: local_name })
        }
        // `result instanceof Promise`
        Expression::BinaryExpression(bin)
            if bin.operator == BinaryOperator::Instanceof
                && is_ident(bin.left.get_inner_expression(), res_name)
                && is_ident(bin.right.get_inner_expression(), "Promise") =>
        {
            Some(PromisePredicate::InlineInstanceOf)
        }
        // Inline structural thenable check mentioning `res_name` and `.then` / `'then' in res`
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            let src = env.slice(log.span);
            if expr_references_ident(test, res_name) && (src.contains(".then") || src.contains("'then'") || src.contains("\"then\"")) {
                Some(PromisePredicate::InlineThenable)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn parse_promise_consequent<'a>(
    stmt: &'a Statement<'a>,
    res_name: &str,
    pending_var: Option<&str>,
) -> Option<(PromiseHandling, (String, &'a Expression<'a>))> {
    let inner: &[Statement<'a>] = match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    match inner {
        [Statement::ExpressionStatement(es)] => {
            let expr = strip_void(es.expression.get_inner_expression());
            // Case 1: `result.catch((e) => fail(e))`
            if let Some(af) = parse_catch_call(expr, res_name) {
                return Some((PromiseHandling::CatchOnly, af));
            }
            // Case 2: `pending.push(result.catch((e) => fail(e)))`
            if let Some(pend) = pending_var
                && let Some(pushed) = parse_array_push(expr, pend)
                && let Some(af) = parse_catch_call(pushed, res_name)
            {
                return Some((PromiseHandling::CatchAndCollect, af));
            }
            None
        }
        // Case 3: `const task = result.catch(...); pending.push(task);`
        [Statement::VariableDeclaration(v), Statement::ExpressionStatement(es)] => {
            let pend = pending_var?;
            if v.declarations.len() != 1 {
                return None;
            }
            let d = &v.declarations[0];
            let task_name = d.id.get_binding_identifier()?.name.as_str();
            let af = parse_catch_call(d.init.as_ref()?.get_inner_expression(), res_name)?;
            let pushed = parse_array_push(es.expression.get_inner_expression(), pend)?;
            if !is_ident(pushed, task_name) {
                return None;
            }
            Some((PromiseHandling::CatchAndCollect, af))
        }
        _ => None,
    }
}

fn strip_void<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    match expr.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => u.argument.get_inner_expression(),
        other => other,
    }
}

fn parse_catch_call<'a>(expr: &'a Expression<'a>, res_name: &str) -> Option<(String, &'a Expression<'a>)> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    if call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { return None };
    if mem.property.name.as_str() != "catch" || !is_ident(mem.object.get_inner_expression(), res_name) {
        return None;
    }
    let cb = call.arguments[0].as_expression()?.get_inner_expression();
    parse_single_arg_callback_expr(cb)
}

fn parse_single_arg_callback_expr<'a>(expr: &'a Expression<'a>) -> Option<(String, &'a Expression<'a>)> {
    match expr {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async && arr.params.items.len() == 1 && arr.params.rest.is_none() => {
            let p_name = arr.params.items[0].pattern.get_binding_identifier()?.name.to_string();
            let body_expr = if let Some(e) = arr.get_expression() {
                e.get_inner_expression()
            } else {
                single_body_expr(&arr.get_function_body()?.statements)?
            };
            Some((p_name, body_expr))
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator && f.params.items.len() == 1 && f.params.rest.is_none() => {
            let p_name = f.params.items[0].pattern.get_binding_identifier()?.name.to_string();
            let body_expr = single_body_expr(&f.body.as_deref()?.statements)?;
            Some((p_name, body_expr))
        }
        _ => None,
    }
}

fn single_body_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    match stmts {
        [Statement::ReturnStatement(r)] => r.argument.as_ref().map(Expression::get_inner_expression),
        [Statement::ExpressionStatement(e)] => Some(e.expression.get_inner_expression()),
        _ => None,
    }
}

fn parse_array_push<'a>(expr: &'a Expression<'a>, arr_name: &str) -> Option<&'a Expression<'a>> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    if call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { return None };
    if mem.property.name.as_str() != "push" || !is_ident(mem.object.get_inner_expression(), arr_name) {
        return None;
    }
    call.arguments[0].as_expression().map(Expression::get_inner_expression)
}

fn parse_promise_all_finally(env: &Env<'_, '_>, stmt: &Statement<'_>, pending_var: &str) -> Option<(String, bool)> {
    let Statement::IfStatement(if_s) = stmt else { return None };
    let alt = if_s.alternate.as_ref()?;
    let cond_nonempty = is_nonempty_length_test(if_s.test.get_inner_expression(), pending_var);
    let cond_empty = is_empty_length_test(if_s.test.get_inner_expression(), pending_var);
    if !cond_nonempty && !cond_empty {
        return None;
    }
    let (async_branch, sync_branch) = if cond_nonempty { (&if_s.consequent, alt) } else { (alt, &if_s.consequent) };

    let finally_arg = extract_promise_all_finally_cb(async_branch, pending_var)?;
    let sync_expr = extract_single_stmt_expr(sync_branch)?;

    // Case 1: `Promise.all(pending).finally(() => doneExpr)` + `doneExpr`
    if let Some(cb_body) = extract_zero_arg_callback_expr(finally_arg) {
        let a = normalize_ws(env.slice(cb_body.span()));
        let b = normalize_ws(env.slice(sync_expr.span()));
        if a == b {
            return Some((env.slice(sync_expr.span()).trim().to_string(), false));
        }
    }

    // Case 2: `Promise.all(pending).finally(done)` + `done()`
    if let Expression::Identifier(done_id) = finally_arg
        && let Expression::CallExpression(call) = sync_expr
        && call.arguments.is_empty()
        && is_ident(call.callee.get_inner_expression(), done_id.name.as_str())
    {
        return Some((done_id.name.to_string(), true));
    }

    None
}

fn is_nonempty_length_test(expr: &Expression<'_>, var: &str) -> bool {
    match expr {
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                is_length_prop(&b.left, var) && is_zero(&b.right)
            }
            BinaryOperator::LessThan => is_zero(&b.left) && is_length_prop(&b.right, var),
            _ => false,
        },
        other => is_length_prop(other, var),
    }
}

fn is_empty_length_test(expr: &Expression<'_>, var: &str) -> bool {
    match expr {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_length_prop(&b.left, var) && is_zero(&b.right)) || (is_zero(&b.left) && is_length_prop(&b.right, var))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => is_length_prop(u.argument.get_inner_expression(), var),
        _ => false,
    }
}

fn is_length_prop(expr: &Expression<'_>, var: &str) -> bool {
    matches!(
        expr.get_inner_expression(),
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "length" && is_ident(m.object.get_inner_expression(), var)
    )
}

fn is_zero(expr: &Expression<'_>) -> bool {
    matches!(expr.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
}

fn extract_promise_all_finally_cb<'a>(stmt: &'a Statement<'a>, pending_var: &str) -> Option<&'a Expression<'a>> {
    let expr = strip_void(extract_single_stmt_expr(stmt)?);
    let Expression::CallExpression(fin_call) = expr else { return None };
    if fin_call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(fin_mem) = fin_call.callee.get_inner_expression() else { return None };
    if fin_mem.property.name.as_str() != "finally" {
        return None;
    }
    let Expression::CallExpression(all_call) = fin_mem.object.get_inner_expression() else { return None };
    if all_call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(all_mem) = all_call.callee.get_inner_expression() else { return None };
    if all_mem.property.name.as_str() != "all" || !is_ident(all_mem.object.get_inner_expression(), "Promise") {
        return None;
    }
    let arg = all_call.arguments[0].as_expression()?.get_inner_expression();
    if !is_ident(arg, pending_var) {
        return None;
    }
    fin_call.arguments[0].as_expression().map(Expression::get_inner_expression)
}

fn extract_single_stmt_expr<'a>(stmt: &'a Statement<'a>) -> Option<&'a Expression<'a>> {
    match stmt {
        Statement::ExpressionStatement(e) => Some(e.expression.get_inner_expression()),
        Statement::BlockStatement(b) => match b.body.as_slice() {
            [Statement::ExpressionStatement(e)] => Some(e.expression.get_inner_expression()),
            _ => None,
        },
        _ => None,
    }
}

fn extract_zero_arg_callback_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    match expr {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async && arr.params.items.is_empty() && arr.params.rest.is_none() => {
            if let Some(e) = arr.get_expression() {
                Some(e.get_inner_expression())
            } else {
                single_body_expr(&arr.get_function_body()?.statements)
            }
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator && f.params.items.is_empty() && f.params.rest.is_none() => {
            single_body_expr(&f.body.as_deref()?.statements)
        }
        _ => None,
    }
}

fn is_valid_snapshot_expr(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(_) => true,
        Expression::StaticMemberExpression(_) => true,
        Expression::ArrayExpression(arr) => {
            // `[...listeners]`
            arr.elements.len() == 1 && matches!(arr.elements[0], oxc_ast::ast::ArrayExpressionElement::SpreadElement(_))
        }
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { return false };
            let prop = mem.property.name.as_str();
            if is_ident(mem.object.get_inner_expression(), "Array") && prop == "from" && call.arguments.len() == 1 {
                return true;
            }
            // Reject live iterators (`.values()`, `.keys()`, `.entries()`).
            if matches!(prop, "values" | "keys" | "entries") {
                return false;
            }
            call.arguments.is_empty()
        }
        _ => false,
    }
}

fn extract_zero_arg_method_call(env: &Env<'_, '_>, expr: &Expression<'_>) -> Option<(String, String)> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    if !call.arguments.is_empty() {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { return None };
    Some((env.slice(mem.object.span()).trim().to_string(), mem.property.name.to_string()))
}

fn extract_index_transform(
    env: &Env<'_, '_>,
    call: &CallExpression<'_>,
    list_name: Option<&str>,
    index_name: Option<&str>,
) -> Option<IndexTransformCall> {
    let (list_n, idx_n) = (list_name?, index_name?);
    if call.arguments.len() != 1 {
        return None;
    }
    let Expression::CallExpression(inner) = call.arguments[0].as_expression()?.get_inner_expression() else {
        return None;
    };
    if inner.arguments.len() != 3 {
        return None;
    }
    let Expression::Identifier(callee) = inner.callee.get_inner_expression() else { return None };
    let arg0 = inner.arguments[0].as_expression()?;
    let arg1 = inner.arguments[1].as_expression()?.get_inner_expression();
    let arg2 = inner.arguments[2].as_expression()?.get_inner_expression();
    if !is_ident(arg1, list_n) || !is_ident(arg2, idx_n) {
        return None;
    }
    let import = env.cx.index().symbol(callee).and_then(|sym| env.bindings.get(&sym)).cloned();
    Some(IndexTransformCall { local_name: callee.name.to_string(), import, value_expr: env.slice(arg0.span()).trim().to_string() })
}

fn has_disallowed_body_construct(env: &Env<'_, '_>, try_stmts: &[Statement<'_>], catch_stmts: &[Statement<'_>], cb_var: &str) -> bool {
    let mut found = false;
    for s in try_stmts.iter().chain(catch_stmts.iter()) {
        check_stmt_disallowed(env, s, cb_var, &mut found);
        if found {
            return true;
        }
    }
    false
}

fn check_stmt_disallowed(env: &Env<'_, '_>, stmt: &Statement<'_>, cb_var: &str, found: &mut bool) {
    if *found {
        return;
    }
    match stmt {
        Statement::BreakStatement(_)
        | Statement::ContinueStatement(_)
        | Statement::ThrowStatement(_)
        | Statement::WithStatement(_)
        | Statement::LabeledStatement(_)
        | Statement::ForStatement(_)
        | Statement::ForOfStatement(_)
        | Statement::ForInStatement(_)
        | Statement::WhileStatement(_)
        | Statement::DoWhileStatement(_) => {
            *found = true;
        }
        Statement::ReturnStatement(r) => {
            if r.argument.is_some() {
                *found = true;
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                check_stmt_disallowed(env, s, cb_var, found);
            }
        }
        Statement::IfStatement(i) => {
            check_expr_disallowed(env, &i.test, cb_var, found);
            check_stmt_disallowed(env, &i.consequent, cb_var, found);
            if let Some(a) = &i.alternate {
                check_stmt_disallowed(env, a, cb_var, found);
            }
        }
        Statement::ExpressionStatement(e) => check_expr_disallowed(env, &e.expression, cb_var, found),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    check_expr_disallowed(env, init, cb_var, found);
                }
            }
        }
        _ => {
            *found = true;
        }
    }
}

fn check_expr_disallowed(env: &Env<'_, '_>, expr: &Expression<'_>, cb_var: &str, found: &mut bool) {
    if *found {
        return;
    }
    match expr.get_inner_expression() {
        Expression::AwaitExpression(_)
        | Expression::YieldExpression(_)
        | Expression::AssignmentExpression(_)
        | Expression::UpdateExpression(_) => {
            *found = true;
        }
        Expression::Identifier(id) if matches!(id.name.as_str(), "arguments" | "eval") => {
            *found = true;
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if prop == "stack" || prop == "captureStackTrace" || (prop == "toString" && is_ident(&m.object, cb_var)) {
                *found = true;
                return;
            }
            check_expr_disallowed(env, &m.object, cb_var, found);
        }
        Expression::CallExpression(c) => {
            check_expr_disallowed(env, &c.callee, cb_var, found);
            for a in &c.arguments {
                if let Some(e) = a.as_expression() {
                    check_expr_disallowed(env, e, cb_var, found);
                }
            }
        }
        Expression::NewExpression(n) => {
            check_expr_disallowed(env, &n.callee, cb_var, found);
            for a in &n.arguments {
                if let Some(e) = a.as_expression() {
                    check_expr_disallowed(env, e, cb_var, found);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            check_expr_disallowed(env, &b.left, cb_var, found);
            check_expr_disallowed(env, &b.right, cb_var, found);
        }
        Expression::LogicalExpression(l) => {
            check_expr_disallowed(env, &l.left, cb_var, found);
            check_expr_disallowed(env, &l.right, cb_var, found);
        }
        Expression::UnaryExpression(u) => check_expr_disallowed(env, &u.argument, cb_var, found),
        Expression::ConditionalExpression(c) => {
            check_expr_disallowed(env, &c.test, cb_var, found);
            check_expr_disallowed(env, &c.consequent, cb_var, found);
            check_expr_disallowed(env, &c.alternate, cb_var, found);
        }
        Expression::ArrowFunctionExpression(arr) => {
            if arr.r#async {
                *found = true;
                return;
            }
            if let Some(e) = arr.get_expression() {
                check_expr_disallowed(env, e, cb_var, found);
            } else if let Some(fb) = arr.get_function_body() {
                for s in &fb.statements {
                    check_stmt_disallowed(env, s, cb_var, found);
                }
            }
        }
        Expression::FunctionExpression(f) => {
            if f.r#async || f.generator {
                *found = true;
                return;
            }
            if let Some(fb) = &f.body {
                for s in &fb.statements {
                    check_stmt_disallowed(env, s, cb_var, found);
                }
            }
        }
        Expression::ComputedMemberExpression(m) => {
            check_expr_disallowed(env, &m.object, cb_var, found);
            check_expr_disallowed(env, &m.expression, cb_var, found);
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::CallExpression(c) => {
                check_expr_disallowed(env, &c.callee, cb_var, found);
                for a in &c.arguments {
                    if let Some(e) = a.as_expression() {
                        check_expr_disallowed(env, e, cb_var, found);
                    }
                }
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => check_expr_disallowed(env, &m.object, cb_var, found),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                check_expr_disallowed(env, &m.object, cb_var, found);
                check_expr_disallowed(env, &m.expression, cb_var, found);
            }
            _ => {}
        },
        _ => {}
    }
}

fn expr_copies_payload(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::NewExpression(n) => {
            let is_copy_ctor = matches!(
                n.callee.get_inner_expression(),
                Expression::Identifier(id)
                    if matches!(
                        id.name.as_str(),
                        "Uint8Array"
                            | "Int8Array"
                            | "Uint8ClampedArray"
                            | "Uint16Array"
                            | "Int16Array"
                            | "Uint32Array"
                            | "Int32Array"
                            | "Float32Array"
                            | "Float64Array"
                            | "DataView"
                    )
            );
            is_copy_ctor || n.arguments.iter().filter_map(Argument::as_expression).any(expr_copies_payload)
        }
        Expression::CallExpression(c) => {
            let is_copy_call = match c.callee.get_inner_expression() {
                Expression::Identifier(id) => id.name.as_str() == "structuredClone",
                Expression::StaticMemberExpression(m) => {
                    m.property.name.as_str() == "slice" || (m.property.name.as_str() == "from" && is_ident(&m.object, "Buffer"))
                }
                _ => false,
            };
            is_copy_call || c.arguments.iter().filter_map(Argument::as_expression).any(expr_copies_payload)
        }
        Expression::ConditionalExpression(c) => expr_copies_payload(&c.consequent) || expr_copies_payload(&c.alternate),
        _ => false,
    }
}

fn expr_references_any(
    expr: &Expression<'_>,
    cb_var: &str,
    index_var: Option<&str>,
    list_var: Option<&str>,
    pending_var: Option<&str>,
) -> bool {
    expr_references_ident(expr, cb_var)
        || index_var.is_some_and(|v| expr_references_ident(expr, v))
        || list_var.is_some_and(|v| expr_references_ident(expr, v))
        || pending_var.is_some_and(|v| expr_references_ident(expr, v))
}

fn expr_references_ident(expr: &Expression<'_>, name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name.as_str() == name,
        Expression::CallExpression(c) => {
            expr_references_ident(&c.callee, name)
                || c.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_references_ident(e, name))
        }
        Expression::NewExpression(n) => {
            expr_references_ident(&n.callee, name)
                || n.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_references_ident(e, name))
        }
        Expression::StaticMemberExpression(m) => expr_references_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_references_ident(&m.object, name) || expr_references_ident(&m.expression, name),
        Expression::BinaryExpression(b) => expr_references_ident(&b.left, name) || expr_references_ident(&b.right, name),
        Expression::LogicalExpression(l) => expr_references_ident(&l.left, name) || expr_references_ident(&l.right, name),
        Expression::UnaryExpression(u) => expr_references_ident(&u.argument, name),
        Expression::ConditionalExpression(c) => {
            expr_references_ident(&c.test, name) || expr_references_ident(&c.consequent, name) || expr_references_ident(&c.alternate, name)
        }
        Expression::ArrayExpression(a) => a.elements.iter().any(|el| match el {
            oxc_ast::ast::ArrayExpressionElement::SpreadElement(s) => expr_references_ident(&s.argument, name),
            other => other.as_expression().is_some_and(|e| expr_references_ident(e, name)),
        }),
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => expr_references_ident(&prop.value, name),
            ObjectPropertyKind::SpreadProperty(s) => expr_references_ident(&s.argument, name),
            ObjectPropertyKind::MethodProperty(_) => false,
        }),
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::CallExpression(c) => {
                expr_references_ident(&c.callee, name)
                    || c.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_references_ident(e, name))
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => expr_references_ident(&m.object, name),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                expr_references_ident(&m.object, name) || expr_references_ident(&m.expression, name)
            }
            _ => false,
        },
        _ => false,
    }
}

fn all_refs_within(env: &Env<'_, '_>, sym: SymbolId, container: OxcSpan) -> bool {
    let nodes = env.cx.semantic.nodes();
    env.cx.semantic.scoping().get_resolved_references(sym).all(|r| {
        let sp = nodes.get_node(r.node_id()).kind().span();
        container.start <= sp.start && sp.end <= container.end
    })
}

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(expr.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == name)
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn prop_key_name<'a>(key: &'a PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn normalize_with_err(src: &str, err_var: &str) -> String {
    let bytes = src.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_whitespace() {
            if !out.ends_with(' ') && !out.is_empty() {
                out.push(' ');
            }
            i += 1;
            continue;
        }
        if src[i..].starts_with(err_var) {
            let left_ok = i == 0 || !is_id(bytes[i - 1]);
            let right = i + err_var.len();
            let right_ok = right == bytes.len() || !is_id(bytes[right]);
            if left_ok && right_ok {
                out.push_str("$ERR");
                i = right;
                continue;
            }
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out.trim().to_string()
}

impl<'a> Env<'_, 'a> {
    fn slice(&self, span: OxcSpan) -> &'a str {
        self.text.get(span.start as usize..span.end as usize).unwrap_or("")
    }
}
