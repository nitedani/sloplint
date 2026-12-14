//! Extract bounded multi-attempt async write-commit-push-retry protocols from Oxc ASTs.

use super::extract::ImportBindings;
use super::local::{self, Cx};
use crate::model::{
    AheadCountParse, AheadInitKind, AheadStepFact, BeforeStepFact, CommitHelperCall, CommitStepFact, FileKind, OuterCatchFact,
    PushPhaseFact, RemoteCheckFact, RemoteInitKind, RetryEnclosingKind, RetryLoopFact, RetryProtocolFacts, ReturnContract, ReturnFieldVal,
    ReturnObjShape, SingleCallSite, SyncStepFact, TerminalGuardFact, TerminalOutcomeKind,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrayExpressionElement, ArrowFunctionBody, ArrowFunctionExpression, AssignmentOperator, AssignmentTarget, BinaryOperator,
    BindingPattern, CatchClause, Expression, ForStatementInit, ForStatementLeft, FormalParameters, Function, FunctionBody,
    ObjectExpression, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement, TryStatement, UnaryOperator, UpdateOperator,
    VariableDeclarator,
};
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span as OxcSpan};
use std::collections::BTreeSet;

const MAX_BOUNDED_ATTEMPTS: u32 = 16;

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> RetryProtocolFacts {
    if cx.kind != FileKind::Source {
        return RetryProtocolFacts::default();
    }
    let text = cx.text();
    if !text.contains("async") || !text.contains("for") || !text.contains("catch") {
        return RetryProtocolFacts::default();
    }
    let mut facts = RetryProtocolFacts::default();

    for node in cx.nodes() {
        match node.kind() {
            AstKind::Function(f) if f.r#async => {
                let Some(body) = f.body.as_deref() else { continue };
                if let Some(loop_fact) = extract_from_function(cx, bindings, node.id(), f, body) {
                    facts.loops.push(loop_fact);
                }
            }
            AstKind::ArrowFunctionExpression(arr) if arr.r#async => {
                let ArrowFunctionBody::FunctionBody(body) = &arr.body else { continue };
                if let Some(loop_fact) = extract_from_arrow(cx, bindings, node.id(), arr, body) {
                    facts.loops.push(loop_fact);
                }
            }
            _ => {}
        }
    }

    facts
}

fn extract_from_function<'a>(
    cx: &Cx<'_, 'a>,
    bindings: &ImportBindings,
    node_id: oxc_semantic::NodeId,
    f: &'a Function<'a>,
    body: &'a FunctionBody<'a>,
) -> Option<RetryLoopFact> {
    let try_idx = find_protocol_try_index(&body.statements)?;
    let Statement::TryStatement(try_stmt) = &body.statements[try_idx] else { return None };
    let parent_kind = cx.parent(node_id).1;
    let (exported, decl_span) = match parent_kind {
        AstKind::ExportNamedDeclaration(e) => (true, e.span),
        AstKind::ExportDefaultDeclaration(e) => (true, e.span),
        AstKind::ExportDeclaration(e) => (true, e.span),
        _ => (false, f.span),
    };
    let is_top_level = matches!(
        parent_kind,
        AstKind::Program(_) | AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_) | AstKind::ExportDeclaration(_)
    );
    let fn_name = f.id.as_ref().map(|id| id.name.to_string());
    let param_names = collect_param_names(&f.params);
    let return_type_text = f.return_type.as_ref().map(|rt| src_text(cx.text(), rt.type_annotation.span()).trim().to_string());
    let async_kw_span = find_async_keyword_span(cx.text(), f.span.start, f.params.span.start);

    let has_prelude = try_idx > 0;

    let (enclosing, replace_span, span, anchor) = if !exported
        && is_top_level
        && !has_prelude
        && let Some(ref name) = fn_name
    {
        let single_call = f.id.as_ref().and_then(|id| find_single_call_site(cx, id.symbol_id.get()?, &param_names));
        let decl_end = decl_span.end;
        let span = f.id.as_ref().map_or_else(|| cx.span(f.span.start, f.span.end), |id| cx.span(id.span.start, id.span.end));
        (
            RetryEnclosingKind::StandaloneHelper {
                fn_decl_start: decl_span.start,
                fn_decl_end: decl_end,
                async_kw_span,
                body_start: body.span.start,
                body_end: body.span.end,
                single_call,
            },
            (decl_span.start, decl_end),
            span,
            name.clone(),
        )
    } else if let Some(ref name) = fn_name {
        let span = f.id.as_ref().map_or_else(|| cx.span(f.span.start, f.span.end), |id| cx.span(id.span.start, id.span.end));
        (
            RetryEnclosingKind::DirectFn { async_kw_span, body_start: body.span.start, body_end: body.span.end, has_prelude },
            (body.span.start, body.span.end),
            span,
            name.clone(),
        )
    } else {
        return None;
    };

    let param_set: BTreeSet<&str> = param_names.iter().map(String::as_str).collect();
    extract_try_protocol(cx, bindings, try_stmt, anchor, fn_name, span, replace_span, enclosing, return_type_text, &param_set)
}

fn extract_from_arrow<'a>(
    cx: &Cx<'_, 'a>,
    bindings: &ImportBindings,
    node_id: oxc_semantic::NodeId,
    arr: &'a ArrowFunctionExpression<'a>,
    body: &'a FunctionBody<'a>,
) -> Option<RetryLoopFact> {
    if body.statements.len() != 1 {
        return None;
    }
    let Statement::TryStatement(try_stmt) = &body.statements[0] else { return None };

    let (_, parent_kind) = cx.parent(node_id);
    let lock_wrapper = match parent_kind {
        AstKind::CallExpression(call) => local::callee_name(&call.callee).map(str::to_string),
        _ => None,
    };

    let enclosing_fn = cx
        .ancestors(node_id)
        .find_map(|(id, kind)| if local::is_function(&kind) { cx.function_name(id).map(str::to_string) } else { None });
    let anchor = enclosing_fn.clone().or_else(|| lock_wrapper.clone()).unwrap_or_else(|| "async callback".to_string());
    let params_text = src_text(cx.text(), arr.params.span).trim().to_string();
    let return_type_text = arr.return_type.as_ref().map(|rt| src_text(cx.text(), rt.type_annotation.span()).trim().to_string());

    let mut param_names = collect_param_names(&arr.params);
    for (anc_id, anc_kind) in cx.ancestors(node_id) {
        if let AstKind::Function(outer_fn) = anc_kind {
            param_names.extend(collect_param_names(&outer_fn.params));
            break;
        }
        if let AstKind::ArrowFunctionExpression(outer_arr) = anc_kind
            && anc_id != node_id
        {
            param_names.extend(collect_param_names(&outer_arr.params));
            break;
        }
    }
    let param_set: BTreeSet<&str> = param_names.iter().map(String::as_str).collect();
    let span = cx.span(arr.span.start, arr.span.end);
    let enclosing = RetryEnclosingKind::InlineCallback { arrow_start: arr.span.start, arrow_end: arr.span.end, params_text };

    extract_try_protocol(
        cx,
        bindings,
        try_stmt,
        anchor,
        enclosing_fn,
        span,
        (arr.span.start, arr.span.end),
        enclosing,
        return_type_text,
        &param_set,
    )
}

#[allow(clippy::too_many_arguments)]
fn extract_try_protocol<'a>(
    cx: &Cx<'_, 'a>,
    bindings: &ImportBindings,
    try_stmt: &'a TryStatement<'a>,
    anchor: String,
    fn_name: Option<String>,
    span: crate::finding::Span,
    replace_span: (u32, u32),
    enclosing: RetryEnclosingKind,
    return_type_text: Option<String>,
    param_names: &BTreeSet<&str>,
) -> Option<RetryLoopFact> {
    let outer_handler = try_stmt.handler.as_deref()?;
    let outer_catch_param = catch_param_name(outer_handler)?;
    let block_stmts = &try_stmt.block.body;
    let loop_idx = block_stmts.iter().position(|s| matches!(s, Statement::ForStatement(_) | Statement::ForOfStatement(_)))?;

    // Only allow at most a trailing fallback return after a bounded retry loop.
    if loop_idx + 1 < block_stmts.len()
        && (loop_idx + 2 != block_stmts.len() || !matches!(block_stmts.last(), Some(Statement::ReturnStatement(_))))
    {
        return None;
    }

    let text = cx.text();
    let mut synthesizable = true;

    // 1. Pre-loop statements: ensure calls + optional remote check.
    let mut ensure_exprs = Vec::new();
    let mut remote_var: Option<String> = None;
    let mut remote_kind: Option<RemoteInitKind> = None;
    let mut pre_loop_mutable_syms: BTreeSet<SymbolId> = BTreeSet::new();

    for stmt in &block_stmts[..loop_idx] {
        match stmt {
            Statement::ExpressionStatement(e) => {
                if let Expression::AwaitExpression(aw) = unwrap_expr(&e.expression) {
                    ensure_exprs.push(src_text(text, aw.argument.span()).trim().to_string());
                } else {
                    return None;
                }
            }
            Statement::VariableDeclaration(v) if v.declarations.len() == 1 => {
                let d = &v.declarations[0];
                let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
                if !matches!(v.kind, oxc_ast::ast::VariableDeclarationKind::Const)
                    && let Some(sym) = id.symbol_id.get()
                {
                    pre_loop_mutable_syms.insert(sym);
                }
                let init = d.init.as_ref()?;
                if remote_var.is_none() {
                    let kind = classify_remote_init(text, init)?;
                    remote_var = Some(id.name.to_string());
                    remote_kind = Some(kind);
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }

    // 2. Retry loop header & body statements.
    let LoopHeader { attempt_var, attempt_start, header_max_attempts, body_stmts: loop_body_stmts, span: loop_oxc_span } =
        extract_loop_header(&block_stmts[loop_idx])?;

    // Inner push try/catch must be the final statement inside the retry loop.
    let Statement::TryStatement(push_try) = loop_body_stmts.last()? else { return None };
    let push_handler = push_try.handler.as_deref()?;
    let body_prefix = &loop_body_stmts[..loop_body_stmts.len() - 1];

    // 3. Parse loop body statements before push try/catch:
    //    [sync] -> [before] -> [pre_commit_awaits] -> commit (changed) -> [if (!remote) return] -> [ahead + if (!ahead) return]
    let mut idx = 0usize;
    let mut sync: Option<SyncStepFact> = None;
    let mut before: Option<BeforeStepFact> = None;
    let mut pre_commit_await_exprs: Vec<String> = Vec::new();
    let mut no_remote_return: Option<ReturnObjShape> = None;
    let mut ahead: Option<AheadStepFact> = None;

    // Optional conditional sync: `if (remote) await sync(...)`
    if idx < body_prefix.len()
        && let Some(rvar) = remote_var.as_deref()
        && let Some(expr) = match_if_ident_await(text, &body_prefix[idx], rvar)
    {
        sync = Some(SyncStepFact { conditional_on_remote: true, awaited_expr: expr });
        idx += 1;
    }

    // Scan remaining statements up to the first `const <var> = ...` (which may be `before` or `commit`).
    // Any `await` before `before` is `sync` (if sync is None) or pre-commit awaits.
    let mut leading_awaits: Vec<(String, bool)> = Vec::new();
    while idx < body_prefix.len() {
        if let Statement::ExpressionStatement(e) = &body_prefix[idx]
            && let Expression::AwaitExpression(aw) = unwrap_expr(&e.expression)
        {
            let calls_param = call_targets_param(&aw.argument, param_names);
            leading_awaits.push((src_text(text, aw.argument.span()).trim().to_string(), calls_param));
            idx += 1;
        } else {
            break;
        }
    }

    // Look for `const <before> = ...` and `const <changed> = await ...`.
    // Find consecutive `const` bindings before any `if` statement.
    let mut const_decls: Vec<&VariableDeclarator<'a>> = Vec::new();
    while idx < body_prefix.len() {
        if let Statement::VariableDeclaration(v) = &body_prefix[idx]
            && v.declarations.len() == 1
        {
            const_decls.push(&v.declarations[0]);
            idx += 1;
        } else {
            break;
        }
    }

    // If there are two const declarations (e.g. `before` then `changed`), first is `before`, second is `commit`.
    // Or if there is one const, check whether there's another await+const right after (e.g. `before`, `await op()`, `changed`).
    let commit = if const_decls.len() == 2 {
        before = Some(extract_before_step(text, const_decls[0])?);
        for (aw_expr, calls_param) in leading_awaits {
            if sync.is_none() && !calls_param {
                sync = Some(SyncStepFact { conditional_on_remote: false, awaited_expr: aw_expr });
            } else {
                pre_commit_await_exprs.push(aw_expr);
            }
        }
        extract_commit_step(cx, bindings, const_decls[1], replace_span, pre_commit_await_exprs)?
    } else if const_decls.len() == 1 {
        // Check if followed by `await ...` and then another `const changed = await ...` (inline op between before & commit).
        if idx < body_prefix.len() && matches!(&body_prefix[idx], Statement::ExpressionStatement(_)) {
            let mut mid_awaits = Vec::new();
            let mut scan = idx;
            while scan < body_prefix.len() {
                if let Statement::ExpressionStatement(e) = &body_prefix[scan]
                    && let Expression::AwaitExpression(aw) = unwrap_expr(&e.expression)
                {
                    mid_awaits.push(src_text(text, aw.argument.span()).trim().to_string());
                    scan += 1;
                } else {
                    break;
                }
            }
            if scan < body_prefix.len()
                && let Statement::VariableDeclaration(v) = &body_prefix[scan]
                && v.declarations.len() == 1
            {
                before = Some(extract_before_step(text, const_decls[0])?);
                for (aw_expr, calls_param) in leading_awaits {
                    if sync.is_none() && !calls_param {
                        sync = Some(SyncStepFact { conditional_on_remote: false, awaited_expr: aw_expr });
                    } else {
                        pre_commit_await_exprs.push(aw_expr);
                    }
                }
                pre_commit_await_exprs.extend(mid_awaits);
                idx = scan + 1;
                extract_commit_step(cx, bindings, &v.declarations[0], replace_span, pre_commit_await_exprs)?
            } else {
                return None;
            }
        } else {
            for (aw_expr, calls_param) in leading_awaits {
                if sync.is_none() && !calls_param {
                    sync = Some(SyncStepFact { conditional_on_remote: false, awaited_expr: aw_expr });
                } else {
                    pre_commit_await_exprs.push(aw_expr);
                }
            }
            extract_commit_step(cx, bindings, const_decls[0], replace_span, pre_commit_await_exprs)?
        }
    } else {
        return None;
    };

    let changed_var = commit.changed_var.clone();

    // Optional `if (!remote) return { ... }`
    if idx < body_prefix.len()
        && let Some(rvar) = remote_var.as_deref()
        && let Some(ret_obj) = match_if_not_ident_return_obj(text, &body_prefix[idx], rvar, &changed_var, None)
    {
        no_remote_return = Some(ret_obj);
        idx += 1;
    }

    // Optional `const ahead = ...; if (!ahead) return { ... }`
    if idx + 1 < body_prefix.len()
        && let Statement::VariableDeclaration(v) = &body_prefix[idx]
        && v.declarations.len() == 1
        && let BindingPattern::BindingIdentifier(ahead_id) = &v.declarations[0].id
        && let Some(ahead_init) = &v.declarations[0].init
    {
        let ahead_var = ahead_id.name.to_string();
        if let Some(not_ahead_ret) = match_if_not_ident_return_obj(text, &body_prefix[idx + 1], &ahead_var, &changed_var, None) {
            match classify_ahead_init(text, ahead_init) {
                Some(kind) => {
                    ahead = Some(AheadStepFact { kind, not_ahead_return: not_ahead_ret });
                    idx += 2;
                }
                None => {
                    synthesizable = false;
                    idx += 2;
                }
            }
        }
    }

    // No unexpected trailing statements before the push try/catch.
    if idx != body_prefix.len() {
        return None;
    }

    // If `remote` was declared, require the matching `if (!remote) return ...` exit.
    let remote = match (remote_var, remote_kind, no_remote_return) {
        (Some(_), Some(kind), Some(no_remote_return)) => Some(RemoteCheckFact { kind, no_remote_return }),
        (None, None, None) => None,
        _ => return None,
    };

    // 4. Push try/catch phase.
    let trailing_return = (loop_idx + 1 < block_stmts.len()).then(|| &block_stmts[loop_idx + 1]);
    let (push, max_attempts) = extract_push_phase(
        text,
        push_try,
        push_handler,
        &attempt_var,
        attempt_start,
        header_max_attempts,
        &changed_var,
        before.as_ref().map(|b| b.var_name.as_str()),
        trailing_return,
    )?;

    if !(2..=MAX_BOUNDED_ATTEMPTS).contains(&max_attempts) {
        return None;
    }

    // 5. Outer catch phase (cleanup + committed: false return).
    let outer_catch = extract_outer_catch(text, outer_handler, &outer_catch_param, &changed_var)?;

    // 6. Build and verify ReturnContract.
    let return_contract = build_return_contract(&push, &outer_catch, remote.as_ref(), ahead.as_ref())?;

    // 7. Soundness disqualifier checks over the try/catch AST.
    let has_lock_reentry_inside_loop = contains_lock_call_in_span(cx, loop_oxc_span);
    let observes_clock_or_stack = contains_clock_or_stack_in_span(cx, try_stmt.span);
    let has_dynamic_port_mutation = contains_outer_mutation_in_span(cx, loop_oxc_span, &attempt_var);
    let has_extra_loop_state = contains_pre_loop_var_mutation(cx, loop_oxc_span, &pre_loop_mutable_syms);
    let has_unrelated_switches = contains_switch_in_span(cx, loop_oxc_span);

    let mut transition_count = 4u32; // loop + commit + push + outer_catch
    if !ensure_exprs.is_empty() {
        transition_count += 1;
    }
    if remote.is_some() {
        transition_count += 1;
    }
    if sync.is_some() {
        transition_count += 1;
    }
    if before.is_some() {
        transition_count += 1;
    }
    if ahead.is_some() {
        transition_count += 1;
    }
    if !push.rollback_exprs.is_empty() {
        transition_count += 1;
    }
    if !push.terminal_guards.is_empty() {
        transition_count += 1;
    }

    Some(RetryLoopFact {
        anchor,
        fn_name,
        span,
        enclosing,
        return_type_text,
        max_attempts,
        return_contract,
        ensure_exprs,
        remote,
        sync,
        before,
        commit,
        ahead,
        push,
        outer_catch,
        transition_count,
        has_lock_reentry_inside_loop,
        observes_clock_or_stack,
        has_dynamic_port_mutation,
        has_extra_loop_state,
        has_unrelated_switches,
        synthesizable,
    })
}

fn find_protocol_try_index(stmts: &[Statement<'_>]) -> Option<usize> {
    let last = stmts.len().checked_sub(1)?;
    if matches!(stmts[last], Statement::TryStatement(_)) { Some(last) } else { None }
}

fn collect_param_names(params: &FormalParameters<'_>) -> Vec<String> {
    params
        .items
        .iter()
        .filter_map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
            _ => None,
        })
        .collect()
}

fn find_async_keyword_span(text: &str, fn_start: u32, before_pos: u32) -> Option<(u32, u32)> {
    let slice = text.get(fn_start as usize..before_pos as usize)?;
    let rel = slice.find("async")?;
    let start = fn_start + rel as u32;
    let mut end = start + 5;
    let bytes = text.as_bytes();
    while (end as usize) < bytes.len() && bytes[end as usize].is_ascii_whitespace() {
        end += 1;
    }
    Some((start, end))
}

fn find_single_call_site(cx: &Cx, sym: SymbolId, param_names: &[String]) -> Option<SingleCallSite> {
    let mut call_site: Option<SingleCallSite> = None;
    let mut ref_count = 0usize;
    for r in cx.semantic.scoping().get_resolved_references(sym) {
        ref_count += 1;
        if ref_count > 1 {
            return None;
        }
        let (_, parent_kind) = cx.parent(r.node_id());
        let AstKind::CallExpression(call) = parent_kind else { return None };
        let ref_span = cx.semantic.nodes().kind(r.node_id()).span();
        if !matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.span == ref_span) {
            return None;
        }
        let args_match_params = call.arguments.len() == param_names.len()
            && call.arguments.iter().zip(param_names.iter()).all(|(arg, pname)| {
                arg.as_expression().is_some_and(|e| matches!(unwrap_expr(e), Expression::Identifier(id) if id.name.as_str() == pname))
            });
        call_site = Some(SingleCallSite { call_start: call.span.start, call_end: call.span.end, args_match_params });
    }
    call_site
}

struct LoopHeader<'a> {
    attempt_var: String,
    attempt_start: i64,
    header_max_attempts: Option<u32>,
    body_stmts: &'a [Statement<'a>],
    span: OxcSpan,
}

fn extract_loop_header<'a>(stmt: &'a Statement<'a>) -> Option<LoopHeader<'a>> {
    match stmt {
        Statement::ForStatement(f) => {
            let ForStatementInit::VariableDeclaration(v) = f.init.as_ref()? else { return None };
            if v.declarations.len() != 1 {
                return None;
            }
            let d = &v.declarations[0];
            let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
            let var_name = id.name.to_string();
            let start = numeric_int(d.init.as_ref()?)?;
            if start != 0 && start != 1 {
                return None;
            }
            // Verify `attempt++`, `++attempt`, or `attempt += 1`.
            let update = f.update.as_ref()?;
            if !is_increment_by_one(update, &var_name) {
                return None;
            }
            let bound = match f.test.as_ref() {
                None => None,
                Some(test) => {
                    let Expression::BinaryExpression(bin) = unwrap_expr(test) else { return None };
                    if ident_name(&bin.left) != Some(var_name.as_str()) {
                        return None;
                    }
                    let limit = numeric_int(&bin.right)?;
                    let attempts = match bin.operator {
                        BinaryOperator::LessThan => limit - start,
                        BinaryOperator::LessEqualThan => limit - start + 1,
                        _ => return None,
                    };
                    u32::try_from(attempts).ok()
                }
            };
            let Statement::BlockStatement(block) = &f.body else { return None };
            Some(LoopHeader {
                attempt_var: var_name,
                attempt_start: start,
                header_max_attempts: bound,
                body_stmts: &block.body,
                span: f.span,
            })
        }
        Statement::ForOfStatement(f) => {
            let ForStatementLeft::VariableDeclaration(v) = &f.left else { return None };
            if v.declarations.len() != 1 {
                return None;
            }
            let BindingPattern::BindingIdentifier(id) = &v.declarations[0].id else { return None };
            let var_name = id.name.to_string();
            let Expression::ArrayExpression(arr) = unwrap_expr(&f.right) else { return None };
            if arr.elements.len() < 2 {
                return None;
            }
            let mut vals = Vec::with_capacity(arr.elements.len());
            for el in &arr.elements {
                let ArrayExpressionElement::NumericLiteral(n) = el else { return None };
                if n.value.fract() != 0.0 {
                    return None;
                }
                vals.push(n.value as i64);
            }
            let start = vals[0];
            if !vals.iter().enumerate().all(|(i, &v)| v == start + i as i64) {
                return None;
            }
            let Statement::BlockStatement(block) = &f.body else { return None };
            Some(LoopHeader {
                attempt_var: var_name,
                attempt_start: start,
                header_max_attempts: Some(vals.len() as u32),
                body_stmts: &block.body,
                span: f.span,
            })
        }
        _ => None,
    }
}

fn classify_remote_init(text: &str, expr: &Expression<'_>) -> Option<RemoteInitKind> {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => {
            Some(RemoteInitKind::DirectAwait { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() })
        }
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            if let Expression::AwaitExpression(aw) = unwrap_expr(&bin.left) {
                if is_undefined_expr(&bin.right) {
                    return Some(RemoteInitKind::AwaitNotUndefined { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() });
                }
                if matches!(unwrap_expr(&bin.right), Expression::NullLiteral(_)) {
                    return Some(RemoteInitKind::AwaitNotNull { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() });
                }
            }
            if let Expression::AwaitExpression(aw) = unwrap_expr(&bin.right) {
                if is_undefined_expr(&bin.left) {
                    return Some(RemoteInitKind::AwaitNotUndefined { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() });
                }
                if matches!(unwrap_expr(&bin.left), Expression::NullLiteral(_)) {
                    return Some(RemoteInitKind::AwaitNotNull { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() });
                }
            }
            None
        }
        Expression::CallExpression(call) if ident_name(&call.callee) == Some("Boolean") && call.arguments.len() == 1 => {
            let arg = call.arguments[0].as_expression()?;
            if let Expression::AwaitExpression(aw) = unwrap_expr(arg) {
                Some(RemoteInitKind::AwaitTruthy { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() })
            } else if !expr_contains_await(arg) {
                Some(RemoteInitKind::SyncExpr { expr: src_text(text, expr.span()).trim().to_string() })
            } else {
                None
            }
        }
        Expression::UnaryExpression(u1) if u1.operator == UnaryOperator::LogicalNot => {
            if let Expression::UnaryExpression(u2) = unwrap_expr(&u1.argument)
                && u2.operator == UnaryOperator::LogicalNot
                && let Expression::AwaitExpression(aw) = unwrap_expr(&u2.argument)
            {
                return Some(RemoteInitKind::AwaitTruthy { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() });
            }
            if !expr_contains_await(expr) {
                Some(RemoteInitKind::SyncExpr { expr: src_text(text, expr.span()).trim().to_string() })
            } else {
                None
            }
        }
        other if !expr_contains_await(other) => Some(RemoteInitKind::SyncExpr { expr: src_text(text, expr.span()).trim().to_string() }),
        _ => None,
    }
}

fn match_if_ident_await(text: &str, stmt: &Statement<'_>, ident: &str) -> Option<String> {
    let Statement::IfStatement(if_stmt) = stmt else { return None };
    if if_stmt.alternate.is_some() || ident_name(&if_stmt.test) != Some(ident) {
        return None;
    }
    single_await_expr(text, &if_stmt.consequent)
}

fn single_await_expr(text: &str, stmt: &Statement<'_>) -> Option<String> {
    match stmt {
        Statement::ExpressionStatement(e) => {
            let Expression::AwaitExpression(aw) = unwrap_expr(&e.expression) else { return None };
            Some(src_text(text, aw.argument.span()).trim().to_string())
        }
        Statement::BlockStatement(b) if b.body.len() == 1 => single_await_expr(text, &b.body[0]),
        _ => None,
    }
}

fn extract_before_step(text: &str, decl: &VariableDeclarator<'_>) -> Option<BeforeStepFact> {
    let BindingPattern::BindingIdentifier(id) = &decl.id else { return None };
    let init = decl.init.as_ref()?;
    match unwrap_expr(init) {
        Expression::CallExpression(call) if call.arguments.is_empty() => {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            if mem.property.name.as_str() != "trim" {
                return None;
            }
            let Expression::AwaitExpression(aw) = unwrap_expr(&mem.object) else { return None };
            Some(BeforeStepFact {
                var_name: id.name.to_string(),
                awaited_expr: src_text(text, aw.argument.span()).trim().to_string(),
                trim: true,
            })
        }
        Expression::AwaitExpression(aw) => Some(BeforeStepFact {
            var_name: id.name.to_string(),
            awaited_expr: src_text(text, aw.argument.span()).trim().to_string(),
            trim: false,
        }),
        _ => None,
    }
}

fn extract_commit_step(
    cx: &Cx,
    bindings: &ImportBindings,
    decl: &VariableDeclarator<'_>,
    replace_span: (u32, u32),
    pre_commit_await_exprs: Vec<String>,
) -> Option<CommitStepFact> {
    let BindingPattern::BindingIdentifier(id) = &decl.id else { return None };
    let init = decl.init.as_ref()?;
    let Expression::AwaitExpression(aw) = unwrap_expr(init) else { return None };
    let text = cx.text();
    let call_expr = src_text(text, aw.argument.span()).trim().to_string();

    let helper = if let Expression::CallExpression(call) = unwrap_expr(&aw.argument)
        && let Expression::Identifier(callee_id) = unwrap_expr(&call.callee)
    {
        let args: Option<Vec<String>> =
            call.arguments.iter().map(|a| a.as_expression().map(|e| src_text(text, e.span()).trim().to_string())).collect();
        args.map(|args| {
            let sym = callee_id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id());
            let import = sym.and_then(|s| bindings.get(&s).cloned());
            let used_elsewhere_in_file = sym.is_some_and(|s| {
                cx.semantic.scoping().get_resolved_references(s).any(|r| {
                    let node_span = cx.semantic.nodes().kind(r.node_id()).span();
                    node_span.end <= replace_span.0 || node_span.start >= replace_span.1
                })
            });
            CommitHelperCall { local_name: callee_id.name.to_string(), import, args, used_elsewhere_in_file }
        })
    } else {
        None
    };

    Some(CommitStepFact { changed_var: id.name.to_string(), call_expr, pre_commit_await_exprs, helper })
}

fn match_if_not_ident_return_obj(
    text: &str,
    stmt: &Statement<'_>,
    ident: &str,
    changed_var: &str,
    error_param: Option<&str>,
) -> Option<ReturnObjShape> {
    let Statement::IfStatement(if_stmt) = stmt else { return None };
    if if_stmt.alternate.is_some() {
        return None;
    }
    let Expression::UnaryExpression(u) = unwrap_expr(&if_stmt.test) else { return None };
    if u.operator != UnaryOperator::LogicalNot || ident_name(&u.argument) != Some(ident) {
        return None;
    }
    let obj = single_return_object(&if_stmt.consequent)?;
    extract_return_obj_shape(text, obj, changed_var, error_param).map(|(shape, _)| shape)
}

fn classify_ahead_init(text: &str, expr: &Expression<'_>) -> Option<AheadInitKind> {
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(cond) => {
            let Expression::AwaitExpression(guard_aw) = unwrap_expr(&cond.test) else { return None };
            let Expression::BooleanLiteral(fb) = unwrap_expr(&cond.alternate) else { return None };
            let (count_await_expr, parse_mode) = extract_ahead_count_expr(text, &cond.consequent)?;
            Some(AheadInitKind::GuardedRefAndCount {
                guard_await_expr: src_text(text, guard_aw.argument.span()).trim().to_string(),
                count_await_expr,
                parse_mode,
                fallback_value: fb.value,
            })
        }
        Expression::AwaitExpression(aw) => {
            Some(AheadInitKind::DirectAwait { awaited_expr: src_text(text, aw.argument.span()).trim().to_string() })
        }
        other => {
            if let Some((awaited_expr, parse_mode)) = extract_ahead_count_expr(text, other) {
                return Some(AheadInitKind::AwaitParsed { awaited_expr, parse_mode });
            }
            if !expr_contains_await(other) {
                return Some(AheadInitKind::SyncExpr { expr: src_text(text, expr.span()).trim().to_string() });
            }
            None
        }
    }
}

fn extract_ahead_count_expr(text: &str, expr: &Expression<'_>) -> Option<(String, AheadCountParse)> {
    match unwrap_expr(expr) {
        // `(await count(...)).trim() !== '0'`
        Expression::BinaryExpression(bin)
            if matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) && is_zero_string(&bin.right) =>
        {
            let Expression::CallExpression(call) = unwrap_expr(&bin.left) else { return None };
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
            if mem.property.name.as_str() != "trim" || !call.arguments.is_empty() {
                return None;
            }
            let Expression::AwaitExpression(aw) = unwrap_expr(&mem.object) else { return None };
            Some((src_text(text, aw.argument.span()).trim().to_string(), AheadCountParse::TrimNotZero))
        }
        // `Number((await count(...)).trim()) > 0` or `Number(await count(...)) > 0`
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::GreaterThan) && numeric_int(&bin.right) == Some(0) => {
            let Expression::CallExpression(num_call) = unwrap_expr(&bin.left) else { return None };
            if ident_name(&num_call.callee) != Some("Number") || num_call.arguments.len() != 1 {
                return None;
            }
            let inner = num_call.arguments[0].as_expression()?;
            let aw = match unwrap_expr(inner) {
                Expression::AwaitExpression(aw) => aw,
                Expression::CallExpression(trim_call) => {
                    let Expression::StaticMemberExpression(mem) = unwrap_expr(&trim_call.callee) else { return None };
                    if mem.property.name.as_str() != "trim" {
                        return None;
                    }
                    let Expression::AwaitExpression(aw) = unwrap_expr(&mem.object) else { return None };
                    aw
                }
                _ => return None,
            };
            Some((src_text(text, aw.argument.span()).trim().to_string(), AheadCountParse::NumberGreaterThanZero))
        }
        // `Boolean(await count(...))`
        Expression::CallExpression(call) if ident_name(&call.callee) == Some("Boolean") && call.arguments.len() == 1 => {
            let Expression::AwaitExpression(aw) = unwrap_expr(call.arguments[0].as_expression()?) else { return None };
            Some((src_text(text, aw.argument.span()).trim().to_string(), AheadCountParse::Truthy))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_push_phase(
    text: &str,
    push_try: &TryStatement<'_>,
    push_handler: &CatchClause<'_>,
    attempt_var: &str,
    attempt_start: i64,
    header_max_attempts: Option<u32>,
    changed_var: &str,
    before_var: Option<&str>,
    trailing_return: Option<&Statement<'_>>,
) -> Option<(PushPhaseFact, u32)> {
    let try_body = &push_try.block.body;
    if try_body.len() < 2 {
        return None;
    }
    let mut push_exprs = Vec::new();
    for stmt in &try_body[..try_body.len() - 1] {
        let Statement::ExpressionStatement(e) = stmt else { return None };
        let Expression::AwaitExpression(aw) = unwrap_expr(&e.expression) else { return None };
        push_exprs.push(src_text(text, aw.argument.span()).trim().to_string());
    }
    let success_obj = single_return_object(try_body.last()?)?;
    let (success_return, _) = extract_return_obj_shape(text, success_obj, changed_var, None)?;

    let catch_param = catch_param_name(push_handler)?;
    let catch_stmts = &push_handler.body.body;
    if catch_stmts.is_empty() {
        return None;
    }

    let mut terminal_guards = Vec::new();
    let mut rollback_guarded_by_changed = false;
    let mut rollback_exprs = Vec::new();
    let mut idx = 0usize;

    // 1. Leading terminal guards: `if (<non-attempt cond>) return <obj>`
    while idx < catch_stmts.len() {
        let Statement::IfStatement(if_stmt) = &catch_stmts[idx] else { break };
        if if_stmt.alternate.is_some() {
            break;
        }
        if expr_mentions_ident(&if_stmt.test, attempt_var) {
            break;
        }
        let Some(ret_obj) = single_return_object(&if_stmt.consequent) else { break };
        if expr_contains_await(&if_stmt.test) {
            return None;
        }
        let (shape, err_expr) = extract_return_obj_shape(text, ret_obj, changed_var, Some(&catch_param))?;
        let cond_expr = src_text(text, if_stmt.test.span()).trim().to_string();
        let outcome = if shape_is_saved_not_pushed(&shape) {
            TerminalOutcomeKind::SavedNotPushed
        } else if shape_is_committed_failure(&shape) {
            TerminalOutcomeKind::FailedCommitted { error_expr: err_expr? }
        } else {
            return None;
        };
        terminal_guards.push(TerminalGuardFact { cond_expr, outcome, return_shape: shape });
        idx += 1;
    }

    // 2. Final refusal & retry rollback.
    // Pattern A: `if (attempt >= LAST) return <final>; [if (changed) await rollback...]`
    let (final_refusal_return, final_refusal_error_expr, proved_max) = if idx < catch_stmts.len()
        && let Statement::IfStatement(if_stmt) = &catch_stmts[idx]
        && if_stmt.alternate.is_none()
        && let Some(proved_max) = match_attempt_is_last(&if_stmt.test, attempt_var, attempt_start)
        && let Some(ret_obj) = single_return_object(&if_stmt.consequent)
    {
        let (shape, err_expr) = extract_return_obj_shape(text, ret_obj, changed_var, Some(&catch_param))?;
        idx += 1;
        extract_rollback_stmts(text, &catch_stmts[idx..], changed_var, &mut rollback_guarded_by_changed, &mut rollback_exprs)?;
        (shape, err_expr?, proved_max)
    }
    // Pattern B: `if (attempt < LAST) { [rollback]; continue; } return <final>;`
    else if idx < catch_stmts.len()
        && let Statement::IfStatement(if_stmt) = &catch_stmts[idx]
        && if_stmt.alternate.is_none()
        && let Some(proved_max) = match_attempt_has_more(&if_stmt.test, attempt_var, attempt_start)
    {
        let branch_stmts = match &if_stmt.consequent {
            Statement::BlockStatement(b) => b.body.as_slice(),
            other => std::slice::from_ref(other),
        };
        let without_continue = if matches!(branch_stmts.last(), Some(Statement::ContinueStatement(_))) {
            &branch_stmts[..branch_stmts.len() - 1]
        } else {
            return None;
        };
        extract_rollback_stmts(text, without_continue, changed_var, &mut rollback_guarded_by_changed, &mut rollback_exprs)?;
        idx += 1;
        if idx + 1 == catch_stmts.len()
            && let Some(ret_obj) = single_return_object(&catch_stmts[idx])
        {
            let (shape, err_expr) = extract_return_obj_shape(text, ret_obj, changed_var, Some(&catch_param))?;
            (shape, err_expr?, proved_max)
        } else {
            return None;
        }
    }
    // Pattern C: Bounded loop with `if (attempt < LAST) { rollback }` and trailing `return <final>` after loop.
    else if let Some(hmax) = header_max_attempts
        && let Some(trail) = trailing_return
        && let Some(ret_obj) = single_return_object(trail)
    {
        let (shape, err_expr) = extract_return_obj_shape(text, ret_obj, changed_var, Some(&catch_param))?;
        extract_rollback_stmts(text, &catch_stmts[idx..], changed_var, &mut rollback_guarded_by_changed, &mut rollback_exprs)?;
        (shape, err_expr?, hmax)
    } else {
        return None;
    };
    if let Some(hmax) = header_max_attempts
        && hmax != proved_max
    {
        return None;
    }

    let rollback_uses_before = before_var.is_some_and(|bv| rollback_exprs.iter().any(|e| contains_ident_token(e, bv)));

    Some((
        PushPhaseFact {
            push_exprs,
            success_return,
            catch_param,
            terminal_guards,
            final_refusal_error_expr,
            final_refusal_return,
            rollback_guarded_by_changed,
            rollback_uses_before,
            rollback_exprs,
        },
        proved_max,
    ))
}

fn extract_rollback_stmts(
    text: &str,
    stmts: &[Statement<'_>],
    changed_var: &str,
    guarded_by_changed: &mut bool,
    out: &mut Vec<String>,
) -> Option<()> {
    if stmts.is_empty() {
        return Some(());
    }
    if stmts.len() == 1
        && let Statement::IfStatement(if_stmt) = &stmts[0]
        && if_stmt.alternate.is_none()
        && ident_name(&if_stmt.test) == Some(changed_var)
    {
        *guarded_by_changed = true;
        let inner = match &if_stmt.consequent {
            Statement::BlockStatement(b) => b.body.as_slice(),
            other => std::slice::from_ref(other),
        };
        for s in inner {
            out.push(single_await_expr(text, s)?);
        }
        return Some(());
    }
    for s in stmts {
        if let Statement::ContinueStatement(_) = s {
            continue;
        }
        out.push(single_await_expr(text, s)?);
    }
    Some(())
}

fn extract_outer_catch(text: &str, handler: &CatchClause<'_>, catch_param: &str, changed_var: &str) -> Option<OuterCatchFact> {
    let stmts = &handler.body.body;
    if stmts.is_empty() {
        return None;
    }
    let mut cleanup_exprs = Vec::new();
    for s in &stmts[..stmts.len() - 1] {
        cleanup_exprs.push(single_await_expr(text, s)?);
    }
    let ret_obj = single_return_object(stmts.last()?)?;
    let (failure_return, err_expr) = extract_return_obj_shape(text, ret_obj, changed_var, Some(catch_param))?;
    Some(OuterCatchFact { catch_param: catch_param.to_string(), cleanup_exprs, error_expr: err_expr?, failure_return })
}

fn extract_return_obj_shape(
    text: &str,
    obj: &ObjectExpression<'_>,
    changed_var: &str,
    error_param: Option<&str>,
) -> Option<(ReturnObjShape, Option<String>)> {
    let mut fields = Vec::with_capacity(obj.properties.len());
    let mut error_expr: Option<String> = None;
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
        let key = property_key_name(&p.key)?;
        let val = match unwrap_expr(&p.value) {
            Expression::BooleanLiteral(b) => ReturnFieldVal::Bool(b.value),
            Expression::Identifier(id) if id.name.as_str() == changed_var => ReturnFieldVal::ChangedVar,
            other => {
                let raw = src_text(text, other.span()).trim().to_string();
                let is_err_field =
                    matches!(key.as_str(), "error" | "reason" | "message") || error_param.is_some_and(|ep| expr_mentions_ident(other, ep));
                if is_err_field {
                    error_expr = Some(raw);
                    ReturnFieldVal::ErrorExpr
                } else {
                    ReturnFieldVal::Other(raw)
                }
            }
        };
        fields.push((key, val));
    }
    Some((ReturnObjShape { fields }, error_expr))
}

fn build_return_contract(
    push: &PushPhaseFact,
    outer_catch: &OuterCatchFact,
    remote: Option<&RemoteCheckFact>,
    ahead: Option<&AheadStepFact>,
) -> Option<ReturnContract> {
    let ok_field = find_bool_key(&push.success_return, true)
        .filter(|k| *k != "pushed" && *k != "changed" && *k != "committed")
        .filter(|k| find_bool_val(&push.final_refusal_return, k) == Some(false))
        .filter(|k| find_bool_val(&outer_catch.failure_return, k) == Some(false));

    let has_pushed = find_bool_val(&push.success_return, "pushed") == Some(true);
    let final_refusal_committed = find_bool_val(&push.final_refusal_return, "committed")?;
    let outer_failure_committed = find_bool_val(&outer_catch.failure_return, "committed")?;
    // Canonical transactional invariant: final push refusal keeps committed=true; outer catch rollback reports committed=false.
    if !final_refusal_committed || outer_failure_committed {
        return None;
    }
    if !has_pushed {
        return None;
    }
    if let Some(rem) = remote
        && find_bool_val(&rem.no_remote_return, "pushed") != Some(false)
    {
        return None;
    }
    if let Some(ah) = ahead
        && find_bool_val(&ah.not_ahead_return, "pushed") != Some(false)
    {
        return None;
    }

    let final_err_field = find_error_key(&push.final_refusal_return)?;
    let outer_err_field = find_error_key(&outer_catch.failure_return)?;
    if final_err_field != outer_err_field {
        return None;
    }

    let has_changed = push.success_return.fields.iter().any(|(k, _)| k == "changed");
    let mut success_keys: Vec<String> = push.success_return.fields.iter().map(|(k, _)| k.clone()).collect();
    success_keys.sort();
    let mut failure_keys: Vec<String> = push.final_refusal_return.fields.iter().map(|(k, _)| k.clone()).collect();
    failure_keys.sort();
    let mut outer_keys: Vec<String> = outer_catch.failure_return.fields.iter().map(|(k, _)| k.clone()).collect();
    outer_keys.sort();
    if failure_keys != outer_keys {
        return None;
    }

    Some(ReturnContract {
        ok_field,
        has_changed,
        has_pushed,
        has_committed: true,
        error_field: final_err_field,
        final_refusal_committed,
        outer_failure_committed,
        success_keys,
        failure_keys,
    })
}

fn shape_is_saved_not_pushed(shape: &ReturnObjShape) -> bool {
    find_bool_val(shape, "pushed") == Some(false)
        && find_bool_val(shape, "committed") != Some(false)
        && find_bool_val(shape, "ok") != Some(false)
}

fn shape_is_committed_failure(shape: &ReturnObjShape) -> bool {
    find_bool_val(shape, "committed") == Some(true) && find_error_key(shape).is_some()
}

fn find_bool_key(shape: &ReturnObjShape, wanted: bool) -> Option<String> {
    shape.fields.iter().find_map(|(k, v)| (*v == ReturnFieldVal::Bool(wanted)).then(|| k.clone()))
}

fn find_bool_val(shape: &ReturnObjShape, key: &str) -> Option<bool> {
    shape.fields.iter().find_map(|(k, v)| match v {
        ReturnFieldVal::Bool(b) if k == key => Some(*b),
        _ => None,
    })
}

fn find_error_key(shape: &ReturnObjShape) -> Option<String> {
    shape.fields.iter().find_map(|(k, v)| matches!(v, ReturnFieldVal::ErrorExpr).then(|| k.clone()))
}

fn match_attempt_is_last(test: &Expression<'_>, attempt_var: &str, start: i64) -> Option<u32> {
    let Expression::BinaryExpression(bin) = unwrap_expr(test) else { return None };
    if ident_name(&bin.left) == Some(attempt_var)
        && let Some(rhs) = numeric_int(&bin.right)
    {
        let max = match bin.operator {
            BinaryOperator::GreaterEqualThan | BinaryOperator::StrictEquality | BinaryOperator::Equality => rhs - start + 1,
            BinaryOperator::GreaterThan => rhs - start + 2,
            _ => return None,
        };
        return u32::try_from(max).ok();
    }
    // `attempt + 1 >= N`
    if let Expression::BinaryExpression(lhs) = unwrap_expr(&bin.left)
        && lhs.operator == BinaryOperator::Addition
        && ident_name(&lhs.left) == Some(attempt_var)
        && numeric_int(&lhs.right) == Some(1)
        && let Some(rhs) = numeric_int(&bin.right)
    {
        let max = match bin.operator {
            BinaryOperator::GreaterEqualThan | BinaryOperator::StrictEquality | BinaryOperator::Equality => rhs - start,
            _ => return None,
        };
        return u32::try_from(max).ok();
    }
    None
}

fn match_attempt_has_more(test: &Expression<'_>, attempt_var: &str, start: i64) -> Option<u32> {
    let Expression::BinaryExpression(bin) = unwrap_expr(test) else { return None };
    if ident_name(&bin.left) == Some(attempt_var)
        && let Some(rhs) = numeric_int(&bin.right)
    {
        let max = match bin.operator {
            BinaryOperator::LessThan => rhs - start + 1,
            BinaryOperator::LessEqualThan => rhs - start + 2,
            _ => return None,
        };
        return u32::try_from(max).ok();
    }
    // `attempt + 1 < N`
    if let Expression::BinaryExpression(lhs) = unwrap_expr(&bin.left)
        && lhs.operator == BinaryOperator::Addition
        && ident_name(&lhs.left) == Some(attempt_var)
        && numeric_int(&lhs.right) == Some(1)
        && let Some(rhs) = numeric_int(&bin.right)
    {
        let max = match bin.operator {
            BinaryOperator::LessThan => rhs - start,
            _ => return None,
        };
        return u32::try_from(max).ok();
    }
    None
}

fn single_return_object<'a>(stmt: &'a Statement<'a>) -> Option<&'a ObjectExpression<'a>> {
    match stmt {
        Statement::ReturnStatement(r) => match unwrap_expr(r.argument.as_ref()?) {
            Expression::ObjectExpression(obj) => Some(obj),
            _ => None,
        },
        Statement::BlockStatement(b) if b.body.len() == 1 => single_return_object(&b.body[0]),
        _ => None,
    }
}

fn catch_param_name(handler: &CatchClause<'_>) -> Option<String> {
    let param = handler.param.as_ref()?;
    match &param.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        _ => None,
    }
}

fn is_increment_by_one(expr: &Expression<'_>, var: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
            matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == var)
        }
        Expression::AssignmentExpression(a)
            if a.operator == AssignmentOperator::Addition
                && matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == var)
                && numeric_int(&a.right) == Some(1) =>
        {
            true
        }
        _ => false,
    }
}

fn numeric_int(expr: &Expression<'_>) -> Option<i64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 => Some(n.value as i64),
        _ => None,
    }
}

fn is_zero_string(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::StringLiteral(s) if s.value.as_str() == Some("0"))
}

fn is_undefined_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void,
        _ => false,
    }
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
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

fn call_targets_param(expr: &Expression<'_>, param_names: &BTreeSet<&str>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => ident_name(&call.callee).is_some_and(|n| param_names.contains(n)),
        _ => false,
    }
}

fn expr_contains_await(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(_) => true,
        Expression::CallExpression(c) => {
            expr_contains_await(&c.callee) || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_await))
        }
        Expression::StaticMemberExpression(m) => expr_contains_await(&m.object),
        Expression::ComputedMemberExpression(m) => expr_contains_await(&m.object) || expr_contains_await(&m.expression),
        Expression::BinaryExpression(b) => expr_contains_await(&b.left) || expr_contains_await(&b.right),
        Expression::LogicalExpression(l) => expr_contains_await(&l.left) || expr_contains_await(&l.right),
        Expression::ConditionalExpression(c) => {
            expr_contains_await(&c.test) || expr_contains_await(&c.consequent) || expr_contains_await(&c.alternate)
        }
        Expression::UnaryExpression(u) => expr_contains_await(&u.argument),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(expr_contains_await),
        Expression::ArrayExpression(a) => a.elements.iter().any(|el| el.as_expression().is_some_and(expr_contains_await)),
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => expr_contains_await(&prop.value),
            ObjectPropertyKind::SpreadProperty(sp) => expr_contains_await(&sp.argument),
            ObjectPropertyKind::MethodProperty(_) => false,
        }),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == name,
        Expression::CallExpression(c) => {
            expr_mentions_ident(&c.callee, name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_ident(e, name)))
        }
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, name) || expr_mentions_ident(&m.expression, name),
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, name) || expr_mentions_ident(&b.right, name),
        Expression::LogicalExpression(l) => expr_mentions_ident(&l.left, name) || expr_mentions_ident(&l.right, name),
        Expression::ConditionalExpression(c) => {
            expr_mentions_ident(&c.test, name) || expr_mentions_ident(&c.consequent, name) || expr_mentions_ident(&c.alternate, name)
        }
        Expression::UnaryExpression(u) => expr_mentions_ident(&u.argument, name),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_mentions_ident(e, name)),
        Expression::AwaitExpression(a) => expr_mentions_ident(&a.argument, name),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                expr_mentions_ident(&call.callee, name)
                    || call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_ident(e, name)))
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                expr_mentions_ident(&m.object, name) || expr_mentions_ident(&m.expression, name)
            }
            _ => false,
        },
        _ => false,
    }
}

fn contains_lock_call_in_span(cx: &Cx, span: OxcSpan) -> bool {
    cx.nodes().any(|node| {
        if !span.contains_inclusive(node.kind().span()) {
            return false;
        }
        let AstKind::CallExpression(call) = node.kind() else { return false };
        let Some(name) = local::callee_name(&call.callee) else { return false };
        let lower = name.to_ascii_lowercase();
        lower.contains("lock") || lower.contains("mutex") || lower == "acquire" || lower == "runexclusive"
    })
}

fn contains_clock_or_stack_in_span(cx: &Cx, span: OxcSpan) -> bool {
    cx.nodes().any(|node| {
        if !span.contains_inclusive(node.kind().span()) {
            return false;
        }
        match node.kind() {
            AstKind::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                if prop == "stack" || prop == "captureStackTrace" {
                    return true;
                }
                if prop == "now" && matches!(ident_name(&m.object), Some("Date" | "performance")) {
                    return true;
                }
                false
            }
            AstKind::NewExpression(n) => ident_name(&n.callee) == Some("Date"),
            _ => false,
        }
    })
}

fn contains_outer_mutation_in_span(cx: &Cx, loop_span: OxcSpan, attempt_var: &str) -> bool {
    let scoping = cx.semantic.scoping();
    cx.nodes().any(|node| {
        let nspan = node.kind().span();
        if !loop_span.contains_inclusive(nspan) {
            return false;
        }
        match node.kind() {
            AstKind::AssignmentExpression(a) => match &a.left {
                AssignmentTarget::AssignmentTargetIdentifier(id) => {
                    if id.name.as_str() == attempt_var {
                        return false;
                    }
                    id.reference_id
                        .get()
                        .and_then(|r| scoping.get_reference(r).symbol_id())
                        .is_some_and(|sym| !loop_span.contains_inclusive(scoping.symbol_span(sym)))
                }
                AssignmentTarget::StaticMemberExpression(_) | AssignmentTarget::ComputedMemberExpression(_) => true,
                _ => false,
            },
            _ => false,
        }
    })
}

fn contains_pre_loop_var_mutation(cx: &Cx, loop_span: OxcSpan, pre_loop_syms: &BTreeSet<SymbolId>) -> bool {
    if pre_loop_syms.is_empty() {
        return false;
    }
    let scoping = cx.semantic.scoping();
    pre_loop_syms.iter().any(|&sym| {
        scoping
            .get_resolved_references(sym)
            .any(|r| r.is_write() && loop_span.contains_inclusive(cx.semantic.nodes().kind(r.node_id()).span()))
    })
}

fn contains_switch_in_span(cx: &Cx, span: OxcSpan) -> bool {
    cx.nodes().any(|n| span.contains_inclusive(n.kind().span()) && matches!(n.kind(), AstKind::SwitchStatement(_)))
}

fn contains_ident_token(text: &str, ident: &str) -> bool {
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    for (idx, _) in text.match_indices(ident) {
        let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
        let right = idx + ident.len();
        let right_ok = right == bytes.len() || !is_id(bytes[right]);
        if left_ok && right_ok {
            return true;
        }
    }
    false
}

fn src_text(text: &str, span: OxcSpan) -> &str {
    text.get(span.start as usize..span.end as usize).unwrap_or("")
}
