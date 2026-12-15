//! Semantic AST rewrite synthesis for S8:RepairResource + S9:RepairSafety (+ N11 + N14).
//!
//! Every emitted `RewriteCandidate` is constructed from Oxc AST + `Semantic` scoping +
//! `IntentMap` context, verified for non-overlapping spans and zero parse errors via
//! `valid_after_edits`, and returned as plain data to `src/plan/safety_fix.rs`.

use super::{
    FileRewriteCx, RewriteCandidate, TextReplacement, contains_ident, fresh_ident, header_insert_offset, line_indent, line_start, newline,
    statement_deletion_bounds, valid_after_edits,
};
use crate::model::RepoPath;
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement,
    Expression, ForStatementInit, ImportDeclarationSpecifier, ImportOrExportKind, JSXAttributeItem, JSXAttributeName, JSXAttributeValue,
    MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator,
};
use oxc_semantic::{AstNode, NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, Span as AstSpan};
use std::collections::BTreeSet;

/// Dominant error-handling style of the enclosing function, copied from `IntentMap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SafetyErrorStyle {
    #[default]
    Unknown,
    Throws,
    Asserts,
    ReturnsNullable,
    ReturnsResult,
    Logs,
}

/// Whole-program intent for the function enclosing a finding.
#[derive(Clone, Debug, Default)]
pub struct SafetyFunctionIntent {
    pub error_style: SafetyErrorStyle,
    pub is_async: bool,
    pub is_react_component: bool,
    pub is_react_hook: bool,
    pub returns_void: bool,
    pub returns_nullable: bool,
    /// Byte spans of calls inside the function whose summaries indicate they may throw.
    pub throwing_call_spans: Vec<(u32, u32)>,
}

/// Module-level runtime capabilities and repo conventions from `IntentMap`.
#[derive(Clone, Debug, Default)]
pub struct SafetyModuleIntent {
    pub supports_object_has_own: bool,
    pub supports_structured_clone: bool,
    pub is_edge: bool,
    pub is_browser: bool,
    /// Exported repo assertion helper `(name, relative_import_specifier)` when discovered.
    pub assert_helper: Option<(String, String)>,
}

/// One finding in a file to synthesize semantic repairs for.
#[derive(Clone, Debug)]
pub struct SafetyTarget<'a> {
    pub rule: &'a str,
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub message: &'a str,
    /// Witness and flow-trace spans `(start, end, note)` carried by the finding.
    pub hints: Vec<(u32, u32, &'a str)>,
    pub function: SafetyFunctionIntent,
}

fn with_semantic_nodes<R>(
    path: &RepoPath,
    text: &str,
    f: impl for<'a> FnOnce(&oxc_ast::ast::Program<'a>, &Semantic<'a>) -> R,
) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).with_cfg(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

/// Synthesize ranked semantic repair candidates for every `SafetyTarget` in a single file.
pub fn synthesize_file(cx: &FileRewriteCx<'_>, module: &SafetyModuleIntent, targets: &[SafetyTarget<'_>]) -> Vec<Vec<RewriteCandidate>> {
    if targets.is_empty() {
        return Vec::new();
    }
    with_semantic_nodes(cx.path, cx.text, |program, semantic| {
        let scx = SafetyCx { cx, program, semantic, module, nl: newline(cx.text) };
        targets.iter().map(|target| scx.synthesize_one(target)).collect()
    })
    .unwrap_or_else(|| vec![Vec::new(); targets.len()])
}

/// Proactive N11 synthesis: detect and redact URL credentials interpolated into `Error` / `console.*`.
pub fn synthesize_url_credential_redaction(cx: &FileRewriteCx<'_>, module: &SafetyModuleIntent) -> Vec<RewriteCandidate> {
    with_semantic_nodes(cx.path, cx.text, |program, semantic| {
        let scx = SafetyCx { cx, program, semantic, module, nl: newline(cx.text) };
        scx.scan_url_credential_redactions()
    })
    .unwrap_or_default()
}

/// Proactive N14 synthesis: guard unbounded stream staging buffer writes with `HIGH_WATER_MARK`.
pub fn synthesize_stream_backpressure_cap(cx: &FileRewriteCx<'_>, module: &SafetyModuleIntent) -> Vec<RewriteCandidate> {
    with_semantic_nodes(cx.path, cx.text, |program, semantic| {
        let scx = SafetyCx { cx, program, semantic, module, nl: newline(cx.text) };
        scx.scan_stream_backpressure_caps()
    })
    .unwrap_or_default()
}

struct SafetyCx<'a, 's> {
    cx: &'a FileRewriteCx<'a>,
    program: &'s oxc_ast::ast::Program<'s>,
    semantic: &'s Semantic<'s>,
    module: &'a SafetyModuleIntent,
    nl: &'static str,
}

type RawEdit = (u32, u32, String);

impl<'a, 's> SafetyCx<'a, 's> {
    fn text(&self) -> &'a str {
        self.cx.text
    }

    fn slice(&self, span: AstSpan) -> &'a str {
        &self.cx.text[span.start as usize..span.end as usize]
    }

    fn is_ts(&self) -> bool {
        let p = self.cx.path.as_str();
        p.ends_with(".ts") || p.ends_with(".tsx") || p.ends_with(".mts") || p.ends_with(".cts")
    }

    fn push_candidate(
        &self,
        out: &mut Vec<RewriteCandidate>,
        strategy: &'static str,
        step: String,
        mut edits: Vec<RawEdit>,
        cascading: bool,
    ) {
        if edits.is_empty() {
            return;
        }
        edits.sort_by_key(|(s, e, _)| (*s, *e));
        let borrowed: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        if !valid_after_edits(self.cx.path, self.cx.text, &borrowed) {
            return;
        }
        // Avoid emitting byte-identical duplicate candidates in a tournament.
        let replacements: Vec<TextReplacement> =
            edits.into_iter().map(|(start, end, text)| TextReplacement { file: self.cx.file, start, end, text }).collect();
        if out.iter().any(|existing| existing.edits == replacements) {
            return;
        }
        out.push(RewriteCandidate { strategy, step, edits: replacements, text: None, cascading });
    }

    fn synthesize_one(&self, target: &SafetyTarget<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        match target.rule {
            // ---- Part A: S9 RepairSafety (41 existing + N11) ----
            "null-deref-on-feasible-path" => self.fix_null_deref(target, &mut out),
            "swallowed-error" => self.fix_swallowed_error(target, &mut out),
            "unchecked-fetch-status" => self.fix_unchecked_fetch_status(target, &mut out),
            "exhaustive-union" => self.fix_exhaustive_union(target, &mut out),
            "dropped-error-cause" => self.fix_dropped_error_cause(target, &mut out),
            "unreasoned-disable" => self.fix_unreasoned_disable(target, &mut out),
            "mixed-plus-operands" => self.fix_mixed_plus_operands(target, &mut out),
            "unescaped-template-context" => self.fix_unescaped_template_context(target, &mut out),
            "inconsistent-return" => self.fix_inconsistent_return(target, &mut out),
            "prototype-pollution-key" => self.fix_prototype_pollution_key(target, &mut out),
            "url-authority-injection" => self.fix_url_authority_injection(target, &mut out),
            "array-callback-return" => self.fix_array_callback_return(target, &mut out),
            "falsy-cache-lookup" => self.fix_falsy_cache_lookup(target, &mut out),
            "mismatched-timer-cleanup" => self.fix_mismatched_timer_cleanup(target, &mut out),
            "set-cookie-header-overwrite" => self.fix_set_cookie_header_overwrite(target, &mut out),
            "assignment-in-condition" => self.fix_assignment_in_condition(target, &mut out),
            "broken-comparison-chain-or-range" => self.fix_broken_comparison_chain(target, &mut out),
            "catch-falls-through" => self.fix_catch_falls_through(target, &mut out),
            "command-injection" => self.fix_command_injection(target, &mut out),
            "loop-mutation-index-skip" => self.fix_loop_mutation_index_skip(target, &mut out),
            "missing-getter-return" => self.fix_missing_getter_return(target, &mut out),
            "string-case-or-char-mismatch" => self.fix_string_case_mismatch(target, &mut out),
            "unassigned-variable-read" => self.fix_unassigned_variable_read(target, &mut out),
            "unsafe-html-sink" => self.fix_unsafe_html_sink(target, &mut out),
            "unsafe-iframe-sandbox" => self.fix_unsafe_iframe_sandbox(target, &mut out),
            "unsafe-optional-chaining" => self.fix_unsafe_optional_chaining(target, &mut out),
            "unsafe-unary-minus" => self.fix_unsafe_unary_minus(target, &mut out),
            "use-after-close" => self.fix_use_after_close(target, &mut out),
            "weak-crypto" => self.fix_weak_crypto(target, &mut out),
            "controlled-input-without-handler" => self.fix_controlled_input(target, &mut out),
            "incomplete-url-host-check" => self.fix_incomplete_url_host_check(target, &mut out),
            "nullable-guard-gap-on-any" => self.fix_nullable_guard_gap(target, &mut out),
            "partial-function-on-external-text" => self.fix_partial_function(target, &mut out),
            "prototype-chain-lookup" => self.fix_prototype_chain_lookup(target, &mut out),
            "switch-fallthrough" => self.fix_switch_fallthrough(target, &mut out),
            "timing-unsafe-secret-compare" => self.fix_timing_unsafe_compare(target, &mut out),
            "unchecked-index-deref" => self.fix_unchecked_index_deref(target, &mut out),
            "unsafe-dynamic-regexp" => self.fix_unsafe_dynamic_regexp(target, &mut out),
            "unsafe-template-value" => self.fix_unsafe_template_value(target, &mut out),
            "unvalidated-postmessage-origin" => self.fix_unvalidated_postmessage(target, &mut out),
            "log-and-rethrow" => self.fix_log_and_rethrow(target, &mut out),
            "toctou-across-await" => self.fix_toctou_across_await(target, &mut out),
            "stale-check-after-await" => self.fix_stale_check_after_await(target, &mut out),
            "raw-sql" => self.fix_raw_sql(target, &mut out),
            "url-credential-leak-in-log" | "url-credential-redaction-in-logs" => self.fix_url_credential_redaction(target, &mut out),
            // ---- Part B: S8 RepairResource & React Lifecycle (19 existing + N14) ----
            "leaked-listener" => self.fix_leaked_listener(target, &mut out),
            "effect-fetch-setstate" => self.fix_effect_fetch_setstate(target, &mut out),
            "finally-overrides-error" => self.fix_finally_overrides_error(target, &mut out),
            "uncleared-interval" => self.fix_uncleared_interval(target, &mut out),
            "race-timer-leak" => self.fix_race_timer_leak(target, &mut out),
            "unstable-dep-effect-loop" => self.fix_unstable_dep_effect_loop(target, &mut out),
            "unstable-memo-or-context-prop" => self.fix_unstable_memo_or_context_prop(target, &mut out),
            "unstable-store-args" => self.fix_unstable_store_args(target, &mut out),
            "unstable-nested-component" => self.fix_unstable_nested_component(target, &mut out),
            "derived-state-effect" => self.fix_derived_state_effect(target, &mut out),
            "dropped-disposer" => self.fix_dropped_disposer(target, &mut out),
            "uncleaned-resource" => self.fix_uncleaned_resource(target, &mut out),
            "resource-leak-on-error-path" => self.fix_resource_leak_on_error_path(target, &mut out),
            "unreleased-reader" => self.fix_unreleased_reader(target, &mut out),
            "missing-abort-propagation" => self.fix_missing_abort_propagation(target, &mut out),
            "stale-state-in-deferred-callback" => self.fix_stale_state_in_deferred_callback(target, &mut out),
            "stream-pipe-unhandled-error" => self.fix_stream_pipe_unhandled_error(target, &mut out),
            "overlapping-cleanup" => self.fix_overlapping_cleanup(target, &mut out),
            "reset-effect" => self.fix_reset_effect(target, &mut out),
            "stream-highwatermark-backpressure-cap" => self.fix_stream_backpressure_cap(target, &mut out),
            _ => {}
        }
        out
    }

    // =========================================================================
    // Shared AST / Semantic Helpers
    // =========================================================================

    fn nodes(&self) -> impl Iterator<Item = &'s AstNode<'s>> {
        self.semantic.nodes().iter()
    }

    fn ancestors(&self, id: NodeId) -> impl Iterator<Item = (NodeId, AstKind<'s>)> + '_ {
        let nodes = self.semantic.nodes();
        nodes.ancestor_ids(id).map(move |aid| (aid, nodes.kind(aid)))
    }

    fn parent(&self, id: NodeId) -> (NodeId, AstKind<'s>) {
        let nodes = self.semantic.nodes();
        let mut pid = nodes.parent_id(id);
        while let AstKind::ParenthesizedExpression(_) = nodes.kind(pid) {
            pid = nodes.parent_id(pid);
        }
        (pid, nodes.kind(pid))
    }

    fn enclosing_function(&self, id: NodeId) -> Option<NodeId> {
        self.ancestors(id).find(|(_, k)| is_fn_kind(k)).map(|(nid, _)| nid)
    }

    fn enclosing_statement(&self, id: NodeId) -> Option<(NodeId, AstSpan)> {
        let own = self.semantic.nodes().kind(id);
        if is_stmt_kind(&own) {
            return Some((id, own.span()));
        }
        self.ancestors(id).find(|(_, k)| is_stmt_kind(k)).map(|(nid, k)| (nid, k.span()))
    }

    fn find_exact(&self, start: u32, end: u32, pred: impl Fn(&AstKind<'s>) -> bool) -> Option<&'s AstNode<'s>> {
        self.nodes().find(|n| {
            let s = n.span();
            s.start == start && s.end == end && pred(&n.kind())
        })
    }

    fn find_innermost(&self, start: u32, end: u32, pred: impl Fn(&AstKind<'s>) -> bool) -> Option<&'s AstNode<'s>> {
        self.nodes()
            .filter(|n| {
                let s = n.span();
                s.start <= start && end <= s.end && pred(&n.kind())
            })
            .min_by_key(|n| {
                let s = n.span();
                (s.end.saturating_sub(s.start), std::cmp::Reverse(s.start))
            })
    }

    fn find_overlapping(&self, start: u32, end: u32, pred: impl Fn(&AstKind<'s>) -> bool) -> Option<&'s AstNode<'s>> {
        self.find_exact(start, end, &pred).or_else(|| self.find_innermost(start, end, &pred)).or_else(|| {
            self.nodes()
                .filter(|n| {
                    let s = n.span();
                    s.start >= start && s.end <= end && pred(&n.kind())
                })
                .min_by_key(|n| n.span().start)
        })
    }

    fn enclosing_effect(&self, node_id: NodeId) -> Option<(NodeId, &'s CallExpression<'s>, NodeId)> {
        let mut fn_id = None;
        for (aid, kind) in self.ancestors(node_id) {
            if fn_id.is_none() && is_fn_kind(&kind) {
                fn_id = Some(aid);
            }
            if let AstKind::CallExpression(call) = kind
                && matches!(callee_name(&call.callee), Some("useEffect" | "useLayoutEffect"))
                && let Some(effect_fn) = fn_id
            {
                return Some((aid, call, effect_fn));
            }
        }
        None
    }

    /// Ensure `imported_name` is imported as a named value import from `source`.
    /// Returns `None` if already imported in this file, else an edit inserting it.
    fn ensure_named_import(&self, source: &str, imported_name: &str) -> Option<RawEdit> {
        let mut matching_import: Option<(u32, bool)> = None;
        for node in self.nodes() {
            let AstKind::ImportDeclaration(decl) = node.kind() else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec_src) = decl.source.value.as_str() else { continue };
            if spec_src != source {
                continue;
            }
            if let Some(specs) = &decl.specifiers {
                let mut last_named_end = None;
                for spec in specs {
                    if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec {
                        if s.imported.name().as_str() == imported_name || s.local.name.as_str() == imported_name {
                            return None;
                        }
                        last_named_end = Some(s.span.end);
                    }
                }
                if let Some(end) = last_named_end {
                    matching_import = Some((end, true));
                }
            }
        }
        if let Some((insert_at, true)) = matching_import {
            return Some((insert_at, insert_at, format!(", {imported_name}")));
        }
        let pos = header_insert_offset(self.text()) as u32;
        Some((pos, pos, format!("import {{ {imported_name} }} from '{source}';{}", self.nl)))
    }

    /// Find an `AbortSignal` expression in scope inside `fn_id` (e.g. `signal`, `options.signal`, `controller.signal`).
    fn find_signal_in_scope(&self, fn_id: NodeId) -> Option<String> {
        let fn_span = self.semantic.nodes().kind(fn_id).span();
        // Check formal parameters of enclosing function(s)
        for (aid, kind) in std::iter::once((fn_id, self.semantic.nodes().kind(fn_id))).chain(self.ancestors(fn_id)) {
            let params = match kind {
                AstKind::Function(f) => Some(&f.params),
                AstKind::ArrowFunctionExpression(f) => Some(&f.params),
                _ => None,
            };
            if let Some(params) = params {
                for param in &params.items {
                    if let Some(ann) = &param.type_annotation {
                        let ann_txt = self.slice(ann.span);
                        if ann_txt.contains("AbortSignal")
                            && let Some(id) = param.pattern.get_binding_identifier()
                        {
                            return Some(id.name.as_str().to_string());
                        }
                    }
                    match &param.pattern {
                        BindingPattern::BindingIdentifier(id) => {
                            let name = id.name.as_str();
                            if matches!(name, "signal" | "abortSignal") {
                                return Some(name.to_string());
                            }
                        }
                        BindingPattern::ObjectPattern(obj) => {
                            for prop in &obj.properties {
                                if key_name(&prop.key) == Some("signal")
                                    && let Some(id) = prop.value.get_binding_identifier()
                                {
                                    return Some(id.name.as_str().to_string());
                                }
                            }
                        }
                        _ => {}
                    }
                    if let Some(ann) = &param.type_annotation
                        && self.slice(ann.span).contains("signal")
                        && let Some(id) = param.pattern.get_binding_identifier()
                    {
                        return Some(format!("{}.signal", id.name.as_str()));
                    }
                }
            }
            let _ = aid;
        }
        // Check local `new AbortController()` or `const signal = ...` inside `fn_id`.
        for node in self.nodes() {
            if !fn_span.contains_inclusive(node.span()) {
                continue;
            }
            if let AstKind::VariableDeclarator(d) = node.kind()
                && self.enclosing_function(node.id()) == Some(fn_id)
                && let Some(id) = d.id.get_binding_identifier()
            {
                let name = id.name.as_str();
                if matches!(name, "signal" | "abortSignal") {
                    return Some(name.to_string());
                }
                if let Some(Expression::NewExpression(new_expr)) = d.init.as_ref().map(Expression::get_inner_expression)
                    && callee_name(&new_expr.callee) == Some("AbortController")
                {
                    return Some(format!("{name}.signal"));
                }
            }
        }
        None
    }

    /// Collect component-local identifier names captured by `expr_node` inside `component_id`.
    /// Returns `Some(deps)` if every captured reference can be listed cleanly, or `None` if unsafe.
    fn captured_component_deps(&self, expr_span: AstSpan, component_id: NodeId) -> Option<Vec<String>> {
        let comp_span = self.semantic.nodes().kind(component_id).span();
        let scoping = self.semantic.scoping();
        let mut deps = BTreeSet::new();
        for node in self.nodes() {
            if !expr_span.contains_inclusive(node.span()) {
                continue;
            }
            let AstKind::IdentifierReference(ident) = node.kind() else { continue };
            let Some(ref_id) = ident.reference_id.get() else { continue };
            let Some(sym_id) = scoping.get_reference(ref_id).symbol_id() else { continue };
            let decl_id = scoping.symbol_declaration(sym_id);
            let decl_span = self.semantic.nodes().kind(decl_id).span();
            // Only symbols declared inside `component_id` and outside `expr_span` are component captures.
            if comp_span.contains_inclusive(decl_span) && !expr_span.contains_inclusive(decl_span) {
                deps.insert(ident.name.as_str().to_string());
            }
        }
        Some(deps.into_iter().collect())
    }

    /// Insert `cleanup_stmt` (without trailing newline) into an effect callback's cleanup return,
    /// either merging into an existing `return () => ...` or appending a new `return () => { ... }`.
    fn effect_cleanup_edit(&self, effect_fn_id: NodeId, cleanup_stmt: &str) -> Option<RawEdit> {
        let fn_kind = self.semantic.nodes().kind(effect_fn_id);
        let body_span = match fn_kind {
            AstKind::ArrowFunctionExpression(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => b.span,
                _ => return None,
            },
            AstKind::Function(f) => f.body.as_ref()?.span,
            _ => return None,
        };
        let fn_indent = line_indent(self.text(), body_span.start as usize);
        let inner_indent = format!("{fn_indent}  ");
        // Look for an existing top-level `return () => ...` inside this effect body.
        for node in self.nodes() {
            if !body_span.contains_inclusive(node.span()) {
                continue;
            }
            let AstKind::ReturnStatement(ret) = node.kind() else { continue };
            if self.enclosing_function(node.id()) != Some(effect_fn_id) {
                continue;
            }
            let Some(arg) = &ret.argument else { continue };
            match arg.get_inner_expression() {
                Expression::ArrowFunctionExpression(cb) => match &cb.body {
                    ArrowFunctionBody::FunctionBody(b) => {
                        let cb_indent = line_indent(self.text(), ret.span.start as usize);
                        let pos = b.span.end.saturating_sub(1);
                        let insertion = format!("{cb_indent}  {cleanup_stmt}{}{cb_indent}", self.nl);
                        return Some((pos, pos, insertion));
                    }
                    _ => {
                        let expr_span = cb.body.span();
                        let expr_txt = self.slice(expr_span);
                        let cb_indent = line_indent(self.text(), ret.span.start as usize);
                        let replacement =
                            format!("{{{}{cb_indent}  {expr_txt};{}{cb_indent}  {cleanup_stmt}{}{cb_indent}}}", self.nl, self.nl, self.nl);
                        return Some((expr_span.start, expr_span.end, replacement));
                    }
                },
                Expression::FunctionExpression(cb) => {
                    if let Some(b) = &cb.body {
                        let cb_indent = line_indent(self.text(), ret.span.start as usize);
                        let pos = b.span.end.saturating_sub(1);
                        let insertion = format!("{cb_indent}  {cleanup_stmt}{}{cb_indent}", self.nl);
                        return Some((pos, pos, insertion));
                    }
                }
                _ => {}
            }
        }
        // No existing cleanup return: insert right before the closing `}` of the effect body.
        let close_pos = body_span.end.saturating_sub(1);
        let prefix = if self.text()[..close_pos as usize].ends_with('\n') { "" } else { self.nl };
        let snippet = format!(
            "{prefix}{inner_indent}return () => {{{}{inner_indent}  {cleanup_stmt}{}{inner_indent}}};{}{fn_indent}",
            self.nl, self.nl, self.nl
        );
        Some((close_pos, close_pos, snippet))
    }

    /// Append or replace a statement inside a `{ ... }` block right before its closing `}`.
    fn insert_before_block_close(&self, block_span: AstSpan, stmt: &str) -> RawEdit {
        let close_pos = block_span.end.saturating_sub(1);
        let brace_indent = line_indent(self.text(), close_pos as usize);
        let stmt_indent = format!("{brace_indent}  ");
        let before = &self.text()[..close_pos as usize];
        let trimmed = before.trim_end_matches([' ', '\t']);
        if trimmed.ends_with('{') && !before.ends_with('\n') {
            // Single-line block `{ ... }` -> keep single-line or clean multi-line
            let insertion = format!(" {stmt} ");
            (close_pos, close_pos, insertion)
        } else if before.ends_with('\n') {
            (close_pos, close_pos, format!("{stmt_indent}{stmt}{}{brace_indent}", self.nl))
        } else {
            (close_pos, close_pos, format!("{}{stmt_indent}{stmt}{}{brace_indent}", self.nl, self.nl))
        }
    }

    /// Return indentation of the statement at `stmt_span`.
    fn stmt_indent(&self, stmt_span: AstSpan) -> &'a str {
        line_indent(self.text(), stmt_span.start as usize)
    }

    /// Insert a statement line right before `stmt_span`.
    fn insert_before_stmt(&self, stmt_span: AstSpan, code: &str) -> RawEdit {
        let ls = line_start(self.text(), stmt_span.start as usize) as u32;
        let indent = self.stmt_indent(stmt_span);
        (ls, ls, format!("{indent}{code}{}", self.nl))
    }

    /// Insert a statement line right after `stmt_span`.
    fn insert_after_stmt(&self, stmt_span: AstSpan, code: &str) -> RawEdit {
        let indent = self.stmt_indent(stmt_span);
        let end = stmt_span.end as usize;
        let rest = &self.text()[end..];
        let semi_offset = if rest.starts_with(';') { 1 } else { 0 };
        let pos = (end + semi_offset) as u32;
        (pos, pos, format!("{}{indent}{code}", self.nl))
    }

    fn fresh(&self, base: &str) -> String {
        fresh_ident(&BTreeSet::new(), self.text(), base)
    }

    // =========================================================================
    // Part A — S9:RepairSafety (41 rules + N11)
    // =========================================================================

    /// 1. `null-deref-on-feasible-path` (P1 Tournament)
    fn fix_null_deref(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Locate deref expression (`x.prop`, `x[k]`, or `x(...)`) at target span.
        let deref_node = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_) | AstKind::CallExpression(_))
        });
        let Some(deref_node) = deref_node else { return };
        let (base_expr, dot_or_bracket, is_assign_target) = match deref_node.kind() {
            AstKind::StaticMemberExpression(m) => {
                let assign =
                    matches!(self.parent(deref_node.id()).1, AstKind::AssignmentExpression(a) if a.left.span().contains_inclusive(m.span));
                (&m.object, Some((m.object.span().end, m.property.span.start, "?.")), assign)
            }
            AstKind::ComputedMemberExpression(m) => {
                let assign =
                    matches!(self.parent(deref_node.id()).1, AstKind::AssignmentExpression(a) if a.left.span().contains_inclusive(m.span));
                (&m.object, Some((m.object.span().end, m.expression.span().start, "?.[")), assign)
            }
            AstKind::CallExpression(c) => (&c.callee, None, false),
            _ => return,
        };
        let base_text = self.slice(base_expr.span()).trim();
        if base_text.is_empty() || base_text.contains('\n') {
            return;
        }
        let fn_id = self.enclosing_function(deref_node.id());
        let Some((_, stmt_span)) = self.enclosing_statement(deref_node.id()) else { return };

        // Check if an existing dominating `if (!x)` / `if (x == null)` guard precedes the deref without exiting.
        let dominant_guard = self.find_null_guard_before(target, base_text, stmt_span, fn_id);

        let return_stmt = if target.function.returns_void { "return;" } else { "return undefined;" };
        let throw_stmt = format!("throw new Error('Expected `{base_text}` to be defined');");

        if let Some((guard_if, guard_body_span)) = dominant_guard {
            let prefer_return = matches!(target.function.error_style, SafetyErrorStyle::ReturnsNullable)
                || target.function.returns_void
                || target.function.returns_nullable;
            let ordered_exits: [(&'static str, &str, String); 2] = if prefer_return {
                [
                    (
                        "null-guard-return",
                        return_stmt,
                        format!("return inside null guard for `{base_text}` before {}:{}", self.cx.path, target.line),
                    ),
                    (
                        "null-guard-throw",
                        throw_stmt.as_str(),
                        format!("throw inside null guard for `{base_text}` before {}:{}", self.cx.path, target.line),
                    ),
                ]
            } else {
                [
                    (
                        "null-guard-throw",
                        throw_stmt.as_str(),
                        format!("throw inside null guard for `{base_text}` before {}:{}", self.cx.path, target.line),
                    ),
                    (
                        "null-guard-return",
                        return_stmt,
                        format!("return inside null guard for `{base_text}` before {}:{}", self.cx.path, target.line),
                    ),
                ]
            };
            for (strategy, exit_code, step) in ordered_exits {
                let edit = match guard_body_span {
                    Some(bspan) => self.insert_before_block_close(bspan, exit_code),
                    None => {
                        let cons_txt = self.slice(guard_if.consequent.span());
                        let indent = self.stmt_indent(guard_if.span);
                        let wrapped = format!("{{{}{indent}  {cons_txt}{}{indent}  {exit_code}{}{indent}}}", self.nl, self.nl, self.nl);
                        (guard_if.consequent.span().start, guard_if.consequent.span().end, wrapped)
                    }
                };
                self.push_candidate(out, strategy, step, vec![edit], false);
            }
        }

        // Ranked early-guard variants before the deref statement.
        if let Some((ref assert_name, ref assert_spec)) = self.module.assert_helper {
            let mut edits = vec![self.insert_before_stmt(stmt_span, &format!("{assert_name}({base_text} != null);"))];
            if let Some(imp) = self.ensure_named_import(assert_spec, assert_name) {
                edits.push(imp);
            }
            self.push_candidate(
                out,
                "null-guard-assert",
                format!("assert `{base_text} != null` before {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }

        let early_throw = self.insert_before_stmt(stmt_span, &format!("if ({base_text} == null) {throw_stmt}"));
        let early_return = self.insert_before_stmt(stmt_span, &format!("if ({base_text} == null) {return_stmt}"));
        let early_order = if matches!(target.function.error_style, SafetyErrorStyle::ReturnsNullable)
            || target.function.returns_void
            || target.function.returns_nullable
        {
            [
                (
                    "null-early-return",
                    early_return,
                    format!("guard `{base_text} == null` with early return at {}:{}", self.cx.path, target.line),
                ),
                ("null-early-throw", early_throw, format!("guard `{base_text} == null` with throw at {}:{}", self.cx.path, target.line)),
            ]
        } else {
            [
                ("null-early-throw", early_throw, format!("guard `{base_text} == null` with throw at {}:{}", self.cx.path, target.line)),
                (
                    "null-early-return",
                    early_return,
                    format!("guard `{base_text} == null` with early return at {}:{}", self.cx.path, target.line),
                ),
            ]
        };
        for (strategy, edit, step) in early_order {
            self.push_candidate(out, strategy, step, vec![edit], false);
        }

        // Optional chaining variant when not an assignment target.
        if !is_assign_target && let Some((gap_start, gap_end, replacement)) = dot_or_bracket {
            let between = &self.text()[gap_start as usize..gap_end as usize];
            if !between.contains("?.") {
                self.push_candidate(
                    out,
                    "null-optional-chain",
                    format!("use optional chaining on `{base_text}` at {}:{}", self.cx.path, target.line),
                    vec![(gap_start, gap_end, replacement.to_string())],
                    false,
                );
            }
        }
    }

    fn find_null_guard_before(
        &self,
        target: &SafetyTarget<'_>,
        base_text: &str,
        deref_stmt_span: AstSpan,
        fn_id: Option<NodeId>,
    ) -> Option<(&'s oxc_ast::ast::IfStatement<'s>, Option<AstSpan>)> {
        // First check flow trace hints for the exact guard span.
        for &(hs, he, note) in &target.hints {
            if (note.contains("tested") || note.contains("absent") || note.contains("null"))
                && let Some(node) = self.find_innermost(hs, he, |k| matches!(k, AstKind::IfStatement(_)))
                && let AstKind::IfStatement(if_stmt) = node.kind()
                && if_stmt.span.end <= deref_stmt_span.start
                && if_stmt.alternate.is_none()
                && self.enclosing_function(node.id()) == fn_id
                && !stmt_exits(&if_stmt.consequent)
            {
                let bspan = match &if_stmt.consequent {
                    Statement::BlockStatement(b) => Some(b.span),
                    _ => None,
                };
                return Some((if_stmt, bspan));
            }
        }
        // Fallback: scan preceding `if` statements in same function checking `base_text == null` / `!base_text`.
        let mut best: Option<(&'s oxc_ast::ast::IfStatement<'s>, Option<AstSpan>)> = None;
        for node in self.nodes() {
            let AstKind::IfStatement(if_stmt) = node.kind() else { continue };
            if if_stmt.span.end > deref_stmt_span.start || if_stmt.alternate.is_some() {
                continue;
            }
            if self.enclosing_function(node.id()) != fn_id || stmt_exits(&if_stmt.consequent) {
                continue;
            }
            if self.tests_nullish_for(&if_stmt.test, base_text) {
                let bspan = match &if_stmt.consequent {
                    Statement::BlockStatement(b) => Some(b.span),
                    _ => None,
                };
                best = Some((if_stmt, bspan));
            }
        }
        best
    }

    fn tests_nullish_for(&self, test: &Expression<'s>, base_text: &str) -> bool {
        match test.get_inner_expression() {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => self.slice(u.argument.span()).trim() == base_text,
            Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Equality | BinaryOperator::StrictEquality) => {
                let l = self.slice(b.left.span()).trim();
                let r = self.slice(b.right.span()).trim();
                (l == base_text && matches!(r, "null" | "undefined")) || (r == base_text && matches!(l, "null" | "undefined"))
            }
            Expression::LogicalExpression(l) if l.operator == oxc_syntax::operator::LogicalOperator::Or => {
                self.tests_nullish_for(&l.left, base_text) || self.tests_nullish_for(&l.right, base_text)
            }
            _ => false,
        }
    }

    /// 2. `swallowed-error` (P3 Tournament)
    fn fix_swallowed_error(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Case A: `.catch(() => {})` or `.then(ok, () => {})`
        if let Some(node) = self.find_exact(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_)))
            && let AstKind::CallExpression(call) = node.kind()
            && let Expression::StaticMemberExpression(callee) = &call.callee
        {
            let handler = match (callee.property.name.as_str(), call.arguments.as_slice()) {
                ("catch", [h]) | ("then", [_, h]) => h.as_expression(),
                _ => None,
            };
            if let Some(handler) = handler {
                let err_name = self.fresh("err");
                let param = if self.is_ts() { format!("({err_name}: unknown)") } else { format!("({err_name})") };
                self.push_candidate(
                    out,
                    "log-promise-rejection",
                    format!("log rejected error in `.{}` at {}:{}", callee.property.name, self.cx.path, target.line),
                    vec![(handler.span().start, handler.span().end, format!("{param} => {{ console.error({err_name}); }}"))],
                    false,
                );
                return;
            }
        }

        // Case B: `CatchClause`
        let Some(catch_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CatchClause(_))) else {
            return;
        };
        let AstKind::CatchClause(clause) = catch_node.kind() else { return };

        // Check enclosing `TryStatement` for oversized try narrowing (10+ statements, 1 throwing call).
        if let AstKind::TryStatement(try_stmt) = self.parent(catch_node.id()).1
            && try_stmt.block.body.len() >= 10
            && try_stmt.finalizer.is_none()
        {
            let throwing_indices: Vec<usize> = try_stmt
                .block
                .body
                .iter()
                .enumerate()
                .filter(|(_, stmt)| {
                    let s = stmt.span();
                    target.function.throwing_call_spans.iter().any(|&(cs, ce)| s.start <= cs && ce <= s.end)
                })
                .map(|(i, _)| i)
                .collect();
            if throwing_indices.len() == 1 {
                let idx = throwing_indices[0];
                let throwing_stmt = &try_stmt.block.body[idx];
                // Only narrow if non-throwing statements before/after don't declare vars used across boundary.
                let safe_before = try_stmt.block.body[..idx].iter().all(|s| !matches!(s, Statement::VariableDeclaration(_)));
                let safe_throw = !matches!(throwing_stmt, Statement::VariableDeclaration(_));
                if safe_before && safe_throw {
                    let indent = self.stmt_indent(try_stmt.span);
                    let mut replacement = String::new();
                    for stmt in &try_stmt.block.body[..idx] {
                        replacement.push_str(self.slice(stmt.span()));
                        replacement.push_str(self.nl);
                        replacement.push_str(indent);
                    }
                    replacement.push_str(&format!(
                        "try {{{}{indent}  {}{}{indent}}} {}",
                        self.nl,
                        self.slice(throwing_stmt.span()),
                        self.nl,
                        self.slice(clause.span)
                    ));
                    for stmt in &try_stmt.block.body[idx + 1..] {
                        replacement.push_str(self.nl);
                        replacement.push_str(indent);
                        replacement.push_str(self.slice(stmt.span()));
                    }
                    self.push_candidate(
                        out,
                        "narrow-oversized-try",
                        format!("narrow oversized `try` around the throwing statement at {}:{}", self.cx.path, target.line),
                        vec![(try_stmt.span.start, try_stmt.span.end, replacement)],
                        false,
                    );
                }
            }
        }

        // Determine catch parameter binding; synthesize `(err)` when `catch { ... }` has none.
        let (err_name, param_edit) = match &clause.param {
            Some(p) => match p.pattern.get_binding_identifier() {
                Some(id) => (id.name.as_str().to_string(), None),
                None => return,
            },
            None => {
                let name = self.fresh("err");
                // Insert ` (err)` right after `catch` keyword before `{`.
                let catch_kw_end = clause.span.start + 5;
                (name.clone(), Some((catch_kw_end, clause.body.span.start, format!(" ({name}) "))))
            }
        };

        let log_stmt = format!("console.error({err_name});");
        let wrap_throw_stmt = format!("throw new Error('Unhandled error in catch block', {{ cause: {err_name} }});");

        let build_edits = |stmt_code: &str, at_start: bool| -> Vec<RawEdit> {
            let mut edits = Vec::new();
            if let Some(ref pe) = param_edit {
                edits.push(pe.clone());
            }
            if clause.body.body.is_empty() {
                let indent = self.stmt_indent(clause.span);
                edits.push((
                    clause.body.span.start,
                    clause.body.span.end,
                    format!("{{{}{indent}  {stmt_code}{}{indent}}}", self.nl, self.nl),
                ));
            } else if at_start {
                let first = clause.body.body[0].span();
                let open_brace_end = clause.body.span.start + 1;
                let between = self.cx.text.get(open_brace_end as usize..first.start as usize).unwrap_or("");
                if between.contains('\n') {
                    edits.push(self.insert_before_stmt(first, stmt_code));
                } else {
                    edits.push((open_brace_end, open_brace_end, format!(" {stmt_code}")));
                }
            } else {
                edits.push(self.insert_before_block_close(clause.body.span, stmt_code));
            }
            edits
        };

        // Rank tournament variants by `FunctionIntent.error_style`.
        let log_first = matches!(target.function.error_style, SafetyErrorStyle::Logs) || !clause.body.body.is_empty();
        if log_first {
            self.push_candidate(
                out,
                "log-caught-error",
                format!("log caught error `{err_name}` at {}:{}", self.cx.path, target.line),
                build_edits(&log_stmt, !clause.body.body.is_empty()),
                false,
            );
            self.push_candidate(
                out,
                "rethrow-with-cause",
                format!("rethrow caught error `{err_name}` with cause at {}:{}", self.cx.path, target.line),
                build_edits(&wrap_throw_stmt, false),
                false,
            );
        } else {
            self.push_candidate(
                out,
                "rethrow-with-cause",
                format!("rethrow caught error `{err_name}` with cause at {}:{}", self.cx.path, target.line),
                build_edits(&wrap_throw_stmt, false),
                false,
            );
            self.push_candidate(
                out,
                "log-caught-error",
                format!("log caught error `{err_name}` at {}:{}", self.cx.path, target.line),
                build_edits(&log_stmt, false),
                false,
            );
        }
    }

    /// 3. `unchecked-fetch-status` (P2)
    fn fix_unchecked_fetch_status(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Case A: `const res = await fetch(...)` statement -> insert `if (!res.ok) throw ...` right after.
        let fetch_node =
            self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::AwaitExpression(_) | AstKind::CallExpression(_)));
        let Some(fetch_node) = fetch_node else { return };

        // Walk ancestors to see if directly assigned to a VariableDeclarator.
        let decl_info = self.ancestors(fetch_node.id()).take(3).find_map(|(aid, kind)| match kind {
            AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| (aid, id.name.as_str().to_string())),
            _ => None,
        });
        if let Some((decl_id, res_name)) = decl_info
            && let Some((_, stmt_span)) = self.enclosing_statement(decl_id)
        {
            let guard = format!(
                "if (!{res_name}.ok) {{ await {res_name}.body?.cancel().catch(() => undefined); throw new Error(`HTTP ${{{res_name}.status}} ${{{res_name}.statusText}}`); }}"
            );
            self.push_candidate(
                out,
                "check-fetch-res-ok",
                format!("check `{res_name}.ok` before reading response body at {}:{}", self.cx.path, target.line),
                vec![self.insert_after_stmt(stmt_span, &guard)],
                false,
            );
            return;
        }

        // Case B: inline `(await fetch(url)).json()` -> extract `const response = await fetch(url); if (!response.ok) throw ...;`
        let await_fetch = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::AwaitExpression(a) if matches!(a.argument.get_inner_expression(), Expression::CallExpression(c) if callee_name(&c.callee) == Some("fetch")))
        });
        if let Some(af) = await_fetch
            && let Some((_, stmt_span)) = self.enclosing_statement(af.id())
        {
            // Expand past surrounding parens `(await fetch(...))` if present.
            let mut replace_span = af.span();
            if let AstKind::ParenthesizedExpression(p) = self.semantic.nodes().parent_kind(af.id()) {
                replace_span = p.span;
            }
            let res_name = self.fresh("response");
            let fetch_txt = self.slice(af.span());
            let preamble = format!(
                "const {res_name} = {fetch_txt};{}{indent}if (!{res_name}.ok) {{ await {res_name}.body?.cancel().catch(() => undefined); throw new Error(`HTTP ${{{res_name}.status}} ${{{res_name}.statusText}}`); }}",
                self.nl,
                indent = self.stmt_indent(stmt_span),
            );
            let edits = vec![self.insert_before_stmt(stmt_span, &preamble), (replace_span.start, replace_span.end, res_name)];
            self.push_candidate(
                out,
                "extract-and-check-fetch-status",
                format!("bind `fetch` response and check `.ok` at {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }
    }

    /// 4. `exhaustive-union` (P2)
    fn fix_exhaustive_union(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(sw_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::SwitchStatement(_))) else {
            return;
        };
        let AstKind::SwitchStatement(sw) = sw_node.kind() else { return };
        if sw.cases.iter().any(|c| c.test.is_none()) {
            return;
        }
        let disc = self.slice(sw.discriminant.span()).trim();
        let sw_indent = self.stmt_indent(sw.span);
        let case_indent =
            sw.cases.first().map_or_else(|| format!("{sw_indent}  "), |c| line_indent(self.text(), c.span.start as usize).to_string());
        let close_pos = sw.span.end.saturating_sub(1);
        let prev_needs_break = sw.cases.last().is_some_and(|last| {
            let last_stmt = match last.consequent.last() {
                Some(Statement::BlockStatement(b)) => b.body.last(),
                other => other,
            };
            !last.consequent.is_empty()
                && !matches!(
                    last_stmt,
                    Some(
                        Statement::BreakStatement(_)
                            | Statement::ReturnStatement(_)
                            | Statement::ThrowStatement(_)
                            | Statement::ContinueStatement(_)
                    )
                )
        });
        let break_prefix = if prev_needs_break { format!("  {case_indent}break;{}", self.nl) } else { String::new() };

        // Extract missing case literals from message if listed (e.g. `Cases not matched: "line" | "dot"`).
        let missing = parse_missing_switch_cases(target.message);
        if !missing.is_empty() {
            let mut arms = String::new();
            for m in &missing {
                let label = m.trim_matches(['\'', '"']);
                arms.push_str(&format!(
                    "{case_indent}case {m}:{}  {case_indent}throw new Error('Unhandled switch case: {label}');{}",
                    self.nl, self.nl
                ));
            }
            let exh_name = self.fresh("_exhaustive");
            if self.is_ts() {
                arms.push_str(&format!(
                    "{case_indent}default: {{{}  {case_indent}const {exh_name}: never = {disc};{}  {case_indent}throw new Error(`Unhandled switch case: ${{String({exh_name})}}`);{}{case_indent}}}{}",
                    self.nl, self.nl, self.nl, self.nl
                ));
            }
            let prefix = if self.text()[..close_pos as usize].ends_with('\n') { "" } else { self.nl };
            self.push_candidate(
                out,
                "exhaustive-switch-cases",
                format!("handle missing union cases in `switch ({disc})` at {}:{}", self.cx.path, target.line),
                vec![(close_pos, close_pos, format!("{prefix}{break_prefix}{arms}{sw_indent}"))],
                false,
            );
            // Variant without `default` when all missing union members are enumerated as explicit `case` arms.
            let mut cases_only = String::new();
            for m in &missing {
                let label = m.trim_matches(['\'', '"']);
                cases_only.push_str(&format!(
                    "{case_indent}case {m}:{}  {case_indent}throw new Error('Unhandled switch case: {label}');{}",
                    self.nl, self.nl
                ));
            }
            self.push_candidate(
                out,
                "exhaustive-switch-missing-cases",
                format!("add missing `case` arms to `switch ({disc})` at {}:{}", self.cx.path, target.line),
                vec![(close_pos, close_pos, format!("{prefix}{break_prefix}{cases_only}{sw_indent}"))],
                false,
            );
        }

        // Default throw arm clears `switch-exhaustiveness-check` cleanly without redundant `String(...)` conversion.
        let prefix = if self.text()[..close_pos as usize].ends_with('\n') { "" } else { self.nl };
        let default_interp = format!(
            "{prefix}{break_prefix}{case_indent}default:{}  {case_indent}throw new Error(`Unhandled switch case: ${{{disc}}}`);{}{sw_indent}",
            self.nl, self.nl
        );
        self.push_candidate(
            out,
            "exhaustive-switch-default",
            format!("add `default` guard to `switch ({disc})` at {}:{}", self.cx.path, target.line),
            vec![(close_pos, close_pos, default_interp)],
            false,
        );
        let default_plain = format!(
            "{prefix}{break_prefix}{case_indent}default:{}  {case_indent}throw new Error('Unhandled switch case for `{disc}`');{}{sw_indent}",
            self.nl, self.nl
        );
        self.push_candidate(
            out,
            "exhaustive-switch-default-plain",
            format!("add `default` error arm to `switch ({disc})` at {}:{}", self.cx.path, target.line),
            vec![(close_pos, close_pos, default_plain)],
            false,
        );
    }

    /// 5. `dropped-error-cause` (P2)
    fn fix_dropped_error_cause(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(throw_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::ThrowStatement(_))) else {
            return;
        };
        let AstKind::ThrowStatement(throw) = throw_node.kind() else { return };
        let Expression::NewExpression(new_expr) = throw.argument.get_inner_expression() else { return };
        let clause = self.ancestors(throw_node.id()).take_while(|(_, k)| !is_fn_kind(k)).find_map(|(_, k)| match k {
            AstKind::CatchClause(c) => Some(c),
            _ => None,
        });
        let Some(clause) = clause else { return };

        let (err_name, param_edit) = match &clause.param {
            Some(p) => match p.pattern.get_binding_identifier() {
                Some(id) => (id.name.as_str().to_string(), None),
                None => return,
            },
            None => {
                let name = self.fresh("err");
                let catch_kw_end = clause.span.start + 5;
                (name.clone(), Some((catch_kw_end, clause.body.span.start, format!(" ({name}) "))))
            }
        };

        let close_paren = new_expr.span.end.saturating_sub(1);
        let mut cause_edits = Vec::new();
        if let Some(ref pe) = param_edit {
            cause_edits.push(pe.clone());
        }
        match new_expr.arguments.as_slice() {
            [] => {
                cause_edits.push((close_paren, close_paren, format!("'Operation failed', {{ cause: {err_name} }}")));
            }
            [_only] => {
                cause_edits.push((close_paren, close_paren, format!(", {{ cause: {err_name} }}")));
            }
            [_, second] => {
                if let Some(Expression::ObjectExpression(obj)) = second.as_expression().map(Expression::get_inner_expression) {
                    let obj_close = obj.span.end.saturating_sub(1);
                    let sep = if obj.properties.is_empty() { "" } else { ", " };
                    cause_edits.push((obj_close, obj_close, format!("{sep}cause: {err_name}")));
                } else {
                    cause_edits.push((close_paren, close_paren, format!(", {{ cause: {err_name} }}")));
                }
            }
            _ => {}
        }
        if !cause_edits.is_empty() {
            self.push_candidate(
                out,
                "attach-error-cause",
                format!("preserve caught `{err_name}` via `{{ cause: {err_name} }}` at {}:{}", self.cx.path, target.line),
                cause_edits,
                false,
            );
        }

        // Fallback variant for custom Error subclasses whose constructor only accepts 1 string message.
        if let [first] = new_expr.arguments.as_slice()
            && let Some(first_expr) = first.as_expression()
            && matches!(first_expr.get_inner_expression(), Expression::StringLiteral(_) | Expression::TemplateLiteral(_))
        {
            let mut msg_edits = Vec::new();
            if let Some(pe) = param_edit {
                msg_edits.push(pe);
            }
            let arg_txt = self.slice(first_expr.span());
            msg_edits.push((
                first_expr.span().start,
                first_expr.span().end,
                format!("`${{{arg_txt}}}: ${{{err_name} instanceof Error ? {err_name}.message : String({err_name})}}`"),
            ));
            self.push_candidate(
                out,
                "include-cause-in-error-message",
                format!("include caught `{err_name}` in custom error message at {}:{}", self.cx.path, target.line),
                msg_edits,
                false,
            );
        }
    }

    /// 6. `unreasoned-disable` (P2)
    fn fix_unreasoned_disable(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let start = target.start as usize;
        let end = target.end as usize;
        if end > self.text().len() || start >= end {
            return;
        }
        let ls = line_start(self.text(), start);
        let prefix_blank = self.text()[ls..start].bytes().all(|b| b == b' ' || b == b'\t');
        let mut del_end = end;
        while del_end < self.text().len() && matches!(self.text().as_bytes()[del_end], b' ' | b'\t') {
            del_end += 1;
        }
        let (del_start, del_end) =
            if prefix_blank && del_end < self.text().len() && matches!(self.text().as_bytes()[del_end], b'\r' | b'\n') {
                if self.text().as_bytes()[del_end] == b'\r' {
                    del_end += 1;
                }
                if del_end < self.text().len() && self.text().as_bytes()[del_end] == b'\n' {
                    del_end += 1;
                }
                (ls, del_end)
            } else if prefix_blank && del_end == self.text().len() {
                (ls, del_end)
            } else {
                let mut s = start;
                while s > ls && matches!(self.text().as_bytes()[s - 1], b' ' | b'\t') {
                    s -= 1;
                }
                (s, end)
            };
        self.push_candidate(
            out,
            "remove-unreasoned-disable",
            format!("remove unreasoned lint-disable comment at {}:{}", self.cx.path, target.line),
            vec![(del_start as u32, del_end as u32, String::new())],
            false,
        );
    }

    /// 7. `mixed-plus-operands` (P1 Tournament)
    ///
    /// Never emit `Number(l) + Number(r)` when either operand can be a string, function, object,
    /// symbol, nested `+` chain, or when the expression is a cache/map key — coercing strings or
    /// functions via `Number(...)` produces `NaN`, which `Map` SameValueZero collapses into a
    /// single colliding key.
    fn fix_mixed_plus_operands(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        if let Some(node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::BinaryExpression(b) if b.operator == BinaryOperator::Addition),
        ) && let AstKind::BinaryExpression(bin) = node.kind()
        {
            let l = self.slice(bin.left.span()).trim();
            let r = self.slice(bin.right.span()).trim();
            self.push_candidate(
                out,
                "mixed-plus-template",
                format!("use explicit template literal for `+` at {}:{}", self.cx.path, target.line),
                vec![(bin.span.start, bin.span.end, format!("`${{String({l})}}${{String({r})}}`"))],
                false,
            );
            if self.mixed_plus_allows_number_coercion(node.id(), &bin.left, Some(&bin.right), target.message) {
                self.push_candidate(
                    out,
                    "mixed-plus-number",
                    format!("coerce `+` operands with `Number(...)` at {}:{}", self.cx.path, target.line),
                    vec![(bin.span.start, bin.span.end, format!("Number({l}) + Number({r})"))],
                    false,
                );
            }
            return;
        }
        if let Some(node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition),
        ) && let AstKind::AssignmentExpression(a) = node.kind()
        {
            let r = self.slice(a.right.span()).trim();
            self.push_candidate(
                out,
                "mixed-plus-assign-string",
                format!("coerce `+=` operand with `String(...)` at {}:{}", self.cx.path, target.line),
                vec![(a.right.span().start, a.right.span().end, format!("String({r})"))],
                false,
            );
            if self.mixed_plus_allows_number_coercion(node.id(), &a.right, None, target.message) {
                self.push_candidate(
                    out,
                    "mixed-plus-assign-number",
                    format!("coerce `+=` operand with `Number(...)` at {}:{}", self.cx.path, target.line),
                    vec![(a.right.span().start, a.right.span().end, format!("Number({r})"))],
                    false,
                );
            }
        }
    }

    fn mixed_plus_allows_number_coercion(
        &self,
        node_id: NodeId,
        left: &Expression<'_>,
        right: Option<&Expression<'_>>,
        message: &str,
    ) -> bool {
        let lower = message.to_ascii_lowercase();
        // If the type-checker diagnostic mentions any non-numeric type, coercing to `Number(...)`
        // produces `NaN` or silently alters string concatenation semantics.
        for bad in ["string", "function", "object", "symbol", "undefined", "null", "unknown", "any", "never", "void"] {
            if lower.contains(bad) {
                return false;
            }
        }
        if !expr_plausibly_numeric_for_plus(left) || right.is_some_and(|r| !expr_plausibly_numeric_for_plus(r)) {
            return false;
        }
        !self.flows_into_string_or_cache_key(node_id)
    }

    fn flows_into_string_or_cache_key(&self, node_id: NodeId) -> bool {
        for ancestor in self.semantic.nodes().ancestors(node_id).skip(1).take(6) {
            match ancestor.kind() {
                AstKind::VariableDeclarator(d) => {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && ident_suggests_string_or_key(id.name.as_str())
                    {
                        return true;
                    }
                    if let Some(ta) = &d.type_annotation
                        && self.slice(ta.span()).contains("string")
                    {
                        return true;
                    }
                }
                AstKind::AssignmentExpression(a) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                        && ident_suggests_string_or_key(id.name.as_str())
                    {
                        return true;
                    }
                }
                AstKind::CallExpression(c) => {
                    if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                        && matches!(m.property.name.as_str(), "get" | "set" | "has" | "delete")
                    {
                        return true;
                    }
                }
                AstKind::TemplateLiteral(_) => return true,
                _ => {}
            }
        }
        false
    }

    /// 8. `unescaped-template-context` (P1)
    fn fix_unescaped_template_context(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(tpl_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::TemplateLiteral(_))) else {
            return;
        };
        let AstKind::TemplateLiteral(tpl) = tpl_node.kind() else { return };
        let full = self.slice(tpl.span);
        let in_script = full.to_ascii_lowercase().contains("<script");

        let mut edits = Vec::new();
        for expr in &tpl.expressions {
            let es = expr.span();
            let overlaps = target.start <= es.end && es.start <= target.end;
            let whole_tpl = target.start <= tpl.span.start && tpl.span.end <= target.end;
            if !overlaps && !whole_tpl && tpl.expressions.len() > 1 {
                continue;
            }
            let expr_txt = self.slice(es).trim();
            if expr_txt.contains(".replace(") {
                continue;
            }
            let escaped = if in_script {
                if expr_txt.starts_with("JSON.stringify(") {
                    format!("{expr_txt}.replace(/</g, '\\\\u003c')")
                } else {
                    format!("String({expr_txt}).replace(/</g, '\\\\u003c')")
                }
            } else {
                format!(
                    "String({expr_txt}).replace(/[&<>\"']/g, (ch) => ({{ '&': '&amp;', '<': '&lt;', '>': '&gt;', '\"': '&quot;', \"'\": '&#39;' }}[ch] ?? ch))"
                )
            };
            edits.push((es.start, es.end, escaped));
        }
        let step = if in_script {
            format!("escape `<` as `\\u003c` inside `<script>` template at {}:{}", self.cx.path, target.line)
        } else {
            format!("escape HTML special characters in template at {}:{}", self.cx.path, target.line)
        };
        self.push_candidate(out, "escape-template-context", step, edits, false);
    }

    /// 9. `inconsistent-return` (P2)
    fn fix_inconsistent_return(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        if let Some(ret_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::ReturnStatement(_)))
            && let AstKind::ReturnStatement(ret) = ret_node.kind()
            && ret.argument.is_none()
        {
            self.push_candidate(
                out,
                "explicit-return-undefined",
                format!("make bare `return` explicit `return undefined` at {}:{}", self.cx.path, target.line),
                vec![(ret.span.start, ret.span.end, "return undefined;".to_string())],
                false,
            );
            return;
        }
        let Some(fn_node) = self.find_overlapping(target.start, target.end, is_fn_kind) else { return };
        let body_span = match fn_node.kind() {
            AstKind::Function(f) => f.body.as_ref().map(|b| b.span),
            AstKind::ArrowFunctionExpression(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => Some(b.span),
                _ => None,
            },
            _ => None,
        };
        let Some(body_span) = body_span else { return };
        let mut edits = Vec::new();
        for node in self.nodes() {
            if body_span.contains_inclusive(node.span())
                && self.enclosing_function(node.id()) == Some(fn_node.id())
                && let AstKind::ReturnStatement(ret) = node.kind()
                && ret.argument.is_none()
            {
                edits.push((ret.span.start, ret.span.end, "return undefined;".to_string()));
            }
        }
        if edits.is_empty() {
            edits.push(self.insert_before_block_close(body_span, "return undefined;"));
        }
        self.push_candidate(
            out,
            "inconsistent-return-undefined",
            format!("add explicit `return undefined` on fallthrough path at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 10. `prototype-pollution-key` (P2)
    fn fix_prototype_pollution_key(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(assign_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::AssignmentExpression(_))) else {
            return;
        };
        let AstKind::AssignmentExpression(assign) = assign_node.kind() else { return };
        let AssignmentTarget::ComputedMemberExpression(member) = &assign.left else { return };
        let key_txt = self.slice(member.expression.span()).trim();
        let guard = format!("if ({key_txt} === '__proto__' || {key_txt} === 'constructor' || {key_txt} === 'prototype') continue;");

        // Insert guard at top of enclosing `for..in` / `for..of` loop body if present.
        let enclosing_loop = self.ancestors(assign_node.id()).take_while(|(_, k)| !is_fn_kind(k)).find_map(|(_, k)| match k {
            AstKind::ForInStatement(f) => Some(&f.body),
            AstKind::ForOfStatement(f) => Some(&f.body),
            _ => None,
        });
        if let Some(loop_body) = enclosing_loop {
            let edit = match loop_body {
                Statement::BlockStatement(b) => {
                    if let Some(first) = b.body.first() {
                        self.insert_before_stmt(first.span(), &guard)
                    } else {
                        self.insert_before_block_close(b.span, &guard)
                    }
                }
                single => {
                    let indent = self.stmt_indent(single.span());
                    let body_txt = self.slice(single.span());
                    (
                        single.span().start,
                        single.span().end,
                        format!("{{{}{indent}  {guard}{}{indent}  {body_txt}{}{indent}}}", self.nl, self.nl, self.nl),
                    )
                }
            };
            self.push_candidate(
                out,
                "guard-proto-pollution-loop",
                format!("skip `__proto__`/`constructor`/`prototype` key `{key_txt}` at {}:{}", self.cx.path, target.line),
                vec![edit],
                false,
            );
            return;
        }

        // Not inside a loop: guard before the assignment statement with `return;`.
        if let Some((_, stmt_span)) = self.enclosing_statement(assign_node.id()) {
            let ret_guard = format!("if ({key_txt} === '__proto__' || {key_txt} === 'constructor' || {key_txt} === 'prototype') return;");
            self.push_candidate(
                out,
                "guard-proto-pollution-return",
                format!("reject `__proto__`/`constructor`/`prototype` key `{key_txt}` at {}:{}", self.cx.path, target.line),
                vec![self.insert_before_stmt(stmt_span, &ret_guard)],
                false,
            );
        }
    }

    /// 11. `url-authority-injection` (P2)
    fn fix_url_authority_injection(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Match `base + path` or `` `${base}${path}` ``
        let pair = if let Some(bin_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::BinaryExpression(b) if b.operator == BinaryOperator::Addition),
        ) && let AstKind::BinaryExpression(bin) = bin_node.kind()
        {
            Some((bin_node.id(), bin.span, self.slice(bin.left.span()).trim(), self.slice(bin.right.span()).trim()))
        } else if let Some(tpl_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::TemplateLiteral(_)))
            && let AstKind::TemplateLiteral(tpl) = tpl_node.kind()
            && tpl.expressions.len() >= 2
        {
            Some((tpl_node.id(), tpl.span, self.slice(tpl.expressions[0].span()).trim(), self.slice(tpl.expressions[1].span()).trim()))
        } else if let Some(tpl_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::TemplateLiteral(_)))
            && let AstKind::TemplateLiteral(tpl) = tpl_node.kind()
            && tpl.expressions.len() == 1
        {
            let prefix = tpl.quasis[0].value.raw.as_str();
            if prefix.starts_with("http://") || prefix.starts_with("https://") {
                Some((tpl_node.id(), tpl.span, prefix, self.slice(tpl.expressions[0].span()).trim()))
            } else {
                None
            }
        } else {
            None
        };
        let Some((expr_id, expr_span, base_txt, path_txt)) = pair else { return };
        if let Some((_, stmt_span)) = self.enclosing_statement(expr_id) {
            let guard = format!(
                "if (!{path_txt}.startsWith('/') || {path_txt}.startsWith('//') || {path_txt}.includes('@')) throw new Error(`Invalid relative URL path: ${{{path_txt}}}`);"
            );
            self.push_candidate(
                out,
                "guard-url-relative-path",
                format!("validate leading single `/` on `{path_txt}` at {}:{}", self.cx.path, target.line),
                vec![self.insert_before_stmt(stmt_span, &guard)],
                false,
            );
            let base_arg = if base_txt.starts_with("http://") || base_txt.starts_with("https://") {
                format!("'{base_txt}'")
            } else {
                base_txt.to_string()
            };
            self.push_candidate(
                out,
                "resolve-url-with-base",
                format!("resolve `{path_txt}` via `new URL(...)` at {}:{}", self.cx.path, target.line),
                vec![(expr_span.start, expr_span.end, format!("new URL({path_txt}, {base_arg}).toString()"))],
                false,
            );
        }
    }

    /// 12. `array-callback-return` (P1)
    fn fix_array_callback_return(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { return };
        let method = member.property.name.as_str();
        let (cb_id, body_span, first_param) =
            match call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
                Some(Expression::ArrowFunctionExpression(f)) => match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => {
                        let p0 = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str());
                        (f.node_id.get(), b.span, p0)
                    }
                    _ => return,
                },
                Some(Expression::FunctionExpression(f)) => match &f.body {
                    Some(b) => {
                        let p0 = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str());
                        (f.node_id.get(), b.span, p0)
                    }
                    None => return,
                },
                _ => return,
            };
        let fallback = match method {
            "reduce" | "reduceRight" => first_param.unwrap_or("undefined"),
            "flatMap" => "[]",
            "sort" | "toSorted" => "0",
            _ => "false",
        };
        let ret_stmt = format!("return {fallback};");
        let mut edits = Vec::new();
        for node in self.nodes() {
            if body_span.contains_inclusive(node.span())
                && self.enclosing_function(node.id()) == Some(cb_id)
                && let AstKind::ReturnStatement(ret) = node.kind()
                && ret.argument.is_none()
            {
                edits.push((ret.span.start, ret.span.end, ret_stmt.clone()));
            }
        }
        // Check if body can fall off the end.
        let body_stmts = match self.semantic.nodes().kind(cb_id) {
            AstKind::ArrowFunctionExpression(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => Some(&b.statements[..]),
                _ => None,
            },
            AstKind::Function(f) => f.body.as_ref().map(|b| &b.statements[..]),
            _ => None,
        };
        if body_stmts.is_some_and(|stmts| !stmts_always_exit(stmts)) {
            edits.push(self.insert_before_block_close(body_span, &ret_stmt));
        }
        self.push_candidate(
            out,
            "array-callback-return-fallback",
            format!("return `{fallback}` on missing `.{method}` callback path at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 13. `assignment-in-condition` (P1 Tournament)
    fn fix_assignment_in_condition(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::AssignmentExpression(_))) else {
            return;
        };
        let AstKind::AssignmentExpression(assign) = node.kind() else { return };
        if assign.operator != AssignmentOperator::Assign {
            return;
        }
        let left_txt = self.slice(assign.left.span()).trim();
        let right_txt = self.slice(assign.right.span()).trim();
        self.push_candidate(
            out,
            "condition-strict-equality",
            format!("compare `{left_txt} === {right_txt}` instead of assigning in condition at {}:{}", self.cx.path, target.line),
            vec![(assign.span.start, assign.span.end, format!("{left_txt} === {right_txt}"))],
            false,
        );
        self.push_candidate(
            out,
            "condition-explicit-assignment-parens",
            format!("parenthesize intentional assignment `({left_txt} = {right_txt})` at {}:{}", self.cx.path, target.line),
            vec![(assign.span.start, assign.span.end, format!("({left_txt} = {right_txt})"))],
            false,
        );
    }

    /// 14. `broken-comparison-chain-or-range` (P1)
    fn fix_broken_comparison_chain(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::BinaryExpression(_))) else {
            return;
        };
        let AstKind::BinaryExpression(outer) = node.kind() else { return };
        if !is_relational(outer.operator) {
            return;
        }
        let Expression::BinaryExpression(inner) = outer.left.get_inner_expression() else { return };
        if !is_relational(inner.operator) {
            return;
        }
        let a = self.slice(inner.left.span()).trim();
        let b = self.slice(inner.right.span()).trim();
        let c = self.slice(outer.right.span()).trim();
        let op1 = inner.operator.as_str();
        let op2 = outer.operator.as_str();
        self.push_candidate(
            out,
            "split-comparison-chain",
            format!(
                "split chained comparison `{a} {op1} {b} {op2} {c}` into `{a} {op1} {b} && {b} {op2} {c}` at {}:{}",
                self.cx.path, target.line
            ),
            vec![(outer.span.start, outer.span.end, format!("{a} {op1} {b} && {b} {op2} {c}"))],
            false,
        );
    }

    /// 15. `catch-falls-through` (P1 Tournament)
    fn fix_catch_falls_through(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CatchClause(_))) else {
            return;
        };
        let AstKind::CatchClause(clause) = node.kind() else { return };
        let (err_name, param_edit) = match &clause.param {
            Some(p) => match p.pattern.get_binding_identifier() {
                Some(id) => (id.name.as_str().to_string(), None),
                None => return,
            },
            None => {
                let name = self.fresh("err");
                let kw_end = clause.span.start + 5;
                (name.clone(), Some((kw_end, clause.body.span.start, format!(" ({name}) "))))
            }
        };
        let mut throw_edits = Vec::new();
        if let Some(ref pe) = param_edit {
            throw_edits.push(pe.clone());
        }
        throw_edits.push(self.insert_before_block_close(clause.body.span, &format!("throw {err_name};")));
        self.push_candidate(
            out,
            "catch-rethrow-exit",
            format!("rethrow `{err_name}` in `catch` so uninitialized binding is not read at {}:{}", self.cx.path, target.line),
            throw_edits,
            false,
        );

        let ret = if target.function.returns_void { "return;" } else { "return undefined;" };
        self.push_candidate(
            out,
            "catch-return-exit",
            format!("exit `catch` with `{ret}` so uninitialized binding is not read at {}:{}", self.cx.path, target.line),
            vec![self.insert_before_block_close(clause.body.span, ret)],
            false,
        );
    }

    /// 16. `command-injection` (P1)
    fn fix_command_injection(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = node.kind() else { return };
        let Some(fn_name) = callee_name(&call.callee) else { return };

        // Case A: `spawn`/`spawnSync`/`execFile`/`execFileSync` with `{ shell: true }` -> set `shell: false`.
        if matches!(fn_name, "spawn" | "spawnSync" | "execFile" | "execFileSync") {
            for arg in &call.arguments {
                let Some(Expression::ObjectExpression(obj)) = arg.as_expression().map(Expression::get_inner_expression) else {
                    continue;
                };
                for prop in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop
                        && key_name(&p.key) == Some("shell")
                        && matches!(p.value.get_inner_expression(), Expression::BooleanLiteral(b) if b.value)
                    {
                        self.push_candidate(
                            out,
                            "disable-shell-option",
                            format!("disable `shell: true` in `{fn_name}` at {}:{}", self.cx.path, target.line),
                            vec![(p.value.span().start, p.value.span().end, "false".to_string())],
                            false,
                        );
                        return;
                    }
                }
            }
        }

        // Case B: `exec(\`cmd sub ${arg}\`)` / `execSync('cmd ' + arg)` -> `execFile('cmd', ['sub', arg])` / `execFileSync(...)`.
        if !matches!(fn_name, "exec" | "execSync") {
            return;
        }
        let replacement_fn = if fn_name == "execSync" { "execFileSync" } else { "execFile" };
        let Some(first_arg) = call.arguments.first().and_then(Argument::as_expression) else { return };
        let Some((program_bin, arg_items)) = self.split_shell_command(first_arg) else { return };

        let new_callee = match call.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => format!("{}.{replacement_fn}", self.slice(m.object.span())),
            Expression::Identifier(_) => replacement_fn.to_string(),
            _ => return,
        };
        let rest_args: Vec<&str> = call.arguments[1..].iter().map(|a| self.slice(a.span())).collect();
        let rest_suffix = if rest_args.is_empty() { String::new() } else { format!(", {}", rest_args.join(", ")) };
        let new_call = format!("{new_callee}('{program_bin}', [{}]{rest_suffix})", arg_items.join(", "));
        let mut edits = vec![(call.span.start, call.span.end, new_call)];
        if matches!(call.callee.get_inner_expression(), Expression::Identifier(_))
            && let Some(cp_src) = self.find_child_process_import_source()
            && let Some(imp) = self.ensure_named_import(cp_src, replacement_fn)
        {
            edits.push(imp);
        }
        self.push_candidate(
            out,
            "exec-to-execfile",
            format!("replace `{fn_name}` shell string with `{replacement_fn}` argument array at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    fn find_child_process_import_source(&self) -> Option<&'s str> {
        for node in self.nodes() {
            if let AstKind::ImportDeclaration(decl) = node.kind()
                && let Some(src) = decl.source.value.as_str()
                && matches!(src, "node:child_process" | "child_process")
            {
                return Some(src);
            }
        }
        None
    }

    fn split_shell_command(&self, expr: &Expression<'s>) -> Option<(String, Vec<String>)> {
        let mut tokens: Vec<String> = Vec::new();
        let mut bin: Option<String> = None;
        match expr.get_inner_expression() {
            Expression::TemplateLiteral(tpl) => {
                for (i, q) in tpl.quasis.iter().enumerate() {
                    let raw = q.value.raw.as_str();
                    if !push_static_shell_words(raw, &mut bin, &mut tokens) {
                        return None;
                    }
                    if let Some(e) = tpl.expressions.get(i) {
                        bin.as_ref()?;
                        tokens.push(format!("String({})", self.slice(e.span()).trim()));
                    }
                }
            }
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                let mut parts = Vec::new();
                collect_add_parts(expr, &mut parts);
                for part in parts {
                    match part.get_inner_expression() {
                        Expression::StringLiteral(s) => {
                            let val = s.value.as_str()?;
                            if !push_static_shell_words(val, &mut bin, &mut tokens) {
                                return None;
                            }
                        }
                        other => {
                            bin.as_ref()?;
                            tokens.push(format!("String({})", self.slice(other.span()).trim()));
                        }
                    }
                }
            }
            _ => return None,
        }
        let bin = bin?;
        if tokens.is_empty() {
            return None;
        }
        Some((bin, tokens))
    }

    /// 17. `loop-mutation-index-skip` (P1)
    fn fix_loop_mutation_index_skip(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let for_node = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::ForStatement(_))).or_else(|| {
            self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))).and_then(|c| {
                self.ancestors(c.id())
                    .find(|(_, k)| matches!(k, AstKind::ForStatement(_)))
                    .map(|(id, _)| self.semantic.nodes().get_node(id))
            })
        });
        let Some(for_node) = for_node else { return };
        let AstKind::ForStatement(f) = for_node.kind() else { return };
        let (Some(init), Some(test), Some(update)) = (&f.init, &f.test, &f.update) else { return };
        let ForStatementInit::VariableDeclaration(decl) = init else { return };
        let [var] = decl.declarations.as_slice() else { return };
        let Some(idx_id) = var.id.get_binding_identifier() else { return };
        let idx = idx_id.name.as_str();
        if !matches!(var.init.as_ref().map(Expression::get_inner_expression), Some(Expression::NumericLiteral(n)) if n.value == 0.0) {
            return;
        }
        let Expression::BinaryExpression(cmp) = test.get_inner_expression() else { return };
        if cmp.operator != BinaryOperator::LessThan || self.slice(cmp.left.span()).trim() != idx {
            return;
        }
        let bound_txt = self.slice(cmp.right.span()).trim();
        if !bound_txt.ends_with(".length") {
            return;
        }
        let upd_txt = self.slice(update.span()).trim();
        if !matches!(upd_txt, s if s == format!("{idx}++") || s == format!("++{idx}") || s == format!("{idx} += 1")) {
            return;
        }
        let header_replacement = format!("let {idx} = {bound_txt} - 1; {idx} >= 0; {idx}--");
        self.push_candidate(
            out,
            "reverse-splice-loop",
            format!("iterate backwards when mutating array inside `for` loop at {}:{}", self.cx.path, target.line),
            vec![(init.span().start, update.span().end, header_replacement)],
            false,
        );
    }

    /// 18. `missing-getter-return` (P1)
    fn fix_missing_getter_return(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let getter_body = self
            .find_overlapping(target.start, target.end, |k| {
                matches!(k, AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Get) || matches!(k, AstKind::Function(_))
            })
            .and_then(|n| match n.kind() {
                AstKind::MethodDefinition(m) => m.value.body.as_ref().map(|b| (m.value.node_id.get(), b.span)),
                AstKind::Function(f) => f.body.as_ref().map(|b| (n.id(), b.span)),
                _ => None,
            });
        let Some((fn_id, body_span)) = getter_body else { return };
        let mut edits = Vec::new();
        for node in self.nodes() {
            if body_span.contains_inclusive(node.span())
                && self.enclosing_function(node.id()) == Some(fn_id)
                && let AstKind::ReturnStatement(ret) = node.kind()
                && ret.argument.is_none()
            {
                edits.push((ret.span.start, ret.span.end, "return undefined;".to_string()));
            }
        }
        edits.push(self.insert_before_block_close(body_span, "return undefined;"));
        self.push_candidate(
            out,
            "getter-return-undefined",
            format!("add explicit `return undefined` to getter at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 19. `string-case-or-char-mismatch` (P1)
    fn fix_string_case_mismatch(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::BinaryExpression(_))) else {
            return;
        };
        let AstKind::BinaryExpression(bin) = node.kind() else { return };
        let (call_expr, lit_expr) = match (bin.left.get_inner_expression(), bin.right.get_inner_expression()) {
            (Expression::CallExpression(c), Expression::StringLiteral(s)) => (c, s),
            (Expression::StringLiteral(s), Expression::CallExpression(c)) => (c, s),
            _ => return,
        };
        let Some(method) = callee_name(&call_expr.callee) else { return };
        let Some(val) = lit_expr.value.as_str() else { return };
        let quote = self.slice(lit_expr.span).chars().next().unwrap_or('\'');
        let fixed = match method {
            "toLowerCase" | "toLocaleLowerCase" => val.to_lowercase(),
            "toUpperCase" | "toLocaleUpperCase" => val.to_uppercase(),
            _ => return,
        };
        if fixed == val {
            return;
        }
        self.push_candidate(
            out,
            "fix-string-case-literal",
            format!("match string literal case to `.{method}()` at {}:{}", self.cx.path, target.line),
            vec![(lit_expr.span.start, lit_expr.span.end, format!("{quote}{fixed}{quote}"))],
            false,
        );
    }

    /// 20. `unassigned-variable-read` (P1)
    fn fix_unassigned_variable_read(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Locate declaration via trace hint ("declared without a value") or by resolving read identifier.
        let decl_node = target
            .hints
            .iter()
            .find(|(_, _, note)| note.contains("declared"))
            .and_then(|&(s, e, _)| self.find_overlapping(s, e, |k| matches!(k, AstKind::VariableDeclarator(_))))
            .or_else(|| {
                let id_node = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::IdentifierReference(_)))?;
                let AstKind::IdentifierReference(ident) = id_node.kind() else { return None };
                let sym = self.semantic.scoping().get_reference(ident.reference_id.get()?).symbol_id()?;
                let did = self.semantic.scoping().symbol_declaration(sym);
                let node = self.semantic.nodes().get_node(did);
                matches!(node.kind(), AstKind::VariableDeclarator(_)).then_some(node)
            });
        let Some(decl_node) = decl_node else { return };
        let AstKind::VariableDeclarator(decl) = decl_node.kind() else { return };
        if decl.init.is_some() {
            return;
        }
        let name = decl.id.get_binding_identifier().map_or("value", |id| id.name.as_str());
        let init_val = self.infer_default_initializer(decl, target);
        self.push_candidate(
            out,
            "initialize-unassigned-var",
            format!("initialize `{name}` with `{init_val}` at {}:{}", self.cx.path, target.line),
            vec![(decl.span.end, decl.span.end, format!(" = {init_val}"))],
            false,
        );
    }

    fn infer_default_initializer(&self, decl: &oxc_ast::ast::VariableDeclarator<'s>, target: &SafetyTarget<'_>) -> &'static str {
        if let Some(ann) = &decl.type_annotation {
            let ty = self.slice(ann.type_annotation.span()).trim();
            if ty == "number" {
                return "0";
            }
            if ty == "string" {
                return "''";
            }
            if ty == "boolean" {
                return "false";
            }
            if ty == "bigint" {
                return "0n";
            }
            if ty.ends_with("[]") || ty.starts_with("Array<") {
                return "[]";
            }
        }
        // Inspect read-site context (e.g. `total += x`, `out.push(...)`, `s + ...`).
        if let Some(read_node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::AssignmentExpression(_) | AstKind::BinaryExpression(_) | AstKind::StaticMemberExpression(_))
        }) {
            match read_node.kind() {
                AstKind::AssignmentExpression(a)
                    if matches!(
                        a.operator,
                        AssignmentOperator::Addition
                            | AssignmentOperator::Subtraction
                            | AssignmentOperator::Multiplication
                            | AssignmentOperator::Division
                    ) =>
                {
                    let rhs = self.slice(a.right.span()).trim();
                    if rhs.starts_with(['\'', '"', '`']) {
                        return "''";
                    }
                    return "0";
                }
                AstKind::StaticMemberExpression(m) => {
                    if matches!(m.property.name.as_str(), "push" | "length" | "map" | "filter") {
                        return "[]";
                    }
                }
                _ => {}
            }
        }
        "0"
    }

    /// 21. `unsafe-html-sink` (P1)
    fn fix_unsafe_html_sink(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::AssignmentExpression(_) | AstKind::CallExpression(_) | AstKind::JSXAttribute(_))
        }) else {
            return;
        };
        if let AstKind::AssignmentExpression(assign) = node.kind()
            && let AssignmentTarget::StaticMemberExpression(member) = &assign.left
            && member.property.name == "innerHTML"
        {
            let rhs_txt = self.slice(assign.right.span());
            let has_tags = rhs_txt.contains('<') && rhs_txt.contains('>');
            if !has_tags {
                self.push_candidate(
                    out,
                    "innerhtml-to-textcontent",
                    format!("assign `.textContent` instead of `.innerHTML` at {}:{}", self.cx.path, target.line),
                    vec![(member.property.span.start, member.property.span.end, "textContent".to_string())],
                    false,
                );
                return;
            }
            // Template literal with HTML tags: escape interpolated expressions cleanly.
            if let Expression::TemplateLiteral(tpl) = assign.right.get_inner_expression() {
                let mut edits = Vec::new();
                for expr in &tpl.expressions {
                    let s = expr.span();
                    let t = self.slice(s).trim();
                    edits.push((
                        s.start,
                        s.end,
                        format!(
                            "String({t}).replace(/[&<>\"']/g, (ch) => ({{ '&': '&amp;', '<': '&lt;', '>': '&gt;', '\"': '&quot;', \"'\": '&#39;' }}[ch] ?? ch))"
                        ),
                    ));
                }
                self.push_candidate(
                    out,
                    "escape-innerhtml-interpolations",
                    format!("escape HTML interpolations before `.innerHTML` assignment at {}:{}", self.cx.path, target.line),
                    edits,
                    false,
                );
            }
            // Also offer `.textContent` as tournament fallback when plain text suffices.
            self.push_candidate(
                out,
                "innerhtml-to-textcontent",
                format!("use `.textContent` instead of `.innerHTML` at {}:{}", self.cx.path, target.line),
                vec![(member.property.span.start, member.property.span.end, "textContent".to_string())],
                false,
            );
        }
    }

    /// 22. `unsafe-iframe-sandbox` (P1 Tournament)
    fn fix_unsafe_iframe_sandbox(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let lit_span =
            self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::StringLiteral(_))).map(|n| n.span()).or_else(|| {
                let slice = &self.text()[target.start as usize..target.end as usize];
                if slice.contains("allow-same-origin") && slice.contains("allow-scripts") {
                    Some(AstSpan::new(target.start, target.end))
                } else {
                    None
                }
            });
        let Some(span) = lit_span else { return };
        let raw = self.slice(span);
        if !raw.contains("allow-same-origin") || !raw.contains("allow-scripts") {
            return;
        }
        let strip_token = |s: &str, tok: &str| -> String {
            let trimmed = s.trim_matches(['"', '\'']);
            let quote = s.chars().next().filter(|&c| c == '"' || c == '\'');
            let kept: Vec<&str> = trimmed.split_whitespace().filter(|&w| w != tok).collect();
            let joined = kept.join(" ");
            match quote {
                Some(q) => format!("{q}{joined}{q}"),
                None => joined,
            }
        };
        self.push_candidate(
            out,
            "sandbox-drop-same-origin",
            format!("remove `allow-same-origin` from iframe `sandbox` at {}:{}", self.cx.path, target.line),
            vec![(span.start, span.end, strip_token(raw, "allow-same-origin"))],
            false,
        );
        self.push_candidate(
            out,
            "sandbox-drop-scripts",
            format!("remove `allow-scripts` from iframe `sandbox` at {}:{}", self.cx.path, target.line),
            vec![(span.start, span.end, strip_token(raw, "allow-scripts"))],
            false,
        );
    }

    /// 23. `unsafe-optional-chaining` (P1)
    fn fix_unsafe_optional_chaining(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::ChainExpression(_))) else {
            return;
        };
        let chain_span = node.span();
        let chain_txt = self.slice(chain_span).trim();
        let (_, parent_kind) = self.parent(node.id());
        let default = match parent_kind {
            AstKind::BinaryExpression(b)
                if matches!(
                    b.operator,
                    BinaryOperator::Addition
                        | BinaryOperator::Subtraction
                        | BinaryOperator::Multiplication
                        | BinaryOperator::Division
                        | BinaryOperator::Remainder
                        | BinaryOperator::Exponential
                ) =>
            {
                "0"
            }
            AstKind::VariableDeclarator(d) => match &d.id {
                BindingPattern::ObjectPattern(_) => "{}",
                BindingPattern::ArrayPattern(_) => "[]",
                _ => "undefined",
            },
            AstKind::ForOfStatement(_) | AstKind::SpreadElement(_) => "[]",
            _ => "0",
        };
        self.push_candidate(
            out,
            "default-unsafe-optional-chain",
            format!("add nullish default `({chain_txt} ?? {default})` at {}:{}", self.cx.path, target.line),
            vec![(chain_span.start, chain_span.end, format!("({chain_txt} ?? {default})"))],
            false,
        );
    }

    /// 24. `unsafe-unary-minus` (P1)
    fn fix_unsafe_unary_minus(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation),
        ) else {
            return;
        };
        let AstKind::UnaryExpression(u) = node.kind() else { return };
        let arg_txt = self.slice(u.argument.span()).trim();
        self.push_candidate(
            out,
            "unary-minus-number",
            format!("convert operand via `-Number({arg_txt})` at {}:{}", self.cx.path, target.line),
            vec![(u.span.start, u.span.end, format!("-Number({arg_txt})"))],
            false,
        );
    }

    /// 25. `use-after-close` (P1)
    fn fix_use_after_close(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Trace step with "reads the body" points directly to the first Response/Request consumption.
        let first_read = target
            .hints
            .iter()
            .find(|(_, _, note)| note.contains("reads the body"))
            .and_then(|&(s, e, _)| self.find_overlapping(s, e, |k| matches!(k, AstKind::CallExpression(_))));
        let Some(first_node) = first_read else { return };
        let AstKind::CallExpression(call) = first_node.kind() else { return };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { return };
        let obj_span = member.object.span();
        let obj_txt = self.slice(obj_span).trim();
        if obj_txt.ends_with(".clone()") {
            return;
        }
        self.push_candidate(
            out,
            "clone-response-before-read",
            format!("clone `{obj_txt}` before first body read so second read succeeds at {}:{}", self.cx.path, target.line),
            vec![(obj_span.start, obj_span.end, format!("{obj_txt}.clone()"))],
            false,
        );
    }

    /// 26. `weak-crypto` (P1)
    fn fix_weak_crypto(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Replace `Math.random()` with WebCrypto / `crypto.randomUUID()` / `crypto.getRandomValues`.
        if let Some(call_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if callee_chain(&c.callee) == ["Math", "random"]),
        ) {
            let span = call_node.span();
            // If part of `Math.random().toString(36).slice(...)`, replace the whole chain with `crypto.randomUUID()`.
            let chain_outer = self.ancestors(call_node.id()).take(6).fold(span, |acc, (_, k)| match k {
                AstKind::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "toString" | "slice" | "substring") => m.span,
                AstKind::CallExpression(c) if c.span.start == acc.start => c.span,
                _ => acc,
            });
            self.push_candidate(
                out,
                "crypto-random-uuid",
                format!("replace `Math.random()` token generation with `crypto.randomUUID()` at {}:{}", self.cx.path, target.line),
                vec![(chain_outer.start, chain_outer.end, "crypto.randomUUID()".to_string())],
                false,
            );
            self.push_candidate(
                out,
                "crypto-get-random-values",
                format!("replace `Math.random()` with `crypto.getRandomValues` at {}:{}", self.cx.path, target.line),
                vec![(span.start, span.end, "(crypto.getRandomValues(new Uint32Array(1))[0] / 0x100000000)".to_string())],
                false,
            );
            return;
        }
        // ECB cipher literal -> GCM
        if let Some(lit_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::StringLiteral(_)))
            && let AstKind::StringLiteral(s) = lit_node.kind()
            && let Some(val) = s.value.as_str()
            && val.to_ascii_lowercase().ends_with("-ecb")
        {
            let replacement = format!("'{}-gcm'", &val[..val.len() - 4]);
            self.push_candidate(
                out,
                "cipher-ecb-to-gcm",
                format!("switch ECB cipher `{val}` to authenticated GCM mode at {}:{}", self.cx.path, target.line),
                vec![(s.span.start, s.span.end, replacement)],
                false,
            );
        }
    }

    /// 27. `controlled-input-without-handler` (P2 Tournament)
    fn fix_controlled_input(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(open_node) =
            self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::JSXOpeningElement(_) | AstKind::JSXElement(_)))
        else {
            return;
        };
        let opening = match open_node.kind() {
            AstKind::JSXOpeningElement(o) => o,
            AstKind::JSXElement(e) => &e.opening_element,
            _ => return,
        };
        let self_closing = self.slice(opening.span).ends_with("/>");
        let insert_at = if self_closing { opening.span.end.saturating_sub(2) } else { opening.span.end.saturating_sub(1) };
        self.push_candidate(
            out,
            "controlled-input-readonly",
            format!("mark display-only controlled input `readOnly` at {}:{}", self.cx.path, target.line),
            vec![(insert_at, insert_at, " readOnly".to_string())],
            false,
        );
        for attr in &opening.attributes {
            if let JSXAttributeItem::Attribute(a) = attr
                && let JSXAttributeName::Identifier(id) = &a.name
            {
                let renamed = match id.name.as_str() {
                    "value" => Some("defaultValue"),
                    "checked" => Some("defaultChecked"),
                    _ => None,
                };
                if let Some(new_attr) = renamed {
                    self.push_candidate(
                        out,
                        "controlled-input-default-value",
                        format!("use `{new_attr}` for uncontrolled input at {}:{}", self.cx.path, target.line),
                        vec![(id.span.start, id.span.end, new_attr.to_string())],
                        false,
                    );
                }
            }
        }
    }

    /// 28. `incomplete-url-host-check` (P2)
    fn fix_incomplete_url_host_check(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = node.kind() else { return };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { return };
        let method = member.property.name.as_str();
        if !matches!(method, "includes" | "startsWith" | "endsWith") {
            return;
        }
        let Some(Expression::StringLiteral(lit)) =
            call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        else {
            return;
        };
        let Some(raw_host) = lit.value.as_str() else { return };
        let host = raw_host
            .trim_start_matches("https://")
            .trim_start_matches("http://")
            .trim_start_matches('.')
            .split('/')
            .next()
            .unwrap_or("")
            .trim();
        if host.is_empty() {
            return;
        }
        let url_txt = self.slice(member.object.span()).trim();
        let replacement = if method == "endsWith" {
            format!("(new URL({url_txt}).hostname === '{host}' || new URL({url_txt}).hostname.endsWith('.{host}'))")
        } else {
            format!("new URL({url_txt}).hostname === '{host}'")
        };
        self.push_candidate(
            out,
            "strict-url-hostname-check",
            format!("compare parsed `new URL({url_txt}).hostname` against `{host}` at {}:{}", self.cx.path, target.line),
            vec![(call.span.start, call.span.end, replacement)],
            false,
        );
    }

    /// 29. `nullable-guard-gap-on-any` (P2)
    fn fix_nullable_guard_gap(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let guard_node = target
            .hints
            .iter()
            .find(|(_, _, note)| note.contains("typeof") || note.contains("object"))
            .and_then(|&(s, e, _)| self.find_overlapping(s, e, |k| matches!(k, AstKind::BinaryExpression(_))))
            .or_else(|| self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::BinaryExpression(_))));
        let Some(guard_node) = guard_node else { return };
        let AstKind::BinaryExpression(bin) = guard_node.kind() else { return };
        let subject = match (bin.left.get_inner_expression(), bin.right.get_inner_expression()) {
            (Expression::UnaryExpression(u), Expression::StringLiteral(s))
                if u.operator == UnaryOperator::Typeof && s.value.as_str() == Some("object") =>
            {
                self.slice(u.argument.span()).trim()
            }
            (Expression::StringLiteral(s), Expression::UnaryExpression(u))
                if u.operator == UnaryOperator::Typeof && s.value.as_str() == Some("object") =>
            {
                self.slice(u.argument.span()).trim()
            }
            _ => return,
        };
        let orig = self.slice(bin.span).trim();
        let replacement = match bin.operator {
            BinaryOperator::StrictEquality | BinaryOperator::Equality => format!("({orig} && {subject} !== null)"),
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => format!("({orig} || {subject} === null)"),
            _ => return,
        };
        self.push_candidate(
            out,
            "tighten-typeof-object-nonnull",
            format!("check `{subject} !== null` alongside `typeof {subject} === 'object'` at {}:{}", self.cx.path, target.line),
            vec![(bin.span.start, bin.span.end, replacement)],
            false,
        );
    }

    /// 30. `partial-function-on-external-text` (P2)
    fn fix_partial_function(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) =
            self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_) | AstKind::NewExpression(_)))
        else {
            return;
        };
        let Some((_, stmt_span)) = self.enclosing_statement(node.id()) else { return };

        // If `new URL(input)`, offer `URL.canParse(input)` early guard first.
        if let AstKind::NewExpression(new_expr) = node.kind()
            && callee_name(&new_expr.callee) == Some("URL")
            && let Some(arg0) = new_expr.arguments.first().and_then(Argument::as_expression)
        {
            let input_txt = self.slice(arg0.span()).trim();
            let guard = if target.function.returns_void {
                format!("if (!URL.canParse({input_txt})) return;")
            } else {
                format!("if (!URL.canParse({input_txt})) return null;")
            };
            self.push_candidate(
                out,
                "url-can-parse-guard",
                format!("guard `new URL({input_txt})` with `URL.canParse` at {}:{}", self.cx.path, target.line),
                vec![self.insert_before_stmt(stmt_span, &guard)],
                false,
            );
        }

        // General focused `try { <stmt> } catch (err) { ... }` wrapper.
        let indent = self.stmt_indent(stmt_span);
        let stmt_txt = self.slice(stmt_span);
        let err_name = self.fresh("err");
        let is_var_decl =
            matches!(self.semantic.nodes().kind(self.enclosing_statement(node.id()).unwrap().0), AstKind::VariableDeclaration(_));
        if !is_var_decl {
            let wrapped = format!(
                "try {{{}{indent}  {stmt_txt}{}{indent}}} catch ({err_name}) {{{}{indent}  throw new Error('Malformed external input', {{ cause: {err_name} }});{}{indent}}}",
                self.nl, self.nl, self.nl, self.nl
            );
            self.push_candidate(
                out,
                "wrap-partial-parser-try-catch",
                format!("wrap partial parser in focused `try/catch` at {}:{}", self.cx.path, target.line),
                vec![(stmt_span.start, stmt_span.end, wrapped)],
                false,
            );
        } else {
            // For `const x = decodeURIComponent(raw);`, split declaration (`let x; try { x = ... } catch ...`).
            let (decl_id, _) = self.enclosing_statement(node.id()).unwrap();
            if let AstKind::VariableDeclaration(v) = self.semantic.nodes().kind(decl_id)
                && let [d] = v.declarations.as_slice()
                && let Some(id) = d.id.get_binding_identifier()
                && let Some(init) = &d.init
            {
                let name = id.name.as_str();
                let ann = d.type_annotation.as_ref().map_or("", |a| self.slice(a.span));
                let init_txt = self.slice(init.span());
                let wrapped = format!(
                    "let {name}{ann};{}{indent}try {{{}{indent}  {name} = {init_txt};{}{indent}}} catch ({err_name}) {{{}{indent}  throw new Error('Malformed external input', {{ cause: {err_name} }});{}{indent}}}",
                    self.nl, self.nl, self.nl, self.nl, self.nl
                );
                self.push_candidate(
                    out,
                    "wrap-partial-parser-try-catch",
                    format!("handle malformed input from `{name}` parser in `try/catch` at {}:{}", self.cx.path, target.line),
                    vec![(stmt_span.start, stmt_span.end, wrapped)],
                    false,
                );
            }
        }
    }

    /// 31. `prototype-chain-lookup` (P2)
    fn fix_prototype_chain_lookup(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let has_own = |obj: &str, key: &str| {
            if self.module.supports_object_has_own {
                format!("Object.hasOwn({obj}, {key})")
            } else {
                format!("Object.prototype.hasOwnProperty.call({obj}, {key})")
            }
        };
        if let Some(node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::BinaryExpression(b) if b.operator == BinaryOperator::In),
        ) && let AstKind::BinaryExpression(bin) = node.kind()
        {
            let key = self.slice(bin.left.span()).trim();
            let obj = self.slice(bin.right.span()).trim();
            self.push_candidate(
                out,
                "prototype-in-to-hasown",
                format!("replace `{key} in {obj}` with own-property check at {}:{}", self.cx.path, target.line),
                vec![(bin.span.start, bin.span.end, has_own(obj, key))],
                false,
            );
            return;
        }
        if let Some(node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if callee_name(&c.callee) == Some("hasOwnProperty")),
        ) && let AstKind::CallExpression(call) = node.kind()
            && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
            && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        {
            let obj = self.slice(m.object.span()).trim();
            let key = self.slice(arg0.span()).trim();
            self.push_candidate(
                out,
                "hasownproperty-to-object-hasown",
                format!("replace `{obj}.hasOwnProperty({key})` with own-property check at {}:{}", self.cx.path, target.line),
                vec![(call.span.start, call.span.end, has_own(obj, key))],
                false,
            );
            return;
        }
        if let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::ComputedMemberExpression(_)))
            && let AstKind::ComputedMemberExpression(m) = node.kind()
        {
            let assign = matches!(self.parent(node.id()).1, AstKind::AssignmentExpression(a) if a.left.span().contains_inclusive(m.span));
            if !assign {
                let obj = self.slice(m.object.span()).trim();
                let key = self.slice(m.expression.span()).trim();
                let check = has_own(obj, key);
                self.push_candidate(
                    out,
                    "guard-computed-lookup-hasown",
                    format!("guard `{obj}[{key}]` with own-property check at {}:{}", self.cx.path, target.line),
                    vec![(m.span.start, m.span.end, format!("({check} ? {obj}[{key}] : undefined)"))],
                    false,
                );
            }
        }
    }

    /// 32. `switch-fallthrough` (P2)
    fn fix_switch_fallthrough(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::SwitchCase(_))) else {
            return;
        };
        let AstKind::SwitchCase(case) = node.kind() else { return };
        let Some(last) = case.consequent.last() else { return };
        let edit = match last {
            Statement::BlockStatement(b) => self.insert_before_block_close(b.span, "break;"),
            stmt => self.insert_after_stmt(stmt.span(), "break;"),
        };
        self.push_candidate(
            out,
            "insert-switch-break",
            format!("add missing `break;` to prevent switch fallthrough at {}:{}", self.cx.path, target.line),
            vec![edit],
            false,
        );
    }

    /// 33. `timing-unsafe-secret-compare` (P2)
    fn fix_timing_unsafe_compare(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(
                k,
                AstKind::BinaryExpression(b)
                    if matches!(
                        b.operator,
                        BinaryOperator::StrictEquality
                            | BinaryOperator::Equality
                            | BinaryOperator::StrictInequality
                            | BinaryOperator::Inequality
                    )
            )
        }) else {
            return;
        };
        let AstKind::BinaryExpression(bin) = node.kind() else { return };
        let l = self.slice(bin.left.span()).trim();
        let r = self.slice(bin.right.span()).trim();
        let negated = matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
        let prefix = if negated { "!" } else { "" };

        let helper_name = "timingSafeStringEqual";
        let has_helper = contains_ident(self.text(), helper_name);
        let mut edits = vec![(bin.span.start, bin.span.end, format!("{prefix}{helper_name}({l}, {r})"))];
        if !has_helper {
            if let Some(imp) = self.ensure_named_import("node:crypto", "timingSafeEqual") {
                edits.push(imp);
            }
            let pos = header_insert_offset(self.text()) as u32;
            let helper = if self.is_ts() {
                format!(
                    "function {helper_name}(a: string, b: string): boolean {{{0}  const ab = Buffer.from(a);{0}  const bb = Buffer.from(b);{0}  return ab.length === bb.length && timingSafeEqual(ab, bb);{0}}}{0}",
                    self.nl
                )
            } else {
                format!(
                    "function {helper_name}(a, b) {{{0}  const ab = Buffer.from(a);{0}  const bb = Buffer.from(b);{0}  return ab.length === bb.length && timingSafeEqual(ab, bb);{0}}}{0}",
                    self.nl
                )
            };
            // Merge into the import edit if both insert at `pos` so spans never overlap.
            if let Some(existing) = edits.iter_mut().find(|(s, e, _)| *s == pos && *e == pos) {
                existing.2.push_str(&helper);
            } else {
                edits.push((pos, pos, helper));
            }
        }
        self.push_candidate(
            out,
            "timing-safe-equal",
            format!("compare secrets with `timingSafeEqual` at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 34. `unchecked-index-deref` (P2 Tournament)
    fn fix_unchecked_index_deref(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_))
        }) else {
            return;
        };
        let (obj_span, gap_start, gap_end, chain_op) = match node.kind() {
            AstKind::StaticMemberExpression(m) => (m.object.span(), m.object.span().end, m.property.span.start, "?."),
            AstKind::ComputedMemberExpression(m) => (m.object.span(), m.object.span().end, m.expression.span().start, "?.["),
            _ => return,
        };
        let obj_txt = self.slice(obj_span).trim();
        let assign = matches!(self.parent(node.id()).1, AstKind::AssignmentExpression(a) if a.left.span().contains_inclusive(node.span()));

        // Variant 1: optional chaining `items[0]?.name`
        if !assign && !self.text()[gap_start as usize..gap_end as usize].contains("?.") {
            self.push_candidate(
                out,
                "index-optional-chain",
                format!("use optional chaining on `{obj_txt}` at {}:{}", self.cx.path, target.line),
                vec![(gap_start, gap_end, chain_op.to_string())],
                false,
            );
        }

        // Variant 2: early guard (when base is an identifier or extractable indexed access).
        if let Some((_, stmt_span)) = self.enclosing_statement(node.id()) {
            let is_ident = matches!(
                match node.kind() {
                    AstKind::StaticMemberExpression(m) => m.object.get_inner_expression(),
                    AstKind::ComputedMemberExpression(m) => m.object.get_inner_expression(),
                    _ => unreachable!(),
                },
                Expression::Identifier(_)
            );
            if is_ident {
                let exit = if target.function.returns_void {
                    "return;".to_string()
                } else if matches!(target.function.error_style, SafetyErrorStyle::ReturnsNullable) || target.function.returns_nullable {
                    "return undefined;".to_string()
                } else {
                    format!("throw new Error('Expected `{obj_txt}` entry to exist');")
                };
                self.push_candidate(
                    out,
                    "index-early-guard",
                    format!("guard `{obj_txt} == null` before dereference at {}:{}", self.cx.path, target.line),
                    vec![self.insert_before_stmt(stmt_span, &format!("if ({obj_txt} == null) {exit}"))],
                    false,
                );
            } else {
                let item_name = self.fresh("item");
                let exit = if target.function.returns_void {
                    "return;".to_string()
                } else if matches!(target.function.error_style, SafetyErrorStyle::ReturnsNullable) || target.function.returns_nullable {
                    "return undefined;".to_string()
                } else {
                    format!("throw new Error('Missing element from `{obj_txt}`');")
                };
                let indent = self.stmt_indent(stmt_span);
                let preamble = format!("const {item_name} = {obj_txt};{}{indent}if ({item_name} == null) {exit}", self.nl);
                self.push_candidate(
                    out,
                    "bind-and-guard-index",
                    format!("bind and guard `{obj_txt}` before dereference at {}:{}", self.cx.path, target.line),
                    vec![self.insert_before_stmt(stmt_span, &preamble), (obj_span.start, obj_span.end, item_name)],
                    false,
                );
            }
        }
    }

    /// 35. `unsafe-dynamic-regexp` (P2)
    fn fix_unsafe_dynamic_regexp(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::NewExpression(n) if callee_name(&n.callee) == Some("RegExp"))
                || matches!(k, AstKind::CallExpression(c) if callee_name(&c.callee) == Some("RegExp"))
        }) else {
            return;
        };
        let arg0 = match node.kind() {
            AstKind::NewExpression(n) => n.arguments.first().and_then(Argument::as_expression),
            AstKind::CallExpression(c) => c.arguments.first().and_then(Argument::as_expression),
            _ => None,
        };
        let Some(arg0) = arg0 else { return };
        let arg_txt = self.slice(arg0.span()).trim();
        if arg_txt.contains(".replace(") {
            return;
        }
        let escaped = format!("{arg_txt}.replace(/[.*+?^${{}}()|[\\]\\\\]/g, '\\\\$&')");
        self.push_candidate(
            out,
            "escape-dynamic-regexp",
            format!("escape RegExp metacharacters in `{arg_txt}` at {}:{}", self.cx.path, target.line),
            vec![(arg0.span().start, arg0.span().end, escaped)],
            false,
        );
    }

    /// 36. `unsafe-template-value` (P2)
    fn fix_unsafe_template_value(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(tpl_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::TemplateLiteral(_))) else {
            return;
        };
        let AstKind::TemplateLiteral(tpl) = tpl_node.kind() else { return };
        let expr = tpl
            .expressions
            .iter()
            .find(|e| {
                let s = e.span();
                s.start >= target.start && s.end <= target.end || (s.start <= target.start && target.end <= s.end)
            })
            .or_else(|| (tpl.expressions.len() == 1).then(|| &tpl.expressions[0]));
        let Some(expr) = expr else { return };
        let s = expr.span();
        let txt = self.slice(s).trim();
        self.push_candidate(
            out,
            "template-explicit-string",
            format!("convert template interpolation `{txt}` with `String(...)` at {}:{}", self.cx.path, target.line),
            vec![(s.start, s.end, format!("String({txt})"))],
            false,
        );
        self.push_candidate(
            out,
            "template-json-stringify",
            format!("serialize template interpolation `{txt}` with `JSON.stringify(...)` at {}:{}", self.cx.path, target.line),
            vec![(s.start, s.end, format!("JSON.stringify({txt})"))],
            false,
        );
    }

    /// 37. `unvalidated-postmessage-origin` (P2)
    fn fix_unvalidated_postmessage(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Some(method) = callee_name(&call.callee) else { return };

        // Case A: `target.postMessage(data, '*')` -> replace `'*'` with `window.location.origin`.
        if method == "postMessage" {
            if let Some(arg1) = call.arguments.get(1).and_then(Argument::as_expression)
                && matches!(arg1.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("*"))
            {
                self.push_candidate(
                    out,
                    "postmessage-explicit-origin",
                    format!("replace wildcard `'*'` targetOrigin with `window.location.origin` at {}:{}", self.cx.path, target.line),
                    vec![(arg1.span().start, arg1.span().end, "window.location.origin".to_string())],
                    false,
                );
            }
            return;
        }

        // Case B: `addEventListener('message', (event) => { ... })` -> guard `if (event.origin !== window.location.origin) return;`.
        if method == "addEventListener"
            && let Some(handler) = call.arguments.get(1).and_then(Argument::as_expression).map(Expression::get_inner_expression)
        {
            let (ev_name, body_span, first_stmt) = match handler {
                Expression::ArrowFunctionExpression(f) => {
                    let p0 = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str());
                    match &f.body {
                        ArrowFunctionBody::FunctionBody(b) => (p0, b.span, b.statements.first().map(GetSpan::span)),
                        _ => return,
                    }
                }
                Expression::FunctionExpression(f) => {
                    let p0 = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str());
                    match &f.body {
                        Some(b) => (p0, b.span, b.statements.first().map(GetSpan::span)),
                        None => return,
                    }
                }
                _ => return,
            };
            let Some(ev) = ev_name else { return };
            let guard = format!("if ({ev}.origin !== window.location.origin) return;");
            let edit = match first_stmt {
                Some(fs) => self.insert_before_stmt(fs, &guard),
                None => self.insert_before_block_close(body_span, &guard),
            };
            self.push_candidate(
                out,
                "validate-postmessage-origin",
                format!("verify `{ev}.origin === window.location.origin` in message listener at {}:{}", self.cx.path, target.line),
                vec![edit],
                false,
            );
        }
    }

    /// 38. `log-and-rethrow` (P3)
    fn fix_log_and_rethrow(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CatchClause(_))) else {
            return;
        };
        let AstKind::CatchClause(clause) = node.kind() else { return };
        if let AstKind::TryStatement(try_stmt) = self.parent(node.id()).1 {
            if try_stmt.finalizer.is_none() {
                // Unwrap `try { body } catch (e) { console.error(e); throw e }` -> `body` so we never trigger `rethrow-only-catch`.
                let inner = self.extract_block_inner(try_stmt.block.span);
                self.push_candidate(
                    out,
                    "unwrap-log-and-rethrow-try",
                    format!("remove redundant log-and-rethrow `try/catch` at {}:{}", self.cx.path, target.line),
                    vec![(try_stmt.span.start, try_stmt.span.end, inner)],
                    false,
                );
                return;
            }
            // Keep `try { ... } finally { ... }`, drop the `catch` clause.
            self.push_candidate(
                out,
                "drop-log-and-rethrow-catch",
                format!("drop redundant log-and-rethrow `catch` before `finally` at {}:{}", self.cx.path, target.line),
                vec![(clause.span.start, clause.span.end, String::new())],
                false,
            );
            return;
        }
        if let Some(first) = clause.body.body.first() {
            let (ds, de) = statement_deletion_bounds(self.text(), first.span().start as usize, first.span().end as usize);
            self.push_candidate(
                out,
                "drop-redundant-catch-log",
                format!("remove redundant `console.error` before rethrow at {}:{}", self.cx.path, target.line),
                vec![(ds as u32, de as u32, String::new())],
                false,
            );
        }
    }

    fn extract_block_inner(&self, block_span: AstSpan) -> String {
        let raw = &self.text()[(block_span.start + 1) as usize..(block_span.end - 1) as usize];
        let trimmed = raw.trim();
        let outer_indent = line_indent(self.text(), block_span.start as usize);
        let lines: Vec<&str> = trimmed.lines().collect();
        if lines.len() <= 1 {
            return trimmed.to_string();
        }
        let mut out = String::new();
        for (i, line) in lines.iter().enumerate() {
            if i > 0 {
                out.push_str(self.nl);
                out.push_str(outer_indent);
                let stripped = line.strip_prefix(outer_indent).unwrap_or(line);
                let dedented = stripped.strip_prefix("  ").or_else(|| stripped.strip_prefix('\t')).unwrap_or(stripped);
                out.push_str(dedented);
            } else {
                out.push_str(line.trim_start());
            }
        }
        out
    }

    /// 39. `toctou-across-await` (P2)
    fn fix_toctou_across_await(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Witnesses: [0] check (`map.has(k)` / `existsSync(p)`), [1] await, [2] write (`map.set(k, v)`).
        if target.hints.len() < 3 {
            return;
        }
        let (check_s, check_e, _) = target.hints[0];
        let (write_s, write_e, _) = target.hints[2];
        let Some(write_node) = self.find_overlapping(write_s, write_e, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let Some((_, write_stmt_span)) = self.enclosing_statement(write_node.id()) else { return };
        let check_if = self.find_innermost(check_s, check_e, |k| matches!(k, AstKind::IfStatement(_)));
        let check_expr = self.text().get(check_s as usize..check_e as usize).map(str::trim).unwrap_or("");
        if check_expr.is_empty() {
            return;
        }
        let guard = if let Some(if_node) = check_if
            && let AstKind::IfStatement(if_stmt) = if_node.kind()
        {
            let test_txt = self.slice(if_stmt.test.span()).trim();
            if if_stmt.span.contains_inclusive(write_stmt_span) {
                format!("if (!({test_txt})) return;")
            } else {
                format!("if ({test_txt}) return;")
            }
        } else {
            format!("if ({check_expr}) return;")
        };
        self.push_candidate(
            out,
            "recheck-after-await-toctou",
            format!("re-validate shared state after `await` before write at {}:{}", self.cx.path, target.line),
            vec![self.insert_before_stmt(write_stmt_span, &guard)],
            false,
        );
    }

    /// 40. `stale-check-after-await` (P1)
    fn fix_stale_check_after_await(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(if_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::IfStatement(_))) else {
            return;
        };
        let AstKind::IfStatement(if_stmt) = if_node.kind() else { return };
        let fn_id = self.enclosing_function(if_node.id());
        let cons_span = if_stmt.consequent.span();
        let first_await = self
            .nodes()
            .filter(|n| {
                cons_span.contains_inclusive(n.span())
                    && matches!(n.kind(), AstKind::AwaitExpression(_))
                    && self.enclosing_function(n.id()) == fn_id
            })
            .min_by_key(|n| n.span().start);
        let Some(await_node) = first_await else { return };
        let Some((_, await_stmt_span)) = self.enclosing_statement(await_node.id()) else { return };
        let test_txt = self.slice(if_stmt.test.span()).trim();

        // Strategy 1: if the checked state is claimed (`state = true`) right after `await`, claim it BEFORE `await`.
        if let Statement::BlockStatement(block) = &if_stmt.consequent
            && let Some(await_idx) = block.body.iter().position(|s| s.span() == await_stmt_span)
            && let Some(subject) = checked_subject(&if_stmt.test, self.text())
        {
            for later in &block.body[await_idx + 1..] {
                if let Statement::ExpressionStatement(es) = later
                    && let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
                    && self.slice(assign.left.span()).trim() == subject
                    && !matches!(assign.right.get_inner_expression(), Expression::NullLiteral(_))
                    && !self.slice(assign.right.span()).contains("await")
                {
                    let (ds, de) = statement_deletion_bounds(self.text(), later.span().start as usize, later.span().end as usize);
                    let claim_txt = self.slice(later.span()).trim();
                    self.push_candidate(
                        out,
                        "claim-state-before-await",
                        format!("set `{subject}` before `await` so concurrent calls see it at {}:{}", self.cx.path, target.line),
                        vec![self.insert_before_stmt(await_stmt_span, claim_txt), (ds as u32, de as u32, String::new())],
                        false,
                    );
                    break;
                }
            }
        }

        // Strategy 2: cleanly negated re-check guard after `await`.
        let negated = negate_condition_text(&if_stmt.test, self.text());
        let guard = format!("if ({negated}) return;");
        self.push_candidate(
            out,
            "recheck-guard-after-await",
            format!("re-check `{test_txt}` after `await` at {}:{}", self.cx.path, target.line),
            vec![self.insert_after_stmt(await_stmt_span, &guard)],
            false,
        );
    }

    /// 41. `raw-sql` (P2)
    fn fix_raw_sql(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = node.kind() else { return };
        if call.arguments.len() != 1 {
            return;
        }
        let Some(Expression::TemplateLiteral(tpl)) = call.arguments[0].as_expression().map(Expression::get_inner_expression) else {
            return;
        };
        if tpl.expressions.is_empty() {
            return;
        }
        let mut params = Vec::new();
        let mut sql_dollar = String::new();
        let mut sql_qmark = String::new();
        for (i, q) in tpl.quasis.iter().enumerate() {
            let mut raw = q.value.raw.as_str();
            if i > 0 && raw.starts_with('\'') && sql_dollar.ends_with(&format!("${i}")) {
                raw = &raw[1..];
            }
            if i < tpl.expressions.len() && raw.ends_with('\'') {
                raw = &raw[..raw.len() - 1];
            }
            sql_dollar.push_str(raw);
            sql_qmark.push_str(raw);
            if let Some(expr) = tpl.expressions.get(i) {
                params.push(self.slice(expr.span()).trim().to_string());
                sql_dollar.push_str(&format!("${}", i + 1));
                sql_qmark.push('?');
            }
        }
        let escaped_dollar = sql_dollar.replace('\'', "\\'");
        let escaped_qmark = sql_qmark.replace('\'', "\\'");
        let args_list = params.join(", ");
        let fn_name = callee_name(&call.callee).unwrap_or("query");
        if matches!(fn_name, "$queryRawUnsafe" | "$executeRawUnsafe") {
            // Prisma unsafe takes variadic positional params after the SQL string.
            self.push_candidate(
                out,
                "parameterize-sql-dollar",
                format!("parameterize SQL query with `$1` placeholders at {}:{}", self.cx.path, target.line),
                vec![(tpl.span.start, tpl.span.end, format!("'{escaped_dollar}', {args_list}"))],
                false,
            );
        } else {
            self.push_candidate(
                out,
                "parameterize-sql-dollar",
                format!("parameterize SQL query with `$1` placeholders at {}:{}", self.cx.path, target.line),
                vec![(tpl.span.start, tpl.span.end, format!("'{escaped_dollar}', [{args_list}]"))],
                false,
            );
            self.push_candidate(
                out,
                "parameterize-sql-qmark",
                format!("parameterize SQL query with `?` placeholders at {}:{}", self.cx.path, target.line),
                vec![(tpl.span.start, tpl.span.end, format!("'{escaped_qmark}', [{args_list}]"))],
                false,
            );
        }
    }

    /// 42. N11: `url-credential-redaction-in-logs` (P1)
    fn fix_url_credential_redaction(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        if let Some(node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::NewExpression(_) | AstKind::CallExpression(_) | AstKind::TemplateLiteral(_) | AstKind::StringLiteral(_))
        }) {
            self.redact_credentials_in_node(node, target.line, out);
        }
    }

    fn scan_url_credential_redactions(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for node in self.nodes() {
            let is_sink = match node.kind() {
                AstKind::NewExpression(n) => callee_name(&n.callee).is_some_and(|name| name.ends_with("Error")),
                AstKind::CallExpression(c) => {
                    matches!(callee_chain(&c.callee).as_slice(), ["console", "error" | "warn" | "log" | "info" | "debug"])
                }
                _ => false,
            };
            if is_sink {
                let line = self.text()[..node.span().start as usize].bytes().filter(|&b| b == b'\n').count() as u32 + 1;
                self.redact_credentials_in_node(node, line, &mut out);
            }
        }
        out
    }

    fn redact_credentials_in_node(&self, node: &'s AstNode<'s>, line: u32, out: &mut Vec<RewriteCandidate>) {
        let sink_span = node.span();
        let mut edits = Vec::new();
        for inner in self.nodes() {
            if !sink_span.contains_inclusive(inner.span()) {
                continue;
            }
            match inner.kind() {
                AstKind::TemplateLiteral(tpl) => {
                    for expr in &tpl.expressions {
                        let txt = self.slice(expr.span()).trim();
                        if looks_like_url_ident(txt) && !txt.contains(".replace(") && !txt.contains("redact") {
                            edits.push((
                                expr.span().start,
                                expr.span().end,
                                format!("String({txt}).replace(/(:\\/\\/)([^/@\\s]+)@/, '$1***@')"),
                            ));
                        }
                    }
                    for q in &tpl.quasis {
                        let raw = q.value.raw.as_str();
                        if let Some(redacted) = redact_literal_url_creds(raw) {
                            edits.push((q.span.start, q.span.end, redacted));
                        }
                    }
                }
                AstKind::StringLiteral(s) => {
                    if let Some(val) = s.value.as_str()
                        && let Some(redacted) = redact_literal_url_creds(val)
                    {
                        let q = self.slice(s.span).chars().next().unwrap_or('\'');
                        edits.push((s.span.start, s.span.end, format!("{q}{redacted}{q}")));
                    }
                }
                _ => {}
            }
        }
        self.push_candidate(
            out,
            "redact-url-credentials",
            format!("redact embedded URL credentials from log/error output at {}:{}", self.cx.path, line),
            edits,
            false,
        );
    }

    // =========================================================================
    // Part B — S8:RepairResource & React Lifecycle (19 rules + N14)
    // =========================================================================

    /// 1. `leaked-listener` (P2)
    fn fix_leaked_listener(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Expression::StaticMemberExpression(callee) = &call.callee else { return };
        let method = callee.property.name.as_str();
        let Some(event_arg) = call.arguments.first().and_then(Argument::as_expression) else { return };
        let Some(handler_arg) = call.arguments.get(1).and_then(Argument::as_expression) else { return };
        let target_txt = self.slice(callee.object.span()).trim();
        let event_txt = self.slice(event_arg.span()).trim();
        let handler_txt = self.slice(handler_arg.span()).trim();

        let fn_id = self.enclosing_function(call_node.id());
        // Strategy 1: pass in-scope `AbortSignal` when `addEventListener` has a signal in scope.
        if method == "addEventListener"
            && let Some(fid) = fn_id
            && let Some(sig) = self.find_signal_in_scope(fid)
        {
            let sig_prop = if sig == "signal" { "signal".to_string() } else { format!("signal: {sig}") };
            let edit = match call.arguments.get(2) {
                None => {
                    let close = call.span.end.saturating_sub(1);
                    Some((close, close, format!(", {{ {sig_prop} }}")))
                }
                Some(arg2) => match arg2.as_expression().map(Expression::get_inner_expression) {
                    Some(Expression::ObjectExpression(obj)) => {
                        let close = obj.span.end.saturating_sub(1);
                        let sep = if obj.properties.is_empty() { "" } else { ", " };
                        Some((close, close, format!("{sep}{sig_prop}")))
                    }
                    _ => None,
                },
            };
            if let Some(edit) = edit {
                self.push_candidate(
                    out,
                    "listener-pass-signal",
                    format!("pass `{{ {sig_prop} }}` to `addEventListener` at {}:{}", self.cx.path, target.line),
                    vec![edit],
                    false,
                );
            }
        }

        // Strategy 2: hoist inline handler + emit matching removal in effect cleanup or returned disposer.
        let remove_method = match method {
            "addEventListener" => "removeEventListener",
            "on" | "addListener" => "off",
            _ => return,
        };
        let Some((_, stmt_span)) = self.enclosing_statement(call_node.id()) else { return };
        let handler_name = self.fresh("onEvent");
        let hoist_stmt = format!("const {handler_name} = {handler_txt};");
        let remove_stmt = format!("{target_txt}.{remove_method}({event_txt}, {handler_name});");

        if let Some((_, _, effect_fn)) = self.enclosing_effect(call_node.id()) {
            if let Some(cleanup_edit) = self.effect_cleanup_edit(effect_fn, &remove_stmt) {
                self.push_candidate(
                    out,
                    "listener-effect-cleanup",
                    format!("hoist listener `{handler_name}` and remove it in effect cleanup at {}:{}", self.cx.path, target.line),
                    vec![
                        self.insert_before_stmt(stmt_span, &hoist_stmt),
                        (handler_arg.span().start, handler_arg.span().end, handler_name),
                        cleanup_edit,
                    ],
                    false,
                );
            }
            return;
        }

        // Outside `useEffect`: hoist handler and return a disposer closure from the enclosing function.
        if let Some(fid) = fn_id {
            let fn_body = match self.semantic.nodes().kind(fid) {
                AstKind::Function(f) => f.body.as_ref().map(|b| b.span),
                AstKind::ArrowFunctionExpression(f) => match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => Some(b.span),
                    _ => None,
                },
                _ => None,
            };
            if let Some(bspan) = fn_body {
                let disposer = format!("return () => {{ {remove_stmt} }};");
                self.push_candidate(
                    out,
                    "listener-return-disposer",
                    format!("hoist listener `{handler_name}` and return cleanup disposer at {}:{}", self.cx.path, target.line),
                    vec![
                        self.insert_before_stmt(stmt_span, &hoist_stmt),
                        (handler_arg.span().start, handler_arg.span().end, handler_name),
                        self.insert_before_block_close(bspan, &disposer),
                    ],
                    false,
                );
            }
        }
    }

    /// 2. `effect-fetch-setstate` (P2)
    fn fix_effect_fetch_setstate(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if matches!(callee_name(&c.callee), Some("useEffect" | "useLayoutEffect"))),
        ) else {
            return;
        };
        let AstKind::CallExpression(effect_call) = call_node.kind() else { return };
        let Some(cb_expr) = effect_call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) else {
            return;
        };
        let (effect_fn_id, body_span, first_stmt) = match cb_expr {
            Expression::ArrowFunctionExpression(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => (f.node_id.get(), b.span, b.statements.first().map(GetSpan::span)),
                _ => return,
            },
            Expression::FunctionExpression(f) => match &f.body {
                Some(b) => (f.node_id.get(), b.span, b.statements.first().map(GetSpan::span)),
                None => return,
            },
            _ => return,
        };
        let Some(first_stmt_span) = first_stmt else { return };

        let cancelled_name = self.fresh("cancelled");
        let mut setter_edits: Vec<RawEdit> = Vec::new();
        let mut fetch_calls: Vec<&'s CallExpression<'s>> = Vec::new();
        let mut floating_chain_starts: Vec<u32> = Vec::new();

        for node in self.nodes() {
            if !body_span.contains_inclusive(node.span()) {
                continue;
            }
            if let AstKind::ExpressionStatement(es) = node.kind()
                && self.enclosing_function(node.id()) == Some(effect_fn_id)
                && let Expression::CallExpression(top_call) = es.expression.get_inner_expression()
                && callee_name(&top_call.callee) == Some("then")
            {
                floating_chain_starts.push(top_call.span.start);
            }
            let AstKind::CallExpression(c) = node.kind() else { continue };
            if callee_name(&c.callee) == Some("fetch") {
                fetch_calls.push(c);
            }
            if let Expression::Identifier(id) = c.callee.get_inner_expression()
                && id.name.starts_with("set")
                && id.name[3..].starts_with(char::is_uppercase)
                && !matches!(id.name.as_str(), "setTimeout" | "setInterval" | "setImmediate")
            {
                let parent_kind = self.parent(node.id()).1;
                if matches!(parent_kind, AstKind::ExpressionStatement(_)) {
                    setter_edits.push((c.span.start, c.span.start, format!("if (!{cancelled_name}) ")));
                } else if matches!(parent_kind, AstKind::ArrowFunctionExpression(_)) {
                    let call_txt = self.slice(c.span);
                    setter_edits.push((c.span.start, c.span.end, format!("{{ if (!{cancelled_name}) {call_txt}; }}")));
                }
            }
        }
        // Mark bare floating `.then(...)` chains with `void` so shifting/editing the callback
        // never triggers a new `floating-promise` or `then-chain` regression.
        for start_pos in floating_chain_starts {
            setter_edits.push((start_pos, start_pos, "void ".to_string()));
        }

        // Strategy A: AbortController + cancelled flag when `fetch(...)` is inside the effect.
        if !fetch_calls.is_empty() {
            let ctrl = self.fresh("controller");
            let mut edits = vec![self.insert_before_stmt(
                first_stmt_span,
                &format!(
                    "let {cancelled_name} = false;{}{indent}const {ctrl} = new AbortController();",
                    self.nl,
                    indent = self.stmt_indent(first_stmt_span)
                ),
            )];
            for fc in &fetch_calls {
                if let Some(fe) = self.add_signal_to_fetch(fc, &format!("{ctrl}.signal")) {
                    edits.push(fe);
                }
            }
            edits.extend(setter_edits.iter().cloned());
            if let Some(cleanup) = self.effect_cleanup_edit(effect_fn_id, &format!("{cancelled_name} = true; {ctrl}.abort();")) {
                edits.push(cleanup);
            }
            self.push_candidate(
                out,
                "effect-abort-controller-guard",
                format!("cancel in-flight `fetch` and guard `setState` on unmount at {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }

        // Strategy B: `let cancelled = false` guard + cleanup.
        let mut edits = vec![self.insert_before_stmt(first_stmt_span, &format!("let {cancelled_name} = false;"))];
        edits.extend(setter_edits);
        if let Some(cleanup) = self.effect_cleanup_edit(effect_fn_id, &format!("{cancelled_name} = true;")) {
            edits.push(cleanup);
        }
        self.push_candidate(
            out,
            "effect-cancelled-flag-guard",
            format!("guard async `setState` with `{cancelled_name}` flag in effect cleanup at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    fn add_signal_to_fetch(&self, call: &'s CallExpression<'s>, signal_expr: &str) -> Option<RawEdit> {
        let prop = if signal_expr == "signal" { "signal".to_string() } else { format!("signal: {signal_expr}") };
        match call.arguments.as_slice() {
            [_url] => {
                let close = call.span.end.saturating_sub(1);
                Some((close, close, format!(", {{ {prop} }}")))
            }
            [_url, opts] => match opts.as_expression().map(Expression::get_inner_expression) {
                Some(Expression::ObjectExpression(obj)) => {
                    if obj
                        .properties
                        .iter()
                        .any(|p| matches!(p, ObjectPropertyKind::ObjectProperty(op) if key_name(&op.key) == Some("signal")))
                    {
                        return None;
                    }
                    let close = obj.span.end.saturating_sub(1);
                    let sep = if obj.properties.is_empty() { "" } else { ", " };
                    Some((close, close, format!("{sep}{prop}")))
                }
                Some(other) => {
                    let opts_txt = self.slice(other.span()).trim();
                    Some((other.span().start, other.span().end, format!("{{ ...{opts_txt}, {prop} }}")))
                }
                None => None,
            },
            _ => None,
        }
    }

    /// 3. `finally-overrides-error` (P1)
    fn fix_finally_overrides_error(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(exit_node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(
                k,
                AstKind::ReturnStatement(_) | AstKind::ThrowStatement(_) | AstKind::BreakStatement(_) | AstKind::ContinueStatement(_)
            )
        }) else {
            return;
        };
        let exit_span = exit_node.span();
        let exit_txt = self.slice(exit_span).trim().to_string();
        let try_stmt = self.ancestors(exit_node.id()).take_while(|(_, k)| !is_fn_kind(k)).find_map(|(_, k)| match k {
            AstKind::TryStatement(t) if t.finalizer.as_ref().is_some_and(|f| f.span.contains_inclusive(exit_span)) => Some(t),
            _ => None,
        });
        let Some(try_stmt) = try_stmt else { return };
        let Some(finalizer) = &try_stmt.finalizer else { return };

        let (ds, de) = statement_deletion_bounds(self.text(), exit_span.start as usize, exit_span.end as usize);
        let try_always_returns =
            stmts_always_exit(&try_stmt.block.body) && try_stmt.handler.as_ref().is_none_or(|h| stmts_always_exit(&h.body.body));

        // If `finally` ONLY contained this exit statement, strip the empty `finally { ... }` block too!
        let only_stmt_in_finally = finalizer.body.len() == 1 && finalizer.body[0].span() == exit_span;
        let remove_edit = if only_stmt_in_finally && let Some(handler) = &try_stmt.handler {
            // `try { ... } catch { ... } finally { return x }` -> drop empty `finally`
            (handler.span.end, finalizer.span.end, String::new())
        } else if only_stmt_in_finally {
            // `try { ... } finally { return x }` -> unwrap try block when try has no catch and finally becomes empty.
            let inner = self.extract_block_inner(try_stmt.block.span);
            let replacement =
                if try_always_returns { inner } else { format!("{inner}{}{}{exit_txt}", self.nl, self.stmt_indent(try_stmt.span)) };
            self.push_candidate(
                out,
                "remove-finally-exit",
                format!("remove overriding `{exit_txt}` from `finally` so errors propagate at {}:{}", self.cx.path, target.line),
                vec![(try_stmt.span.start, try_stmt.span.end, replacement)],
                false,
            );
            return;
        } else {
            (ds as u32, de as u32, String::new())
        };

        if try_always_returns {
            self.push_candidate(
                out,
                "remove-finally-exit",
                format!("remove overriding `{exit_txt}` from `finally` at {}:{}", self.cx.path, target.line),
                vec![remove_edit.clone()],
                false,
            );
        }
        // Relocate exit after `try/finally` so normal control flow preserves fallback return while errors propagate.
        self.push_candidate(
            out,
            "relocate-finally-exit",
            format!("move `{exit_txt}` out of `finally` to after `try/finally` at {}:{}", self.cx.path, target.line),
            vec![remove_edit, self.insert_after_stmt(try_stmt.span, &exit_txt)],
            false,
        );
    }

    /// 4. `uncleared-interval` (P1)
    fn fix_uncleared_interval(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if callee_name(&c.callee) == Some("setInterval")),
        ) else {
            return;
        };
        let Some((_, stmt_span)) = self.enclosing_statement(call_node.id()) else { return };
        let timer = self.fresh("intervalId");
        let call_txt = self.slice(call_node.span());

        if let Some((_, _, effect_fn)) = self.enclosing_effect(call_node.id()) {
            if let Some(cleanup) = self.effect_cleanup_edit(effect_fn, &format!("clearInterval({timer});")) {
                self.push_candidate(
                    out,
                    "interval-effect-cleanup",
                    format!("bind `{timer}` and clear interval in effect cleanup at {}:{}", self.cx.path, target.line),
                    vec![(call_node.span().start, call_node.span().end, format!("const {timer} = {call_txt}")), cleanup],
                    false,
                );
            }
            return;
        }

        if let Some(fid) = self.enclosing_function(call_node.id()) {
            let fn_body = match self.semantic.nodes().kind(fid) {
                AstKind::Function(f) => f.body.as_ref().map(|b| b.span),
                AstKind::ArrowFunctionExpression(f) => match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => Some(b.span),
                    _ => None,
                },
                _ => None,
            };
            if let Some(bspan) = fn_body {
                self.push_candidate(
                    out,
                    "interval-return-disposer",
                    format!("bind `{timer}` and return `clearInterval` disposer at {}:{}", self.cx.path, target.line),
                    vec![
                        (stmt_span.start, stmt_span.start, format!("const {timer} = ")),
                        self.insert_before_block_close(bspan, &format!("return () => clearInterval({timer});")),
                    ],
                    false,
                );
            }
        }
    }

    /// 5. `race-timer-leak` (P2)
    fn fix_race_timer_leak(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(timer_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if callee_name(&c.callee) == Some("setTimeout")),
        ) else {
            return;
        };
        let race_node = self.ancestors(timer_node.id()).find_map(|(id, k)| match k {
            AstKind::CallExpression(c) if callee_chain(&c.callee) == ["Promise", "race"] => Some((id, c)),
            _ => None,
        });
        let Some((race_id, race_call)) = race_node else { return };
        let Some((stmt_id, stmt_span)) = self.enclosing_statement(race_id) else { return };
        let timer = self.fresh("timer");
        let timer_decl =
            if self.is_ts() { format!("let {timer}: ReturnType<typeof setTimeout> | undefined;") } else { format!("let {timer};") };

        // Check if `Promise.race(...)` is directly awaited.
        let is_awaited = matches!(self.parent(race_id).1, AstKind::AwaitExpression(_));
        let timer_txt = self.slice(timer_node.span());
        let timer_assign = (timer_node.span().start, timer_node.span().end, format!("({timer} = {timer_txt})"));

        if is_awaited {
            let indent = self.stmt_indent(stmt_span);
            let stmt_kind = self.semantic.nodes().kind(stmt_id);
            let stmt_txt = self.slice(stmt_span);
            let rel_s = (timer_node.span().start - stmt_span.start) as usize;
            let rel_e = (timer_node.span().end - stmt_span.start) as usize;
            let patched_stmt = format!("{}({timer} = {timer_txt}){}", &stmt_txt[..rel_s], &stmt_txt[rel_e..]);

            if let AstKind::VariableDeclaration(v) = stmt_kind
                && let [d] = v.declarations.as_slice()
                && let Some(id) = d.id.get_binding_identifier()
                && let Some(init) = &d.init
            {
                let vname = id.name.as_str();
                let ann = d.type_annotation.as_ref().map_or("", |a| self.slice(a.span));
                let init_txt = self.slice(init.span());
                let ir_s = (timer_node.span().start - init.span().start) as usize;
                let ir_e = (timer_node.span().end - init.span().start) as usize;
                let patched_init = format!("{}({timer} = {timer_txt}){}", &init_txt[..ir_s], &init_txt[ir_e..]);
                let replacement = format!(
                    "{timer_decl}{}{indent}let {vname}{ann};{}{indent}try {{{}{indent}  {vname} = {patched_init};{}{indent}}} finally {{{}{indent}  clearTimeout({timer});{}{indent}}}",
                    self.nl, self.nl, self.nl, self.nl, self.nl, self.nl
                );
                self.push_candidate(
                    out,
                    "race-timer-try-finally",
                    format!("clear race timeout `{timer}` in `finally` at {}:{}", self.cx.path, target.line),
                    vec![(stmt_span.start, stmt_span.end, replacement)],
                    false,
                );
            } else {
                let replacement = format!(
                    "{timer_decl}{}{indent}try {{{}{indent}  {patched_stmt}{}{indent}}} finally {{{}{indent}  clearTimeout({timer});{}{indent}}}",
                    self.nl, self.nl, self.nl, self.nl, self.nl
                );
                self.push_candidate(
                    out,
                    "race-timer-try-finally",
                    format!("clear race timeout `{timer}` in `finally` at {}:{}", self.cx.path, target.line),
                    vec![(stmt_span.start, stmt_span.end, replacement)],
                    false,
                );
            }
        } else {
            // Non-awaited `Promise.race(...)`: attach `.finally(() => { clearTimeout(timer); })` so it works sync or async.
            let edits = vec![
                self.insert_before_stmt(stmt_span, &timer_decl),
                timer_assign,
                (race_call.span.end, race_call.span.end, format!(".finally(() => {{ clearTimeout({timer}); }})")),
            ];
            self.push_candidate(
                out,
                "race-timer-promise-finally",
                format!("clear race timeout `{timer}` in `.finally()` at {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }
    }

    /// 6. `unstable-dep-effect-loop` (P1)
    fn fix_unstable_dep_effect_loop(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Trace step 0 gives the exact declaration span of the unstable render-created dependency.
        let dep_span = target.hints.first().map(|&(s, e, _)| (s, e));
        let Some((ds, de)) = dep_span else { return };
        let decl_node = self.find_overlapping(ds, de, |k| matches!(k, AstKind::VariableDeclarator(_)));
        let Some(decl_node) = decl_node else { return };
        let AstKind::VariableDeclarator(decl) = decl_node.kind() else { return };
        let Some(init) = &decl.init else { return };
        let Some(comp_id) = self.enclosing_function(decl_node.id()) else { return };
        let Some((_, decl_stmt_span)) = self.enclosing_statement(decl_node.id()) else { return };
        let Some(deps) = self.captured_component_deps(init.span(), comp_id) else { return };
        let dep_name = decl.id.get_binding_identifier().map_or("dep", |id| id.name.as_str());

        if deps.is_empty() {
            // Pure zero-capture declaration -> hoist to module scope right before the component!
            if let Some(comp_stmt_span) = self.top_level_decl_span(comp_id) {
                let stmt_txt = self.slice(decl_stmt_span).trim();
                let (rm_s, rm_e) = statement_deletion_bounds(self.text(), decl_stmt_span.start as usize, decl_stmt_span.end as usize);
                self.push_candidate(
                    out,
                    "hoist-stable-effect-dep",
                    format!("hoist pure `{dep_name}` outside component to break effect loop at {}:{}", self.cx.path, target.line),
                    vec![
                        (comp_stmt_span.start, comp_stmt_span.start, format!("{stmt_txt}{}{}", self.nl, self.nl)),
                        (rm_s as u32, rm_e as u32, String::new()),
                    ],
                    false,
                );
                return;
            }
        }

        // Captures component values -> wrap in `useCallback` (fn) or `useMemo` (object/array).
        let init_txt = self.slice(init.span()).trim();
        let is_fn = matches!(init.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_));
        let (hook, wrapped) = if is_fn {
            ("useCallback", format!("useCallback({init_txt}, [{}])", deps.join(", ")))
        } else {
            ("useMemo", format!("useMemo(() => ({init_txt}), [{}])", deps.join(", ")))
        };
        let mut edits = vec![(init.span().start, init.span().end, wrapped)];
        if let Some(imp) = self.ensure_named_import("react", hook) {
            edits.push(imp);
        }
        self.push_candidate(
            out,
            "memoize-unstable-effect-dep",
            format!("stabilize `{dep_name}` with `{hook}` to break effect loop at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 7. `unstable-memo-or-context-prop` (P2)
    fn fix_unstable_memo_or_context_prop(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(attr_node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(
                k,
                AstKind::JSXAttribute(_)
                    | AstKind::ObjectExpression(_)
                    | AstKind::ArrayExpression(_)
                    | AstKind::ArrowFunctionExpression(_)
                    | AstKind::Function(_)
            )
        }) else {
            return;
        };
        let (prop_name, expr_span, is_fn) = match attr_node.kind() {
            AstKind::JSXAttribute(a) => {
                let pname = match &a.name {
                    JSXAttributeName::Identifier(id) => id.name.as_str(),
                    _ => "value",
                };
                let Some(JSXAttributeValue::ExpressionContainer(c)) = &a.value else { return };
                let Some(e) = c.expression.as_expression() else { return };
                let is_fn = matches!(e.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_));
                (pname, e.span(), is_fn)
            }
            AstKind::ArrowFunctionExpression(f) => ("handler", f.span, true),
            AstKind::Function(f) => ("handler", f.span, true),
            AstKind::ObjectExpression(o) => ("value", o.span, false),
            AstKind::ArrayExpression(a) => ("items", a.span, false),
            _ => return,
        };
        let Some(comp_id) = self.enclosing_function(attr_node.id()) else { return };
        let Some(deps) = self.captured_component_deps(expr_span, comp_id) else { return };
        let expr_txt = self.slice(expr_span).trim();
        let var_name = self.fresh(&format!("memo{prop_name}"));

        if deps.is_empty()
            && let Some(comp_stmt_span) = self.top_level_decl_span(comp_id)
        {
            self.push_candidate(
                out,
                "hoist-stable-jsx-prop",
                format!("hoist pure `{prop_name}` prop `{var_name}` outside component at {}:{}", self.cx.path, target.line),
                vec![
                    (comp_stmt_span.start, comp_stmt_span.start, format!("const {var_name} = {expr_txt};{}{}", self.nl, self.nl)),
                    (expr_span.start, expr_span.end, var_name),
                ],
                false,
            );
            return;
        }

        // Insert `const var = useMemo/useCallback(...)` right before the component's `return` statement.
        let Some((_, ret_stmt_span)) = self.enclosing_statement(attr_node.id()) else { return };
        let (hook, decl_code) = if is_fn {
            ("useCallback", format!("const {var_name} = useCallback({expr_txt}, [{}]);", deps.join(", ")))
        } else {
            ("useMemo", format!("const {var_name} = useMemo(() => ({expr_txt}), [{}]);", deps.join(", ")))
        };
        let mut edits = vec![self.insert_before_stmt(ret_stmt_span, &decl_code), (expr_span.start, expr_span.end, var_name)];
        if let Some(imp) = self.ensure_named_import("react", hook) {
            edits.push(imp);
        }
        self.push_candidate(
            out,
            "memoize-jsx-prop",
            format!("memoize `{prop_name}` prop with `{hook}` at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 8. `unstable-store-args` (P2)
    fn fix_unstable_store_args(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if callee_name(&c.callee) == Some("useSyncExternalStore")),
        ) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Some(comp_id) = self.enclosing_function(call_node.id()) else { return };
        let Some((_, stmt_span)) = self.enclosing_statement(call_node.id()) else { return };

        let mut edits = Vec::new();
        let mut need_use_callback = false;
        let mut hoisted = String::new();
        let mut before_stmt = String::new();
        let indent = self.stmt_indent(stmt_span);

        for (i, arg) in call.arguments.iter().enumerate() {
            let Some(expr) = arg.as_expression() else { continue };
            let inner = expr.get_inner_expression();
            if !inner.is_function() && !matches!(inner, Expression::ConditionalExpression(_)) {
                continue;
            }
            let Some(deps) = self.captured_component_deps(expr.span(), comp_id) else { continue };
            let base = match i {
                0 => "subscribeStore",
                1 => "getStoreSnapshot",
                _ => "getServerStoreSnapshot",
            };
            let var = self.fresh(base);
            let expr_txt = self.slice(expr.span()).trim();
            let type_ann = if i == 0 && self.is_ts() { ": (onStoreChange: () => void) => () => void" } else { "" };
            if deps.is_empty() && inner.is_function() {
                hoisted.push_str(&format!("const {var}{type_ann} = {expr_txt};{}", self.nl));
            } else {
                need_use_callback = true;
                if !before_stmt.is_empty() {
                    before_stmt.push_str(self.nl);
                    before_stmt.push_str(indent);
                }
                before_stmt.push_str(&format!("const {var}{type_ann} = useCallback({expr_txt}, [{}]);", deps.join(", ")));
            }
            edits.push((expr.span().start, expr.span().end, var));
        }

        if edits.is_empty() {
            return;
        }
        if !hoisted.is_empty()
            && let Some(comp_span) = self.top_level_decl_span(comp_id)
        {
            hoisted.push_str(self.nl);
            edits.push((comp_span.start, comp_span.start, hoisted));
        }
        if !before_stmt.is_empty() {
            edits.push(self.insert_before_stmt(stmt_span, &before_stmt));
        }
        if need_use_callback && let Some(imp) = self.ensure_named_import("react", "useCallback") {
            edits.push(imp);
        }
        self.push_candidate(
            out,
            "stabilize-store-args",
            format!("stabilize `useSyncExternalStore` arguments at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 9. `unstable-nested-component` (P1)
    fn fix_unstable_nested_component(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(nested_node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::Function(_) | AstKind::VariableDeclaration(_) | AstKind::VariableDeclarator(_))
        }) else {
            return;
        };
        let Some((stmt_id, stmt_span)) = self.enclosing_statement(nested_node.id()) else { return };
        let Some(parent_comp) = self.enclosing_function(stmt_id) else { return };
        let Some(deps) = self.captured_component_deps(stmt_span, parent_comp) else { return };
        if !deps.is_empty() {
            return;
        }
        let Some(comp_top_span) = self.top_level_decl_span(parent_comp) else { return };
        let nested_txt = dedent_block(self.slice(stmt_span), self.stmt_indent(stmt_span), self.nl);
        let (rm_s, rm_e) = statement_deletion_bounds(self.text(), stmt_span.start as usize, stmt_span.end as usize);
        self.push_candidate(
            out,
            "hoist-nested-component",
            format!("hoist zero-capture nested component to module scope at {}:{}", self.cx.path, target.line),
            vec![
                (comp_top_span.start, comp_top_span.start, format!("{nested_txt}{}{}", self.nl, self.nl)),
                (rm_s as u32, rm_e as u32, String::new()),
            ],
            false,
        );
    }

    /// 10. `derived-state-effect` (P2)
    fn fix_derived_state_effect(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if callee_name(&c.callee) == Some("useEffect")),
        ) else {
            return;
        };
        let AstKind::CallExpression(effect_call) = call_node.kind() else { return };
        let Some(Expression::ArrowFunctionExpression(cb)) =
            effect_call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        else {
            return;
        };
        let (prep_stmts, set_expr) = match &cb.body {
            ArrowFunctionBody::FunctionBody(b) => {
                let Some((Statement::ExpressionStatement(last), before)) = b.statements.split_last() else { return };
                (before, &last.expression)
            }
            _ => (&[][..], cb.body.as_expression().unwrap()),
        };
        let Expression::CallExpression(set_call) = set_expr.get_inner_expression() else { return };
        let Expression::Identifier(setter_ref) = set_call.callee.get_inner_expression() else { return };
        let Some(derived_arg) = set_call.arguments.first().and_then(Argument::as_expression) else { return };
        let Some(setter_sym) = setter_ref.reference_id.get().and_then(|r| self.semantic.scoping().get_reference(r).symbol_id()) else {
            return;
        };
        // Only collapse when `setX` is called nowhere else in the component!
        let setter_refs: Vec<_> = self.semantic.scoping().get_resolved_references(setter_sym).collect();
        if setter_refs.len() != 1 {
            return;
        }
        let setter_decl = self.semantic.scoping().symbol_declaration(setter_sym);
        let state_var_decl = self.ancestors(setter_decl).find(|(_, k)| matches!(k, AstKind::VariableDeclaration(_)));
        let Some((_, AstKind::VariableDeclaration(state_decl))) = state_var_decl else { return };
        let [d] = state_decl.declarations.as_slice() else { return };
        let BindingPattern::ArrayPattern(arr) = &d.id else { return };
        let Some(state_name) =
            arr.elements.first().and_then(|e| e.as_binding_pattern()?.get_binding_identifier()).map(|id| id.name.as_str())
        else {
            return;
        };
        let Some((_, effect_stmt_span)) = self.enclosing_statement(call_node.id()) else { return };

        let derived_txt = self.slice(derived_arg.span()).trim();
        let replacement = if prep_stmts.is_empty() {
            format!("const {state_name} = {derived_txt};")
        } else {
            let deps_txt = effect_call.arguments.get(1).map_or("[]", |a| self.slice(a.span()).trim());
            let prep: String =
                prep_stmts.iter().map(|s| format!("  {};{}", self.slice(s.span()).trim().trim_end_matches(';'), self.nl)).collect();
            format!(
                "const {state_name} = useMemo(() => {{{}{prep}  return {derived_txt};{}{indent}}}, {deps_txt});",
                self.nl,
                self.nl,
                indent = self.stmt_indent(state_decl.span)
            )
        };
        let (del_s, del_e) = statement_deletion_bounds(self.text(), effect_stmt_span.start as usize, effect_stmt_span.end as usize);
        let mut edits = vec![(state_decl.span.start, state_decl.span.end, replacement), (del_s as u32, del_e as u32, String::new())];
        if !prep_stmts.is_empty()
            && let Some(imp) = self.ensure_named_import("react", "useMemo")
        {
            edits.push(imp);
        }
        // Clean up unused `useEffect` / `useState` specifiers in one edit if no remaining call exists.
        let removed_spans = [state_decl.span, effect_stmt_span];
        if let Some(imp_edit) = self.prune_unused_import_specifiers("react", &["useEffect", "useState"], &removed_spans)
            && !edits.iter().any(|(s, e, _)| *s < imp_edit.1 && imp_edit.0 < *e)
        {
            edits.push(imp_edit);
        }
        self.push_candidate(
            out,
            "collapse-derived-state-effect",
            format!("derive `{state_name}` during render instead of `useState` + `useEffect` at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    fn prune_unused_import_specifiers(&self, module_src: &str, names: &[&str], removed_spans: &[AstSpan]) -> Option<RawEdit> {
        let scoping = self.semantic.scoping();
        for node in self.nodes() {
            let AstKind::ImportDeclaration(decl) = node.kind() else { continue };
            if decl.source.value.as_str() != Some(module_src) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            let mut drop_indices: BTreeSet<usize> = BTreeSet::new();
            let mut named_spans: Vec<(usize, AstSpan)> = Vec::new();
            for (idx, spec) in specs.iter().enumerate() {
                if let ImportDeclarationSpecifier::ImportSpecifier(sp) = spec {
                    named_spans.push((idx, sp.span));
                    if names.contains(&sp.imported.name().as_str())
                        && let Some(sym) = sp.local.symbol_id.get()
                    {
                        let still_used = scoping.get_resolved_references(sym).any(|r| {
                            let rs = self.semantic.nodes().kind(r.node_id()).span();
                            !removed_spans.iter().any(|rem| rem.contains_inclusive(rs))
                        });
                        if !still_used {
                            drop_indices.insert(idx);
                        }
                    }
                }
            }
            if drop_indices.is_empty() {
                return None;
            }
            if drop_indices.len() == specs.len() {
                let (ds, de) = statement_deletion_bounds(self.text(), decl.span.start as usize, decl.span.end as usize);
                return Some((ds as u32, de as u32, String::new()));
            }
            let kept: Vec<&str> =
                named_spans.iter().filter(|(idx, _)| !drop_indices.contains(idx)).map(|(_, sp)| self.slice(*sp).trim()).collect();
            let first_s = named_spans.first()?.1.start;
            let last_e = named_spans.last()?.1.end;
            return Some((first_s, last_e, kept.join(", ")));
        }
        None
    }

    /// 11. `dropped-disposer` (P2)
    fn fix_dropped_disposer(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let Some((_, stmt_span)) = self.enclosing_statement(call_node.id()) else { return };
        let dispose = self.fresh("dispose");

        if let Some((_, _, effect_fn)) = self.enclosing_effect(call_node.id()) {
            if let Some(cleanup) = self.effect_cleanup_edit(effect_fn, &format!("{dispose}();")) {
                self.push_candidate(
                    out,
                    "disposer-effect-cleanup",
                    format!("capture `{dispose}` and call it in effect cleanup at {}:{}", self.cx.path, target.line),
                    vec![(stmt_span.start, stmt_span.start, format!("const {dispose} = ")), cleanup],
                    false,
                );
            }
            return;
        }

        // Outside effect: wrap subsequent statements in `try/finally` or return the disposer.
        if let Some(wrap_edit) = self.wrap_following_in_try_finally(call_node.id(), stmt_span, Some(&dispose), &format!("{dispose}();")) {
            self.push_candidate(
                out,
                "disposer-try-finally",
                format!("capture `{dispose}` and release in `finally` at {}:{}", self.cx.path, target.line),
                wrap_edit,
                false,
            );
            return;
        }
        self.push_candidate(
            out,
            "return-disposer",
            format!("return disposer function instead of discarding it at {}:{}", self.cx.path, target.line),
            vec![(stmt_span.start, stmt_span.start, "return ".to_string())],
            false,
        );
    }

    /// 12. `uncleaned-resource` (P2)
    fn fix_uncleaned_resource(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(effect_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if matches!(callee_name(&c.callee), Some("useEffect" | "useLayoutEffect"))),
        ) else {
            return;
        };
        let AstKind::CallExpression(effect_call) = effect_node.kind() else { return };
        let effect_fn_id = match effect_call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) => f.node_id.get(),
            Some(Expression::FunctionExpression(f)) => f.node_id.get(),
            _ => return,
        };
        let Some(&(acq_s, acq_e, _)) = target.hints.first() else { return };
        let Some(acq_node) = self.find_overlapping(acq_s, acq_e, |k| matches!(k, AstKind::CallExpression(_) | AstKind::NewExpression(_)))
        else {
            return;
        };
        let Some((_, stmt_span)) = self.enclosing_statement(acq_node.id()) else { return };

        // Check if acquisition is already bound to a local variable.
        let existing_var = self.ancestors(acq_node.id()).take(3).find_map(|(_, k)| match k {
            AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| id.name.as_str().to_string()),
            _ => None,
        });

        match acq_node.kind() {
            AstKind::CallExpression(c) => {
                let Some(method) = callee_name(&c.callee) else { return };
                match method {
                    "setInterval" | "setTimeout" => {
                        let clear_fn = if method == "setInterval" { "clearInterval" } else { "clearTimeout" };
                        let (var, bind_edit) = match existing_var {
                            Some(v) => (v, None),
                            None => {
                                let v = self.fresh("timerId");
                                (v.clone(), Some((stmt_span.start, stmt_span.start, format!("const {v} = "))))
                            }
                        };
                        if let Some(cleanup) = self.effect_cleanup_edit(effect_fn_id, &format!("{clear_fn}({var});")) {
                            let mut edits = Vec::new();
                            if let Some(be) = bind_edit {
                                edits.push(be);
                            }
                            edits.push(cleanup);
                            self.push_candidate(
                                out,
                                "uncleaned-timer-effect-cleanup",
                                format!("clear `{method}` handle `{var}` in effect cleanup at {}:{}", self.cx.path, target.line),
                                edits,
                                false,
                            );
                        }
                    }
                    "addEventListener" | "on" | "addListener" => {
                        let Expression::StaticMemberExpression(callee) = &c.callee else { return };
                        let Some(ev_arg) = c.arguments.first().and_then(Argument::as_expression) else { return };
                        let Some(handler_arg) = c.arguments.get(1).and_then(Argument::as_expression) else { return };
                        let remove_fn = if method == "addEventListener" { "removeEventListener" } else { "off" };
                        let target_txt = self.slice(callee.object.span()).trim();
                        let ev_txt = self.slice(ev_arg.span()).trim();
                        let (handler_ref, hoist_edits) = if handler_arg.get_inner_expression().is_function() {
                            let name = self.fresh("onEvent");
                            let htxt = self.slice(handler_arg.span()).trim();
                            (
                                name.clone(),
                                vec![
                                    self.insert_before_stmt(stmt_span, &format!("const {name} = {htxt};")),
                                    (handler_arg.span().start, handler_arg.span().end, name),
                                ],
                            )
                        } else {
                            (self.slice(handler_arg.span()).trim().to_string(), Vec::new())
                        };
                        let remove_stmt = format!("{target_txt}.{remove_fn}({ev_txt}, {handler_ref});");
                        if let Some(cleanup) = self.effect_cleanup_edit(effect_fn_id, &remove_stmt) {
                            let mut edits = hoist_edits;
                            edits.push(cleanup);
                            self.push_candidate(
                                out,
                                "uncleaned-listener-effect-cleanup",
                                format!("remove listener in effect cleanup at {}:{}", self.cx.path, target.line),
                                edits,
                                false,
                            );
                        }
                    }
                    _ => {
                        let (var, bind_edit) = match existing_var {
                            Some(v) => (v, None),
                            None => {
                                let v = self.fresh("unsubscribe");
                                (v.clone(), Some((stmt_span.start, stmt_span.start, format!("const {v} = "))))
                            }
                        };
                        if let Some(cleanup) = self.effect_cleanup_edit(effect_fn_id, &format!("{var}();")) {
                            let mut edits = Vec::new();
                            if let Some(be) = bind_edit {
                                edits.push(be);
                            }
                            edits.push(cleanup);
                            self.push_candidate(
                                out,
                                "uncleaned-subscription-effect-cleanup",
                                format!("clean up `{method}` subscription in effect cleanup at {}:{}", self.cx.path, target.line),
                                edits,
                                false,
                            );
                        }
                    }
                }
            }
            AstKind::NewExpression(n) => {
                let ctor = callee_name(&n.callee).unwrap_or("resource");
                let release_call = if ctor.ends_with("Observer") { "disconnect" } else { "close" };
                let (var, bind_edit) = match existing_var {
                    Some(v) => (v, None),
                    None => {
                        let v = self.fresh("resource");
                        (v.clone(), Some((stmt_span.start, stmt_span.start, format!("const {v} = "))))
                    }
                };
                if let Some(cleanup) = self.effect_cleanup_edit(effect_fn_id, &format!("{var}.{release_call}();")) {
                    let mut edits = Vec::new();
                    if let Some(be) = bind_edit {
                        edits.push(be);
                    }
                    edits.push(cleanup);
                    self.push_candidate(
                        out,
                        "uncleaned-handle-effect-cleanup",
                        format!("call `{var}.{release_call}()` in effect cleanup at {}:{}", self.cx.path, target.line),
                        edits,
                        false,
                    );
                }
            }
            _ => {}
        }
    }

    /// 13. `resource-leak-on-error-path` (P2)
    fn fix_resource_leak_on_error_path(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        // Trace last step points to the normal-path release statement.
        let Some(acq_node) = self.find_overlapping(target.start, target.end, |k| {
            matches!(k, AstKind::VariableDeclarator(_) | AstKind::CallExpression(_) | AstKind::AwaitExpression(_))
        }) else {
            return;
        };
        let Some((acq_stmt_id, acq_stmt_span)) = self.enclosing_statement(acq_node.id()) else { return };
        let release_hint = target.hints.iter().rev().find(|(_, _, note)| note.contains("released here"));
        let Some(&(rel_s, rel_e, _)) = release_hint else { return };
        let Some(rel_node) = self.find_overlapping(rel_s, rel_e, |k| matches!(k, AstKind::CallExpression(_) | AstKind::AwaitExpression(_)))
        else {
            return;
        };
        let Some((rel_stmt_id, rel_stmt_span)) = self.enclosing_statement(rel_node.id()) else { return };
        if rel_stmt_id == acq_stmt_id || rel_stmt_span.start <= acq_stmt_span.end {
            return;
        }
        // Ensure both statements share the same enclosing block.
        let Some(block_stmts) = self.sibling_statements_of(acq_stmt_id) else { return };
        let Some(acq_idx) = block_stmts.iter().position(|s| s.span() == acq_stmt_span) else { return };
        let Some(rel_idx) = block_stmts.iter().position(|s| s.span() == rel_stmt_span) else { return };
        if rel_idx <= acq_idx + 1 {
            return;
        }
        let middle = &block_stmts[acq_idx + 1..rel_idx];
        // Safe to wrap if middle statements don't declare variables read after `rel_idx`.
        let after_start = block_stmts.get(rel_idx + 1).map(|s| s.span().start);
        if let Some(after_s) = after_start {
            let middle_span = AstSpan::new(middle[0].span().start, middle.last().unwrap().span().end);
            if self.decl_read_after(middle_span, after_s) {
                return;
            }
        }
        let indent = self.stmt_indent(acq_stmt_span);
        let rel_txt = self.slice(rel_stmt_span).trim();
        let mut try_body = String::new();
        for stmt in middle {
            try_body.push_str(&format!("{indent}  {}{}", self.slice(stmt.span()).trim(), self.nl));
        }
        let wrapped = format!("try {{{}{try_body}{indent}}} finally {{{}{indent}  {rel_txt}{}{indent}}}", self.nl, self.nl, self.nl);
        let replace_start = middle[0].span().start;
        let replace_end = rel_stmt_span.end;
        self.push_candidate(
            out,
            "wrap-resource-try-finally",
            format!("wrap acquired resource usage in `try/finally` so release runs on throw at {}:{}", self.cx.path, target.line),
            vec![(replace_start, replace_end, wrapped)],
            false,
        );
    }

    /// 14. `unreleased-reader` (P3)
    fn fix_unreleased_reader(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(decl_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::VariableDeclarator(_))) else {
            return;
        };
        let AstKind::VariableDeclarator(decl) = decl_node.kind() else { return };
        let Some(Expression::CallExpression(call)) = decl.init.as_ref().map(Expression::get_inner_expression) else { return };
        let Some(method) = callee_name(&call.callee) else { return };
        let Some((stmt_id, stmt_span)) = self.enclosing_statement(decl_node.id()) else { return };

        let leaked_name = extract_backticked_ident(target.message).or_else(|| decl.id.get_binding_identifier().map(|id| id.name.as_str()));
        let Some(name) = leaked_name else { return };

        let release_stmt = match method {
            "getReader" => format!("{name}.releaseLock();"),
            "tee" => format!("void {name}.cancel();"),
            "clone" => format!("void {name}.body?.cancel();"),
            _ => return,
        };
        if let Some(edits) = self.wrap_following_in_try_finally(stmt_id, stmt_span, None, &release_stmt) {
            self.push_candidate(
                out,
                "release-reader-try-finally",
                format!("release `{name}` from `{method}()` in `finally` at {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }
    }

    fn wrap_following_in_try_finally(
        &self,
        stmt_id: NodeId,
        stmt_span: AstSpan,
        bind_var: Option<&str>,
        finally_stmt: &str,
    ) -> Option<Vec<RawEdit>> {
        let siblings = self.sibling_statements_of(stmt_id)?;
        let idx = siblings.iter().position(|s| s.span() == stmt_span)?;
        let following = &siblings[idx + 1..];
        if following.is_empty() {
            return None;
        }
        let indent = self.stmt_indent(stmt_span);
        let mut try_body = String::new();
        for stmt in following {
            let txt = self.slice(stmt.span()).trim();
            // Skip duplicate trailing release call identical to `finally_stmt`.
            if txt == finally_stmt || txt.trim_end_matches(';') == finally_stmt.trim_end_matches(';') {
                continue;
            }
            for (li, line) in txt.lines().enumerate() {
                if li == 0 {
                    try_body.push_str(&format!("{indent}  {line}{}", self.nl));
                } else {
                    try_body.push_str(&format!("  {line}{}", self.nl));
                }
            }
        }
        if try_body.is_empty() {
            return None;
        }
        let wrapped = format!("try {{{}{try_body}{indent}}} finally {{{}{indent}  {finally_stmt}{}{indent}}}", self.nl, self.nl, self.nl);
        let mut edits = Vec::new();
        if let Some(var) = bind_var {
            edits.push((stmt_span.start, stmt_span.start, format!("const {var} = ")));
        }
        edits.push((following[0].span().start, following.last().unwrap().span().end, wrapped));
        Some(edits)
    }

    fn sibling_statements_of(&self, stmt_id: NodeId) -> Option<&'s [Statement<'s>]> {
        let (_, parent_kind) = self.parent(stmt_id);
        match parent_kind {
            AstKind::BlockStatement(b) => Some(&b.body),
            AstKind::FunctionBody(b) => Some(&b.statements),
            AstKind::Program(p) => Some(&p.body),
            _ => None,
        }
    }

    fn decl_read_after(&self, region: AstSpan, after_pos: u32) -> bool {
        let scoping = self.semantic.scoping();
        for node in self.nodes() {
            if !region.contains_inclusive(node.span()) {
                continue;
            }
            if let AstKind::BindingIdentifier(id) = node.kind()
                && let Some(sym) = id.symbol_id.get()
                && scoping.get_resolved_references(sym).any(|r| self.semantic.nodes().kind(r.node_id()).span().start >= after_pos)
            {
                return true;
            }
        }
        false
    }

    /// 15. `missing-abort-propagation` (P2)
    fn fix_missing_abort_propagation(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Some(fn_id) = self.enclosing_function(call_node.id()) else { return };
        let Some(signal_expr) = self.find_signal_in_scope(fn_id) else { return };

        if callee_name(&call.callee) == Some("fetch") {
            if let Some(edit) = self.add_signal_to_fetch(call, &signal_expr) {
                self.push_candidate(
                    out,
                    "forward-signal-to-fetch",
                    format!("forward `{signal_expr}` to `fetch` at {}:{}", self.cx.path, target.line),
                    vec![edit],
                    false,
                );
            }
            return;
        }

        // Internal callee accepting options object or signal param: tournament `{ signal }` vs direct `signal`.
        let prop = if signal_expr == "signal" { "signal".to_string() } else { format!("signal: {signal_expr}") };
        if let Some(last) = call.arguments.last()
            && let Some(Expression::ObjectExpression(obj)) = last.as_expression().map(Expression::get_inner_expression)
        {
            let close = obj.span.end.saturating_sub(1);
            let sep = if obj.properties.is_empty() { "" } else { ", " };
            self.push_candidate(
                out,
                "forward-signal-in-options",
                format!("forward `{signal_expr}` in options object at {}:{}", self.cx.path, target.line),
                vec![(close, close, format!("{sep}{prop}"))],
                false,
            );
            return;
        }
        let close = call.span.end.saturating_sub(1);
        let sep = if call.arguments.is_empty() { "" } else { ", " };
        self.push_candidate(
            out,
            "forward-signal-options-arg",
            format!("forward `{{ {prop} }}` to call at {}:{}", self.cx.path, target.line),
            vec![(close, close, format!("{sep}{{ {prop} }}"))],
            false,
        );
        self.push_candidate(
            out,
            "forward-signal-direct-arg",
            format!("forward `{signal_expr}` directly to call at {}:{}", self.cx.path, target.line),
            vec![(close, close, format!("{sep}{signal_expr}"))],
            false,
        );
    }

    /// 16. `stale-state-in-deferred-callback` (P2)
    fn fix_stale_state_in_deferred_callback(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Some(arg0) = call.arguments.first().and_then(Argument::as_expression) else { return };
        let arg_span = arg0.span();

        // Extract state cell name from message: `` `setCount` is given `count` in ... ``
        let state_name = extract_nth_backticked(target.message, 1);
        let Some(state_name) = state_name else { return };
        let prev = self.fresh("prev");

        // Replace only resolved identifier references matching `state_name` inside `arg_span`.
        let mut refs: Vec<(u32, u32)> = Vec::new();
        for node in self.nodes() {
            if !arg_span.contains_inclusive(node.span()) {
                continue;
            }
            if let AstKind::IdentifierReference(ident) = node.kind()
                && ident.name.as_str() == state_name
            {
                refs.push((ident.span.start, ident.span.end));
            }
        }
        if refs.is_empty() {
            return;
        }
        refs.sort_by_key(|&(s, e)| (s, e));
        let arg_txt = self.slice(arg_span);
        let mut body = String::with_capacity(arg_txt.len() + 16);
        let mut cur = 0usize;
        for (rs, re) in refs {
            let rel_s = (rs - arg_span.start) as usize;
            let rel_e = (re - arg_span.start) as usize;
            if rel_s < cur || rel_e > arg_txt.len() {
                continue;
            }
            body.push_str(&arg_txt[cur..rel_s]);
            body.push_str(&prev);
            cur = rel_e;
        }
        body.push_str(&arg_txt[cur..]);
        let wrapped = if body.trim_start().starts_with('{') { format!("({prev}) => ({body})") } else { format!("({prev}) => {body}") };
        self.push_candidate(
            out,
            "functional-state-updater",
            format!("use functional updater `({prev}) => ...` for stale `{state_name}` at {}:{}", self.cx.path, target.line),
            vec![(arg_span.start, arg_span.end, wrapped)],
            false,
        );
    }

    /// 17. `stream-pipe-unhandled-error` (P3 Tournament)
    fn fix_stream_pipe_unhandled_error(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return;
        };
        let AstKind::CallExpression(call) = call_node.kind() else { return };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { return };
        if member.property.name != "pipe" {
            return;
        }
        let Some(dst_arg) = call.arguments.first().and_then(Argument::as_expression) else { return };
        let src_txt = self.slice(member.object.span()).trim();
        let dst_txt = self.slice(dst_arg.span()).trim();
        let Some((_, stmt_span)) = self.enclosing_statement(call_node.id()) else { return };

        // Variant 1: forward errors via `.on('error', ...)` before `.pipe(dst)`.
        let err = self.fresh("err");
        let on_err = format!("{src_txt}.on('error', ({err}) => {dst_txt}.destroy({err}));");
        self.push_candidate(
            out,
            "stream-pipe-on-error",
            format!("attach `'error'` handler on `{src_txt}` before `.pipe({dst_txt})` at {}:{}", self.cx.path, target.line),
            vec![self.insert_before_stmt(stmt_span, &on_err)],
            false,
        );

        // Variant 2: when inside an `async` function, rewrite `src.pipe(dst)` -> `await pipeline(src, dst)`.
        if target.function.is_async {
            let mut edits = vec![(call.span.start, call.span.end, format!("await pipeline({src_txt}, {dst_txt})"))];
            if let Some(imp) = self.ensure_named_import("node:stream/promises", "pipeline") {
                edits.push(imp);
            }
            self.push_candidate(
                out,
                "stream-pipe-to-pipeline",
                format!("replace `{src_txt}.pipe({dst_txt})` with `await pipeline(...)` at {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }
    }

    /// 18. `overlapping-cleanup` (P2)
    fn fix_overlapping_cleanup(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(fn_node) = self.find_overlapping(target.start, target.end, is_fn_kind) else { return };
        let Some(subject_name) = extract_backticked_ident(target.message) else { return };
        let fn_span = fn_node.span();

        let mut cleanup_stmts: Vec<(AstSpan, Option<oxc_semantic::SymbolId>)> = Vec::new();
        let scoping = self.semantic.scoping();
        for node in self.nodes() {
            if !fn_span.contains_inclusive(node.span()) || self.enclosing_function(node.id()) != Some(fn_node.id()) {
                continue;
            }
            let AstKind::CallExpression(call) = node.kind() else { continue };
            let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
            let receiver = callee_chain(&callee.object).join(".").to_ascii_lowercase();
            let method = callee.property.name.as_str();
            let is_cleanup_reg =
                match method {
                    "register" if receiver.contains("registry") => true,
                    "set" if receiver.contains("weak") => true,
                    "addEventListener" => call.arguments.first().and_then(Argument::as_expression).is_some_and(
                        |e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("abort")),
                    ),
                    "push" => true,
                    _ => false,
                };
            if !is_cleanup_reg {
                continue;
            }
            let mentions_subject = call.arguments.iter().any(|a| {
                a.as_expression()
                    .is_some_and(|e| matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == subject_name))
            });
            if mentions_subject
                && let Some((_, stmt_span)) = self.enclosing_statement(node.id())
                && !cleanup_stmts.iter().any(|(s, _)| *s == stmt_span)
            {
                let recv_sym = match callee.object.get_inner_expression() {
                    Expression::Identifier(id) => id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()),
                    _ => None,
                };
                cleanup_stmts.push((stmt_span, recv_sym));
            }
        }
        if cleanup_stmts.len() >= 2 {
            // Keep the first canonical cleanup registration; delete redundant later ones and any
            // non-exported container declarations that become unused.
            let deleted_spans: Vec<AstSpan> = cleanup_stmts[1..].iter().map(|(s, _)| *s).collect();
            let mut edits = Vec::new();
            for &(redundant, recv_sym) in &cleanup_stmts[1..] {
                let (ds, de) = statement_deletion_bounds(self.text(), redundant.start as usize, redundant.end as usize);
                edits.push((ds as u32, de as u32, String::new()));
                if let Some(sym) = recv_sym {
                    let still_used = scoping.get_resolved_references(sym).any(|r| {
                        let rs = self.semantic.nodes().kind(r.node_id()).span();
                        !deleted_spans.iter().any(|del| del.contains_inclusive(rs))
                    });
                    if !still_used {
                        let decl_id = scoping.symbol_declaration(sym);
                        let is_exported = self
                            .ancestors(decl_id)
                            .take(3)
                            .any(|(_, k)| matches!(k, AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_)));
                        if !is_exported
                            && let Some((_, decl_stmt_span)) = self.enclosing_statement(decl_id)
                            && matches!(self.semantic.nodes().kind(self.enclosing_statement(decl_id).unwrap().0), AstKind::VariableDeclaration(v) if v.declarations.len() == 1)
                        {
                            let (dds, dde) =
                                statement_deletion_bounds(self.text(), decl_stmt_span.start as usize, decl_stmt_span.end as usize);
                            if !edits.iter().any(|(s, e, _)| *s < dde as u32 && (dds as u32) < *e) {
                                edits.push((dds as u32, dde as u32, String::new()));
                            }
                        }
                    }
                }
            }
            self.push_candidate(
                out,
                "deduplicate-overlapping-cleanup",
                format!("keep one canonical cleanup registration for `{subject_name}` at {}:{}", self.cx.path, target.line),
                edits,
                false,
            );
        }
    }

    /// 19. `reset-effect` (P2)
    fn fix_reset_effect(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(call_node) = self.find_overlapping(
            target.start,
            target.end,
            |k| matches!(k, AstKind::CallExpression(c) if matches!(callee_name(&c.callee), Some("useEffect" | "useLayoutEffect"))),
        ) else {
            return;
        };
        let AstKind::CallExpression(effect_call) = call_node.kind() else { return };
        let Some(deps_arg) = effect_call.arguments.get(1).and_then(Argument::as_expression) else { return };
        let Expression::ArrayExpression(deps_arr) = deps_arg.get_inner_expression() else { return };
        if deps_arr.elements.len() != 1 {
            return;
        }
        let Some(dep_expr) = deps_arr.elements[0].as_expression() else { return };
        let dep_txt = self.slice(dep_expr.span()).trim();
        let dep_ident: String = dep_txt.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        if dep_ident.is_empty() {
            return;
        }
        let cb = effect_call.arguments[0].as_expression().map(Expression::get_inner_expression);
        let body_stmts = match cb {
            Some(Expression::ArrowFunctionExpression(f)) => match &f.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    b.statements.iter().map(|s| self.slice(s.span()).trim().to_string()).collect::<Vec<_>>()
                }
                _ => vec![format!("{};", self.slice(f.body.span()).trim())],
            },
            _ => return,
        };
        if body_stmts.is_empty() {
            return;
        }
        let Some((_, effect_stmt_span)) = self.enclosing_statement(call_node.id()) else { return };
        let indent = self.stmt_indent(effect_stmt_span);
        let cap: String = dep_ident.chars().enumerate().map(|(i, c)| if i == 0 { c.to_ascii_uppercase() } else { c }).collect();
        let prev_name = self.fresh(&format!("prev{cap}"));
        let set_prev_name = self.fresh(&format!("setPrev{cap}"));
        let resets: String = body_stmts.iter().map(|s| format!("{indent}  {s}{}", self.nl)).collect();
        let replacement = format!(
            "const [{prev_name}, {set_prev_name}] = useState({dep_txt});{}{indent}if ({dep_txt} !== {prev_name}) {{{}{indent}  {set_prev_name}({dep_txt});{}{resets}{indent}}}",
            self.nl, self.nl, self.nl
        );
        let mut edits = vec![(effect_stmt_span.start, effect_stmt_span.end, replacement)];
        if let Some(imp) = self.ensure_named_import("react", "useState") {
            edits.push(imp);
        }
        if let Some(prune) = self.prune_unused_import_specifiers("react", &["useEffect"], &[effect_stmt_span])
            && !edits.iter().any(|(s, e, _)| *s < prune.1 && prune.0 < *e)
        {
            edits.push(prune);
        }
        self.push_candidate(
            out,
            "reset-effect-render-prev-prop",
            format!("reset state on `{dep_txt}` change during render instead of `useEffect` at {}:{}", self.cx.path, target.line),
            edits,
            false,
        );
    }

    /// 20. N14: `stream-highwatermark-backpressure-cap` (P2)
    fn fix_stream_backpressure_cap(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        if let Some(node) =
            self.find_overlapping(target.start, target.end, |k| matches!(k, AstKind::AssignmentExpression(_) | AstKind::CallExpression(_)))
        {
            self.guard_staging_buffer_node(node, target.line, out);
        }
    }

    fn scan_stream_backpressure_caps(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for node in self.nodes() {
            if matches!(node.kind(), AstKind::AssignmentExpression(_) | AstKind::CallExpression(_)) {
                let line = self.text()[..node.span().start as usize].bytes().filter(|&b| b == b'\n').count() as u32 + 1;
                self.guard_staging_buffer_node(node, line, &mut out);
            }
        }
        out
    }

    fn guard_staging_buffer_node(&self, node: &'s AstNode<'s>, line: u32, out: &mut Vec<RewriteCandidate>) {
        let Some(fn_id) = self.enclosing_function(node.id()) else { return };
        let fn_span = self.semantic.nodes().kind(fn_id).span();
        let fn_txt = self.slice(fn_span);
        if fn_txt.contains("HIGH_WATER_MARK") || fn_txt.contains("highWaterMark") {
            return;
        }
        let buf_expr = match node.kind() {
            AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Addition => {
                let lhs = self.slice(a.left.span()).trim();
                let rhs = self.slice(a.right.span()).trim();
                (looks_like_staging_buffer(lhs) && looks_like_stream_chunk(rhs)).then_some(lhs.to_string())
            }
            AstKind::CallExpression(c) => {
                if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                    && m.property.name == "push"
                    && let Some(arg0) = c.arguments.first().and_then(Argument::as_expression)
                {
                    let recv = self.slice(m.object.span()).trim();
                    let arg = self.slice(arg0.span()).trim();
                    (looks_like_staging_buffer(recv) && looks_like_stream_chunk(arg)).then_some(recv.to_string())
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(buf) = buf_expr else { return };
        let Some((_, stmt_span)) = self.enclosing_statement(node.id()) else { return };

        let mut edits = Vec::new();
        if !contains_ident(self.text(), "HIGH_WATER_MARK") {
            let pos = header_insert_offset(self.text()) as u32;
            edits.push((pos, pos, format!("const HIGH_WATER_MARK = 65_536;{}", self.nl)));
        }
        let guard = format!("if ({buf}.length >= HIGH_WATER_MARK) throw new Error('Stream staging buffer exceeded HIGH_WATER_MARK');");
        edits.push(self.insert_before_stmt(stmt_span, &guard));
        self.push_candidate(
            out,
            "cap-stream-highwatermark",
            format!("enforce `HIGH_WATER_MARK` backpressure cap on `{buf}` at {}:{}", self.cx.path, line),
            edits,
            false,
        );
    }

    fn fix_mismatched_timer_cleanup(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_exact(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else { return };
        let AstKind::CallExpression(call) = node.kind() else { return };
        let (span, replacement) = match call.callee.get_inner_expression() {
            Expression::Identifier(id) if id.name == "clearInterval" => (id.span, "clearTimeout"),
            Expression::Identifier(id) if id.name == "clearTimeout" => (id.span, "clearInterval"),
            Expression::StaticMemberExpression(m) if m.property.name == "clearInterval" => (m.property.span, "clearTimeout"),
            Expression::StaticMemberExpression(m) if m.property.name == "clearTimeout" => (m.property.span, "clearInterval"),
            _ => return,
        };
        let line = target.line;
        self.push_candidate(
            out,
            "match-timer-cleanup",
            format!("use `{replacement}` to match timer creation at {}:{}", self.cx.path, line),
            vec![(span.start, span.end, replacement.to_string())],
            false,
        );
    }

    fn fix_set_cookie_header_overwrite(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_exact(target.start, target.end, |k| matches!(k, AstKind::CallExpression(_))) else { return };
        let AstKind::CallExpression(call) = node.kind() else { return };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return };
        if m.property.name != "set" {
            return;
        }
        let line = target.line;
        self.push_candidate(
            out,
            "append-set-cookie",
            format!("use `.append('set-cookie', …)` to preserve prior cookies at {}:{}", self.cx.path, line),
            vec![(m.property.span.start, m.property.span.end, "append".to_string())],
            false,
        );
    }

    fn fix_falsy_cache_lookup(&self, target: &SafetyTarget<'_>, out: &mut Vec<RewriteCandidate>) {
        let Some(node) = self.find_exact(target.start, target.end, |k| matches!(k, AstKind::IfStatement(_))) else { return };
        let AstKind::IfStatement(ifs) = node.kind() else { return };
        let Expression::UnaryExpression(u) = ifs.test.get_inner_expression() else { return };
        if u.operator != UnaryOperator::LogicalNot {
            return;
        }
        let arg_src = self.slice(u.argument.span()).trim();
        let line = target.line;
        self.push_candidate(
            out,
            "strict-cache-undefined-check",
            format!("check `{arg_src} === undefined` so cached falsy values stay cached at {}:{}", self.cx.path, line),
            vec![(u.span.start, u.span.end, format!("{arg_src} === undefined"))],
            false,
        );
    }

    fn top_level_decl_span(&self, fn_id: NodeId) -> Option<AstSpan> {
        let mut top = self.semantic.nodes().kind(fn_id).span();
        for (_, kind) in self.ancestors(fn_id) {
            match kind {
                AstKind::ExportNamedDeclaration(e) => {
                    top = e.span;
                    break;
                }
                AstKind::ExportDefaultDeclaration(e) => {
                    top = e.span;
                    break;
                }
                AstKind::VariableDeclaration(v) => top = v.span,
                AstKind::Program(_) => break,
                _ => {}
            }
        }
        let ls = line_start(self.text(), top.start as usize) as u32;
        Some(AstSpan::new(ls, top.end))
    }
}

// =========================================================================
// Pure AST & String Utilities
// =========================================================================

fn is_fn_kind(kind: &AstKind<'_>) -> bool {
    matches!(kind, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
}

fn is_stmt_kind(kind: &AstKind<'_>) -> bool {
    matches!(
        kind,
        AstKind::ExpressionStatement(_)
            | AstKind::VariableDeclaration(_)
            | AstKind::ReturnStatement(_)
            | AstKind::ThrowStatement(_)
            | AstKind::IfStatement(_)
            | AstKind::TryStatement(_)
            | AstKind::SwitchStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::Function(_)
            | AstKind::BreakStatement(_)
            | AstKind::ContinueStatement(_)
    )
}

fn is_relational(op: BinaryOperator) -> bool {
    matches!(op, BinaryOperator::LessThan | BinaryOperator::LessEqualThan | BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan)
}

fn callee_name<'a>(callee: &'a Expression<'a>) -> Option<&'a str> {
    match callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    }
}

fn callee_chain<'a>(expr: &'a Expression<'a>) -> Vec<&'a str> {
    let mut parts = Vec::new();
    let mut cur = expr.get_inner_expression();
    loop {
        match cur {
            Expression::StaticMemberExpression(m) => {
                parts.push(m.property.name.as_str());
                cur = m.object.get_inner_expression();
            }
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::StaticMemberExpression(m) => {
                    parts.push(m.property.name.as_str());
                    cur = m.object.get_inner_expression();
                }
                _ => break,
            },
            Expression::Identifier(id) => {
                parts.push(id.name.as_str());
                break;
            }
            _ => break,
        }
    }
    parts.reverse();
    parts
}

fn key_name<'a>(key: &'a PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn stmt_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => stmts_always_exit(&b.body),
        Statement::IfStatement(i) => i.alternate.as_ref().is_some_and(|a| stmt_exits(&i.consequent) && stmt_exits(a)),
        _ => false,
    }
}

fn stmts_always_exit(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_exits)
}

fn collect_add_parts<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    if let Expression::BinaryExpression(b) = expr.get_inner_expression()
        && b.operator == BinaryOperator::Addition
    {
        collect_add_parts(&b.left, out);
        collect_add_parts(&b.right, out);
    } else {
        out.push(expr);
    }
}

fn push_static_shell_words(chunk: &str, bin: &mut Option<String>, tokens: &mut Vec<String>) -> bool {
    for word in chunk.split_whitespace() {
        if word.contains(['|', '&', ';', '>', '<', '`', '$']) {
            return false;
        }
        if bin.is_none() {
            *bin = Some(word.to_string());
        } else {
            tokens.push(format!("'{}'", word.replace('\'', "\\'")));
        }
    }
    true
}

fn parse_missing_switch_cases(message: &str) -> Vec<String> {
    let Some((_, tail)) = message.split_once("not matched:").or_else(|| message.split_once("missing:")) else {
        return Vec::new();
    };
    let mut cases = Vec::new();
    for raw in tail.split('|').flat_map(|p| p.split(',')) {
        let tok = raw.trim().trim_end_matches('.');
        if tok.is_empty() || tok == "default" {
            continue;
        }
        if (tok.starts_with('"') && tok.ends_with('"'))
            || (tok.starts_with('\'') && tok.ends_with('\''))
            || tok.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
        {
            cases.push(tok.to_string());
        }
    }
    cases
}

fn extract_backticked_ident(message: &str) -> Option<&str> {
    extract_nth_backticked(message, 0)
}

fn extract_nth_backticked(message: &str, index: usize) -> Option<&str> {
    let mut rest = message;
    for i in 0..=index {
        let (_, after) = rest.split_once('`')?;
        let (ident, next) = after.split_once('`')?;
        if i == index {
            return Some(ident);
        }
        rest = next;
    }
    None
}

fn dedent_block(text: &str, indent: &str, nl: &str) -> String {
    text.lines().map(|l| l.strip_prefix(indent).unwrap_or(l)).collect::<Vec<_>>().join(nl)
}

fn looks_like_url_ident(expr: &str) -> bool {
    let lower = expr.to_ascii_lowercase();
    ["url", "uri", "dsn", "endpoint", "connectionstring", "connstr", "redis", "broker"].iter().any(|kw| lower.contains(kw))
}

fn redact_literal_url_creds(text: &str) -> Option<String> {
    let scheme_pos = text.find("://")?;
    let after_scheme = &text[scheme_pos + 3..];
    let at_pos = after_scheme.find('@')?;
    let userinfo = &after_scheme[..at_pos];
    if userinfo.is_empty() || userinfo == "***" || userinfo.contains('/') || userinfo.contains(' ') {
        return None;
    }
    let mut out = String::with_capacity(text.len());
    out.push_str(&text[..scheme_pos + 3]);
    out.push_str("***");
    out.push_str(&after_scheme[at_pos..]);
    Some(out)
}

fn looks_like_staging_buffer(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    ["pending", "staged", "buffer", "chunks", "queue", "backlog"].iter().any(|kw| lower.contains(kw))
}

fn looks_like_stream_chunk(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    ["chunk", "data", "bytes", "buf", "piece", "slice", "line"].iter().any(|kw| lower.contains(kw))
}

fn checked_subject<'a>(test: &Expression<'_>, src: &'a str) -> Option<&'a str> {
    match test.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => checked_subject(&u.argument, src),
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::Equality | BinaryOperator::Inequality | BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
            ) =>
        {
            let l = src[b.left.span().start as usize..b.left.span().end as usize].trim();
            let r = src[b.right.span().start as usize..b.right.span().end as usize].trim();
            if matches!(r, "null" | "undefined" | "true" | "false") {
                Some(l)
            } else if matches!(l, "null" | "undefined" | "true" | "false") {
                Some(r)
            } else {
                None
            }
        }
        e @ (Expression::StaticMemberExpression(_) | Expression::Identifier(_)) => {
            Some(src[e.span().start as usize..e.span().end as usize].trim())
        }
        _ => None,
    }
}

fn negate_condition_text(test: &Expression<'_>, src: &str) -> String {
    match test.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            src[u.argument.span().start as usize..u.argument.span().end as usize].trim().to_string()
        }
        Expression::BinaryExpression(b) => {
            let l = src[b.left.span().start as usize..b.left.span().end as usize].trim();
            let r = src[b.right.span().start as usize..b.right.span().end as usize].trim();
            let flipped = match b.operator {
                BinaryOperator::Equality => Some("!="),
                BinaryOperator::Inequality => Some("=="),
                BinaryOperator::StrictEquality => Some("!=="),
                BinaryOperator::StrictInequality => Some("==="),
                _ => None,
            };
            if let Some(op) = flipped {
                format!("{l} {op} {r}")
            } else {
                format!("!({})", src[b.span.start as usize..b.span.end as usize].trim())
            }
        }
        other => {
            let txt = src[other.span().start as usize..other.span().end as usize].trim();
            if matches!(other, Expression::Identifier(_) | Expression::StaticMemberExpression(_)) {
                format!("!{txt}")
            } else {
                format!("!({txt})")
            }
        }
    }
}

fn expr_plausibly_numeric_for_plus(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::StringLiteral(_)
        | Expression::TemplateLiteral(_)
        | Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::FunctionExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::RegExpLiteral(_)
        | Expression::NullLiteral(_) => false,
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => false,
        Expression::Identifier(id) => !ident_suggests_string_or_key(id.name.as_str()),
        Expression::StaticMemberExpression(m) => !ident_suggests_string_or_key(m.property.name.as_str()),
        _ => true,
    }
}

fn ident_suggests_string_or_key(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "key"
            | "str"
            | "s"
            | "text"
            | "msg"
            | "message"
            | "name"
            | "source"
            | "src"
            | "html"
            | "url"
            | "path"
            | "filename"
            | "label"
            | "parse"
            | "format"
            | "render"
            | "compile"
    ) || lower.contains("key")
        || lower.contains("cache")
        || lower.contains("str")
        || lower.contains("text")
        || lower.contains("name")
        || lower.contains("source")
        || lower.contains("path")
        || lower.contains("url")
        || lower.contains("html")
        || lower.contains("prefix")
        || lower.contains("suffix")
}
