//! Astra Wave 2 (Stream A2): two first-principles JSX/SSR hydration bug provers:
//! - `html-nested-interactive-hydration` (P1)
//! - `ssr-nondeterministic-render` (P2)

use super::{Cx, callee_chain, callee_name, function_statements, is_function};
use crate::finding::Finding;
use crate::front::react::Hooks;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, BindingPattern, CallExpression, Expression, IdentifierReference, ImportDeclarationSpecifier,
    ImportOrExportKind, JSXAttributeItem, JSXAttributeName, JSXAttributeValue, JSXChild, JSXElement, JSXElementName, JSXOpeningElement,
    NewExpression, Statement, UnaryOperator,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

pub static HTML_NESTED_INTERACTIVE_HYDRATION: Rule = Rule {
    id: "html-nested-interactive-hydration",
    summary: "Invalid HTML5 element nesting in JSX (`<button>`/`<a>` inside `<button>`/`<a>`, `<form>` inside `<form>`, block elements inside `<p>`, or `<tr>` directly inside `<table>` without `<tbody>`/`<thead>`/`<tfoot>`) causes browsers to repair the DOM before React hydrates",
    help: "flatten nested interactive elements, move block elements out of `<p>`, and wrap `<tr>` rows inside `<tbody>`, `<thead>`, or `<tfoot>`",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_html_nested_interactive_hydration),
    rewitness: None,
};

pub static SSR_NONDETERMINISTIC_RENDER: Rule = Rule {
    id: "ssr-nondeterministic-render",
    summary: "`Math.random()`, `crypto.randomUUID()`, `Date.now()`, or zero-argument `new Date()` formatting called directly during React component render produces different values on server and client, causing SSR hydration mismatches",
    help: "use `useId()` for deterministic IDs, pass timestamps as props, or compute random/clock values inside `useEffect` (or guard with mounted state / `suppressHydrationWarning`)",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check_ssr_nondeterministic_render),
    rewitness: None,
};

// ---------------------------------------------------------------------------
// Shared AST helpers
// ---------------------------------------------------------------------------

fn ident_symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

fn is_global_ident(cx: &Cx, expr: &Expression, name: &str) -> bool {
    matches!(expr.get_inner_expression(), Expression::Identifier(id) if id.name == name && ident_symbol(cx, id).is_none())
}

fn is_pascal_case(name: &str) -> bool {
    name.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
}

fn is_component_wrapper_callee(callee: &Expression) -> bool {
    matches!(callee_name(callee), Some("memo" | "forwardRef"))
}

/// Returns `(symbol, name, wrapped)` for a PascalCase component or `memo`/`forwardRef` wrapper.
fn component_binding<'a>(cx: &Cx<'_, 'a>, fn_id: NodeId) -> Option<(Option<SymbolId>, Option<&'a str>, bool)> {
    if let Some(name) = cx.function_name(fn_id)
        && is_pascal_case(name)
    {
        return Some((cx.function_symbol(fn_id), Some(name), false));
    }
    let mut cur = fn_id;
    let mut wrapped = false;
    loop {
        let (parent_id, parent_kind) = cx.parent(cur);
        match parent_kind {
            AstKind::CallExpression(call) if is_component_wrapper_callee(&call.callee) => {
                wrapped = true;
                cur = parent_id;
            }
            AstKind::VariableDeclarator(d) if wrapped => {
                let id = d.id.get_binding_identifier();
                let sym = id.and_then(|b| b.symbol_id.get());
                let name = id.map(|b| b.name.as_str());
                return Some((sym, name, true));
            }
            AstKind::ExportDefaultDeclaration(_) if wrapped => return Some((None, None, true)),
            _ => return wrapped.then_some((None, None, true)),
        }
    }
}

fn returned_expressions<'a>(cx: &Cx<'_, 'a>, fn_id: NodeId) -> Vec<&'a Expression<'a>> {
    let kind = cx.semantic.nodes().kind(fn_id);
    if let AstKind::ArrowFunctionExpression(arrow) = kind
        && let Some(expr) = arrow.body.as_expression()
    {
        return vec![expr];
    }
    let span = kind.span();
    let mut out = Vec::new();
    for node in cx.nodes() {
        if !span.contains_inclusive(node.span()) {
            continue;
        }
        if let AstKind::ReturnStatement(ret) = node.kind()
            && cx.enclosing_function(node.id()) == Some(fn_id)
            && let Some(arg) = &ret.argument
        {
            out.push(arg);
        }
    }
    out
}

fn same_fn_initializer<'a>(cx: &Cx<'_, 'a>, sym: SymbolId, fn_id: NodeId) -> Option<&'a Expression<'a>> {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    if cx.enclosing_function(decl) != Some(fn_id) {
        return None;
    }
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(decl) else { return None };
    d.init.as_ref()
}

fn is_portal_call(call: &CallExpression) -> bool {
    callee_name(&call.callee) == Some("createPortal")
}

// ---------------------------------------------------------------------------
// Rule 1: html-nested-interactive-hydration
// ---------------------------------------------------------------------------

/// HTML5 §13.2.6.4.7 block elements whose start tag auto-closes an open `<p>`.
const P_CLOSING_BLOCKS: &[&str] = &[
    "address",
    "article",
    "aside",
    "blockquote",
    "details",
    "dialog",
    "div",
    "dl",
    "fieldset",
    "figcaption",
    "figure",
    "footer",
    "form",
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "header",
    "hgroup",
    "hr",
    "main",
    "menu",
    "nav",
    "ol",
    "p",
    "pre",
    "section",
    "table",
    "ul",
];

fn is_p_closing_block(tag: &str) -> bool {
    P_CLOSING_BLOCKS.contains(&tag)
}

fn is_portal_component_name(name: &str) -> bool {
    name == "Portal"
        || name.ends_with("Portal")
        || matches!(
            name,
            "Modal"
                | "TooltipContent"
                | "PopoverContent"
                | "DialogContent"
                | "AlertDialogContent"
                | "SheetContent"
                | "DrawerContent"
                | "HoverCardContent"
                | "DropdownMenuContent"
                | "ContextMenuContent"
                | "SelectContent"
                | "MenubarContent"
        )
}

#[derive(Clone, Copy, Default)]
struct HtmlContext {
    in_button: bool,
    in_a: bool,
    in_form: bool,
    in_p: bool,
    direct_table: bool,
}

impl HtmlContext {
    fn enter_intrinsic(self, tag: &str) -> Self {
        Self {
            in_button: self.in_button || tag == "button",
            in_a: self.in_a || tag == "a",
            in_form: self.in_form || tag == "form",
            in_p: if tag == "p" {
                true
            } else if is_p_closing_block(tag) {
                false
            } else {
                self.in_p
            },
            direct_table: tag == "table",
        }
    }
}

struct LocalComponentRoot<'a> {
    root_tags: Vec<&'a str>,
    renders_children: bool,
}

fn expr_mentions_children(children: &[JSXChild]) -> bool {
    children.iter().any(|child| match child {
        JSXChild::Element(el) => expr_mentions_children(&el.children),
        JSXChild::Fragment(frag) => expr_mentions_children(&frag.children),
        JSXChild::ExpressionContainer(c) => {
            c.expression.as_expression().is_some_and(|e| expr_node_mentions_children(e.get_inner_expression()))
        }
        JSXChild::Text(_) | JSXChild::Spread(_) => false,
    })
}

fn expr_node_mentions_children(expr: &Expression) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name == "children",
        Expression::StaticMemberExpression(m) => m.property.name == "children",
        Expression::ConditionalExpression(c) => expr_node_mentions_children(&c.consequent) || expr_node_mentions_children(&c.alternate),
        Expression::LogicalExpression(l) => expr_node_mentions_children(&l.left) || expr_node_mentions_children(&l.right),
        Expression::JSXElement(el) => expr_mentions_children(&el.children),
        Expression::JSXFragment(frag) => expr_mentions_children(&frag.children),
        Expression::CallExpression(call) if is_portal_call(call) => false,
        _ => false,
    }
}

fn collect_root_jsx_tags<'a>(
    cx: &Cx<'_, 'a>,
    expr: &'a Expression<'a>,
    fn_id: NodeId,
    depth: u8,
    tags: &mut Vec<&'a str>,
    renders_children: &mut bool,
) {
    match expr.get_inner_expression() {
        Expression::JSXElement(el) => {
            if let JSXElementName::Identifier(id) = &el.opening_element.name {
                let tag = id.name.as_str();
                if !tags.contains(&tag) {
                    tags.push(tag);
                }
                if expr_mentions_children(&el.children) {
                    *renders_children = true;
                }
            }
        }
        Expression::JSXFragment(frag) => {
            for child in &frag.children {
                match child {
                    JSXChild::Element(el) => {
                        if let JSXElementName::Identifier(id) = &el.opening_element.name {
                            let tag = id.name.as_str();
                            if !tags.contains(&tag) {
                                tags.push(tag);
                            }
                        }
                    }
                    JSXChild::ExpressionContainer(c) => {
                        if let Some(e) = c.expression.as_expression() {
                            collect_root_jsx_tags(cx, e, fn_id, depth, tags, renders_children);
                        }
                    }
                    JSXChild::Fragment(_) | JSXChild::Text(_) | JSXChild::Spread(_) => {}
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            collect_root_jsx_tags(cx, &c.consequent, fn_id, depth, tags, renders_children);
            collect_root_jsx_tags(cx, &c.alternate, fn_id, depth, tags, renders_children);
        }
        Expression::LogicalExpression(l) => {
            collect_root_jsx_tags(cx, &l.left, fn_id, depth, tags, renders_children);
            collect_root_jsx_tags(cx, &l.right, fn_id, depth, tags, renders_children);
        }
        Expression::Identifier(id) if depth == 0 => {
            if let Some(sym) = ident_symbol(cx, id)
                && let Some(init) = same_fn_initializer(cx, sym, fn_id)
            {
                collect_root_jsx_tags(cx, init, fn_id, depth + 1, tags, renders_children);
            }
        }
        Expression::CallExpression(call) if is_portal_call(call) => {}
        _ => {}
    }
}

fn collect_local_component_roots<'a>(cx: &Cx<'_, 'a>) -> BTreeMap<SymbolId, LocalComponentRoot<'a>> {
    let mut map = BTreeMap::new();
    for node in cx.nodes() {
        if !is_function(&node.kind()) {
            continue;
        }
        let Some((Some(sym), Some(name), _)) = component_binding(cx, node.id()) else { continue };
        if !is_pascal_case(name) {
            continue;
        }
        let mut root_tags = Vec::new();
        let mut renders_children = false;
        for expr in returned_expressions(cx, node.id()) {
            collect_root_jsx_tags(cx, expr, node.id(), 0, &mut root_tags, &mut renders_children);
        }
        if !root_tags.is_empty() {
            map.insert(sym, LocalComponentRoot { root_tags, renders_children });
        }
    }
    map
}

fn html_violation(ctx: &HtmlContext, tag: &str, component_name: Option<&str>) -> Option<String> {
    let subject = match component_name {
        Some(comp) => format!("`<{comp}>` (which renders `<{tag}>`)"),
        None => format!("`<{tag}>`"),
    };
    if tag == "button" && ctx.in_button {
        Some(format!(
            "{subject} cannot be nested inside `<button>`: browsers auto-close the outer `<button>` before React hydrates, causing a hydration mismatch"
        ))
    } else if tag == "button" && ctx.in_a {
        Some(format!(
            "{subject} cannot be nested inside `<a>`: interactive `<button>` inside a link breaks HTML5 parsing and React hydration"
        ))
    } else if tag == "a" && ctx.in_a {
        Some(format!(
            "{subject} cannot be nested inside `<a>`: browsers auto-close the outer `<a>` before React hydrates, causing a hydration mismatch"
        ))
    } else if tag == "a" && ctx.in_button {
        Some(format!(
            "{subject} cannot be nested inside `<button>`: interactive `<a>` inside a button breaks HTML5 parsing and React hydration"
        ))
    } else if tag == "form" && ctx.in_form {
        Some(format!(
            "{subject} cannot be nested inside `<form>`: HTML5 ignores the inner `<form>` and closes the outer form early, breaking hydration"
        ))
    } else if is_p_closing_block(tag) && ctx.in_p {
        Some(format!(
            "{subject} cannot be nested inside `<p>`: browsers auto-close `<p>` before `<{tag}>`, causing a React hydration mismatch"
        ))
    } else if tag == "tr" && ctx.direct_table {
        Some(format!(
            "{subject} cannot be a direct child of `<table>`: browsers auto-insert `<tbody>`, causing a React hydration mismatch — wrap rows in `<tbody>`, `<thead>`, or `<tfoot>`"
        ))
    } else {
        None
    }
}

fn mark_svg_children_visited(cx: &Cx, el: &JSXElement, visited: &mut BTreeSet<NodeId>) {
    if el.children.is_empty() {
        return;
    }
    let body_span = Span::new(el.opening_element.span.end, el.span.end);
    for node in cx.nodes() {
        if body_span.contains_inclusive(node.span()) && matches!(node.kind(), AstKind::JSXElement(_)) {
            visited.insert(node.id());
        }
    }
}

fn walk_jsx_element<'a>(
    cx: &Cx<'_, 'a>,
    el: &'a JSXElement<'a>,
    ctx: HtmlContext,
    local_components: &BTreeMap<SymbolId, LocalComponentRoot<'a>>,
    visited: &mut BTreeSet<NodeId>,
    out: &mut Vec<Finding>,
) {
    if !visited.insert(el.node_id()) {
        return;
    }
    match &el.opening_element.name {
        JSXElementName::Identifier(id) => {
            let tag = id.name.as_str();
            if tag == "svg" {
                mark_svg_children_visited(cx, el, visited);
                return;
            }
            if let Some(message) = html_violation(&ctx, tag, None) {
                out.push(cx.finding(&HTML_NESTED_INTERACTIVE_HYDRATION, el.opening_element.node_id(), message));
            }
            let next_ctx = ctx.enter_intrinsic(tag);
            walk_jsx_children(cx, &el.children, next_ctx, local_components, visited, out);
        }
        JSXElementName::IdentifierReference(id) => {
            if is_portal_component_name(id.name.as_str()) {
                walk_jsx_children(cx, &el.children, HtmlContext::default(), local_components, visited, out);
                return;
            }
            let mut next_ctx = HtmlContext { direct_table: false, ..ctx };
            if let Some(sym) = ident_symbol(cx, id)
                && let Some(info) = local_components.get(&sym)
            {
                if let Some(message) = info.root_tags.iter().find_map(|tag| html_violation(&ctx, tag, Some(id.name.as_str()))) {
                    out.push(cx.finding(&HTML_NESTED_INTERACTIVE_HYDRATION, el.opening_element.node_id(), message));
                }
                if info.root_tags.len() == 1 && info.renders_children {
                    let root = info.root_tags[0];
                    if root != "table" {
                        next_ctx = next_ctx.enter_intrinsic(root);
                        next_ctx.direct_table = false;
                    }
                } else if ctx.in_p && info.root_tags.iter().any(|t| is_p_closing_block(t)) {
                    next_ctx.in_p = false;
                }
            }
            walk_jsx_children(cx, &el.children, next_ctx, local_components, visited, out);
        }
        JSXElementName::MemberExpression(m) => {
            if is_portal_component_name(m.property.name.as_str()) {
                walk_jsx_children(cx, &el.children, HtmlContext::default(), local_components, visited, out);
                return;
            }
            let next_ctx = HtmlContext { direct_table: false, ..ctx };
            walk_jsx_children(cx, &el.children, next_ctx, local_components, visited, out);
        }
        JSXElementName::NamespacedName(_) | JSXElementName::ThisExpression(_) => {
            let next_ctx = HtmlContext { direct_table: false, ..ctx };
            walk_jsx_children(cx, &el.children, next_ctx, local_components, visited, out);
        }
    }
}

fn walk_jsx_children<'a>(
    cx: &Cx<'_, 'a>,
    children: &'a [JSXChild<'a>],
    ctx: HtmlContext,
    local_components: &BTreeMap<SymbolId, LocalComponentRoot<'a>>,
    visited: &mut BTreeSet<NodeId>,
    out: &mut Vec<Finding>,
) {
    for child in children {
        match child {
            JSXChild::Element(el) => walk_jsx_element(cx, el, ctx, local_components, visited, out),
            JSXChild::Fragment(frag) => walk_jsx_children(cx, &frag.children, ctx, local_components, visited, out),
            JSXChild::ExpressionContainer(c) => {
                if let Some(expr) = c.expression.as_expression() {
                    walk_jsx_expr(cx, expr, ctx, local_components, visited, out);
                }
            }
            JSXChild::Text(_) | JSXChild::Spread(_) => {}
        }
    }
}

fn walk_jsx_expr<'a>(
    cx: &Cx<'_, 'a>,
    expr: &'a Expression<'a>,
    ctx: HtmlContext,
    local_components: &BTreeMap<SymbolId, LocalComponentRoot<'a>>,
    visited: &mut BTreeSet<NodeId>,
    out: &mut Vec<Finding>,
) {
    match expr.get_inner_expression() {
        Expression::JSXElement(el) => walk_jsx_element(cx, el, ctx, local_components, visited, out),
        Expression::JSXFragment(frag) => walk_jsx_children(cx, &frag.children, ctx, local_components, visited, out),
        Expression::ConditionalExpression(c) => {
            walk_jsx_expr(cx, &c.consequent, ctx, local_components, visited, out);
            walk_jsx_expr(cx, &c.alternate, ctx, local_components, visited, out);
        }
        Expression::LogicalExpression(l) => {
            walk_jsx_expr(cx, &l.left, ctx, local_components, visited, out);
            walk_jsx_expr(cx, &l.right, ctx, local_components, visited, out);
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(e) = elem.as_expression() {
                    walk_jsx_expr(cx, e, ctx, local_components, visited, out);
                }
            }
        }
        Expression::SequenceExpression(seq) => {
            if let Some(last) = seq.expressions.last() {
                walk_jsx_expr(cx, last, ctx, local_components, visited, out);
            }
        }
        Expression::CallExpression(call) => {
            if is_portal_call(call) {
                return;
            }
            if call.callee.is_member_expression() && matches!(callee_name(&call.callee), Some("map" | "flatMap")) {
                let chain = callee_chain(&call.callee);
                let cb_idx = usize::from(chain.ends_with(&["Children", "map"]));
                let Some(cb_expr) = call.arguments.get(cb_idx).and_then(Argument::as_expression).map(Expression::get_inner_expression)
                else {
                    return;
                };
                match cb_expr {
                    Expression::ArrowFunctionExpression(arrow) => {
                        if let Some(body_expr) = arrow.body.as_expression() {
                            walk_jsx_expr(cx, body_expr, ctx, local_components, visited, out);
                        } else {
                            for ret in returned_expressions(cx, arrow.node_id()) {
                                walk_jsx_expr(cx, ret, ctx, local_components, visited, out);
                            }
                        }
                    }
                    Expression::FunctionExpression(func) => {
                        for ret in returned_expressions(cx, func.node_id()) {
                            walk_jsx_expr(cx, ret, ctx, local_components, visited, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

fn check_html_nested_interactive_hydration(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    if !cx.nodes().any(|n| matches!(n.kind(), AstKind::JSXElement(_))) {
        return;
    }
    let local_components = collect_local_component_roots(cx);
    let mut visited = BTreeSet::new();
    for node in cx.nodes() {
        let AstKind::JSXElement(el) = node.kind() else { continue };
        if visited.contains(&node.id()) {
            continue;
        }
        walk_jsx_element(cx, el, HtmlContext::default(), &local_components, &mut visited, out);
    }
}

// ---------------------------------------------------------------------------
// Rule 2: ssr-nondeterministic-render
// ---------------------------------------------------------------------------

const NONDET_DATE_METHODS: &[&str] = &[
    "toLocaleString",
    "toLocaleTimeString",
    "toLocaleDateString",
    "getTime",
    "toISOString",
    "toUTCString",
    "toTimeString",
    "toDateString",
    "valueOf",
];

#[derive(Clone, Debug)]
enum NondetKind {
    Random(String),
    Clock { label: String, bare_new_date: bool },
}

struct ComponentInfo {
    mounted_guards: BTreeSet<SymbolId>,
    early_mount_guard_end: Option<u32>,
}

fn expr_contains_jsx(cx: &Cx, expr: &Expression, fn_id: NodeId, depth: u8) -> bool {
    match expr.get_inner_expression() {
        Expression::JSXElement(_) | Expression::JSXFragment(_) => true,
        Expression::ConditionalExpression(c) => {
            expr_contains_jsx(cx, &c.consequent, fn_id, depth) || expr_contains_jsx(cx, &c.alternate, fn_id, depth)
        }
        Expression::LogicalExpression(l) => expr_contains_jsx(cx, &l.left, fn_id, depth) || expr_contains_jsx(cx, &l.right, fn_id, depth),
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().filter_map(ArrayExpressionElement::as_expression).any(|e| expr_contains_jsx(cx, e, fn_id, depth))
        }
        Expression::Identifier(id) if depth == 0 => ident_symbol(cx, id)
            .and_then(|sym| same_fn_initializer(cx, sym, fn_id))
            .is_some_and(|init| expr_contains_jsx(cx, init, fn_id, depth + 1)),
        _ => false,
    }
}

fn function_returns_jsx(cx: &Cx, fn_id: NodeId) -> bool {
    returned_expressions(cx, fn_id).into_iter().any(|expr| expr_contains_jsx(cx, expr, fn_id, 0))
}

fn collect_mounted_guards(cx: &Cx, hooks: &Hooks, fn_id: NodeId) -> ComponentInfo {
    let fn_span = cx.semantic.nodes().kind(fn_id).span();
    let mut state_flags: Vec<(SymbolId, SymbolId)> = Vec::new();

    for node in cx.nodes() {
        if !fn_span.contains_inclusive(node.span()) || cx.enclosing_function(node.id()) != Some(fn_id) {
            continue;
        }
        let AstKind::VariableDeclarator(d) = node.kind() else { continue };
        let BindingPattern::ArrayPattern(arr) = &d.id else { continue };
        let Some(Expression::CallExpression(call)) = d.init.as_ref().map(Expression::get_inner_expression) else { continue };
        if hooks.name(cx, &call.callee) != Some("useState") {
            continue;
        }
        let is_false_init = call
            .arguments
            .first()
            .and_then(Argument::as_expression)
            .is_some_and(|e| matches!(e.get_inner_expression(), Expression::BooleanLiteral(b) if !b.value));
        if !is_false_init {
            continue;
        }
        let flag_sym = arr
            .elements
            .first()
            .and_then(|e| e.as_binding_pattern())
            .and_then(|p| p.get_binding_identifier())
            .and_then(|id| id.symbol_id.get());
        let setter_sym = arr
            .elements
            .get(1)
            .and_then(|e| e.as_binding_pattern())
            .and_then(|p| p.get_binding_identifier())
            .and_then(|id| id.symbol_id.get());
        if let (Some(flag), Some(setter)) = (flag_sym, setter_sym) {
            state_flags.push((flag, setter));
        }
    }

    let mut mounted_guards = BTreeSet::new();
    for (flag, setter) in state_flags {
        let flipped_in_effect = cx.semantic.scoping().get_resolved_references(setter).any(|r| {
            let (call_id, AstKind::CallExpression(call)) = cx.parent(r.node_id()) else { return false };
            let sets_true = call
                .arguments
                .first()
                .and_then(Argument::as_expression)
                .is_some_and(|e| matches!(e.get_inner_expression(), Expression::BooleanLiteral(b) if b.value));
            if !sets_true {
                return false;
            }
            cx.ancestors(call_id).take_while(|(id, _)| *id != fn_id).any(|(_, kind)| {
                matches!(kind, AstKind::CallExpression(c) if matches!(hooks.name(cx, &c.callee), Some("useEffect" | "useLayoutEffect")))
            })
        });
        if flipped_in_effect {
            mounted_guards.insert(flag);
        }
    }

    let mut early_mount_guard_end = None;
    if !mounted_guards.is_empty()
        && let Some(stmts) = function_statements(&cx.semantic.nodes().kind(fn_id))
    {
        for stmt in stmts {
            let Statement::IfStatement(if_stmt) = stmt else { continue };
            let negates_guard = match if_stmt.test.get_inner_expression() {
                Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                    matches!(u.argument.get_inner_expression(), Expression::Identifier(id) if ident_symbol(cx, id).is_some_and(|s| mounted_guards.contains(&s)))
                }
                _ => false,
            };
            if negates_guard && stmt_always_returns(&if_stmt.consequent) {
                early_mount_guard_end = Some(if_stmt.span.end);
                break;
            }
        }
    }

    ComponentInfo { mounted_guards, early_mount_guard_end }
}

fn stmt_always_returns(stmt: &Statement) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(|s| matches!(s, Statement::ReturnStatement(_))),
        _ => false,
    }
}

fn expr_tests_guard(cx: &Cx, expr: &Expression, guards: &BTreeSet<SymbolId>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => ident_symbol(cx, id).is_some_and(|s| guards.contains(&s)),
        Expression::LogicalExpression(l) => expr_tests_guard(cx, &l.left, guards) || expr_tests_guard(cx, &l.right, guards),
        _ => false,
    }
}

fn is_guarded_by_mounted_flag(cx: &Cx, node_id: NodeId, comp_id: NodeId, guards: &BTreeSet<SymbolId>) -> bool {
    if guards.is_empty() {
        return false;
    }
    let span = cx.semantic.nodes().kind(node_id).span();
    for (_, kind) in cx.ancestors(node_id).take_while(|(id, _)| *id != comp_id) {
        match kind {
            AstKind::ConditionalExpression(c) if c.consequent.span().contains_inclusive(span) && expr_tests_guard(cx, &c.test, guards) => {
                return true;
            }
            AstKind::LogicalExpression(l)
                if l.operator == oxc_syntax::operator::LogicalOperator::And
                    && l.right.span().contains_inclusive(span)
                    && expr_tests_guard(cx, &l.left, guards) =>
            {
                return true;
            }
            AstKind::IfStatement(i) if i.consequent.span().contains_inclusive(span) && expr_tests_guard(cx, &i.test, guards) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn collect_imported_random_uuid(cx: &Cx) -> BTreeSet<SymbolId> {
    let mut syms = BTreeSet::new();
    for stmt in &cx.semantic.nodes().program().body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        if imp.import_kind == ImportOrExportKind::Type {
            continue;
        }
        if !matches!(imp.source.value.as_str(), Some("crypto" | "node:crypto")) {
            continue;
        }
        for spec in imp.specifiers.iter().flatten() {
            if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                && s.import_kind == ImportOrExportKind::Value
                && s.imported.name() == "randomUUID"
                && let Some(sym) = s.local.symbol_id.get()
            {
                syms.insert(sym);
            }
        }
    }
    syms
}

fn is_zero_arg_new_date(cx: &Cx, new_expr: &NewExpression) -> bool {
    new_expr.arguments.is_empty() && is_global_ident(cx, &new_expr.callee, "Date")
}

fn is_zero_arg_date_expr(cx: &Cx, expr: &Expression, comp_id: NodeId) -> bool {
    match expr.get_inner_expression() {
        Expression::NewExpression(new_expr) => is_zero_arg_new_date(cx, new_expr),
        Expression::Identifier(id) => ident_symbol(cx, id)
            .and_then(|sym| same_fn_initializer(cx, sym, comp_id))
            .is_some_and(|init| matches!(init.get_inner_expression(), Expression::NewExpression(n) if is_zero_arg_new_date(cx, n))),
        _ => false,
    }
}

fn classify_call(cx: &Cx, call: &CallExpression, comp_id: NodeId, imported_random_uuid: &BTreeSet<SymbolId>) -> Option<NondetKind> {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => {
            if call.arguments.is_empty() && ident_symbol(cx, id).is_some_and(|s| imported_random_uuid.contains(&s)) {
                return Some(NondetKind::Random("randomUUID()".to_string()));
            }
            None
        }
        Expression::StaticMemberExpression(member) => {
            let prop = member.property.name.as_str();
            if prop == "random" && call.arguments.is_empty() && is_global_ident(cx, &member.object, "Math") {
                return Some(NondetKind::Random("Math.random()".to_string()));
            }
            if prop == "randomUUID" && call.arguments.is_empty() {
                let obj = member.object.get_inner_expression();
                let is_crypto = is_global_ident(cx, obj, "crypto")
                    || matches!(obj, Expression::StaticMemberExpression(m)
                        if m.property.name == "crypto"
                            && (is_global_ident(cx, &m.object, "globalThis")
                                || is_global_ident(cx, &m.object, "window")
                                || is_global_ident(cx, &m.object, "self")))
                    || matches!(obj, Expression::Identifier(id) if ident_symbol(cx, id).is_some_and(|s| is_crypto_namespace(cx, s)));
                if is_crypto {
                    return Some(NondetKind::Random("crypto.randomUUID()".to_string()));
                }
            }
            if prop == "now" && call.arguments.is_empty() && is_global_ident(cx, &member.object, "Date") {
                return Some(NondetKind::Clock { label: "Date.now()".to_string(), bare_new_date: false });
            }
            if NONDET_DATE_METHODS.contains(&prop) && is_zero_arg_date_expr(cx, &member.object, comp_id) {
                return Some(NondetKind::Clock { label: format!("new Date().{prop}()"), bare_new_date: false });
            }
            None
        }
        _ => None,
    }
}

fn is_crypto_namespace(cx: &Cx, sym: SymbolId) -> bool {
    let decl = cx.semantic.scoping().symbol_declaration(sym);
    if !matches!(cx.semantic.nodes().kind(decl), AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_)) {
        return false;
    }
    cx.ancestors(decl)
        .any(|(_, k)| matches!(k, AstKind::ImportDeclaration(d) if matches!(d.source.value.as_str(), Some("crypto" | "node:crypto"))))
}

fn is_event_handler_attr(name: &str) -> bool {
    name.strip_prefix("on").is_some_and(|rest| rest.bytes().next().is_some_and(|b| b.is_ascii_uppercase()))
}

fn has_suppress_hydration_warning(opening: &JSXOpeningElement) -> bool {
    opening.attributes.iter().any(|attr| {
        let JSXAttributeItem::Attribute(a) = attr else { return false };
        let JSXAttributeName::Identifier(id) = &a.name else { return false };
        if id.name != "suppressHydrationWarning" {
            return false;
        }
        match &a.value {
            None => true,
            Some(JSXAttributeValue::ExpressionContainer(c)) => {
                !matches!(c.expression.as_expression().map(Expression::get_inner_expression), Some(Expression::BooleanLiteral(b)) if !b.value)
            }
            _ => true,
        }
    })
}

/// Whether an intermediate function `fn_id` inside a component executes synchronously during render.
fn is_render_time_callback(cx: &Cx, hooks: &Hooks, fn_id: NodeId, allow_use_state_lazy: bool) -> bool {
    let span = cx.semantic.nodes().kind(fn_id).span();
    let (_, parent) = cx.parent(fn_id);
    let AstKind::CallExpression(call) = parent else { return false };
    let arg_index = call.arguments.iter().position(|a| a.as_expression().is_some_and(|e| e.get_inner_expression().span() == span));
    let Some(idx) = arg_index else { return false };

    if idx == 0 && hooks.name(cx, &call.callee) == Some("useMemo") {
        return true;
    }
    if allow_use_state_lazy && idx == 0 && hooks.name(cx, &call.callee) == Some("useState") {
        return true;
    }
    if call.callee.is_member_expression() {
        let chain = callee_chain(&call.callee);
        if matches!(callee_name(&call.callee), Some("map" | "flatMap")) {
            let expected_idx = usize::from(chain.ends_with(&["Children", "map"]));
            return idx == expected_idx;
        }
        if chain.as_slice() == ["Array", "from"] && idx == 1 {
            return true;
        }
    }
    false
}

/// Checks that every nested function between `node_id` and `comp_id` is an allowed synchronous
/// render-time callback.
fn executes_during_render(cx: &Cx, hooks: &Hooks, node_id: NodeId, comp_id: NodeId, allow_use_state_lazy: bool) -> bool {
    for (anc_id, kind) in cx.ancestors(node_id) {
        if anc_id == comp_id {
            return true;
        }
        if is_function(&kind) && !is_render_time_callback(cx, hooks, anc_id, allow_use_state_lazy) {
            return false;
        }
    }
    false
}

/// True if `node_id` is directly inside argument 0 of `useState(...)` (or its lazy initializer).
fn is_in_use_state_init(cx: &Cx, hooks: &Hooks, node_id: NodeId, comp_id: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node_id).span();
    for (anc_id, kind) in cx.ancestors(node_id) {
        if anc_id == comp_id {
            return false;
        }
        if let AstKind::CallExpression(call) = kind
            && hooks.name(cx, &call.callee) == Some("useState")
            && call.arguments.first().is_some_and(|a| a.span().contains_inclusive(span))
        {
            return true;
        }
    }
    false
}

/// True if `node_id` flows into JSX text or non-event JSX attributes within `comp_id`, optionally
/// through up to 2 local variable bindings.
fn flows_to_jsx(
    cx: &Cx,
    hooks: &Hooks,
    node_id: NodeId,
    comp_id: NodeId,
    mounted_guards: &BTreeSet<SymbolId>,
    bare_new_date: bool,
    depth: u8,
) -> bool {
    if !executes_during_render(cx, hooks, node_id, comp_id, false) {
        return false;
    }
    if is_guarded_by_mounted_flag(cx, node_id, comp_id, mounted_guards) {
        return false;
    }

    let node_span = cx.semantic.nodes().kind(node_id).span();
    let ancestors: Vec<(NodeId, AstKind)> = cx.ancestors(node_id).take_while(|(id, _)| *id != comp_id).collect();
    for (i, (_, kind)) in ancestors.iter().enumerate() {
        match kind {
            AstKind::JSXExpressionContainer(_) => {
                if let Some((_, parent_kind)) = ancestors.get(i + 1) {
                    match parent_kind {
                        AstKind::JSXAttribute(attr) => {
                            if let JSXAttributeName::Identifier(id) = &attr.name
                                && is_event_handler_attr(id.name.as_str())
                            {
                                return false;
                            }
                            if let Some((_, AstKind::JSXOpeningElement(opening))) = ancestors.get(i + 2)
                                && has_suppress_hydration_warning(opening)
                            {
                                return false;
                            }
                            return true;
                        }
                        AstKind::JSXElement(el) => {
                            return !has_suppress_hydration_warning(&el.opening_element);
                        }
                        AstKind::JSXFragment(_) => return true,
                        _ => {}
                    }
                }
            }
            AstKind::JSXSpreadAttribute(_) => return true,
            AstKind::CallExpression(call) if hooks.name(cx, &call.callee) == Some("useState") => {
                return false;
            }
            AstKind::VariableDeclarator(decl) => {
                if depth >= 2 || decl.init.as_ref().is_none_or(|init| !init.span().contains_inclusive(node_span)) {
                    return false;
                }
                let Some(sym) = decl.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) else {
                    return false;
                };
                return cx.semantic.scoping().get_resolved_references(sym).any(|r| {
                    if !r.is_read() {
                        return false;
                    }
                    if bare_new_date
                        && matches!(cx.parent(r.node_id()).1, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_))
                    {
                        return false;
                    }
                    flows_to_jsx(cx, hooks, r.node_id(), comp_id, mounted_guards, false, depth + 1)
                });
            }
            AstKind::JSXOpeningElement(_) => return false,
            _ => {}
        }
    }
    false
}

fn check_ssr_nondeterministic_render(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    if !cx.nodes().any(|n| matches!(n.kind(), AstKind::JSXElement(_) | AstKind::JSXFragment(_))) {
        return;
    }

    let hooks = Hooks::new(cx);
    let mut components: BTreeMap<NodeId, ComponentInfo> = BTreeMap::new();
    for node in cx.nodes() {
        if !is_function(&node.kind()) {
            continue;
        }
        if component_binding(cx, node.id()).is_some() && function_returns_jsx(cx, node.id()) {
            components.insert(node.id(), collect_mounted_guards(cx, &hooks, node.id()));
        }
    }
    if components.is_empty() {
        return;
    }

    let imported_random_uuid = collect_imported_random_uuid(cx);
    let mut reported: BTreeSet<NodeId> = BTreeSet::new();

    for node in cx.nodes() {
        let nearest_comp = cx.ancestors(node.id()).find_map(|(id, _)| components.contains_key(&id).then_some(id));
        let Some(comp_id) = nearest_comp else { continue };

        let candidate = match node.kind() {
            AstKind::CallExpression(call) => classify_call(cx, call, comp_id, &imported_random_uuid),
            AstKind::NewExpression(new_expr) if is_zero_arg_new_date(cx, new_expr) => {
                if matches!(cx.parent(node.id()).1, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_)) {
                    None
                } else {
                    Some(NondetKind::Clock { label: "new Date()".to_string(), bare_new_date: true })
                }
            }
            _ => None,
        };
        let Some(kind) = candidate else { continue };

        let info = &components[&comp_id];
        if info.early_mount_guard_end.is_some_and(|end| node.span().start >= end) {
            continue;
        }

        let message = match kind {
            NondetKind::Random(label) => {
                if executes_during_render(cx, &hooks, node.id(), comp_id, true)
                    && is_in_use_state_init(cx, &hooks, node.id(), comp_id)
                    && !is_guarded_by_mounted_flag(cx, node.id(), comp_id, &info.mounted_guards)
                {
                    Some(format!(
                        "`{label}` initializes `useState` during render: server and client generate different values on first paint, causing an SSR hydration mismatch"
                    ))
                } else if flows_to_jsx(cx, &hooks, node.id(), comp_id, &info.mounted_guards, false, 0) {
                    Some(format!(
                        "`{label}` runs during render and flows into JSX output: server and client generate different values, causing an SSR hydration mismatch"
                    ))
                } else {
                    None
                }
            }
            NondetKind::Clock { label, bare_new_date } => {
                if flows_to_jsx(cx, &hooks, node.id(), comp_id, &info.mounted_guards, bare_new_date, 0) {
                    Some(format!(
                        "`{label}` runs during render and flows into JSX output: server and client timestamps/locales differ at hydration time"
                    ))
                } else {
                    None
                }
            }
        };

        if let Some(msg) = message
            && reported.insert(node.id())
        {
            out.push(cx.finding(&SSR_NONDETERMINISTIC_RENDER, node.id(), msg));
        }
    }
}
