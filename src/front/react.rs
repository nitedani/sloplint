//! React components and custom hooks: their state cells and effects.

use super::local::{Cx, callee_name, function_statements, is_function, key_name, root_name};
use crate::finding::Span;
use crate::model::{Acquire, Component, Effect, FileFacts, Function, SetCall, StateCell};
use oxc_ast::AstKind;
use oxc_ast::ast::*;
use oxc_semantic::{AstNode, NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span as SourceSpan};
use oxc_syntax::operator::{AssignmentOperator, LogicalOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};

pub fn components(cx: &Cx, functions: &[Function]) -> Vec<Component> {
    let names = Hooks::new(cx);
    let functions: BTreeMap<_, _> = functions.iter().enumerate().map(|(i, f)| ((f.span.start, f.span.end), (i, f))).collect();
    let mut candidates = BTreeMap::new();
    let mut suppressions = Vec::new();
    for (comment, text) in cx.comments() {
        let directive = text.trim_start();
        let disables = if directive.starts_with("eslint-disable") {
            let rules = directive.split(" --").next().unwrap_or_default();
            rules.split(|c: char| c == ',' || c.is_whitespace()).any(|rule| rule == "react-hooks/exhaustive-deps")
        } else {
            directive.starts_with("biome-ignore")
                && directive.split(':').next().is_some_and(|rule| rule.contains("useExhaustiveDependencies"))
        };
        if disables {
            suppressions.push((directive, cx.span(comment.span.start, comment.span.end)));
        }
    }
    for node in cx.nodes() {
        let span = node.span();
        if !is_function(&node.kind())
            || cx.function_symbol(node.id()).is_none()
            || matches!(cx.parent(node.id()).1, AstKind::MethodDefinition(_) | AstKind::PropertyDefinition(_))
        {
            continue;
        }
        let Some((index, function)) = functions.get(&(span.start, span.end)) else { continue };
        let name = function.label();
        let hook = hook_like(name);
        if hook || name.starts_with(char::is_uppercase) {
            candidates.insert(node.id(), Candidate::new(*index, hook, returns_jsx(node.kind())));
        }
    }
    if candidates.is_empty() {
        return Vec::new();
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(name) = names.name(cx, &call.callee) else { continue };
        let Some(candidate) = cx.enclosing_function(node.id()).and_then(|owner| candidates.get_mut(&owner)) else { continue };
        candidate.uses_hooks = true;
        match name {
            "useState" | "useReducer" => candidate.cells.extend(cell(cx, call, name)),
            "useEffect" | "useLayoutEffect" => candidate.effects.push((call, disable(cx, call, &suppressions))),
            "useMemo" | "useCallback" => candidate.memo_disables.extend(disable(cx, call, &suppressions)),
            "useRef" => {
                if let Some(symbol) =
                    declaration(cx, call.node_id(), call.span).and_then(|d| d.id.get_binding_identifier()).and_then(|id| id.symbol_id.get())
                {
                    candidate.refs.insert(symbol);
                }
            }
            _ => {}
        }
    }
    candidates
        .into_values()
        .filter(|c| c.uses_hooks || (!c.hook && c.returns_jsx))
        .map(|c| Component {
            function: c.function,
            hook: c.hook,
            effects: c.effects.into_iter().map(|(call, disabled)| effect(cx, call, &c.cells, &c.refs, disabled)).collect(),
            cells: c.cells.into_iter().map(|cell| cell.fact).collect(),
            memo_disables: c.memo_disables,
        })
        .collect()
}

struct Candidate<'a> {
    function: usize,
    hook: bool,
    returns_jsx: bool,
    uses_hooks: bool,
    cells: Vec<Cell<'a>>,
    refs: BTreeSet<SymbolId>,
    effects: Vec<(&'a CallExpression<'a>, Option<Span>)>,
    memo_disables: Vec<Span>,
}

impl Candidate<'_> {
    fn new(function: usize, hook: bool, returns_jsx: bool) -> Self {
        Self {
            function,
            hook,
            returns_jsx,
            uses_hooks: false,
            cells: Vec::new(),
            refs: BTreeSet::new(),
            effects: Vec::new(),
            memo_disables: Vec::new(),
        }
    }
}

pub(super) struct Hooks<'a> {
    named: BTreeMap<SymbolId, &'a str>,
    namespaces: BTreeSet<SymbolId>,
}

impl<'a> Hooks<'a> {
    pub(super) fn new(cx: &Cx<'_, 'a>) -> Self {
        let mut hooks = Self { named: BTreeMap::new(), namespaces: BTreeSet::new() };
        for node in cx.nodes() {
            let AstKind::ImportDeclaration(import) = node.kind() else { continue };
            if !matches!(import.source.value.as_str(), Some("react" | "preact/hooks" | "preact/compat"))
                || import.import_kind == ImportOrExportKind::Type
            {
                continue;
            }
            for specifier in import.specifiers.iter().flatten() {
                match specifier {
                    ImportDeclarationSpecifier::ImportSpecifier(s) if s.import_kind == ImportOrExportKind::Value => {
                        let name = s.imported.name().as_str();
                        if hook_like(name) {
                            hooks.named.extend(s.local.symbol_id.get().map(|symbol| (symbol, name)));
                        }
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => hooks.namespaces.extend(s.local.symbol_id.get()),
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => hooks.namespaces.extend(s.local.symbol_id.get()),
                    _ => {}
                }
            }
        }
        hooks
    }

    pub(super) fn name(&self, cx: &Cx, callee: &Expression<'a>) -> Option<&'a str> {
        let callee = callee.get_inner_expression();
        if let Expression::Identifier(id) = callee {
            let name = id.name.as_str();
            let binding = symbol(cx, id);
            if let Some(imported) = binding.and_then(|symbol| self.named.get(&symbol)) {
                return Some(imported);
            }
            return (hook_like(name) && (binding.is_none() || !react_builtin(name))).then_some(name);
        }
        let member = callee.as_member_expression()?;
        let root = member.object().get_identifier_reference()?;
        let binding = symbol(cx, root);
        let react = binding.map_or(root.name == "React", |id| self.namespaces.contains(&id));
        react.then(|| member.static_property_name()).flatten().and_then(|name| name.as_str()).filter(|name| hook_like(name))
    }
}

fn hook_like(name: &str) -> bool {
    name.strip_prefix("use").is_some_and(|suffix| suffix.starts_with(char::is_uppercase))
}

fn react_builtin(name: &str) -> bool {
    matches!(name, "useState" | "useReducer" | "useEffect" | "useLayoutEffect" | "useMemo" | "useCallback" | "useRef")
}

fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    reference_symbol(cx.semantic, id)
}

fn reference_symbol(semantic: &Semantic, id: &IdentifierReference) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn subtree<'s, 'a>(cx: &Cx<'s, 'a>, root: NodeId) -> impl Iterator<Item = &'s AstNode<'a>> {
    let span = cx.semantic.nodes().kind(root).span();
    cx.nodes().skip(root.index() + 1).take_while(move |node| span.contains_inclusive(node.span()))
}

fn returns_jsx(kind: AstKind) -> bool {
    fn jsx(e: &Expression) -> bool {
        match e.get_inner_expression() {
            Expression::JSXElement(_) | Expression::JSXFragment(_) => true,
            Expression::ConditionalExpression(e) => jsx(&e.consequent) || jsx(&e.alternate),
            Expression::LogicalExpression(e) => jsx(&e.left) || jsx(&e.right),
            _ => false,
        }
    }
    fn has_return(s: &Statement) -> bool {
        match s {
            Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(jsx),
            Statement::BlockStatement(b) => b.body.iter().any(has_return),
            Statement::IfStatement(i) => has_return(&i.consequent) || i.alternate.as_ref().is_some_and(has_return),
            _ => false,
        }
    }
    if let AstKind::ArrowFunctionExpression(f) = kind
        && let Some(expr) = f.body.as_expression()
    {
        return jsx(expr);
    }
    function_statements(&kind).is_some_and(|body| body.iter().any(has_return))
}

struct Cell<'a> {
    fact: StateCell,
    setter: Option<SymbolId>,
    initial: Option<&'a Expression<'a>>,
}

fn declaration<'a>(cx: &Cx<'_, 'a>, node: NodeId, span: SourceSpan) -> Option<&'a VariableDeclarator<'a>> {
    cx.ancestors(node).take_while(|(_, kind)| !is_function(kind)).find_map(|(_, kind)| match kind {
        AstKind::VariableDeclarator(d) if d.init.as_ref()?.get_inner_expression().span() == span => Some(d),
        _ => None,
    })
}

fn cell<'a>(cx: &Cx<'_, 'a>, call: &'a CallExpression<'a>, hook: &str) -> Option<Cell<'a>> {
    let d = declaration(cx, call.node_id(), call.span)?;
    let (binding, setter) = match &d.id {
        BindingPattern::ArrayPattern(pair) => {
            let binding = pair.elements.first()?.as_binding_pattern()?.get_binding_identifier()?;
            let setter = pair.elements.get(1).and_then(|element| element.as_binding_pattern()?.get_binding_identifier());
            (binding, setter)
        }
        BindingPattern::BindingIdentifier(binding) => (binding.as_ref(), None),
        _ => return None,
    };
    let initial = call.arguments.get(usize::from(hook == "useReducer")).and_then(Argument::as_expression);
    let type_arg = call.type_arguments.as_ref().and_then(|a| a.params.first());
    let tuple_type = d.type_annotation.as_ref().map(|t| &t.type_annotation).and_then(|t| match t {
        TSType::TSTupleType(t) => t.element_types.first()?.as_ts_type(),
        t => Some(t),
    });
    let nullable = initial.is_some_and(|e| nullish(cx.semantic, e))
        || (initial.is_none() && hook == "useState")
        || type_arg.is_some_and(nullable_type)
        || tuple_type.is_some_and(nullable_type)
        || initial.is_some_and(|e| matches!(e, Expression::TSAsExpression(a) if nullable_type(&a.type_annotation)));
    Some(Cell {
        fact: StateCell {
            name: binding.name.to_string(),
            setter: setter.map(|s| s.name.to_string()),
            nullable,
            span: cx.span(call.span.start, call.span.end),
        },
        setter: setter.and_then(|id| id.symbol_id.get()),
        initial,
    })
}

fn nullable_type(t: &TSType) -> bool {
    match t {
        TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_) => true,
        TSType::TSUnionType(t) => t.types.iter().any(nullable_type),
        TSType::TSParenthesizedType(t) => nullable_type(&t.type_annotation),
        _ => false,
    }
}

fn nullish(semantic: &Semantic, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined" && reference_symbol(semantic, id).is_none(),
        Expression::UnaryExpression(e) => e.operator == UnaryOperator::Void && e.argument.is_literal(),
        _ => false,
    }
}

fn constant(semantic: &Semantic, e: &Expression) -> bool {
    let e = e.get_inner_expression();
    e.is_literal()
        || nullish(semantic, e)
        || e.is_no_substitution_template()
        || match e {
            Expression::UnaryExpression(u) => {
                matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus) && u.argument.is_number_literal()
            }
            Expression::ArrayExpression(a) => a
                .elements
                .iter()
                .all(|e| matches!(e, ArrayExpressionElement::Elision(_)) || e.as_expression().is_some_and(|e| constant(semantic, e))),
            Expression::ObjectExpression(o) => o
                .properties
                .iter()
                .all(|p| matches!(p, ObjectPropertyKind::ObjectProperty(p) if key_name(&p.key).is_some() && constant(semantic, &p.value))),
            _ => false,
        }
}

fn disable(cx: &Cx, call: &CallExpression, comments: &[(&str, Span)]) -> Option<Span> {
    let first = cx.span(call.span.start, call.span.start).line;
    let last = cx.span(call.span.end, call.span.end).line;
    let deps = call.arguments.get(1).map(|a| cx.span(a.span().start, a.span().end));
    let on_hook = |line| line == first || line == last || deps.is_some_and(|s| s.line <= line && line <= cx.span(s.end, s.end).line);
    comments.iter().find_map(|(directive, span)| {
        let end = cx.span(span.end, span.end).line;
        let applies = if directive.starts_with("eslint-disable-next-line") {
            on_hook(end + 1)
        } else if directive.starts_with("eslint-disable-line") {
            on_hook(span.line)
        } else {
            on_hook(span.line) || (span.end <= call.span.start && first == end + 1)
        };
        applies.then_some(*span)
    })
}

fn argument<'a>(call: &'a CallExpression<'a>, index: usize) -> Option<&'a Expression<'a>> {
    call.arguments.get(index)?.as_expression().map(Expression::get_inner_expression)
}

fn effect(cx: &Cx, call: &CallExpression, cells: &[Cell], refs: &BTreeSet<SymbolId>, deps_disabled: Option<Span>) -> Effect {
    let mut effect = Effect {
        span: cx.span(call.span.start, call.span.end),
        deps: match argument(call, 1) {
            Some(Expression::ArrayExpression(a)) => {
                Some(a.elements.iter().filter_map(|e| root_name(e.as_expression()?)).map(str::to_owned).collect())
            }
            _ => None,
        },
        sets: Vec::new(),
        cleanup: false,
        outside: false,
        awaits_before_set: false,
        cancels: false,
        deps_disabled,
        acquires: Vec::new(),
    };
    let Some(body) = argument(call, 0).and_then(|e| function_value(cx, e)) else { return effect };
    let run = EffectRun::new(cx, body);
    effect.cleanup = !run.cleanup.is_empty() || !run.returned_disposers.is_empty();
    let mut direct_resets = BTreeSet::new();
    for node in &run.nodes {
        match node.kind() {
            AstKind::CallExpression(call) => {
                if let Some(cell) = cell_set_by(cx, call, cells) {
                    let value_const = call.arguments.len() <= 1
                        && argument(call, 0).map_or(call.arguments.is_empty(), |value| {
                            constant(cx.semantic, value) || cell.initial.is_some_and(|initial| same_value(cx, value, initial))
                        });
                    let guarded = is_guarded_set(cx, body, call);
                    effect.sets.push(SetCall {
                        cell: cell.fact.name.clone(),
                        value_const,
                        guarded,
                        span: cx.span(call.span.start, call.span.end),
                    });
                    effect.awaits_before_set |= run.after_async_step(call);
                    effect.cancels |= run.flag_guards(call);
                    if value_const {
                        direct_resets.insert(call.node_id());
                    }
                } else {
                    effect.outside = true;
                }
            }
            AstKind::AssignmentExpression(a) if private_ref_reset(cx, a, refs) => {
                direct_resets.insert(a.node_id());
            }
            AstKind::AssignmentExpression(_) | AstKind::UpdateExpression(_) | AstKind::NewExpression(_) => effect.outside = true,
            AstKind::StaticMemberExpression(m) if m.property.name == "current" => {
                effect.outside |= !matches!(cx.parent(node.id()).1, AstKind::AssignmentExpression(a) if private_ref_reset(cx, a, refs));
            }
            AstKind::IdentifierReference(id)
                if matches!(id.name.as_str(), "window" | "document" | "navigator" | "localStorage" | "sessionStorage") =>
            {
                effect.outside |= symbol(cx, id).is_none();
            }
            _ => {}
        }
        effect.acquires.extend(acquisition(&run, node, refs));
    }
    // A constant reset with other work in its body is ineligible for replacement by a key.
    if !effect.cleanup && !effect.sets.is_empty() && effect.sets.iter().all(|set| set.value_const) {
        effect.outside |= !only_resets(cx, body, &direct_resets);
    }
    effect.cancels |= run.passes_signal() || run.aborts_controller();
    effect
}

fn cell_set_by<'c>(cx: &Cx, call: &CallExpression, cells: &'c [Cell]) -> Option<&'c Cell<'c>> {
    let id = call.callee.get_identifier_reference()?;
    let setter = symbol(cx, id)?;
    cells.iter().find(|c| c.setter == Some(setter))
}

fn is_guarded_set(cx: &Cx, body: NodeId, call: &CallExpression) -> bool {
    let body_span = cx.semantic.nodes().kind(body).span();
    let has_early_return = |statements: &[Statement]| {
        statements.iter().take_while(|s| s.span().end <= call.span.start).any(|s| {
            let Statement::IfStatement(i) = s else { return false };
            ends_in_return(&i.consequent) || i.alternate.as_ref().is_some_and(ends_in_return)
        })
    };
    cx.ancestors(call.node_id()).take_while(|(id, _)| *id != body).any(|(_, kind)| match kind {
        AstKind::IfStatement(_) | AstKind::ConditionalExpression(_) | AstKind::LogicalExpression(_) | AstKind::SwitchStatement(_) => true,
        AstKind::BlockStatement(b) if body_span.contains_inclusive(b.span) => has_early_return(&b.body),
        AstKind::FunctionBody(b) if body_span.contains_inclusive(b.span) => has_early_return(&b.statements),
        _ => false,
    })
}

fn ends_in_return(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(ends_in_return),
        _ => false,
    }
}

fn same_value(cx: &Cx, a: &Expression, b: &Expression) -> bool {
    let (a, b) = (a.get_inner_expression(), b.get_inner_expression());
    value_key(cx, a) == value_key(cx, b)
}

fn private_ref_reset(cx: &Cx, a: &AssignmentExpression, refs: &BTreeSet<SymbolId>) -> bool {
    a.operator == AssignmentOperator::Assign
        && constant(cx.semantic, &a.right)
        && a.left.as_member_expression().is_some_and(|m| {
            m.static_property_name().is_some_and(|name| name == "current")
                && m.object().get_identifier_reference().and_then(|id| symbol(cx, id)).is_some_and(|id| refs.contains(&id))
        })
}

fn only_resets(cx: &Cx, body: NodeId, resets: &BTreeSet<NodeId>) -> bool {
    let kind = cx.semantic.nodes().kind(body);
    let expr = |e: &Expression| resets.contains(&e.get_inner_expression().node_id());
    if let AstKind::ArrowFunctionExpression(arrow) = kind
        && let Some(e) = arrow.body.as_expression()
    {
        return expr(e);
    }
    function_statements(&kind).is_some_and(|statements| {
        statements.iter().all(|s| match s {
            Statement::ExpressionStatement(s) => expr(&s.expression),
            Statement::EmptyStatement(_) => true,
            _ => false,
        })
    })
}

fn function_value(cx: &Cx, expression: &Expression) -> Option<NodeId> {
    let expression = expression.get_inner_expression();
    if expression.is_function() {
        return Some(expression.node_id());
    }
    let id = symbol(cx, expression.get_identifier_reference()?)?;
    let node = cx.semantic.scoping().symbol_declaration(id);
    match cx.semantic.nodes().kind(node) {
        AstKind::Function(f) if f.body.is_some() => Some(node),
        AstKind::VariableDeclarator(d) => {
            let init = d.init.as_ref()?.get_inner_expression();
            init.is_function().then(|| init.node_id())
        }
        _ => None,
    }
}

fn variable<'a>(cx: &Cx<'_, 'a>, e: &Expression) -> Option<&'a VariableDeclarator<'a>> {
    let id = symbol(cx, e.get_identifier_reference()?)?;
    match cx.semantic.nodes().kind(cx.semantic.scoping().symbol_declaration(id)) {
        AstKind::VariableDeclarator(d) => Some(d),
        _ => None,
    }
}

struct EffectRun<'s, 'a> {
    cx: &'s Cx<'s, 'a>,
    nodes: Vec<&'s AstNode<'a>>,
    cleanup: BTreeSet<NodeId>,
    cleanup_nodes: Vec<&'s AstNode<'a>>,
    returned_disposers: BTreeSet<NodeId>,
    promise_callbacks: BTreeSet<NodeId>,
}

impl<'s, 'a> EffectRun<'s, 'a> {
    fn new(cx: &'s Cx<'s, 'a>, body: NodeId) -> Self {
        let kind = cx.semantic.nodes().kind(body);
        let mut returns = Vec::new();
        if let AstKind::ArrowFunctionExpression(f) = kind {
            returns.extend(f.body.as_expression());
        }
        for node in subtree(cx, body) {
            if let AstKind::ReturnStatement(r) = node.kind()
                && cx.enclosing_function(node.id()) == Some(body)
            {
                returns.extend(r.argument.as_ref());
            }
        }
        let cleanup: BTreeSet<_> = returns.iter().filter_map(|e| function_value(cx, e)).collect();
        let cleanup_nodes = cleanup.iter().flat_map(|f| subtree(cx, *f).filter(|n| cx.enclosing_function(n.id()) == Some(*f))).collect();
        let returned_disposers = returns.into_iter().filter_map(|e| returned_disposer(cx, e)).collect();
        let mut executing = BTreeSet::from([body]);
        let mut promise_callbacks = BTreeSet::new();
        let mut nodes = Vec::new();
        for node in subtree(cx, body) {
            let Some(owner) = cx.enclosing_function(node.id()) else { continue };
            if !executing.contains(&owner) {
                continue;
            }
            if is_function(&node.kind()) {
                if cleanup.contains(&node.id()) {
                    continue;
                }
                if let Some(after_promise) = invoked(cx, node.id(), owner) {
                    executing.insert(node.id());
                    if after_promise || promise_callbacks.contains(&owner) {
                        promise_callbacks.insert(node.id());
                    }
                }
            } else {
                nodes.push(node);
            }
        }
        Self { cx, nodes, cleanup, cleanup_nodes, returned_disposers, promise_callbacks }
    }

    fn setters<'r>(&'r self, hooks: &'r Hooks<'a>) -> impl Iterator<Item = &'a CallExpression<'a>> + 'r {
        self.nodes.iter().filter_map(|n| match n.kind() {
            AstKind::CallExpression(c) if is_state_setter(self.cx, hooks, &c.callee) => Some(c),
            _ => None,
        })
    }

    fn after_async_step(&self, set: &CallExpression) -> bool {
        self.cx.enclosing_function(set.node_id()).is_some_and(|f| self.promise_callbacks.contains(&f))
            || self.last_await_before(set).is_some()
    }

    fn last_await_before(&self, set: &CallExpression) -> Option<u32> {
        let cx = self.cx;
        let owner = cx.enclosing_function(set.node_id());
        self.nodes
            .iter()
            .filter_map(|n| match n.kind() {
                AstKind::AwaitExpression(a)
                    if !a.span.contains_inclusive(set.span) && a.span.end <= set.span.end && owner == cx.enclosing_function(n.id()) =>
                {
                    Some(a.span.end)
                }
                _ => None,
            })
            .max()
    }

    fn passes_signal(&self) -> bool {
        self.nodes.iter().any(|n| match n.kind() {
            AstKind::CallExpression(c) if !matches!(callee_name(&c.callee), Some("addEventListener" | "on")) => {
                c.arguments.iter().filter_map(Argument::as_expression).any(|e| {
                    let e = e.get_inner_expression();
                    option(self.cx, e, "signal").is_some_and(present_signal)
                        || matches!(e, Expression::Identifier(id) if id.name == "signal")
                        || e.as_member_expression().and_then(MemberExpression::static_property_name).is_some_and(|name| name == "signal")
                })
            }
            _ => false,
        })
    }

    fn aborts_controller(&self) -> bool {
        self.cleanup_nodes.iter().any(|n| {
            let AstKind::CallExpression(c) = n.kind() else { return false };
            let Some(member) = c.callee.get_inner_expression().as_member_expression() else { return false };
            member.static_property_name().is_some_and(|name| name == "abort")
                && variable(self.cx, member.object())
                    .and_then(|d| d.init.as_ref())
                    .is_some_and(|e| matches!(e.get_inner_expression(), Expression::NewExpression(n) if callee_name(&n.callee) == Some("AbortController")))
        })
    }

    fn flag_guards(&self, set: &CallExpression) -> bool {
        let cx = self.cx;
        let last_await = self.last_await_before(set).unwrap_or_default();
        self.cleanup_nodes.iter().any(|n| {
            let AstKind::AssignmentExpression(a) = n.kind() else { return false };
            let Expression::BooleanLiteral(value) = a.right.get_inner_expression() else { return false };
            a.operator == AssignmentOperator::Assign && guarded_set(cx, set, &target_key(cx, &a.left), value.value, last_await)
        })
    }
}

/// A literal callback runs here only if it is invoked or attached to a promise.
fn invoked(cx: &Cx, function: NodeId, owner: NodeId) -> Option<bool> {
    let invocation = |id| {
        let (_, parent) = cx.parent(id);
        let AstKind::CallExpression(call) = parent else { return None };
        let span = cx.semantic.nodes().kind(id).span();
        if call.callee.get_inner_expression().span() == span {
            return Some(false);
        }
        let promise = call.callee.get_inner_expression().as_member_expression().is_some()
            && matches!(callee_name(&call.callee), Some("then" | "catch" | "finally"))
            && call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| e.get_inner_expression().span() == span));
        promise.then_some(true)
    };
    if let Some(after_promise) = invocation(function) {
        return Some(after_promise);
    }
    let id = cx.function_symbol(function)?;
    cx.semantic
        .scoping()
        .get_resolved_references(id)
        .filter(|r| cx.enclosing_function(r.node_id()) == Some(owner))
        .filter_map(|r| invocation(r.node_id()))
        .max()
}

fn returned_disposer(cx: &Cx, e: &Expression) -> Option<NodeId> {
    let e = variable(cx, e).and_then(|d| d.init.as_ref()).unwrap_or(e).get_inner_expression();
    let Expression::CallExpression(call) = e else { return None };
    matches!(callee_name(&call.callee), Some("subscribe" | "watch")).then(|| call.node_id())
}

fn async_function(kind: AstKind) -> bool {
    match kind {
        AstKind::Function(f) => f.r#async,
        AstKind::ArrowFunctionExpression(f) => f.r#async,
        _ => false,
    }
}

pub(super) fn uncancelled_async_set<'a>(cx: &Cx<'_, 'a>, hooks: &Hooks<'a>, hook: &CallExpression<'a>) -> bool {
    let Some(body) = argument(hook, 0).and_then(|e| function_value(cx, e)) else { return false };
    let run = EffectRun::new(cx, body);
    if run.passes_signal() || run.aborts_controller() {
        return false;
    }
    run.setters(hooks).any(|set| {
        let asynchronous =
            run.after_async_step(set) || cx.enclosing_function(set.node_id()).is_some_and(|f| async_function(cx.semantic.nodes().kind(f)));
        asynchronous && !run.flag_guards(set)
    })
}

fn is_state_setter(cx: &Cx, hooks: &Hooks, callee: &Expression) -> bool {
    let Some(id) = callee.get_identifier_reference() else { return false };
    let setter_name = id.name.strip_prefix("set").is_some_and(|suffix| suffix.starts_with(char::is_uppercase))
        && !matches!(id.name.as_str(), "setTimeout" | "setInterval" | "setImmediate");
    let Some(binding) = symbol(cx, id) else { return setter_name };
    let declaration = cx.semantic.nodes().kind(cx.semantic.scoping().symbol_declaration(binding));
    if let AstKind::VariableDeclarator(d) = declaration
        && let BindingPattern::ArrayPattern(pair) = &d.id
        && let Some(Expression::CallExpression(call)) = d.init.as_ref().map(Expression::get_inner_expression)
        && matches!(hooks.name(cx, &call.callee), Some("useState" | "useReducer"))
    {
        return pair.elements.get(1).and_then(|e| e.as_binding_pattern()?.get_binding_identifier()?.symbol_id.get()) == Some(binding);
    }
    setter_name && matches!(declaration, AstKind::FormalParameter(_) | AstKind::VariableDeclarator(_))
}

fn guarded_set(cx: &Cx, set: &CallExpression, flag: &ValueKey, cancelled: bool, last_await: u32) -> bool {
    let truth = |test: &Expression| {
        if test.span().start < last_await {
            return None;
        }
        value_when_cancelled(cx, test, flag, cancelled)
    };
    cx.ancestors(set.node_id()).take_while(|(_, kind)| !is_function(kind)).any(|(_, kind)| match kind {
        AstKind::IfStatement(i) => truth(&i.test).is_some_and(|t| {
            let excluded = if t { i.alternate.as_ref() } else { Some(&i.consequent) };
            excluded.is_some_and(|s| s.span().contains_inclusive(set.span))
        }),
        AstKind::ConditionalExpression(e) => truth(&e.test).is_some_and(|t| {
            let excluded = if t { &e.alternate } else { &e.consequent };
            excluded.span().contains_inclusive(set.span)
        }),
        AstKind::LogicalExpression(e) if e.right.span().contains_inclusive(set.span) => {
            truth(&e.left).is_some_and(|t| (t && e.operator == LogicalOperator::Or) || (!t && e.operator == LogicalOperator::And))
        }
        AstKind::BlockStatement(b) => has_cancel_return(&b.body, set.span, &truth),
        AstKind::FunctionBody(b) => has_cancel_return(&b.statements, set.span, &truth),
        _ => false,
    })
}

fn value_when_cancelled(cx: &Cx, test: &Expression, flag: &ValueKey, cancelled: bool) -> Option<bool> {
    let test = test.get_inner_expression();
    if value_key(cx, test) == *flag {
        return Some(cancelled);
    }
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            value_when_cancelled(cx, &u.argument, flag, cancelled).map(|value| !value)
        }
        Expression::LogicalExpression(e) => {
            let left = value_when_cancelled(cx, &e.left, flag, cancelled);
            let right = value_when_cancelled(cx, &e.right, flag, cancelled);
            match e.operator {
                LogicalOperator::And if left == Some(false) || right == Some(false) => Some(false),
                LogicalOperator::Or if left == Some(true) || right == Some(true) => Some(true),
                _ => None,
            }
        }
        _ => None,
    }
}

fn has_cancel_return(statements: &[Statement], set: SourceSpan, truth: &impl Fn(&Expression) -> Option<bool>) -> bool {
    fn returns(s: &Statement) -> bool {
        match s {
            Statement::ReturnStatement(_) => true,
            Statement::BlockStatement(b) => b.body.iter().any(returns),
            _ => false,
        }
    }
    statements.iter().take_while(|s| s.span().end <= set.start).any(|s| {
        let Statement::IfStatement(i) = s else { return false };
        match truth(&i.test) {
            Some(true) => returns(&i.consequent),
            Some(false) => i.alternate.as_ref().is_some_and(returns),
            None => false,
        }
    })
}

#[derive(PartialEq, Eq)]
enum ValueKey {
    Binding(SymbolId),
    Name(String),
    Member(Box<ValueKey>, String),
    String(String),
    Expression(String),
}

fn identifier_key(cx: &Cx, id: &IdentifierReference) -> ValueKey {
    symbol(cx, id).map_or_else(|| ValueKey::Name(id.name.to_string()), ValueKey::Binding)
}

fn member_key(cx: &Cx, member: &MemberExpression) -> Option<ValueKey> {
    let name = member.static_property_name()?;
    Some(ValueKey::Member(Box::new(value_key(cx, member.object())), name.as_str()?.to_owned()))
}

fn value_key(cx: &Cx, e: &Expression) -> ValueKey {
    let e = e.get_inner_expression();
    match e {
        Expression::Identifier(id) => identifier_key(cx, id),
        Expression::StringLiteral(s) if s.value.as_str().is_some() => ValueKey::String(s.value.as_str().unwrap_or_default().to_owned()),
        _ => e
            .as_member_expression()
            .and_then(|m| member_key(cx, m))
            .unwrap_or_else(|| ValueKey::Expression(e.span().source_text(cx.text()).to_owned())),
    }
}

fn target_key(cx: &Cx, e: &AssignmentTarget) -> ValueKey {
    match e {
        AssignmentTarget::AssignmentTargetIdentifier(id) => identifier_key(cx, id),
        _ => e
            .as_member_expression()
            .and_then(|m| member_key(cx, m))
            .unwrap_or_else(|| ValueKey::Expression(e.span().source_text(cx.text()).to_owned())),
    }
}

fn option<'a>(cx: &Cx<'_, 'a>, e: &'a Expression<'a>, name: &str) -> Option<&'a Expression<'a>> {
    let e = variable(cx, e).and_then(|d| d.init.as_ref()).unwrap_or(e).get_inner_expression();
    let Expression::ObjectExpression(o) = e else { return None };
    o.properties.iter().rev().find_map(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) if key_name(&p.key) == Some(name) => Some(p.value.get_inner_expression()),
        _ => None,
    })
}

fn present_signal(e: &Expression) -> bool {
    matches!(e, Expression::Identifier(id) if id.name != "undefined") || e.as_member_expression().is_some() || e.is_call_expression()
}

fn acquisition(run: &EffectRun, node: &AstNode, refs: &BTreeSet<SymbolId>) -> Option<Acquire> {
    let cx = run.cx;
    let (kind, call) = match node.kind() {
        AstKind::CallExpression(c) => match callee_name(&c.callee)? {
            k @ ("setInterval" | "addEventListener" | "on") => (k, Some(c)),
            k @ ("subscribe" | "watch") if c.callee.get_inner_expression().as_member_expression().is_some() => (k, Some(c)),
            _ => return None,
        },
        AstKind::NewExpression(n) => match callee_name(&n.callee)? {
            k @ ("WebSocket"
            | "EventSource"
            | "Worker"
            | "BroadcastChannel"
            | "MutationObserver"
            | "ResizeObserver"
            | "IntersectionObserver") => (k, None),
            _ => return None,
        },
        _ => return None,
    };
    let span = node.span();
    let parent = cx.ancestors(node.id()).find(|(_, k)| {
        !matches!(
            k,
            AstKind::ParenthesizedExpression(_)
                | AstKind::TSAsExpression(_)
                | AstKind::TSNonNullExpression(_)
                | AstKind::ChainExpression(_)
                | AstKind::ConditionalExpression(_)
        )
    });
    let (handle, handle_name, stored_in_ref) = match parent.map(|(_, k)| k) {
        Some(AstKind::VariableDeclarator(d)) => {
            let id = d.id.get_binding_identifier();
            (id.and_then(|id| id.symbol_id.get()).map(ValueKey::Binding), id.map(|id| id.name.to_string()), false)
        }
        Some(AstKind::AssignmentExpression(a)) if a.right.get_inner_expression().span() == span => {
            let label = a.left.span().source_text(cx.text()).to_owned();
            let is_ref = a.left.as_member_expression().is_some_and(|m| {
                m.static_property_name().is_some_and(|name| name == "current")
                    && m.object().get_identifier_reference().and_then(|id| symbol(cx, id)).is_some_and(|id| refs.contains(&id))
            });
            (Some(target_key(cx, &a.left)), Some(label), is_ref)
        }
        _ => (None, None, false),
    };
    let receiver = call.and_then(|c| c.callee.get_inner_expression().as_member_expression()).map(MemberExpression::object);
    let receiver_key = receiver.map(|e| value_key(cx, e));
    let target = handle_name.or_else(|| receiver.map(|e| e.span().source_text(cx.text()).to_owned()));
    let options =
        call.and_then(|c| if matches!(kind, "addEventListener" | "on") { argument(c, 2) } else { c.arguments.last()?.as_expression() });
    let once = matches!(kind, "addEventListener" | "on")
        && matches!(options.and_then(|e| option(cx, e, "once")), Some(Expression::BooleanLiteral(value)) if value.value);
    let signal = options.and_then(|e| option(cx, e, "signal"));
    let released = stored_in_ref
        || once
        || run.returned_disposers.contains(&node.id())
        || run.cleanup_nodes.iter().any(|n| {
            let AstKind::CallExpression(release) = n.kind() else { return false };
            let name = callee_name(&release.callee);
            let object = release.callee.get_inner_expression().as_member_expression().map(MemberExpression::object);
            let object_key = object.map(|e| value_key(cx, e));
            if name == Some("abort")
                && let Some(controller) = signal.and_then(|e| signal_controller(cx, e))
                && object_key.as_ref() == Some(&controller)
            {
                return true;
            }
            if let Some(handle) = &handle {
                let first = argument(release, 0).map(|e| value_key(cx, e));
                let handle_receiver = object_key.as_ref() == Some(handle);
                match kind {
                    "setInterval" if name == Some("clearInterval") && first.as_ref() == Some(handle) => return true,
                    "WebSocket" | "EventSource" | "BroadcastChannel" if handle_receiver && name == Some("close") => return true,
                    "Worker" if handle_receiver && name == Some("terminate") => return true,
                    "MutationObserver" | "ResizeObserver" | "IntersectionObserver" if handle_receiver && name == Some("disconnect") => {
                        return true;
                    }
                    "subscribe" | "watch" | "on"
                        if (handle_receiver && matches!(name, Some("unsubscribe" | "dispose" | "stop")))
                            || value_key(cx, &release.callee) == *handle =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
            receiver_key == object_key && call.is_some_and(|call| removes(cx, kind, call, release))
        });
    Some(Acquire { kind: kind.to_owned(), target, released, span: cx.span(span.start, span.end) })
}

fn signal_controller(cx: &Cx, e: &Expression) -> Option<ValueKey> {
    if let Some(d) = variable(cx, e)
        && let Some(init) = &d.init
    {
        if let BindingPattern::ObjectPattern(pattern) = &d.id
            && let Some(signal) = e.get_identifier_reference().and_then(|id| symbol(cx, id))
            && pattern.properties.iter().any(|property| {
                key_name(&property.key) == Some("signal")
                    && property.value.get_binding_identifier().and_then(|id| id.symbol_id.get()) == Some(signal)
            })
        {
            return Some(value_key(cx, init));
        }
        return signal_member(cx, init);
    }
    signal_member(cx, e)
}

fn signal_member(cx: &Cx, e: &Expression) -> Option<ValueKey> {
    let member = e.get_inner_expression().as_member_expression()?;
    (member.static_property_name()? == "signal").then(|| value_key(cx, member.object()))
}

fn removes(cx: &Cx, kind: &str, call: &CallExpression, cleanup: &CallExpression) -> bool {
    let name = callee_name(&cleanup.callee);
    let matches_argument = |index| match (argument(call, index), argument(cleanup, index)) {
        (Some(a), Some(b)) => !a.is_function() && !b.is_function() && value_key(cx, a) == value_key(cx, b),
        _ => false,
    };
    match kind {
        "addEventListener" if name == Some("removeEventListener") => {
            let capture = |call: &CallExpression| {
                argument(call, 2)
                    .and_then(|e| option(cx, e, "capture").or_else(|| matches!(e, Expression::BooleanLiteral(_)).then_some(e)))
                    .is_some_and(|e| matches!(e, Expression::BooleanLiteral(b) if b.value))
            };
            matches_argument(0) && matches_argument(1) && capture(call) == capture(cleanup)
        }
        "on" if matches!(name, Some("off" | "removeListener")) => matches_argument(0) && matches_argument(1),
        "subscribe" if name == Some("unsubscribe") => matches_argument(0),
        "watch" if name == Some("unwatch") => matches_argument(0),
        _ => false,
    }
}

impl FileFacts {
    pub(crate) fn handler_reset(&self, component: &Component, text: &str) -> Option<(Span, String)> {
        let owner = &self.functions[component.function];
        let setters: BTreeMap<_, _> =
            component.cells.iter().filter(|c| c.nullable).filter_map(|cell| Some((cell.setter.as_deref()?, cell))).collect();
        let candidates: BTreeMap<_, _> = self
            .functions
            .iter()
            .filter(|f| {
                f.span != owner.span
                    && owner.span.contains(f.span)
                    && !component.effects.iter().any(|e| e.span.contains(f.span))
                    && !self.components.iter().any(|c| {
                        self.functions[c.function].span.contains(f.span)
                            && c.function != component.function
                            && owner.span.contains(self.functions[c.function].span)
                    })
            })
            .filter_map(|f| {
                let names: BTreeSet<_> =
                    f.calls.iter().filter(|c| setters.contains_key(c.name.as_str())).map(|c| c.name.as_str()).collect();
                (names.len() >= 3).then_some((f.span.start, f.span))
            })
            .collect();
        if candidates.is_empty() {
            return None;
        }
        let allocator = oxc_allocator::Allocator::default();
        let parsed = super::parse(&allocator, &self.path, text);
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let nodes = semantic.nodes();
        let mut bindings = BTreeMap::new();
        for node in nodes.iter() {
            let AstKind::VariableDeclarator(d) = node.kind() else { continue };
            let Some(init) = d.init.as_ref() else { continue };
            let BindingPattern::ArrayPattern(pair) = &d.id else { continue };
            let Some(id) = pair.elements.get(1).and_then(|e| e.as_binding_pattern()?.get_binding_identifier()) else { continue };
            let Some(cell) = setters.get(id.name.as_str()) else { continue };
            if init.get_inner_expression().span().start == cell.span.start {
                bindings.extend(id.symbol_id.get().map(|symbol| (symbol, cell.name.as_str())));
            }
        }
        let mut groups: BTreeMap<_, (Span, BTreeSet<_>)> = BTreeMap::new();
        for node in nodes.iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            let Some(id) = call.callee.get_identifier_reference().and_then(|id| reference_symbol(&semantic, id)) else { continue };
            let Some(&state) = bindings.get(&id) else { continue };
            if call.arguments.len() > 1 || !argument(call, 0).map_or(call.arguments.is_empty(), |e| constant(&semantic, e)) {
                continue;
            }
            let mut ancestors = nodes.ancestors(node.id());
            let Some(block) = ancestors.find(|n| {
                matches!(n.kind(), AstKind::BlockStatement(_) | AstKind::FunctionBody(_) | AstKind::IfStatement(_))
                    || is_function(&n.kind())
            }) else {
                continue;
            };
            let function = if is_function(&block.kind()) {
                block
            } else {
                let Some(function) = ancestors.find(|n| is_function(&n.kind())) else { continue };
                function
            };
            let Some(&span) = candidates.get(&function.span().start) else { continue };
            groups.entry(block.id()).or_insert_with(|| (span, BTreeSet::new())).1.insert(state);
        }
        groups
            .into_values()
            .find_map(|(span, states)| (states.len() >= 3).then(|| (span, states.into_iter().collect::<Vec<_>>().join("`, `"))))
    }
}
