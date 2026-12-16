//! Pack D, promises, React and JSX: one walk over a file's nodes, a rule per arm.

use super::{Cx, callee_name, key_name};
use crate::finding::Finding;
use crate::front::react::Hooks;
use crate::model::FileKind;
use crate::rules::{Rule, pack_rule};
use oxc_ast::ast::*;
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;
use oxc_syntax::operator::LogicalOperator;
use std::collections::BTreeSet;

pack_rule!(
    PROMISE_EXECUTOR_RETURN,
    "promise-executor-return",
    React,
    P1,
    Async,
    Local,
    "`new Promise((resolve) => value)` returning a value from the executor: the value is ignored",
    "call `resolve(value)`"
);

pack_rule!(
    AWAIT_INSIDE_PROMISE_COMBINATOR,
    "await-inside-promise-combinator",
    React,
    P2,
    Async,
    Local,
    "`Promise.all([await a(), await b()])`: the awaits run one after the other before `all` sees them",
    "pass the promises: `Promise.all([a(), b()])`"
);

pack_rule!(
    PROMISE_FINALLY_RETURN_VALUE,
    "promise-finally-return-value",
    React,
    P1,
    Async,
    Local,
    "`.finally(() => value)`: the callback's return value is ignored, and the promise keeps the earlier result",
    "return the value from `.then`, or leave `finally` for cleanup"
);

pack_rule!(
    INVALID_PROMISE_COMBINATOR_ARGS,
    "invalid-promise-combinator-args",
    React,
    P1,
    Async,
    Local,
    "`Promise.all(a, b)` or `Promise.race(p)` with arguments that are not one iterable of promises, in a file the checker does not check",
    "pass one array: `Promise.all([a, b])`"
);

pack_rule!(
    ACCIDENTAL_THENABLE_PROPERTY,
    "accidental-thenable-property",
    React,
    P1,
    Async,
    Shape,
    "An object or class with a `then` method that is not a promise: `await` and `resolve` call it",
    "rename the method"
);

pack_rule!(
    UNSTABLE_NESTED_COMPONENT,
    "unstable-nested-component",
    React,
    P1,
    Lifecycle,
    Local,
    "A component defined inside another component's body: each render creates a new type, so React remounts it and loses its state",
    "move the component to module level"
);

pack_rule!(
    LEAKED_JSX_RENDER_VALUE,
    "leaked-jsx-render-value",
    React,
    P1,
    Correctness,
    Local,
    "`{count && <List />}` with a number or string on the left: `0` or `''` is rendered",
    "test a boolean: `{count > 0 && <List />}`"
);

pack_rule!(
    ARRAY_INDEX_AS_JSX_KEY,
    "array-index-as-jsx-key",
    React,
    P2,
    Lifecycle,
    Local,
    "`key={index}` on a list that is reordered, filtered or prepended: React keeps the wrong item's state",
    "key by a stable id of the item"
);

pack_rule!(
    DUPLICATE_JSX_PROP,
    "duplicate-jsx-prop",
    React,
    P1,
    Correctness,
    Local,
    "Two props with one name on an element, or a prop followed by a spread that overrides it",
    "remove one, or put the spread first"
);

pack_rule!(
    VOID_DOM_ELEMENT_WITH_CHILDREN,
    "void-dom-element-with-children",
    React,
    P1,
    Correctness,
    Local,
    "`<img>`, `<input>` or `<br>` with children or `dangerouslySetInnerHTML`: React throws",
    "remove the children"
);

pack_rule!(
    UNSTABLE_MEMO_OR_CONTEXT_PROP,
    "unstable-memo-or-context-prop",
    React,
    P2,
    Lifecycle,
    Shape,
    "An object, array or function created during render passed to a memoized component or a context provider: every render invalidates it",
    "memoize the value with `useMemo` or `useCallback`"
);

pack_rule!(
    CONTROLLED_INPUT_WITHOUT_HANDLER,
    "controlled-input-without-handler",
    React,
    P2,
    Correctness,
    Local,
    "`<input value={v} />` or `checked={c}` without `onChange` or `readOnly`: the field cannot be edited",
    "add an `onChange` handler, or use `defaultValue`"
);

pack_rule!(
    REACT_BROKEN_OR_DEPRECATED_API,
    "react-broken-or-deprecated-api",
    React,
    P1,
    Lifecycle,
    Local,
    "`ReactDOM.render`, `findDOMNode`, string refs, `componentWillMount` or a `setState` call during render",
    "use `createRoot`, ref objects and the current lifecycle methods"
);

pack_rule!(
    BROKEN_ACCESSIBILITY_MARKUP,
    "broken-accessibility-markup",
    React,
    P2,
    Correctness,
    Local,
    "An `aria-*` attribute that does not exist, a `role` that is not a role, or a role without its required properties",
    "use the attribute and role names of WAI-ARIA, with their required properties"
);

/// The pack's one walk over the file.
pub fn walk<'a>(cx: &Cx<'_, 'a>, out: &mut Vec<Finding>) {
    let file = File::new(cx);
    for node in cx.of_kinds([
        AstType::NewExpression,
        AstType::CallExpression,
        AstType::ObjectExpression,
        AstType::Class,
        AstType::ExportDeclaration,
        AstType::JSXElement,
        AstType::JSXExpressionContainer,
    ]) {
        match node.kind() {
            AstKind::NewExpression(new) if is_global(cx, &new.callee, "Promise") => executor_return(cx, &new.arguments, out),
            AstKind::CallExpression(call) => {
                combinator(cx, &file, call, out);
                finally_value(cx, call, out);
                file.broken_call(cx, node.id(), call, out);
            }
            // A test builds a thenable on purpose, to prove it is rejected.
            AstKind::ObjectExpression(object) if cx.kind == FileKind::Source => thenable_object(cx, object, out),
            AstKind::Class(class) => {
                if cx.kind == FileKind::Source {
                    thenable_class(cx, class, out);
                }
                file.legacy_class(cx, class, out);
            }
            AstKind::ExportDeclaration(export) if cx.kind == FileKind::Source => thenable_export(cx, export, out),
            AstKind::JSXElement(element) => {
                file.element(cx, node.id(), element, out);
                void_children(cx, element, out);
            }
            AstKind::JSXExpressionContainer(container) => leaked_value(cx, node.id(), container, out),
            _ => {}
        }
    }
}

/// What the arms read of the whole file once.
struct File<'a> {
    hooks: Hooks<'a>,
    /// The file is one the type checker reads: its compiler errors are not repeated here.
    checked: bool,
    /// Components declared as `memo(…)`.
    memos: BTreeSet<SymbolId>,
    /// Bindings of `createContext(…)`: rendered as `<Context value>`, they provide it.
    contexts: BTreeSet<SymbolId>,
}

impl<'a> File<'a> {
    fn new(cx: &Cx<'_, 'a>) -> Self {
        let extension = cx.path().as_str().rsplit('.').next().unwrap_or_default();
        let directive = |name: &str| cx.comments().any(|(_, text)| text.trim_start().starts_with(name));
        let checked = match extension {
            "ts" | "tsx" | "mts" | "cts" => !directive("@ts-nocheck"),
            _ => directive("@ts-check"),
        };
        let mut memos = BTreeSet::new();
        let mut contexts = BTreeSet::new();
        for node in cx.of_kind(AstType::VariableDeclarator) {
            let AstKind::VariableDeclarator(d) = node.kind() else { continue };
            let Some(Expression::CallExpression(call)) = d.init.as_ref().map(Expression::get_inner_expression) else { continue };
            let Some(symbol) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) else { continue };
            match callee_name(&call.callee) {
                Some("memo") => memos.insert(symbol),
                Some("createContext") => contexts.insert(symbol),
                _ => false,
            };
        }
        File { hooks: Hooks::new(cx), checked, memos, contexts }
    }
}

/// A member's static name: `then` in `p.then`.
fn prop<'a>(member: &MemberExpression<'a>) -> Option<&'a str> {
    member.static_property_name().and_then(|n| n.as_str())
}

fn is_global(cx: &Cx, e: &Expression, name: &str) -> bool {
    matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == name && symbol(cx, id).is_none())
}

fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

/// A finding of `rule` at `span`, anchored and keyed by the node around it.
fn at(cx: &Cx, rule: &'static Rule, node: NodeId, span: oxc_span::Span, message: String) -> Finding {
    Finding { span: cx.span(span.start, span.end), ..cx.finding(rule, node, message) }
}

/// An expression that is only a value: a name, a literal, an object, a member read. A call, an
/// assignment or `void` is run for its effect, and its result being ignored is no mistake.
fn value_like(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::Identifier(id) => id.name != "undefined",
        Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::TemplateLiteral(_)
        | Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::JSXElement(_)
        | Expression::JSXFragment(_) => true,
        e => e.is_member_expression(),
    }
}

/// The function an argument passes, when it is written there: its node, its expression body or its
/// statements, and whether it is `async`.
fn callback<'a>(argument: Option<&'a Argument<'a>>) -> Option<(NodeId, Option<&'a Expression<'a>>, bool)> {
    match argument?.as_expression()?.get_inner_expression() {
        Expression::ArrowFunctionExpression(f) => Some((f.node_id.get(), f.body.as_expression(), f.r#async)),
        Expression::FunctionExpression(f) => Some((f.node_id.get(), None, f.r#async)),
        _ => None,
    }
}

/// The values the function's own `return` statements give, nested functions aside.
fn returned_values<'s, 'a>(cx: &'s Cx<'_, 'a>, function: NodeId) -> impl Iterator<Item = (NodeId, &'a Expression<'a>)> + 's {
    let span = cx.semantic.nodes().kind(function).span();
    cx.in_span(span).filter_map(move |n| match n.kind() {
        AstKind::ReturnStatement(r) if cx.enclosing_function(n.id()) == Some(function) => r.argument.as_ref().map(|a| (n.id(), a)),
        _ => None,
    })
}

// `promise-executor-return`.

fn executor_return(cx: &Cx, arguments: &[Argument], out: &mut Vec<Finding>) {
    let Some((function, expression, false)) = callback(arguments.first()) else { return };
    let message = "the executor returns a value, which the promise ignores: it settles only through `resolve` or `reject`";
    if let Some(e) = expression {
        if value_like(e) {
            out.push(at(cx, &PROMISE_EXECUTOR_RETURN, function, e.span(), message.to_string()));
        }
        return;
    }
    for (node, value) in returned_values(cx, function).filter(|(_, v)| value_like(v)) {
        out.push(at(cx, &PROMISE_EXECUTOR_RETURN, node, value.span(), message.to_string()));
    }
}

// `await-inside-promise-combinator` and `invalid-promise-combinator-args`.

fn combinator(cx: &Cx, file: &File, call: &CallExpression, out: &mut Vec<Finding>) {
    let Some(member) = call.callee.get_inner_expression().as_member_expression() else { return };
    let Some(name @ ("all" | "allSettled" | "race" | "any")) = prop(member) else { return };
    // In a file the checker reads, `await-non-promise` reports the awaited element itself.
    if !is_global(cx, member.object(), "Promise") || file.checked {
        return;
    }
    if let Some(Expression::ArrayExpression(array)) =
        call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        && array.elements.len() > 1
    {
        let awaited = array
            .elements
            .iter()
            .filter_map(ArrayExpressionElement::as_expression)
            .find(|e| matches!(e.get_inner_expression(), Expression::AwaitExpression(_)));
        if let Some(e) = awaited {
            let message = format!(
                "`await` inside `Promise.{name}([…])` waits before `{name}` sees the promise: the others wait behind it, and one that rejects meanwhile is unhandled"
            );
            out.push(at(cx, &AWAIT_INSIDE_PROMISE_COMBINATOR, call.node_id.get(), e.span(), message));
        }
    }
    let wrong = match call.arguments.as_slice() {
        [] => Some("no argument"),
        [argument] => match argument.as_expression().map(Expression::get_inner_expression) {
            Some(Expression::ObjectExpression(_)) => Some("an object"),
            Some(Expression::NumericLiteral(_) | Expression::BooleanLiteral(_)) => Some("a primitive"),
            Some(Expression::NewExpression(n)) if is_global(cx, &n.callee, "Promise") => Some("one promise"),
            _ => None,
        },
        [_, _, ..] if !call.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_))) => Some("several arguments"),
        _ => None,
    };
    if let Some(wrong) = wrong {
        let message = format!("`Promise.{name}` is given {wrong}, not one iterable of promises: it rejects, or reads only the first");
        out.push(cx.finding(&INVALID_PROMISE_COMBINATOR_ARGS, call.node_id.get(), message));
    }
}

// `promise-finally-return-value`.

fn finally_value(cx: &Cx, call: &CallExpression, out: &mut Vec<Finding>) {
    let Some(member) = call.callee.get_inner_expression().as_member_expression() else { return };
    if prop(member) != Some("finally") {
        return;
    }
    let Some((function, expression, _)) = callback(call.arguments.first()) else { return };
    let message = "the `finally` callback returns a value, which the promise ignores: it keeps the earlier result";
    let values: Vec<(NodeId, &Expression)> = match expression {
        Some(e) => vec![(function, e)],
        None => returned_values(cx, function).collect(),
    };
    for (node, value) in values.into_iter().filter(|(_, v)| value_like(v)) {
        out.push(at(cx, &PROMISE_FINALLY_RETURN_VALUE, node, value.span(), message.to_string()));
    }
}

// `accidental-thenable-property`.

/// A `then` that takes no callback, or never reads the one it takes, is no promise's `then`: `await`
/// calls it and then waits forever.
fn accidental_then(cx: &Cx, params: &FormalParameters) -> bool {
    let Some(first) = params.items.first() else { return true };
    let BindingPattern::BindingIdentifier(id) = &first.pattern else { return false };
    id.symbol_id.get().is_some_and(|s| cx.semantic.scoping().get_resolved_references(s).next().is_none())
}

const THENABLE: &str = "`await` and `resolve` call a `then` method: this one takes no callback, so awaiting the object never finishes";

fn property_key<'a>(property: &ObjectPropertyKind<'a>) -> Option<&'a str> {
    match property {
        ObjectPropertyKind::ObjectProperty(p) => key_name(&p.key),
        ObjectPropertyKind::MethodProperty(m) => key_name(&m.key),
        ObjectPropertyKind::SpreadProperty(_) => None,
    }
}

fn thenable_object(cx: &Cx, object: &ObjectExpression, out: &mut Vec<Finding>) {
    if object.properties.iter().any(|p| property_key(p) == Some("catch")) {
        return;
    }
    for property in object.properties.iter().filter(|p| property_key(p) == Some("then")) {
        let (node, params) = match property {
            ObjectPropertyKind::MethodProperty(m) => (m.node_id.get(), &*m.value.params),
            ObjectPropertyKind::ObjectProperty(p) => match p.value.get_inner_expression() {
                Expression::FunctionExpression(f) => (p.node_id.get(), &*f.params),
                Expression::ArrowFunctionExpression(f) => (p.node_id.get(), &*f.params),
                _ => continue,
            },
            ObjectPropertyKind::SpreadProperty(_) => continue,
        };
        if accidental_then(cx, params) {
            out.push(cx.finding(&ACCIDENTAL_THENABLE_PROPERTY, node, THENABLE.to_string()));
        }
    }
}

fn thenable_class(cx: &Cx, class: &Class, out: &mut Vec<Finding>) {
    let method = |name: &str| {
        class.body.body.iter().find_map(|e| match e {
            ClassElement::MethodDefinition(m) if !m.r#static && key_name(&m.key) == Some(name) => Some(m),
            _ => None,
        })
    };
    if method("catch").is_some() || class.heritage.is_some() {
        return;
    }
    if let Some(then) = method("then")
        && accidental_then(cx, &then.value.params)
    {
        out.push(cx.finding(&ACCIDENTAL_THENABLE_PROPERTY, then.node_id.get(), THENABLE.to_string()));
    }
}

fn thenable_export(cx: &Cx, export: &ExportDeclaration, out: &mut Vec<Finding>) {
    let named = match &export.declaration {
        Declaration::FunctionDeclaration(f) => f.id.as_ref().is_some_and(|id| id.name == "then"),
        Declaration::VariableDeclaration(v) => {
            v.declarations.iter().any(|d| d.id.get_binding_identifier().is_some_and(|id| id.name == "then"))
        }
        _ => false,
    };
    if named {
        let message = "the module exports `then`, so its namespace is a thenable: `await import(…)` calls it instead of giving the module"
            .to_string();
        out.push(cx.finding(&ACCIDENTAL_THENABLE_PROPERTY, export.node_id.get(), message));
    }
}

// JSX elements: nested components, keys, duplicate props, memo and context values, controlled
// inputs, string refs, accessibility markup.

fn attributes<'b, 'a>(opening: &'b JSXOpeningElement<'a>) -> impl Iterator<Item = (&'b str, &'b JSXAttribute<'a>)> + 'b {
    opening.attributes.iter().filter_map(|item| match item {
        JSXAttributeItem::Attribute(a) => match &a.name {
            JSXAttributeName::Identifier(id) => Some((id.name.as_str(), &**a)),
            JSXAttributeName::NamespacedName(_) => None,
        },
        JSXAttributeItem::SpreadAttribute(_) => None,
    })
}

fn spreads(opening: &JSXOpeningElement) -> bool {
    opening.attributes.iter().any(|a| matches!(a, JSXAttributeItem::SpreadAttribute(_)))
}

/// The expression in `name={…}`.
fn expression<'b, 'a>(attribute: &'b JSXAttribute<'a>) -> Option<&'b Expression<'a>> {
    match attribute.value.as_ref()? {
        JSXAttributeValue::ExpressionContainer(c) => c.expression.as_expression().map(Expression::get_inner_expression),
        _ => None,
    }
}

/// A lowercase tag: a DOM element.
fn intrinsic<'b>(opening: &'b JSXOpeningElement) -> Option<&'b str> {
    match &opening.name {
        JSXElementName::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

/// The declaration a name stands for, with the function it is written in.
fn declared<'a>(cx: &Cx<'_, 'a>, symbol: SymbolId) -> (NodeId, AstKind<'a>) {
    let node = cx.semantic.scoping().symbol_declaration(symbol);
    (node, cx.semantic.nodes().kind(node))
}

/// The `const …` declarator that binds `symbol`, destructuring included.
fn declarator<'a>(cx: &Cx<'_, 'a>, symbol: SymbolId) -> Option<(NodeId, &'a VariableDeclarator<'a>)> {
    let (node, kind) = declared(cx, symbol);
    std::iter::once((node, kind)).chain(cx.ancestors(node)).take_while(|(_, k)| !super::is_function(k)).find_map(|(n, k)| match k {
        AstKind::VariableDeclarator(d) => Some((n, d)),
        _ => None,
    })
}

/// A component's body: a function whose name starts with a capital letter.
fn component(cx: &Cx, function: NodeId) -> bool {
    cx.function_name(function).is_some_and(|n| n.starts_with(char::is_uppercase))
}

/// A value made anew each time the code runs: an object, array or function literal, or a variable of
/// the same function holding one.
fn fresh(cx: &Cx, e: &Expression, function: NodeId) -> bool {
    match e.get_inner_expression() {
        Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::FunctionExpression(_) => true,
        Expression::Identifier(id) => symbol(cx, id).is_some_and(|s| match declared(cx, s).1 {
            AstKind::VariableDeclarator(d) => {
                cx.enclosing_function(declared(cx, s).0) == Some(function)
                    && d.init.as_ref().is_some_and(|init| {
                        matches!(
                            init.get_inner_expression(),
                            Expression::ObjectExpression(_)
                                | Expression::ArrayExpression(_)
                                | Expression::ArrowFunctionExpression(_)
                                | Expression::FunctionExpression(_)
                        )
                    })
            }
            AstKind::Function(_) => cx.enclosing_function(declared(cx, s).0) == Some(function),
            _ => false,
        }),
        _ => false,
    }
}

const VOID_ELEMENTS: &[&str] =
    &["area", "base", "br", "col", "embed", "hr", "img", "input", "keygen", "link", "meta", "param", "source", "track", "wbr"];

fn void_children(cx: &Cx, element: &JSXElement, out: &mut Vec<Finding>) {
    let opening = &element.opening_element;
    let Some(tag) = intrinsic(opening).filter(|t| VOID_ELEMENTS.contains(t)) else { return };
    let children = element.children.iter().any(|c| !matches!(c, JSXChild::Text(t) if t.value.as_str().trim().is_empty()));
    let attribute = attributes(opening).find(|(n, _)| matches!(*n, "children" | "dangerouslySetInnerHTML")).map(|(n, _)| n);
    let what = match (children, attribute) {
        (true, _) => "children".to_string(),
        (false, Some(name)) => format!("`{name}`"),
        (false, None) => return,
    };
    let message = format!("`<{tag}>` is a void element and cannot have {what}: React throws");
    out.push(cx.finding(&VOID_DOM_ELEMENT_WITH_CHILDREN, opening.node_id.get(), message));
}

impl<'a> File<'a> {
    fn element(&self, cx: &Cx<'_, 'a>, node: NodeId, element: &JSXElement<'a>, out: &mut Vec<Finding>) {
        let opening = &*element.opening_element;
        let function = cx.enclosing_function(node);
        self.nested_component(cx, node, opening, function, out);
        self.props(cx, opening, out);
        if let Some(function) = function.filter(|f| component(cx, *f)) {
            self.unstable_values(cx, opening, function, out);
        }
        index_key(cx, opening, out);
        if let Some(tag) = intrinsic(opening) {
            controlled(cx, tag, opening, out);
            accessibility(cx, tag, opening, out);
        }
        for (name, attribute) in attributes(opening) {
            if name == "ref"
                && let Some(JSXAttributeValue::StringLiteral(_)) = &attribute.value
            {
                let message = "a string ref was removed in React 19: the ref is never set".to_string();
                out.push(cx.finding(&REACT_BROKEN_OR_DEPRECATED_API, attribute.node_id.get(), message));
            }
        }
    }

    /// `<Inner />` where `Inner` is a function written in the body of the component rendering it.
    fn nested_component(
        &self,
        cx: &Cx<'_, 'a>,
        node: NodeId,
        opening: &JSXOpeningElement<'a>,
        function: Option<NodeId>,
        out: &mut Vec<Finding>,
    ) {
        let JSXElementName::IdentifierReference(id) = &opening.name else { return };
        let Some(symbol) = symbol(cx, id) else { return };
        let (declaration, kind) = declared(cx, symbol);
        let defines = match kind {
            AstKind::Function(_) => true,
            AstKind::VariableDeclarator(d) => {
                matches!(
                    d.init.as_ref().map(Expression::get_inner_expression),
                    Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                )
            }
            _ => false,
        };
        let Some(outer) = cx.enclosing_function(declaration).filter(|f| defines && component(cx, *f)) else { return };
        let inner = match kind {
            AstKind::Function(f) => f.node_id.get(),
            AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
                Some(Expression::ArrowFunctionExpression(f)) => f.node_id.get(),
                Some(Expression::FunctionExpression(f)) => f.node_id.get(),
                _ => return,
            },
            _ => return,
        };
        if !self.holds_state(cx, inner) {
            return;
        }
        // The element is rendered by the component the inner one is written in.
        let rendered = function.is_some_and(|f| f == outer || cx.ancestors(node).any(|(a, _)| a == outer));
        // Reported once, at the first element that renders it.
        let references = cx.semantic.scoping().get_resolved_references(symbol).map(|r| r.node_id());
        let first = references.filter(|n| matches!(cx.parent(*n).1, AstKind::JSXOpeningElement(_))).min();
        if rendered && first == Some(id.node_id.get()) {
            let name = id.name.as_str();
            let message = format!(
                "`{name}` is a component written inside another component's body: each render makes a new `{name}`, so React remounts it and drops its state"
            );
            out.push(at(cx, &UNSTABLE_NESTED_COMPONENT, declaration, cx.semantic.nodes().kind(declaration).span(), message));
        }
    }

    /// The function keeps state a remount loses: it calls a hook, or renders a form field.
    fn holds_state(&self, cx: &Cx<'_, 'a>, function: NodeId) -> bool {
        let span = cx.semantic.nodes().kind(function).span();
        cx.in_span(span).any(|n| match n.kind() {
            AstKind::CallExpression(call) => cx.enclosing_function(n.id()) == Some(function) && self.hooks.name(cx, &call.callee).is_some(),
            AstKind::JSXOpeningElement(o) => matches!(intrinsic(o), Some("input" | "textarea" | "select")),
            _ => false,
        })
    }

    /// Two props of one name, or a prop that a later spread of an object literal overrides; in files the
    /// checker does not read, which reports both itself.
    fn props(&self, cx: &Cx, opening: &JSXOpeningElement, out: &mut Vec<Finding>) {
        if self.checked {
            return;
        }
        let mut seen: Vec<&str> = Vec::new();
        for item in &opening.attributes {
            match item {
                JSXAttributeItem::Attribute(a) => {
                    let JSXAttributeName::Identifier(id) = &a.name else { continue };
                    let name = id.name.as_str();
                    if seen.contains(&name) {
                        out.push(cx.finding(&DUPLICATE_JSX_PROP, a.node_id.get(), format!("`{name}` is given twice: the last one wins")));
                    }
                    seen.push(name);
                }
                JSXAttributeItem::SpreadAttribute(s) => {
                    let Expression::ObjectExpression(object) = s.argument.get_inner_expression() else { continue };
                    for property in &object.properties {
                        if let Some(name) = property_key(property).filter(|n| seen.contains(n)) {
                            let message = format!("`{name}` is given, then overridden by the spread after it");
                            out.push(cx.finding(&DUPLICATE_JSX_PROP, s.node_id.get(), message));
                        }
                    }
                }
            }
        }
    }

    /// A value made anew each render, passed to a memoized component or as a context's value.
    fn unstable_values(&self, cx: &Cx, opening: &JSXOpeningElement, function: NodeId, out: &mut Vec<Finding>) {
        if cx.kind != crate::model::FileKind::Source {
            return;
        }
        let target = match &opening.name {
            JSXElementName::MemberExpression(m) if m.property.name == "Provider" => Some(("the context's consumers", true)),
            JSXElementName::IdentifierReference(id) => match symbol(cx, id) {
                Some(s) if self.contexts.contains(&s) => Some(("the context's consumers", true)),
                Some(s) if self.memos.contains(&s) => Some(("the memoized component", false)),
                _ => None,
            },
            _ => None,
        };
        let Some((who, context)) = target else { return };
        for (name, attribute) in attributes(opening) {
            if (context && name != "value") || matches!(name, "key" | "ref") {
                continue;
            }
            if expression(attribute).is_some_and(|e| fresh(cx, e, function)) {
                let message = format!("`{name}` is made anew each render, so {who} render again every time");
                out.push(cx.finding(&UNSTABLE_MEMO_OR_CONTEXT_PROP, attribute.node_id.get(), message));
            }
        }
    }

    /// `ReactDOM.render(…)` and its removed siblings, and a state setter called unconditionally while
    /// rendering a component.
    fn broken_call(&self, cx: &Cx<'_, 'a>, node: NodeId, call: &CallExpression<'a>, out: &mut Vec<Finding>) {
        if let Some(name) = removed_dom_api(cx, &call.callee) {
            let message = format!("`{name}` was removed in React 19: use `createRoot`, `hydrateRoot` and refs");
            out.push(cx.finding(&REACT_BROKEN_OR_DEPRECATED_API, node, message));
            return;
        }
        let Expression::Identifier(id) = call.callee.get_inner_expression() else { return };
        let AstKind::ExpressionStatement(_) = cx.parent(node).1 else { return };
        let Some(function) = cx.enclosing_function(node).filter(|f| component(cx, *f)) else { return };
        let top = cx.ancestors(node).nth(1).is_some_and(|(_, k)| matches!(k, AstKind::FunctionBody(_)))
            && cx.ancestors(node).nth(2).is_some_and(|(a, _)| a == function);
        if top && self.setter(cx, id, function) {
            let message = format!("`{}` is called while rendering: it renders again, which calls it again, until React gives up", id.name);
            out.push(cx.finding(&REACT_BROKEN_OR_DEPRECATED_API, node, message));
        }
    }

    /// `id` is the setter of a `useState` or `useReducer` cell of `function`.
    fn setter(&self, cx: &Cx<'_, 'a>, id: &IdentifierReference, function: NodeId) -> bool {
        let Some(s) = symbol(cx, id) else { return false };
        declarator(cx, s).is_some_and(|(n, d)| {
            let BindingPattern::ArrayPattern(pair) = &d.id else { return false };
            let second = pair
                .elements
                .get(1)
                .and_then(|e| e.as_binding_pattern())
                .and_then(|e| e.get_binding_identifier())
                .and_then(|b| b.symbol_id.get());
            let Some(Expression::CallExpression(init)) = d.init.as_ref().map(Expression::get_inner_expression) else { return false };
            second == Some(s)
                && cx.enclosing_function(n) == Some(function)
                && matches!(self.hooks.name(cx, &init.callee), Some("useState" | "useReducer"))
        })
    }

    /// The lifecycle methods React deprecated, and `this.setState` in `render`, in a React class component.
    fn legacy_class(&self, cx: &Cx<'_, 'a>, class: &Class<'a>, out: &mut Vec<Finding>) {
        let Some(heritage) = &class.heritage else { return };
        let base = match heritage.expression.get_inner_expression() {
            Expression::Identifier(id) => react_import(cx, id).map(|imported| imported.unwrap_or(&id.name)),
            e => e.as_member_expression().and_then(|m| {
                let Expression::Identifier(root) = m.object().get_inner_expression() else { return None };
                react_import(cx, root).and_then(|_| prop(m))
            }),
        };
        if !matches!(base, Some("Component" | "PureComponent")) {
            return;
        }
        for element in &class.body.body {
            let ClassElement::MethodDefinition(m) = element else { continue };
            match key_name(&m.key) {
                Some(name @ ("componentWillMount" | "componentWillReceiveProps" | "componentWillUpdate")) => {
                    let message = format!(
                        "`{name}` is deprecated and runs twice in concurrent rendering: use `componentDidMount`, `getDerivedStateFromProps` or `componentDidUpdate`"
                    );
                    out.push(cx.finding(&REACT_BROKEN_OR_DEPRECATED_API, m.node_id.get(), message));
                }
                Some("render") => {
                    let render = m.value.node_id.get();
                    for node in cx.in_span(m.value.span) {
                        let AstKind::CallExpression(call) = node.kind() else { continue };
                        let Some(member) = call.callee.get_inner_expression().as_member_expression() else { continue };
                        if prop(member) == Some("setState")
                            && matches!(member.object().get_inner_expression(), Expression::ThisExpression(_))
                            && cx.enclosing_function(node.id()) == Some(render)
                        {
                            let message = "`this.setState` is called in `render`: it renders again, which calls it again".to_string();
                            out.push(cx.finding(&REACT_BROKEN_OR_DEPRECATED_API, node.id(), message));
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

/// The module a name is imported from, when it is React's: `Some(imported name)` for a named import,
/// `Some(None)` for the default or namespace import.
fn import_of<'a>(cx: &Cx<'_, 'a>, id: &IdentifierReference, modules: &[&str]) -> Option<Option<&'a str>> {
    let s = symbol(cx, id)?;
    let (declaration, kind) = declared(cx, s);
    let imported = match kind {
        AstKind::ImportSpecifier(spec) => Some(spec.imported.name().as_str()),
        AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_) => None,
        _ => return None,
    };
    let source = cx.ancestors(declaration).find_map(|(_, k)| match k {
        AstKind::ImportDeclaration(d) => d.source.value.as_str(),
        _ => None,
    })?;
    modules.contains(&source).then_some(imported)
}

fn react_import<'a>(cx: &Cx<'_, 'a>, id: &IdentifierReference) -> Option<Option<&'a str>> {
    import_of(cx, id, &["react"])
}

const REMOVED_DOM_APIS: &[&str] = &["render", "hydrate", "unmountComponentAtNode", "findDOMNode"];

/// `ReactDOM.render`, or `render` imported by name, from `react-dom`.
fn removed_dom_api<'a>(cx: &Cx<'_, 'a>, callee: &Expression<'a>) -> Option<&'a str> {
    match callee.get_inner_expression() {
        Expression::Identifier(id) => import_of(cx, id, &["react-dom"])?.filter(|n| REMOVED_DOM_APIS.contains(n)),
        e => {
            let m = e.as_member_expression()?;
            let Expression::Identifier(root) = m.object().get_inner_expression() else { return None };
            import_of(cx, root, &["react-dom"])?.is_none().then_some(())?;
            prop(m).filter(|n| REMOVED_DOM_APIS.contains(n))
        }
    }
}

// `leaked-jsx-render-value`.

/// `{n && <X />}` as a child, with `n` a number: `0` is rendered.
fn leaked_value(cx: &Cx, node: NodeId, container: &JSXExpressionContainer, out: &mut Vec<Finding>) {
    if !matches!(cx.parent(node).1, AstKind::JSXElement(_) | AstKind::JSXFragment(_)) {
        return;
    }
    let Some(Expression::LogicalExpression(logical)) = container.expression.as_expression().map(Expression::get_inner_expression) else {
        return;
    };
    if logical.operator != LogicalOperator::And || !numeric(cx, &logical.left) {
        return;
    }
    let message = "the left side of `&&` is a number: when it is `0`, React renders `0`".to_string();
    out.push(at(cx, &LEAKED_JSX_RENDER_VALUE, node, logical.left.span(), message));
}

/// A number by its syntax: a `length` or `size`, or a variable declared or annotated as one.
fn numeric(cx: &Cx, e: &Expression) -> bool {
    let number_type = |t: Option<&TSTypeAnnotation>| t.is_some_and(|t| matches!(t.type_annotation, TSType::TSNumberKeyword(_)));
    match e.get_inner_expression() {
        Expression::ChainExpression(c) => c.expression.as_member_expression().is_some_and(|m| matches!(prop(m), Some("length" | "size"))),
        Expression::Identifier(id) => symbol(cx, id).is_some_and(|s| match declared(cx, s).1 {
            AstKind::FormalParameter(p) => number_type(p.type_annotation.as_deref()),
            _ => declarator(cx, s).is_some_and(|(_, d)| {
                let plain = matches!(&d.id, BindingPattern::BindingIdentifier(_));
                let literal = matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::NumericLiteral(_)));
                (plain && (number_type(d.type_annotation.as_deref()) || literal)) || numeric_cell(d, s)
            }),
        }),
        e => e.as_member_expression().is_some_and(|m| matches!(prop(m), Some("length" | "size"))),
    }
}

/// `const [count] = useState(0)`: the cell starts as a number.
fn numeric_cell(d: &VariableDeclarator, s: SymbolId) -> bool {
    let BindingPattern::ArrayPattern(pair) = &d.id else { return false };
    let first =
        pair.elements.first().and_then(|e| e.as_binding_pattern()).and_then(|e| e.get_binding_identifier()).and_then(|b| b.symbol_id.get());
    let Some(Expression::CallExpression(call)) = d.init.as_ref().map(Expression::get_inner_expression) else { return false };
    first == Some(s)
        && callee_name(&call.callee) == Some("useState")
        && matches!(
            call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression),
            Some(Expression::NumericLiteral(_))
        )
}

// `array-index-as-jsx-key`.

/// `key={index}` where `index` is the position `.map` passes, and the list is reordered, filtered or
/// prepended: the receiver chain sorts or filters, or the cell it renders is set that way.
fn index_key(cx: &Cx, opening: &JSXOpeningElement, out: &mut Vec<Finding>) {
    let Some((_, key)) = attributes(opening).find(|(n, _)| *n == "key") else { return };
    let index = match expression(key) {
        Some(Expression::Identifier(id)) => id,
        Some(Expression::TemplateLiteral(t)) if t.expressions.len() == 1 => match t.expressions[0].get_inner_expression() {
            Expression::Identifier(id) => id,
            _ => return,
        },
        _ => return,
    };
    let Some(s) = symbol(cx, index) else { return };
    let (declaration, _) = declared(cx, s);
    let Some((params_node, AstKind::FormalParameters(params))) =
        cx.ancestors(declaration).find(|(_, k)| matches!(k, AstKind::FormalParameters(_)))
    else {
        return;
    };
    let second = params.items.get(1).and_then(|p| p.pattern.get_binding_identifier()).and_then(|b| b.symbol_id.get());
    if second != Some(s) {
        return;
    }
    let callback = cx.parent(params_node).0;
    let AstKind::CallExpression(map) = cx.parent(callback).1 else { return };
    let Some(member) = map.callee.get_inner_expression().as_member_expression().filter(|m| matches!(prop(m), Some("map" | "flatMap")))
    else {
        return;
    };
    let (root, chained) = chain(member.object());
    // A chain that filters or sorts moves positions only when what it starts from changes.
    let chained = chained.filter(|_| root.is_some_and(|root| changes(cx, root)));
    let how = chained.or_else(|| root.and_then(|root| reshaped(cx, root)));
    if let Some(how) = how {
        let message =
            format!("`key` is the item's position, and the list is {how}: positions move, so React gives each item another's state");
        out.push(cx.finding(&ARRAY_INDEX_AS_JSX_KEY, key.node_id.get(), message));
    }
}

/// `root` changes between renders: a parameter (props) or a state cell.
fn changes(cx: &Cx, root: &IdentifierReference) -> bool {
    let Some(s) = symbol(cx, root) else { return false };
    super::is_parameter(cx, s)
        || declarator(cx, s).is_some_and(|(_, d)| {
            matches!(&d.id, BindingPattern::ArrayPattern(_))
                && matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::CallExpression(c)) if matches!(callee_name(&c.callee), Some("useState" | "useReducer")))
        })
}

const REORDERS: &[&str] = &["sort", "reverse", "toSorted", "toReversed"];

/// The variable a chain of array calls starts from, and how the chain reorders or filters it.
fn chain<'b, 'a>(e: &'b Expression<'a>) -> (Option<&'b IdentifierReference<'a>>, Option<&'static str>) {
    let mut e = e.get_inner_expression();
    let mut how = None;
    loop {
        match e {
            Expression::CallExpression(call) => {
                let Some(m) = call.callee.get_inner_expression().as_member_expression() else { return (None, how) };
                match prop(m) {
                    Some(name) if REORDERS.contains(&name) => how = how.or(Some("reordered")),
                    Some("filter") => how = how.or(Some("filtered")),
                    Some("slice" | "concat") => {}
                    _ => return (None, how),
                }
                e = m.object().get_inner_expression();
            }
            Expression::ArrayExpression(a) => match a.elements.as_slice() {
                [ArrayExpressionElement::SpreadElement(s)] => e = s.argument.get_inner_expression(),
                _ => return (None, how),
            },
            Expression::Identifier(id) => return (Some(id), how),
            _ => return (None, how),
        }
    }
}

/// How the file reshapes the state cell `root` names: its setter given `[item, ...root]`, a filter
/// of it, or a sorted copy; or a method that reorders it in place.
fn reshaped(cx: &Cx, root: &IdentifierReference) -> Option<&'static str> {
    let s = symbol(cx, root)?;
    let scoping = cx.semantic.scoping();
    for reference in scoping.get_resolved_references(s) {
        if let AstKind::StaticMemberExpression(m) = cx.parent(reference.node_id()).1
            && matches!(m.property.name.as_str(), "unshift" | "splice" | "sort" | "reverse")
        {
            return Some(if m.property.name == "unshift" { "prepended" } else { "reordered" });
        }
    }
    let (_, pair) = declarator(cx, s)?;
    let BindingPattern::ArrayPattern(pattern) = &pair.id else { return None };
    let setter = pattern.elements.get(1)?.as_binding_pattern()?.get_binding_identifier()?.symbol_id.get()?;
    for reference in scoping.get_resolved_references(setter) {
        let AstKind::CallExpression(call) = cx.parent(reference.node_id()).1 else { continue };
        let Some(value) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        let value = match value.get_inner_expression() {
            Expression::ArrowFunctionExpression(f) => match f.body.as_expression() {
                Some(e) => e,
                None => continue,
            },
            e => e,
        };
        match value.get_inner_expression() {
            Expression::ArrayExpression(a)
                if a.elements.len() > 1
                    && !matches!(a.elements.first(), Some(ArrayExpressionElement::SpreadElement(_)))
                    && a.elements.iter().skip(1).any(|e| matches!(e, ArrayExpressionElement::SpreadElement(_))) =>
            {
                return Some("prepended");
            }
            e @ Expression::CallExpression(_) => {
                if let (_, Some(how)) = chain(e) {
                    return Some(how);
                }
            }
            _ => {}
        }
    }
    None
}

// `controlled-input-without-handler`.

/// Input types whose `value` is no edited text: React lets them take one without a handler.
const FIXED_VALUE_TYPES: &[&str] = &["button", "checkbox", "image", "hidden", "radio", "reset", "submit"];

fn controlled(cx: &Cx, tag: &str, opening: &JSXOpeningElement, out: &mut Vec<Finding>) {
    if !matches!(tag, "input" | "textarea" | "select") || spreads(opening) {
        return;
    }
    let names: Vec<&str> = attributes(opening).map(|(n, _)| n).collect();
    if names.iter().any(|n| matches!(*n, "onChange" | "onInput" | "readOnly" | "disabled")) {
        return;
    }
    let input_type = attributes(opening).find(|(n, _)| *n == "type").map(|(_, a)| match &a.value {
        Some(JSXAttributeValue::StringLiteral(s)) => s.value.as_str(),
        _ => None,
    });
    let set = |name: &str| {
        attributes(opening).find(|(n, _)| *n == name).filter(|(_, a)| match &a.value {
            Some(JSXAttributeValue::StringLiteral(_)) => true,
            Some(JSXAttributeValue::ExpressionContainer(c)) => match c.expression.as_expression().map(Expression::get_inner_expression) {
                Some(Expression::Identifier(id)) => id.name != "undefined",
                Some(Expression::NullLiteral(_) | Expression::ConditionalExpression(_) | Expression::LogicalExpression(_)) | None => false,
                Some(_) => true,
            },
            _ => false,
        })
    };
    let fixed = match input_type {
        Some(Some(t)) => FIXED_VALUE_TYPES.contains(&t),
        Some(None) => true,
        None => false,
    };
    let found = match (set("value"), set("checked")) {
        (Some(v), _) if !fixed || tag != "input" => Some(("value", v.1)),
        (_, Some(c)) if tag == "input" => Some(("checked", c.1)),
        _ => None,
    };
    if let Some((name, attribute)) = found {
        let message =
            format!("`<{tag}>` is given `{name}` but no `onChange` or `readOnly`: React keeps it at that value, so it cannot be edited");
        out.push(cx.finding(&CONTROLLED_INPUT_WITHOUT_HANDLER, attribute.node_id.get(), message));
    }
}

// `broken-accessibility-markup`.

const ARIA_ATTRIBUTES: &[&str] = &[
    "aria-activedescendant",
    "aria-atomic",
    "aria-autocomplete",
    "aria-braillelabel",
    "aria-brailleroledescription",
    "aria-busy",
    "aria-checked",
    "aria-colcount",
    "aria-colindex",
    "aria-colindextext",
    "aria-colspan",
    "aria-controls",
    "aria-current",
    "aria-describedby",
    "aria-description",
    "aria-details",
    "aria-disabled",
    "aria-dropeffect",
    "aria-errormessage",
    "aria-expanded",
    "aria-flowto",
    "aria-grabbed",
    "aria-haspopup",
    "aria-hidden",
    "aria-invalid",
    "aria-keyshortcuts",
    "aria-label",
    "aria-labelledby",
    "aria-level",
    "aria-live",
    "aria-modal",
    "aria-multiline",
    "aria-multiselectable",
    "aria-orientation",
    "aria-owns",
    "aria-placeholder",
    "aria-posinset",
    "aria-pressed",
    "aria-readonly",
    "aria-relevant",
    "aria-required",
    "aria-roledescription",
    "aria-rowcount",
    "aria-rowindex",
    "aria-rowindextext",
    "aria-rowspan",
    "aria-selected",
    "aria-setsize",
    "aria-sort",
    "aria-valuemax",
    "aria-valuemin",
    "aria-valuenow",
    "aria-valuetext",
];

const ROLES: &[&str] = &[
    "alert",
    "alertdialog",
    "application",
    "article",
    "banner",
    "blockquote",
    "button",
    "caption",
    "cell",
    "checkbox",
    "code",
    "columnheader",
    "combobox",
    "comment",
    "complementary",
    "contentinfo",
    "definition",
    "deletion",
    "dialog",
    "directory",
    "document",
    "emphasis",
    "feed",
    "figure",
    "form",
    "generic",
    "grid",
    "gridcell",
    "group",
    "heading",
    "image",
    "img",
    "insertion",
    "link",
    "list",
    "listbox",
    "listitem",
    "log",
    "main",
    "mark",
    "marquee",
    "math",
    "menu",
    "menubar",
    "menuitem",
    "menuitemcheckbox",
    "menuitemradio",
    "meter",
    "navigation",
    "none",
    "note",
    "option",
    "paragraph",
    "presentation",
    "progressbar",
    "radio",
    "radiogroup",
    "region",
    "row",
    "rowgroup",
    "rowheader",
    "scrollbar",
    "search",
    "searchbox",
    "sectionfooter",
    "sectionheader",
    "separator",
    "slider",
    "spinbutton",
    "status",
    "strong",
    "subscript",
    "suggestion",
    "superscript",
    "switch",
    "tab",
    "table",
    "tablist",
    "tabpanel",
    "term",
    "textbox",
    "time",
    "timer",
    "toolbar",
    "tooltip",
    "tree",
    "treegrid",
    "treeitem",
];

/// Roles WAI-ARIA gives required states, and those states.
const REQUIRED: &[(&str, &[&str])] = &[
    ("checkbox", &["aria-checked"]),
    ("heading", &["aria-level"]),
    ("menuitemcheckbox", &["aria-checked"]),
    ("menuitemradio", &["aria-checked"]),
    ("radio", &["aria-checked"]),
    ("scrollbar", &["aria-controls", "aria-valuenow"]),
    ("slider", &["aria-valuenow"]),
    ("switch", &["aria-checked"]),
];

fn accessibility(cx: &Cx, tag: &str, opening: &JSXOpeningElement, out: &mut Vec<Finding>) {
    let names: Vec<&str> = attributes(opening).map(|(n, _)| n).collect();
    for (name, attribute) in attributes(opening) {
        if name.starts_with("aria-") && !ARIA_ATTRIBUTES.contains(&name) {
            let message = format!("`{name}` is no WAI-ARIA attribute: assistive technology ignores it");
            out.push(cx.finding(&BROKEN_ACCESSIBILITY_MARKUP, attribute.node_id.get(), message));
        }
    }
    let Some((_, role)) = attributes(opening).find(|(n, _)| *n == "role") else { return };
    let Some(JSXAttributeValue::StringLiteral(value)) = &role.value else { return };
    let Some(value) = value.value.as_str() else { return };
    let tokens: Vec<&str> = value.split_whitespace().collect();
    if let Some(bad) = tokens.iter().find(|t| !ROLES.contains(t) && !t.starts_with("doc-") && !t.starts_with("graphics-")) {
        let message = format!("`{bad}` is no WAI-ARIA role: assistive technology falls back to the element's own");
        out.push(cx.finding(&BROKEN_ACCESSIBILITY_MARKUP, role.node_id.get(), message));
        return;
    }
    // A native input carries its own checked state and value.
    if tag == "input" || spreads(opening) {
        return;
    }
    let Some((first, required)) = tokens.first().and_then(|t| REQUIRED.iter().find(|(r, _)| r == t)) else { return };
    let missing: Vec<&str> = required.iter().copied().filter(|r| !names.contains(r)).collect();
    if !missing.is_empty() {
        let message = format!("role `{first}` needs `{}`: without it, assistive technology cannot tell its state", missing.join("` and `"));
        out.push(cx.finding(&BROKEN_ACCESSIBILITY_MARKUP, role.node_id.get(), message));
    }
}
