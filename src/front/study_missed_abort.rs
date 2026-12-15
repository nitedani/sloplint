//! Recover synchronous signal composition while the file's bindings and call sites are available.

use super::index_policy::is_global_ident;
use super::local::{Cx, function_statements};
use crate::model::FileKind;
use crate::study::StudySite;
use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitialCheck {
    None,
    ChecksAbortedAndStops,
    ChecksAbortedWithoutStopping,
    InvertedCheck,
}

#[derive(Clone, Debug)]
pub(crate) struct Composition {
    pub name: String,
    pub digest: String,
    pub sites: Vec<StudySite>,
    pub check: Result<InitialCheck, &'static str>,
}

type Expr<'a> = &'a Expression<'a>;
type Block<'a> = &'a [Statement<'a>];

fn block<'a>(s: &'a Statement<'a>) -> Block<'a> {
    match s {
        Statement::BlockStatement(b) => &b.body,
        _ => std::slice::from_ref(s),
    }
}

fn expr<'a>(s: &'a Statement<'a>) -> Option<Expr<'a>> {
    let Statement::ExpressionStatement(e) = s else { return None };
    Some(e.expression.get_inner_expression())
}

fn tail<'a>(body: Block<'a>) -> Option<(Block<'a>, Expr<'a>)> {
    let (last, prefix) = body.split_last()?;
    let value = match last {
        Statement::ReturnStatement(r) => r.argument.as_ref()?.get_inner_expression(),
        _ => expr(last)?,
    };
    Some((prefix, value))
}

fn callback<'a>(e: Expr<'a>) -> Option<(&'a FormalParameters<'a>, Block<'a>, Expr<'a>)> {
    match e.get_inner_expression() {
        Expression::ArrowFunctionExpression(f) if !f.r#async => {
            let (prefix, value) = match &f.body {
                ArrowFunctionBody::FunctionBody(b) => tail(&b.statements)?,
                body => (&[][..], body.as_expression()?.get_inner_expression()),
            };
            Some((&f.params, prefix, value))
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator => {
            let (prefix, value) = tail(&f.body.as_ref()?.statements)?;
            Some((&f.params, prefix, value))
        }
        _ => None,
    }
}

fn variable<'a>(s: &'a Statement<'a>) -> Option<&'a VariableDeclarator<'a>> {
    let Statement::VariableDeclaration(v) = s else { return None };
    let [d] = &v.declarations[..] else { return None };
    Some(d)
}

fn binding(p: &BindingPattern) -> Option<SymbolId> {
    p.get_binding_identifier()?.symbol_id.get()
}

fn symbol(cx: &Cx, e: &Expression) -> Option<SymbolId> {
    cx.index().symbol(e.get_inner_expression().get_identifier_reference()?)
}

fn member<'a>(e: Expr<'a>, property: &str) -> Option<Expr<'a>> {
    let Expression::StaticMemberExpression(m) = e.get_inner_expression() else { return None };
    (!m.optional && m.property.name == property).then_some(m.object.get_inner_expression())
}

fn field(cx: &Cx, e: &Expression, property: &str) -> Option<SymbolId> {
    symbol(cx, member(e, property)?)
}

fn call<'a>(e: Expr<'a>) -> Option<&'a CallExpression<'a>> {
    let Expression::CallExpression(c) = e.get_inner_expression() else { return None };
    (!c.optional).then_some(c)
}

fn negated<'a>(e: Expr<'a>) -> Option<Expr<'a>> {
    let Expression::UnaryExpression(u) = e.get_inner_expression() else { return None };
    (u.operator == UnaryOperator::LogicalNot).then_some(u.argument.get_inner_expression())
}

fn boolean(e: &Expression, value: bool) -> bool {
    matches!(e.get_inner_expression(), Expression::BooleanLiteral(b) if b.value == value)
}

struct Loop<'a> {
    inputs: SymbolId,
    item: SymbolId,
    prefix: Block<'a>,
    registration: Expr<'a>,
    for_each: bool,
}

fn iteration<'a>(cx: &Cx, s: &'a Statement<'a>) -> Option<Loop<'a>> {
    if let Statement::ForOfStatement(f) = s {
        let ForStatementLeft::VariableDeclaration(v) = &f.left else { return None };
        let [d] = &v.declarations[..] else { return None };
        let body = block(&f.body);
        if f.r#await || !matches!(body.last()?, Statement::ExpressionStatement(_)) {
            return None;
        }
        let (prefix, registration) = tail(body)?;
        return Some(Loop { inputs: symbol(cx, &f.right)?, item: binding(&d.id)?, prefix, registration, for_each: false });
    }
    let c = call(expr(s)?)?;
    let inputs = field(cx, &c.callee, "forEach")?;
    let [arg] = &c.arguments[..] else { return None };
    let (params, prefix, registration) = callback(arg.as_expression()?)?;
    let item = binding(&params.items.first()?.pattern)?;
    Some(Loop { inputs, item, prefix, registration, for_each: true })
}

// On a native signal the subscribe/unsubscribe arm of a token adapter is never selected.
fn native_arm<'a>(cx: &Cx, e: Expr<'a>, item: SymbolId, method: &str) -> Option<Expr<'a>> {
    match e {
        Expression::ConditionalExpression(t) => (field(cx, &t.test, method)? == item).then_some(t.alternate.get_inner_expression()),
        _ => Some(e),
    }
}

fn listener(cx: &Cx, e: &Expression, item: SymbolId, method: &str) -> Option<SymbolId> {
    let c = call(e)?;
    let [event, handler, options @ ..] = &c.arguments[..] else { return None };
    if field(cx, &c.callee, method)? != item || !event.as_expression()?.is_specific_string_literal("abort") {
        return None;
    }
    if !options.is_empty() {
        let [option] = options else { return None };
        let Expression::ObjectExpression(obj) = option.as_expression()? else { return None };
        let [ObjectPropertyKind::ObjectProperty(p)] = &obj.properties[..] else { return None };
        if !p.key.is_specific_static_name("once") || !boolean(&p.value, true) {
            return None;
        }
    }
    symbol(cx, handler.as_expression()?)
}

fn returned_signal(cx: &Cx, value: &Expression, controller: SymbolId) -> bool {
    if field(cx, value, "signal") == Some(controller) {
        return true;
    }
    let Some(id) = symbol(cx, value) else { return false };
    let scope = cx.semantic.scoping();
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scope.symbol_declaration(id)) else { return false };
    let Some(init) = &d.init else { return false };
    if scope.symbol_is_mutated(id) || d.span.start >= value.span().start {
        return false;
    }
    match &d.id {
        BindingPattern::ObjectPattern(p) => {
            symbol(cx, init) == Some(controller)
                && p.properties.iter().any(|prop| prop.key.is_specific_static_name("signal") && binding(&prop.value) == Some(id))
        }
        BindingPattern::BindingIdentifier(_) => field(cx, init, "signal") == Some(controller),
        _ => false,
    }
}

fn returns_empty(s: &Statement) -> bool {
    matches!(block(s), [Statement::ReturnStatement(r)] if r.argument.is_none())
}

impl Loop<'_> {
    fn check(&self, cx: &Cx, handler: SymbolId, controller: SymbolId, flag: Option<SymbolId>) -> Option<InitialCheck> {
        let (prefix, skips_later) = match self.prefix {
            [Statement::IfStatement(g), rest @ ..]
                if self.for_each
                    && g.alternate.is_none()
                    && returns_empty(&g.consequent)
                    && flag.is_some()
                    && symbol(cx, &g.test) == flag =>
            {
                (rest, true)
            }
            prefix => (prefix, false),
        };
        if prefix.is_empty() {
            return Some(InitialCheck::None);
        }
        let [Statement::IfStatement(test)] = prefix else { return None };
        if test.alternate.is_some() {
            return None;
        }
        let (condition, inverted) = match test.test.get_inner_expression() {
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::StrictEquality && boolean(&b.right, true) => (&b.left, false),
            e => negated(e).map_or((e, false), |inner| (inner, true)),
        };
        if field(cx, condition, "aborted")? != self.item {
            return None;
        }
        let (first, rest) = block(&test.consequent).split_first()?;
        let forward = call(expr(first)?)?;
        if field(cx, &forward.callee, "call") == Some(handler) {
            let [receiver] = &forward.arguments[..] else { return None };
            if symbol(cx, receiver.as_expression()?)? != self.item {
                return None;
            }
        } else if symbol(cx, &forward.callee)? != handler
            || !forward.arguments.iter().all(|arg| arg.as_expression().is_some_and(|e| field(cx, e, "reason") == Some(self.item)))
        {
            return None;
        }
        let stops = match rest {
            [] => false,
            [Statement::BreakStatement(b)] if !self.for_each && b.label.is_none() => true,
            [Statement::ReturnStatement(r)] if self.for_each && r.argument.is_none() => skips_later,
            [Statement::ReturnStatement(r)] if !self.for_each && returned_signal(cx, r.argument.as_ref()?, controller) => true,
            _ => return None,
        };
        Some(if inverted {
            InitialCheck::InvertedCheck
        } else if stops {
            InitialCheck::ChecksAbortedAndStops
        } else {
            InitialCheck::ChecksAbortedWithoutStopping
        })
    }
}

fn assignment<'a>(cx: &Cx, s: &'a Statement<'a>) -> Option<(SymbolId, Expr<'a>)> {
    let Expression::AssignmentExpression(a) = expr(s)? else { return None };
    let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else { return None };
    (a.operator == AssignmentOperator::Assign).then_some((cx.index().symbol(id)?, a.right.get_inner_expression()))
}

fn local_body<'a>(body: Block<'a>, target: SymbolId) -> Option<Block<'a>> {
    body.iter().find_map(|s| {
        if let Statement::FunctionDeclaration(f) = s {
            return (f.id.as_ref()?.symbol_id.get()? == target && !f.r#async && !f.generator).then_some(&f.body.as_ref()?.statements[..]);
        }
        let d = variable(s)?;
        if binding(&d.id)? != target {
            return None;
        }
        match d.init.as_ref()?.get_inner_expression() {
            Expression::FunctionExpression(f) if !f.r#async && !f.generator => Some(&f.body.as_ref()?.statements[..]),
            Expression::ArrowFunctionExpression(f) if !f.r#async => {
                let ArrowFunctionBody::FunctionBody(b) = &f.body else { return None };
                Some(&b.statements[..])
            }
            _ => None,
        }
    })
}

fn cleanup(cx: &Cx, body: Block, inputs: SymbolId, handler: SymbolId, timer: Option<SymbolId>) -> Option<()> {
    for s in body {
        if let Some(it) = iteration(cx, s) {
            let remove = native_arm(cx, it.registration, it.item, "unsubscribe")?;
            if it.inputs != inputs || !it.prefix.is_empty() || listener(cx, remove, it.item, "removeEventListener")? != handler {
                return None;
            }
        } else if let Statement::IfStatement(g) = s {
            if symbol(cx, negated(&g.test)?)? != inputs || !returns_empty(&g.consequent) || g.alternate.is_some() {
                return None;
            }
        } else if let Some((id, Expression::NullLiteral(_))) = assignment(cx, s) {
            if id != inputs && Some(id) != timer {
                return None;
            }
        } else {
            let Expression::LogicalExpression(l) = expr(s)? else { return None };
            if l.operator != LogicalOperator::And || symbol(cx, &l.left)? != timer? {
                return None;
            }
        }
    }
    Some(())
}

fn reason(cx: &Cx, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::Identifier(_) => symbol(cx, e).is_some(),
        Expression::ThisExpression(_) | Expression::StringLiteral(_) => true,
        Expression::StaticMemberExpression(m) => {
            matches!(m.property.name.as_str(), "target" | "currentTarget" | "reason" | "message") && reason(cx, &m.object)
        }
        Expression::ConditionalExpression(t) => {
            let Expression::BinaryExpression(b) = &t.test else { return false };
            if b.operator != BinaryOperator::Instanceof || !reason(cx, &b.left) {
                return false;
            }
            if is_global_ident(&b.right, "Error", cx.semantic) {
                return reason(cx, &t.consequent) && reason(cx, &t.alternate);
            }
            // An error adapter keeps its own errors and wraps the message of an ordinary Error.
            let Expression::NewExpression(n) = &t.alternate else { return false };
            let [arg] = &n.arguments[..] else { return false };
            let Some(Expression::ConditionalExpression(message)) = arg.as_expression() else { return false };
            let Some(error) = symbol(cx, &b.left) else { return false };
            imported(cx, &b.right)
                && imported(cx, &n.callee)
                && symbol(cx, &t.consequent) == Some(error)
                && field(cx, &message.consequent, "message") == Some(error)
                && symbol(cx, &message.alternate) == Some(error)
                && matches!(&message.test, Expression::BinaryExpression(test) if test.operator == BinaryOperator::Instanceof && symbol(cx, &test.left) == Some(error) && is_global_ident(&test.right, "Error", cx.semantic))
        }
        Expression::NewExpression(n) => {
            is_global_ident(&n.callee, "Error", cx.semantic)
                && matches!(&n.arguments[..], [arg] if arg.as_expression().is_some_and(|arg| reason(cx, arg)))
        }
        _ => false,
    }
}

fn imported(cx: &Cx, e: &Expression) -> bool {
    symbol(cx, e).is_some_and(|s| cx.semantic.scoping().symbol_flags(s).is_import())
}

struct Setup<'a> {
    body: Block<'a>,
    controller: SymbolId,
    inputs: SymbolId,
    handler: SymbolId,
    timer: Option<SymbolId>,
}

impl Setup<'_> {
    fn terminal(&self, cx: &Cx) -> Option<Option<SymbolId>> {
        let scope = cx.semantic.scoping();
        if scope.symbol_is_mutated(self.controller) || scope.symbol_is_mutated(self.handler) {
            return None;
        }
        let mut flag = None;
        let (prefix, abort) = if let Some(mut body) = local_body(self.body, self.handler) {
            if let [Statement::IfStatement(g), remaining @ ..] = body {
                if g.alternate.is_some() {
                    return None;
                }
                let (id, guarded) = if remaining.is_empty() {
                    (symbol(cx, negated(&g.test)?)?, block(&g.consequent))
                } else if returns_empty(&g.consequent) {
                    (symbol(cx, &g.test)?, remaining)
                } else {
                    return None;
                };
                let (claim, rest) = guarded.split_first()?;
                let (assigned, value) = assignment(cx, claim)?;
                let initial = self.body.iter().filter_map(variable).find(|d| binding(&d.id) == Some(id))?;
                if !boolean(initial.init.as_ref()?, false) || assigned != id || !boolean(value, true) {
                    return None;
                }
                flag = Some(id);
                body = rest;
            }
            tail(body)?
        } else {
            let d = self.body.iter().filter_map(variable).find(|d| binding(&d.id) == Some(self.handler))?;
            let (_, prefix, value) = callback(d.init.as_ref()?)?;
            (prefix, value)
        };
        let c = call(abort)?;
        if field(cx, &c.callee, "abort")? != self.controller {
            return None;
        }
        for s in prefix {
            if let Some(d) = variable(s) {
                if !reason(cx, d.init.as_ref()?) {
                    return None;
                }
            } else {
                let release = call(expr(s)?)?;
                if !release.arguments.is_empty() {
                    return None;
                }
                let body = local_body(self.body, symbol(cx, &release.callee)?)?;
                cleanup(cx, body, self.inputs, self.handler, self.timer)?;
            }
        }
        if !c.arguments.iter().all(|arg| arg.as_expression().is_some_and(|e| reason(cx, e))) {
            return None;
        }
        Some(flag)
    }

    fn validate(&mut self, cx: &Cx, timeout: Option<SymbolId>) -> Option<()> {
        for s in self.body {
            if let Some(d) = variable(s) {
                let id = binding(&d.id)?;
                let Some(init) = d.init.as_ref().map(Expression::get_inner_expression) else { continue };
                match init {
                    Expression::NewExpression(n)
                        if id == self.controller
                            && n.arguments.is_empty()
                            && is_global_ident(&n.callee, "AbortController", cx.semantic) => {}
                    Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) | Expression::BooleanLiteral(_) => {}
                    Expression::LogicalExpression(l) if l.operator == LogicalOperator::And && symbol(cx, &l.left)? == timeout? => {
                        self.timer = Some(id)
                    }
                    _ if field(cx, init, "signal") == Some(self.controller) => {}
                    _ => return None,
                }
            } else if let Some((id, value)) = assignment(cx, s) {
                let filter = match value {
                    Expression::ConditionalExpression(t)
                        if symbol(cx, &t.test)? == id
                            && matches!(&t.alternate, Expression::ArrayExpression(a) if a.elements.is_empty()) =>
                    {
                        call(&t.consequent)?
                    }
                    _ => call(value)?,
                };
                let [predicate] = &filter.arguments[..] else { return None };
                if id != self.inputs
                    || field(cx, &filter.callee, "filter")? != id
                    || !is_global_ident(predicate.as_expression()?, "Boolean", cx.semantic)
                {
                    return None;
                }
            } else if let Statement::IfStatement(g) = s {
                if g.alternate.is_some() || !returns_empty(&g.consequent) {
                    return None;
                }
                let empty = match g.test.get_inner_expression() {
                    Expression::LogicalExpression(l)
                        if l.operator == LogicalOperator::And && symbol(cx, negated(&l.left)?)? == timeout? =>
                    {
                        &l.right
                    }
                    e => e,
                };
                if field(cx, negated(empty)?, "length")? != self.inputs {
                    return None;
                }
            } else if !matches!(s, Statement::FunctionDeclaration(_)) {
                return None;
            }
        }
        Some(())
    }
}

fn params<'a>(cx: &Cx<'_, 'a>, id: NodeId) -> Option<&'a FormalParameters<'a>> {
    match cx.semantic.nodes().kind(id) {
        AstKind::Function(f) if !f.r#async && !f.generator => Some(&f.params),
        AstKind::ArrowFunctionExpression(f) if !f.r#async => Some(&f.params),
        _ => None,
    }
}

fn accepts_native(cx: &Cx, parameter: &FormalParameter, array: bool) -> bool {
    let Some(annotation) = &parameter.type_annotation else { return true };
    let ty = match &annotation.type_annotation {
        TSType::TSArrayType(a) if array => &a.element_type,
        ty if !array => ty,
        _ => return false,
    };
    matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "AbortSignal" && cx.index().is_global(id)))
}

fn exported(cx: &Cx, id: NodeId) -> bool {
    matches!(cx.parent(id).1, AstKind::ExportDefaultDeclaration(_))
        || cx.function_symbol(id).is_some_and(|s| !cx.index().exported(s).is_empty())
}

// A closed helper needs an actual call edge carrying a possibly aborted native signal.
fn incoming(cx: &Cx, c: &CallExpression, index: usize) -> Option<()> {
    let arg = c.arguments.get(index)?.as_expression()?.get_inner_expression();
    let (source, array) = match arg {
        Expression::ArrayExpression(a) => {
            let [item] = &a.elements[..] else { return None };
            (item.as_expression()?.get_inner_expression(), false)
        }
        _ => (arg, true),
    };
    let caller = cx.enclosing_function(c.node_id.get());
    if caller.is_some_and(|id| !exported(cx, id)) {
        return None;
    }
    let (parent, kind) = cx.parent(c.node_id.get());
    let prefix = match kind {
        AstKind::ArrowFunctionExpression(_) => &[][..],
        AstKind::ReturnStatement(_) | AstKind::ExpressionStatement(_) => {
            if !matches!(cx.parent(parent).1, AstKind::FunctionBody(_) | AstKind::Program(_)) {
                return None;
            }
            let body = cx.sibling_statements(parent)?;
            let index = body.iter().position(|s| s.span() == kind.span())?;
            &body[..index]
        }
        _ => return None,
    };
    if !array {
        if let Some(abort) = call(source) {
            return (prefix.is_empty() && is_global_ident(member(&abort.callee, "abort")?, "AbortSignal", cx.semantic)).then_some(());
        }
        if let Some(controller) = field(cx, source, "signal") {
            let [create, trigger] = prefix else { return None };
            let d = variable(create)?;
            let Expression::NewExpression(new) = d.init.as_ref()? else { return None };
            if binding(&d.id)? != controller || !is_global_ident(&new.callee, "AbortController", cx.semantic) {
                return None;
            }
            let notify = call(expr(trigger)?)?;
            return (field(cx, &notify.callee, "abort")? == controller).then_some(());
        }
    }
    let caller = caller?;
    let id = symbol(cx, source)?;
    let param = params(cx, caller)?.items.iter().find(|p| binding(&p.pattern) == Some(id))?;
    if !accepts_native(cx, param, array) {
        return None;
    }
    match prefix {
        [] => Some(()),
        // A user callback may abort the source after the caller's last live check.
        [Statement::IfStatement(g), invoke]
            if !array && g.alternate.is_none() && returns_empty(&g.consequent) && field(cx, &g.test, "aborted")? == id =>
        {
            let callback = symbol(cx, &call(expr(invoke)?)?.callee)?;
            (callback != id && params(cx, caller)?.items.iter().any(|p| binding(&p.pattern) == Some(callback))).then_some(())
        }
        _ => None,
    }
}

fn reachable(cx: &Cx, function: NodeId, inputs: SymbolId) -> Option<Option<SymbolId>> {
    let parameters = &params(cx, function)?.items;
    let index = parameters.iter().position(|p| binding(&p.pattern) == Some(inputs))?;
    if !accepts_native(cx, &parameters[index], true) || parameters.iter().any(|p| p.initializer.is_some()) {
        return None;
    }
    if !exported(cx, function) {
        cx.only_calls(cx.function_symbol(function)?)?.iter().find_map(|c| incoming(cx, c, index))?;
    }
    Some(parameters.iter().filter_map(|p| binding(&p.pattern)).find(|&s| s != inputs))
}

fn output(cx: &Cx, after: Block, controller: SymbolId) -> Option<Span> {
    let (Statement::ReturnStatement(r), suffix) = after.split_last()? else { return None };
    let value = r.argument.as_ref()?;
    if !returned_signal(cx, value, controller) {
        return None;
    }
    for s in suffix {
        if let Some(d) = variable(s) {
            if !d.id.get_symbol_ids().contains(&symbol(cx, value)?) {
                return None;
            }
        } else {
            let Expression::AssignmentExpression(a) = expr(s)? else { return None };
            let AssignmentTarget::StaticMemberExpression(m) = &a.left else { return None };
            if m.property.name != "unsubscribe"
                || !returned_signal(cx, &m.object, controller)
                || !matches!(&a.right, Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
            {
                return None;
            }
        }
    }
    Some(value.span())
}

fn composition(cx: &Cx, function: NodeId, before: Block, it: Loop, after: Block) -> Option<Composition> {
    let ctor = before.iter().filter_map(variable).find(|d| matches!(&d.init, Some(Expression::NewExpression(_))))?;
    let controller = binding(&ctor.id)?;
    let registration = native_arm(cx, it.registration, it.item, "subscribe")?;
    let native_listener = listener(cx, registration, it.item, "addEventListener");
    let handler = native_listener.or_else(|| {
        let c = call(registration)?;
        let [handler] = &c.arguments[..] else { return None };
        (field(cx, &c.callee, "subscribe")? == it.item).then_some(symbol(cx, handler.as_expression()?)?)
    })?;
    let mut setup = Setup { body: before, controller, inputs: it.inputs, handler, timer: None };
    let site = |span: Span, label: &str| {
        let loc = cx.span(span.start, span.end);
        StudySite {
            path: cx.path().as_str().into(),
            line: loc.line,
            column: loc.column,
            label: label.into(),
            excerpt: span.source_text(cx.text()).lines().next().unwrap_or_default().trim().chars().take(120).collect(),
        }
    };
    let mut sites = vec![site(registration.span(), "Register the abort listener")];
    let check = (|| {
        native_listener.ok_or("A custom subscription may replay a prior abort")?;
        let result = output(cx, after, controller).ok_or("No direct return of the fresh controller's signal")?;
        sites.push(site(result, "Observe the composed signal"));
        let timeout = reachable(cx, function, it.inputs).ok_or("No proven incoming path for an already-aborted native signal")?;
        setup.validate(cx, timeout).ok_or("Custom controller or unsupported effect before registration")?;
        let flag = setup.terminal(cx).ok_or("Cannot prove synchronous forwarding to the same controller")?;
        it.check(cx, handler, controller, flag).ok_or("Unsupported control flow before registration")
    })();
    Some(Composition {
        name: cx.function_name(function).unwrap_or("default").into(),
        digest: format!("{:016x}", xxhash_rust::xxh3::xxh3_64(cx.text().as_bytes())),
        sites,
        check,
    })
}

pub(super) fn extract(cx: &Cx) -> Vec<Composition> {
    if cx.kind != FileKind::Source
        || !cx.text().contains("abort")
        || !(cx.text().contains("addEventListener") || cx.text().contains("subscribe"))
    {
        return vec![];
    }
    let mut result = Vec::new();
    for &id in cx.index().functions() {
        let Some(body) = function_statements(&cx.semantic.nodes().kind(id)) else { continue };
        for (i, s) in body.iter().enumerate() {
            if let Some(it) = iteration(cx, s)
                && let Some(helper) = composition(cx, id, &body[..i], it, &body[i + 1..])
            {
                result.push(helper);
            }
        }
    }
    result
}
