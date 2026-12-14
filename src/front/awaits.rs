//! Calls and suspension points in their evaluation order, with binding provenance for writes.

use super::local::{self, Cx};
use crate::model::{AsyncEvent, AsyncEventKind, AsyncTrace, Callee, FileKind, Function, Owner, Param};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentTarget, CallExpression, Expression, FormalParameters, ObjectPropertyKind};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

pub fn traces(cx: &Cx, functions: &[Function]) -> Vec<AsyncTrace> {
    if cx.kind != FileKind::Source || functions.is_empty() {
        return Vec::new();
    }
    let mut by_node = BTreeMap::new();
    let mut traces = Vec::new();
    for node in cx.nodes() {
        let params = match node.kind() {
            AstKind::Function(f) if f.body.is_some() => &f.params,
            AstKind::ArrowFunctionExpression(f) => &f.params,
            _ => continue,
        };
        let index = by_node.len();
        by_node.insert(node.id(), index);
        traces.push(Trace::new(cx, functions, index, node.id(), params));
    }
    for node in cx.nodes() {
        if let AstKind::StaticMemberExpression(member) = node.kind()
            && member.property.name == "signal"
            && let Some(symbol) = expression_symbol(cx, &member.object)
        {
            for (id, _) in cx.ancestors(node.id()) {
                if let Some(&index) = by_node.get(&id)
                    && traces[index].options.contains(&symbol)
                {
                    traces[index].signal_options.insert(symbol);
                    break;
                }
            }
        }
        if matches!(
            node.kind(),
            AstKind::CallExpression(_) | AstKind::AwaitExpression(_) | AstKind::VariableDeclarator(_) | AstKind::AssignmentExpression(_)
        ) && let Some(index) = cx.enclosing_function(node.id()).and_then(|id| by_node.get(&id))
        {
            traces[*index].nodes.push(node.id());
        }
    }
    traces.into_iter().filter_map(Trace::finish).collect()
}

struct Trace<'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    functions: &'c [Function],
    index: usize,
    events: Vec<AsyncEvent>,
    nodes: Vec<NodeId>,
    options: BTreeSet<SymbolId>,
    signal_options: BTreeSet<SymbolId>,
    arguments: BTreeMap<SymbolId, Value>,
    inside_lock: bool,
}

#[derive(Default)]
struct Value {
    reads: BTreeSet<String>,
    promise: bool,
    signal: bool,
    callback: bool,
}

impl<'c, 's, 'a> Trace<'c, 's, 'a> {
    fn new(cx: &'c Cx<'s, 'a>, functions: &'c [Function], index: usize, node: NodeId, params: &FormalParameters<'a>) -> Self {
        let mut arguments = BTreeMap::new();
        let mut options = BTreeSet::new();
        let mut signal_options = BTreeSet::new();
        for (ast, param) in params.items.iter().zip(&functions[index].params) {
            for id in ast.pattern.get_binding_identifiers() {
                let Some(symbol) = id.symbol_id.get() else { continue };
                options.insert(symbol);
                if has_signal_property(param) && ast.pattern.get_binding_identifier().is_some() {
                    signal_options.insert(symbol);
                }
                let signal = id.name == "signal" || is_signal_param(param);
                let promise = param.type_text.as_deref().is_some_and(promise_type);
                arguments.insert(symbol, Value { signal, promise, ..Value::default() });
            }
        }
        let inside_lock = cx.ancestors(node).any(|(id, kind)| {
            let AstKind::CallExpression(call) = kind else { return false };
            let candidate = cx.ancestors(node).take_while(|(ancestor, _)| *ancestor != id).last();
            let callback = candidate.map_or_else(|| cx.semantic.nodes().kind(node).span(), |(_, k)| k.span());
            call.arguments.iter().any(|arg| arg.span() == callback)
                && local::callee_name(&call.callee)
                    .is_some_and(|s| matches!(s, "lock" | "withLock" | "mutex" | "transaction" | "atomic" | "serialize"))
        });
        Self { cx, functions, index, events: Vec::new(), nodes: Vec::new(), options, signal_options, arguments, inside_lock }
    }

    fn finish(mut self) -> Option<AsyncTrace> {
        let has_signal_param = self.arguments.values().any(|v| v.signal) || !self.signal_options.is_empty();
        if !self.functions[self.index].is_async && !has_signal_param {
            return None;
        }
        let mut nodes = std::mem::take(&mut self.nodes);
        nodes.sort_unstable_by_key(|&id| {
            let span = self.cx.semantic.nodes().kind(id).span();
            (span.end, Reverse(span.start), Reverse(id))
        });
        for id in nodes {
            match self.cx.semantic.nodes().kind(id) {
                AstKind::CallExpression(call) => self.call(id, call, has_signal_param),
                AstKind::AwaitExpression(e) => {
                    let callee = match e.argument.get_inner_expression() {
                        Expression::CallExpression(c) => local::callee_name(&c.callee).unwrap_or_default(),
                        _ => "",
                    };
                    self.events.push(AsyncEvent {
                        kind: AsyncEventKind::Await,
                        callee: callee.to_string(),
                        key: None,
                        receiver: Owner::NoReceiver,
                        binds: None,
                        uses: Vec::new(),
                        call: None,
                        span: self.cx.span(e.span.start, e.span.end),
                    });
                }
                AstKind::VariableDeclarator(d) => {
                    if let Some(init) = &d.init {
                        let mut value = self.value(init);
                        value.promise |= d
                            .type_annotation
                            .as_ref()
                            .is_some_and(|t| promise_type(t.span.source_text(self.cx.text()).trim_start_matches(':').trim()));
                        for binding in d.id.get_binding_identifiers() {
                            if let Some(symbol) = binding.symbol_id.get() {
                                self.arguments.insert(symbol, Value { reads: value.reads.clone(), ..value });
                            }
                        }
                    }
                }
                AstKind::AssignmentExpression(e) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &e.left
                        && let Some(symbol) = self.cx.index().symbol(id)
                    {
                        let mut value = self.value(&e.right);
                        if !e.operator.is_assign()
                            && let Some(before) = self.arguments.get(&symbol)
                        {
                            value.reads.extend(before.reads.iter().cloned());
                        }
                        self.arguments.insert(symbol, value);
                    }
                }
                _ => {}
            }
        }
        Some(AsyncTrace { function: self.index, events: self.events, has_signal_param, inside_lock: self.inside_lock })
    }

    fn call(&mut self, node: NodeId, call: &CallExpression<'a>, has_signal: bool) {
        let span = self.cx.span(call.span.start, call.span.end);
        let facts = &self.functions[self.index].calls;
        let Ok(index) = facts.binary_search_by_key(&span.start, |c| c.span.start) else { return };
        let first = facts[..index].partition_point(|c| c.span.start < span.start);
        let Some(index) = (first..facts.len()).take_while(|&i| facts[i].span.start == span.start).find(|&i| facts[i].span == span) else {
            return;
        };
        let fact = &facts[index];
        let name = match &fact.callee {
            Callee::Import { name, .. } if name != "default" => name,
            _ => &fact.name,
        }
        .as_str();
        let args = &call.arguments;
        let first_arg = args.first().and_then(|a| a.as_expression());
        let mut event = AsyncEvent {
            kind: AsyncEventKind::Read,
            callee: name.to_string(),
            key: first_arg.map(|e| self.key(e)),
            receiver: fact.receiver,
            binds: None,
            uses: Vec::new(),
            call: Some(index),
            span,
        };
        let global_fetch = name == "fetch"
            && match call.callee.get_inner_expression() {
                Expression::Identifier(id) => self.cx.index().symbol(id).is_none(),
                Expression::StaticMemberExpression(m) => {
                    local::root_name(&m.object).is_some_and(|root| matches!(root, "globalThis" | "window"))
                }
                _ => false,
            };
        if has_signal && (global_fetch || !matches!(fact.callee, Callee::Unknown)) {
            let passes_signal = args.iter().filter_map(|arg| arg.as_expression()).any(|arg| self.forwards_signal(arg));
            let mut signal = event.clone();
            signal.kind = AsyncEventKind::SignalCall { passes_signal };
            self.events.push(signal);
        }

        let shared_map = matches!(fact.receiver, Owner::Module | Owner::This);
        let map_check = shared_map && ((name == "get" && !self.inside_exit_stmt(node)) || name == "has" && self.negated(node));
        let map_write = shared_map && ((name == "set" && args.len() >= 2) || name == "add");
        if map_check || path_check(name) {
            event.kind = AsyncEventKind::Check;
        } else if map_write || path_action(name) || store_stem(name, false).is_some() {
            let has_key = map_write || (path_action(name) && name != "write") || name == "setItem" || args.len() > 1;
            let values: Vec<_> = args.iter().skip(usize::from(has_key)).filter_map(|a| a.as_expression()).map(|e| self.value(e)).collect();
            if values.iter().any(|v| v.callback || map_write && v.promise) {
                return;
            }
            if !has_key {
                event.key = None;
            }
            event.kind = AsyncEventKind::Write;
            event.uses = values.into_iter().flat_map(|v| v.reads).collect();
        } else if shared_map && name == "has" || store_stem(name, true).is_some() {
            event.binds = self.result_binding(node);
        } else {
            return;
        }
        self.events.push(event);
    }

    fn negated(&self, id: NodeId) -> bool {
        matches!(self.cx.parent(id).1, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot)
    }

    /// Whether `id` sits inside a `throw` or `return` statement of the current function (an exiting
    /// read, never a pre-await guard checking whether to proceed).
    fn inside_exit_stmt(&self, id: NodeId) -> bool {
        let mut cur = id;
        loop {
            let (parent, kind) = self.cx.parent(cur);
            if parent == cur {
                return false;
            }
            match kind {
                AstKind::ThrowStatement(_) | AstKind::ReturnStatement(_) => return true,
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) | AstKind::BlockStatement(_) => return false,
                _ => cur = parent,
            }
        }
    }

    fn key(&self, expression: &Expression) -> String {
        let e = expression.get_inner_expression();
        match e {
            Expression::Identifier(id) => id.name.to_string(),
            Expression::StringLiteral(s) => format!("{:?}", s.value.as_str()),
            _ => normalized_expression(e.span(), self.cx.text(), self.cx.semantic.comments()),
        }
    }

    fn result_binding(&self, node: NodeId) -> Option<String> {
        for (_, kind) in self.cx.ancestors(node) {
            match kind {
                AstKind::VariableDeclarator(d) => return d.id.get_binding_identifiers().first().map(|id| id.name.to_string()),
                AstKind::AssignmentExpression(e) => {
                    return match &e.left {
                        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.to_string()),
                        _ => None,
                    };
                }
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => break,
                _ => {}
            }
        }
        None
    }

    fn value(&self, e: &Expression) -> Value {
        let expression = e.get_inner_expression();
        let nodes = self.cx.semantic.nodes();
        let root = expression.node_id();
        let span = expression.span();
        let mut reads = BTreeSet::new();
        for id in (root.index()..nodes.len()).map(NodeId::from_usize) {
            let kind = nodes.kind(id);
            if id != root && nodes.parent_id(id).index() < root.index() {
                break;
            }
            if let AstKind::IdentifierReference(reference) = kind
                && let Some(value) = self.cx.index().symbol(reference).and_then(|s| self.arguments.get(&s))
            {
                reads.extend(value.reads.iter().cloned());
            }
        }
        for event in self.events.iter().rev().take_while(|event| event.span.end >= span.start) {
            if event.kind == AsyncEventKind::Read && span.start <= event.span.start && event.span.end <= span.end {
                reads.extend(event.binds.iter().cloned());
            }
        }
        let mut value = Value { reads, signal: self.forwards_signal(expression), ..Value::default() };
        match expression {
            Expression::Identifier(id) => {
                if let Some(previous) = self.cx.index().symbol(id).and_then(|s| self.arguments.get(&s)) {
                    value.signal |= previous.signal;
                    value.promise = previous.promise;
                    value.callback = previous.callback;
                }
                if let Some(declaration) = self.cx.index().symbol(id).map(|s| nodes.kind(self.cx.semantic.scoping().symbol_declaration(s)))
                {
                    value.callback |= matches!(declaration, AstKind::Function(_))
                        || matches!(declaration, AstKind::VariableDeclarator(d) if matches!(
                            d.init.as_ref().map(Expression::get_inner_expression),
                            Some(Expression::FunctionExpression(_) | Expression::ArrowFunctionExpression(_))
                        ));
                }
            }
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => value.callback = true,
            Expression::NewExpression(n) => {
                let callee = local::callee_name(&n.callee);
                value.promise = callee == Some("Promise");
                value.signal |= callee == Some("AbortController");
            }
            Expression::CallExpression(c) => {
                let callee = c.callee.get_inner_expression();
                if local::root_name(callee) == Some("AbortSignal") {
                    value.signal = true;
                }
                value.promise = local::root_name(callee) == Some("Promise") || local::callee_name(callee) == Some("fetch")
                    || self.functions[self.index].calls.iter().find(|f| f.span.start == c.span.start && f.span.end == c.span.end)
                        .is_some_and(|f| matches!(f.callee, Callee::Local(i) if self.functions[i].is_async || self.functions[i].returns.as_deref().is_some_and(promise_type)));
            }
            Expression::StaticMemberExpression(m) if m.property.name == "signal" => value.signal = true,
            _ => {}
        }
        value
    }

    fn forwards_signal(&self, expression: &Expression) -> bool {
        match expression.get_inner_expression() {
            Expression::Identifier(id) => {
                id.name == "signal"
                    || self
                        .cx
                        .index()
                        .symbol(id)
                        .is_some_and(|s| self.signal_options.contains(&s) || self.arguments.get(&s).is_some_and(|v| v.signal))
            }
            e if e.get_member_expr().is_some_and(|m| m.static_property_name().is_some_and(|name| name == "signal")) => true,
            Expression::ConditionalExpression(c) => self.forwards_signal(&c.consequent) || self.forwards_signal(&c.alternate),
            Expression::LogicalExpression(l) => self.forwards_signal(&l.left) || self.forwards_signal(&l.right),
            Expression::NewExpression(n) if local::callee_name(&n.callee) == Some("Request") => {
                n.arguments.get(1).and_then(|a| a.as_expression()).is_some_and(|e| self.forwards_signal(e))
            }
            Expression::CallExpression(c) if local::root_name(c.callee.get_inner_expression()) == Some("AbortSignal") => true,
            Expression::ObjectExpression(o) => o
                .properties
                .iter()
                .rev()
                .find_map(|property| match property {
                    ObjectPropertyKind::ObjectProperty(p) if p.key.static_name().is_some_and(|n| n == "signal") => {
                        Some(match p.value.get_inner_expression() {
                            Expression::NullLiteral(_) => false,
                            Expression::Identifier(id) => id.name != "undefined",
                            _ => true,
                        })
                    }
                    ObjectPropertyKind::ObjectProperty(p) if self.forwards_signal(&p.value) => Some(true),
                    ObjectPropertyKind::SpreadProperty(p) if self.forwards_signal(&p.argument) => Some(true),
                    _ => None,
                })
                .unwrap_or(false),
            _ => false,
        }
    }
}

/// Strip trivia outside quoted text so formatting doesn't affect key equality.
fn normalized_expression(span: oxc_span::Span, source: &str, comments: &[oxc_ast::ast::Comment]) -> String {
    let mut key = String::new();
    let mut quote = None;
    let mut escaped = false;
    let start = comments.partition_point(|c| c.span.end <= span.start);
    let mut comments = comments[start..].iter().peekable();
    for (offset, ch) in span.source_text(source).char_indices() {
        let at = span.start + offset as u32;
        while comments.peek().is_some_and(|c| c.span.end <= at) {
            comments.next();
        }
        if comments.peek().is_some_and(|c| c.span.start <= at) {
            continue;
        }
        if let Some(delimiter) = quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == delimiter {
                quote = None;
            }
        } else if matches!(ch, '\'' | '"' | '`') {
            quote = Some(ch);
        } else if ch.is_whitespace() {
            continue;
        }
        key.push(ch);
    }
    key
}

fn expression_symbol(cx: &Cx, e: &Expression) -> Option<SymbolId> {
    match e.get_inner_expression() {
        Expression::Identifier(id) => cx.index().symbol(id),
        _ => None,
    }
}

fn promise_type(text: &str) -> bool {
    text.starts_with("Promise<") || text.starts_with("PromiseLike<")
}

fn has_signal_property(param: &Param) -> bool {
    param.type_text.as_deref().is_some_and(|t| t.contains("signal:") || t.contains("signal?:"))
}

pub fn is_signal_param(param: &Param) -> bool {
    param.name.as_deref() == Some("signal")
        || param.type_text.as_deref().is_some_and(|t| {
            t.split(|c: char| !c.is_alphanumeric() && c != '_').any(|name| name == "AbortSignal") && !has_signal_property(param)
        })
}

pub fn store_stem(name: &str, read: bool) -> Option<&str> {
    let prefixes: &[&str] = if read { &["read", "load", "get"] } else { &["write", "save", "set", "update"] };
    prefixes.iter().find_map(|prefix| {
        name.strip_prefix(prefix)
            .filter(|stem| {
                stem.starts_with(char::is_uppercase) || stem.starts_with('_') || matches!(name, "read" | "write" | "load" | "save")
            })
            .map(|stem| stem.trim_start_matches('_'))
    })
}

pub fn path_check(name: &str) -> bool {
    matches!(name, "exists" | "existsSync" | "access" | "accessSync" | "stat" | "statSync" | "lstat" | "lstatSync")
}

pub fn path_action(name: &str) -> bool {
    matches!(
        name,
        "open"
            | "openSync"
            | "write"
            | "writeSync"
            | "writeFile"
            | "writeFileSync"
            | "unlink"
            | "unlinkSync"
            | "mkdir"
            | "mkdirSync"
            | "rename"
            | "renameSync"
    )
}

impl AsyncEvent {
    pub fn store_stem(&self) -> Option<&str> {
        store_stem(&self.callee, self.kind == AsyncEventKind::Read).map(|stem| stem.trim_end_matches("Sync"))
    }

    pub fn is_path_check(&self) -> bool {
        path_check(&self.callee)
    }

    pub fn is_path_action(&self) -> bool {
        path_action(&self.callee)
    }

    pub fn receiver_text(&self, text: &str) -> String {
        if self.receiver == Owner::NoReceiver {
            return String::new();
        }
        let call = &text[self.span.start as usize..self.span.end as usize];
        call.split_once('(').and_then(|(callee, _)| callee.rsplit_once(&self.callee)).map_or_else(String::new, |(receiver, _)| {
            receiver.trim_end_matches(['.', '?', ' ']).chars().filter(|c| !c.is_whitespace()).collect()
        })
    }

    pub fn suspends_after(&self, read: &Self) -> bool {
        self.kind == AsyncEventKind::Await && !self.span.contains(read.span)
    }
}

impl Function {
    pub fn accepts_signal(&self) -> bool {
        self.params.iter().any(|param| is_signal_param(param) || has_signal_property(param))
    }
}
