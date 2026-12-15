//! Trace quoted metric parameters to a Server-Timing header in the same module.

use super::{generated_encoder::detect_hazard, local::LineIndex};
use crate::model::{FileKind, Program};
use crate::study::StudySite;
use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Encoder {
    None,
    GlobalQuoteAndBackslash,
    NonGlobalQuoteAndBackslash,
    QuoteOnly,
    BackslashOnly,
    Opaque,
}

pub(crate) struct Branch {
    pub encoder: Encoder,
    pub with_duration: bool,
    pub omit_empty: bool,
    pub prefix: String,
}

pub(crate) struct Emitter {
    pub id: String,
    pub digest: String,
    pub sites: Vec<StudySite>,
    pub branches: Vec<Branch>,
}

type Expr<'a> = &'a Expression<'a>;
type Call<'a> = &'a CallExpression<'a>;

fn method<'a>(call: Call<'a>) -> Option<(Expr<'a>, &'a str)> {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    (!m.optional && !call.optional).then_some((&m.object, m.property.name.as_str()))
}

fn arg<'a>(call: Call<'a>, index: usize) -> Option<Expr<'a>> {
    Some(call.arguments.get(index)?.as_expression()?.get_inner_expression())
}

fn literal<'a>(e: Expr<'a>) -> Option<&'a str> {
    let Expression::StringLiteral(s) = e else { return None };
    s.value.as_str()
}

struct Context<'a> {
    sem: &'a Semantic<'a>,
    calls: Vec<(NodeId, Call<'a>)>,
}

impl<'a> Context<'a> {
    fn symbol(&self, e: Expr<'a>) -> Option<SymbolId> {
        let id = e.get_identifier_reference()?;
        let sym = self.sem.scoping().get_reference(id.reference_id.get()?).symbol_id()?;
        (!self.sem.symbol_references(sym).any(|r| r.is_write())).then_some(sym)
    }

    fn binding(&self, e: Expr<'a>) -> Option<AstKind<'a>> {
        Some(self.sem.symbol_declaration(self.symbol(e)?).kind())
    }

    fn resolve(&self, e: Expr<'a>) -> Option<Expr<'a>> {
        let Some(AstKind::VariableDeclarator(d)) = self.binding(e) else { return Some(e.get_inner_expression()) };
        d.id.get_binding_identifier()?;
        let init = d.init.as_ref()?;
        (init.span().end <= e.span().start).then(|| init.get_inner_expression())
    }

    fn parameter(&self, e: Expr<'a>) -> Option<SymbolId> {
        let AstKind::FormalParameter(p) = self.binding(e)? else { return None };
        p.pattern.get_binding_identifier()?.symbol_id.get()
    }

    fn string_input(&self, e: Expr<'a>) -> Option<SymbolId> {
        let AstKind::FormalParameter(p) = self.binding(e)? else { return None };
        if let Some(annotation) = &p.type_annotation {
            match &annotation.type_annotation {
                TSType::TSStringKeyword(_) | TSType::TSAnyKeyword(_) => {}
                TSType::TSUnionType(u) if u.types.iter().any(|t| matches!(t, TSType::TSStringKeyword(_))) => {}
                _ => return None,
            }
        }
        let symbol = self.parameter(e)?;
        // A validation, assertion or other consumer may have excluded the counterexample.
        for reference in self.sem.symbol_references(symbol) {
            let span = self.sem.reference_span(reference);
            if span == e.span() {
                continue;
            }
            // A number/string overload can format the same binding as a duration in the other arm.
            if self.sem.nodes().ancestor_kinds(reference.node_id()).any(|k| {
                let AstKind::IfStatement(check) = k else { return false };
                let Some((tested, "number")) = self.type_test(&check.test) else { return false };
                tested == symbol
                    && check.alternate.as_ref().is_some_and(|s| s.span().contains_inclusive(e.span()))
                    && (check.test.span().contains_inclusive(span) || check.consequent.span().contains_inclusive(span))
            }) {
                continue;
            }
            if !matches!(self.sem.nodes().parent_kind(reference.node_id()), AstKind::ConditionalExpression(c) if c.test.span() == span) {
                return None;
            }
        }
        Some(symbol)
    }

    fn type_test(&self, test: Expr<'a>) -> Option<(SymbolId, &'a str)> {
        let Expression::BinaryExpression(b) = test else { return None };
        let Expression::UnaryExpression(u) = b.left.get_inner_expression() else { return None };
        if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) || u.operator != UnaryOperator::Typeof {
            return None;
        }
        Some((self.parameter(&u.argument)?, literal(&b.right)?))
    }

    fn headers(&self, receiver: Expr<'a>) -> bool {
        match self.binding(receiver) {
            Some(AstKind::FormalParameter(p)) => {
                let Some(t) = &p.type_annotation else { return false };
                let TSType::TSTypeReference(r) = &t.type_annotation else { return false };
                matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "Headers" && self.sem.is_reference_to_global_variable(id))
            }
            _ => match self.resolve(receiver) {
                Some(Expression::StaticMemberExpression(m)) => m.property.name == "headers",
                Some(Expression::NewExpression(n)) => n.callee.is_specific_id("Headers") && self.symbol(&n.callee).is_none(),
                _ => false,
            },
        }
    }

    fn context_uses(&self, key: &str, field: &str, pushes: &[Span]) -> Option<()> {
        let nodes = self.sem.nodes();
        let known_use = |id| match nodes.parent_kind(id) {
            AstKind::IfStatement(_) => true,
            AstKind::UnaryExpression(u) => u.operator == UnaryOperator::LogicalNot,
            AstKind::StaticMemberExpression(m) => m.property.name != field || pushes.contains(&m.span),
            _ => false,
        };
        for &(id, call) in &self.calls {
            if !matches!(method(call), Some((_, "get"))) || arg(call, 0).and_then(literal) != Some(key) {
                continue;
            }
            if let AstKind::VariableDeclarator(d) = nodes.parent_kind(id) {
                let sym = d.id.get_binding_identifier()?.symbol_id.get()?;
                if self.sem.symbol_references(sym).any(|r| !known_use(r.node_id())) {
                    return None;
                }
            } else if !known_use(id) {
                return None;
            }
        }
        Some(())
    }

    fn flag(&self, member: &'a StaticMemberExpression<'a>, expected: bool) -> bool {
        if self.parameter(&member.object).is_some() {
            return true;
        }
        let Some(Expression::ObjectExpression(options)) = self.resolve(&member.object) else { return false };
        options.properties.iter().rev().find_map(|prop| {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
            (p.key.static_name()?.as_str()? == member.property.name)
                .then(|| matches!(&p.value, Expression::BooleanLiteral(b) if b.value == expected))
        }) == Some(true)
    }

    fn enabled(&self, id: NodeId) -> bool {
        let span = self.sem.nodes().kind(id).span();
        for kind in self.sem.nodes().ancestor_kinds(id) {
            let check = match kind {
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => break,
                AstKind::ConditionalExpression(_) | AstKind::LogicalExpression(_) => return false,
                AstKind::IfStatement(check) => check,
                _ => continue,
            };
            let positive = check.consequent.span().contains_inclusive(span);
            let Some(test) = self.resolve(&check.test) else { return false };
            let possible = match test {
                Expression::BooleanLiteral(b) => b.value == positive,
                Expression::Identifier(_) => self.parameter(test).is_some(),
                Expression::BinaryExpression(_) => matches!(self.type_test(test), Some((_, "number" | "string"))),
                Expression::ConditionalExpression(c) => {
                    matches!(&c.alternate, Expression::StaticMemberExpression(m) if self.flag(m, positive))
                }
                Expression::StaticMemberExpression(m) => self.flag(m, positive),
                _ => false,
            };
            if !possible {
                return false;
            }
        }
        true
    }

    fn metrics(&self, receiver: Expr<'a>, value: Expr<'a>) -> Option<Vec<Expr<'a>>> {
        let value = self.resolve(value)?;
        let Expression::CallExpression(join) = value else { return Some(vec![value]) };
        let (array, "join") = method(join)? else { return None };
        if join.arguments.len() != 1 || !matches!(literal(arg(join, 0)?)?, "," | ", ") {
            return None;
        }
        let buffer = self.symbol(array)?;
        let Expression::ArrayExpression(init) = self.resolve(array)? else { return None };
        if !init.elements.is_empty() {
            return None;
        }
        let mut sources = Vec::new();
        let mut allowed = vec![array.span()];
        let mut pushes = Vec::new();
        let mut slot = None;
        for &(_, call) in &self.calls {
            let Some((context, "set")) = method(call) else { continue };
            let Some(Expression::ObjectExpression(obj)) = arg(call, 1) else { continue };
            for property in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = property else { return None };
                if self.symbol(&p.value) != Some(buffer) {
                    continue;
                }
                let Expression::StaticMemberExpression(headers) = receiver else { return None };
                let Expression::StaticMemberExpression(response) = &headers.object else { return None };
                if slot.is_some() || self.parameter(context)? != self.parameter(&response.object)? || call.span.end > join.span.start {
                    return None;
                }
                allowed.push(p.value.span());
                slot = Some((literal(arg(call, 0)?)?, p.key.static_name()?.as_str()?.to_owned()));
            }
        }
        for &(id, push) in &self.calls {
            let Some((target, "push")) = method(push) else { continue };
            if self.symbol(target) == Some(buffer) {
                if push.span.end > join.span.start {
                    return None;
                }
                allowed.push(target.span());
            } else if let Some((key, field)) = &slot {
                let Expression::StaticMemberExpression(member) = target else { continue };
                if member.property.name != field.as_str() {
                    continue;
                }
                let Expression::CallExpression(get) = self.resolve(&member.object)? else { continue };
                let Some((context, "get")) = method(get) else { continue };
                if literal(arg(get, 0)?)? != *key || self.parameter(context).is_none() {
                    continue;
                }
                pushes.push(member.span);
            } else {
                continue;
            }
            if push.arguments.len() != 1 || !self.enabled(id) {
                return None;
            }
            sources.push(self.resolve(arg(push, 0)?)?);
        }
        if self.sem.symbol_references(buffer).any(|r| !allowed.contains(&self.sem.reference_span(r))) {
            return None;
        }
        if let Some((key, field)) = slot {
            self.context_uses(key, &field, &pushes)?;
        }
        Some(sources)
    }

    fn encoded(&self, value: Expr<'a>) -> Option<(SymbolId, Encoder)> {
        let value = self.resolve(value)?;
        let Expression::CallExpression(call) = value else { return Some((self.string_input(value)?, Encoder::None)) };
        let (receiver, encoder) = replacement(call)?;
        if let Expression::CallExpression(first) = receiver {
            let (raw, Encoder::BackslashOnly) = replacement(first)? else { return None };
            if encoder != Encoder::QuoteOnly {
                return None;
            }
            return Some((self.string_input(raw)?, Encoder::GlobalQuoteAndBackslash));
        }
        Some((self.string_input(receiver)?, encoder))
    }

    fn helper(&self, value: Expr<'a>, quoted: bool) -> Option<(SymbolId, Encoder)> {
        let Expression::CallExpression(call) = value else { return None };
        if call.optional || call.arguments.len() != 1 {
            return None;
        }
        let (params, body) = match self.binding(&call.callee)? {
            AstKind::VariableDeclarator(d) => {
                let Expression::ArrowFunctionExpression(f) = d.init.as_ref()?.get_inner_expression() else { return None };
                if f.r#async {
                    return None;
                }
                let body = match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => returned(b)?,
                    expr => expr.as_expression()?,
                };
                (&f.params, body)
            }
            AstKind::Function(f) if !f.r#async && !f.generator => (&f.params, returned(f.body.as_ref()?)?),
            _ => return None,
        };
        let [param] = params.items.as_slice() else { return None };
        let inner = if quoted {
            let parts = Parts::new(body)?;
            if parts.text != ["\"", "\""] {
                return None;
            }
            parts.values[0]
        } else {
            body
        };
        let (symbol, encoder) = self.encoded(inner)?;
        if param.pattern.get_binding_identifier()?.symbol_id.get()? != symbol {
            return None;
        }
        Some((self.string_input(arg(call, 0)?)?, encoder))
    }

    fn branch(&self, value: Expr<'a>) -> Option<(Branch, Span)> {
        let (guard, metric) = match value {
            Expression::ConditionalExpression(c) => (Some(self.symbol(&c.test)?), c.consequent.get_inner_expression()),
            _ => (None, value),
        };
        let mut parts = Parts::new(metric)?;
        let desc = parts.values.pop()?;
        let end = parts.text.pop()?;
        let before = parts.text.last_mut()?;
        let quoted = match end.as_str() {
            "\"" if before.ends_with(";desc=\"") => false,
            "" if before.ends_with(";desc=") => true,
            _ => return None,
        };
        before.truncate(before.rfind(";desc=")?);
        let prefix = self.prefix(parts)?;
        if let Expression::ConditionalExpression(c) = value
            && self.prefix(Parts::new(&c.alternate)?)? != prefix
        {
            return None;
        }
        let input = if quoted { self.helper(desc, true) } else { self.encoded(desc).or_else(|| self.helper(desc, false)) };
        let encoder = match input {
            Some((sym, encoder)) if guard.is_none_or(|g| g == sym) => encoder,
            _ => Encoder::Opaque,
        };
        Some((Branch { with_duration: prefix.contains(";dur="), prefix, omit_empty: guard.is_some(), encoder }, metric.span()))
    }

    fn prefix(&self, parts: Parts<'a>) -> Option<String> {
        let mut prefix = parts.text[0].clone();
        for (expr, tail) in parts.values.into_iter().zip(&parts.text[1..]) {
            if prefix.is_empty() {
                self.parameter(expr)?;
                prefix.push('m');
            } else if prefix.ends_with(";dur=") {
                match self.resolve(expr)? {
                    Expression::NumericLiteral(n) => prefix.push_str(&n.value.to_string()),
                    Expression::CallExpression(c) => {
                        let (number, "toFixed") = method(c)? else { return None };
                        self.parameter(number)?;
                        prefix.push_str("1.0");
                    }
                    other => {
                        self.parameter(other)?;
                        prefix.push('1');
                    }
                }
            } else {
                return None;
            }
            prefix.push_str(tail);
        }
        let name = match prefix.split_once(";dur=") {
            Some((name, dur)) if dur.parse::<f64>().ok()?.is_finite() => name,
            _ => &prefix,
        };
        (!name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_|~\x60".contains(&b))).then_some(prefix)
    }
}

fn returned<'a>(body: &'a FunctionBody<'a>) -> Option<Expr<'a>> {
    let [Statement::ReturnStatement(r)] = body.statements.as_slice() else { return None };
    r.argument.as_ref()
}

fn replacement<'a>(call: Call<'a>) -> Option<(Expr<'a>, Encoder)> {
    let (receiver, name @ ("replace" | "replaceAll")) = method(call)? else { return None };
    if call.arguments.len() != 2 {
        return None;
    }
    let replacement = literal(arg(call, 1)?)?.strip_prefix('\\')?;
    let (pattern, global, capture) = match arg(call, 0)? {
        Expression::RegExpLiteral(r) => {
            let pattern = r.regex.pattern.text.as_str();
            let global = r.regex.flags.contains(RegExpFlags::G);
            if !(r.regex.flags - RegExpFlags::G).is_empty() || (name == "replaceAll" && !global) {
                return None;
            }
            let group = pattern.strip_prefix('(').and_then(|s| s.strip_suffix(')'));
            (group.unwrap_or(pattern), global, group.is_some())
        }
        Expression::StringLiteral(s) if name == "replaceAll" => match s.value.as_str()? {
            "\"" => ("\"", true, false),
            "\\" => (r"\\", true, false),
            _ => return None,
        },
        _ => return None,
    };
    let matched = replacement == "$&" || (capture && replacement == "$1");
    let encoder = match pattern {
        r#"["\\]"# | r#"[\\"]"# | r#"[\"\\]"# | r#"[\\\"]"# if matched => {
            if global {
                Encoder::GlobalQuoteAndBackslash
            } else {
                Encoder::NonGlobalQuoteAndBackslash
            }
        }
        "\"" | "\\\"" | "[\"]" if global && (matched || replacement == "\"") => Encoder::QuoteOnly,
        r"\\" | r"[\\]" if global && (matched || replacement == "\\") => Encoder::BackslashOnly,
        _ => return None,
    };
    Some((receiver.get_inner_expression(), encoder))
}

// Adjacent string literals and template quasis share a slot between substitutions.
struct Parts<'a> {
    text: Vec<String>,
    values: Vec<Expr<'a>>,
}

impl<'a> Parts<'a> {
    fn new(e: Expr<'a>) -> Option<Self> {
        let mut parts = Self { text: vec![String::new()], values: vec![] };
        let mut stack = vec![e];
        while let Some(expr) = stack.pop() {
            match expr.get_inner_expression() {
                Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                    stack.extend([&b.right, &b.left]);
                }
                Expression::StringLiteral(s) => parts.text.last_mut()?.push_str(s.value.as_str()?),
                Expression::TemplateLiteral(t) => {
                    parts.text.last_mut()?.push_str(t.quasis.first()?.value.cooked?.as_str()?);
                    for (sub, quasi) in t.expressions.iter().zip(&t.quasis[1..]) {
                        parts.values.push(sub.get_inner_expression());
                        parts.text.push(quasi.value.cooked?.as_str()?.to_owned());
                    }
                }
                other => {
                    parts.values.push(other);
                    parts.text.push(String::new());
                }
            }
        }
        Some(parts)
    }
}

pub(crate) fn extract_program(program: &Program) -> Vec<Emitter> {
    let mut emitters = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !text.contains(";desc=") || !(text.contains("append") || text.contains("set")) {
            continue;
        }
        let path = file.path.as_str();
        let allocator = Allocator::default();
        let parsed = super::parse(&allocator, &file.path, text);
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let sem = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let calls = sem
            .nodes()
            .iter()
            .filter_map(|n| match n.kind() {
                AstKind::CallExpression(c) => Some((n.id(), c)),
                _ => None,
            })
            .collect();
        let cx = Context { sem: &sem, calls };
        let hazard = detect_hazard(&sem)
            || sem.nodes().iter().any(|n| match n.kind() {
                AstKind::StaticMemberExpression(m) => m.object.is_specific_id("String") && m.property.name == "prototype",
                AstKind::ComputedMemberExpression(m) => m.object.is_specific_id("String") && literal(&m.expression) == Some("prototype"),
                _ => false,
            });
        let lines = LineIndex::new(text);
        let site = |span: Span, label: &str| {
            let loc = lines.span(span.start, span.end);
            StudySite {
                path: path.into(),
                line: loc.line,
                column: loc.column,
                label: label.into(),
                excerpt: span.source_text(text).lines().next().unwrap_or_default().trim().chars().take(120).collect(),
            }
        };
        let mut ordinal = 0;
        for &(id, sink) in &cx.calls {
            let Some((receiver, "append" | "set")) = method(sink) else { continue };
            let Some(header) = arg(sink, 0).and_then(literal) else { continue };
            if sink.arguments.len() != 2 || !cx.headers(receiver) {
                continue;
            }
            let sources = arg(sink, 1).and_then(|e| cx.metrics(receiver, e));
            let candidates = sources.and_then(|items| items.into_iter().map(|e| cx.branch(e)).collect::<Option<Vec<_>>>());
            let timing = header.eq_ignore_ascii_case("Server-Timing");
            if !timing && candidates.as_ref().is_none_or(Vec::is_empty) {
                continue;
            }
            let mut candidates = if timing && !hazard && cx.enabled(id) { candidates.unwrap_or_default() } else { Vec::new() };
            candidates.sort_by_key(|(b, _)| b.with_duration);
            if candidates.windows(2).any(|pair| pair[0].0.with_duration == pair[1].0.with_duration) {
                candidates.clear();
            }
            let mut sites = candidates.iter().map(|(_, span)| site(*span, "Serialize the metric description")).collect::<Vec<_>>();
            sites.push(site(sink.span, "Write the HTTP header"));
            emitters.push(Emitter {
                id: format!("metric-quoting:{path}:{ordinal}"),
                digest: format!("{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes())),
                sites,
                branches: candidates.into_iter().map(|(branch, _)| branch).collect(),
            });
            ordinal += 1;
        }
    }
    emitters
}
