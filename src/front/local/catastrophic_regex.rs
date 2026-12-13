//! A regex with an input that makes a backtracking match take over a million steps, proved on the
//! pattern's automaton; and the walk the regex rules share: every regex a file builds, where it is
//! kept and how it is used.

use super::Cx;
use crate::finding::Finding;
use crate::flow::regex::{Growth, Regex};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentExpression, AssignmentTarget, BinaryOperator, Expression, PropertyKey, SimpleAssignmentTarget, UpdateExpression,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::HashMap;

pub static RULE: Rule = Rule {
    id: "catastrophic-regex",
    summary: "`(a+)+$`, `(\\w+\\s?)*$`, `(\\w|\\d)+!`, `(a|aa)+b`: a regex with an input on which a failing match takes over a million steps, exponential in its length; or polynomial, when the regex runs on text from a request, a URL, a file or a response, or of degree 3 or more on a parameter's text",
    help: "remove the inner repetition (`a+` for `(a+)+`), or make the alternatives exclusive, so each character can be matched one way only",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for site in sites(cx) {
        let Some(attack) = site.regex().and_then(|r| r.attack()) else { continue };
        let message = match attack.growth {
            Growth::Exponential => {
                format!("`{}` backtracks exponentially: a failing match on `{}` takes over a million steps", site.shown(), attack.input())
            }
            // Cubic backtracking takes a million steps on about a hundred characters; quadratic needs
            // over a thousand and stays within milliseconds, so it waits for text known to be external.
            Growth::Polynomial(degree) if degree >= 3 && site.uses.iter().any(|u| u.subject == Subject::Input) => {
                let power = ["", "", "²", "³", "⁴"][degree as usize];
                format!(
                    "`{}` backtracks in O(n{power}) time on a parameter's text: a failing match on `{}` takes over a million steps",
                    site.shown(),
                    attack.input()
                )
            }
            Growth::Polynomial(_) => continue,
        };
        out.push(cx.finding(&RULE, site.node, message));
    }
}

/// A regex the file builds: a literal, or `new RegExp(…)` / `RegExp(…)`.
pub struct Site {
    /// The literal or the constructor call.
    pub node: NodeId,
    /// `None` when the pattern or the flags are not constant.
    pub pattern: Option<String>,
    pub flags: Option<String>,
    /// For `RegExp(…)`, the source of each string piece the pattern is built from, quotes removed.
    pub pieces: Vec<String>,
    pub held: Held,
    pub uses: Vec<Use>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Held {
    /// Used where it is built.
    Inline,
    /// A binding inside a function.
    Local,
    /// A module-level binding: one regex for every call.
    Module,
    /// A class field: one regex per instance, for every call of its methods.
    Field,
}

/// A call that runs the regex.
pub struct Use {
    pub node: NodeId,
    pub method: &'static str,
    /// The string the regex runs on.
    pub subject: Subject,
    /// Inside a function, so it may run more than once.
    pub in_function: bool,
    /// Inside a `while`, `do` or `for (;;)` loop of its function.
    pub looped: bool,
    /// In the test of such a loop, whose body never stores to the regex's `lastIndex`.
    pub drives_loop: bool,
    /// Its function stores to the regex's `lastIndex` in its block or an enclosing one.
    pub reset: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Subject {
    Constant,
    /// Text that comes from a parameter: the regex runs on what callers pass.
    Input,
    Unknown,
}

impl Site {
    pub fn regex(&self) -> Option<Regex> {
        Regex::parse(self.pattern.as_deref()?, self.flags.as_deref()?)
    }

    /// The regex as a literal, its pattern shortened.
    pub fn shown(&self) -> String {
        let pattern = self.pattern.as_deref().unwrap_or("…");
        let pattern =
            if pattern.chars().count() > 60 { format!("{}…", pattern.chars().take(59).collect::<String>()) } else { pattern.to_string() };
        format!("/{pattern}/{}", self.flags.as_deref().unwrap_or(""))
    }
}

/// Where a use's regex expression points: a site, by its index.
#[derive(Default)]
struct Index {
    by_span: HashMap<(u32, u32), usize>,
    by_symbol: HashMap<SymbolId, usize>,
    by_field: HashMap<(NodeId, String), usize>,
}

/// Every regex the file builds, with its uses.
pub fn sites(cx: &Cx) -> Vec<Site> {
    let mut sites = Vec::new();
    let mut index = Index::default();
    for node in cx.nodes() {
        let (pattern, flags, pieces) = match node.kind() {
            AstKind::RegExpLiteral(r) => (Some(r.regex.pattern.text.to_string()), Some(r.regex.flags.to_string()), Vec::new()),
            AstKind::NewExpression(n) if is_constructor(cx, &n.callee) => built(cx, &n.arguments),
            AstKind::CallExpression(c) if is_constructor(cx, &c.callee) => built(cx, &c.arguments),
            _ => continue,
        };
        let held = held(cx, node.id(), sites.len(), &mut index);
        sites.push(Site { node: node.id(), pattern, flags, pieces, held, uses: Vec::new() });
    }
    if sites.is_empty() {
        return sites;
    }
    let mut stores: Vec<Vec<NodeId>> = vec![Vec::new(); sites.len()];
    let mut calls = Vec::new();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::AssignmentExpression(AssignmentExpression { left: AssignmentTarget::StaticMemberExpression(m), .. })
            | AstKind::UpdateExpression(UpdateExpression { argument: SimpleAssignmentTarget::StaticMemberExpression(m), .. }) => {
                if m.property.name == "lastIndex"
                    && let Some(site) = resolve(cx, &index, node.id(), &m.object)
                {
                    stores[site].push(node.id());
                }
            }
            AstKind::CallExpression(c) => {
                let Expression::StaticMemberExpression(callee) = c.callee.get_inner_expression() else { continue };
                let Some(method) = METHODS.into_iter().find(|m| *m == callee.property.name.as_str()) else { continue };
                let first = c.arguments.first().and_then(Argument::as_expression);
                let (regex, subject) =
                    if matches!(method, "test" | "exec") { (Some(&callee.object), first) } else { (first, Some(&callee.object)) };
                if let Some(site) = regex.and_then(|r| resolve(cx, &index, node.id(), r)) {
                    calls.push((site, node.id(), method, subject.map_or(Subject::Unknown, |s| subject_of(cx, s, 2))));
                }
            }
            _ => {}
        }
    }
    for (site, node, method, subject) in calls {
        let found = usage(cx, node, method, subject, &stores[site]);
        sites[site].uses.push(found);
    }
    sites
}

/// How the regex built at `node`, site `id`, is kept; a kept one is added to `index`.
fn held(cx: &Cx, node: NodeId, id: usize, index: &mut Index) -> Held {
    let span = span_of(cx, node);
    index.by_span.insert((span.start, span.end), id);
    match cx.parent(node) {
        (_, AstKind::VariableDeclarator(d)) if d.init.as_ref().is_some_and(|e| e.get_inner_expression().span() == span) => {
            let Some(symbol) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get()).filter(|s| !written(cx, *s)) else {
                return Held::Inline;
            };
            index.by_symbol.insert(symbol, id);
            let scoping = cx.semantic.scoping();
            if scoping.symbol_scope_id(symbol) == scoping.root_scope_id() { Held::Module } else { Held::Local }
        }
        (_, AstKind::PropertyDefinition(p)) => match (&p.key, class_of(cx, node)) {
            (PropertyKey::StaticIdentifier(key), Some(class)) => {
                index.by_field.insert((class, key.name.to_string()), id);
                Held::Field
            }
            _ => Held::Inline,
        },
        (_, AstKind::AssignmentExpression(a)) => match (this_field(&a.left), class_of(cx, node)) {
            (Some(name), Some(class)) => {
                index.by_field.insert((class, name.to_string()), id);
                Held::Field
            }
            _ => Held::Inline,
        },
        _ => Held::Inline,
    }
}

/// The use of a regex by the call at `node`, given the regex's stores to `lastIndex`.
fn usage(cx: &Cx, node: NodeId, method: &'static str, subject: Subject, stores: &[NodeId]) -> Use {
    let function = cx.enclosing_function(node);
    let loops: Vec<NodeId> = cx
        .ancestors(node)
        .take_while(|(id, _)| Some(*id) != function)
        .filter(|(_, k)| matches!(k, AstKind::WhileStatement(_) | AstKind::DoWhileStatement(_) | AstKind::ForStatement(_)))
        .map(|(id, _)| id)
        .collect();
    let call = span_of(cx, node);
    let drives_loop = loops.first().is_some_and(|l| {
        let (test, body) = match cx.semantic.nodes().kind(*l) {
            AstKind::WhileStatement(w) => (w.test.span(), w.body.span()),
            AstKind::DoWhileStatement(w) => (w.test.span(), w.body.span()),
            AstKind::ForStatement(f) => (f.test.as_ref().map_or(Span::default(), GetSpan::span), f.body.span()),
            _ => return false,
        };
        contains(test, call) && !stores.iter().any(|s| contains(body, span_of(cx, *s)))
    });
    let reset = stores.iter().any(|store| {
        cx.enclosing_function(*store) == function
            && cx
                .ancestors(*store)
                .find(|(_, k)| matches!(k, AstKind::ExpressionStatement(_)))
                .is_some_and(|(statement, _)| contains(span_of(cx, cx.parent(statement).0), call))
    });
    Use { node, method, subject, in_function: function.is_some(), looped: !loops.is_empty(), drives_loop, reset }
}

const METHODS: [&str; 8] = ["test", "exec", "match", "matchAll", "replace", "replaceAll", "split", "search"];

fn span_of(cx: &Cx, node: NodeId) -> Span {
    cx.semantic.nodes().kind(node).span()
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end && outer.end > outer.start
}

/// `RegExp`, the global.
fn is_constructor(cx: &Cx, callee: &Expression) -> bool {
    matches!(callee.get_inner_expression(), Expression::Identifier(id) if id.name == "RegExp" && symbol(cx, id).is_none())
}

fn symbol(cx: &Cx, id: &oxc_ast::ast::IdentifierReference) -> Option<SymbolId> {
    cx.semantic.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

fn written(cx: &Cx, symbol: SymbolId) -> bool {
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| r.is_write())
}

/// The pattern, the flags and the string pieces of `RegExp(pattern, flags)`.
fn built(cx: &Cx, arguments: &[Argument]) -> (Option<String>, Option<String>, Vec<String>) {
    let pattern = arguments.first().and_then(Argument::as_expression);
    let flags = match arguments.get(1).and_then(Argument::as_expression).map(Expression::get_inner_expression) {
        None if arguments.len() < 2 => Some(String::new()),
        Some(Expression::StringLiteral(s)) => s.value.as_str().map(String::from),
        _ => None,
    };
    let mut pieces = Vec::new();
    if let Some(pattern) = pattern {
        string_pieces(cx, pattern, &mut pieces, 2);
    }
    (pattern.and_then(|p| constant(cx, p, 2)), flags, pieces)
}

/// The value of a constant string expression: a literal, a template without holes, or a `const`
/// bound to one.
fn constant(cx: &Cx, expression: &Expression, depth: u8) -> Option<String> {
    match expression.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str().map(String::from),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str().map(String::from),
        Expression::Identifier(id) if depth > 0 => constant(cx, initializer(cx, id)?, depth - 1),
        _ => None,
    }
}

/// The source of every string literal and template piece `expression` concatenates.
fn string_pieces(cx: &Cx, expression: &Expression, out: &mut Vec<String>, depth: u8) {
    match expression.get_inner_expression() {
        Expression::StringLiteral(s) => {
            let raw = &cx.text()[s.span.start as usize..s.span.end as usize];
            out.push(raw.get(1..raw.len().saturating_sub(1)).unwrap_or_default().to_string());
        }
        Expression::TemplateLiteral(t) => out.extend(t.quasis.iter().map(|q| q.value.raw.to_string())),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            string_pieces(cx, &b.left, out, depth);
            string_pieces(cx, &b.right, out, depth);
        }
        Expression::Identifier(id) if depth > 0 => {
            if let Some(init) = initializer(cx, id) {
                string_pieces(cx, init, out, depth - 1);
            }
        }
        _ => {}
    }
}

/// The initializer of the never-reassigned variable `id` names.
fn initializer<'a>(cx: &Cx<'_, 'a>, id: &oxc_ast::ast::IdentifierReference) -> Option<&'a Expression<'a>> {
    let symbol = symbol(cx, id).filter(|s| !written(cx, *s))?;
    match cx.semantic.nodes().kind(cx.semantic.scoping().symbol_declaration(symbol)) {
        AstKind::VariableDeclarator(d) => d.init.as_ref(),
        _ => None,
    }
}

/// What the regex expression of a call at `at` refers to.
fn resolve(cx: &Cx, index: &Index, at: NodeId, expression: &Expression) -> Option<usize> {
    match expression.get_inner_expression() {
        Expression::Identifier(id) => index.by_symbol.get(&symbol(cx, id)?).copied(),
        Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            index.by_field.get(&(class_of(cx, at)?, m.property.name.to_string())).copied()
        }
        e => index.by_span.get(&(e.span().start, e.span().end)).copied(),
    }
}

/// `name` of `this.name = …`.
fn this_field<'a>(target: &'a AssignmentTarget) -> Option<&'a str> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(m.property.name.as_str())
        }
        _ => None,
    }
}

fn class_of(cx: &Cx, node: NodeId) -> Option<NodeId> {
    cx.ancestors(node).find(|(_, k)| matches!(k, AstKind::Class(_))).map(|(id, _)| id)
}

/// Where the string a regex runs on comes from.
fn subject_of(cx: &Cx, expression: &Expression, depth: u8) -> Subject {
    match expression.get_inner_expression() {
        Expression::StringLiteral(_) | Expression::NumericLiteral(_) => Subject::Constant,
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => Subject::Constant,
        Expression::Identifier(id) => {
            let Some(symbol) = symbol(cx, id) else { return Subject::Unknown };
            let declaration = cx.semantic.scoping().symbol_declaration(symbol);
            match cx.semantic.nodes().kind(declaration) {
                AstKind::FormalParameter(_) => Subject::Input,
                _ if cx
                    .ancestors(declaration)
                    .take_while(|(_, k)| !super::is_function(k))
                    .any(|(_, k)| matches!(k, AstKind::FormalParameter(_))) =>
                {
                    Subject::Input
                }
                AstKind::VariableDeclarator(_) if depth > 0 => {
                    initializer(cx, id).map_or(Subject::Unknown, |init| subject_of(cx, init, depth - 1))
                }
                _ => Subject::Unknown,
            }
        }
        Expression::StaticMemberExpression(m) => input_or_unknown(subject_of(cx, &m.object, depth)),
        Expression::ComputedMemberExpression(m) => input_or_unknown(subject_of(cx, &m.object, depth)),
        Expression::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => input_or_unknown(subject_of(cx, &m.object, depth)),
            _ => Subject::Unknown,
        },
        _ => Subject::Unknown,
    }
}

/// A member or method result of a parameter's text is the parameter's; of anything else, unknown.
fn input_or_unknown(subject: Subject) -> Subject {
    if subject == Subject::Input { Subject::Input } else { Subject::Unknown }
}
