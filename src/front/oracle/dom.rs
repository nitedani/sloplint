//! Positive element witnesses for DOM lookups. A declaration gives the nullable
//! result. Only markup for this document or a write to this node can refine it.

use crate::model::{FileFacts, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::{
    AstKind,
    ast::{Argument, AssignmentTarget, CallExpression, Expression, JSXChild, JSXElement, JSXElementName, ObjectPropertyKind, Statement},
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::SourceType;
use std::collections::{BTreeSet, HashMap, HashSet};

type Selectors = BTreeSet<String>;
type Reads = BTreeSet<(u32, u32)>;

fn analyze<T: Default>(program: &Program, path: &RepoPath, visit: impl FnOnce(&Semantic) -> T) -> T {
    let Some(text) = program.snapshot.text(path) else { return T::default() };
    let Ok(kind) = SourceType::from_path(path.as_str()) else { return T::default() };
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, text, kind).parse();
    if !parsed.diagnostics.is_empty() {
        return T::default();
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    visit(&semantic)
}

fn symbol(s: &Semantic, e: &Expression) -> Option<SymbolId> {
    let Expression::Identifier(id) = e.get_inner_expression() else { return None };
    s.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

fn stable(s: &Semantic, e: &Expression) -> Option<SymbolId> {
    let id = symbol(s, e)?;
    (!s.scoping().get_resolved_references(id).any(|r| r.is_write())).then_some(id)
}

fn init<'a>(s: &Semantic<'a>, id: SymbolId) -> Option<&'a Expression<'a>> {
    let AstKind::VariableDeclarator(d) = s.nodes().kind(s.scoping().symbol_declaration(id)) else { return None };
    d.init.as_ref().map(Expression::get_inner_expression)
}

fn literal<'a>(s: &Semantic<'a>, e: &'a Expression<'a>) -> Option<&'a str> {
    let e = if let Some(id) = stable(s, e) { init(s, id)? } else { e.get_inner_expression() };
    match e {
        Expression::StringLiteral(lit) => lit.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str(),
        _ => None,
    }
}

fn document(s: &Semantic, e: &Expression) -> bool {
    e.is_specific_id("document") && symbol(s, e).is_none()
}

fn method<'a>(call: &'a CallExpression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    Some((&m.object, m.property.name.as_str()))
}

fn arg<'a>(call: &'a CallExpression<'a>) -> Option<&'a Expression<'a>> {
    call.arguments.first()?.as_expression()
}

fn query(s: &Semantic, call: &CallExpression) -> Option<String> {
    let name = literal(s, arg(call)?)?;
    match method(call)?.1 {
        "querySelector" => Some(name.into()),
        "getElementById" => Some(format!("#{name}")),
        _ => None,
    }
}

fn body(s: &Semantic, e: &Expression) -> bool {
    matches!(e.get_inner_expression(),Expression::StaticMemberExpression(m)
        if document(s,&m.object) && matches!(m.property.name.as_str(),"documentElement"|"body"))
}

fn enclosing(s: &Semantic, node: NodeId) -> Option<NodeId> {
    s.nodes().ancestor_ids(node).find(|&id| matches!(s.nodes().kind(id), AstKind::FunctionBody(_) | AstKind::Program(_)))
}

/// A standalone write on the direct path to a subsequent read.
fn direct(s: &Semantic, node: NodeId) -> bool {
    let statement = s.nodes().parent_id(node);
    matches!(s.nodes().kind(statement), AstKind::ExpressionStatement(_))
        && matches!(s.nodes().parent_kind(statement), AstKind::FunctionBody(_) | AstKind::Program(_))
}

/// Static elements in HTML outside comments, raw text and dynamic tag boundaries.
/// No selector grammar beyond single tags, IDs and classes is inferred.
fn markup(text: &str) -> Selectors {
    let mut found = Selectors::new();
    let mut input = text;
    while let Some((_, rest)) = input.split_once('<') {
        if let Some(comment) = rest.strip_prefix("!--") {
            let Some((_, tail)) = comment.split_once("-->") else { break };
            input = tail;
            continue;
        }
        let Some((tag, tail)) = rest.split_once('>') else { break };
        input = tail;
        let name = tag.split_ascii_whitespace().next().unwrap_or("").trim_end_matches('/');
        if tag.contains('<') || name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-') {
            continue;
        }
        let name = name.to_ascii_lowercase();
        if matches!(name.as_str(), "script" | "style" | "textarea" | "title" | "template") {
            let Some((_, tail)) = tail.split_once(&format!("</{name}>")) else { break };
            input = tail;
            continue;
        }
        found.insert(name.clone());
        let mut attrs = tag[name.len()..].trim_start();
        while let Some((key, value)) = attrs.split_once('=') {
            let value = value.trim_start();
            let Some(quote @ ('\'' | '"')) = value.chars().next() else { break };
            let Some((value, tail)) = value[1..].split_once(quote) else { break };
            attrs = tail.trim_start();
            if value.contains('\0') {
                continue;
            }
            match key.trim() {
                "id" => {
                    found.insert(format!("#{value}"));
                }
                "class" => found.extend(value.split_ascii_whitespace().map(|name| format!(".{name}"))),
                _ => {}
            }
        }
    }
    found
}

fn jsx(child: &JSXElement, out: &mut Selectors) {
    let JSXElementName::Identifier(name) = &child.opening_element.name else { return };
    out.insert(name.name.to_string());
    jsx_children(&child.children, out);
}

fn jsx_children(children: &[JSXChild], out: &mut Selectors) {
    for child in children {
        match child {
            JSXChild::Element(e) => jsx(e, out),
            JSXChild::Fragment(f) => jsx_children(&f.children, out),
            _ => {}
        }
    }
}

fn rendered(s: &Semantic, page: bool) -> Option<Selectors> {
    let mut result = None;
    for n in s.nodes().iter() {
        let AstKind::Function(f) = n.kind() else { continue };
        let Some(name) = f.id.as_ref() else { continue };
        if name.name != if page { "Page" } else { "onRenderHtml" } {
            continue;
        }
        let body = f.body.as_ref()?;
        let Statement::ReturnStatement(ret) = body.statements.last()? else { return None };
        if s.nodes()
            .iter()
            .any(|node| matches!(node.kind(), AstKind::ReturnStatement(r) if r.span !=ret.span && body.span.contains_inclusive(r.span)))
        {
            return None;
        }
        let mut e = ret.argument.as_ref()?.get_inner_expression();
        let mut out = Selectors::new();
        if page {
            match e {
                Expression::JSXElement(elem) => jsx(elem, &mut out),
                Expression::JSXFragment(f) => jsx_children(&f.children, &mut out),
                _ => return None,
            }
        } else {
            if let Expression::ObjectExpression(obj) = e {
                let mut html = None;
                for property in &obj.properties {
                    let ObjectPropertyKind::ObjectProperty(p) = property else { return None };
                    if p.key.static_name()? == "documentHtml" && html.replace(&p.value).is_some() {
                        return None;
                    }
                }
                e = html?;
            }
            if let Some(id) = stable(s, e) {
                e = init(s, id)?;
            }
            let Expression::TaggedTemplateExpression(t) = e else { return None };
            if !imported(s, stable(s, &t.tag)?, "vike/server", "escapeInject") {
                return None;
            }
            let html = t.quasi.quasis.iter().map(|q| q.value.raw.as_str()).collect::<Vec<_>>().join("\0");
            out = markup(&html);
        }
        if result.replace(out).is_some() {
            return None;
        }
    }
    result
}

/// These framework entry points run against the corresponding renderer or page,
/// never a similarly named template from an unrelated directory.
fn rendered_document(program: &Program, facts: &FileFacts) -> Selectors {
    let path = facts.path.as_str();
    let dir = path.strip_suffix(facts.path.file_name()).unwrap();
    let Some((stem, _)) = facts.path.file_name().rsplit_once('.') else { return Selectors::new() };
    let page = match stem {
        "+client" => true,
        "+onRenderClient" | "+onPageTransitionStart" | "+onPageTransitionEnd" => false,
        _ => return Selectors::new(),
    };
    if !page && !facts.functions.iter().any(|f| f.exported_as.iter().any(|e| e == &stem[1..])) {
        return Selectors::new();
    }
    let sibling = |stem: &str| {
        let mut matching = ["js", "ts", "jsx", "tsx"]
            .into_iter()
            .map(|ext| RepoPath::new(format!("{dir}{stem}.{ext}")))
            .filter(|p| program.file(p).is_some());
        let first = matching.next()?;
        matching.next().is_none().then_some(first)
    };
    if page
        && !sibling("+renderMode").is_some_and(|mode| {
            analyze(program, &mode, |s| {
                s.nodes().iter().any(|n| {
                    let AstKind::ExportDefaultDeclaration(d) = n.kind() else { return false };
                    d.declaration.as_expression().is_some_and(|e| literal(s, e) == Some("HTML"))
                })
            })
        })
    {
        return Selectors::new();
    }
    let Some(template) = sibling(if page { "+Page" } else { "+onRenderHtml" }) else { return Selectors::new() };
    let Some(index) = program.file(&template) else { return Selectors::new() };
    let export = if page { "default" } else { "onRenderHtml" };
    let name = if page { "Page" } else { "onRenderHtml" };
    if !program.files[index].functions.iter().any(|f| f.name.as_deref() == Some(name) && f.exported_as.iter().any(|e| e == export)) {
        return Selectors::new();
    }
    analyze(program, &template, |s| rendered(s, page)).unwrap_or_default()
}

#[derive(Default)]
struct Tree {
    nodes: HashMap<SymbolId, Selectors>,
    parents: HashMap<SymbolId, SymbolId>,
    factories: HashMap<SymbolId, SymbolId>,
}

impl Tree {
    fn append(&mut self, to: SymbolId, from: SymbolId) {
        if self.nodes.contains_key(&from) && self.nodes.contains_key(&to) {
            self.parents.insert(from, to);
        }
    }

    fn clear(&mut self, id: SymbolId) {
        self.parents.retain(|_, parent| *parent != id);
    }

    fn materialized(&self, s: &Semantic, e: &Expression) -> Option<SymbolId> {
        if let Expression::CallExpression(call) = e.get_inner_expression() {
            self.factories.get(&stable(s, &call.callee)?).copied()
        } else {
            stable(s, e).filter(|id| self.nodes.contains_key(id))
        }
    }

    fn descendant(&self, root: SymbolId, selector: &str) -> bool {
        self.nodes.iter().any(|(node, names)| {
            if !names.contains(selector) {
                return false;
            }
            let mut seen = HashSet::new();
            let mut next = *node;
            while seen.insert(next) {
                let Some(&parent) = self.parents.get(&next) else { return false };
                if parent == root {
                    return true;
                }
                next = parent;
            }
            false
        })
    }

    fn record(&mut self, s: &Semantic, id: NodeId) {
        match s.nodes().kind(id) {
            AstKind::VariableDeclarator(d) => {
                let Some(Expression::CallExpression(call)) = &d.init else { return };
                let Some((receiver, "createElement")) = method(call) else { return };
                if !document(s, receiver) {
                    return;
                }
                if let Some(symbol) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get())
                    && let Some(tag) = arg(call).and_then(|e| literal(s, e))
                {
                    self.nodes.insert(symbol, Selectors::from([tag.to_string()]));
                }
            }
            AstKind::AssignmentExpression(a) => {
                let AssignmentTarget::StaticMemberExpression(m) = &a.left else { return };
                let Some(target) = stable(s, &m.object) else { return };
                let Some(names) = self.nodes.get_mut(&target) else { return };
                match m.property.name.as_str() {
                    "className" | "id" => {
                        let prefix = if m.property.name == "id" { '#' } else { '.' };
                        names.retain(|v| !v.starts_with(prefix));
                        if direct(s, id)
                            && enclosing(s, s.scoping().symbol_declaration(target)) == enclosing(s, id)
                            && a.operator.is_assign()
                            && let Some(v) = literal(s, &a.right)
                        {
                            if prefix == '#' {
                                names.insert(format!("#{v}"));
                            } else {
                                names.extend(v.split_ascii_whitespace().map(|name| format!(".{name}")));
                            }
                        }
                    }
                    "innerHTML" | "textContent" | "innerText" => self.clear(target),
                    _ => {}
                }
            }
            AstKind::CallExpression(call) => {
                let Some((obj, name)) = method(call) else { return };
                if let Some(el) = property(obj, "classList").and_then(|e| stable(s, e))
                    && let Some(names) = self.nodes.get_mut(&el)
                    && matches!(name, "remove" | "toggle" | "replace")
                {
                    names.retain(|v| !v.starts_with('.'));
                }
                let Some(target) = stable(s, obj) else { return };
                match name {
                    "setAttribute" | "removeAttribute" => {
                        if let Some(names) = self.nodes.get_mut(&target) {
                            names.retain(|v| !v.starts_with(['.', '#']));
                        }
                    }
                    "append" | "appendChild" | "prepend" if direct(s, id) => {
                        for child in call.arguments.iter().filter_map(Argument::as_expression).filter_map(|e| stable(s, e)) {
                            if enclosing(s, s.scoping().symbol_declaration(target)) == enclosing(s, id)
                                && enclosing(s, s.scoping().symbol_declaration(child)) == enclosing(s, id)
                            {
                                self.append(target, child);
                            }
                        }
                    }
                    "replaceChildren" | "removeChild" => self.clear(target),
                    "remove" | "replaceWith" => {
                        self.parents.remove(&target);
                    }
                    _ => {}
                }
            }
            AstKind::ReturnStatement(r) => {
                let Some(returned) = r.argument.as_ref().and_then(|e| stable(s, e)) else { return };
                if !self.nodes.contains_key(&returned) {
                    return;
                }
                let body = s.nodes().parent_id(id);
                let AstKind::Function(f) = s.nodes().parent_kind(body) else { return };
                if !f.r#async
                    && f.body
                        .as_ref()
                        .is_some_and(|b| matches!(b.statements.last(),Some(Statement::ReturnStatement(ret)) if ret.span == r.span))
                    && let Some(symbol) = f.id.as_ref().and_then(|name| name.symbol_id.get())
                    && !s
                        .nodes()
                        .iter()
                        .any(|n| matches!(n.kind(),AstKind::ReturnStatement(_) if n.id()!=id && enclosing(s,n.id())==Some(body)))
                {
                    self.factories.insert(symbol, returned);
                }
            }
            _ => {}
        }
    }
}

/// The scope of a standalone append. An `if (!document.getElementById(...))`
/// can supply a mount only for the ID the factory assigns to that very root.
fn mount(s: &Semantic, mut id: NodeId, names: &Selectors) -> Option<NodeId> {
    if let AstKind::ArrowFunctionExpression(arrow) = s.nodes().parent_kind(id) {
        let outer = s.nodes().ancestor_ids(id).find(|&n| matches!(s.nodes().kind(n), AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(c) = s.nodes().kind(outer) else { return None };
        if !matches!(arg(c)?, Expression::ArrowFunctionExpression(a) if a.span == arrow.span) {
            return None;
        }
        let AstKind::Function(f) = s.nodes().kind(s.scoping().symbol_declaration(stable(s, &c.callee)?)) else { return None };
        let param = f.params.items.first()?.pattern.get_binding_identifier()?.symbol_id.get()?;
        let invokes = |stmt: &Statement| matches!(stmt,Statement::ExpressionStatement(e) if call(&e.expression).is_some_and(|c|stable(s,&c.callee)==Some(param)));
        if f.r#async
            || !f.body.as_ref()?.statements.iter().any(|stmt| {
                invokes(stmt)
                    || matches!(stmt, Statement::TryStatement(t) if t.handler.is_none() && t.block.body.first().is_some_and(invokes))
            })
        {
            return None;
        }
        id = outer;
    }
    if direct(s, id) {
        return enclosing(s, id);
    }
    let stmt = s.nodes().parent_id(id);
    let branch = s.nodes().parent_id(stmt);
    let AstKind::IfStatement(test) = s.nodes().kind(branch) else { return None };
    if !matches!(s.nodes().parent_kind(branch), AstKind::FunctionBody(_) | AstKind::Program(_))
        || !matches!(&test.consequent,Statement::ExpressionStatement(st) if call(&st.expression).is_some_and(|c|c.node_id.get()==id))
    {
        return None;
    }
    let Expression::UnaryExpression(neg) = test.test.get_inner_expression() else { return None };
    let probe = call(&neg.argument)?;
    let (obj, "getElementById") = method(probe)? else { return None };
    if neg.operator.as_str() != "!" || !document(s, obj) || !names.contains(&query(s, probe)?) {
        return None;
    }
    enclosing(s, id)
}

/// Keep a returned subtree separate from nodes still under construction.
/// Only the former has a complete shape at the instant of the append.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Root {
    Returned(SymbolId),
    Local(SymbolId),
}

impl Root {
    fn tree<'a>(&self, live: &'a Tree, finished: &'a Tree) -> (&'a Tree, SymbolId) {
        match *self {
            Self::Returned(id) => (finished, id),
            Self::Local(id) => (live, id),
        }
    }
}

fn selected(s: &Semantic, obj: &Expression) -> bool {
    let source = stable(s, obj).and_then(|id| init(s, id)).unwrap_or(obj);
    call(source).and_then(method).is_some_and(|(r, m)| document(s, r) && matches!(m, "querySelector" | "getElementById"))
}

pub(crate) fn present(program: &Program, facts: &FileFacts) -> Reads {
    if !facts
        .functions
        .iter()
        .flat_map(|f| &f.calls)
        .any(|call| matches!(call.name.as_str(), "querySelector" | "getElementById" | "querySelectorAll"))
    {
        return Reads::new();
    }
    let initial = rendered_document(program, facts);
    analyze(program, &facts.path, |s| {
        let mut finished = Tree::default();
        for n in s.nodes().iter() {
            finished.record(s, n.id());
        }
        let mut documents: HashMap<NodeId, Selectors> = HashMap::new();
        let mut mounted: HashMap<NodeId, HashSet<Root>> = HashMap::new();
        let mut aliases: HashMap<SymbolId, Root> = HashMap::new();
        let mut inherited: HashMap<NodeId, HashSet<Root>> = HashMap::new();
        let mut reads = Reads::new();
        let mut live = Tree::default();
        for n in s.nodes().iter() {
            let Some(scope) = enclosing(s, n.id()) else { continue };
            live.record(s, n.id());
            match n.kind() {
                AstKind::AssignmentExpression(a) => {
                    let AssignmentTarget::StaticMemberExpression(m) = &a.left else { continue };
                    if !matches!(m.property.name.as_str(), "innerHTML" | "textContent" | "innerText" | "outerHTML" | "id" | "className") {
                        continue;
                    }
                    if body(s, &m.object) || selected(s, &m.object) {
                        let replacement =
                            if body(s, &m.object) && m.property.name == "innerHTML" && a.operator.is_assign() && direct(s, n.id()) {
                                literal(s, &a.right).map(markup).unwrap_or_default()
                            } else {
                                Selectors::new()
                            };
                        documents.insert(scope, replacement);
                        mounted.remove(&scope);
                        inherited.remove(&scope);
                        if let Some(alias) = stable(s, &m.object) {
                            aliases.remove(&alias);
                        }
                    }
                }
                AstKind::CallExpression(c) => {
                    let Some((obj, name)) = method(c) else {
                        // A plain call can enter a subtree's consumer, or install
                        // one itself. An opaque call may replace the document.
                        documents.insert(scope, Selectors::new());
                        if direct(s, n.id()) {
                            let previous = mounted.remove(&scope).unwrap_or_default();
                            if let Some(target) = stable(s, &c.callee)
                                && let AstKind::Function(f) = s.nodes().kind(s.scoping().symbol_declaration(target))
                                && let Some(b) = &f.body
                                && !f.r#async
                            {
                                let callee = b.node_id.get();
                                let added = mounted.get(&callee).cloned().unwrap_or_default();
                                mounted.insert(scope, added);
                                inherited.entry(callee).or_default().extend(previous);
                            }
                        }
                        continue;
                    };
                    if matches!(name, "removeChild" | "replaceChildren" | "remove" | "replaceWith" | "setAttribute" | "removeAttribute") {
                        if body(s, obj) || document(s, obj) || selected(s, obj) {
                            documents.insert(scope, Selectors::new());
                            mounted.remove(&scope);
                            inherited.remove(&scope);
                            aliases.clear();
                        }
                        if let Some(target) = stable(s, obj) {
                            mounted.entry(scope).or_default().remove(&Root::Local(target));
                        }
                    }
                    if matches!(name, "appendChild" | "append" | "prepend") && body(s, obj) {
                        for arg in c.arguments.iter().filter_map(Argument::as_expression) {
                            let Some(id) = finished.materialized(s, arg) else { continue };
                            let root = if call(arg).is_some() { Root::Returned(id) } else { Root::Local(id) };
                            let (tree, id) = root.tree(&live, &finished);
                            if let Some(names) = tree.nodes.get(&id)
                                && let Some(owner) = mount(s, n.id(), names)
                            {
                                mounted.entry(owner).or_default().insert(root);
                            }
                        }
                    }
                    if name == "find" && projected_link(s, c).is_some() {
                        reads.insert((c.span.start, c.span.end));
                    }
                    let Some(selector) = query(s, c) else { continue };
                    if name == "querySelector"
                        && !selector.trim_start_matches(['#', '.']).bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
                    {
                        continue;
                    }
                    let found = if document(s, obj) {
                        let mut matching = mounted.get(&scope).into_iter().chain(inherited.get(&scope)).flatten().filter(|root| {
                            let (tree, id) = root.tree(&live, &finished);
                            tree.nodes.get(&id).is_some_and(|names| names.contains(&selector))
                        });
                        let root = matching.next();
                        let existing = documents.get(&scope).unwrap_or(&initial).contains(&selector);
                        if !existing
                            && let Some(&root) = root
                            && matching.next().is_none()
                            && let AstKind::VariableDeclarator(d) = s.nodes().parent_kind(n.id())
                            && let Some(alias) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get())
                        {
                            aliases.insert(alias, root);
                        }
                        // An incoming call shows which subtree can arrive. Other
                        // callers may still arrive without a mount.
                        existing || root.is_some_and(|id| mounted.get(&scope).is_some_and(|roots| roots.contains(id)))
                    } else {
                        stable(s, obj).is_some_and(|source| {
                            let root = aliases.get(&source).copied().unwrap_or(Root::Local(source));
                            let (tree, id) = root.tree(&live, &finished);
                            tree.descendant(id, &selector)
                        })
                    };
                    if found {
                        reads.insert((c.span.start, c.span.end));
                    }
                }
                _ => {}
            }
        }
        reads
    })
}

fn call<'a>(e: &'a Expression<'a>) -> Option<&'a CallExpression<'a>> {
    match e.get_inner_expression() {
        Expression::CallExpression(c) => Some(c),
        _ => None,
    }
}

fn property<'a>(e: &'a Expression<'a>, name: &str) -> Option<&'a Expression<'a>> {
    let Expression::StaticMemberExpression(m) = e.get_inner_expression() else { return None };
    (m.property.name == name).then_some(&m.object)
}

fn projection<'a>(s: &Semantic<'a>, e: &'a Expression<'a>) -> Option<(SymbolId, &'a Expression<'a>)> {
    let e = if let Some(id) = stable(s, e) { init(s, id)? } else { e };
    let Expression::ArrowFunctionExpression(f) = e.get_inner_expression() else { return None };
    Some((f.params.items.first()?.pattern.get_binding_identifier()?.symbol_id.get()?, f.body.as_expression()?))
}

fn imported(s: &Semantic, binding: SymbolId, module: &str, name: &str) -> bool {
    let decl = s.scoping().symbol_declaration(binding);
    matches!(s.nodes().kind(decl),AstKind::ImportSpecifier(i) if i.imported.name()==name)
        && s.nodes().ancestor_ids(decl).any(|a| matches!(s.nodes().kind(a),AstKind::ImportDeclaration(d) if d.source.value==module))
}

/// Resolve both ESM and an explicit createRequire/resolve pair. A constructor
/// named JSDOM alone says nothing about which document it builds.
fn jsdom(s: &Semantic, callee: &Expression) -> Option<()> {
    use oxc_ast::ast::BindingPattern;
    let id = stable(s, callee)?;
    if imported(s, id, "jsdom", "JSDOM") {
        return Some(());
    }
    let AstKind::VariableDeclarator(d) = s.nodes().kind(s.scoping().symbol_declaration(id)) else { return None };
    let BindingPattern::ObjectPattern(p) = &d.id else { return None };
    if !p.properties.iter().any(|prop| {
        prop.key.static_name().is_some_and(|k| k == "JSDOM")
            && prop.value.get_binding_identifier().and_then(|b| b.symbol_id.get()) == Some(id)
    }) {
        return None;
    }
    let load = call(d.init.as_ref()?)?;
    let loader = stable(s, &load.callee)?;
    let creator = call(init(s, loader)?)?;
    if !imported(s, stable(s, &creator.callee)?, "node:module", "createRequire") {
        return None;
    }
    let resolve = call(arg(load)?)?;
    let (obj, "resolve") = method(resolve)? else { return None };
    (stable(s, obj)? == loader && literal(s, arg(resolve)?)? == "jsdom").then_some(())
}

/// A link rendered from the very list being searched carries the key of a real
/// row. Verify the document, container, item binding and end of the attribute.
fn projected_link(s: &Semantic, find: &CallExpression) -> Option<()> {
    let list = stable(s, method(find)?.0)?;
    let (param, test) = projection(s, arg(find)?)?;
    let predicate = call(test)?;
    let (attr, "endsWith") = method(predicate)? else { return None };
    let Expression::StaticMemberExpression(key) = arg(predicate)? else { return None };
    if symbol(s, &key.object)? != param {
        return None;
    }
    let get = call(attr)?;
    let (row, "getAttribute") = method(get)? else { return None };
    if literal(s, arg(get)?)? != "href" {
        return None;
    }
    let item = stable(s, row)?;
    let decl = s.scoping().symbol_declaration(item);
    let loop_node = s.nodes().ancestor_ids(decl).find_map(|id| match s.nodes().kind(id) {
        AstKind::ForOfStatement(f) => Some(f),
        _ => None,
    })?;
    let rows = call(&loop_node.right)?;
    let (doc, "querySelectorAll") = method(rows)? else { return None };
    let container = literal(s, arg(rows)?)?.strip_prefix('#')?.strip_suffix(" a")?;
    if container.is_empty() || !container.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_')) {
        return None;
    }
    let document = stable(s, doc)?;
    let window = property(init(s, document)?, "document")?;
    let instance = property(init(s, stable(s, window)?)?, "window")?;
    let Expression::NewExpression(dom) = init(s, stable(s, instance)?)? else { return None };
    jsdom(s, &dom.callee)?;
    let Expression::TemplateLiteral(template) = dom.arguments.first()?.as_expression()? else { return None };
    let mut matched = None;
    if template.quasis.iter().map(|q| q.value.raw.matches(&format!("id=\"{container}\"")).count()).sum::<usize>() != 1 {
        return None;
    }
    for (i, e) in template.expressions.iter().enumerate() {
        let Some((_, before)) = template.quasis[i].value.raw.as_str().trim_end().rsplit_once('<') else { continue };
        if !markup(&format!("<{before}")).contains(&format!("#{container}")) || !before.ends_with('>') {
            continue;
        }
        let tag = before.split_ascii_whitespace().next()?;
        if !template.quasis[i + 1].value.raw.trim_start().starts_with(&format!("</{tag}>")) {
            return None;
        }
        if matched.replace(e).is_some() {
            return None;
        }
    }
    let join = call(matched?)?;
    let (mapped, "join") = method(join)? else { return None };
    if !literal(s, arg(join)?)?.is_empty() {
        return None;
    }
    let map = call(mapped)?;
    let (mut source, "map") = method(map)? else { return None };
    if let Some((items, "slice")) = call(source).and_then(method) {
        source = items;
    }
    if stable(s, source)? != list {
        return None;
    }
    let (param, markup) = projection(s, arg(map)?)?;
    let Expression::TemplateLiteral(row) = markup else { return None };
    let first = row.quasis.first()?.value.raw.trim_start();
    if !first.starts_with("<a ")
        || first.contains('>')
        || first.split_once(" href=\"")?.1.contains('"')
        || !row.quasis.get(1)?.value.raw.starts_with('"')
        || row.quasis.iter().skip(1).any(|q| q.value.raw.contains("<a "))
    {
        return None;
    }
    if symbol(s, property(row.expressions.first()?, key.property.name.as_str())?)? != param {
        return None;
    }
    let content = |e: &Expression| {
        let e = stable(s, e).and_then(|id| init(s, id)).unwrap_or(e);
        if matches!(e,Expression::StaticMemberExpression(m) if symbol(s,&m.object)==Some(document) && matches!(m.property.name.as_str(),"body"|"documentElement"))
        {
            return true;
        }
        call(e).is_some_and(|c| {
            method(c).is_some_and(|(o, _)| symbol(s, o) == Some(document)) && query(s, c).is_none_or(|q| q.contains(container))
        })
    };
    let invalidates = |target: &AssignmentTarget| match target {
        AssignmentTarget::StaticMemberExpression(m) => {
            let obj = &m.object;
            symbol(s, obj) == Some(item)
                || symbol(s, obj) == Some(list)
                || content(obj)
                || matches!(obj,Expression::ComputedMemberExpression(e) if symbol(s,&e.object)==Some(list))
        }
        AssignmentTarget::ComputedMemberExpression(m) => symbol(s, &m.object) == Some(list) || symbol(s, &m.object) == Some(item),
        _ => false,
    };
    for n in s.nodes().iter() {
        match n.kind() {
            AstKind::CallExpression(c) if c.span.start > dom.span.end && c.span.end < find.span.start => {
                if let Some((obj, name)) = method(c)
                    && (content(obj) && matches!(name, "append" | "appendChild" | "replaceChildren" | "insertAdjacentHTML")
                        || symbol(s, obj) == Some(list) && !matches!(name, "slice" | "map")
                        || symbol(s, obj) == Some(item) && matches!(name, "setAttribute" | "removeAttribute"))
                {
                    return None;
                }
            }
            AstKind::AssignmentExpression(a) if a.span.start > dom.span.end && a.span.end < find.span.start && invalidates(&a.left) => {
                return None;
            }
            _ => {}
        }
    }
    Some(())
}
