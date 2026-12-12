//! Facts about each function and type of one file: what a function calls, writes and asserts,
//! whether it only forwards, and what a class implements. Calls into other files stay names of
//! imports here; the program links them.

use super::args;
use super::elements;
use super::extract::ImportBindings;
use super::fingerprint;
use super::local::{self, Cx, cognitive_complexity};
use crate::model::{
    AssertCall, BodyShape, Call, Callee, Field, FileKind, Function, Member, MemberRead, Owner, Param, TypeDecl, TypeKind, TypeRef,
    TypeShape, Write,
};
use crate::rules::lexicon;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentExpression, AssignmentTarget, BindingPattern, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression,
    FormalParameters, IdentifierReference, MethodDefinitionKind, ModuleExportName, SimpleAssignmentTarget, Statement, TSAccessibility,
    TSSignature, TSType, TSTypeAnnotation, TSTypeName,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};
use std::collections::BTreeMap;

/// The function each node belongs to, nested functions aside, by node index.
pub(super) struct Owners {
    function_of: Vec<Option<usize>>,
    /// Each function's node, in the order of the file's `functions`.
    pub(super) nodes: Vec<NodeId>,
}

impl Owners {
    pub(super) fn new(cx: &Cx) -> Owners {
        let semantic_nodes = cx.semantic.nodes();
        let mut function_of: Vec<Option<usize>> = vec![None; semantic_nodes.len()];
        let mut nodes = Vec::new();
        let mut index_of: BTreeMap<usize, usize> = BTreeMap::new();
        for node in cx.nodes() {
            let id = node.id();
            if id.index() == 0 {
                continue;
            }
            let parent = semantic_nodes.parent_id(id).index();
            function_of[id.index()] = index_of.get(&parent).copied().or(function_of[parent]);
            if has_body(&node.kind()) {
                index_of.insert(id.index(), nodes.len());
                nodes.push(id);
            }
        }
        Owners { function_of, nodes }
    }

    pub(super) fn of(&self, node: NodeId) -> Option<usize> {
        self.function_of[node.index()]
    }
}

fn has_body(kind: &AstKind) -> bool {
    match kind {
        AstKind::Function(f) => f.body.is_some(),
        AstKind::ArrowFunctionExpression(_) => true,
        _ => false,
    }
}

pub fn functions(cx: &Cx, bindings: &ImportBindings) -> Vec<Function> {
    let owners = Owners::new(cx);
    let exported = exported_symbols(cx);
    let by_symbol: BTreeMap<SymbolId, usize> = owners.nodes.iter().enumerate().filter_map(|(i, n)| Some((binding(cx, *n)?, i))).collect();
    let resolve = Resolve { cx, owners: &owners, by_symbol: &by_symbol, bindings };
    let mut functions: Vec<Function> = owners.nodes.iter().map(|n| function(cx, *n, &owners, &exported)).collect();
    // Per function, what a lazy cache checks before filling itself: the tests of `if (…) return`,
    // the targets of `??=` and `||=`, and the objects of `.get(…)` and `.has(…)` lookups so far.
    let mut guards: Vec<Vec<&str>> = vec![Vec::new(); functions.len()];
    let parents: Vec<Option<usize>> = functions.iter().map(|f| f.parent).collect();
    for node in cx.nodes() {
        let Some(owner) = owners.of(node.id()) else { continue };
        let guarded = |target: &str| {
            let mut checked = std::iter::successors(Some(owner), |f| parents[*f]).flat_map(|f| &guards[f]);
            checked.any(|g| g.contains(target)) || memo_guarded(cx, node.id(), target)
        };
        let function = &mut functions[owner];
        match node.kind() {
            AstKind::IfStatement(s) if returns(&s.consequent) => guards[owner].push(source(cx, s.test.span())),
            AstKind::CallExpression(call) => {
                let Some(name) = local::callee_name(&call.callee) else { continue };
                let object = call.callee.get_inner_expression().as_member_expression().map(|m| source(cx, m.object().span()));
                let (receiver, memo_guarded) = match object {
                    None => (Owner::NoReceiver, false),
                    Some(object) => (resolve.owner_of(&call.callee, owner), guarded(object)),
                };
                if let Some(object) = object.filter(|_| matches!(name, "get" | "has")) {
                    guards[owner].push(object);
                }
                let span = cx.span(call.span.start, call.span.end);
                let root = local::root_name(&call.callee).map(String::from);
                if lexicon::asserts(name, root.as_deref()) && !is_chain_head(cx, node.id()) {
                    let callee = source(cx, call.callee.span()).to_string();
                    function.asserts_calls.push(AssertCall { callee, content: fingerprint::content(cx.semantic, node.id()), span });
                }
                if is_invariant(&call.callee) {
                    let callee = source(cx, call.callee.span()).to_string();
                    function.invariants.push(AssertCall { callee, content: fingerprint::content(cx.semantic, node.id()), span });
                }
                if matches!(name, "warn" | "error") && root.as_deref() == Some("console") {
                    function.warnings += 1;
                }
                let callee = resolve.callee(&call.callee);
                let args = call.arguments.iter().map(argument_name).collect();
                let step = is_step(cx, node.id());
                function.calls.push(Call {
                    callee,
                    name: name.to_string(),
                    root,
                    args,
                    receiver,
                    memo_guarded,
                    step,
                    span,
                    shapes: args::shapes(cx, call),
                    spreads: args::spreads(call),
                    discarded: args::discarded(cx, node.id()),
                });
            }
            AstKind::ThrowStatement(_) => function.throws += 1,
            AstKind::ReturnStatement(r) if r.argument.as_ref().is_none_or(is_nothing) => function.empty_returns += 1,
            AstKind::AssignmentExpression(e) => {
                let target = match &e.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => Some(reassigned(resolve.identifier_owner(id, owner))),
                    target => target.as_member_expression().map(|m| resolve.owner_of(m.object(), owner)),
                };
                let lazy = e.operator.is_logical() || fills_itself(cx, e) || guarded(written_object(cx, &e.left));
                if e.operator.is_logical() {
                    guards[owner].push(source(cx, e.left.span()));
                }
                push_write(cx, function, target, e.left.span(), lazy);
            }
            AstKind::UpdateExpression(e) => {
                let target = match &e.argument {
                    SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => Some(reassigned(resolve.identifier_owner(id, owner))),
                    target => target.as_member_expression().map(|m| resolve.owner_of(m.object(), owner)),
                };
                push_write(cx, function, target, e.argument.span(), false);
            }
            AstKind::UnaryExpression(e) if e.operator == UnaryOperator::Delete => {
                if let Some(m) = e.argument.get_inner_expression().as_member_expression() {
                    let target = Some(resolve.owner_of(m.object(), owner));
                    push_write(cx, function, target, e.argument.span(), false);
                }
            }
            AstKind::CatchClause(clause) => {
                let mut enclosing = cx.ancestors(node.id()).take_while(|(id, _)| *id != owners.nodes[owner]);
                let in_loop = enclosing.any(|(_, k)| {
                    matches!(
                        k,
                        AstKind::ForStatement(_)
                            | AstKind::ForInStatement(_)
                            | AstKind::ForOfStatement(_)
                            | AstKind::WhileStatement(_)
                            | AstKind::DoWhileStatement(_)
                    )
                });
                function.retry_loop |= in_loop && !clause.body.body.is_empty();
            }
            _ => {}
        }
    }
    for (index, node) in owners.nodes.iter().enumerate() {
        functions[index].body = body_shape(cx, *node, &functions[index].params, &resolve);
        forwarded(cx, *node, &mut functions[index]);
    }
    functions
}

/// Marks each parameter whose only use is an argument of one of the function's own calls.
fn forwarded(cx: &Cx, node: NodeId, function: &mut Function) {
    let params = match cx.semantic.nodes().kind(node) {
        AstKind::Function(f) => &f.params,
        AstKind::ArrowFunctionExpression(f) => &f.params,
        _ => return,
    };
    let scoping = cx.semantic.scoping();
    for (param, facts) in params.items.iter().zip(&mut function.params) {
        let Some(symbol) = param.pattern.get_binding_identifier().and_then(|id| id.symbol_id.get()) else { continue };
        let uses: Vec<_> = scoping.get_resolved_references(symbol).filter(|r| !r.is_type()).collect();
        let [only] = uses.as_slice() else { continue };
        let at = cx.semantic.nodes().kind(only.node_id()).span();
        let AstKind::CallExpression(call) = cx.parent(only.node_id()).1 else { continue };
        let Some(arg) = call.arguments.iter().position(|a| a.span() == at) else { continue };
        let span = cx.span(call.span.start, call.span.end);
        facts.forwarded = function.calls.iter().position(|c| c.span == span).map(|c| (c, arg));
    }
}

fn push_write(cx: &Cx, function: &mut Function, target: Option<Owner>, span: Span, memo_guarded: bool) {
    let Some(target) = target.filter(|t| !matches!(t, Owner::Local | Owner::NoReceiver)) else { return };
    let text = source(cx, span).to_string();
    function.writes.push(Write { target, text, memo_guarded, span: cx.span(span.start, span.end) });
}

/// A type's text without whitespace, for comparing.
fn squashed(cx: &Cx, span: Span) -> String {
    source(cx, span).chars().filter(|c| !c.is_whitespace()).collect()
}

fn source<'a>(cx: &Cx<'_, 'a>, span: Span) -> &'a str {
    &cx.text()[span.start as usize..span.end as usize]
}

/// A write or call on `target` inside a check of it: `if (!target) …`, `target ?? …`, `target || …`.
fn memo_guarded(cx: &Cx, node: NodeId, target: &str) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    cx.ancestors(node).take_while(|(_, k)| !local::is_function(k)).any(|(_, kind)| match kind {
        AstKind::IfStatement(s) => s.consequent.span().contains_inclusive(span) && source(cx, s.test.span()).contains(target),
        AstKind::LogicalExpression(e) => e.right.span().contains_inclusive(span) && source(cx, e.left.span()) == target,
        _ => false,
    })
}

/// The object a write changes: `this.cache` in `this.cache[key] = v`, `x` in `x = v`.
fn written_object<'a>(cx: &Cx<'_, 'a>, target: &AssignmentTarget) -> &'a str {
    match target.as_member_expression() {
        Some(m) => source(cx, m.object().span()),
        None => source(cx, target.span()),
    }
}

/// `x = x || v`, `x = x ?? v`: a lazy cache filling itself.
fn fills_itself(cx: &Cx, e: &AssignmentExpression) -> bool {
    match e.right.get_inner_expression() {
        Expression::LogicalExpression(l) => l.operator != LogicalOperator::And && source(cx, l.left.span()) == source(cx, e.left.span()),
        _ => false,
    }
}

/// The name an argument goes by: `width` for `width` or `box.width`.
fn argument_name(argument: &Argument) -> Option<String> {
    match argument.as_expression()?.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    }
}

/// `null`, `undefined` or `void 0`: a return of nothing.
fn is_nothing(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void,
        _ => false,
    }
}

/// `assert(…)`, `assertUsage(…)`, `invariant(…)`, `assert.ok(…)`: a production check of what must hold.
fn is_invariant(callee: &Expression) -> bool {
    let asserting = |name: &str| {
        name == "invariant" || name.strip_prefix("assert").is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_uppercase))
    };
    match callee.get_inner_expression() {
        Expression::Identifier(id) => asserting(&id.name),
        Expression::StaticMemberExpression(m) => matches!(m.object.get_inner_expression(), Expression::Identifier(o) if o.name == "assert"),
        _ => false,
    }
}

/// Reassigning a parameter changes nothing the caller sees.
fn reassigned(owner: Owner) -> Owner {
    if owner == Owner::Param { Owner::Local } else { owner }
}

fn returns(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => matches!(b.body.last(), Some(Statement::ReturnStatement(_))),
        _ => false,
    }
}

/// `expect(x)` in `expect(x).toBe(y)`: the head of an assertion chain, which the matcher counts for.
fn is_step(cx: &Cx, call: NodeId) -> bool {
    let mut node = call;
    loop {
        let (parent, kind) = cx.parent(node);
        match kind {
            AstKind::AwaitExpression(_)
            | AstKind::ParenthesizedExpression(_)
            | AstKind::ChainExpression(_)
            | AstKind::TSAsExpression(_)
            | AstKind::TSNonNullExpression(_) => node = parent,
            AstKind::ExpressionStatement(_) | AstKind::ReturnStatement(_) => return true,
            AstKind::VariableDeclarator(d) => {
                return d.init.as_ref().is_some_and(|init| init.span() == cx.semantic.nodes().kind(node).span());
            }
            _ => return false,
        }
    }
}

fn is_chain_head(cx: &Cx, call: NodeId) -> bool {
    matches!(cx.parent(call).1, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_))
}

fn function(cx: &Cx, node: NodeId, owners: &Owners, exported: &BTreeMap<SymbolId, Vec<String>>) -> Function {
    let kind = cx.semantic.nodes().kind(node);
    let span = kind.span();
    let scoping = cx.semantic.scoping();
    let symbol = binding(cx, node);
    let mut exported_as = symbol.and_then(|s| exported.get(&s)).cloned().unwrap_or_default();
    if matches!(cx.parent(node).1, AstKind::ExportDefaultDeclaration(_)) {
        exported_as.push("default".to_string());
    }
    let used_as_value = match symbol {
        Some(symbol) => scoping.get_resolved_references(symbol).any(|r| {
            let reference = cx.semantic.nodes().kind(r.node_id()).span();
            match cx.parent(r.node_id()).1 {
                AstKind::CallExpression(call) => call.callee.get_inner_expression().span() != reference,
                AstKind::ExportSpecifier(_) => false,
                _ => true,
            }
        }),
        None => true,
    };
    let (params, statements, is_async, returns) = match kind {
        AstKind::Function(f) => (&f.params, f.body.as_ref().map_or(0, |b| b.statements.len()), f.r#async, f.return_type.as_deref()),
        AstKind::ArrowFunctionExpression(f) => {
            (&f.params, f.body.as_expression().map_or_else(|| arrow_statements(&f.body), |_| 1), f.r#async, f.return_type.as_deref())
        }
        _ => unreachable!("only function-like nodes are functions"),
    };
    let class = match cx.parent(node).1 {
        AstKind::MethodDefinition(_) | AstKind::PropertyDefinition(_) => cx.ancestors(node).find_map(|(_, k)| match k {
            AstKind::Class(c) => Some(c.id.as_ref().map_or_else(String::new, |id| id.name.to_string())),
            _ => None,
        }),
        _ => None,
    };
    let test = match cx.parent(node).1 {
        AstKind::CallExpression(call) if local::is_test_call(call) && call.callee.span() != span => {
            Some(call.arguments.first().map_or("", |a| source(cx, a.span())).to_string())
        }
        _ => None,
    };
    Function {
        name: cx.function_name(node).map(String::from),
        anchor: fingerprint::anchor(cx.semantic, node),
        span: cx.span(span.start, span.end),
        content: fingerprint::content(cx.semantic, node),
        class,
        parent: owners.of(node),
        inline: matches!(cx.parent(node).1, AstKind::CallExpression(_) | AstKind::NewExpression(_)),
        top_level: symbol.is_some_and(|s| scoping.symbol_scope_id(s) == scoping.root_scope_id()),
        exported_as,
        used_as_value,
        test,
        statements: statements as u32,
        cognitive: cognitive_complexity::score(cx, node),
        is_async,
        returns: returns.map(|t| squashed(cx, t.type_annotation.span())),
        params: parameters(cx, params),
        body: BodyShape::Other,
        calls: Vec::new(),
        writes: Vec::new(),
        asserts_calls: Vec::new(),
        retry_loop: false,
        throws: 0,
        warnings: 0,
        empty_returns: 0,
        invariants: Vec::new(),
        elements: if cx.kind == FileKind::Source { elements::elements(cx, node) } else { Vec::new() },
    }
}

fn arrow_statements(body: &oxc_ast::ast::ArrowFunctionBody) -> usize {
    match body {
        oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => b.statements.len(),
        _ => 1,
    }
}

fn parameters(cx: &Cx, params: &FormalParameters) -> Vec<Param> {
    let hash = |span: Span| xxhash_rust::xxh3::xxh3_64(source(cx, span).as_bytes());
    let mut out: Vec<Param> = params
        .items
        .iter()
        .map(|p| Param {
            name: p.pattern.get_binding_identifier().map(|id| id.name.to_string()),
            annotation: p.type_annotation.as_ref().map(|t| hash(t.type_annotation.span())),
            type_text: p.type_annotation.as_ref().map(|t| squashed(cx, t.type_annotation.span())),
            optional: p.optional || p.initializer.is_some(),
            default: p.initializer.as_ref().filter(|e| e.is_literal()).map(|e| source(cx, e.span()).to_string()),
            rest: false,
            forwarded: None,
            members: args::members(cx, &p.pattern),
            open: args::open(&p.pattern),
        })
        .collect();
    if let Some(rest) = &params.rest {
        let name = rest.rest.argument.get_binding_identifier().map(|id| id.name.to_string());
        let annotation = rest.type_annotation.as_ref().map(|t| hash(t.type_annotation.span()));
        let type_text = rest.type_annotation.as_ref().map(|t| squashed(cx, t.type_annotation.span()));
        let members = Vec::new();
        out.push(Param { name, annotation, type_text, optional: true, default: None, rest: true, forwarded: None, members, open: false });
    }
    out
}

/// The symbol a function is bound to: its own name, or the `const` holding it.
fn binding(cx: &Cx, node: NodeId) -> Option<SymbolId> {
    if let AstKind::Function(f) = cx.semantic.nodes().kind(node)
        && let Some(id) = &f.id
        && f.is_declaration()
    {
        return id.symbol_id.get();
    }
    match cx.parent(node).1 {
        AstKind::VariableDeclarator(d) => d.id.get_binding_identifier()?.symbol_id.get(),
        _ => None,
    }
}

/// Symbols the file exports, with the names they go by outside.
pub fn exported_symbols(cx: &Cx) -> BTreeMap<SymbolId, Vec<String>> {
    let mut out: BTreeMap<SymbolId, Vec<String>> = BTreeMap::new();
    let mut add = |symbol: Option<SymbolId>, name: &str| {
        if let Some(symbol) = symbol {
            out.entry(symbol).or_default().push(name.to_string());
        }
    };
    for statement in &cx.semantic.nodes().program().body {
        match statement {
            Statement::ExportDeclaration(d) => match &d.declaration {
                Declaration::VariableDeclaration(v) => {
                    for id in v.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()) {
                        add(id.symbol_id.get(), &id.name);
                    }
                }
                Declaration::FunctionDeclaration(f) => f.id.iter().for_each(|id| add(id.symbol_id.get(), &id.name)),
                Declaration::ClassDeclaration(c) => c.id.iter().for_each(|id| add(id.symbol_id.get(), &id.name)),
                Declaration::TSInterfaceDeclaration(i) => add(i.id.symbol_id.get(), &i.id.name),
                Declaration::TSTypeAliasDeclaration(t) => add(t.id.symbol_id.get(), &t.id.name),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(d) => match &d.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => f.id.iter().for_each(|id| add(id.symbol_id.get(), "default")),
                ExportDefaultDeclarationKind::ClassDeclaration(c) => c.id.iter().for_each(|id| add(id.symbol_id.get(), "default")),
                kind => {
                    if let Some(Expression::Identifier(id)) = kind.as_expression().map(|e| e.get_inner_expression()) {
                        add(symbol(cx, id), "default");
                    }
                }
            },
            Statement::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    if let ModuleExportName::IdentifierReference(local) = &s.local {
                        add(symbol(cx, local), &s.exported.name());
                    }
                }
            }
            _ => {}
        }
    }
    out
}

struct Resolve<'r, 's, 'a> {
    cx: &'r Cx<'s, 'a>,
    owners: &'r Owners,
    by_symbol: &'r BTreeMap<SymbolId, usize>,
    bindings: &'r ImportBindings,
}

impl Resolve<'_, '_, '_> {
    fn symbol(&self, id: &IdentifierReference) -> Option<SymbolId> {
        symbol(self.cx, id)
    }

    /// A call's static target: a function of this file, an imported name, or `this.method`.
    fn callee(&self, callee: &Expression) -> Callee {
        match callee.get_inner_expression() {
            Expression::Identifier(id) => {
                let Some(symbol) = self.symbol(id) else { return Callee::Unknown };
                if let Some(index) = self.by_symbol.get(&symbol) {
                    return Callee::Local(*index);
                }
                match self.bindings.get(&symbol) {
                    Some((import, name)) if name != "*" => Callee::Import { import: *import, name: name.clone() },
                    _ => Callee::Unknown,
                }
            }
            Expression::StaticMemberExpression(m) => match m.object.get_inner_expression() {
                Expression::ThisExpression(_) => Callee::This(m.property.name.to_string()),
                Expression::Identifier(id) => match self.symbol(id).and_then(|s| self.bindings.get(&s)) {
                    Some((import, name)) if name == "*" => Callee::Import { import: *import, name: m.property.name.to_string() },
                    _ => self
                        .symbol(id)
                        .and_then(|s| constructed(self.cx, self.bindings, s))
                        .map_or(Callee::Unknown, |class| Callee::Method { class, name: m.property.name.to_string() }),
                },
                Expression::NewExpression(new) => match new.callee.get_inner_expression() {
                    Expression::Identifier(class) => Callee::Method { class: self.type_ref(class), name: m.property.name.to_string() },
                    _ => Callee::Unknown,
                },
                _ => Callee::Unknown,
            },
            _ => Callee::Unknown,
        }
    }

    fn type_ref(&self, id: &IdentifierReference) -> TypeRef {
        type_ref(self.cx, self.bindings, id)
    }

    /// Who owns the object at the root of a member chain, seen from function `owner`.
    fn owner_of(&self, object: &Expression, owner: usize) -> Owner {
        let mut current = object.get_inner_expression();
        loop {
            current = match current {
                Expression::ThisExpression(_) => return Owner::This,
                Expression::Identifier(id) => return self.identifier_owner(id, owner),
                Expression::StaticMemberExpression(m) => m.object.get_inner_expression(),
                Expression::ComputedMemberExpression(m) => m.object.get_inner_expression(),
                Expression::ChainExpression(c) => match c.expression.as_member_expression() {
                    Some(m) => m.object().get_inner_expression(),
                    None => return Owner::Local,
                },
                _ => return Owner::Local,
            }
        }
    }

    fn identifier_owner(&self, id: &IdentifierReference, owner: usize) -> Owner {
        let Some(symbol) = self.symbol(id) else { return Owner::Global };
        let scoping = self.cx.semantic.scoping();
        if scoping.symbol_scope_id(symbol) == scoping.root_scope_id() {
            return Owner::Module;
        }
        let declaration = scoping.symbol_declaration(symbol);
        match self.owners.of(declaration) {
            Some(f) if f == owner => {
                let is_param = self
                    .cx
                    .ancestors(declaration)
                    .take_while(|(id, _)| *id != self.owners.nodes[owner])
                    .any(|(_, k)| matches!(k, AstKind::FormalParameters(_)))
                    || matches!(self.cx.semantic.nodes().kind(declaration), AstKind::FormalParameter(_) | AstKind::FormalParameters(_));
                if is_param { Owner::Param } else { Owner::Local }
            }
            Some(f) => Owner::Captured(f),
            None => Owner::Module,
        }
    }
}

/// `return f(a, b)`, `return await f(a, b)` or `(a, b) => f(a, b)` as the whole body; `{ f(a, b) }`
/// drops the result, so it does not forward.
fn body_shape(cx: &Cx, node: NodeId, params: &[Param], resolve: &Resolve) -> BodyShape {
    let expression = match cx.semantic.nodes().kind(node) {
        AstKind::Function(f) => match f.body.as_ref().map(|b| b.statements.as_slice()) {
            Some([Statement::ReturnStatement(r)]) => r.argument.as_ref(),
            _ => None,
        },
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(b) => match b.statements.as_slice() {
                [Statement::ReturnStatement(r)] => r.argument.as_ref(),
                _ => None,
            },
            body => body.as_expression(),
        },
        _ => None,
    };
    let mut expression = expression.map(|e| e.get_inner_expression());
    if let Some(Expression::AwaitExpression(a)) = expression {
        expression = Some(a.argument.get_inner_expression());
    }
    let Some(Expression::CallExpression(call)) = expression else { return BodyShape::Other };
    let args_verbatim = call.arguments.len() == params.len() && call.arguments.iter().zip(params).all(|(argument, param)| {
        let (expression, spread) = match argument {
            Argument::SpreadElement(s) => (&s.argument, true),
            argument => match argument.as_expression() {
                Some(e) => (e, false),
                None => return false,
            },
        };
        spread == param.rest
            && matches!(expression.get_inner_expression(), Expression::Identifier(id) if Some(id.name.as_str()) == param.name.as_deref())
    });
    BodyShape::Forward { callee: resolve.callee(&call.callee), args_verbatim }
}

const MIN_SHAPE_MEMBERS: usize = 4;

/// Interfaces and type literals of four or more members, each by its sorted members' text.
pub fn shapes(cx: &Cx) -> Vec<TypeShape> {
    if cx.kind != FileKind::Source {
        return Vec::new();
    }
    let mut out = Vec::new();
    for node in cx.nodes() {
        let (name, members, span) = match node.kind() {
            AstKind::TSInterfaceDeclaration(d) => (Some(d.id.name.to_string()), &d.body.body, d.span),
            AstKind::TSTypeLiteral(literal) => match cx.parent(node.id()).1 {
                AstKind::TSTypeAliasDeclaration(alias) => (Some(alias.id.name.to_string()), &literal.members, alias.span),
                _ => (None, &literal.members, literal.span),
            },
            _ => continue,
        };
        if members.len() < MIN_SHAPE_MEMBERS {
            continue;
        }
        let mut texts: Vec<String> = members
            .iter()
            .map(|m| {
                source(cx, m.span()).chars().filter(|c| !c.is_whitespace()).collect::<String>().trim_end_matches([';', ',']).to_string()
            })
            .collect();
        texts.sort();
        out.push(TypeShape {
            name,
            span: cx.span(span.start, span.end),
            anchor: fingerprint::anchor(cx.semantic, node.id()),
            hash: xxhash_rust::xxh3::xxh3_64(texts.join("\n").as_bytes()),
            members: members.len() as u32,
        });
    }
    out
}

/// A reference to a class or type by name, with the import it comes through.
fn type_ref(cx: &Cx, bindings: &ImportBindings, id: &IdentifierReference) -> TypeRef {
    let import = symbol(cx, id).and_then(|s| bindings.get(&s)).filter(|(_, n)| n != "*").cloned();
    TypeRef { name: id.name.to_string(), import }
}

/// The binding a name reads; `None` for a global.
fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
}

pub fn types(cx: &Cx, bindings: &ImportBindings) -> Vec<TypeDecl> {
    let exported = exported_symbols(cx);
    let expression_reference = |e: &Expression| -> Option<TypeRef> {
        match e.get_inner_expression() {
            Expression::Identifier(id) => Some(type_ref(cx, bindings, id)),
            _ => None,
        }
    };
    let mut out = Vec::new();
    for node in cx.nodes() {
        let mut members = Vec::new();
        let mut fields = Vec::new();
        let (id, kind, implements, extends, private_members) = match node.kind() {
            AstKind::TSInterfaceDeclaration(d) => {
                let extends = d.extends.iter().filter_map(|h| type_name_ref(cx, bindings, &h.type_name)).collect();
                let signatures = d.body.body.iter().filter_map(|signature| match signature {
                    TSSignature::TSPropertySignature(p) => Some((local::key_name(&p.key)?, None, p.span)),
                    TSSignature::TSMethodSignature(m) => Some((local::key_name(&m.key)?, None, m.span)),
                    _ => None,
                });
                members = d.body.body.iter().filter_map(signature_name).map(String::from).collect();
                fields = d.body.body.iter().filter_map(|s| field(cx, s)).collect();
                (&d.id, TypeKind::Interface, Vec::new(), extends, private_members(cx, signatures))
            }
            AstKind::Class(c) => {
                let Some(id) = &c.id else { continue };
                let implements = c.implements.iter().filter_map(|i| type_name_ref(cx, bindings, &i.expression)).collect();
                let extends = c.heritage.as_ref().and_then(|h| expression_reference(&h.expression)).into_iter().collect();
                let parameters = c.body.body.iter().filter_map(|element| match element {
                    ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => Some(&m.value.params.items),
                    _ => None,
                });
                let parameters = parameters.flatten().filter_map(|p| match &p.pattern {
                    BindingPattern::BindingIdentifier(id) if p.accessibility.is_some() => Some((id.name.as_str(), p.accessibility, p.span)),
                    _ => None,
                });
                let members = c.body.body.iter().filter_map(|element| match element {
                    ClassElement::MethodDefinition(m) if m.kind != MethodDefinitionKind::Constructor => {
                        Some((local::key_name(&m.key)?, m.accessibility, m.span))
                    }
                    ClassElement::PropertyDefinition(p) => Some((local::key_name(&p.key)?, p.accessibility, p.span)),
                    ClassElement::AccessorProperty(p) => Some((local::key_name(&p.key)?, p.accessibility, p.span)),
                    _ => None,
                });
                let private = private_members(cx, members.chain(parameters));
                (id, TypeKind::Class { is_abstract: c.r#abstract }, implements, extends, private)
            }
            AstKind::TSTypeAliasDeclaration(d) => {
                if let TSType::TSTypeLiteral(literal) = &d.type_annotation {
                    members = literal.members.iter().filter_map(signature_name).map(String::from).collect();
                    fields = literal.members.iter().filter_map(|s| field(cx, s)).collect();
                }
                (&d.id, TypeKind::Alias, Vec::new(), Vec::new(), Vec::new())
            }
            _ => continue,
        };
        let span = node.kind().span();
        out.push(TypeDecl {
            name: id.name.to_string(),
            kind,
            span: cx.span(span.start, span.end),
            anchor: fingerprint::anchor(cx.semantic, node.id()),
            exported_as: id.symbol_id.get().and_then(|s| exported.get(&s)).cloned().unwrap_or_default(),
            implements,
            extends,
            members,
            fields,
            private_members,
        });
    }
    out
}

fn field(cx: &Cx, signature: &TSSignature) -> Option<Field> {
    let TSSignature::TSPropertySignature(p) = signature else { return None };
    let type_text = p.type_annotation.as_ref().map_or_else(String::new, |t| squashed(cx, t.type_annotation.span()));
    Some(Field {
        name: local::key_name(&p.key)?.to_string(),
        optional: p.optional,
        type_hash: xxhash_rust::xxh3::xxh3_64(type_text.as_bytes()),
        span: cx.span(p.span.start, p.span.end),
        type_text,
    })
}

fn signature_name<'a>(signature: &TSSignature<'a>) -> Option<&'a str> {
    match signature {
        TSSignature::TSPropertySignature(p) => local::key_name(&p.key),
        TSSignature::TSMethodSignature(m) => local::key_name(&m.key),
        _ => None,
    }
}

/// Names that start with `_` by a platform's or a tool's convention, not to mark them internal.
const PUBLIC_UNDERSCORE_NAMES: &[&str] = &["_", "__proto__", "__typename", "__esModule", "__dirname", "__filename"];

fn private_members<'n>(cx: &Cx, members: impl Iterator<Item = (&'n str, Option<TSAccessibility>, Span)>) -> Vec<Member> {
    members
        .filter(|(name, accessibility, _)| {
            matches!(accessibility, Some(TSAccessibility::Private | TSAccessibility::Protected))
                || name.starts_with('_') && !PUBLIC_UNDERSCORE_NAMES.contains(name)
        })
        .map(|(name, _, span)| Member { name: name.to_string(), span: cx.span(span.start, span.end) })
        .collect()
}

/// `x.name` outside `this` and `super`, where `x` is annotated with a type name, a `const` built
/// with `new`, or an imported class itself.
pub fn member_reads(cx: &Cx, bindings: &ImportBindings) -> Vec<MemberRead> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let AstKind::StaticMemberExpression(m) = node.kind() else { continue };
        let Expression::Identifier(object) = m.object.get_inner_expression() else { continue };
        let Some(receiver) = receiver_type(cx, bindings, object) else { continue };
        let class = cx.ancestors(node.id()).find_map(|(_, kind)| match kind {
            AstKind::Class(c) => Some(c.id.as_ref().map(|id| id.name.to_string())),
            _ => None,
        });
        out.push(MemberRead {
            receiver,
            name: m.property.name.to_string(),
            class: class.flatten(),
            span: cx.span(m.span.start, m.span.end),
            anchor: fingerprint::anchor(cx.semantic, node.id()),
        });
    }
    out
}

/// The type an identifier's declaration names, or the imported class it is.
fn receiver_type(cx: &Cx, bindings: &ImportBindings, id: &IdentifierReference) -> Option<TypeRef> {
    let symbol = symbol(cx, id)?;
    if bindings.get(&symbol).is_some_and(|(_, name)| name != "*") {
        return Some(type_ref(cx, bindings, id));
    }
    let annotated = |annotation: Option<&TSTypeAnnotation>| match &annotation?.type_annotation {
        TSType::TSTypeReference(r) => type_name_ref(cx, bindings, &r.type_name),
        _ => None,
    };
    let declaration = cx.semantic.scoping().symbol_declaration(symbol);
    match cx.semantic.nodes().kind(declaration) {
        AstKind::FormalParameter(p) => annotated(p.type_annotation.as_deref()),
        AstKind::VariableDeclarator(d) if matches!(d.id, BindingPattern::BindingIdentifier(_)) => {
            annotated(d.type_annotation.as_deref()).or_else(|| constructed(cx, bindings, symbol))
        }
        _ => None,
    }
}

/// The class a variable was constructed from: `Page` for `const page = new Page(…)`.
fn constructed(cx: &Cx, bindings: &ImportBindings, symbol: SymbolId) -> Option<TypeRef> {
    let declaration = cx.semantic.scoping().symbol_declaration(symbol);
    let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(declaration) else { return None };
    let Expression::NewExpression(new) = d.init.as_ref()?.get_inner_expression() else { return None };
    match new.callee.get_inner_expression() {
        Expression::Identifier(class) => Some(type_ref(cx, bindings, class)),
        _ => None,
    }
}

/// A type name as a reference: `Page`, or `ns.Page` through a namespace import.
fn type_name_ref(cx: &Cx, bindings: &ImportBindings, name: &TSTypeName) -> Option<TypeRef> {
    match name {
        TSTypeName::IdentifierReference(id) => Some(type_ref(cx, bindings, id)),
        TSTypeName::QualifiedName(q) => {
            let TSTypeName::IdentifierReference(ns) = &q.left else { return None };
            let namespace = symbol(cx, ns).and_then(|s| bindings.get(&s)).filter(|(_, n)| n == "*");
            let import = namespace.map(|(i, _)| (*i, q.right.name.to_string()));
            Some(TypeRef { name: q.right.name.to_string(), import })
        }
        TSTypeName::ThisExpression(_) => None,
    }
}
