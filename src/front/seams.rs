//! Facts about a file's boundaries: injected defaults, cast probes, optional spreads, strips, type
//! escapes, test doubles, and module-level containers handed out by reference and changed by callers.

use super::extract::ImportBindings;
use super::fingerprint;
use super::functions::exported_symbols;
use super::local::Cx;
use crate::model::{
    Callee, CastProbeFact, DepsBagFact, DtoStripFact, EscapeFact, EscapeKind, FileKind, Function, MutableReturnFact, OptionalSpreadFact,
    ProdTestDoubleFact, ResultMutationFact, Seams, TypeRef,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    BindingPattern, Expression, IdentifierReference, ObjectPropertyKind, PropertyKey, Statement, TSLiteral, TSType, TSTypeName,
};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};

/// Union members and property names that only a test double needs.
const DOUBLE_LITERALS: &[&str] = &["fake", "mock", "stub", "dummy", "test"];
const DOUBLE_PROPERTIES: &[&str] = &["fake", "mock", "stub"];
/// Methods that change the `Map`, `Set` or array they are called on.
const MUTATING: &[&str] = &["push", "set", "delete", "clear", "splice", "pop", "shift", "unshift", "add", "sort", "reverse"];

pub fn seams(cx: &Cx, functions: &[Function], bindings: &ImportBindings) -> Seams {
    if cx.kind != FileKind::Source {
        return Seams::default();
    }
    let exported = exported_symbols(cx);
    let names = Names { cx, bindings, exported: &exported };
    let owners = Owners::new(cx);
    debug_assert_eq!(owners.nodes.len(), functions.len(), "seams and functions number the same nodes");
    let scan = Scan {
        cx,
        functions,
        decoders: owners.nodes.iter().map(|n| returns_predicate(&cx.semantic.nodes().kind(*n))).collect(),
        owners,
        references: names.references(),
        containers: module_containers(cx),
    };
    let mut seams = Seams::default();
    for (index, node) in scan.owners.nodes.iter().enumerate() {
        deps_bags(cx, functions, index, *node, &mut seams.deps_bags);
        if let AstKind::ArrowFunctionExpression(f) = cx.semantic.nodes().kind(*node)
            && let Some(body) = f.body.as_expression()
        {
            scan.mutable_return(index, body, *node, &mut seams.mutable_returns);
        }
    }
    for node in cx.nodes() {
        let id = node.id();
        match node.kind() {
            AstKind::TSAsExpression(e) => scan.cast(id, &e.expression, &e.type_annotation, &mut seams),
            AstKind::TSTypeAssertion(e) => scan.cast(id, &e.expression, &e.type_annotation, &mut seams),
            AstKind::ReturnStatement(r) => {
                if let (Some(index), Some(argument)) = (scan.owners.of(cx, id), &r.argument) {
                    scan.mutable_return(index, argument, id, &mut seams.mutable_returns);
                }
            }
            AstKind::SpreadElement(s) => {
                if let Some(name) = optional_spread(cx, &s.argument) {
                    let span = cx.span(s.span.start, s.span.end);
                    seams.optional_spreads.push(OptionalSpreadFact { name, span, anchor: fingerprint::anchor(cx.semantic, id) });
                }
            }
            AstKind::ObjectPattern(pattern) if pattern.rest.is_some() => {
                let dropped: Vec<String> = pattern
                    .properties
                    .iter()
                    .filter(|p| matches!(&p.value, BindingPattern::BindingIdentifier(b) if b.name.starts_with('_')))
                    .filter_map(|p| key(&p.key))
                    .collect();
                if !dropped.is_empty() {
                    let source = names.annotation_of_pattern(id);
                    let span = cx.span(pattern.span.start, pattern.span.end);
                    seams.dto_strips.push(DtoStripFact { dropped, source, span, anchor: fingerprint::anchor(cx.semantic, id) });
                }
            }
            AstKind::TSLiteralType(t) => {
                if let Some(fact) = double_literal(cx, &exported, id, &t.literal) {
                    seams.test_doubles.push(fact);
                }
            }
            AstKind::TSPropertySignature(p) => {
                let Some(name) = key(&p.key).filter(|n| DOUBLE_PROPERTIES.contains(&n.as_str())) else { continue };
                if let Some(declared_in) = exported_type_around(cx, &exported, id) {
                    let span = cx.span(p.span.start, p.span.end);
                    let anchor = fingerprint::anchor(cx.semantic, id);
                    seams.test_doubles.push(ProdTestDoubleFact { name, declared_in: Some(declared_in), span, anchor });
                }
            }
            AstKind::StaticMemberExpression(m) if DOUBLE_PROPERTIES.contains(&m.property.name.as_str()) && in_condition(cx, id) => {
                let span = cx.span(m.span.start, m.span.end);
                let anchor = fingerprint::anchor(cx.semantic, id);
                seams.test_doubles.push(ProdTestDoubleFact { name: m.property.name.to_string(), declared_in: None, span, anchor });
            }
            AstKind::CallExpression(call) => {
                let Some(function) = scan.owners.of(cx, id) else { continue };
                let at = cx.span(call.span.start, call.span.end);
                let Some(index) = functions[function].calls.iter().position(|c| c.span == at) else { continue };
                if functions[function].calls[index].callee != Callee::Unknown {
                    result_mutations(cx, function, index, id, &mut seams.result_mutations);
                }
            }
            _ => {}
        }
    }
    escapes(cx, &scan.references, &mut seams.escapes);
    seams.escapes.sort_by_key(|e| e.span.start);
    seams
}

/// The function-like nodes with a body, in the order of the file's `functions`.
struct Owners {
    nodes: Vec<NodeId>,
    index: Vec<Option<usize>>,
}

impl Owners {
    fn new(cx: &Cx) -> Owners {
        let mut index = vec![None; cx.semantic.nodes().len()];
        let mut nodes = Vec::new();
        for node in cx.nodes() {
            let has_body = match node.kind() {
                AstKind::Function(f) => f.body.is_some(),
                AstKind::ArrowFunctionExpression(_) => true,
                _ => false,
            };
            if has_body && node.id().index() != 0 {
                index[node.id().index()] = Some(nodes.len());
                nodes.push(node.id());
            }
        }
        Owners { nodes, index }
    }

    /// The innermost function around `node`, not counting `node` itself.
    fn of(&self, cx: &Cx, node: NodeId) -> Option<usize> {
        cx.ancestors(node).find_map(|(id, _)| self.index[id.index()])
    }
}

/// What every pass over one file shares.
struct Scan<'r, 's, 'a> {
    cx: &'r Cx<'s, 'a>,
    functions: &'r [Function],
    owners: Owners,
    /// Per function, whether it returns a type predicate or `asserts`: a hand-written decoder.
    decoders: Vec<bool>,
    /// The references that lead out of the file, by start offset.
    references: Vec<(u32, TypeRef)>,
    /// Module-level `Map`, `Set`, array and object literal bindings.
    containers: BTreeSet<SymbolId>,
}

/// How the file's names resolve: to an import, or to a declaration this file exports.
struct Names<'n, 's, 'a> {
    cx: &'n Cx<'s, 'a>,
    bindings: &'n ImportBindings,
    exported: &'n BTreeMap<SymbolId, Vec<String>>,
}

impl Names<'_, '_, '_> {
    fn symbol(&self, id: &IdentifierReference) -> Option<SymbolId> {
        let scoping = self.cx.semantic.scoping();
        id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id())
    }

    /// What a reference names across files, or `None` for a name that stays in this file.
    fn type_ref(&self, node: NodeId, id: &IdentifierReference) -> Option<TypeRef> {
        let symbol = self.symbol(id)?;
        if let Some((import, imported)) = self.bindings.get(&symbol) {
            if imported != "*" {
                return Some(TypeRef { name: id.name.to_string(), import: Some((*import, imported.clone())) });
            }
            let member = match self.cx.parent(node).1 {
                AstKind::StaticMemberExpression(m) => m.property.name.to_string(),
                AstKind::TSQualifiedName(q) => q.right.name.to_string(),
                _ => return None,
            };
            return Some(TypeRef { name: member.clone(), import: Some((*import, member)) });
        }
        let name = self.exported.get(&symbol)?.first()?;
        Some(TypeRef { name: name.clone(), import: None })
    }

    /// Every reference that leads out of the file, by start offset.
    fn references(&self) -> Vec<(u32, TypeRef)> {
        let mut out: Vec<(u32, TypeRef)> = self
            .cx
            .nodes()
            .filter_map(|node| match node.kind() {
                AstKind::IdentifierReference(id) => Some((id.span.start, self.type_ref(node.id(), id)?)),
                _ => None,
            })
            .collect();
        out.sort_by_key(|(start, _)| *start);
        out
    }

    /// The type annotation of the parameter or variable a destructuring pattern binds.
    fn annotation_of_pattern(&self, pattern: NodeId) -> Option<TypeRef> {
        let annotation = match self.cx.parent(pattern).1 {
            AstKind::FormalParameter(p) => p.type_annotation.as_ref()?,
            AstKind::VariableDeclarator(d) => d.type_annotation.as_ref()?,
            _ => return None,
        };
        let TSType::TSTypeReference(reference) = &annotation.type_annotation else { return None };
        let TSTypeName::IdentifierReference(id) = &reference.type_name else { return None };
        let symbol = self.symbol(id);
        let import = symbol.and_then(|s| self.bindings.get(&s)).filter(|(_, name)| name != "*").cloned();
        Some(TypeRef { name: id.name.to_string(), import })
    }
}

fn source<'a>(cx: &Cx<'_, 'a>, span: Span) -> &'a str {
    &cx.text()[span.start as usize..span.end as usize]
}

fn key(key: &PropertyKey) -> Option<String> {
    super::local::key_name(key).map(String::from)
}

/// The parent of `node`, past parentheses and `!`, with the child it holds.
fn climb<'a>(cx: &Cx<'_, 'a>, node: NodeId) -> (NodeId, NodeId, AstKind<'a>) {
    let mut child = node;
    loop {
        let (parent, kind) = cx.parent(child);
        match kind {
            AstKind::ParenthesizedExpression(_) | AstKind::TSNonNullExpression(_) | AstKind::ChainExpression(_) => child = parent,
            kind => return (child, parent, kind),
        }
    }
}

/// A value a default may hold without being a collaborator: a literal, a constant, an empty or literal table.
fn is_plain_value(e: &Expression) -> bool {
    match e.get_inner_expression() {
        e if e.is_literal() || e.is_undefined() || e.is_void() || e.is_no_substitution_template() => true,
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::UnaryNegation && u.argument.is_number_literal(),
        Expression::ArrayExpression(_) | Expression::ObjectExpression(_) => true,
        Expression::Identifier(id) => !id.name.chars().any(|c| c.is_lowercase()),
        _ => false,
    }
}

/// A React component takes props, not injectables.
fn is_component(cx: &Cx, function: &Function) -> bool {
    let jsx = matches!(cx.path().as_str().rsplit_once('.'), Some((_, "tsx" | "jsx")));
    jsx && function.name.as_deref().is_some_and(|n| n.starts_with(char::is_uppercase))
}

fn deps_bags(cx: &Cx, functions: &[Function], index: usize, node: NodeId, out: &mut Vec<DepsBagFact>) {
    if is_component(cx, &functions[index]) {
        return;
    }
    let params = match cx.semantic.nodes().kind(node) {
        AstKind::Function(f) => &f.params,
        AstKind::ArrowFunctionExpression(f) => &f.params,
        _ => return,
    };
    let anchor = &functions[index].anchor;
    let mut push = |param: &str, member: String, span: Span| {
        out.push(DepsBagFact {
            function: index,
            param: param.to_string(),
            member,
            span: cx.span(span.start, span.end),
            anchor: anchor.clone(),
        });
    };
    for param in params.items.iter().filter(|p| p.optional || p.initializer.is_some()) {
        match &param.pattern {
            BindingPattern::BindingIdentifier(binding) => {
                let Some(symbol) = binding.symbol_id.get() else { continue };
                for reference in cx.semantic.scoping().get_resolved_references(symbol) {
                    for (member, span) in defaulted_member(cx, reference.node_id()) {
                        push(&binding.name, member, span);
                    }
                }
            }
            BindingPattern::ObjectPattern(_) => {
                for (member, span) in pattern_defaults(&param.pattern) {
                    push("{…}", member, span);
                }
            }
            _ => {}
        }
    }
}

/// `p.m ?? e` and `const { m = e } = p` at a reference to `p`, where `e` is no plain value.
fn defaulted_member(cx: &Cx, reference: NodeId) -> Vec<(String, Span)> {
    let at = cx.semantic.nodes().kind(reference).span();
    match cx.parent(reference) {
        (member, AstKind::StaticMemberExpression(m)) if m.object.without_parentheses().span() == at => {
            let (child, _, kind) = climb(cx, member);
            let child = cx.semantic.nodes().kind(child).span();
            match kind {
                AstKind::LogicalExpression(l)
                    if l.operator == LogicalOperator::Coalesce && l.left.without_parentheses().span() == child =>
                {
                    if is_plain_value(&l.right) { Vec::new() } else { vec![(m.property.name.to_string(), l.span)] }
                }
                _ => Vec::new(),
            }
        }
        _ => {
            // `const { m = e } = p`, `= p!` or `= p ?? {}`.
            let (child, parent, kind) = climb(cx, reference);
            let (child, kind) = match kind {
                AstKind::LogicalExpression(l)
                    if l.left.without_parentheses().span() == cx.semantic.nodes().kind(child).span() && is_plain_value(&l.right) =>
                {
                    let (child, _, kind) = climb(cx, parent);
                    (child, kind)
                }
                kind => (child, kind),
            };
            match kind {
                AstKind::VariableDeclarator(d) if d.init.as_ref().is_some_and(|i| i.span() == cx.semantic.nodes().kind(child).span()) => {
                    pattern_defaults(&d.id)
                }
                _ => Vec::new(),
            }
        }
    }
}

fn pattern_defaults(pattern: &BindingPattern) -> Vec<(String, Span)> {
    let BindingPattern::ObjectPattern(object) = pattern else { return Vec::new() };
    object
        .properties
        .iter()
        .filter_map(|p| match &p.value {
            BindingPattern::AssignmentPattern(a) if !is_plain_value(&a.right) => Some((key(&p.key)?, p.span)),
            _ => None,
        })
        .collect()
}

/// `Record<string, unknown>`, `Record<string, any>`, `any`, or an inline object type.
fn is_loose(ty: &TSType) -> bool {
    match ty {
        TSType::TSAnyKeyword(_) | TSType::TSTypeLiteral(_) => true,
        TSType::TSTypeReference(r) => {
            let record = matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "Record");
            let args = r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default();
            record && matches!(args, [TSType::TSStringKeyword(_), TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)])
        }
        _ => false,
    }
}

fn returns_predicate(kind: &AstKind) -> bool {
    let returns = match kind {
        AstKind::Function(f) => f.return_type.as_ref(),
        AstKind::ArrowFunctionExpression(f) => f.return_type.as_ref(),
        _ => None,
    };
    returns.is_some_and(|r| matches!(r.type_annotation, TSType::TSTypePredicate(_)))
}

impl Scan<'_, '_, '_> {
    /// A cast is an escape, a probe, both or neither.
    fn cast(&self, node: NodeId, expression: &Expression, ty: &TSType, seams: &mut Seams) {
        let cx = self.cx;
        let span = cx.semantic.nodes().kind(node).span();
        let inner_unknown = matches!(expression.without_parentheses(), Expression::TSAsExpression(e) if matches!(e.type_annotation, TSType::TSUnknownKeyword(_)));
        let escape = match ty {
            TSType::TSAnyKeyword(_) => Some(EscapeKind::AsAny),
            _ if inner_unknown => Some(EscapeKind::DoubleCast),
            _ => None,
        };
        if let Some(kind) = escape {
            let reads = reads_within(&self.references, span);
            let at = cx.span(span.start, span.end);
            seams.escapes.push(EscapeFact { kind, reads, span: at, anchor: fingerprint::anchor(cx.semantic, node) });
        }
        if !is_loose(ty) {
            return;
        }
        let function = self.owners.of(cx, node);
        let decoder = std::iter::successors(function, |f| self.functions[*f].parent).any(|f| self.decoders[f]);
        if decoder {
            return;
        }
        let mut probe = |member: NodeId| {
            let span = cx.semantic.nodes().kind(member).span();
            let text = source(cx, span).to_string();
            let at = cx.span(span.start, span.end);
            seams.cast_probes.push(CastProbeFact { function, text, span: at, anchor: fingerprint::anchor(cx.semantic, member) });
        };
        let (child, parent, kind) = climb(cx, node);
        let child_span = cx.semantic.nodes().kind(child).span();
        match kind {
            AstKind::StaticMemberExpression(m) if m.object.without_parentheses().span() == child_span => probe(parent),
            AstKind::ComputedMemberExpression(m) if m.object.without_parentheses().span() == child_span => probe(parent),
            AstKind::VariableDeclarator(d) => {
                let Some(symbol) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get()) else { return };
                for reference in cx.semantic.scoping().get_resolved_references(symbol) {
                    let at = cx.semantic.nodes().kind(reference.node_id()).span();
                    match cx.parent(reference.node_id()) {
                        (member, AstKind::StaticMemberExpression(m)) if m.object.without_parentheses().span() == at => probe(member),
                        (member, AstKind::ComputedMemberExpression(m)) if m.object.without_parentheses().span() == at => probe(member),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    /// `return x` of a module-level container from an exported function, unless it promises a read-only type.
    fn mutable_return(&self, index: usize, argument: &Expression, at: NodeId, out: &mut Vec<MutableReturnFact>) {
        let function = &self.functions[index];
        let read_only = function.returns.as_deref().is_some_and(|r| r.starts_with("Readonly") || r.starts_with("readonly"));
        if function.exported_as.is_empty() || !function.top_level || read_only {
            return;
        }
        let Expression::Identifier(id) = argument.without_parentheses() else { return };
        let scoping = self.cx.semantic.scoping();
        let symbol = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
        if symbol.is_some_and(|s| self.containers.contains(&s)) {
            let span = self.cx.semantic.nodes().kind(at).span();
            let span = self.cx.span(span.start, span.end);
            out.push(MutableReturnFact {
                function: index,
                binding: id.name.to_string(),
                span,
                anchor: fingerprint::anchor(self.cx.semantic, at),
            });
        }
    }
}

/// The names leading out of the file that a span reads, each once.
fn reads_within(references: &[(u32, TypeRef)], span: Span) -> Vec<TypeRef> {
    let first = references.partition_point(|(start, _)| *start < span.start);
    let mut reads: Vec<TypeRef> = Vec::new();
    for (_, reference) in references[first..].iter().take_while(|(start, _)| *start < span.end) {
        if !reads.contains(reference) {
            reads.push(reference.clone());
        }
    }
    reads
}

/// `@ts-ignore` and `@ts-expect-error`, reading what the next line reads.
fn escapes(cx: &Cx, references: &[(u32, TypeRef)], out: &mut Vec<EscapeFact>) {
    let text = cx.text();
    for (comment, body) in cx.comments() {
        let directive = body.trim_start_matches(|c: char| c == '*' || c == '/' || c.is_whitespace());
        let kind = if directive.starts_with("@ts-ignore") {
            EscapeKind::TsIgnore
        } else if directive.starts_with("@ts-expect-error") {
            EscapeKind::TsExpectError
        } else {
            continue;
        };
        let end = comment.span.end as usize;
        let start = text[end..].find('\n').map_or(text.len(), |i| end + i + 1);
        let line_end = text[start..].find('\n').map_or(text.len(), |i| start + i);
        let next = Span::new(start as u32, line_end as u32);
        let span = cx.span(comment.span.start, comment.span.end);
        let around = cx.nodes().filter(|n| n.kind().span().contains_inclusive(next)).last().map(|n| n.id());
        let anchor = around.map_or_else(|| crate::finding::MODULE_ANCHOR.to_string(), |n| fingerprint::anchor(cx.semantic, n));
        out.push(EscapeFact { kind, reads: reads_within(references, next), span, anchor });
    }
}

/// `...(x !== undefined ? { x } : {})`, mirrored, or against `null`: the property it adds.
fn optional_spread(cx: &Cx, argument: &Expression) -> Option<String> {
    let Expression::ConditionalExpression(c) = argument.get_inner_expression() else { return None };
    let Expression::BinaryExpression(test) = c.test.get_inner_expression() else { return None };
    let nothing = |e: &Expression| matches!(e.get_inner_expression(), e if e.is_undefined() || e.is_null() || e.is_void_0());
    let checked = match (nothing(&test.left), nothing(&test.right)) {
        (false, true) => &test.left,
        (true, false) => &test.right,
        _ => return None,
    };
    let (present, absent) = match test.operator {
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => (&c.consequent, &c.alternate),
        BinaryOperator::StrictEquality | BinaryOperator::Equality => (&c.alternate, &c.consequent),
        _ => return None,
    };
    let empty = matches!(absent.get_inner_expression(), Expression::ObjectExpression(o) if o.properties.is_empty());
    let Expression::ObjectExpression(object) = present.get_inner_expression() else { return None };
    let [ObjectPropertyKind::ObjectProperty(property)] = object.properties.as_slice() else { return None };
    let same = source(cx, property.value.get_inner_expression().span()) == source(cx, checked.get_inner_expression().span());
    if empty && same { key(&property.key) } else { None }
}

/// The exported interface or type alias around a type node, by name.
fn exported_type_around(cx: &Cx, exported: &BTreeMap<SymbolId, Vec<String>>, node: NodeId) -> Option<String> {
    let declared = cx.ancestors(node).find_map(|(_, kind)| match kind {
        AstKind::TSTypeAliasDeclaration(t) => Some(&t.id),
        AstKind::TSInterfaceDeclaration(i) => Some(&i.id),
        _ => None,
    })?;
    exported.get(&declared.symbol_id.get()?).map(|_| declared.name.to_string())
}

/// A `'fake'`-like member of a union in an exported type; a `'test'` beside `'production'` names a build mode.
fn double_literal(cx: &Cx, exported: &BTreeMap<SymbolId, Vec<String>>, node: NodeId, literal: &TSLiteral) -> Option<ProdTestDoubleFact> {
    let TSLiteral::StringLiteral(s) = literal else { return None };
    let name = s.value.as_str().filter(|n| DOUBLE_LITERALS.contains(n))?;
    let AstKind::TSUnionType(union) = cx.parent(node).1 else { return None };
    let modes = union.types.iter().any(|t| {
        matches!(t, TSType::TSLiteralType(l) if matches!(&l.literal, TSLiteral::StringLiteral(m) if matches!(m.value.as_str(), Some("production" | "development"))))
    });
    if name == "test" && modes {
        return None;
    }
    let declared_in = exported_type_around(cx, exported, node)?;
    let span = cx.span(s.span.start, s.span.end);
    Some(ProdTestDoubleFact {
        name: name.to_string(),
        declared_in: Some(declared_in),
        span,
        anchor: fingerprint::anchor(cx.semantic, node),
    })
}

/// The read decides a branch: an `if`, a loop, a ternary or a logical operand's test.
fn in_condition(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    for (_, kind) in cx.ancestors(node) {
        let test = match kind {
            AstKind::IfStatement(s) => s.test.span(),
            AstKind::WhileStatement(s) => s.test.span(),
            AstKind::ConditionalExpression(c) => c.test.span(),
            AstKind::LogicalExpression(l) => l.left.span(),
            AstKind::UnaryExpression(_)
            | AstKind::BinaryExpression(_)
            | AstKind::ParenthesizedExpression(_)
            | AstKind::ChainExpression(_) => {
                continue;
            }
            AstKind::StaticMemberExpression(m) if m.object.span().contains_inclusive(span) => continue,
            _ => return false,
        };
        return test.contains_inclusive(span);
    }
    false
}

/// Module-level `const` and `let` bindings that hold a `Map`, `Set`, array or object literal.
fn module_containers(cx: &Cx) -> BTreeSet<SymbolId> {
    let mut out = BTreeSet::new();
    for statement in &cx.semantic.nodes().program().body {
        let declaration = match statement {
            Statement::VariableDeclaration(v) => v,
            Statement::ExportDeclaration(e) => match &e.declaration {
                oxc_ast::ast::Declaration::VariableDeclaration(v) => v,
                _ => continue,
            },
            _ => continue,
        };
        for d in &declaration.declarations {
            let container = match d.init.as_ref().map(Expression::without_parentheses) {
                Some(Expression::ArrayExpression(_) | Expression::ObjectExpression(_)) => true,
                Some(Expression::NewExpression(n)) => {
                    matches!(&n.callee, Expression::Identifier(id) if matches!(id.name.as_str(), "Map" | "Set" | "WeakMap" | "WeakSet" | "Array"))
                }
                _ => false,
            };
            if container && let Some(symbol) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get()) {
                out.insert(symbol);
            }
        }
    }
    out
}

/// `f().push(x)`, `f().k = v`, or the same on the binding `const r = f()`.
fn result_mutations(cx: &Cx, function: usize, call: usize, node: NodeId, out: &mut Vec<ResultMutationFact>) {
    let (child, _, kind) = climb(cx, node);
    let mut push = |member: String, span: Span, at: NodeId| {
        let span = cx.span(span.start, span.end);
        out.push(ResultMutationFact { function, call, member, span, anchor: fingerprint::anchor(cx.semantic, at) });
    };
    if let AstKind::VariableDeclarator(d) = kind {
        let Some(symbol) = d.id.get_binding_identifier().and_then(|b| b.symbol_id.get()) else { return };
        for reference in cx.semantic.scoping().get_resolved_references(symbol) {
            if let Some((member, span, at)) = mutation(cx, reference.node_id()) {
                push(member, span, at);
            }
        }
        return;
    }
    if let Some((member, span, at)) = mutation(cx, child) {
        push(member, span, at);
    }
}

/// A change made through the object at `node`: a mutating method, a member assignment or a `delete`.
fn mutation(cx: &Cx, node: NodeId) -> Option<(String, Span, NodeId)> {
    let at = cx.semantic.nodes().kind(node).span();
    let (member, kind) = cx.parent(node);
    let name = match kind {
        AstKind::StaticMemberExpression(m) if m.object.without_parentheses().span() == at => m.property.name.to_string(),
        AstKind::ComputedMemberExpression(m) if m.object.without_parentheses().span() == at => "[…]".to_string(),
        _ => return None,
    };
    let target = cx.semantic.nodes().kind(member).span();
    let (outer, kind) = cx.parent(member);
    let changes = match kind {
        AstKind::CallExpression(c) => c.callee.without_parentheses().span() == target && MUTATING.contains(&name.as_str()),
        AstKind::AssignmentExpression(e) => e.left.span() == target,
        AstKind::UpdateExpression(_) => true,
        AstKind::UnaryExpression(u) => u.operator == UnaryOperator::Delete,
        _ => false,
    };
    changes.then(|| (name, cx.semantic.nodes().kind(outer).span(), outer))
}
