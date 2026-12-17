//! State machines: pieces of state with a small domain, read from React cells, class fields,
//! module and closure `let`s and the optional fields of object types, with the writes each run makes.
//!
//! A batch is what one run writes before other code can read the slots: the walk follows every path
//! through a function, keeps the paths whose writes differ apart, and ends a batch at `await`,
//! `yield` and at a call that may run code reading the slots. Whatever the walk
//! does not follow becomes one batch per write, which is still sound: more batches only add states.

#[path = "machines_cache.rs"]
mod machines_cache;

use super::extract::{ImportBindings, is_value_read};
use super::fingerprint;
use super::flow::declared_tag;
use super::local::{Cx, callee_chain, key_name};
use super::react::Hooks;
use crate::finding::MODULE_ANCHOR;
use crate::flow::platform::{self, Of};
use crate::model::{
    Batch, Built, FileKind, Function, ImportedSites, LiteralField, MachineKind, SlotDomain, SlotValue, StateMachine, StateSlot, TyTag,
    site_state,
};
use oxc_ast::AstKind;
use oxc_ast::ast::*;
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{GetSpan, Span as SourceSpan};
use oxc_syntax::operator::{AssignmentOperator, LogicalOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};

pub fn machines(cx: &Cx, _bindings: &ImportBindings, _functions: &[Function]) -> Vec<StateMachine> {
    if cx.kind != FileKind::Source {
        return Vec::new();
    }
    let mut out = components(cx);
    out.extend(classes(cx));
    out.extend(lets(cx));
    out.extend(object_types(cx));
    out
}

/// A piece of state before its domain is known: where it starts and what is written to it.
struct Draft<'a> {
    name: String,
    span: SourceSpan,
    annotation: Option<&'a TSType<'a>>,
    /// `x?:`: it may be absent.
    optional: bool,
    start: Vec<Written<'a>>,
    /// The node that writes it (an assignment, a setter call, an update, a `delete`) and what.
    writes: Vec<(NodeId, Written<'a>)>,
    open: bool,
}

impl<'a> Draft<'a> {
    fn new(name: impl Into<String>, span: SourceSpan, annotation: Option<&'a TSType<'a>>) -> Self {
        Draft { name: name.into(), span, annotation, optional: false, start: Vec::new(), writes: Vec::new(), open: false }
    }
}

#[derive(Clone, Copy)]
enum Written<'a> {
    Value(&'a Expression<'a>),
    Undefined,
    /// Any value of the domain: `x++`, a destructuring, an updater function.
    Unknown,
}

/// A write a node makes: the slot and the value.
type Op = (usize, SlotValue);

/// The writes of one path since its last batch ended, one per slot, by slot.
type State = Vec<Op>;
type Paths = BTreeSet<State>;

// Front ends

/// `const [x, setX] = useState(…)` cells of each component or hook; a setter used other than as a
/// callee is open.
fn components(cx: &Cx) -> Vec<StateMachine> {
    let hooks = Hooks::new(cx);
    let scoping = cx.semantic.scoping();
    let mut owners: BTreeMap<NodeId, Vec<Draft>> = BTreeMap::new();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if hooks.name(cx, &call.callee) != Some("useState") {
            continue;
        }
        let AstKind::VariableDeclarator(d) = cx.parent(node.id()).1 else { continue };
        let BindingPattern::ArrayPattern(pair) = &d.id else { continue };
        let binding = |i: usize| pair.elements.get(i).and_then(|e| e.as_binding_pattern()).and_then(BindingPattern::get_binding_identifier);
        let (Some(value), Some(setter), Some(owner)) = (binding(0), binding(1), cx.enclosing_function(node.id())) else { continue };
        let Some(setter) = setter.symbol_id.get() else { continue };
        let annotation = call.type_arguments.as_ref().and_then(|a| a.params.first());
        let mut draft = Draft::new(value.name.as_str(), d.span, annotation);
        draft.start.push(call.arguments.first().map_or(Written::Undefined, written));
        for reference in scoping.get_resolved_references(setter).filter(|r| !r.is_type()) {
            let span = cx.semantic.nodes().kind(reference.node_id()).span();
            match cx.parent(reference.node_id()) {
                (id, AstKind::CallExpression(c)) if c.callee.get_inner_expression().span() == span => {
                    draft.writes.push((id, c.arguments.first().map_or(Written::Undefined, written)));
                }
                (id, AstKind::ArrayExpression(_)) if is_hook_argument(cx, &hooks, id) => {}
                _ => draft.open = true,
            }
        }
        owners.entry(owner).or_default().push(draft);
    }
    let mut out = Vec::new();
    for (owner, drafts) in owners {
        let span = cx.semantic.nodes().kind(owner).span();
        let name = cx.function_name(owner).unwrap_or("component").to_string();
        let anchor = fingerprint::anchor(cx.semantic, owner);
        out.extend(build(cx, MachineKind::Component, name, anchor, span, drafts, None));
    }
    out
}

/// A setter's argument: an updater function reads the state, so it may write anything.
fn written<'a>(argument: &'a Argument<'a>) -> Written<'a> {
    match argument.as_expression().map(Expression::get_inner_expression) {
        Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)) | None => Written::Unknown,
        Some(e) => Written::Value(e),
    }
}

/// The dependency array of a React hook: naming a setter there passes it nowhere.
fn is_hook_argument(cx: &Cx, hooks: &Hooks, array: NodeId) -> bool {
    matches!(cx.parent(array).1, AstKind::CallExpression(call) if hooks.name(cx, &call.callee).is_some())
}

/// Each class's instance fields with a small domain. A field is open when code writes it through
/// another receiver, and every field when the class writes `this[key]` or passes `this` to
/// `Object.assign`.
fn classes(cx: &Cx) -> Vec<StateMachine> {
    let writes = member_writes(cx);
    let mut out = Vec::new();
    for node in cx.nodes() {
        let AstKind::Class(class) = node.kind() else { continue };
        let mut drafts: BTreeMap<String, Draft> = BTreeMap::new();
        let mut excluded: BTreeSet<String> = BTreeSet::new();
        let mut constructor = None;
        for element in &class.body.body {
            match element {
                ClassElement::PropertyDefinition(p) => {
                    let Some(name) = field_name(&p.key) else { continue };
                    let function = matches!(
                        p.value.as_ref().map(Expression::get_inner_expression),
                        Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                    );
                    if p.r#static
                        || p.declare
                        || p.readonly
                        || p.r#override
                        || function
                        || p.r#type != PropertyDefinitionType::PropertyDefinition
                    {
                        excluded.insert(name);
                        continue;
                    }
                    let mut draft = Draft::new(&name, p.span, p.type_annotation.as_ref().map(|t| &t.type_annotation));
                    draft.optional = p.optional;
                    draft.start.push(match &p.value {
                        Some(value) => Written::Value(value),
                        None if p.definite => Written::Unknown,
                        None => Written::Undefined,
                    });
                    drafts.insert(name, draft);
                }
                ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                    constructor = Some(m.value.node_id());
                    for param in &m.value.params.items {
                        if param.accessibility.is_some() || param.readonly || param.r#override {
                            excluded.extend(param.pattern.get_binding_identifier().map(|id| id.name.to_string()));
                        }
                    }
                }
                ClassElement::MethodDefinition(m) => excluded.extend(field_name(&m.key)),
                ClassElement::AccessorProperty(a) => excluded.extend(field_name(&a.key)),
                _ => {}
            }
        }
        let mut whole_open = false;
        for write in &writes {
            match write.receiver {
                Receiver::Escaped(class) if class == node.id() => whole_open = true,
                Receiver::This(class) if class == node.id() => {}
                _ => continue,
            }
            let name = write.name.as_str();
            if name.is_empty() {
                whole_open = true;
                continue;
            }
            if excluded.contains(name) {
                continue;
            }
            if !drafts.contains_key(name) {
                // A field the class only assigns: a base class may write it too.
                if class.heritage.is_some() {
                    excluded.insert(name.to_string());
                    continue;
                }
                let mut draft = Draft::new(name, write.span, None);
                draft.start.push(Written::Undefined);
                drafts.insert(name.to_string(), draft);
            }
            if let Some(draft) = drafts.get_mut(name) {
                draft.writes.push((write.node, write.value));
            }
        }
        let drafts: Vec<Draft> = drafts
            .into_values()
            .map(|mut d| {
                d.open |= whole_open;
                d
            })
            .collect();
        let anchor = fingerprint::anchor(cx.semantic, node.id());
        let name = class.id.as_ref().map_or_else(|| anchor.rsplit('.').next().unwrap_or_default().to_string(), |id| id.name.to_string());
        out.extend(build(cx, MachineKind::Class, name, anchor, class.span, drafts, constructor));
    }
    out
}

/// `#name` for a private field, else the static name.
fn field_name(key: &PropertyKey) -> Option<String> {
    match key {
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        key => key_name(key).map(String::from),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Receiver {
    /// `this` of the class, by its node.
    This(NodeId),
    /// The class passes `this` whole: `Object.assign(this, …)`.
    Escaped(NodeId),
    /// Another object, or a `this` no class binds.
    Other,
}

/// An assignment, update or `delete` of a member.
struct MemberWrite<'a> {
    node: NodeId,
    receiver: Receiver,
    /// `#name` for a private field; empty for a computed key: `this[key] = …`.
    name: String,
    span: SourceSpan,
    value: Written<'a>,
}

fn member_writes<'a>(cx: &Cx<'_, 'a>) -> Vec<MemberWrite<'a>> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let (member, value) = match node.kind() {
            AstKind::AssignmentExpression(a) => {
                let value = if a.operator == AssignmentOperator::Assign || a.operator.is_logical() {
                    Written::Value(&a.right)
                } else {
                    Written::Unknown
                };
                (a.left.as_simple_assignment_target().and_then(SimpleAssignmentTarget::as_member_expression), value)
            }
            AstKind::UpdateExpression(u) => (u.argument.as_member_expression(), Written::Unknown),
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
                (u.argument.get_inner_expression().as_member_expression(), Written::Undefined)
            }
            AstKind::CallExpression(call) => {
                let this = call.arguments.first().and_then(Argument::as_expression);
                if callee_chain(&call.callee) == ["Object", "assign"]
                    && this.is_some_and(|e| matches!(e.get_inner_expression(), Expression::ThisExpression(_)))
                    && let Receiver::This(class) = this_class(cx, node.id())
                {
                    let receiver = Receiver::Escaped(class);
                    out.push(MemberWrite { node: node.id(), receiver, name: String::new(), span: call.span, value: Written::Unknown });
                }
                continue;
            }
            _ => continue,
        };
        let Some(member) = member else { continue };
        let name = match member {
            MemberExpression::StaticMemberExpression(m) => m.property.name.to_string(),
            MemberExpression::PrivateFieldExpression(m) => format!("#{}", m.field.name),
            MemberExpression::ComputedMemberExpression(_) => String::new(),
        };
        let receiver = match member.object().get_inner_expression() {
            Expression::ThisExpression(_) => this_class(cx, node.id()),
            _ => Receiver::Other,
        };
        out.push(MemberWrite { node: node.id(), receiver, name, span: node.kind().span(), value });
    }
    out
}

/// The class whose instance `this` is at `node`: arrows see through, a `function` rebinds it.
fn this_class(cx: &Cx, node: NodeId) -> Receiver {
    let mut method = false;
    for (id, kind) in cx.ancestors(node) {
        match kind {
            AstKind::Function(_) if !method => match cx.parent(id).1 {
                AstKind::MethodDefinition(m) if !m.r#static => method = true,
                _ => return Receiver::Other,
            },
            AstKind::PropertyDefinition(p) if p.r#static => return Receiver::Other,
            AstKind::StaticBlock(_) => return Receiver::Other,
            AstKind::Class(_) => return Receiver::This(id),
            _ => {}
        }
    }
    Receiver::Other
}

/// Top-level `let`s of the module, and the `let`s of each function that a function nested in it
/// assigns. ESM importers see live, read-only bindings.
fn lets(cx: &Cx) -> Vec<StateMachine> {
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    let mut module: Vec<Draft> = Vec::new();
    let mut closures: BTreeMap<NodeId, Vec<Draft>> = BTreeMap::new();
    for node in cx.nodes() {
        let AstKind::VariableDeclaration(declaration) = node.kind() else { continue };
        if declaration.kind != VariableDeclarationKind::Let && declaration.kind != VariableDeclarationKind::Var {
            continue;
        }
        if matches!(cx.parent(node.id()).1, AstKind::ForOfStatement(_) | AstKind::ForInStatement(_) | AstKind::ForStatement(_)) {
            continue;
        }
        let owner = cx.enclosing_function(node.id());
        for d in &declaration.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
            let Some(symbol) = id.symbol_id.get() else { continue };
            let mut draft = Draft::new(id.name.as_str(), d.span, d.type_annotation.as_ref().map(|t| &t.type_annotation));
            draft.start.push(d.init.as_ref().map_or(Written::Undefined, Written::Value));
            let mut nested = false;
            for reference in scoping.get_resolved_references(symbol).filter(|r| r.is_write()) {
                let id = reference.node_id();
                nested |= cx.enclosing_function(id) != owner;
                draft.writes.push(identifier_write(cx, id));
            }
            match owner {
                None => {
                    module.push(draft);
                }
                Some(owner) if nested => closures.entry(owner).or_default().push(draft),
                Some(_) => {}
            }
        }
    }
    let mut out = Vec::new();
    if let Some(first) = module.first() {
        let span = first.span;
        let name = cx.path().file_name().split('.').next().unwrap_or_default().to_string();
        out.extend(build(cx, MachineKind::Module, name, MODULE_ANCHOR.to_string(), span, module, None));
    }
    for (owner, drafts) in closures {
        let name = cx.function_name(owner).unwrap_or("function").to_string();
        let anchor = fingerprint::anchor(cx.semantic, owner);
        out.extend(build(cx, MachineKind::Closure, name, anchor, nodes.kind(owner).span(), drafts, None));
    }
    out
}

/// The node writing an identifier and what it writes; a destructuring or loop target writes the
/// reference itself, which no walk visits, so it becomes a batch of its own.
fn identifier_write<'a>(cx: &Cx<'_, 'a>, reference: NodeId) -> (NodeId, Written<'a>) {
    match cx.parent(reference) {
        (id, AstKind::AssignmentExpression(a)) if a.operator == AssignmentOperator::Assign || a.operator.is_logical() => {
            (id, Written::Value(&a.right))
        }
        (id, AstKind::AssignmentExpression(_) | AstKind::UpdateExpression(_)) => (id, Written::Unknown),
        _ => (reference, Written::Unknown),
    }
}

/// Interfaces and object aliases with two or more small-domain fields, whose every value the file
/// builds where the type is named: a return, a variable, a parameter of a function the file only
/// calls, `satisfies`. A cast to the type, or a mention the walk cannot follow, leaves the type
/// without a machine; a field assigned after construction is open.
fn object_types(cx: &Cx) -> Vec<StateMachine> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let (id, members, span) = match node.kind() {
            AstKind::TSInterfaceDeclaration(i) if i.extends.is_empty() => (&i.id, &i.body.body, i.span),
            AstKind::TSTypeAliasDeclaration(a) => match &a.type_annotation {
                TSType::TSTypeLiteral(literal) => (&a.id, &literal.members, a.span),
                _ => continue,
            },
            _ => continue,
        };
        let drafts = members.iter().filter_map(|m| match m {
            TSSignature::TSPropertySignature(p) => {
                let mut draft = Draft::new(key_name(&p.key)?, p.span, p.type_annotation.as_ref().map(|t| &t.type_annotation));
                draft.optional = p.optional;
                Some(draft)
            }
            _ => None,
        });
        let domains: Vec<(Draft, SlotDomain)> = drafts.filter_map(|d| domain(cx, &d).map(|domain| (d, domain))).collect();
        let Some(symbol) = id.symbol_id.get() else { continue };
        if domains.len() < 2 {
            continue;
        }
        let Some(sites) = Sites::new(cx, symbol).find() else { continue };
        let slots: Vec<StateSlot> = domains
            .iter()
            .map(|(d, domain)| StateSlot {
                name: d.name.clone(),
                domain: domain.clone(),
                start: Vec::new(),
                type_text: type_text(cx, d.annotation, domain),
                span: cx.span(d.span.start, d.span.end),
                open: false,
            })
            .collect();
        let constructed = sites.iter().filter_map(|fields| site_state(fields, &slots)).collect();
        out.push(StateMachine {
            kind: MachineKind::ObjectType,
            name: id.name.to_string(),
            anchor: fingerprint::anchor(cx.semantic, node.id()),
            span: cx.span(span.start, span.end),
            slots,
            batches: Vec::new(),
            constructed,
            coarse: false,
        });
    }
    out
}

/// Types this file imports and names only as types, with the literals it builds as each; a type
/// some value of which the file cannot follow has no entry.
pub fn imported_sites(cx: &Cx, bindings: &ImportBindings) -> Vec<ImportedSites> {
    if !matches!(cx.kind, FileKind::Source | FileKind::Test) {
        return Vec::new();
    }
    let scoping = cx.semantic.scoping();
    let mut out = Vec::new();
    for (&symbol, (import, name)) in bindings.iter().filter(|(_, (_, name))| name != "*") {
        if scoping.get_resolved_references(symbol).any(is_value_read) {
            continue;
        }
        if let Some(sites) = Sites::new(cx, symbol).find() {
            out.push(ImportedSites { import: *import, name: name.clone(), sites });
        }
    }
    out
}

/// Where a type's values come from, and whether each place can be followed.
struct Sites<'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    references: Vec<NodeId>,
    /// The spans where the type is named.
    mentions: Vec<SourceSpan>,
}

impl<'c, 's, 'a> Sites<'c, 's, 'a> {
    fn new(cx: &'c Cx<'s, 'a>, symbol: SymbolId) -> Self {
        let nodes = cx.semantic.nodes();
        let references: Vec<NodeId> = cx.semantic.scoping().get_resolved_references(symbol).map(|r| r.node_id()).collect();
        let mentions = references.iter().map(|&r| nodes.kind(r).span()).collect();
        Sites { cx, references, mentions }
    }

    /// Collect local syntax as a fallback for unresolved type imports. The cross-file
    /// pass follows values whose producers are outside this module.
    fn find(&self) -> Option<Vec<Vec<LiteralField>>> {
        let mut out = Vec::new();
        for &reference in &self.references {
            let Some((position, whole)) = self.position(reference) else {
                if self.cx.ancestors(reference).any(|(_, k)| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_))) {
                    return None;
                }
                continue;
            };
            for value in self.values(position)? {
                if !self.site(value, whole, &mut out) {
                    continue;
                }
            }
        }
        Some(out)
    }

    /// The node whose values the mention types, and whether the type is all of that value's type
    /// rather than a member of a union or an intersection. `Promise<T>` passes the type through.
    fn position(&self, reference: NodeId) -> Option<(NodeId, bool)> {
        let nodes = self.cx.semantic.nodes();
        let mut whole = true;
        let mut child = nodes.kind(reference).span();
        for (id, kind) in self.cx.ancestors(reference) {
            match kind {
                AstKind::TSTypeReference(r) if r.type_name.span().contains_inclusive(child) => {}
                AstKind::TSTypeParameterInstantiation(i) if i.params.len() == 1 => match self.cx.parent(id).1 {
                    AstKind::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "Promise") => {}
                    _ => return None,
                },
                AstKind::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "Promise") => {}
                AstKind::TSUnionType(u) => {
                    let nullish = |t: &TSType| matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_));
                    whole &= u.types.iter().all(|t| t.span() == child || nullish(t));
                }
                AstKind::TSIntersectionType(_) => whole = false,
                AstKind::TSParenthesizedType(_) => {}
                AstKind::TSTypeAnnotation(_) => {
                    let (owner, kind) = self.cx.parent(id);
                    let typed = matches!(
                        kind,
                        AstKind::Function(_)
                            | AstKind::ArrowFunctionExpression(_)
                            | AstKind::VariableDeclarator(_)
                            | AstKind::FormalParameter(_)
                    );
                    return typed.then_some((owner, whole));
                }
                AstKind::TSSatisfiesExpression(_) => return Some((id, whole)),
                _ => return None,
            }
            child = kind.span();
        }
        None
    }

    /// The expressions whose values a position types.
    fn values(&self, position: NodeId) -> Option<Vec<&'a Expression<'a>>> {
        let cx = self.cx;
        match cx.semantic.nodes().kind(position) {
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => Some(returns(cx, position)),
            AstKind::VariableDeclarator(d) => {
                let mut values: Vec<&Expression> = d.init.iter().collect();
                let symbol = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get())?;
                for reference in cx.semantic.scoping().get_resolved_references(symbol).filter(|r| r.is_write()) {
                    match identifier_write(cx, reference.node_id()).1 {
                        Written::Value(e) => values.push(e),
                        _ => return None,
                    }
                }
                Some(values)
            }
            AstKind::FormalParameter(p) => {
                let (function, kind) =
                    cx.ancestors(position).find(|(_, k)| matches!(k, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)))?;
                let params = match kind {
                    AstKind::Function(f) => &f.params,
                    AstKind::ArrowFunctionExpression(f) => &f.params,
                    _ => return None,
                };
                let index = params.items.iter().position(|item| item.span == p.span)?;
                let mut values: Vec<&Expression> = p.initializer.iter().map(|e| &**e).collect();
                for call in cx.function_symbol(function).and_then(|s| cx.only_calls(s)).unwrap_or_default() {
                    if call.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_))) {
                        return None;
                    }
                    values.extend(call.arguments.get(index).and_then(Argument::as_expression));
                }
                Some(values)
            }
            AstKind::TSSatisfiesExpression(s) => Some(vec![&s.expression]),
            _ => None,
        }
    }

    /// Adds the literals `e` builds; false when `e` may be a value of the type built elsewhere.
    fn site(&self, e: &'a Expression<'a>, whole: bool, out: &mut Vec<Vec<LiteralField>>) -> bool {
        match e {
            Expression::ParenthesizedExpression(p) => self.site(&p.expression, whole, out),
            Expression::AwaitExpression(a) => self.site(&a.argument, whole, out),
            Expression::TSNonNullExpression(n) => self.site(&n.expression, whole, out),
            Expression::TSSatisfiesExpression(s) => self.site(&s.expression, whole, out),
            Expression::ConditionalExpression(c) => self.site(&c.consequent, whole, out) && self.site(&c.alternate, whole, out),
            Expression::LogicalExpression(l) => self.site(&l.left, whole, out) && self.site(&l.right, whole, out),
            Expression::ObjectExpression(o) => {
                out.push(self.fields(o));
                true
            }
            Expression::TSAsExpression(_) | Expression::TSTypeAssertion(_) => false,
            e if nullish(self.cx, e) => true,
            // In a union or an intersection the literals are the type's sites; other values belong to the other members.
            e => self.carries(e) || !whole,
        }
    }

    /// An object literal's fields, in order.
    fn fields(&self, o: &'a ObjectExpression<'a>) -> Vec<LiteralField> {
        let field = |property: &'a ObjectPropertyKind<'a>| match property {
            ObjectPropertyKind::ObjectProperty(p) => match key_name(&p.key) {
                Some(name) => LiteralField::Named(name.to_string(), built(self.cx, &p.value)),
                None => LiteralField::Computed,
            },
            ObjectPropertyKind::SpreadProperty(s) => LiteralField::Spread { copies: self.carries(&s.argument) },
            ObjectPropertyKind::MethodProperty(m) => {
                key_name(&m.key).map_or(LiteralField::Computed, |name| LiteralField::Named(name.to_string(), Built::Any))
            }
        };
        o.properties.iter().map(field).collect()
    }

    /// `e` is a value the type's own mentions already account for: a binding or parameter declared
    /// as the type, or a call of a function of the file declared to return it.
    fn carries(&self, e: &Expression) -> bool {
        let cx = self.cx;
        let nodes = cx.semantic.nodes();
        let scoping = cx.semantic.scoping();
        let declaration = |id: &IdentifierReference| {
            id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()).map(|s| scoping.symbol_declaration(s))
        };
        match e.get_inner_expression() {
            Expression::AwaitExpression(a) => self.carries(&a.argument),
            Expression::Identifier(id) => {
                let Some(declaration) = declaration(id) else { return false };
                match nodes.kind(declaration) {
                    AstKind::VariableDeclarator(d) => match &d.type_annotation {
                        Some(t) => self.mentioned(t.span),
                        None => {
                            let constant = matches!(cx.parent(declaration).1, AstKind::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const);
                            constant && d.init.as_ref().is_some_and(|init| self.carries(init))
                        }
                    },
                    kind => {
                        let parameter = std::iter::once((declaration, kind)).chain(cx.ancestors(declaration)).find_map(|(_, k)| match k {
                            AstKind::FormalParameter(p) => Some(p),
                            _ => None,
                        });
                        parameter.and_then(|p| p.type_annotation.as_ref()).is_some_and(|t| self.mentioned(t.span))
                    }
                }
            }
            Expression::CallExpression(call) => {
                let Expression::Identifier(id) = call.callee.get_inner_expression() else { return false };
                let Some(declaration) = declaration(id) else { return false };
                let returns = match nodes.kind(declaration) {
                    AstKind::Function(f) => f.return_type.as_ref().map(|t| t.span),
                    AstKind::VariableDeclarator(d) => match d.init.as_ref().map(Expression::get_inner_expression) {
                        Some(Expression::ArrowFunctionExpression(f)) => f.return_type.as_ref().map(|t| t.span),
                        Some(Expression::FunctionExpression(f)) => f.return_type.as_ref().map(|t| t.span),
                        _ => None,
                    },
                    _ => None,
                };
                returns.is_some_and(|span| self.mentioned(span))
            }
            _ => false,
        }
    }

    fn mentioned(&self, span: SourceSpan) -> bool {
        self.mentions.iter().any(|m| span.contains_inclusive(*m))
    }
}

/// The values a function returns: each `return`'s argument, or an arrow's expression body.
fn returns<'a>(cx: &Cx<'_, 'a>, function: NodeId) -> Vec<&'a Expression<'a>> {
    let nodes = cx.semantic.nodes();
    if let AstKind::ArrowFunctionExpression(f) = nodes.kind(function)
        && let Some(e) = f.get_expression()
    {
        return vec![e];
    }
    let span = nodes.kind(function).span();
    let mut out = Vec::new();
    for node in cx.nodes().skip(function.index() + 1).take_while(|n| span.contains_inclusive(n.kind().span())) {
        if let AstKind::ReturnStatement(r) = node.kind()
            && let Some(argument) = &r.argument
            && cx.enclosing_function(node.id()) == Some(function)
        {
            out.push(argument);
        }
    }
    out
}

// Domains and values

/// `Nullable` when the type or a value admits `null` or `undefined`; `Bool` for `boolean`;
/// `Literals` for two or more string literals. Anything else is not a slot.
fn domain(cx: &Cx, draft: &Draft) -> Option<SlotDomain> {
    let values: Vec<Written> = draft.start.iter().chain(draft.writes.iter().map(|(_, w)| w)).copied().collect();
    let annotation = draft.annotation.map(unparenthesized);
    let nullish_value = values.iter().any(|w| match w {
        Written::Undefined => true,
        Written::Value(e) => nullish(cx, e),
        Written::Unknown => false,
    });
    if draft.optional || annotation.is_some_and(admits_nullish) || nullish_value {
        return Some(SlotDomain::Nullable);
    }
    match annotation {
        Some(TSType::TSBooleanKeyword(_)) => return Some(SlotDomain::Bool),
        Some(t) => return string_literals(t).filter(|l| l.len() >= 2).map(|l| SlotDomain::Literals(l.into_iter().collect())),
        None => {}
    }
    let expressions: Vec<&Expression> =
        values.iter().filter_map(|w| if let Written::Value(e) = w { Some(e.get_inner_expression()) } else { None }).collect();
    if expressions.is_empty() || expressions.len() < values.len() {
        return None;
    }
    if expressions.iter().any(|e| matches!(e, Expression::BooleanLiteral(_))) && expressions.iter().all(|e| is_boolean(e)) {
        return Some(SlotDomain::Bool);
    }
    let literals: Option<BTreeSet<String>> = expressions.iter().map(|e| string_value(e)).collect();
    literals.filter(|l| l.len() >= 2).map(|l| SlotDomain::Literals(l.into_iter().collect()))
}

fn unparenthesized<'a>(t: &'a TSType<'a>) -> &'a TSType<'a> {
    match t {
        TSType::TSParenthesizedType(p) => unparenthesized(&p.type_annotation),
        t => t,
    }
}

fn admits_nullish(t: &TSType) -> bool {
    match unparenthesized(t) {
        TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_) | TSType::TSVoidKeyword(_) => true,
        TSType::TSUnionType(u) => u.types.iter().any(admits_nullish),
        _ => false,
    }
}

/// The members of a union of string literal types.
fn string_literals(t: &TSType) -> Option<BTreeSet<String>> {
    let types: Vec<&TSType> = match unparenthesized(t) {
        TSType::TSUnionType(u) => u.types.iter().collect(),
        t => vec![t],
    };
    types
        .into_iter()
        .map(|t| match unparenthesized(t) {
            TSType::TSLiteralType(l) => match &l.literal {
                TSLiteral::StringLiteral(s) => s.value.as_str().map(String::from),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn string_value(e: &Expression) -> Option<String> {
    match e {
        Expression::StringLiteral(s) => s.value.as_str().map(String::from),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            t.quasis.first().and_then(|q| q.value.cooked).and_then(|c| c.as_str().map(String::from))
        }
        _ => None,
    }
}

/// An expression whose value is a boolean.
fn is_boolean(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::BooleanLiteral(_) => true,
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::LogicalNot,
        Expression::BinaryExpression(b) => b.operator.is_compare() || b.operator.is_equality() || b.operator.is_relational(),
        _ => false,
    }
}

fn nullish(cx: &Cx, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined" && is_global(cx, id),
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void,
        _ => false,
    }
}

fn is_global(cx: &Cx, id: &IdentifierReference) -> bool {
    id.reference_id.get().is_none_or(|r| cx.semantic.scoping().get_reference(r).symbol_id().is_none())
}

/// What a write stores, abstracted to the slot's domain.
fn value(cx: &Cx, written: Written, domain: &SlotDomain) -> SlotValue {
    let e = match written {
        Written::Undefined if *domain == SlotDomain::Nullable => return SlotValue::Null,
        Written::Undefined | Written::Unknown => return SlotValue::Any,
        Written::Value(e) => e,
    };
    match domain {
        SlotDomain::Bool => match e.get_inner_expression() {
            Expression::BooleanLiteral(b) if b.value => SlotValue::True,
            Expression::BooleanLiteral(_) => SlotValue::False,
            _ => SlotValue::Any,
        },
        SlotDomain::Literals(literals) => {
            let literal = string_value(e.get_inner_expression());
            literal.and_then(|l| literals.iter().position(|x| *x == l)).map_or(SlotValue::Any, SlotValue::Literal)
        }
        SlotDomain::Nullable => presence(cx, e, &mut BTreeSet::new()),
    }
}

/// A field's value as every domain reads it: `value` of each domain agrees with it.
fn built(cx: &Cx, e: &Expression) -> Built {
    if nullish(cx, e) {
        return Built::Nothing;
    }
    let inner = e.get_inner_expression();
    if let Expression::BooleanLiteral(b) = inner {
        return if b.value { Built::True } else { Built::False };
    }
    match (string_value(inner), presence(cx, e, &mut BTreeSet::new())) {
        (Some(text), _) => Built::Text(text),
        (None, SlotValue::Null) => Built::Nothing,
        (None, SlotValue::Set) => Built::Set,
        (None, _) => Built::Any,
    }
}

/// `Null` for nothing, `Set` for a value that cannot be `null` or `undefined`, `Any` when the code
/// does not say.
fn presence(cx: &Cx, e: &Expression, seen: &mut BTreeSet<SymbolId>) -> SlotValue {
    if nullish(cx, e) {
        return SlotValue::Null;
    }
    if let Expression::TSNonNullExpression(_) = e {
        return SlotValue::Set;
    }
    match e.get_inner_expression() {
        Expression::BooleanLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::TemplateLiteral(_)
        | Expression::ObjectExpression(_)
        | Expression::ArrayExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::FunctionExpression(_)
        | Expression::ClassExpression(_)
        | Expression::NewExpression(_)
        | Expression::JSXElement(_)
        | Expression::JSXFragment(_)
        | Expression::BinaryExpression(_) => SlotValue::Set,
        Expression::UnaryExpression(u) if u.operator != UnaryOperator::Void => SlotValue::Set,
        Expression::ConditionalExpression(c) => {
            let (a, b) = (presence(cx, &c.consequent, seen), presence(cx, &c.alternate, seen));
            if a == b { a } else { SlotValue::Any }
        }
        Expression::LogicalExpression(l) if l.operator != LogicalOperator::And => {
            if presence(cx, &l.right, seen) == SlotValue::Set {
                SlotValue::Set
            } else {
                SlotValue::Any
            }
        }
        Expression::Identifier(id) => declared_presence(cx, id, seen),
        _ => SlotValue::Any,
    }
}

/// A binding's presence from its declaration: a `const`'s initializer, or a type without `null`.
fn declared_presence(cx: &Cx, id: &IdentifierReference, seen: &mut BTreeSet<SymbolId>) -> SlotValue {
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return SlotValue::Any };
    if !seen.insert(symbol) {
        return SlotValue::Any;
    }
    let declaration = scoping.symbol_declaration(symbol);
    let declared = |t: &TSTypeAnnotation| if never_nullish(&t.type_annotation) { SlotValue::Set } else { SlotValue::Any };
    let value = match cx.semantic.nodes().kind(declaration) {
        AstKind::VariableDeclarator(d) => {
            let constant = matches!(cx.parent(declaration).1, AstKind::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const);
            match (&d.type_annotation, &d.init) {
                (Some(t), _) => declared(t),
                (None, Some(init)) if constant => presence(cx, init, seen),
                _ => SlotValue::Any,
            }
        }
        AstKind::FormalParameter(p) if !p.optional && p.initializer.is_none() => {
            p.type_annotation.as_deref().map_or(SlotValue::Any, declared)
        }
        _ => SlotValue::Any,
    };
    seen.remove(&symbol);
    value
}

/// A type whose values are never `null` or `undefined`: a primitive keyword, a literal, an array,
/// a tuple, a function or an object literal type. A name may stand for anything, `unknown` included.
fn never_nullish(t: &TSType) -> bool {
    match unparenthesized(t) {
        TSType::TSStringKeyword(_)
        | TSType::TSNumberKeyword(_)
        | TSType::TSBooleanKeyword(_)
        | TSType::TSBigIntKeyword(_)
        | TSType::TSSymbolKeyword(_)
        | TSType::TSObjectKeyword(_)
        | TSType::TSLiteralType(_)
        | TSType::TSTemplateLiteralType(_)
        | TSType::TSArrayType(_)
        | TSType::TSTupleType(_)
        | TSType::TSFunctionType(_)
        | TSType::TSTypeLiteral(_) => true,
        TSType::TSUnionType(u) => u.types.iter().all(never_nullish),
        _ => false,
    }
}

/// The type as written without `null` and `undefined`, or what the domain says.
fn type_text(cx: &Cx, annotation: Option<&TSType>, domain: &SlotDomain) -> String {
    match domain {
        SlotDomain::Bool => "boolean".to_string(),
        SlotDomain::Literals(literals) => literals.iter().map(|l| format!("'{l}'")).collect::<Vec<_>>().join(" | "),
        SlotDomain::Nullable => {
            let Some(t) = annotation.map(unparenthesized) else { return "unknown".to_string() };
            let members: Vec<&str> = match t {
                TSType::TSUnionType(u) => u
                    .types
                    .iter()
                    .filter(|t| !matches!(t, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_) | TSType::TSVoidKeyword(_)))
                    .map(|t| t.span().source_text(cx.text()))
                    .collect(),
                t => vec![t.span().source_text(cx.text())],
            };
            let text = members.join(" | ").split_whitespace().collect::<Vec<_>>().join(" ");
            if text.is_empty() { "unknown".to_string() } else { text }
        }
    }
}

// Batches

/// The machine of `drafts`, with the batches each function writing them makes; `None` without two
/// slots. A class's constructor gives the start states instead of batches.
fn build<'a>(
    cx: &Cx<'_, 'a>,
    kind: MachineKind,
    name: String,
    anchor: String,
    span: SourceSpan,
    drafts: Vec<Draft<'a>>,
    constructor: Option<NodeId>,
) -> Option<StateMachine> {
    let kept: Vec<(Draft, SlotDomain)> = drafts.into_iter().filter_map(|d| domain(cx, &d).map(|domain| (d, domain))).collect();
    if kept.len() < 2 {
        return None;
    }
    let nodes = cx.semantic.nodes();
    let mut ops: BTreeMap<NodeId, Vec<Op>> = BTreeMap::new();
    for (slot, (draft, domain)) in kept.iter().enumerate() {
        for &(node, w) in &draft.writes {
            ops.entry(node).or_default().push((slot, value(cx, w, domain)));
        }
    }
    let initial: Vec<Vec<SlotValue>> = kept.iter().map(|(d, domain)| d.start.iter().map(|&w| value(cx, w, domain)).collect()).collect();
    let root = cx.nodes().next().map(|n| n.id());
    let sources: BTreeMap<NodeId, NodeId> = ops.keys().filter_map(|&node| Some((node, cx.enclosing_function(node).or(root)?))).collect();
    let mut spans: Vec<(SourceSpan, NodeId)> = ops.keys().map(|&n| (nodes.kind(n).span(), n)).collect();
    spans.sort_unstable_by_key(|(s, n)| (s.start, *n));
    let mut batches: BTreeSet<State> = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut coarse = false;
    let mut start = initial.clone();
    let mut constructed = Vec::new();
    let ctor_exposes = constructor.is_some_and(|c| constructor_exposes_this(cx, c));
    for source in sources.values().copied().collect::<BTreeSet<_>>() {
        let initializing = Some(source) == constructor;
        let mut walk = Walk {
            cx,
            ops: &ops,
            spans: &spans,
            sources: &sources,
            source,
            breaks: !initializing || ctor_exposes,
            batches: BTreeSet::new(),
            visited: BTreeSet::new(),
        };
        let ends = walk.run();
        visited.extend(walk.visited);
        if initializing && !ctor_exposes {
            for end in &ends {
                let mut state: Vec<_> = initial.iter().map(|values| values.first().copied().unwrap_or(SlotValue::Any)).collect();
                for &(s, v) in end {
                    state[s] = v;
                }
                constructed.push(state);
            }
            for (slot, values) in start.iter_mut().enumerate() {
                values.clear();
                for end in &ends {
                    match end.iter().find(|op| op.0 == slot) {
                        Some(op) => values.push(op.1),
                        None => values.extend(&initial[slot]),
                    }
                }
                if ends.is_empty() {
                    values.extend(&initial[slot]);
                }
            }
        } else {
            for batch in walk.batches.into_iter().chain(ends).filter(|b| !b.is_empty()) {
                batches.insert(batch);
            }
        }
    }
    for (node, list) in &ops {
        if !visited.contains(node) {
            coarse = true;
            for &op in list {
                batches.insert(vec![op]);
            }
        }
    }
    let slots = kept
        .iter()
        .zip(start)
        .map(|((d, domain), start)| StateSlot {
            name: d.name.clone(),
            domain: domain.clone(),
            start: start.into_iter().collect::<BTreeSet<_>>().into_iter().collect(),
            type_text: type_text(cx, d.annotation, domain),
            span: cx.span(d.span.start, d.span.end),
            open: d.open,
        })
        .collect();
    let batches = batches.into_iter().map(|writes| Batch { writes }).collect();
    Some(StateMachine { kind, name, anchor, span: cx.span(span.start, span.end), slots, batches, constructed, coarse })
}

/// Whether a constructor reads or passes `this` anywhere other than a plain `this.field = value` write.
fn constructor_exposes_this(cx: &Cx, constructor: NodeId) -> bool {
    let nodes = cx.semantic.nodes();
    let span = nodes.kind(constructor).span();
    for node in cx.nodes().skip(constructor.index() + 1).take_while(|n| span.contains_inclusive(n.kind().span())) {
        if !matches!(node.kind(), AstKind::ThisExpression(_)) || cx.enclosing_function(node.id()) != Some(constructor) {
            continue;
        }
        let (parent, kind) = cx.parent(node.id());
        let plain_field = matches!(kind, AstKind::StaticMemberExpression(_) | AstKind::PrivateFieldExpression(_));
        if plain_field
            && let (_, AstKind::AssignmentExpression(a)) = cx.parent(parent)
            && a.operator == AssignmentOperator::Assign
            && a.left.span() == nodes.kind(parent).span()
        {
            continue;
        }
        return true;
    }
    false
}

/// Where control goes after a statement: on, or out through a `return`, a throw, a `break` or a
/// `continue`, with the writes each path has made since its batch began.
#[derive(Default)]
struct Flow {
    next: Paths,
    returned: Paths,
    thrown: Paths,
    broke: Paths,
    continued: Paths,
}

impl Flow {
    fn next(next: Paths) -> Self {
        Flow { next, ..Flow::default() }
    }

    /// Takes `other`'s ways out, leaving its `next` to the caller.
    fn absorb(&mut self, other: &mut Flow) {
        self.returned.append(&mut other.returned);
        self.thrown.append(&mut other.thrown);
        self.broke.append(&mut other.broke);
        self.continued.append(&mut other.continued);
    }
}

/// One function's walk.
struct Walk<'w, 'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    ops: &'w BTreeMap<NodeId, Vec<Op>>,
    /// Write nodes by position, for the parts the walk does not follow.
    spans: &'w [(SourceSpan, NodeId)],
    /// Per write node, the function it runs in.
    sources: &'w BTreeMap<NodeId, NodeId>,
    source: NodeId,
    /// A call may run code that reads the slots, so it ends the batch.
    breaks: bool,
    batches: BTreeSet<State>,
    visited: BTreeSet<NodeId>,
}

impl<'w, 'c, 's, 'a> Walk<'w, 'c, 's, 'a> {
    /// The states the source's paths end in.
    fn run(&mut self) -> Paths {
        let start = Paths::from([State::new()]);
        let mut flow = match self.cx.semantic.nodes().kind(self.source) {
            AstKind::Function(f) => f.body.as_ref().map_or_else(Flow::default, |b| self.statements(&b.statements, start)),
            AstKind::ArrowFunctionExpression(f) => match f.get_expression() {
                Some(e) => {
                    let mut thrown = Paths::new();
                    let next = self.expression(e, start, &mut thrown);
                    Flow { next, thrown, ..Flow::default() }
                }
                None => match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => self.statements(&b.statements, start),
                    _ => Flow::default(),
                },
            },
            AstKind::Program(p) => self.statements(&p.body, start),
            _ => Flow::default(),
        };
        let mut ends = std::mem::take(&mut flow.next);
        ends.append(&mut flow.returned);
        ends.append(&mut flow.thrown);
        ends
    }

    fn union(&mut self, mut a: Paths, mut b: Paths) -> Paths {
        // A branch choosing either side of one binary domain writes a don't-care, even in a long chain.
        if a.len() == 1 && b.len() == 1 {
            let (left, right) = (a.first().unwrap(), b.first().unwrap());
            if left.len() == right.len() {
                let mut different = left.iter().zip(right).enumerate().filter(|(_, pair)| pair.0 != pair.1);
                if let Some((i, (&(slot, x), &(other, y)))) = different.next()
                    && slot == other
                    && different.next().is_none()
                    && matches!((x.min(y), x.max(y)), (SlotValue::False, SlotValue::True) | (SlotValue::Null, SlotValue::Set))
                {
                    let mut joined = left.clone();
                    joined[i].1 = SlotValue::Any;
                    return Paths::from([joined]);
                }
            }
        }
        a.append(&mut b);
        a
    }

    /// Ends every path's batch: other code may now read the slots.
    fn commit(&mut self, paths: Paths) -> Paths {
        if paths.is_empty() {
            return paths;
        }
        self.batches.extend(paths.into_iter().filter(|s| !s.is_empty()));
        Paths::from([State::new()])
    }

    fn write(&mut self, node: NodeId, paths: Paths) -> Paths {
        let Some(ops) = self.ops.get(&node) else { return paths };
        if paths.is_empty() {
            return paths;
        }
        self.visited.insert(node);
        paths
            .into_iter()
            .map(|mut state| {
                for &(slot, value) in ops {
                    match state.binary_search_by_key(&slot, |op| op.0) {
                        Ok(i) => state[i].1 = value,
                        Err(i) => state.insert(i, (slot, value)),
                    }
                }
                state
            })
            .collect()
    }

    /// A part the walk does not follow: each of its writes is a batch of its own.
    fn opaque(&mut self, span: SourceSpan, paths: Paths) -> Paths {
        if paths.is_empty() {
            return paths;
        }
        let paths = self.commit(paths);
        let first = self.spans.partition_point(|(s, _)| s.start < span.start);
        for &(at, node) in &self.spans[first..] {
            if at.start > span.end {
                break;
            }
            if span.contains_inclusive(at) && self.sources.get(&node) == Some(&self.source) {
                self.visited.insert(node);
                self.batches.extend(self.ops[&node].iter().map(|&op| vec![op]));
            }
        }
        paths
    }

    fn statements(&mut self, statements: &'a [Statement<'a>], paths: Paths) -> Flow {
        let mut flow = Flow::default();
        let mut paths = paths;
        for statement in statements {
            let mut f = self.statement(statement, paths);
            paths = std::mem::take(&mut f.next);
            flow.absorb(&mut f);
        }
        flow.next = paths;
        flow
    }

    fn statement(&mut self, statement: &'a Statement<'a>, paths: Paths) -> Flow {
        let mut thrown = Paths::new();
        let mut flow = match statement {
            Statement::BlockStatement(b) => self.statements(&b.body, paths),
            Statement::ExpressionStatement(s) => Flow::next(self.expression(&s.expression, paths, &mut thrown)),
            Statement::VariableDeclaration(d) => Flow::next(self.declaration(d, paths, &mut thrown)),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(d) => Flow::next(self.declaration(d, paths, &mut thrown)),
                _ => Flow::next(paths),
            },
            Statement::ExportDefaultDeclaration(e) => Flow::next(self.opaque(e.span, paths)),
            Statement::IfStatement(s) => {
                let tested = self.expression(&s.test, paths, &mut thrown);
                let mut yes = self.statement(&s.consequent, tested.clone());
                let mut no = match &s.alternate {
                    Some(alternate) => self.statement(alternate, tested),
                    None => Flow::next(tested),
                };
                let next = self.union(std::mem::take(&mut yes.next), std::mem::take(&mut no.next));
                let mut flow = Flow::next(next);
                flow.absorb(&mut yes);
                flow.absorb(&mut no);
                flow
            }
            Statement::ReturnStatement(r) => {
                let paths = match &r.argument {
                    Some(argument) => self.expression(argument, paths, &mut thrown),
                    None => paths,
                };
                Flow { returned: paths, ..Flow::default() }
            }
            Statement::ThrowStatement(t) => {
                let paths = self.expression(&t.argument, paths, &mut thrown);
                Flow { thrown: paths, ..Flow::default() }
            }
            Statement::BreakStatement(b) if b.label.is_none() => Flow { broke: paths, ..Flow::default() },
            Statement::ContinueStatement(c) if c.label.is_none() => Flow { continued: paths, ..Flow::default() },
            // A labeled jump only stands inside a labeled statement, which the walk does not follow.
            Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
                self.commit(paths);
                Flow::default()
            }
            Statement::WhileStatement(w) => self.repeat(paths, Some(&w.test), &w.body, None, false),
            Statement::DoWhileStatement(w) => self.repeat(paths, Some(&w.test), &w.body, None, true),
            Statement::ForStatement(f) => {
                let paths = match &f.init {
                    Some(ForStatementInit::VariableDeclaration(d)) => self.declaration(d, paths, &mut thrown),
                    Some(init) => match init.as_expression() {
                        Some(e) => self.expression(e, paths, &mut thrown),
                        None => paths,
                    },
                    None => paths,
                };
                self.repeat(paths, f.test.as_ref(), &f.body, f.update.as_ref(), false)
            }
            Statement::ForInStatement(f) => {
                let paths = self.expression(&f.right, paths, &mut thrown);
                self.repeat(paths, None, &f.body, None, false)
            }
            Statement::ForOfStatement(f) => {
                let mut paths = self.expression(&f.right, paths, &mut thrown);
                if f.r#await {
                    paths = self.commit(paths);
                }
                self.repeat(paths, None, &f.body, None, false)
            }
            Statement::SwitchStatement(s) => self.switch(s, paths, &mut thrown),
            Statement::TryStatement(t) => self.attempt(t, paths),
            Statement::LabeledStatement(l) => Flow::next(self.opaque(l.span, paths)),
            Statement::WithStatement(w) => Flow::next(self.opaque(w.span, paths)),
            _ => Flow::next(paths),
        };
        flow.thrown.append(&mut thrown);
        flow
    }

    fn declaration(&mut self, d: &'a VariableDeclaration<'a>, paths: Paths, thrown: &mut Paths) -> Paths {
        let mut paths = paths;
        for declarator in &d.declarations {
            if let Some(init) = &declarator.init {
                paths = self.expression(init, paths, thrown);
            }
        }
        paths
    }

    /// A loop, run to a fixed point: each pass may start from any state an earlier pass left.
    fn repeat(
        &mut self,
        entry: Paths,
        test: Option<&'a Expression<'a>>,
        body: &'a Statement<'a>,
        update: Option<&'a Expression<'a>>,
        body_first: bool,
    ) -> Flow {
        let mut flow = Flow::default();
        let mut head = entry;
        let mut exit = Paths::new();
        let mut first = true;
        loop {
            let mut thrown = Paths::new();
            let entering = match test {
                _ if body_first && first => head.clone(),
                Some(test) => self.expression(test, head.clone(), &mut thrown),
                None => head.clone(),
            };
            if !(body_first && first) {
                exit.extend(entering.iter().cloned());
            }
            first = false;
            let mut pass = self.statement(body, entering);
            let mut back = std::mem::take(&mut pass.next);
            back.append(&mut pass.continued);
            exit.append(&mut pass.broke);
            flow.absorb(&mut pass);
            if let Some(update) = update {
                back = self.expression(update, back, &mut thrown);
            }
            flow.thrown.append(&mut thrown);
            if back.is_subset(&head) {
                if body_first {
                    // A `do … while` leaves after the body, through its test.
                    let mut thrown = Paths::new();
                    let tested = match test {
                        Some(test) => self.expression(test, back, &mut thrown),
                        None => back,
                    };
                    exit.extend(tested);
                    flow.thrown.append(&mut thrown);
                }
                break;
            }
            head = self.union(head, back);
        }
        flow.next = exit;
        flow
    }

    fn switch(&mut self, s: &'a SwitchStatement<'a>, paths: Paths, thrown: &mut Paths) -> Flow {
        let mut tested = self.expression(&s.discriminant, paths, thrown);
        for case in &s.cases {
            if let Some(test) = &case.test {
                tested = self.expression(test, tested, thrown);
            }
        }
        let mut flow = Flow::default();
        let mut exit = if s.cases.iter().any(|c| c.test.is_none()) { Paths::new() } else { tested.clone() };
        let mut falling = Paths::new();
        for case in &s.cases {
            let entry = self.union(tested.clone(), falling);
            let mut f = self.statements(&case.consequent, entry);
            falling = std::mem::take(&mut f.next);
            exit.append(&mut f.broke);
            flow.absorb(&mut f);
        }
        exit.append(&mut falling);
        flow.next = exit;
        flow
    }

    /// `try`: the `catch` starts at a throwing operation; the `finally` runs on every way out.
    fn attempt(&mut self, t: &'a TryStatement<'a>, paths: Paths) -> Flow {
        let mut tried = self.statements(&t.block.body, paths);
        let mut flow = Flow::next(std::mem::take(&mut tried.next));
        flow.returned.append(&mut tried.returned);
        flow.broke.append(&mut tried.broke);
        flow.continued.append(&mut tried.continued);
        match &t.handler {
            Some(handler) => {
                let entry = std::mem::take(&mut tried.thrown);
                let mut caught = self.statements(&handler.body.body, entry);
                // Keep exceptional completion identifiable separately from the normal return.
                flow.next.append(&mut caught.next);
                flow.absorb(&mut caught);
            }
            None => flow.thrown.append(&mut tried.thrown),
        }
        let Some(finalizer) = &t.finalizer else { return flow };
        let mut out = Flow::default();
        let ways = [
            std::mem::take(&mut flow.next),
            std::mem::take(&mut flow.returned),
            std::mem::take(&mut flow.thrown),
            std::mem::take(&mut flow.broke),
            std::mem::take(&mut flow.continued),
        ];
        for (way, paths) in ways.into_iter().enumerate() {
            if paths.is_empty() {
                continue;
            }
            let mut f = self.statements(&finalizer.body, paths);
            let mut on = std::mem::take(&mut f.next);
            out.absorb(&mut f);
            let into = match way {
                0 => &mut out.next,
                1 => &mut out.returned,
                2 => &mut out.thrown,
                3 => &mut out.broke,
                _ => &mut out.continued,
            };
            into.append(&mut on);
        }
        out
    }

    fn expression(&mut self, e: &'a Expression<'a>, paths: Paths, thrown: &mut Paths) -> Paths {
        if paths.is_empty() {
            return paths;
        }
        match e {
            Expression::ParenthesizedExpression(p) => self.expression(&p.expression, paths, thrown),
            Expression::TSAsExpression(x) => self.expression(&x.expression, paths, thrown),
            Expression::TSSatisfiesExpression(x) => self.expression(&x.expression, paths, thrown),
            Expression::TSNonNullExpression(x) => self.expression(&x.expression, paths, thrown),
            Expression::TSTypeAssertion(x) => self.expression(&x.expression, paths, thrown),
            Expression::TSInstantiationExpression(x) => self.expression(&x.expression, paths, thrown),
            Expression::ConditionalExpression(c) => {
                let tested = self.expression(&c.test, paths, thrown);
                let yes = self.expression(&c.consequent, tested.clone(), thrown);
                let no = self.expression(&c.alternate, tested, thrown);
                self.union(yes, no)
            }
            Expression::LogicalExpression(l) => {
                let left = self.expression(&l.left, paths, thrown);
                let right = self.expression(&l.right, left.clone(), thrown);
                self.union(left, right)
            }
            Expression::SequenceExpression(s) => s.expressions.iter().fold(paths, |p, e| self.expression(e, p, thrown)),
            Expression::AssignmentExpression(a) => {
                let paths = match a.left.as_simple_assignment_target().and_then(SimpleAssignmentTarget::as_member_expression) {
                    Some(m) => self.member(m, paths, thrown),
                    None => paths,
                };
                if a.operator.is_logical() {
                    let assigned = self.expression(&a.right, paths.clone(), thrown);
                    let assigned = self.write(a.node_id(), assigned);
                    self.union(paths, assigned)
                } else {
                    let paths = self.expression(&a.right, paths, thrown);
                    self.write(a.node_id(), paths)
                }
            }
            Expression::UpdateExpression(u) => {
                let paths = match u.argument.as_member_expression() {
                    Some(m) => self.member(m, paths, thrown),
                    None => paths,
                };
                self.write(u.node_id(), paths)
            }
            Expression::UnaryExpression(u) => {
                let paths = self.expression(&u.argument, paths, thrown);
                self.write(u.node_id(), paths)
            }
            Expression::BinaryExpression(b) => {
                let paths = self.expression(&b.left, paths, thrown);
                self.expression(&b.right, paths, thrown)
            }
            Expression::PrivateInExpression(p) => self.expression(&p.right, paths, thrown),
            Expression::CallExpression(c) => {
                let paths = self.callee(&c.callee, paths, thrown);
                self.call(c.node_id(), &c.callee, &c.arguments, paths, thrown)
            }
            Expression::NewExpression(n) => {
                let paths = self.callee(&n.callee, paths, thrown);
                self.call(n.node_id(), &n.callee, &n.arguments, paths, thrown)
            }
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::CallExpression(call) => {
                    let before = self.callee(&call.callee, paths, thrown);
                    let called = self.call(call.node_id(), &call.callee, &call.arguments, before.clone(), thrown);
                    self.union(before, called)
                }
                ChainElement::TSNonNullExpression(n) => self.expression(&n.expression, paths, thrown),
                element => match element.as_member_expression() {
                    Some(m) => self.read_member(m, paths, thrown),
                    None => self.opaque(c.span, paths),
                },
            },
            Expression::AwaitExpression(a) => {
                let paths = self.expression(&a.argument, paths, thrown);
                thrown.extend(paths.iter().cloned());
                self.commit(paths)
            }
            Expression::YieldExpression(y) => {
                let paths = match &y.argument {
                    Some(argument) => self.expression(argument, paths, thrown),
                    None => paths,
                };
                self.commit(paths)
            }
            Expression::TaggedTemplateExpression(t) => {
                let paths = self.expression(&t.tag, paths, thrown);
                let paths = t.quasi.expressions.iter().fold(paths, |p, e| self.expression(e, p, thrown));
                thrown.extend(paths.iter().cloned());
                if self.breaks { self.commit(paths) } else { paths }
            }
            Expression::TemplateLiteral(t) => t.expressions.iter().fold(paths, |p, e| self.expression(e, p, thrown)),
            Expression::ArrayExpression(a) => a.elements.iter().fold(paths, |p, element| match element {
                ArrayExpressionElement::SpreadElement(s) => self.expression(&s.argument, p, thrown),
                element => match element.as_expression() {
                    Some(e) => self.expression(e, p, thrown),
                    None => p,
                },
            }),
            Expression::ObjectExpression(o) => o.properties.iter().fold(paths, |p, property| match property {
                ObjectPropertyKind::ObjectProperty(property) => {
                    let p = match property.key.as_expression() {
                        Some(key) => self.expression(key, p, thrown),
                        None => p,
                    };
                    self.expression(&property.value, p, thrown)
                }
                ObjectPropertyKind::SpreadProperty(s) => self.expression(&s.argument, p, thrown),
                ObjectPropertyKind::MethodProperty(_) => p,
            }),
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) | Expression::ClassExpression(_) => paths,
            e => match e.as_member_expression() {
                Some(m) => self.read_member(m, paths, thrown),
                None if e.is_literal() || matches!(e, Expression::Identifier(_) | Expression::ThisExpression(_) | Expression::Super(_)) => {
                    paths
                }
                None => self.opaque(e.span(), paths),
            },
        }
    }

    fn member(&mut self, m: &'a MemberExpression<'a>, paths: Paths, thrown: &mut Paths) -> Paths {
        let paths = self.expression(m.object(), paths, thrown);
        match m {
            MemberExpression::ComputedMemberExpression(c) => self.expression(&c.expression, paths, thrown),
            _ => paths,
        }
    }

    /// Evaluating a property can run a getter before the next write or transfer control to a handler.
    fn read_member(&mut self, m: &'a MemberExpression<'a>, paths: Paths, thrown: &mut Paths) -> Paths {
        let paths = self.member(m, paths, thrown);
        if self.breaks && !matches!(m, MemberExpression::PrivateFieldExpression(_)) {
            thrown.extend(paths.iter().cloned());
            return self.commit(paths);
        }
        paths
    }

    /// The part of a callee evaluated before the arguments: a method's object.
    fn callee(&mut self, callee: &'a Expression<'a>, paths: Paths, thrown: &mut Paths) -> Paths {
        match callee.as_member_expression() {
            Some(m) => self.member(m, paths, thrown),
            None => self.expression(callee, paths, thrown),
        }
    }

    /// A setter writes. Any other call may throw or synchronously run an observer.
    fn call(&mut self, node: NodeId, callee: &Expression, arguments: &'a [Argument<'a>], paths: Paths, thrown: &mut Paths) -> Paths {
        let paths = arguments.iter().fold(paths, |p, argument| match argument {
            Argument::SpreadElement(s) => self.expression(&s.argument, p, thrown),
            argument => match argument.as_expression() {
                Some(e) => self.expression(e, p, thrown),
                None => p,
            },
        });
        if self.ops.contains_key(&node) {
            return self.write(node, paths);
        }
        thrown.extend(paths.iter().cloned());
        if self.breaks && !inert(self.cx, node, callee, arguments) { self.commit(paths) } else { paths }
    }
}

/// Calls that cannot run the program's code: no callback is passed, and the callee is a global such
/// as `Math.max`, or a method the platform table knows of a receiver its declaration proves to be an
/// array, a string, a `Map` or a `Set`. A user object's `store.set(x)` may run subscribers.
fn inert(cx: &Cx, call: NodeId, callee: &Expression, arguments: &[Argument]) -> bool {
    const GLOBALS: &[&str] = &[
        "Math",
        "JSON",
        "Object",
        "Array",
        "Number",
        "String",
        "Boolean",
        "Date",
        "console",
        "Symbol",
        "BigInt",
        "Promise",
        "URL",
        "encodeURIComponent",
        "decodeURIComponent",
        "parseInt",
        "parseFloat",
        "isNaN",
        "isFinite",
        "structuredClone",
        "setTimeout",
        "clearTimeout",
        "setInterval",
        "clearInterval",
        "queueMicrotask",
        "requestAnimationFrame",
        "cancelAnimationFrame",
    ];
    let callback = arguments.iter().any(|a| {
        matches!(
            a.as_expression().map(Expression::get_inner_expression),
            Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
        )
    });
    let global = |e: &Expression| matches!(e.get_inner_expression(), Expression::Identifier(id) if GLOBALS.contains(&id.name.as_str()) && is_global(cx, id));
    !callback
        && match callee.get_inner_expression().as_member_expression() {
            None => global(callee),
            Some(m) if global(m.object()) => true,
            Some(m) => m.static_property_name().and_then(|n| n.as_str()).is_some_and(|name| {
                let tag = receiver_tag(cx, call, m.object());
                platform::method(tag, name).is_some_and(|row| row.of == Of::Method(tag) && row.now == 0 && row.later == 0)
            }),
        }
}

/// What the declaration of a method call's receiver says it is: a variable's, or a field's of the
/// class `this` is an instance of.
fn receiver_tag(cx: &Cx, call: NodeId, object: &Expression) -> TyTag {
    let scoping = cx.semantic.scoping();
    let (name, object) = match object.get_inner_expression() {
        Expression::Identifier(id) => {
            let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return TyTag::Unknown };
            let declaration = cx.semantic.nodes().kind(scoping.symbol_declaration(symbol));
            return declared_tag(declaration, scoping.symbol_flags(symbol).is_const_variable());
        }
        Expression::StaticMemberExpression(m) => (m.property.name.to_string(), &m.object),
        Expression::PrivateFieldExpression(m) => (format!("#{}", m.field.name), &m.object),
        _ => return TyTag::Unknown,
    };
    let (Expression::ThisExpression(_), Receiver::This(class)) = (object.get_inner_expression(), this_class(cx, call)) else {
        return TyTag::Unknown;
    };
    let AstKind::Class(class) = cx.semantic.nodes().kind(class) else { return TyTag::Unknown };
    class
        .body
        .body
        .iter()
        .find_map(|element| match element {
            ClassElement::PropertyDefinition(p) if !p.r#static && field_name(&p.key).as_ref() == Some(&name) => {
                Some(declared_tag(AstKind::PropertyDefinition(p), p.readonly))
            }
            _ => None,
        })
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::front::FilePolicy;
    use crate::model::{FileKind, JsxRuntime, RepoPath, StateMachine};
    use crate::snapshot::Snapshot;

    /// The file's one machine.
    fn machine(text: &str) -> StateMachine {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        let mut facts = crate::front::facts(&RepoPath::new("src/a.ts"), text, &file).unwrap();
        assert_eq!(facts.machines.len(), 1, "{:?}", facts.machines);
        facts.machines.remove(0)
    }

    /// Each batch as `slot=value` pairs, sorted.
    fn batches(machine: &StateMachine) -> Vec<String> {
        let write = |&(slot, value): &(usize, crate::model::SlotValue)| format!("{}={value:?}", machine.slots[slot].name);
        let mut out: Vec<String> = machine.batches.iter().map(|b| b.writes.iter().map(write).collect::<Vec<_>>().join(" ")).collect();
        out.sort();
        out
    }

    /// Two module `let`s set around `call` in a `try` whose handler resets them.
    fn around(declare: &str, call: &str) -> Vec<String> {
        let text = format!(
            "{declare}\nlet busy = false\nlet error: string | null = null\n\
            export function load(id: string) {{\n  try {{\n    busy = true\n    {call}\n    busy = false\n    error = null\n  }} catch {{\n    busy = false\n    error = 'failed'\n  }}\n}}\n"
        );
        batches(&machine(&text))
    }

    #[test]
    fn a_user_store_call_ends_the_batch_and_a_built_in_map_call_does_not() {
        let user = around("import { store } from './store'", "store.set(id)");
        assert_eq!(user, ["busy=False error=Null", "busy=False error=Set", "busy=True"]);
        let map = around("const seen = new Map<string, number>()", "seen.set(id, 1)");
        assert_eq!(map, ["busy=False error=Null", "busy=False error=Set"]);
    }

    #[test]
    fn a_thousand_paths_share_one_symbolic_product() {
        let names: Vec<String> = (0..10).map(|i| format!("s{i}")).collect();
        let lets: String = names.iter().map(|n| format!("let {n} = false\n")).collect();
        let args = names.iter().map(|n| format!("arg{n}:boolean")).collect::<Vec<_>>().join(",");
        let ifs: String = names.iter().map(|n| format!("  if (arg{n}) {n} = true\n  else {n} = false\n")).collect();
        let machine = machine(&format!("{lets}export function f({args}) {{\n{ifs}}}\n"));
        assert!(!machine.coarse);
        assert_eq!(machine.batches.len(), 1);
        assert_eq!(machine.batches[0].writes.len(), 10);
        assert!(machine.batches[0].writes.iter().all(|op| op.1 == crate::model::SlotValue::Any));
    }
}

/// A closed lexical store can change representation when every update is a contiguous,
/// complete assignment. Resolve each occurrence by symbol so shadowing and shorthand reads
/// survive the edit. The original bindings must not be live exports or used as receivers.
impl StateMachine {
    pub fn atomic_store(
        &self,
        path: &crate::model::RepoPath,
        source: &str,
        slots: &[usize],
        ty: &str,
        definition: &str,
    ) -> Option<Vec<(crate::finding::Span, String)>> {
        if !matches!(self.kind, MachineKind::Module | MachineKind::Closure) || !path.as_str().ends_with(".ts") {
            return None;
        }
        let allocator = oxc_allocator::Allocator::default();
        let parsed = super::parse(&allocator, path, source);
        let semantic = oxc_semantic::SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let nodes = semantic.nodes();
        let lines = super::local::LineIndex::new(source);
        let binding = format!("{}Value", ty);
        if source.contains(&binding) || source.contains(ty) || source.contains("eval(") {
            return None;
        }
        let mut declarations = Vec::new();
        let mut writes = Vec::new();
        let mut changes = Vec::new();
        let simple = |expr: &Expression| {
            if expr.is_literal() {
                return true;
            }
            let Expression::Identifier(id) = expr else {
                return false;
            };
            id.reference_id
                .get()
                .and_then(|r| semantic.scoping().get_reference(r).symbol_id())
                .is_some_and(|s| matches!(nodes.kind(semantic.scoping().symbol_declaration(s)), AstKind::FormalParameter(_)))
        };
        for &slot in slots {
            let slot = &self.slots[slot];
            let (id, d) = nodes.iter().find_map(|node| match node.kind() {
                AstKind::VariableDeclarator(d) if d.span.start == slot.span.start => Some((node.id(), d)),
                _ => None,
            })?;
            let AstKind::VariableDeclaration(stmt) = nodes.parent_kind(id) else {
                return None;
            };
            if stmt.kind != VariableDeclarationKind::Let
                || stmt.declarations.len() != 1
                || !matches!(
                    nodes.parent_kind(nodes.parent_id(id)),
                    AstKind::Program(_) | AstKind::FunctionBody(_) | AstKind::BlockStatement(_)
                )
            {
                return None;
            }
            let init = d.init.as_ref()?;
            if !simple(init) {
                return None;
            }
            let value = |expr: &Expression| {
                let v = expr.span().source_text(source);
                (v != "null").then(|| format!("{}: {v}", slot.name))
            };
            declarations.push((stmt.span, slot.name.as_str(), value(init)));
            let symbol = d.id.get_binding_identifier()?.symbol_id.get()?;
            for reference in semantic.scoping().get_resolved_references(symbol) {
                let node = reference.node_id();
                let parent = nodes.parent_kind(node);
                if reference.is_write() {
                    let AstKind::AssignmentExpression(a) = parent else {
                        return None;
                    };
                    let statement = nodes.parent_id(nodes.parent_id(node));
                    let AstKind::ExpressionStatement(expr) = nodes.kind(statement) else {
                        return None;
                    };
                    if !matches!(nodes.parent_kind(statement), AstKind::BlockStatement(_) | AstKind::FunctionBody(_) | AstKind::Program(_))
                        || a.operator != AssignmentOperator::Assign
                        || !simple(&a.right)
                    {
                        return None;
                    }
                    writes.push((expr.span, slot.name.as_str(), value(&a.right)));
                } else {
                    if matches!(
                        parent,
                        AstKind::ExportSpecifier(_) | AstKind::TSTypeQuery(_) | AstKind::AssignmentTargetPropertyIdentifier(_)
                    ) {
                        return None;
                    }
                    let span = nodes.kind(node).span();
                    let read = format!("{binding}.{}", slot.name);
                    let read = if slot.domain == SlotDomain::Nullable { format!("({read} ?? null)") } else { read };
                    let read =
                        if matches!(parent,AstKind::ObjectProperty(p) if p.shorthand) { format!("{}: {read}", slot.name) } else { read };
                    changes.push((lines.span(span.start, span.end), read));
                }
            }
        }
        declarations.sort_by_key(|s| s.0.start);
        writes.sort_by_key(|s| s.0.start);
        if writes.is_empty() || !writes.len().is_multiple_of(slots.len()) {
            return None;
        }
        for (i, batch) in std::iter::once(declarations.as_slice()).chain(writes.chunks(slots.len())).enumerate() {
            if batch.iter().map(|(_, name, _)| name).collect::<BTreeSet<_>>().len() != slots.len()
                || batch.windows(2).any(|p| !source[p[0].0.end as usize..p[1].0.start as usize].trim().is_empty())
            {
                return None;
            }
            let span = lines.span(batch.first()?.0.start, batch.last()?.0.end);
            let fields = batch.iter().filter_map(|(.., v)| v.clone()).collect::<Vec<_>>().join(", ");
            let prefix = if i == 0 { format!("{definition}\nlet {binding}: {ty}") } else { binding.clone() };
            changes.push((span, format!("{prefix} = {{ {fields} }};")));
        }
        changes.sort_by_key(|(span, _)| span.start);
        (!changes.windows(2).any(|p| p[0].0.end > p[1].0.start)).then_some(changes)
    }
}

/// Resolve receivers and type arguments in a single checker session for the snapshot, including module initializers.
mod participants {
    use super::super::{local::LineIndex, typecheck};
    use crate::finding::Span;
    use crate::model::{FileId, FileKind, Liveness, MachineKind, Program, SlotDomain, SlotValue};
    use crate::program::relations::{MachineIndex, Owner, Participant, UseRole};
    use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
    use std::sync::Arc;
    use tsrs_ast::{
        Kind as K, Node, SourceFile, SymbolFlags, get_containing_function, get_source_file_of_node, is_function_like_declaration,
    };
    use tsrs_checker::{Checker, TypeFlags};
    use tsrs_compiler::{Context, ProgramOptions};
    use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
    use tsrs_vfs::{FS, bundled, vfstest};

    type Expr = P<Node>;

    type Aliases = Arc<tsrs_core::collections::OrderedMap<String, Option<Vec<String>>>>;

    // Honor the linker's workspace and tsconfig resolutions. A bare name resolving
    // differently in two projects cannot safely stand for one declaration.
    fn aliases(program: &Program, files: impl Iterator<Item = FileId>) -> Aliases {
        let mut targets = BTreeMap::new();
        for file in files {
            for (import, resolution) in program.files[file].imports.iter().zip(&program.resolutions[file]) {
                let key = import.specifier.as_str();
                if key.starts_with(['.', '/']) {
                    continue;
                }
                let target = match resolution {
                    crate::model::Resolution::File(path) => Some(path.as_str()),
                    _ => None,
                };
                let previous = targets.entry(key).or_insert(target);
                if *previous != target {
                    *previous = None;
                }
            }
        }
        Arc::new(targets.into_iter().filter_map(|(key, target)| Some((key.to_owned(), Some(vec![format!("/{}", target?)])))).collect())
    }

    fn compiler(
        files: &BTreeMap<String, String>,
        aliases: &Aliases,
        exact: bool,
    ) -> (&'static tsrs_compiler::Program, Arc<tsrs_compiler::ProgramRegions>) {
        let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(Arc::new(vfstest::from_map(files, true))));
        let options = CompilerOptions {
            allow_js: Tristate::True,
            check_js: Tristate::True,
            strict: Tristate::True,
            paths: Some(Arc::clone(aliases)),
            exact_optional_property_types: if exact { Tristate::True } else { Tristate::False },
            module: ModuleKind::ES_NEXT,
            module_resolution: ModuleResolutionKind::BUNDLER,
            target: ScriptTarget::ES2022,
            jsx: JsxEmit::REACT_JSX,
            allow_importing_ts_extensions: Tristate::True,
            skip_default_lib_check: Tristate::True,
            no_emit: Tristate::True,
            ..Default::default()
        };
        let config = tsrs_tsoptions::new_parsed_command_line(
            P::new(options),
            files.keys().cloned().collect(),
            Vec::new(),
            tspath::ComparePathsOptions { current_directory: "/".into(), use_case_sensitive_file_names: true },
        );
        let host = tsrs_compiler::new_compiler_host("/", fs, &bundled::default_lib_path(), None, None, None);
        let mut options = ProgramOptions::new(P::new(config), host);
        // Parallel loader allocations must survive the program and all checker handles.
        let loaders = Arc::new(tsrs_compiler::ProgramRegions::default());
        options.regions = Some(Arc::clone(&loaders));
        options.checker_regions = true;
        let program = tsrs_compiler::new_program(&Context::default(), options).expect("uncancelled checker");
        (program, loaders)
    }

    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    pub(super) struct Diagnostic {
        file: String,
        range: Option<(u32, u32)>,
        pub(super) code: i32,
        message: String,
        arguments: Vec<String>,
        chain: Vec<Diagnostic>,
        related: Vec<Diagnostic>,
    }

    impl Diagnostic {
        fn from(d: &P<tsrs_ast::Diagnostic>) -> Self {
            Self {
                file: d.file().map_or_else(String::new, |f| f.file_name().to_owned()),
                range: d.pos().zip(d.end()),
                code: d.code(),
                message: d.message_text().to_owned(),
                arguments: d.message_args().to_vec(),
                chain: d.message_chain().iter().map(Self::from).collect(),
                related: d.related_information().iter().map(Self::from).collect(),
            }
        }

        // A pre-existing diagnostic is unchanged only at the corresponding source
        // location. The same code on a different expression is a new error.
        fn relocate(&mut self, file: &str, span: Span, length: usize) -> bool {
            if self.file == file
                && let Some((start, end)) = self.range
            {
                if start >= span.end {
                    let delta = length as i64 - i64::from(span.end - span.start);
                    self.range = Some(((i64::from(start) + delta) as u32, (i64::from(end) + delta) as u32));
                } else if end > span.start {
                    return false;
                }
            }
            self.chain.iter_mut().chain(&mut self.related).all(|d| d.relocate(file, span, length))
        }
    }

    pub(super) fn diagnostics(files: &BTreeMap<String, String>, aliases: &Aliases, exact: bool) -> Vec<Diagnostic> {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let (program, loaders) = compiler(files, aliases, exact);
        let ctx = Context::default();
        let mut errors: Vec<_> = program
            .get_syntactic_diagnostics(&ctx, None)
            .into_iter()
            .chain(program.get_semantic_diagnostics(&ctx, None))
            .map(|d| Diagnostic::from(&d))
            .collect();
        // SAFETY: this program is private to the thread and none of its nodes escape.
        unsafe { tsrs_compiler::free_unshared_program(program) };
        drop(loaders);
        errors.sort();
        errors
    }

    pub(super) fn included(f: &crate::model::FileFacts) -> bool {
        f.parsed && matches!(f.kind, FileKind::Source | FileKind::Test | FileKind::Story)
    }

    fn has_trigger(f: &crate::model::FileFacts) -> bool {
        !f.machines.is_empty() || !f.names.mutated.is_empty() || f.atoms.iter().any(|s| s == "globalThis" || s == "finally")
    }

    /// Files owning state machines or protocol triggers, plus their symbol-precise transitive
    /// importers and transitive imports (bypassing unrelated sibling exports in pure barrels).
    fn relevant_paths(program: &Program, triggers: &[FileId]) -> BTreeSet<crate::model::RepoPath> {
        let mut rev: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
        for (from, facts) in program.files.iter().enumerate() {
            if !included(facts) || crate::program::dependencies::is_pure_barrel(facts) {
                continue;
            }
            for to in crate::program::dependencies::precise_file_deps(program, from) {
                rev[to].push(from);
            }
        }
        let mut seen = BTreeSet::new();
        let mut stack: Vec<FileId> = triggers.to_vec();
        while let Some(file) = stack.pop() {
            if !seen.insert(file) {
                continue;
            }
            for &importer in &rev[file] {
                if !seen.contains(&importer) {
                    stack.push(importer);
                }
            }
        }
        let mut forward: Vec<FileId> = seen.iter().copied().collect();
        while let Some(file) = forward.pop() {
            for (_, to, _) in program.imports.of(file) {
                if included(&program.files[to]) && seen.insert(to) {
                    forward.push(to);
                }
            }
            for &(to, _) in &program.imports.globs[file] {
                if included(&program.files[to]) && seen.insert(to) {
                    forward.push(to);
                }
            }
        }
        seen.into_iter().map(|f| program.files[f].path.clone()).collect()
    }

    /// Snapshot of bare-specifier alias targets used by `relevant`, capturing cross-project collisions.
    fn bare_aliases(program: &Program, relevant: &BTreeSet<crate::model::RepoPath>) -> BTreeMap<String, Option<crate::model::RepoPath>> {
        let mut needed = BTreeSet::new();
        for path in relevant {
            let Some(file) = program.file(path) else { continue };
            for import in &program.files[file].imports {
                if !import.specifier.starts_with(['.', '/']) {
                    needed.insert(import.specifier.as_str());
                }
            }
        }
        if needed.is_empty() {
            return BTreeMap::new();
        }
        let mut targets: BTreeMap<String, Option<crate::model::RepoPath>> = BTreeMap::new();
        for (file, facts) in program.files.iter().enumerate() {
            if !included(facts) {
                continue;
            }
            for (import, resolution) in facts.imports.iter().zip(&program.resolutions[file]) {
                let key = import.specifier.as_str();
                if !needed.contains(key) {
                    continue;
                }
                let target = match resolution {
                    crate::model::Resolution::File(path) => Some(path.clone()),
                    _ => None,
                };
                match targets.get_mut(key) {
                    Some(previous) => {
                        if *previous != target {
                            *previous = None;
                        }
                    }
                    None => {
                        targets.insert(key.to_owned(), target);
                    }
                }
            }
        }
        targets
    }

    fn remap_if_unchanged(program: &Program, prev: &Program, relevant: &BTreeSet<crate::model::RepoPath>) -> Option<MachineIndex> {
        for path in relevant.iter().chain(&prev.machines.extra_paths) {
            let old_f = prev.file(path)?;
            let new_f = program.file(path)?;
            if included(&prev.files[old_f]) != included(&program.files[new_f])
                || !std::ptr::eq(&*prev.files[old_f], &*program.files[new_f])
                || prev.liveness[old_f] != program.liveness[new_f]
                || prev.resolutions[old_f] != program.resolutions[new_f]
            {
                return None;
            }
        }
        let remap_file = |old_f: FileId| program.file(&prev.files[old_f].path);
        let remap_participant = |p: &Participant| -> Option<Participant> {
            Some(Participant { file: remap_file(p.file)?, span: p.span, role: p.role, field: p.field.clone() })
        };
        let mut families = BTreeMap::new();
        for (&(old_file, m), family) in &prev.machines.families {
            let new_file = remap_file(old_file)?;
            let mut uses = BTreeSet::new();
            for p in &family.uses {
                uses.insert(remap_participant(p)?);
            }
            let mut states = Vec::with_capacity(family.states.len());
            for (f, state) in &family.states {
                states.push((remap_file(*f)?, state.clone()));
            }
            families.insert(
                (new_file, m),
                crate::program::relations::Family { header: family.header, guards: family.guards.clone(), uses, states },
            );
        }
        let mut protocols = Vec::with_capacity(prev.machines.protocols.len());
        for protocol in &prev.machines.protocols {
            let at = remap_participant(&protocol.at)?;
            let mut observations = Vec::with_capacity(protocol.observations.len());
            for obs in &protocol.observations {
                observations.push(remap_participant(obs)?);
            }
            protocols.push(Protocol { owner: protocol.owner.clone(), at, observations, conclusions: protocol.conclusions.clone() });
        }
        Some(MachineIndex {
            families,
            protocols,
            built: true,
            relevant_paths: relevant.clone(),
            extra_paths: prev.machines.extra_paths.clone(),
            alias_map: prev.machines.alias_map.clone(),
            groups_cache: Default::default(),
        })
    }

    impl MachineIndex {
        #[allow(dead_code)]
        pub fn build(program: &Program) -> Self {
            Self::build_from(program, None)
        }

        pub fn build_from(program: &Program, previous: Option<&Program>) -> Self {
            let cache_dir = program.snapshot.root.as_deref().and_then(super::machines_cache::cache_dir);
            Self::build_from_with_cache(program, previous, cache_dir.as_deref())
        }

        pub(super) fn build_from_with_cache(program: &Program, previous: Option<&Program>, cache_dir: Option<&std::path::Path>) -> Self {
            let paths: BTreeMap<_, _> =
                program.files.iter().enumerate().filter(|(_, f)| included(f)).map(|(i, f)| (format!("/{}", f.path), i)).collect();
            let triggers: Vec<FileId> = program.files.iter().enumerate().filter(|(_, f)| has_trigger(f)).map(|(i, _)| i).collect();
            if paths.is_empty() || triggers.is_empty() {
                return Self { built: true, ..Self::default() };
            }
            let relevant = relevant_paths(program, &triggers);
            let alias_map = bare_aliases(program, &relevant);
            if let Some(prev) = previous
                && prev.machines.built
                && prev.machines.relevant_paths == relevant
                && prev.machines.alias_map == alias_map
                && let Some(reused) = remap_if_unchanged(program, prev, &relevant)
            {
                return reused;
            }
            if let Some(dir) = cache_dir
                && let Some(cached) = super::machines_cache::load_from_dir(dir, program, &relevant, &alias_map)
            {
                return cached;
            }
            let mut index = typecheck::on_checker_thread(|| {
                let region = tsrs_core::arena::Region::new_scratch(1 << 20);
                let _entered = region.enter();
                let compile_paths: BTreeMap<String, FileId> =
                    paths.iter().filter(|(_, file)| relevant.contains(&program.files[**file].path)).map(|(k, &v)| (k.clone(), v)).collect();
                let texts = compile_paths
                    .iter()
                    .map(|(path, &file)| (path.clone(), program.snapshot.text(&program.files[file].path).unwrap().to_string()))
                    .collect();
                let (ts, loaders) = compiler(&texts, &aliases(program, compile_paths.values().copied()), false);
                let index = {
                    let mut checker = ts.get_type_checker(&Context::default());
                    let mut graph = Graph::new(program, &mut checker);
                    for (path, file) in compile_paths {
                        if let Some(source) = ts.get_source_file(&path) {
                            graph.sources.insert(source, file);
                            graph.lines.insert(file, LineIndex::new(source.text()));
                        }
                    }
                    let mut ordered: Vec<_> = graph.sources.iter().map(|(&source, &file)| (file, source)).collect();
                    ordered.sort_by_key(|&(file, _)| file);
                    for (_, source) in ordered {
                        graph.visit(source.as_node());
                    }
                    graph.link()
                };
                // SAFETY: the checker was dropped and the index contains only owned facts and source spans.
                unsafe { tsrs_compiler::free_unshared_program(ts) };
                drop(loaders);
                index
            })
            .expect("resolve state participants");
            let mut extra_paths = BTreeSet::new();
            let mut note = |file: FileId| {
                let path = &program.files[file].path;
                if !relevant.contains(path) {
                    extra_paths.insert(path.clone());
                }
            };
            for (&(file, _), family) in &index.families {
                note(file);
                for p in &family.uses {
                    note(p.file);
                }
                for &(f, _) in &family.states {
                    note(f);
                }
            }
            for protocol in &index.protocols {
                note(protocol.at.file);
                for obs in &protocol.observations {
                    note(obs.file);
                }
            }
            index.built = true;
            index.relevant_paths = relevant;
            index.extra_paths = extra_paths;
            index.alias_map = alias_map;
            if previous.is_none()
                && let Some(dir) = cache_dir
            {
                super::machines_cache::store_to_dir(dir, program, &index);
            }
            index
        }

        /// Compare the actual edits with the same project before narrowing, under both optional-property modes.
        pub fn check_edits(program: &Program, files: &BTreeSet<FileId>, edits: &[(FileId, Span, String)]) -> bool {
            let mut original = BTreeMap::new();
            // The import closure includes barrels and the payload types a reader imports.
            // Omitting those declarations would turn a real type check into a check of any.
            let mut pending: Vec<_> = files.iter().copied().collect();
            let mut seen = BTreeSet::new();
            while let Some(file) = pending.pop() {
                if !seen.insert(file) {
                    continue;
                }
                let path = &program.files[file].path;
                let Some(text) = program.snapshot.text(path) else {
                    return false;
                };
                original.insert(format!("/{path}"), text.to_string());
                pending.extend(program.imports.of(file).map(|(_, target, _)| target));
            }
            let mut patched = original.clone();
            let mut order: Vec<_> = edits.iter().collect();
            order.sort_by_key(|(file, span, _)| (*file, std::cmp::Reverse(span.start)));
            for &(file, span, text) in &order {
                let Some(source) = patched.get_mut(&format!("/{}", program.files[*file].path)) else { return false };
                source.replace_range(span.start as usize..span.end as usize, text);
            }
            let paths = aliases(program, seen.into_iter());
            typecheck::on_checker_thread(|| {
                [false, true].into_iter().all(|exact| {
                    let mut before = diagnostics(&original, &paths, exact);
                    // An unresolved import can erase a payload type or a consumer's
                    // contract. An unchanged resolution error is not proof of safety.
                    if before.iter().any(|d| matches!(d.code, 2305 | 2307 | 2459 | 2614 | 2688 | 2792 | 7016)) {
                        return false;
                    }
                    for &(file, span, text) in &order {
                        let path = format!("/{}", program.files[*file].path);
                        if !before.iter_mut().all(|d| d.relocate(&path, *span, text.len())) {
                            return false;
                        }
                    }
                    before.sort();
                    before == diagnostics(&patched, &paths, exact)
                })
            })
            .unwrap_or(false)
        }
    }

    fn inner(mut n: Expr) -> Expr {
        while matches!(
            n.kind(),
            K::ParenthesizedExpression
                | K::AsExpression
                | K::SatisfiesExpression
                | K::TypeAssertionExpression
                | K::NonNullExpression
                | K::AwaitExpression
        ) {
            n = n.expression().unwrap();
        }
        n
    }

    fn name(n: Expr) -> Option<&'static str> {
        matches!(n.kind(), K::Identifier | K::PrivateIdentifier | K::StringLiteral | K::NoSubstitutionTemplateLiteral | K::NumericLiteral)
            .then(|| n.text())
    }

    fn member(n: Expr) -> Option<(Expr, &'static str)> {
        let n = inner(n);
        match n.kind() {
            K::PropertyAccessExpression => Some((inner(n.expression()?), name(n.name()?)?)),
            K::ElementAccessExpression => {
                let index = n.as_element_access_expression().argument_expression;
                let key = if index.kind() == K::Identifier { "" } else { name(index).unwrap_or_default() };
                Some((inner(n.expression()?), key))
            }
            _ => None,
        }
    }

    struct Graph<'a> {
        program: &'a Program,
        checker: &'a mut Checker,
        sources: HashMap<P<SourceFile>, FileId>,
        lines: BTreeMap<FileId, LineIndex<'static>>,
        declarations: HashMap<Expr, Expr>,
        types: HashMap<Expr, Owner>,
        annotated: Vec<(Expr, Expr)>,
        seeds: Vec<(Owner, Expr)>,
        flows: HashMap<Expr, Vec<Expr>>,
        inputs: HashMap<Expr, Vec<Expr>>,
        events: HashMap<Expr, Vec<(Expr, UseRole, String)>>,
        calls: Vec<(Expr, Expr)>,
        assignments: Vec<(Expr, Expr, Expr)>,
        reads: Vec<Expr>,
        bindings: Vec<Expr>,
        providers: Vec<(Expr, Expr)>,
        updates: Vec<Expr>,
        deletes: Vec<Expr>,
        tests: Vec<Expr>,
        returns_early: Vec<Expr>,
    }

    impl<'a> Graph<'a> {
        fn new(program: &'a Program, checker: &'a mut Checker) -> Self {
            Self {
                program,
                checker,
                sources: HashMap::new(),
                lines: BTreeMap::new(),
                declarations: HashMap::new(),
                types: HashMap::new(),
                annotated: Vec::new(),
                seeds: Vec::new(),
                flows: HashMap::new(),
                inputs: HashMap::new(),
                events: HashMap::new(),
                calls: Vec::new(),
                assignments: Vec::new(),
                reads: Vec::new(),
                bindings: Vec::new(),
                providers: Vec::new(),
                updates: Vec::new(),
                deletes: Vec::new(),
                tests: Vec::new(),
                returns_early: Vec::new(),
            }
        }

        fn resolve(&mut self, n: Expr) -> Expr {
            let value = inner(n);
            if value.kind() != K::Identifier {
                return value;
            }
            if let Some(&known) = self.declarations.get(&value) {
                return known;
            }
            let result = self
                .checker
                .get_shorthand_assignment_value_symbol(value.parent())
                .or_else(|| self.checker.get_symbol_at_location_exported(value))
                .and_then(|mut symbol| {
                    if symbol.flags().intersects(SymbolFlags::Alias) {
                        symbol = self.checker.get_aliased_symbol(symbol);
                    }
                    symbol.value_declaration().or_else(|| symbol.declarations().first().copied())
                })
                .filter(|decl| get_source_file_of_node(*decl).is_some_and(|s| self.sources.contains_key(&s)))
                .unwrap_or(value);
            self.declarations.insert(value, result);
            result
        }

        fn at(&self, n: Expr, role: UseRole, field: &str) -> Participant {
            let source = get_source_file_of_node(n).unwrap();
            let file = self.sources[&source];
            let start = tsrs_scanner::get_token_pos_of_node(n, source, false);
            let span = self.lines[&file].span(start, n.end().source_offset().unwrap_or(start));
            Participant { file, span, role, field: field.to_string() }
        }

        fn flow(&mut self, from: Expr, to: Expr) {
            let source = self.resolve(from);
            let target = self.resolve(to);
            self.flows.entry(source).or_default().push(target);
            self.inputs.entry(target).or_default().push(source);
        }

        fn event(&mut self, receiver: Expr, at: Expr, role: UseRole, field: &str) {
            let source = self.resolve(receiver);
            self.events.entry(source).or_default().push((at, role, field.to_string()));
        }

        // Tuple and array annotations apply to their elements. Follow the producer before
        // allocating an owner, so a sibling value in a factory result stays unrelated.
        fn annotate(&mut self, binding: Expr, ty: Expr) {
            let mut work = vec![(binding, ty)];
            let mut seen = HashSet::new();
            while let Some((binding, ty)) = work.pop() {
                if !seen.insert((binding, ty)) {
                    continue;
                }
                let mut elements = Vec::new();
                let mut repeated = false;
                match ty.kind() {
                    K::TypeReference => {
                        let t = ty.as_type_reference_node().type_name;
                        let decl = self.resolve(t);
                        if let Some(&owner) = self.types.get(&decl) {
                            self.seeds.push((owner, binding));
                        } else if decl.kind() == K::TypeAliasDeclaration {
                            if let Some(rhs) = decl.type_node() {
                                work.push((binding, rhs));
                            }
                        } else if matches!(name(t), Some("Readonly" | "Promise")) {
                            work.extend(ty.type_arguments().iter().map(|&t| (binding, t)));
                        } else if matches!(name(t), Some("Array" | "ReadonlyArray")) {
                            repeated = true;
                            elements.extend(ty.type_arguments());
                        }
                    }
                    K::TupleType | K::ArrayType => {
                        repeated = ty.kind() == K::ArrayType;
                        ty.for_each_child(&mut |child| {
                            elements.push(child);
                            false
                        });
                    }
                    K::IntersectionType | K::UnionType | K::ParenthesizedType | K::TypeOperator | K::NamedTupleMember | K::OptionalType => {
                        ty.for_each_child(&mut |child| {
                            work.push((binding, child));
                            false
                        });
                    }
                    _ => {}
                }
                if elements.is_empty() {
                    continue;
                }
                let mut pending = vec![binding];
                let mut producers = HashSet::new();
                while let Some(producer) = pending.pop() {
                    if !producers.insert(producer) {
                        continue;
                    }
                    if producer.kind() == K::ArrayLiteralExpression {
                        for (i, &item) in producer.as_array_literal_expression().elements.nodes().iter().enumerate() {
                            if let Some(&t) = elements.get(if repeated { 0 } else { i }) {
                                work.push((self.resolve(item), t));
                            }
                        }
                    }
                    pending.extend(self.inputs.get(&producer).into_iter().flatten().copied());
                }
            }
        }

        fn visit(&mut self, n: Expr) {
            if (matches!(n.kind(), K::VariableDeclaration | K::Parameter | K::SatisfiesExpression | K::PropertyDeclaration)
                || is_function_like_declaration(n))
                && let Some(ty) = n.type_node()
            {
                let binding = if n.kind() == K::SatisfiesExpression { self.resolve(n) } else { n };
                self.annotated.push((binding, ty));
            }
            if matches!(n.kind(), K::InterfaceDeclaration | K::TypeAliasDeclaration | K::ClassDeclaration) {
                let file = self.sources[&get_source_file_of_node(n).unwrap()];
                if let Some(i) = self.program.files[file].machines.iter().position(|m| {
                    n.name().and_then(name) == Some(m.name.as_str())
                        && matches!(m.kind, MachineKind::ObjectType | MachineKind::Class)
                        && n.end().source_offset() == Some(m.span.end)
                }) {
                    self.types.insert(n, (file, i));
                }
            }
            match n.kind() {
                K::VariableDeclaration | K::Parameter => {
                    if n.name().is_some_and(|p| matches!(p.kind(), K::ArrayBindingPattern | K::ObjectBindingPattern)) {
                        self.bindings.push(n);
                    }
                    if let Some(value) = n.initializer() {
                        self.flow(value, n);
                    }
                }
                K::FunctionExpression | K::ArrowFunction => {
                    if let Some(body) = n.body().filter(|body| body.kind() != K::Block) {
                        self.flow(body, n);
                    }
                }
                K::IfStatement if n.as_if_statement().then_statement.kind() == K::ReturnStatement => {
                    self.returns_early.push(n);
                }
                K::ReturnStatement => {
                    if let (Some(value), Some(function)) = (n.expression(), get_containing_function(n)) {
                        self.flow(value, function);
                        self.event(value, n, UseRole::Publish, "return");
                    }
                }
                K::ConditionalExpression => {
                    let c = n.as_conditional_expression();
                    self.flow(c.when_true, n);
                    self.flow(c.when_false, n);
                }
                K::BinaryExpression => {
                    let b = n.as_binary_expression();
                    if tsrs_ast::is_assignment_operator(b.operator_token.kind()) {
                        self.assignments.push((n, b.left, b.right()));
                        if let Some((base, key)) = member(b.left) {
                            self.event(base, n, UseRole::Mutate, key);
                        } else if b.left.kind() == K::Identifier {
                            self.flow(b.right(), b.left);
                        }
                    } else if matches!(b.operator_token.kind(), K::BarBarToken | K::QuestionQuestionToken | K::AmpersandAmpersandToken) {
                        self.flow(b.left, n);
                        self.flow(b.right(), n);
                    } else {
                        self.tests.push(n);
                    }
                }
                K::PropertyAccessExpression | K::ElementAccessExpression => {
                    if let Some((base, key)) = member(n) {
                        self.event(base, n, UseRole::Read, key);
                        self.reads.push(n);
                    }
                }
                K::JsxAttribute if n.name().and_then(name) == Some("value") => {
                    if let Some(open) =
                        n.parent().and_then(|a| a.parent()).filter(|p| matches!(p.kind(), K::JsxOpeningElement | K::JsxSelfClosingElement))
                        && let Some((context, "Provider")) = member(open.tag_name())
                        && let Some(value) = n.initializer().filter(|n| n.kind() == K::JsxExpression).and_then(|n| n.expression())
                    {
                        self.providers.push((context, value));
                    }
                }
                K::DeleteExpression => {
                    self.deletes.push(n);
                    if let Some((base, key)) = n.expression().and_then(member) {
                        self.event(base, n, UseRole::Mutate, key);
                    }
                }
                K::PostfixUnaryExpression | K::PrefixUnaryExpression => {
                    let (op, operand) = if n.kind() == K::PostfixUnaryExpression {
                        let p = n.as_postfix_unary_expression();
                        (p.operator, p.operand)
                    } else {
                        let p = n.as_prefix_unary_expression();
                        (p.operator, p.operand)
                    };
                    if matches!(op, K::PlusPlusToken | K::MinusMinusToken) {
                        self.updates.push(n);
                        if let Some((base, key)) = member(operand) {
                            self.event(base, n, UseRole::Mutate, key);
                        }
                    }
                }
                K::CallExpression | K::NewExpression => {
                    let callee = inner(n.expression().unwrap());
                    let target = self.resolve(callee);
                    self.calls.push((n, target));
                    if let Some((base, key)) = member(callee) {
                        self.event(base, n, UseRole::Invoke, key);
                        if name(base) == Some("Object")
                            && key == "assign"
                            && let Some((&dest, args)) = n.arguments().split_first()
                        {
                            for &arg in args {
                                if arg.kind() == K::ObjectLiteralExpression {
                                    for &p in arg.as_object_literal_expression().properties.nodes() {
                                        self.event(dest, n, UseRole::Mutate, p.name().and_then(name).unwrap_or_default());
                                    }
                                } else {
                                    self.event(dest, n, UseRole::Escape, "");
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            n.for_each_child(&mut |child| {
                self.visit(child);
                false
            });
        }

        fn function(&self, n: Expr) -> Option<Expr> {
            let mut work = vec![n];
            let mut seen = HashSet::new();
            while let Some(expr) = work.pop() {
                if !seen.insert(expr) {
                    continue;
                }
                if is_function_like_declaration(expr) {
                    return Some(expr);
                }
                work.extend(self.inputs.get(&expr).into_iter().flatten().copied());
            }
            None
        }

        fn properties(&mut self) {
            let properties: BTreeSet<_> = self
                .seeds
                .iter()
                .filter_map(|&(_, expr)| (expr.kind() == K::PropertyDeclaration).then(|| expr.name().and_then(name)).flatten())
                .collect();
            for read in self.reads.clone() {
                let Some((_, key)) = member(read) else { continue };
                if !properties.contains(key) {
                    continue;
                }
                if let Some(decl) = read
                    .name()
                    .and_then(|n| self.checker.get_symbol_at_location_exported(n))
                    .and_then(|s| s.value_declaration())
                    .filter(|n| n.kind() == K::PropertyDeclaration)
                    && get_source_file_of_node(decl).is_some_and(|s| self.sources.contains_key(&s))
                {
                    self.flow(decl, read);
                    if let Some(parent) = read.parent().filter(|n| n.kind() == K::BinaryExpression) {
                        let b = parent.as_binary_expression();
                        if b.left == read && b.operator_token.kind() == K::EqualsToken {
                            self.flow(b.right(), decl);
                        }
                    }
                }
            }
            for binding in std::mem::take(&mut self.bindings) {
                let pattern = binding.name().unwrap();
                let mut work = vec![binding];
                let mut seen = HashSet::new();
                while let Some(from) = work.pop() {
                    if !seen.insert(from) {
                        continue;
                    }
                    work.extend(self.inputs.get(&from).into_iter().flatten().copied());
                    if from.kind() == K::ArrayLiteralExpression && pattern.kind() == K::ArrayBindingPattern {
                        for (&item, &value) in
                            pattern.as_binding_pattern().elements.nodes().iter().zip(from.as_array_literal_expression().elements.nodes())
                        {
                            if item.kind() == K::BindingElement {
                                self.flow(value, item);
                            }
                        }
                    }
                    if from.kind() == K::ObjectLiteralExpression && pattern.kind() == K::ObjectBindingPattern {
                        for &item in pattern.as_binding_pattern().elements.nodes() {
                            if item.kind() != K::BindingElement {
                                continue;
                            }
                            let Some(key) = item.as_binding_element().property_name().or_else(|| item.name()).and_then(name) else {
                                continue;
                            };
                            for &field in from.as_object_literal_expression().properties.nodes() {
                                if field.name().and_then(name) == Some(key) && field.kind() == K::PropertyAssignment {
                                    self.flow(field.initializer().unwrap(), item);
                                }
                            }
                        }
                    }
                }
            }
        }

        // A lexical overwrite can be conditional on a sibling cell. Intersect the
        // predicates at all sites of the same overwrite: one unguarded writer is enough
        // to make the step unconditional. Reads with an intervening operation do not
        // constrain entry to the step.
        fn guarded_writes(&mut self, index: &mut MachineIndex) {
            let mut cells = HashMap::new();
            for (file, facts) in self.program.files.iter().enumerate() {
                for (i, machine) in
                    facts.machines.iter().enumerate().filter(|(_, m)| matches!(m.kind, MachineKind::Module | MachineKind::Closure))
                {
                    for (slot, s) in machine.slots.iter().enumerate() {
                        if s.domain == SlotDomain::Bool {
                            cells.insert((file, s.span.end), ((file, i), slot));
                        }
                    }
                }
            }
            if cells.is_empty() {
                return;
            }
            let mut guards = BTreeMap::new();
            for (assignment, lhs, rhs) in self.assignments.clone() {
                if lhs.kind() != K::Identifier {
                    continue;
                }
                let declared = self.resolve(lhs);
                if declared.kind() != K::VariableDeclaration {
                    continue;
                }
                let at = self.at(declared, UseRole::Read, "");
                let Some(&(owner, slot)) = cells.get(&(at.file, at.span.end)) else {
                    continue;
                };
                let value = match inner(rhs).kind() {
                    K::TrueKeyword => 1,
                    K::FalseKeyword => 0,
                    _ => {
                        for value in 0..=1 {
                            guards.insert((owner, slot, value), None);
                        }
                        continue;
                    }
                };
                let guard = direct_guard(assignment).and_then(|(arg, sense)| {
                    let declared = self.resolve(arg);
                    if declared.kind() != K::VariableDeclaration {
                        return None;
                    }
                    let at = self.at(declared, UseRole::Read, "");
                    let &(other, cell) = cells.get(&(at.file, at.span.end))?;
                    (owner == other && slot != cell).then_some((cell, usize::from(sense)))
                });
                guards
                    .entry((owner, slot, value))
                    .and_modify(|g| {
                        if guard != *g {
                            *g = None
                        }
                    })
                    .or_insert(guard);
            }
            for ((owner, slot, value), condition) in guards {
                if let Some(condition) = condition {
                    index.families.entry(owner).or_default().guards.insert((slot, value), condition);
                }
            }
        }

        // A forwarding helper does not pool its callers' objects. Bind a returned
        // parameter (possibly via local aliases) to the argument of this call only.
        fn forwarding_argument(&self, function: Expr, call: Expr) -> Option<Expr> {
            let mut value = function;
            let mut seen = HashSet::new();
            while seen.insert(value) {
                if let Some(i) = function.parameters().iter().position(|&p| p == value) {
                    return argument(call, i);
                }
                let [source] = self.inputs.get(&value)?.as_slice() else {
                    return None;
                };
                if !matches!(source.kind(), K::Parameter | K::VariableDeclaration) {
                    return None;
                }
                value = *source;
            }
            None
        }

        // Resolve the imported binding before looking at a hook name. A user's
        // function with a matching name must keep its own calling convention.
        fn hook(&mut self, call: Expr) -> Option<&'static str> {
            let callee = inner(call.expression()?);
            let (base, method) = member(callee).map_or((callee, None), |(base, key)| (base, Some(key)));
            if base.kind() != K::Identifier {
                return None;
            }
            if let Some(key) = method
                && !matches!(key, "useState" | "useReducer" | "useContext" | "createContext")
            {
                return None;
            }
            let symbol = self.checker.get_symbol_at_location_exported(base)?;
            let decl = *symbol.declarations().first()?;
            if !matches!(decl.kind(), K::ImportSpecifier | K::ImportClause | K::NamespaceImport) {
                return None;
            }
            let import = enclosing(decl).find(|n| n.kind() == K::ImportDeclaration)?;
            if !matches!(import.module_specifier().and_then(name), Some("react" | "preact/hooks" | "preact/compat")) {
                return None;
            }
            if decl.kind() == K::ImportSpecifier && method.is_none() {
                let spec = decl.as_import_specifier();
                return name(spec.property_name().unwrap_or_else(|| spec.name()));
            }
            method
        }

        // The accumulator, the reducer's result and the initial state belong to
        // one family. The actions are a separate input, even when structurally
        // similar. Follow a dispatched value through aliases of the setter.
        fn reductions(&mut self, handled: &HashSet<Expr>) {
            let mut invocations = HashMap::<_, Vec<_>>::new();
            for &(call, target) in &self.calls {
                invocations.entry(target).or_default().push(call);
            }
            for (call, target) in self.calls.clone() {
                let Some(first) = argument(call, 0) else { continue };
                let hook = self.hook(call);
                let reducer = match hook {
                    Some("createContext") => {
                        self.flow(first, call);
                        if let Some(decl) = call.parent().filter(|n| n.kind() == K::VariableDeclaration) {
                            for (base, value) in self.providers.clone() {
                                if self.resolve(base) == decl {
                                    self.flow(value, call);
                                }
                            }
                        }
                        if let Some(&ty) = call.type_arguments().first() {
                            self.annotated.push((call, ty));
                        }
                        continue;
                    }
                    Some("useContext") => {
                        self.flow(first, call);
                        continue;
                    }
                    Some("useState") => false,
                    Some("useReducer") => true,
                    _ if !handled.contains(&call) && matches!(member(target), Some((_, "reduce" | "reduceRight"))) => true,
                    _ => continue,
                };
                let (state, setter) = if hook.is_some() {
                    let Some(pair) = call
                        .parent()
                        .filter(|n| n.kind() == K::VariableDeclaration)
                        .and_then(|n| n.name())
                        .filter(|n| n.kind() == K::ArrayBindingPattern)
                    else {
                        continue;
                    };
                    let cells = pair.as_binding_pattern().elements.nodes();
                    let Some(&state) = cells.first() else { continue };
                    (state, cells.get(1).copied())
                } else {
                    (call, None)
                };
                let mut action = None;
                if reducer {
                    let callback = self.resolve(first);
                    let Some(function) = self.function(callback) else { continue };
                    let Some(&param) = function.parameters().first() else { continue };
                    self.flow(state, param);
                    self.flow(function, state);
                    if let Some(initial) = argument(call, 1) {
                        if let Some(init) = argument(call, 2).filter(|_| hook.is_some()) {
                            let init = self.resolve(init);
                            if let Some(initialize) = self.function(init)
                                && let Some(&arg) = initialize.parameters().first()
                            {
                                self.flow(initial, arg);
                            }
                            self.flow(init, state);
                        } else {
                            self.flow(initial, state);
                        }
                    }
                    action = function.parameters().get(1).copied();
                } else {
                    self.flow(first, state);
                }
                if let Some(&ty) = call.type_arguments().first() {
                    self.annotated.push((state, ty));
                }
                let Some(setter) = setter else { continue };
                let mut work = vec![setter];
                let mut visited = HashSet::new();
                while let Some(binding) = work.pop() {
                    if !visited.insert(binding) {
                        continue;
                    }
                    for &set in invocations.get(&binding).into_iter().flatten() {
                        let Some(value) = argument(set, 0) else { continue };
                        if !reducer {
                            self.flow(value, state);
                            let resolved = self.resolve(value);
                            if let Some(&param) = self.function(resolved).and_then(|f| f.parameters().first()) {
                                self.flow(state, param);
                            }
                        } else if let Some(action) = action {
                            self.flow(value, action);
                        }
                        self.event(state, set, UseRole::Invoke, "update");
                    }
                    work.extend(self.flows.get(&binding).into_iter().flatten().copied());
                }
            }
        }

        fn link(mut self) -> MachineIndex {
            let mut calls = self.calls.clone();
            let mut handled = HashSet::new();
            // An argument to a higher-order function can itself make another call resolvable.
            // Revisit only unresolved call sites, even when their declarations follow the caller.
            loop {
                let previous = calls.len();
                calls.retain(|&(call, callee)| {
                    let Some(function) = self.function(callee) else {
                        return true;
                    };
                    if let Some(arg) = self.forwarding_argument(function, call) {
                        self.flow(arg, call);
                        if let Some(ty) = function.type_node() {
                            self.annotated.push((call, ty));
                        }
                    } else {
                        self.flow(function, call);
                    }
                    for (&param, &arg) in function.parameters().iter().zip(call.arguments()) {
                        self.flow(arg, param);
                        self.event(arg, call, UseRole::Invoke, "argument");
                    }
                    handled.insert(call);
                    false
                });
                if previous == calls.len() {
                    break;
                }
            }
            for (call, callee) in self.calls.clone() {
                if let Some(&owner) = self.types.get(&callee)
                    && call.kind() == K::NewExpression
                {
                    self.seeds.push((owner, call));
                }
                if !handled.contains(&call)
                    && let Some((receiver, method)) = member(callee)
                    && matches!(method, "map" | "forEach" | "filter" | "find" | "some" | "every" | "then")
                    && let Some(arg) = argument(call, 0)
                {
                    let cb = self.resolve(arg);
                    if let Some(function) = self.function(cb)
                        && let Some(&param) = function.parameters().first()
                    {
                        if method == "then" {
                            self.flow(receiver, param);
                        } else {
                            let mut work = vec![self.resolve(receiver)];
                            let mut visited = HashSet::new();
                            while let Some(item) = work.pop() {
                                if !visited.insert(item) {
                                    continue;
                                }
                                if item.kind() == K::ArrayLiteralExpression {
                                    for &element in item.as_array_literal_expression().elements.nodes() {
                                        self.flow(element, param);
                                    }
                                }
                                work.extend(self.inputs.get(&item).into_iter().flatten().copied());
                            }
                        }
                    }
                }
                for (&ty, &arg) in call.type_arguments().iter().zip(call.arguments()) {
                    let binding = self.resolve(arg);
                    self.annotated.push((binding, ty));
                }
            }
            self.reductions(&handled);
            for (binding, ty) in std::mem::take(&mut self.annotated) {
                self.annotate(binding, ty);
            }
            self.properties();
            let mut index = MachineIndex::default();
            let declarations: BTreeMap<_, _> = self.types.iter().map(|(&decl, &owner)| (owner, decl)).collect();
            for (owner, decl) in declarations {
                let body = match decl.kind() {
                    K::InterfaceDeclaration => decl,
                    K::TypeAliasDeclaration => {
                        let Some(ty) = decl.type_node().filter(|t| t.kind() == K::TypeLiteral) else {
                            continue;
                        };
                        ty
                    }
                    _ => continue,
                };
                if let Some(name_end) = decl.name().and_then(|n| n.end().source_offset())
                    && let Some(first) = body.members().first().and_then(|n| n.pos().source_offset())
                {
                    index.families.entry(owner).or_default().header = Some((name_end, first));
                }
            }
            let mut seen = HashSet::new();
            for (owner, root) in self.seeds.clone() {
                let family = index.families.entry(owner).or_default();
                let mut pending = vec![(root, true)];
                while let Some((value, up)) = pending.pop() {
                    if !seen.insert((owner, value, up)) {
                        continue;
                    }
                    let role = match value.kind() {
                        K::ObjectLiteralExpression | K::NewExpression => UseRole::Construct,
                        K::CallExpression => UseRole::Invoke,
                        K::Parameter => UseRole::Read,
                        _ => UseRole::PassThrough,
                    };
                    let at = self.at(value, role, value.name().and_then(name).unwrap_or_default());
                    let dead = self.program.liveness[at.file] == Liveness::Dead;
                    // A call supplying a value of this type needs a known producer. This
                    // check runs only backwards from a typed site. A consumer reached
                    // from an argument is free to call other functions and return data.
                    if up
                        && !dead
                        && ((value.kind() == K::CallExpression && !self.inputs.contains_key(&value))
                            || (is_function_like_declaration(value) && value.body().is_none()))
                    {
                        family.uses.insert(self.at(value, UseRole::Escape, ""));
                    }
                    if up && value.kind() == K::ObjectLiteralExpression {
                        let slots = &self.program.files[owner.0].machines[owner.1].slots;
                        let mut state: Vec<_> =
                            slots.iter().map(|s| if s.domain == SlotDomain::Nullable { SlotValue::Null } else { SlotValue::Any }).collect();
                        self.fields(value, slots, &mut state, &mut HashSet::new());
                        family.states.push((at.file, state));
                    }
                    family.uses.insert(at);
                    if !dead {
                        for (node, role, field) in self.events.get(&value).into_iter().flatten() {
                            let at = self.at(*node, *role, field);
                            if self.program.liveness[at.file] != Liveness::Dead {
                                family.uses.insert(at);
                            }
                        }
                    }
                    if up {
                        pending.extend(self.inputs.get(&value).into_iter().flatten().map(|&v| (v, true)));
                    }
                    pending.extend(self.flows.get(&value).into_iter().flatten().map(|&v| (v, false)));
                }
            }
            self.guarded_writes(&mut index);
            index.lexical(self.program);
            self.protocols(&mut index);
            index
        }

        fn fields(&mut self, value: Expr, slots: &[crate::model::StateSlot], state: &mut [SlotValue], seen: &mut HashSet<Expr>) {
            if !seen.insert(value) {
                state.fill(SlotValue::Any);
                return;
            }
            if value.kind() == K::VariableDeclaration
                && let Some(init) = value.initializer()
            {
                let init = self.resolve(init);
                self.fields(init, slots, state, seen);
            } else if value.kind() == K::ObjectLiteralExpression {
                for &field in value.as_object_literal_expression().properties.nodes() {
                    if field.kind() == K::SpreadAssignment {
                        let source = self.resolve(field.expression().unwrap());
                        self.fields(source, slots, state, seen);
                        continue;
                    }
                    let Some(key) = field.name().and_then(name) else {
                        state.fill(SlotValue::Any);
                        continue;
                    };
                    let Some(i) = slots.iter().position(|s| s.name == key) else { continue };
                    let arg = match field.kind() {
                        K::PropertyAssignment => field.initializer().unwrap(),
                        K::ShorthandPropertyAssignment => field.name().unwrap(),
                        _ => {
                            state[i] = SlotValue::Any;
                            continue;
                        }
                    };
                    let mut arg = inner(arg);
                    let mut aliases = HashSet::new();
                    while arg.kind() == K::Identifier && aliases.insert(arg) {
                        let decl = self.resolve(arg);
                        // An inline initializer can receive a literal argument even
                        // without installed declarations for the surrounding hook.
                        if decl.kind() == K::Parameter
                            && get_containing_function(decl).and_then(|f| f.parent()).is_some_and(|n| n.kind() == K::CallExpression)
                            && let Some([input]) = self.inputs.get(&decl).map(Vec::as_slice)
                            && matches!(
                                input.kind(),
                                K::StringLiteral | K::NumericLiteral | K::TrueKeyword | K::FalseKeyword | K::NullKeyword
                            )
                        {
                            arg = *input;
                            break;
                        }
                        if decl.kind() != K::VariableDeclaration {
                            break;
                        }
                        let Some(init) = decl.initializer() else { break };
                        arg = inner(init);
                    }
                    state[i] = match (&slots[i].domain, arg.kind()) {
                        (SlotDomain::Bool, K::TrueKeyword) => SlotValue::True,
                        (SlotDomain::Bool, K::FalseKeyword) => SlotValue::False,
                        (SlotDomain::Literals(values), K::StringLiteral) => {
                            values.iter().position(|l| l == arg.text()).map_or(SlotValue::Any, SlotValue::Literal)
                        }
                        (SlotDomain::Nullable, K::NullKeyword | K::VoidExpression) => SlotValue::Null,
                        (SlotDomain::Nullable, K::Identifier) if arg.text() == "undefined" => SlotValue::Null,
                        (
                            SlotDomain::Nullable,
                            K::Identifier | K::CallExpression | K::PropertyAccessExpression | K::ConditionalExpression,
                        ) => {
                            let ty = self.checker.get_type_at_location(arg);
                            if ty.flags().intersects(TypeFlags::Any | TypeFlags::Unknown | TypeFlags::Void | TypeFlags::Never)
                                || self.checker.get_non_nullable_type(ty) != ty
                            {
                                SlotValue::Any
                            } else {
                                SlotValue::Set
                            }
                        }
                        (SlotDomain::Nullable, _) => SlotValue::Set,
                        _ => SlotValue::Any,
                    };
                }
            } else {
                state.fill(SlotValue::Any);
            }
            seen.remove(&value);
        }
    }

    use crate::program::relations::{Machine, Protocol, Transition, guarded_completion};

    fn function_name(n: Expr) -> &'static str {
        n.name().and_then(name).or_else(|| n.parent()?.name().and_then(name)).unwrap_or("callback")
    }

    fn enclosing(n: Expr) -> impl Iterator<Item = Expr> {
        std::iter::successors(n.parent(), |n| n.parent()).take_while(|&n| !is_function_like_declaration(n))
    }

    fn argument(n: Expr, i: usize) -> Option<Expr> {
        n.arguments().get(i).copied()
    }

    impl Graph<'_> {
        /// Trace a registry base through bindings and functions returning it. A dynamic key stays separate.
        fn global(&mut self, n: Expr, seen: &mut HashSet<Expr>) -> Option<String> {
            let n = self.resolve(n);
            if !seen.insert(n) {
                return None;
            }
            if name(n) == Some("globalThis") {
                return Some("globalThis".into());
            }
            if let Some((base, key)) = member(n)
                && !key.is_empty()
            {
                return Some(format!("{}.{key}", self.global(base, seen)?));
            }
            let [from] = self.inputs.get(&n)?.as_slice() else { return None };
            self.global(*from, seen)
        }

        // A registry identity includes the resolved key, never the spelling of a caller's local.
        fn literal_key(&mut self, n: Expr) -> Option<&'static str> {
            let mut value = self.resolve(n);
            let mut seen = HashSet::new();
            while seen.insert(value) {
                if matches!(value.kind(), K::StringLiteral | K::NoSubstitutionTemplateLiteral | K::NumericLiteral) {
                    return name(value);
                }
                let [source] = self.inputs.get(&value)?.as_slice() else {
                    return None;
                };
                value = *source;
            }
            None
        }

        // Match a collection of continuations, including a drain in a nested success handler.
        fn waiters(&mut self, aliases: &HashSet<Expr>, uses: &mut BTreeSet<Participant>, conclusions: &mut BTreeSet<String>) {
            let mut queued = BTreeMap::<_, Vec<_>>::new();
            let mut drains = BTreeMap::<_, Vec<_>>::new();
            let candidates: Vec<_> = self
                .calls
                .iter()
                .filter_map(|&(call, target)| {
                    let (collection, method @ ("push" | "forEach")) = member(target)? else {
                        return None;
                    };
                    let (receiver, field) = member(collection)?;
                    Some((call, method, receiver, field))
                })
                .collect();
            for (call, method, base, field) in candidates {
                if field.is_empty() || !aliases.contains(&self.resolve(base)) {
                    continue;
                }
                let Some(arg) = argument(call, 0) else {
                    continue;
                };
                let callee = self.resolve(arg);
                if method == "push" {
                    queued.entry(field).or_default().push(call);
                } else if let Some(callback) = self.function(callee)
                    && let Some(param) = callback.parameters().first()
                    && self.calls.iter().any(|&(invoke, callee)| callee == *param && get_containing_function(invoke) == Some(callback))
                {
                    drains.entry(field).or_default().push(call);
                }
            }
            for (field, starts) in queued {
                for start in starts {
                    let Some(owner) = get_containing_function(start) else {
                        continue;
                    };
                    let mut found = false;
                    for &drain in drains.get(&field).into_iter().flatten() {
                        let Some(f) = get_containing_function(drain) else {
                            continue;
                        };
                        let after = |site: Expr| {
                            get_containing_function(site) == Some(owner) && site.end().source_offset() > start.end().source_offset()
                        };
                        if after(drain) || self.calls.iter().any(|&(invoke, target)| target == f && after(invoke)) {
                            uses.insert(self.at(drain, UseRole::Invoke, &format!("queued callbacks in {field}")));
                            conclusions.insert(format!("`{field}` has a drain in `{}`", function_name(f)));
                            found = true;
                        }
                    }
                    if found || !drains.contains_key(field) {
                        uses.insert(self.at(start, UseRole::Publish, &format!("waiter in {field}")));
                    }
                    if !found {
                        conclusions.insert(format!("no reachable callback drain found for `{field}`"));
                    }
                }
            }
        }

        fn protocols(&mut self, index: &mut MachineIndex) {
            let mut keys = BTreeMap::<String, Vec<(Expr, Expr)>>::new();
            for (expr, left, _) in self.assignments.clone() {
                if expr.as_binary_expression().operator_token.kind() != K::QuestionQuestionEqualsToken
                    || left.kind() != K::ElementAccessExpression
                {
                    continue;
                }
                let access = left.as_element_access_expression();
                let Some(path) = self.global(access.expression, &mut HashSet::new()) else { continue };
                let key = self.resolve(access.argument_expression);
                if let Some(function) = get_containing_function(expr)
                    && let Some(i) = function.parameters().iter().position(|&p| p == key)
                {
                    for (call, target) in self.calls.clone() {
                        if self.function(target) == Some(function)
                            && let Some(key) = argument(call, i).and_then(|n| self.literal_key(n))
                        {
                            keys.entry(format!("{path}[{key:?}]")).or_default().push((expr, call));
                        }
                    }
                } else if let Some(key) = self.literal_key(key) {
                    keys.entry(format!("{path}[{key:?}]")).or_default().push((expr, expr));
                }
            }
            for (id, roots) in keys {
                self.registry(index, id, &roots);
            }
            self.pending(index);
        }

        fn registry(&mut self, index: &mut MachineIndex, owner: String, roots: &[(Expr, Expr)]) {
            let mut uses = BTreeSet::new();
            let mut aliases = HashSet::new();
            let mut work = Vec::new();
            for &(registry, instance) in roots {
                uses.insert(self.at(registry, UseRole::Construct, &owner));
                uses.insert(self.at(instance, UseRole::Publish, &owner));
                work.push(instance);
            }
            let mut functions = HashSet::new();
            let mut effects = Vec::new();
            let mut guards = Vec::new();
            while let Some(value) = work.pop() {
                if !aliases.insert(value) {
                    continue;
                }
                work.extend(self.flows.get(&value).into_iter().flatten().copied());
                for (site, role, field) in self.events.get(&value).into_iter().flatten() {
                    let Some(function) = get_containing_function(*site) else { continue };
                    functions.insert(function);
                    if *role == UseRole::Mutate {
                        effects.push((function, *site, field.clone()));
                    } else if *role == UseRole::Read && required(*site) {
                        guards.push((function, *site, field.clone()));
                    }
                    uses.insert(self.at(*site, *role, field));
                }
            }
            if effects.is_empty() {
                return;
            }
            let mut phases = Vec::new();
            for &(call, target) in &self.calls {
                if functions.contains(&target) {
                    let edge = self.at(call, UseRole::Invoke, function_name(target));
                    uses.insert(edge.clone());
                    phases.push((get_containing_function(call), target, edge, call));
                }
            }
            effects.sort_by_key(|(_, site, _)| site.end().source_offset());
            guards.sort_by_key(|(_, site, _)| site.end().source_offset());
            let mut conclusions = BTreeSet::new();
            self.waiters(&aliases, &mut uses, &mut conclusions);
            for (reader, guard, field) in guards {
                let mut writes = effects.iter().filter(|(_, _, f)| *f == field).peekable();
                let present = writes.peek().is_some();
                let mut guard_call = false;
                for (parent, target, edge, call) in &phases {
                    if *target != reader {
                        continue;
                    }
                    guard_call = true;
                    let writers: Vec<_> = phases
                        .iter()
                        .filter(|(p, fn_, e, other)| {
                            *p == *parent
                                && e.file == edge.file
                                && *fn_ != reader
                                && same_block(*other, *call)
                                && writes.clone().any(|(writer, _, _)| writer == fn_)
                        })
                        .collect();
                    let before = writers.iter().any(|(_, _, e, _)| e.span.start < edge.span.start);
                    let status = if before {
                        "set before"
                    } else if !writers.is_empty() && !writes.clone().any(|(writer, _, _)| *writer == reader) {
                        "set too late for"
                    } else if !present {
                        "missing before"
                    } else if !phases.iter().any(|(_, callee, _, _)| writes.clone().any(|(writer, _, _)| writer == callee)) {
                        "has no observed setter call and is required by"
                    } else {
                        "required by"
                    };
                    conclusions.insert(format!("`{field}` {status} `{}`", function_name(reader)));
                }
                for (_, _, written) in effects.iter().filter(|(f, site, key)| {
                    *f == reader && field != *key && site.end().source_offset() > guard.end().source_offset() && same_block(guard, *site)
                }) {
                    let mut machine = Machine::new(vec![2, 2]);
                    machine.start(&[Some(0), Some(0)]);
                    if present {
                        machine.step(Transition { enabled: vec![], writes: vec![(0, Some(1))], cut: 1 });
                    }
                    machine.step(Transition { enabled: vec![(0, 1)], writes: vec![(1, Some(1))], cut: 2 });
                    machine.solve();
                    if present && machine.implies(2, &[(0, 0), (1, 1)]) {
                        conclusions.insert(format!("publishing `{written}` requires `{field}`"));
                    } else if !present && !guard_call {
                        conclusions.insert(format!("no writer for `{field}` before `{written}`"));
                    }
                }
            }
            // Keep the two arms of a conditional initialization separate. Awaiting a
            // registry cell and loading by a config member are different observed cuts.
            for read in self.reads.clone() {
                let Some((base, field)) = member(read) else {
                    continue;
                };
                if !aliases.contains(&self.resolve(base)) {
                    continue;
                }
                let Some(wait) = enclosing(read).find(|p| p.kind() == K::AwaitExpression) else {
                    continue;
                };
                let Some(branch) = enclosing(wait).find(|p| p.kind() == K::IfStatement) else {
                    continue;
                };
                let Some(test) = branch.expression() else {
                    continue;
                };
                let (condition, negated) =
                    if test.kind() == K::PrefixUnaryExpression && test.as_prefix_unary_expression().operator == K::ExclamationToken {
                        (operand(test), true)
                    } else {
                        (test, false)
                    };
                let Some(predicate) = name(condition) else {
                    continue;
                };
                let then = wait.end().source_offset() <= branch.as_if_statement().then_statement.end().source_offset();
                let enabled = then != negated;
                let operation = if let Some(callee) =
                    wait.expression().filter(|e| e.kind() == K::CallExpression).and_then(|e| e.expression()).and_then(name)
                {
                    format!("awaits `{callee}` using `{field}`")
                } else {
                    format!("awaits `{field}`")
                };
                conclusions.insert(format!("`{predicate} = {enabled}` {operation}"));
                uses.insert(self.at(wait, UseRole::Read, field));
            }
            if conclusions.is_empty() {
                return;
            }
            index.protocols.push(Protocol {
                at: self.at(roots[0].1, UseRole::Construct, &owner),
                owner,
                observations: uses.into_iter().collect(),
                conclusions: conclusions.into_iter().collect(),
            });
        }

        fn same(&mut self, a: Expr, b: Expr) -> bool {
            if let (Some((object, key)), Some((other, key2))) = (member(a), member(b)) {
                return key == key2 && !key.is_empty() && self.same(object, other);
            }
            if a.kind() == K::StringLiteral && b.kind() == K::StringLiteral {
                return a.text() == b.text();
            }
            self.resolve(a) == self.resolve(b)
        }

        /// A strict identity test must dominate the deletion and compare this key's own registered value.
        fn guard(&mut self, site: Expr, receiver: Expr, key: Option<Expr>, token: Expr) -> Option<Expr> {
            for branch in enclosing(site).filter(|n| n.kind() == K::IfStatement) {
                let condition = inner(branch.expression()?);
                if condition.kind() != K::BinaryExpression {
                    continue;
                }
                let test = condition.as_binary_expression();
                if test.operator_token.kind() != K::EqualsEqualsEqualsToken
                    || site.end().source_offset() > branch.as_if_statement().then_statement.end().source_offset()
                {
                    continue;
                }
                for (lookup, value) in [(test.left, test.right()), (test.right(), test.left)] {
                    if !self.same(token, value) {
                        continue;
                    }
                    if let Some(key) = key {
                        if lookup.kind() == K::CallExpression
                            && let Some((map, "get")) = lookup.expression().and_then(member)
                            && self.same(map, receiver)
                            && let Some(other) = argument(lookup, 0)
                            && self.same(other, key)
                        {
                            return Some(condition);
                        }
                    } else if self.same(receiver, lookup) {
                        return Some(condition);
                    }
                }
            }
            None
        }

        fn pending(&mut self, index: &mut MachineIndex) {
            for (set, callee) in self.calls.clone() {
                let Some((map, "set")) = member(callee) else { continue };
                let (Some(key), Some(token), Some(function)) = (argument(set, 0), argument(set, 1), get_containing_function(set)) else {
                    continue;
                };
                let binding = self.resolve(token);
                if binding.kind() != K::VariableDeclaration {
                    continue;
                }
                let Some(init) = binding.initializer().map(inner) else { continue };
                if init.kind() != K::CallExpression || !matches!(init.expression().and_then(member), Some((_, "finally"))) {
                    continue;
                }
                let Some(callback) = argument(init, 0) else { continue };
                let Some(delete) = self.calls.clone().into_iter().find_map(|(call, target)| {
                    let (object, "delete") = member(target)? else { return None };
                    (get_containing_function(call) == Some(callback) && self.same(map, object) && self.same(key, argument(call, 0)?))
                        .then_some(call)
                }) else {
                    continue;
                };
                // A prior lookup that returns the existing promise prevents replacement
                // altogether unless some path can first invalidate the registered token.
                let mut invalidations = Vec::new();
                let mut lookups = Vec::new();
                for (site, method) in self.calls.clone() {
                    let Some((receiver, op @ ("clear" | "delete" | "get" | "has"))) = member(method) else {
                        continue;
                    };
                    if !self.same(receiver, map) {
                        continue;
                    }
                    match op {
                        "clear" | "delete" if site != delete => invalidations.push(site),
                        "get" | "has"
                            if same_block(site, set)
                                && site.end().source_offset() < set.end().source_offset()
                                && argument(site, 0).is_some_and(|k| self.same(k, key)) =>
                        {
                            lookups.push(site)
                        }
                        _ => {}
                    }
                }
                if invalidations.is_empty()
                    && self.returns_early.clone().into_iter().any(|branch| {
                        if !same_block(branch, set) || branch.end().source_offset() >= set.end().source_offset() {
                            return false;
                        }
                        let Some(test) = branch.expression() else {
                            return false;
                        };
                        let test = self.resolve(test);
                        lookups.iter().any(|&lookup| lookup == test || lookup.parent() == Some(test))
                    })
                {
                    continue;
                }
                let guard = self.guard(delete, map, Some(key), token);
                let mut sites = BTreeSet::new();
                let owner = name(map).unwrap_or("pending").to_string();
                sites.insert(self.at(set, UseRole::Publish, &owner));
                sites.insert(self.at(delete, UseRole::Mutate, &owner));
                if let Some(g) = guard {
                    sites.insert(self.at(g, UseRole::Read, "registered identity"));
                }
                let mut conclusions = vec![if guarded_completion(guard.is_some(), true) {
                    "an earlier completion cannot delete its replacement".to_string()
                } else {
                    "an earlier completion can delete its replacement".to_string()
                }];
                if guarded_completion(guard.is_some(), false) {
                    conclusions.push("a different key keeps its pending request".into());
                }
                let mut relevant = HashSet::from([function]);
                for &(call, target) in &self.calls {
                    if get_containing_function(call) == Some(function) && is_function_like_declaration(target) {
                        relevant.insert(target);
                    }
                    if invalidations.contains(&call) {
                        sites.insert(self.at(call, UseRole::Mutate, "invalidate pending requests"));
                    }
                }
                let registries: Vec<_> = self
                    .calls
                    .iter()
                    .filter(|(call, _)| get_containing_function(*call).is_some_and(|f| relevant.contains(&f)))
                    .filter_map(|(_, callee)| match member(*callee) {
                        Some((base, "get" | "has")) => Some(base),
                        _ => None,
                    })
                    .collect();
                for (call, target) in self.calls.clone() {
                    if let Some((base, "set")) = member(target)
                        && registries.iter().any(|&r| self.same(base, r))
                        && let Some(writer) = get_containing_function(call)
                    {
                        relevant.insert(writer);
                        sites.insert(self.at(call, UseRole::Mutate, name(base).unwrap_or("registry")));
                    }
                }
                for &(call, target) in &self.calls {
                    if relevant.contains(&target) {
                        sites.insert(self.at(call, UseRole::Invoke, function_name(target)));
                    }
                }
                for update in self.updates.clone().into_iter().filter(|&n| get_containing_function(n) == Some(function)) {
                    let operand = operand(update);
                    if operand.kind() != K::Identifier {
                        continue;
                    }
                    let rev = self.resolve(operand);
                    let getters: Vec<_> =
                        self.flows.get(&rev).into_iter().flatten().copied().filter(|&v| is_function_like_declaration(v)).collect();
                    let clocks: Vec<_> =
                        self.calls.iter().filter_map(|&(call, target)| getters.contains(&target).then_some(call)).collect();
                    if clocks.is_empty() {
                        continue;
                    }
                    sites.insert(self.at(update, UseRole::Mutate, operand.text()));
                    self.acceptance(&clocks, &mut sites, &mut conclusions);
                }
                if sites.iter().map(|s| s.file).collect::<BTreeSet<_>>().len() < 2 && guard.is_some() {
                    continue;
                }
                index.protocols.push(Protocol {
                    at: self.at(set, UseRole::Publish, &owner),
                    owner,
                    observations: sites.into_iter().collect(),
                    conclusions,
                });
            }
        }

        // Prove the comparison reads the revision captured at request time, not
        // another property compared with the same clock elsewhere in the program.
        fn compares_revision(&mut self, clocks: &[Expr], field: &str, payload: Expr) -> Option<Expr> {
            if payload.kind() != K::ObjectLiteralExpression {
                return None;
            }
            for &item in payload.as_object_literal_expression().properties.nodes() {
                let Some(key) = item.name().and_then(name) else {
                    continue;
                };
                let saved = match item.kind() {
                    K::PropertyAssignment => item.initializer().unwrap(),
                    K::ShorthandPropertyAssignment => item.name().unwrap(),
                    _ => continue,
                };
                let saved = self.resolve(saved);
                if !clocks.iter().any(|&clock| clock.parent() == Some(saved) || clock == saved) {
                    continue;
                }
                for &clock in clocks {
                    let Some(parent) = clock.parent().filter(|n| n.kind() == K::BinaryExpression) else {
                        continue;
                    };
                    let test = parent.as_binary_expression();
                    if test.operator_token.kind() != K::EqualsEqualsEqualsToken {
                        continue;
                    }
                    let other = if test.left == clock { test.right() } else { test.left };
                    let Some((base, read)) = member(other) else {
                        continue;
                    };
                    if read != key {
                        continue;
                    }
                    let mut source = self.resolve(base);
                    let mut seen = HashSet::new();
                    while seen.insert(source) {
                        if member(source).is_some_and(|(_, origin)| origin == field) {
                            return Some(parent);
                        }
                        let Some([next]) = self.inputs.get(&source).map(Vec::as_slice) else {
                            break;
                        };
                        source = *next;
                    }
                }
            }
            None
        }

        fn acceptance(&mut self, clocks: &[Expr], sites: &mut BTreeSet<Participant>, conclusions: &mut Vec<String>) {
            for &clock in clocks {
                sites.insert(self.at(clock, UseRole::Read, "revision"));
            }
            for update in self.updates.clone() {
                let Some(function) = get_containing_function(update) else { continue };
                if !clocks.iter().any(|&clock| get_containing_function(clock) == Some(function)) {
                    continue;
                }
                let Some((line, counter)) = member(operand(update)) else { continue };
                let Some(generation) = update.parent().filter(|p| p.kind() == K::VariableDeclaration) else { continue };
                let mut writes = Vec::new();
                for (write, dest, rhs) in self.assignments.clone() {
                    if let Some((base, field)) = member(dest)
                        && self.same(line, base)
                    {
                        writes.push((write, dest, rhs, field));
                    }
                }
                for &(write, dest, rhs, field) in &writes {
                    if self.resolve(rhs) == generation {
                        let check = self.tests.clone().into_iter().find(|&n| {
                            let b = n.as_binary_expression();
                            b.operator_token.kind() == K::LessThanEqualsToken
                                && self.resolve(b.left) == generation
                                && self.same(b.right(), dest)
                                && same_block(n, write)
                                && n.end().source_offset() < write.end().source_offset()
                                && n.parent().is_some_and(|p| {
                                    p.kind() == K::IfStatement && p.as_if_statement().then_statement.kind() == K::ReturnStatement
                                })
                        });
                        let Some(&(answer, _, payload, record)) = writes.iter().find(|&&(site, _, value, _)| {
                            same_block(site, write)
                                && site.end().source_offset() > write.end().source_offset()
                                && value.kind() == K::ObjectLiteralExpression
                        }) else {
                            continue;
                        };
                        let comparison = self.compares_revision(clocks, record, payload);
                        let (ordered, fresh) = crate::program::relations::answers(check.is_some(), comparison.is_some(), true);
                        if let Some(n) = check {
                            sites.insert(self.at(n, UseRole::Read, "accepted generation"));
                        }
                        if let Some(n) = comparison {
                            sites.insert(self.at(n, UseRole::Read, "captured revision"));
                        }
                        sites.insert(self.at(update, UseRole::Mutate, counter));
                        sites.insert(self.at(write, UseRole::Mutate, field));
                        sites.insert(self.at(answer, UseRole::Publish, record));
                        conclusions.push(
                            if ordered {
                                "an earlier answer cannot overwrite a newer accepted result"
                            } else {
                                "an earlier answer can overwrite a newer accepted result"
                            }
                            .into(),
                        );
                        conclusions.push(
                            if fresh {
                                "a fresh hit checks the current revision"
                            } else {
                                "a response from an earlier revision can be reused"
                            }
                            .into(),
                        );
                    }
                    for delete in self.deletes.clone() {
                        if !delete.expression().is_some_and(|n| self.same(n, dest)) {
                            continue;
                        }
                        let guard = self.guard(delete, dest, None, rhs);
                        sites.insert(self.at(write, UseRole::Publish, field));
                        sites.insert(self.at(delete, UseRole::Mutate, field));
                        if let Some(n) = guard {
                            sites.insert(self.at(n, UseRole::Read, "current request"));
                        }
                        conclusions.push(
                            if guarded_completion(guard.is_some(), true) {
                                "only the current request clears its line"
                            } else {
                                "an old completion can clear the current line"
                            }
                            .into(),
                        );
                    }
                }
            }
        }
    }

    fn direct_guard(assignment: Expr) -> Option<(Expr, bool)> {
        let statement = assignment.parent().filter(|p| p.kind() == K::ExpressionStatement)?;
        let parent = statement.parent()?;
        let (branch, positive) = if parent.kind() == K::IfStatement {
            (parent, parent.as_if_statement().then_statement == statement)
        } else if parent.kind() == K::Block {
            let list = parent.statements();
            let at = list.iter().position(|&s| s == statement)?;
            if at == 0 {
                let branch = parent.parent().filter(|p| p.kind() == K::IfStatement)?;
                (branch, branch.as_if_statement().then_statement == parent)
            } else {
                let prev = list[at - 1];
                if prev.kind() != K::IfStatement
                    || prev.as_if_statement().then_statement.kind() != K::ReturnStatement
                    || prev.as_if_statement().else_statement.is_some()
                {
                    return None;
                }
                (prev, false)
            }
        } else {
            return None;
        };
        let condition = inner(branch.expression()?);
        if condition.kind() == K::PrefixUnaryExpression && condition.as_prefix_unary_expression().operator == K::ExclamationToken {
            Some((operand(condition), !positive))
        } else {
            Some((condition, positive))
        }
    }

    fn same_block(left: Expr, right: Expr) -> bool {
        let block = |n| enclosing(n).find(|p| matches!(p.kind(), K::Block | K::SourceFile | K::CaseClause | K::DefaultClause));
        block(left).is_some_and(|b| Some(b) == block(right))
    }

    fn operand(n: Expr) -> Expr {
        if n.kind() == K::PrefixUnaryExpression { n.as_prefix_unary_expression().operand } else { n.as_postfix_unary_expression().operand }
    }

    fn required(n: Expr) -> bool {
        let Some(parent) = n.parent() else {
            return false;
        };
        let call = if parent.kind() == K::BinaryExpression
            && parent.as_binary_expression().operator_token.kind() == K::EqualsEqualsEqualsToken
            && parent.as_binary_expression().right().kind() == K::TrueKeyword
        {
            parent.parent()
        } else {
            Some(parent)
        };
        if let Some(call) = call
            && call.kind() == K::CallExpression
            && call.expression().and_then(name).is_some_and(|f| f.starts_with("assert") || f == "invariant")
        {
            return true;
        }
        parent.kind() == K::PrefixUnaryExpression
            && parent.as_prefix_unary_expression().operator == K::ExclamationToken
            && parent.parent().is_some_and(|p| {
                p.kind() == K::IfStatement && matches!(p.as_if_statement().then_statement.kind(), K::ThrowStatement | K::ReturnStatement)
            })
    }
}

#[cfg(test)]
mod exclusive_types {
    use super::super::typecheck;
    use super::participants::diagnostics;
    use crate::config::{Filters, Policy};
    use crate::program::relations::MachineIndex;
    use crate::snapshot::Snapshot;
    use std::collections::BTreeMap;

    #[test]
    fn a_changed_or_relocated_error_cannot_hide_behind_the_same_error_code() {
        let source = "const good: string = 'ok'; const bad: string = 7;";
        let snapshot = Snapshot::from_texts(&[("state.ts", source)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let change = |from: &str, to: &str| {
            let start = source.find(from).unwrap() as u32;
            (0, crate::finding::Span { start, end: start + from.len() as u32, ..Default::default() }, to.to_string())
        };
        let files = std::collections::BTreeSet::from([0]);
        let check = |edits: &[_]| MachineIndex::check_edits(&program, &files, edits);
        assert!(check(&[change("'ok'", "'longer'")]));
        assert!(!check(&[change("'ok'", "0")]));
        assert!(!check(&[change("7", "'ok'")]));
        assert!(!check(&[change("'ok'", "7"), change("7", "'ok'")]));
    }

    #[test]
    fn strict_assignment_checks_the_generated_type_with_both_optional_property_settings() {
        let snapshot = Snapshot::from_texts(&[(
            "state.ts",
            "interface Task { done?: string; failed?: string; queued?: string }
            const a: Task = { done:'ok' }; const b: Task = { failed:'no' }; const c: Task = { queued:'later' };",
        )]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let index = MachineIndex::build(&program);
        let group = &index.groups(&program, (0, 0))[0];
        let machine = &program.files[0].machines[0];
        let variants = group.union.iter().map(|cube| group.variant(machine, cube, true)).collect::<Vec<_>>().join(" | ");
        typecheck::on_checker_thread(|| {
            for exact in [false, true] {
                let check = |value: &str| {
                    let source = format!("type Task = {variants}; const value={value}; const task:Task = value;");
                    let files = BTreeMap::from([("/state.ts".to_string(), source)]);
                    diagnostics(&files, &Default::default(), exact).into_iter().map(|d| d.code).collect::<Vec<_>>()
                };
                assert_eq!(check("{done:'ok',failed:'bad'}"), [2322]);
                assert!(check("{queued:'later'}").is_empty());
                assert_eq!(check("{done:'ok',failed:undefined}"), if exact { vec![2375] } else { Vec::new() });
            }
        })
        .unwrap();
    }
}
