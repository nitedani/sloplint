//! State machines: pieces of state with a small domain, read from React cells, class fields,
//! module and closure `let`s and the optional fields of object types, with the writes each run makes.
//!
//! A batch is what one run writes before other code can read the slots: the walk follows every path
//! through a function, keeps the paths whose writes differ apart, and ends a batch at `await`,
//! `yield` and, outside React, at a call that may run code reading the slots. Whatever the walk
//! does not follow becomes one batch per write, which is still sound: more batches only add states.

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

/// Distinct path states a function's walk keeps before its writes fall back to one batch each.
const PATHS: usize = 256;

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
type Op = (u16, SlotValue);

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
    let others: BTreeSet<&str> = writes.iter().filter(|w| w.receiver == Receiver::Other).map(|w| w.name.as_str()).collect();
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
                d.open |= whole_open || others.contains(d.name.as_str());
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
/// assigns. An exported module `let` is open.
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
                    draft.open = cx.is_exported(symbol);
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
    let mut assigned: Option<BTreeSet<String>> = None;
    for node in cx.nodes() {
        let (id, members, span) = match node.kind() {
            AstKind::TSInterfaceDeclaration(i) if i.type_parameters.is_none() && i.extends.is_empty() => (&i.id, &i.body.body, i.span),
            AstKind::TSTypeAliasDeclaration(a) if a.type_parameters.is_none() => match &a.type_annotation {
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
        let assigned = assigned.get_or_insert_with(|| member_writes(cx).into_iter().map(|w| w.name).collect());
        let slots: Vec<StateSlot> = domains
            .iter()
            .map(|(d, domain)| StateSlot {
                name: d.name.clone(),
                domain: domain.clone(),
                start: Vec::new(),
                type_text: type_text(cx, d.annotation, domain),
                span: cx.span(d.span.start, d.span.end),
                open: assigned.contains(&d.name),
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

    /// Each construction site's fields, or `None` when some value of the type may come from where
    /// the file cannot be followed.
    fn find(&self) -> Option<Vec<Vec<LiteralField>>> {
        let mut out = Vec::new();
        for &reference in &self.references {
            let (position, whole) = self.position(reference)?;
            for value in self.values(position)? {
                if !self.site(value, whole, &mut out) {
                    return None;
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
                for call in cx.only_calls(cx.function_symbol(function)?)? {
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
            literal.and_then(|l| literals.iter().position(|x| *x == l)).map_or(SlotValue::Any, |i| SlotValue::Literal(i as u16))
        }
        SlotDomain::Nullable => presence(cx, e, 0),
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
    match (string_value(inner), presence(cx, e, 0)) {
        (Some(text), _) => Built::Text(text),
        (None, SlotValue::Null) => Built::Nothing,
        (None, SlotValue::Set) => Built::Set,
        (None, _) => Built::Any,
    }
}

/// `Null` for nothing, `Set` for a value that cannot be `null` or `undefined`, `Any` when the code
/// does not say.
fn presence(cx: &Cx, e: &Expression, depth: u8) -> SlotValue {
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
            let (a, b) = (presence(cx, &c.consequent, depth), presence(cx, &c.alternate, depth));
            if a == b { a } else { SlotValue::Any }
        }
        Expression::LogicalExpression(l) if l.operator != LogicalOperator::And => {
            if presence(cx, &l.right, depth) == SlotValue::Set {
                SlotValue::Set
            } else {
                SlotValue::Any
            }
        }
        Expression::Identifier(id) if depth < 3 => declared_presence(cx, id, depth),
        _ => SlotValue::Any,
    }
}

/// A binding's presence from its declaration: a `const`'s initializer, or a type without `null`.
fn declared_presence(cx: &Cx, id: &IdentifierReference, depth: u8) -> SlotValue {
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return SlotValue::Any };
    let declaration = scoping.symbol_declaration(symbol);
    let declared = |t: &TSTypeAnnotation| if never_nullish(&t.type_annotation) { SlotValue::Set } else { SlotValue::Any };
    match cx.semantic.nodes().kind(declaration) {
        AstKind::VariableDeclarator(d) => {
            let constant = matches!(cx.parent(declaration).1, AstKind::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const);
            match (&d.type_annotation, &d.init) {
                (Some(t), _) => declared(t),
                (None, Some(init)) if constant => presence(cx, init, depth + 1),
                _ => SlotValue::Any,
            }
        }
        AstKind::FormalParameter(p) if !p.optional && p.initializer.is_none() => {
            p.type_annotation.as_deref().map_or(SlotValue::Any, declared)
        }
        _ => SlotValue::Any,
    }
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
    if kept.len() < 2 || kept.len() > usize::from(u16::MAX) {
        return None;
    }
    let nodes = cx.semantic.nodes();
    let mut ops: BTreeMap<NodeId, Vec<Op>> = BTreeMap::new();
    for (slot, (draft, domain)) in kept.iter().enumerate() {
        for &(node, w) in &draft.writes {
            ops.entry(node).or_default().push((slot as u16, value(cx, w, domain)));
        }
    }
    let initial: Vec<Vec<SlotValue>> = kept.iter().map(|(d, domain)| d.start.iter().map(|&w| value(cx, w, domain)).collect()).collect();
    let root = cx.nodes().next().map(|n| n.id());
    let sources: BTreeMap<NodeId, NodeId> = ops.keys().filter_map(|&node| Some((node, cx.enclosing_function(node).or(root)?))).collect();
    let mut spans: Vec<(SourceSpan, NodeId)> = ops.keys().map(|&n| (nodes.kind(n).span(), n)).collect();
    spans.sort_unstable_by_key(|(s, n)| (s.start, *n));
    let mut batches: BTreeMap<State, SourceSpan> = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut coarse = false;
    let mut start = initial.clone();
    let ctor_exposes = constructor.is_some_and(|c| constructor_exposes_this(cx, c));
    for source in sources.values().copied().collect::<BTreeSet<_>>() {
        let initializing = Some(source) == constructor;
        let mut walk = Walk {
            cx,
            ops: &ops,
            spans: &spans,
            sources: &sources,
            source,
            breaks: kind != MachineKind::Component && (!initializing || ctor_exposes),
            batches: BTreeSet::new(),
            visited: BTreeSet::new(),
            overflow: false,
        };
        let ends = walk.run();
        let at = nodes.kind(source).span();
        if walk.overflow {
            coarse = true;
            for (&node, _) in sources.iter().filter(|(_, s)| **s == source) {
                visited.insert(node);
                for &(slot, value) in &ops[&node] {
                    if initializing && !ctor_exposes {
                        start[slot as usize].push(value);
                    } else {
                        batches.entry(vec![(slot, value)]).or_insert(at);
                    }
                }
            }
            continue;
        }
        visited.extend(walk.visited);
        if initializing && !ctor_exposes {
            // Proved by AST scan: the constructor never reads or exposes `this` before returning.
            for (slot, values) in start.iter_mut().enumerate() {
                values.clear();
                for end in &ends {
                    match end.iter().find(|op| usize::from(op.0) == slot) {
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
                batches.entry(batch).or_insert(at);
            }
        }
    }
    for (node, list) in &ops {
        if !visited.contains(node) {
            coarse = true;
            for &op in list {
                batches.entry(vec![op]).or_insert(nodes.kind(*node).span());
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
    let batches = batches.into_iter().map(|(writes, at)| Batch { writes, span: cx.span(at.start, at.end) }).collect();
    Some(StateMachine { kind, name, anchor, span: cx.span(span.start, span.end), slots, batches, constructed: Vec::new(), coarse })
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
    overflow: bool,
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
        a.append(&mut b);
        self.capped(a)
    }

    fn capped(&mut self, paths: Paths) -> Paths {
        if paths.len() > PATHS {
            self.overflow = true;
            return Paths::from([State::new()]);
        }
        paths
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
        let written = paths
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
            .collect();
        self.capped(written)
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
            if back.is_subset(&head) || self.overflow {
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
        flow.next = self.capped(exit);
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
        flow.next = self.capped(exit);
        flow
    }

    /// `try`: the `catch` starts from any state the block reached; the `finally` runs on every way out.
    fn attempt(&mut self, t: &'a TryStatement<'a>, paths: Paths) -> Flow {
        let mut tried = self.statements(&t.block.body, paths.clone());
        let mut flow = Flow::next(std::mem::take(&mut tried.next));
        flow.returned.append(&mut tried.returned);
        flow.broke.append(&mut tried.broke);
        flow.continued.append(&mut tried.continued);
        match &t.handler {
            Some(handler) => {
                let entry = self.union(std::mem::take(&mut tried.thrown), paths);
                let mut caught = self.statements(&handler.body.body, entry);
                let next = std::mem::take(&mut caught.next);
                flow.next = self.union(std::mem::take(&mut flow.next), next);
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
                    Some(m) => self.member(m, paths, thrown),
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
                Some(m) => self.member(m, paths, thrown),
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

    /// The part of a callee evaluated before the arguments: a method's object.
    fn callee(&mut self, callee: &'a Expression<'a>, paths: Paths, thrown: &mut Paths) -> Paths {
        match callee.as_member_expression() {
            Some(m) => self.member(m, paths, thrown),
            None => self.expression(callee, paths, thrown),
        }
    }

    /// The arguments, then the call: a setter writes, any other call may throw, and outside React
    /// may run code that reads the slots.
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
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, policy: &policy };
        let mut facts = crate::front::facts(&RepoPath::new("src/a.ts"), text, &file).unwrap();
        assert_eq!(facts.machines.len(), 1, "{:?}", facts.machines);
        facts.machines.remove(0)
    }

    /// Each batch as `slot=value` pairs, sorted.
    fn batches(machine: &StateMachine) -> Vec<String> {
        let write = |&(slot, value): &(u16, crate::model::SlotValue)| format!("{}={value:?}", machine.slots[usize::from(slot)].name);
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
    fn past_the_path_limit_every_write_is_a_batch_of_its_own_and_the_machine_says_so() {
        let names: Vec<String> = (0..9).map(|i| format!("s{i}")).collect();
        let lets: String = names.iter().map(|n| format!("let {n} = false\n")).collect();
        let ifs: String = names.iter().map(|n| format!("  if (Math.random() > 0.5) {n} = true\n  else {n} = false\n")).collect();
        let machine = machine(&format!("{lets}export function f() {{\n{ifs}}}\n"));
        assert!(machine.coarse);
        let expected: Vec<String> = {
            let mut all: Vec<String> = names.iter().flat_map(|n| [format!("{n}=False"), format!("{n}=True")]).collect();
            all.sort();
            all
        };
        assert_eq!(batches(&machine), expected);
    }
}
