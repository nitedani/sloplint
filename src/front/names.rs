//! The member names one file reads, writes, and writes as string literals.
//!
//! Read: `x.m`, `x?.m()`, `const { m } = x`, `({ m }) =>`, `({ m } = x)`. Written: `x.m = v`,
//! `{ m: v }`, `{ m() {} }`, `<C m={v} />`, a class field with a value or a parameter property.
//! `x.m += v` and `x.m++` do both. Quoted: every string literal short enough to be a name, so
//! `x['m']`, `'m' in x`, `{ 'm': v }`, `Pick<T, 'm'>` and a member keyed as `'m'` all land here.
//! A unit that serializes (`JSON.stringify`, `postMessage`, `*.json(v)`, `write*`) reads every
//! member it writes: what it builds leaves the program whole.

use super::local::{self, Cx};
use crate::model::NameUses;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentOperator, BindingPattern, CallExpression, Expression, JSXAttributeName, MethodDefinitionKind, ObjectPropertyKind,
    SimpleAssignmentTarget, UnaryOperator,
};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub fn names(cx: &Cx) -> NameUses {
    let mut read = BTreeSet::new();
    let mut mutated = BTreeSet::new();
    let mut quoted = BTreeSet::new();
    let mut writes: Vec<(Option<NodeId>, &str)> = Vec::new();
    let mut serializing = BTreeSet::new();
    for node in cx.nodes() {
        let id = node.id();
        let written = match node.kind() {
            AstKind::StaticMemberExpression(m) => {
                let name = m.property.name.as_str();
                let operator = assignment(cx, id);
                if operator != Some(AssignmentOperator::Assign) {
                    read.insert(name);
                }
                if operator.is_some() {
                    mutated.insert(name);
                }
                operator.map(|_| name)
            }
            AstKind::UpdateExpression(e) => match &e.argument {
                SimpleAssignmentTarget::StaticMemberExpression(m) => {
                    let name = m.property.name.as_str();
                    mutated.insert(name);
                    Some(name)
                }
                _ => None,
            },
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
                if let Some(m) = u.argument.get_inner_expression().as_member_expression()
                    && let Some(name) = m.static_property_name().and_then(|n| n.as_str())
                {
                    mutated.insert(name);
                }
                None
            }
            AstKind::ObjectProperty(p) => local::key_name(&p.key),
            AstKind::ObjectMethodProperty(p) => local::key_name(&p.key),
            AstKind::PropertyDefinition(p) if p.value.is_some() => local::key_name(&p.key),
            AstKind::MethodDefinition(m) if m.kind != MethodDefinitionKind::Constructor => local::key_name(&m.key),
            AstKind::FormalParameter(p) if p.accessibility.is_some() || p.readonly || p.r#override => match &p.pattern {
                BindingPattern::BindingIdentifier(binding) => Some(binding.name.as_str()),
                _ => None,
            },
            AstKind::JSXAttribute(a) => match &a.name {
                JSXAttributeName::Identifier(name) => Some(name.name.as_str()),
                JSXAttributeName::NamespacedName(_) => None,
            },
            AstKind::BindingProperty(p) => {
                read.extend(local::key_name(&p.key));
                None
            }
            AstKind::AssignmentTargetPropertyIdentifier(p) => {
                read.insert(p.binding.name.as_str());
                None
            }
            AstKind::AssignmentTargetPropertyProperty(p) => {
                read.extend(local::key_name(&p.name));
                None
            }
            AstKind::StringLiteral(s) => {
                quoted.extend(s.value.as_str().filter(|s| is_name_like(s)));
                None
            }
            AstKind::TemplateLiteral(t) if t.expressions.is_empty() => {
                let cooked = t.quasis.first().and_then(|q| q.value.cooked.as_ref()).and_then(|c| c.as_str());
                quoted.extend(cooked.filter(|s| is_name_like(s)));
                None
            }
            AstKind::CallExpression(call) => {
                if serializes(call) {
                    serializing.insert(unit(cx, id));
                }
                // `Object.assign(target, { m: ... })` mutates `target`'s fields when `target` is not a fresh literal.
                if local::callee_chain(&call.callee) == ["Object", "assign"]
                    && call
                        .arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|t| !matches!(t.get_inner_expression(), Expression::ObjectExpression(_)))
                {
                    for arg in call.arguments.iter().skip(1) {
                        if let Some(Expression::ObjectExpression(obj)) = arg.as_expression().map(Expression::get_inner_expression) {
                            for prop in &obj.properties {
                                if let ObjectPropertyKind::ObjectProperty(p) = prop
                                    && let Some(name) = local::key_name(&p.key)
                                {
                                    mutated.insert(name);
                                }
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        };
        if let Some(name) = written {
            writes.push((unit(cx, id), name));
        }
    }
    let mut written = BTreeSet::new();
    for (unit, name) in writes {
        written.insert(name);
        if serializing.contains(&unit) {
            read.insert(name);
        }
    }
    let owned = |set: BTreeSet<&str>| set.into_iter().map(String::from).collect();
    NameUses { read: owned(read), written: owned(written), mutated: owned(mutated), quoted: owned(quoted) }
}

/// The operator of the assignment `node` is the target of: `x.m = v`, `x.m ??= v`, `[x.m] = v`.
fn assignment(cx: &Cx, node: NodeId) -> Option<AssignmentOperator> {
    let mut child = node;
    loop {
        let (parent, kind) = cx.parent(child);
        let at = cx.semantic.nodes().kind(child).span();
        match kind {
            AstKind::TSNonNullExpression(_) | AstKind::TSAsExpression(_) | AstKind::TSSatisfiesExpression(_) => child = parent,
            AstKind::ArrayAssignmentTarget(_)
            | AstKind::ObjectAssignmentTarget(_)
            | AstKind::AssignmentTargetWithDefault(_)
            | AstKind::AssignmentTargetPropertyProperty(_)
            | AstKind::AssignmentTargetRest(_) => return Some(AssignmentOperator::Assign),
            AstKind::AssignmentExpression(e) => return (e.left.span() == at).then_some(e.operator),
            AstKind::ForInStatement(s) => return (s.left.span() == at).then_some(AssignmentOperator::Assign),
            AstKind::ForOfStatement(s) => return (s.left.span() == at).then_some(AssignmentOperator::Assign),
            _ => return None,
        }
    }
}

/// The function `node` runs as part of: the innermost one around it that is not passed straight to
/// a call or called where it is written; `None` at module level.
fn unit(cx: &Cx, node: NodeId) -> Option<NodeId> {
    let functions = cx.ancestors(node).filter(|(_, kind)| matches!(kind, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)));
    functions.map(|(id, _)| id).find(|id| !matches!(cx.parent(*id).1, AstKind::CallExpression(_) | AstKind::NewExpression(_)))
}

/// `JSON.stringify(v)`, `postMessage(v)`, `res.json(v)`, `writeFile(p, v)`: the value leaves the program.
fn serializes(call: &CallExpression) -> bool {
    let name = match call.callee.get_inner_expression() {
        Expression::Identifier(id) => id.name.as_str(),
        Expression::StaticMemberExpression(m) if m.property.name == "stringify" => {
            return matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "JSON");
        }
        Expression::StaticMemberExpression(m) => m.property.name.as_str(),
        _ => return false,
    };
    name == "postMessage" || name == "json" && !call.arguments.is_empty() || name.starts_with("write")
}

/// A string that could name a member: short, with no whitespace.
fn is_name_like(s: &str) -> bool {
    !s.is_empty() && s.len() <= 64 && !s.contains(char::is_whitespace)
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::NameUses;
    use crate::snapshot::Snapshot;

    fn names(text: &str) -> NameUses {
        let snapshot = Snapshot::from_texts(&[("src/a.tsx", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        program.files.into_iter().next().unwrap().names
    }

    fn has(list: &[String], name: &str) -> bool {
        list.iter().any(|n| n == name)
    }

    #[test]
    fn member_reads_and_destructuring_are_reads() {
        let uses = names(
            "export function f(o: any, { b, c: alias }: any) {\n  const { d } = o\n  let e\n  ;({ e, f: e } = o)\n  for (const { h } of o) e = h\n  return o.a + o?.g() + alias + d + e\n}\n",
        );
        assert_eq!(uses.read, ["a", "b", "c", "d", "e", "f", "g", "h"]);
        assert!(uses.written.is_empty(), "{:?}", uses.written);
    }

    #[test]
    fn assignments_literals_jsx_and_class_members_are_writes() {
        let uses = names(
            "class K { m = 1; n?: number; constructor(private p: number) {} get q() { return 1 } }\n\
             export function f(o: any) {\n  o.a = 1\n  o.b += 1\n  o.c++\n  ;[o.d] = [1]\n  o.e!.x = 2\n  ;({ y: o.z } = o)\n  return { g: 1, h() {}, ...{ i: 2 }, K, el: <C j={1} /> }\n}\n",
        );
        assert_eq!(uses.written, ["K", "a", "b", "c", "d", "el", "g", "h", "i", "j", "m", "p", "q", "x", "z"]);
        // `+=` and `++` read the old value; `o.e!.x = 2` reads `e`; `({ y: o.z } = o)` reads `y`.
        assert_eq!(uses.read, ["b", "c", "e", "y"]);
    }

    #[test]
    fn string_literals_short_enough_to_be_names_are_quoted() {
        let uses = names(
            "type P = Pick<T, 'asOf'>\ninterface T { 'app.page': number; asOf?: number }\n\
             export const f = (o: any) => o['k'] ?? ('m' in o ? `n` : `x${o}`) ?? 'two words'\n",
        );
        assert_eq!(uses.quoted, ["app.page", "asOf", "k", "m", "n"]);
    }

    #[test]
    fn a_unit_that_serializes_reads_what_it_writes() {
        let uses = names(
            "export function save(rows: any[]) {\n  const out = rows.map(r => ({ kept: r }))\n  return JSON.stringify(out)\n}\n\
             export function post(w: any) { w.postMessage({ sent: 1 }) }\n\
             export function reply(res: any) { res.json({ answered: 1 }) }\n\
             export function store(fs: any, o: any) { o.stored = 1; fs.writeFileSync('p', o) }\n\
             export function parse(res: any) { res.json(); return { parsed: 1 } }\n\
             export function later() { const o = { built: 1 }; return () => JSON.stringify(o) }\n",
        );
        assert_eq!(uses.written, ["answered", "built", "kept", "parsed", "sent", "stored"]);
        for name in ["answered", "kept", "sent", "stored"] {
            assert!(has(&uses.read, name), "{name} is serialized: {:?}", uses.read);
        }
        // `res.json()` parses, and the arrow `later` returns is a function of its own.
        for name in ["parsed", "built"] {
            assert!(!has(&uses.read, name), "{name} is not serialized: {:?}", uses.read);
        }
    }
}
