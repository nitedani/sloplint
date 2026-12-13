//! A function body, or a module's own statements, as the clone engine reads it: one element per
//! simple statement, and a header, the places between its parts and an end per compound statement,
//! in source order.

use super::fingerprint::{self, marker};
use super::local::Cx;
use crate::model::{Element, Mask};
use oxc_ast::AstKind;
use oxc_ast::ast::{ArrowFunctionBody, Statement};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;
use oxc_syntax::node::GetNodeId;
use std::collections::HashMap;

const END: u8 = 0;
const ELSE: u8 = 1;
const CATCH: u8 = 2;
const FINALLY: u8 = 3;

pub fn elements(cx: &Cx, function: NodeId) -> Vec<Element> {
    let mut linear = Linear { cx, unit: Some(function), locals: HashMap::new(), out: Vec::new() };
    match cx.semantic.nodes().kind(function) {
        AstKind::Function(f) => f.body.iter().for_each(|b| linear.statements(&b.statements)),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => linear.statements(&b.statements),
            body => {
                let expression = body.as_expression().expect("an arrow body is a block or an expression");
                linear.node(expression.node_id(), &[]);
            }
        },
        _ => {}
    }
    linear.out
}

/// The module's own statements: a function or class declaration is one element, without its bodies.
pub fn statements(cx: &Cx) -> Vec<Element> {
    let mut linear = Linear { cx, unit: None, locals: HashMap::new(), out: Vec::new() };
    linear.statements(&cx.semantic.nodes().program().body);
    linear.out
}

struct Linear<'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    /// The function whose body this is; `None` for the module.
    unit: Option<NodeId>,
    locals: HashMap<SymbolId, u32>,
    out: Vec<Element>,
}

impl Linear<'_, '_, '_> {
    /// An element for `node` without the statements in `skip`, which come after it. A statement
    /// shaped like the one before it joins that element: a run of `set.add("…")` is a table, and
    /// a table is one element, like an object literal.
    fn node(&mut self, node: NodeId, skip: &[NodeId]) {
        let semantic = self.cx.semantic;
        let masked = fingerprint::masked(semantic, node, skip);
        let (hash, locals, weighted) = match self.unit {
            Some(unit) => {
                let e = fingerprint::element(semantic, node, unit, skip, &mut self.locals);
                (e.hash, e.locals, e.weighted)
            }
            None => (masked.exact, Vec::new(), false),
        };
        let span = semantic.nodes().kind(node).span();
        if let Some(last) = self.out.last_mut().filter(|last| last.hash == hash && skip.is_empty()) {
            last.span.end = span.end;
            last.bare = xxhash_rust::xxh3::xxh3_64(&[last.bare.to_le_bytes(), masked.bare.to_le_bytes()].concat());
            last.masks.extend(masked.masks);
            return;
        }
        let span = self.cx.span(span.start, span.end);
        self.out.push(Element { hash, locals, weighted, span, bare: masked.bare, masks: masked.masks });
    }

    fn marker(&mut self, node: NodeId, place: u8) {
        let kind = self.cx.semantic.nodes().kind(node);
        let span = kind.span();
        let span = self.cx.span(span.end, span.end);
        self.out.push(Element { hash: marker(&kind, place), locals: Vec::new(), weighted: false, span, bare: 0, masks: Vec::new() });
    }

    fn statements(&mut self, statements: &[Statement]) {
        for statement in statements {
            self.statement(statement);
        }
    }

    /// A block's statements, or a lone statement as a branch or loop body.
    fn body(&mut self, statement: &Statement) {
        match statement {
            Statement::BlockStatement(b) => self.statements(&b.body),
            statement => self.statement(statement),
        }
    }

    fn statement(&mut self, statement: &Statement) {
        let id = statement.node_id();
        match statement {
            Statement::BlockStatement(b) => {
                self.node(id, &b.body.iter().map(GetNodeId::node_id).collect::<Vec<_>>());
                self.statements(&b.body);
                self.marker(id, END);
            }
            Statement::IfStatement(s) => {
                let alternate = s.alternate.as_ref();
                let skip: Vec<NodeId> = std::iter::once(s.consequent.node_id()).chain(alternate.map(GetNodeId::node_id)).collect();
                self.node(id, &skip);
                self.body(&s.consequent);
                if let Some(alternate) = alternate {
                    self.marker(id, ELSE);
                    self.body(alternate);
                }
                self.marker(id, END);
            }
            Statement::ForStatement(s) => self.looped(id, &s.body),
            Statement::ForInStatement(s) => self.looped(id, &s.body),
            Statement::ForOfStatement(s) => self.looped(id, &s.body),
            Statement::WhileStatement(s) => self.looped(id, &s.body),
            Statement::DoWhileStatement(s) => self.looped(id, &s.body),
            Statement::LabeledStatement(s) => self.looped(id, &s.body),
            Statement::TryStatement(s) => {
                let handler = s.handler.as_ref();
                let mut skip = vec![s.block.node_id()];
                skip.extend(handler.map(|h| h.body.node_id()));
                skip.extend(s.finalizer.as_ref().map(|f| f.node_id()));
                let at = self.out.len();
                self.node(id, &skip);
                self.statements(&s.block.body);
                // `try { save() } catch {}` is `save()` behind a mask.
                if handler.is_some_and(|h| h.body.body.is_empty()) && s.finalizer.is_none() && s.block.body.len() == 1 {
                    let inner = &self.out[at + 1];
                    let masks = std::iter::once(Mask::EmptyCatch { call: false }).chain(inner.masks.iter().cloned()).collect();
                    (self.out[at].bare, self.out[at].masks) = (inner.bare, masks);
                }
                if let Some(handler) = handler {
                    self.marker(id, CATCH);
                    self.statements(&handler.body.body);
                }
                if let Some(finalizer) = &s.finalizer {
                    self.marker(id, FINALLY);
                    self.statements(&finalizer.body);
                }
                self.marker(id, END);
            }
            Statement::SwitchStatement(s) => {
                let consequents = s.cases.iter().flat_map(|c| c.consequent.iter().map(GetNodeId::node_id));
                self.node(id, &consequents.collect::<Vec<_>>());
                for case in &s.cases {
                    let tests: Vec<NodeId> = case.consequent.iter().map(GetNodeId::node_id).collect();
                    self.node(case.node_id(), &tests);
                    self.statements(&case.consequent);
                }
                self.marker(id, END);
            }
            _ => self.node(id, &[]),
        }
    }

    fn looped(&mut self, id: NodeId, body: &Statement) {
        self.node(id, &[body.node_id()]);
        self.body(body);
        self.marker(id, END);
    }
}
