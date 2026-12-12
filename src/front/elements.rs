//! A function body as the clone engine reads it: one element per simple statement, and a header,
//! the places between its parts and an end per compound statement, in source order.

use super::fingerprint::{self, marker};
use super::local::Cx;
use crate::model::Element;
use oxc_ast::AstKind;
use oxc_ast::ast::{ArrowFunctionBody, Statement};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::GetSpan;
use oxc_syntax::node::GetNodeId;

const END: u8 = 0;
const ELSE: u8 = 1;
const CATCH: u8 = 2;
const FINALLY: u8 = 3;

pub fn elements(cx: &Cx, function: NodeId) -> Vec<Element> {
    let mut linear = Linear { cx, unit: function, locals: Vec::new(), out: Vec::new() };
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

struct Linear<'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    unit: NodeId,
    locals: Vec<SymbolId>,
    out: Vec<Element>,
}

impl Linear<'_, '_, '_> {
    /// An element for `node` without the statements in `skip`, which come after it. A statement
    /// shaped like the one before it joins that element: a run of `set.add("…")` is a table, and
    /// a table is one element, like an object literal.
    fn node(&mut self, node: NodeId, skip: &[NodeId]) {
        let e = fingerprint::element(self.cx.semantic, node, self.unit, skip, &mut self.locals);
        let span = self.cx.semantic.nodes().kind(node).span();
        if let Some(last) = self.out.last_mut().filter(|last| last.hash == e.hash && skip.is_empty()) {
            last.span.end = span.end;
            return;
        }
        let span = self.cx.span(span.start, span.end);
        self.out.push(Element { hash: e.hash, locals: e.locals, weighted: e.weighted, span });
    }

    fn marker(&mut self, node: NodeId, place: u8) {
        let kind = self.cx.semantic.nodes().kind(node);
        let span = kind.span();
        let span = self.cx.span(span.end, span.end);
        self.out.push(Element { hash: marker(&kind, place), locals: Vec::new(), weighted: false, span });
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
                self.node(id, &skip);
                self.statements(&s.block.body);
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
