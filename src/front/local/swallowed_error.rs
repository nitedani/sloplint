//! A caught error that never surfaces: an empty `catch`, a `catch` path that leaves without using
//! the error, or a promise rejection handler that returns a constant.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, CatchClause, Expression, Statement};
use oxc_cfg::graph::Direction;
use oxc_cfg::graph::visit::EdgeRef;
use oxc_cfg::{BlockNodeId, EdgeType, InstructionKind};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "swallowed-error",
    summary: "A caught error is dropped: an empty `catch`, a `catch` path that never uses the error, or a rejection handler returning a constant",
    help: "rethrow (with `{ cause }`), return or log the error; a deliberate ignore needs `// slopzero-ignore swallowed-error: <why>`",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let message = match node.kind() {
            AstKind::CatchClause(clause) => catch_message(cx, clause),
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
                let handler = match (callee.property.name.as_str(), call.arguments.as_slice()) {
                    ("catch", [handler]) | ("then", [_, handler]) => handler,
                    _ => continue,
                };
                is_constant_handler(handler).then(|| format!("this `.{}` handler drops the rejection", callee.property.name))
            }
            _ => None,
        };
        if let Some(message) = message {
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn catch_message(cx: &Cx, clause: &CatchClause) -> Option<String> {
    if clause.body.body.is_empty() {
        return Some("this `catch` is empty".to_string());
    }
    let binding = match clause.param.as_ref().map(|p| &p.pattern) {
        None => None,
        Some(BindingPattern::BindingIdentifier(id)) => Some(id),
        Some(_) => return None,
    };
    if !leaves_without_using(cx, clause, binding.and_then(|b| b.symbol_id.get())) {
        return None;
    }
    Some(match binding {
        Some(id) => format!("a path through this `catch` finishes without using `{}`", id.name),
        None => "this `catch` has no binding and a path through it finishes normally".to_string(),
    })
}

/// Walks the control-flow graph from the catch body. A path ends well at a real use of the error
/// or a `throw`; it swallows the error when it reaches a `return`, a `break`, the end of the
/// function, or code after the `catch`.
fn leaves_without_using(cx: &Cx, clause: &CatchClause, error: Option<oxc_semantic::SymbolId>) -> bool {
    let Some(cfg) = cx.semantic.cfg() else { return false };
    let nodes = cx.semantic.nodes();
    let body = clause.body.span;
    let uses: BTreeSet<BlockNodeId> = error
        .into_iter()
        .flat_map(|symbol| cx.semantic.scoping().get_resolved_references(symbol))
        .filter(|r| r.is_read() && is_real_use(cx, r.node_id()))
        .map(|r| nodes.cfg_id(statement_in_function(cx, r.node_id(), clause.node_id.get())))
        .collect();
    let start = nodes.cfg_id(clause.body.node_id.get());
    let mut seen = BTreeSet::from([start]);
    let mut stack = vec![start];
    while let Some(block_id) = stack.pop() {
        if uses.contains(&block_id) {
            continue;
        }
        let block = cfg.basic_block(block_id);
        if block.is_unreachable() {
            continue;
        }
        let mut throws = false;
        for instruction in block.instructions() {
            let outside = instruction.node_id.is_some_and(|id| {
                let span = nodes.kind(id).span();
                span.start < body.start || span.end > body.end
            });
            match instruction.kind {
                _ if outside => return true,
                InstructionKind::Throw => {
                    throws = true;
                    break;
                }
                InstructionKind::Return(_) | InstructionKind::ImplicitReturn | InstructionKind::Break(_) | InstructionKind::Continue(_) => {
                    return true;
                }
                _ => {}
            }
        }
        if throws {
            continue;
        }
        let mut successors = cfg
            .graph()
            .edges_directed(block_id, Direction::Outgoing)
            .filter(|e| matches!(e.weight(), EdgeType::Jump | EdgeType::Normal | EdgeType::Backedge | EdgeType::Finalize | EdgeType::Join))
            .map(|e| e.target())
            .peekable();
        if successors.peek().is_none() {
            return true;
        }
        for next in successors {
            if seen.insert(next) {
                stack.push(next);
            }
        }
    }
    false
}

/// `void e`, a bare `e;` and `_ = e` mention the error without using it.
fn is_real_use(cx: &Cx, reference: NodeId) -> bool {
    match cx.parent(reference).1 {
        AstKind::UnaryExpression(e) => e.operator != UnaryOperator::Void,
        AstKind::ExpressionStatement(_) => false,
        AstKind::AssignmentExpression(e) => !matches!(&e.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name == "_"),
        AstKind::VariableDeclarator(d) => !matches!(&d.id, BindingPattern::BindingIdentifier(id) if id.name == "_"),
        _ => true,
    }
}

/// A use inside a nested function counts where that function is written, in the catch's own graph.
fn statement_in_function(cx: &Cx, reference: NodeId, clause: NodeId) -> NodeId {
    let nodes = cx.semantic.nodes();
    let mut site = reference;
    let mut ancestors = nodes.ancestor_ids(reference).take_while(|id| *id != clause).peekable();
    while let Some(id) = ancestors.next() {
        if matches!(nodes.kind(id), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
            && let Some(parent) = ancestors.peek()
        {
            site = *parent;
        }
    }
    site
}

/// `() => {}`, `() => null`, `function () { return false }`, `noop`.
fn is_constant_handler(handler: &Argument) -> bool {
    match handler {
        Argument::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(body) => returns_constant(&body.statements),
            body => body.as_expression().is_some_and(is_constant),
        },
        Argument::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| returns_constant(&b.statements)),
        Argument::Identifier(id) => id.name.eq_ignore_ascii_case("noop"),
        Argument::StaticMemberExpression(m) => m.property.name.eq_ignore_ascii_case("noop"),
        _ => false,
    }
}

fn returns_constant(statements: &[Statement]) -> bool {
    match statements {
        [] => true,
        [Statement::ReturnStatement(r)] => r.argument.as_ref().is_none_or(is_constant),
        _ => false,
    }
}

fn is_constant(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BigIntLiteral(_) => true,
        Expression::TemplateLiteral(t) => t.expressions.is_empty(),
        Expression::Identifier(id) => id.name == "undefined",
        Expression::ArrayExpression(a) => a.elements.is_empty(),
        Expression::ObjectExpression(o) => o.properties.is_empty(),
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::Void && is_constant(&u.argument),
        _ => false,
    }
}
