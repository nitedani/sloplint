//! A caught error that never surfaces: an empty `catch`, a `catch` path that leaves without using
//! the error, or a promise rejection handler which does nothing. A catch that says why in a comment
//! of its own, or that guards best-effort cleanup such as `close()` or `cancel()`, is deliberate.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BindingPattern, CatchClause, ChainElement, Expression, ObjectPropertyKind, Statement,
};
use oxc_cfg::graph::Direction;
use oxc_cfg::graph::visit::EdgeRef;
use oxc_cfg::{BlockNodeId, EdgeType, InstructionKind};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "swallowed-error",
    summary: "A caught error is dropped: an empty `catch`, a `catch` path that never uses the error, or a discarded rejection handler that does nothing",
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
            AstKind::CatchClause(clause) if explained(cx, clause.body.span) || cleans_up_try(cx, clause) => continue,
            AstKind::CatchClause(clause) => catch_message(cx, clause),
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
                let handler = match (callee.property.name.as_str(), call.arguments.as_slice()) {
                    ("catch", [handler]) | ("then", [_, handler]) => handler,
                    _ => continue,
                };
                if explained(cx, handler.span()) || commented_above(cx, call.span) || is_cleanup(&callee.object) {
                    continue;
                }
                (discarded(cx, node.id()) && is_empty_handler(handler))
                    .then(|| format!("this `.{}` handler drops the rejection", callee.property.name))
            }
            _ => None,
        };
        if let Some(message) = message {
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// Words a comment needs to say why, beyond a bare `// ignore`.
const REASON_WORDS: usize = 4;
/// Leading words of tool directives, which explain nothing.
const DIRECTIVES: &[&str] = &["eslint", "biome-ignore", "@ts-", "istanbul", "c8", "prettier", "slopzero-ignore"];
/// Leading words of calls that release or stop something, whose failure leaves nothing to handle.
const CLEANUP: &[&str] = &[
    "close",
    "cancel",
    "dispose",
    "abort",
    "destroy",
    "terminate",
    "release",
    "unsubscribe",
    "disconnect",
    "end",
    "return",
    "teardown",
    "cleanup",
    "stop",
    "unlink",
    "unregister",
    "remove",
    "revoke",
    "kill",
    "shutdown",
];

/// A comment inside `span` that says why, in a sentence rather than a word or a tool directive.
fn explained(cx: &Cx, span: oxc_span::Span) -> bool {
    cx.comments().any(|(comment, body)| span.contains_inclusive(comment.span) && is_reason(body))
}

/// A reason on the line above `span`, or after it on its last line: `// …\n job.catch(() => {})`.
fn commented_above(cx: &Cx, span: oxc_span::Span) -> bool {
    let (first, last) = (cx.span(span.start, span.start).line, cx.span(span.end, span.end).line);
    cx.comments().any(|(comment, body)| {
        let (start, end) = (cx.span(comment.span.start, comment.span.start).line, cx.span(comment.span.end, comment.span.end).line);
        (end + 1 == first || start == last && comment.span.start >= span.end) && is_reason(body)
    })
}

fn is_reason(body: &str) -> bool {
    let body = body.trim();
    body.split_whitespace().count() >= REASON_WORDS && !DIRECTIVES.iter().any(|d| body.starts_with(d))
}

/// The `try` this clause belongs to only releases or stops things: `try { socket.close() } catch {}`.
fn cleans_up_try(cx: &Cx, clause: &CatchClause) -> bool {
    let AstKind::TryStatement(t) = cx.parent(clause.node_id.get()).1 else { return false };
    !t.block.body.is_empty()
        && t.block.body.iter().all(|statement| matches!(statement, Statement::ExpressionStatement(s) if is_cleanup(&s.expression)))
}

/// A call, awaited or not, whose name starts with a cleanup verb: `ws.close()`, `await reader.cancel()`.
fn is_cleanup(e: &Expression) -> bool {
    let e = match e.get_inner_expression() {
        Expression::AwaitExpression(a) => a.argument.get_inner_expression(),
        other => other,
    };
    match e {
        Expression::CallExpression(c) => cleanup_callee(&c.callee),
        Expression::ChainExpression(c) => matches!(&c.expression, ChainElement::CallExpression(c) if cleanup_callee(&c.callee)),
        _ => false,
    }
}

fn cleanup_callee(callee: &Expression) -> bool {
    super::callee_name(callee).and_then(|name| super::words(name).into_iter().next()).is_some_and(|verb| CLEANUP.contains(&verb.as_str()))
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
    if rethrows(cx, clause) || binding.is_none() && expected_failure(clause, cx) {
        return None;
    }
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

fn discarded(cx: &Cx, call: NodeId) -> bool {
    cx.ancestors(call)
        .map(|(_, kind)| kind)
        .find(|kind| !matches!(kind, AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_)))
        .is_some_and(|kind| match kind {
            AstKind::ExpressionStatement(_) => true,
            AstKind::UnaryExpression(e) => e.operator == UnaryOperator::Void,
            _ => false,
        })
}

fn is_empty_handler(handler: &Argument) -> bool {
    match handler.as_expression().map(Expression::get_inner_expression) {
        Some(Expression::ArrowFunctionExpression(f)) => {
            matches!(&f.body, ArrowFunctionBody::FunctionBody(b) if b.statements.is_empty())
        }
        Some(Expression::FunctionExpression(f)) => f.body.as_ref().is_some_and(|b| b.statements.is_empty()),
        Some(Expression::Identifier(id)) => id.name.eq_ignore_ascii_case("noop"),
        Some(Expression::StaticMemberExpression(m)) => m.property.name.eq_ignore_ascii_case("noop"),
        _ => false,
    }
}

fn rethrows(cx: &Cx, clause: &CatchClause) -> bool {
    let Some(cfg) = cx.semantic.cfg() else { return false };
    let nodes = cx.semantic.nodes();
    let owner = cx.enclosing_function(clause.node_id.get());
    cx.nodes().any(|node| {
        matches!(node.kind(), AstKind::ThrowStatement(s) if clause.body.span.contains_inclusive(s.span))
            && cx.enclosing_function(node.id()) == owner
            && !cfg.basic_block(nodes.cfg_id(node.id())).is_unreachable()
    })
}

fn expected_failure(clause: &CatchClause, cx: &Cx) -> bool {
    clause.body.body.last().is_some_and(returns_error)
        || matches!(cx.parent(clause.node_id.get()).1, AstKind::TryStatement(t)
            if matches!(t.block.body.as_slice(), [statement] if parses(statement)))
}

fn returns_error(statement: &Statement) -> bool {
    let Statement::ReturnStatement(r) = statement else { return false };
    let Some(Expression::ObjectExpression(o)) = r.argument.as_ref().map(Expression::get_inner_expression) else { return false };
    o.properties.iter().any(|p| {
        let ObjectPropertyKind::ObjectProperty(p) = p else { return false };
        match super::key_name(&p.key) {
            Some("error") => true,
            Some("ok" | "available" | "success") => {
                matches!(p.value.get_inner_expression(), Expression::BooleanLiteral(b) if !b.value)
            }
            _ => false,
        }
    })
}

fn parses(statement: &Statement) -> bool {
    let expression = match statement {
        Statement::ExpressionStatement(s) => Some(&s.expression),
        Statement::ReturnStatement(s) => s.argument.as_ref(),
        Statement::VariableDeclaration(d) => match d.declarations.as_slice() {
            [d] => d.init.as_ref(),
            _ => None,
        },
        _ => None,
    };
    match expression.map(Expression::get_inner_expression) {
        Some(Expression::NewExpression(n)) => matches!(n.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "URL"),
        Some(Expression::CallExpression(c)) => match c.callee.get_inner_expression() {
            Expression::Identifier(id) => matches!(id.name.as_str(), "decodeURI" | "decodeURIComponent" | "atob"),
            Expression::StaticMemberExpression(m) => {
                m.property.name == "parse" && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "JSON")
            }
            _ => false,
        },
        _ => false,
    }
}
