//! `Promise.all(items.map(async …))` doing I/O per item: as many requests, files or processes at
//! once as there are items, which exhausts sockets, file handles or the server's rate limit.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "unbounded-concurrency",
    summary: "`Promise.all(items.map(async (item) => fetch(…)))`: one request, file or process per item, all at once, with no limit on how many run together",
    help: "cap the concurrency with a limiter (`p-limit`, `p-map` with `concurrency`) or process the items in fixed-size chunks",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Calls that open a socket, a file or a process.
const IO: &[&str] =
    &["fetch", "readFile", "writeFile", "appendFile", "copyFile", "readdir", "unlink", "exec", "execFile", "spawn", "query", "request"];

/// Clients whose every method is a request.
const CLIENTS: &[&str] = &["axios", "got", "ky", "superagent"];

/// Name parts of a receiver or call that bound how many run at once.
const BOUNDED: &[&str] = &["chunk", "batch", "page", "slice", "limit", "throttle", "queue", "semaphore"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(all) = node.kind() else { continue };
        if !matches!(super::callee_chain(&all.callee).as_slice(), ["Promise", "all" | "allSettled"]) {
            continue;
        }
        let Some(Expression::CallExpression(map)) =
            all.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        else {
            continue;
        };
        let Expression::StaticMemberExpression(member) = map.callee.get_inner_expression() else { continue };
        if member.property.name != "map" || matches!(member.object.get_inner_expression(), Expression::ArrayExpression(_)) {
            continue;
        }
        let Some(callback) = map.arguments.first().and_then(Argument::as_expression) else { continue };
        if !matches!(callback.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
            || bounded(member.object.span().source_text(cx.text()))
        {
            continue;
        }
        let span = callback.span();
        let mut io = None;
        for inner in cx.nodes().filter(|n| span.contains_inclusive(n.kind().span())) {
            let AstKind::CallExpression(call) = inner.kind() else { continue };
            let chain = super::callee_chain(&call.callee);
            if chain.iter().any(|n| bounded(n)) {
                io = None;
                break;
            }
            let name = chain.last().copied();
            if io.is_none() && (name.is_some_and(|n| IO.contains(&n)) || chain.first().is_some_and(|r| CLIENTS.contains(r))) {
                io = name;
            }
        }
        let Some(io) = io else { continue };
        let message = format!("every item starts its own `{io}` at once; nothing limits how many run together");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

fn bounded(text: &str) -> bool {
    let text = text.to_ascii_lowercase();
    BOUNDED.iter().any(|word| text.contains(word))
}
