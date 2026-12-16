//! `Promise.all(items.map(async …))` doing I/O per item: as many requests, files or processes at
//! once as there are items, which exhausts sockets, file handles or the server's rate limit.

use crate::finding::Finding;
use crate::flow::interp;
use crate::model::{AllocKind, BlockId, Call, CalleeRef, Effects, FileKind, FlowBody, FunctionId, Local, Op, Program};
use crate::rules::{Category, Lane, Priority, Rule, Run};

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
    run: Run::Program(run),
    rewitness: None,
};

/// Calls that open a socket, a file or a process.
const IO: &[&str] =
    &["fetch", "readFile", "writeFile", "appendFile", "copyFile", "readdir", "unlink", "exec", "execFile", "spawn", "query", "request"];

/// Clients whose every method is a request.
const CLIENTS: &[&str] = &["axios", "got", "ky", "superagent"];

/// Name parts of a receiver or call that bound how many run at once.
const BOUNDED: &[&str] = &["chunk", "batch", "page", "slice", "limit", "throttle", "queue", "semaphore"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let (file, _) = program.calls.functions[id];
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(cx) = interp::Cx::new(program, &program.summaries, id) else { continue };
        let text = program.snapshot.text(&facts.path).map_or("", |t| &t[..]);
        let name = |at: usize| match &cx.body.ops[at] {
            Op::Call { callee: CalleeRef::Site(site), .. } => cx.function.calls.get(*site as usize),
            _ => None,
        };
        let def = |local: u32| cx.defs[local as usize].map(|d| d as usize);
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { args, .. } = op else { continue };
            if !name(at).is_some_and(|c| c.root.as_deref() == Some("Promise") && matches!(c.name.as_str(), "all" | "allSettled")) {
                continue;
            }
            let Some(map) = args.first().and_then(|a| def(a.value)).filter(|m| name(*m).is_some_and(|c| c.name == "map")) else { continue };
            let Op::Call { this: Some(items), args: mapped, .. } = &cx.body.ops[map] else { continue };
            let literal = fixed_size(&cx, *items, 0);
            let receiver = name(map).and_then(|c| text.get(c.span.start as usize..c.span.end as usize)).and_then(|t| t.rsplit_once(".map"));
            if literal || receiver.is_some_and(|(items, _)| bounded(items)) {
                continue;
            }
            let Some(Op::Closure { function, .. }) = mapped.first().and_then(|a| def(a.value)).map(|d| &cx.body.ops[d]) else { continue };
            let callback = program.calls.functions.partition_point(|(f, _)| *f < file) + function;
            let Some(io) = io(program, callback) else { continue };
            let message = format!("every item starts its own `{io}` at once; nothing limits how many run together");
            out.push(Finding::new(&RULE, &facts.path, cx.body.spans[at], &cx.function.anchor, &io, message));
        }
    }
}

/// The I/O call `callback` makes, by its name or through an async function of the program that makes
/// one and whose summary does I/O; `None` when it makes none, or when something in it bounds how many
/// run at once. The summary's I/O also covers the clock, the environment and the console, which open
/// nothing, so the helper must name its socket, file or process call itself.
fn io(program: &Program, callback: FunctionId) -> Option<String> {
    let calls = |id: FunctionId| {
        let inner = program.calls.inner[id].iter();
        inner.flat_map(|f| program.function(*f).calls.iter().zip(&program.calls.targets[*f]))
    };
    let opens = |c: &Call| {
        if c.name == "exec" {
            let root = c.root.as_deref();
            // `re.exec(str)` / `/.../.exec(str)` is RegExp matching, not spawning a process.
            let regex_like = root.is_some_and(|r| {
                let low = r.to_ascii_lowercase();
                low.contains("regex") || low.contains("regexp") || low.contains("pattern") || low.ends_with("re") || r == "re"
            }) || (!matches!(root, None | Some("cp" | "childProcess" | "child_process" | "execa" | "shell" | "proc"))
                && c.callee == crate::model::Callee::Unknown);
            if regex_like {
                return false;
            }
        }
        IO.contains(&c.name.as_str()) || c.root.as_deref().is_some_and(|r| CLIENTS.contains(&r))
    };
    if calls(callback).any(|(c, _)| bounded(&c.name) || c.root.as_deref().is_some_and(bounded)) {
        return None;
    }
    let helper = |t: FunctionId| {
        let summary = &program.summaries[t];
        let waits = program.function(t).is_async || summary.effects.has(Effects::AWAITS);
        summary.effects.has(Effects::IO) && waits && calls(t).any(|(c, _)| opens(c))
    };
    let named = calls(callback).find(|(c, _)| opens(c));
    let (call, _) = named.or_else(|| calls(callback).find(|(_, t)| t.is_some_and(helper)))?;
    Some(call.name.clone())
}

/// `items` holds a number of elements its code fixes: array literals, spreads of such, and pushes
/// that run at most once each, outside any loop.
fn fixed_size(cx: &interp::Cx, items: Local, depth: u8) -> bool {
    let body = cx.body;
    if depth > 4 || body.locals[items as usize].captured {
        return false;
    }
    let mut defined = false;
    for (at, op) in body.ops.iter().enumerate() {
        if op.defines() == Some(items) {
            defined = true;
            let fixed = match op {
                Op::Alloc { kind: AllocKind::Array, .. } => true,
                Op::Spread { from, shallow: false, .. } | Op::Copy { from, .. } => fixed_size(cx, *from, depth + 1),
                _ => false,
            };
            if !fixed {
                return false;
            }
        }
        let Op::Call { this, args, callee, .. } = op else { continue };
        if args.iter().any(|a| a.value == items) {
            return false;
        }
        let name = match callee {
            CalleeRef::Site(site) => cx.function.calls.get(*site as usize).map(|c| c.name.as_str()),
            CalleeRef::Member { key } => Some(cx.atom(*key)),
            _ => None,
        };
        if *this == Some(items) && matches!(name, Some("push" | "unshift" | "splice")) && in_loop(body, at as u32) {
            return false;
        }
    }
    defined
}

/// The op at `at` can run again without the function being called again.
fn in_loop(body: &FlowBody, at: u32) -> bool {
    let Some(start) = body.blocks.iter().position(|b| b.ops.contains(&at)) else { return true };
    let start = start as BlockId;
    let mut seen = vec![false; body.blocks.len()];
    let mut stack: Vec<BlockId> = body.successors(start).collect();
    while let Some(block) = stack.pop() {
        if block == start {
            return true;
        }
        if !std::mem::replace(&mut seen[block as usize], true) {
            stack.extend(body.successors(block));
        }
    }
    false
}

fn bounded(text: &str) -> bool {
    let text = text.to_ascii_lowercase();
    BOUNDED.iter().any(|word| text.contains(word))
}
