//! Engine 3, handles: what a function acquires (a reader, a file handle, a timer, a pooled client, a
//! fetched body), whether a throw skips the release the function itself performs, what it does with
//! a handle after releasing it, and the protocols built from collections and promise chains
//! (disposers, locks, retention chains). It also holds the path walk and the Node built-in lookups
//! the other two Engine-3 modules share.
//!
//! The walk is the interpreter's worklist with one difference a protocol needs: an op hands each
//! value over as a receiver or as an argument, and only an argument escapes. The interpreter's
//! `Domain::escape` does not say which, so these domains walk the body themselves, in the same
//! order with the same joins. Its unwind edges leave only from a throw something proves, as the
//! effects domain counts throws: an unknown callee adds no path, so it adds no finding (I2).

use super::interp::{Cx, Target, resolve};
use crate::finding::{Span, TraceStep};
use crate::model::{
    BlockId, Callee, CalleeRef, Const, FileKind, FlowFinding, FlowKind, FunctionId, Key, Local, Op, Origin, Piece, Program, PromiseFact,
    Resolution, Slot, Term, Test, Throws, Trace,
};
use std::collections::{BTreeMap, BTreeSet};

// ---- The platform's protocols, by name. Like `platform.rs`, the only place a name stands for behavior.

/// Methods that end the life of the handle they are called on: a stream, a socket, a file handle, a
/// reader's lock, a pooled client, a subscription.
const RELEASE_METHODS: &[&str] =
    &["close", "releaseLock", "cancel", "destroy", "end", "release", "unlock", "dispose", "disconnect", "unsubscribe", "terminate"];
/// Global functions that release the handle passed first.
const RELEASE_GLOBALS: &[&str] = &["clearTimeout", "clearInterval", "clearImmediate", "cancelAnimationFrame"];
/// Global functions whose result is a handle the caller must release.
const ACQUIRE_GLOBALS: &[&str] = &["setTimeout", "setInterval", "setImmediate", "requestAnimationFrame"];
/// `fs` functions that release the descriptor passed first.
const FS_CLOSES: &[&str] = &["close", "closeSync"];
/// Built-in functions whose result is a handle: `(module, name)`.
const ACQUIRE_BUILTINS: &[(&str, &str)] = &[
    ("fs", "openSync"),
    ("fs", "createReadStream"),
    ("fs", "createWriteStream"),
    ("fs/promises", "open"),
    ("net", "connect"),
    ("net", "createConnection"),
    ("tls", "connect"),
];
/// Methods that read a `Request` or `Response` body; the body can be read once.
const BODY_READS: &[&str] = &["json", "text", "arrayBuffer", "blob", "formData", "bytes"];
/// Built-in functions whose result is a readable stream: an `'error'` it emits with no listener crashes the process.
const READABLES: &[(&str, &str)] = &[
    ("fs", "createReadStream"),
    ("stream", "from"),
    ("zlib", "createGzip"),
    ("zlib", "createGunzip"),
    ("zlib", "createDeflate"),
    ("zlib", "createInflate"),
    ("zlib", "createDeflateRaw"),
    ("zlib", "createInflateRaw"),
    ("zlib", "createUnzip"),
    ("zlib", "createBrotliCompress"),
    ("zlib", "createBrotliDecompress"),
];
/// Methods that register a listener: `(event, listener)`.
const LISTENS: &[&str] = &["on", "once", "addListener", "prependListener", "prependOnceListener", "addEventListener"];
/// Built-in functions that call their last argument with an error first.
const NODE_CALLBACKS: &[(&str, &[&str])] = &[
    (
        "fs",
        &[
            "access",
            "appendFile",
            "chmod",
            "chown",
            "close",
            "copyFile",
            "cp",
            "fstat",
            "fsync",
            "ftruncate",
            "lstat",
            "mkdir",
            "mkdtemp",
            "open",
            "opendir",
            "read",
            "readdir",
            "readFile",
            "readlink",
            "realpath",
            "rename",
            "rm",
            "rmdir",
            "stat",
            "symlink",
            "truncate",
            "unlink",
            "utimes",
            "write",
            "writeFile",
        ],
    ),
    ("child_process", &["exec", "execFile"]),
    ("zlib", &["brotliCompress", "brotliDecompress", "deflate", "deflateRaw", "gunzip", "gzip", "inflate", "inflateRaw", "unzip"]),
    ("crypto", &["generateKeyPair", "pbkdf2", "randomBytes", "randomFill", "scrypt"]),
    ("dns", &["lookup", "resolve", "resolve4", "resolve6", "resolveMx", "resolveTxt", "reverse"]),
];
/// Built-in functions that hold the thread for as long as the data or the process takes: whole-file
/// reads and writes, a child process run to its end, compression, key derivation.
const BLOCKING: &[(&str, &[&str])] = &[
    ("fs", &["readFileSync", "copyFileSync", "cpSync"]),
    ("child_process", &["execSync", "execFileSync", "spawnSync"]),
    ("zlib", &["gzipSync", "gunzipSync", "deflateSync", "inflateSync", "brotliCompressSync", "brotliDecompressSync", "unzipSync"]),
    ("crypto", &["pbkdf2Sync", "scryptSync", "generateKeyPairSync"]),
];

// ---- The walk.

/// How control leaves the function.
#[derive(Clone, Copy, Debug)]
pub(super) enum Leave {
    Return {
        block: BlockId,
        value: Option<Local>,
    },
    /// A throw nothing in the function catches, from where it starts.
    Throw(Edge),
}

/// Where a throw starts: an `await` or `yield`, another op that may throw, or a `throw` statement
/// ending a block. Ordered so a trace shows an awaited operation failing before anything else.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Edge {
    Suspend(u32),
    Op(u32),
    Throw(BlockId),
}

impl Edge {
    fn of(at: u32, op: &Op) -> Edge {
        if matches!(op, Op::Await { .. } | Op::Yield { .. }) { Edge::Suspend(at) } else { Edge::Op(at) }
    }

    /// The op the throw comes from, unless it is a `throw` statement.
    pub(super) fn op(self) -> Option<u32> {
        match self {
            Edge::Suspend(at) | Edge::Op(at) => Some(at),
            Edge::Throw(_) => None,
        }
    }

    pub(super) fn span(self, cx: &Cx) -> Span {
        match self {
            Edge::Suspend(at) | Edge::Op(at) => cx.body.spans[at as usize],
            Edge::Throw(block) => cx.body.blocks[block as usize].span,
        }
    }

    /// "`f()` can throw here", for a trace.
    pub(super) fn note(self, cx: &Cx) -> String {
        match self {
            Edge::Suspend(at) | Edge::Op(at) => match &cx.body.ops[at as usize] {
                Op::Await { .. } => "this `await` can reject".to_string(),
                Op::Yield { .. } => "this `yield` can be resumed with a throw".to_string(),
                _ => match callee_name(cx, at) {
                    Some(name) => format!("`{name}()` can throw here"),
                    None => "this call can throw".to_string(),
                },
            },
            Edge::Throw(_) => "throws here".to_string(),
        }
    }

    /// "`f()` throws", for a message.
    pub(super) fn cause(self, cx: &Cx) -> String {
        match self {
            Edge::Suspend(at) | Edge::Op(at) => match &cx.body.ops[at as usize] {
                Op::Await { .. } => "an `await` rejects".to_string(),
                _ => match callee_name(cx, at) {
                    Some(name) => format!("`{name}()` throws"),
                    None => "a call throws".to_string(),
                },
            },
            Edge::Throw(_) => "the function throws".to_string(),
        }
    }
}

/// A forward analysis over one body: what it keeps per program point, joined where paths meet, and
/// what it does at each op, unwind edge, branch and exit.
pub(super) trait Walk {
    type State: Clone + PartialEq;

    fn entry(&self, cx: &Cx) -> Self::State;
    fn join(&self, into: &mut Self::State, other: &Self::State);
    fn op(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut Self::State);
    /// A throw from `edge` carries `state` towards its handler, or out of the function.
    fn unwind(&self, _cx: &Cx, _block: BlockId, _edge: Edge, _state: &mut Self::State) {}
    fn narrow(&self, _cx: &Cx, _on: Local, _test: &Test, _holds: bool, _state: &mut Self::State) {}
    /// After the walk settles, once per reachable op with the state before it.
    fn before(&mut self, _cx: &Cx, _at: u32, _op: &Op, _state: &Self::State) {}
    /// After the walk settles, once per way out of the function.
    fn leave(&mut self, _cx: &Cx, _leave: Leave, _state: &Self::State) {}
}

/// Runs `walk` over the body to its fixed point, then once more calling `before` and `leave` with the
/// final states. `false` when the body is opaque or the visit bound was hit: nothing is reported.
pub(super) fn walk<W: Walk>(cx: &Cx, walk: &mut W) -> bool {
    let body = cx.body;
    if body.opaque || body.blocks.is_empty() {
        return false;
    }
    let mut position = vec![usize::MAX; body.blocks.len()];
    for (i, (block, _)) in body.order.iter().enumerate() {
        position[*block as usize] = i;
    }
    let mut inputs: Vec<Option<W::State>> = vec![None; body.blocks.len()];
    inputs[0] = Some(walk.entry(cx));
    let mut work = BTreeSet::from([0usize]);
    let mut budget = body.blocks.len() * 24 + 64;
    while let Some(pos) = work.pop_first() {
        if budget == 0 {
            return false;
        }
        budget -= 1;
        let block = body.order[pos].0;
        let Some(mut state) = inputs[block as usize].clone() else { continue };
        let unwind = body.blocks[block as usize].unwind;
        let mut out: Vec<(BlockId, W::State)> = Vec::new();
        for (at, op) in body.block_ops(block) {
            if let Some(handler) = unwind.filter(|_| throws(cx, at, op)) {
                let mut thrown = state.clone();
                walk.unwind(cx, block, Edge::of(at, op), &mut thrown);
                out.push((handler, thrown));
            }
            walk.op(cx, at, op, &mut state);
        }
        match &body.blocks[block as usize].term {
            Term::Goto(to) => out.push((*to, state)),
            Term::Branch { on, test, then, otherwise } => {
                let mut yes = state.clone();
                walk.narrow(cx, *on, test, true, &mut yes);
                walk.narrow(cx, *on, test, false, &mut state);
                out.push((*then, yes));
                out.push((*otherwise, state));
            }
            Term::Throw(_) => {
                if let Some(handler) = unwind {
                    walk.unwind(cx, block, Edge::Throw(block), &mut state);
                    out.push((handler, state));
                }
            }
            Term::Return(_) | Term::Unreachable => {}
        }
        for (to, state) in out {
            let changed = match &mut inputs[to as usize] {
                slot @ None => {
                    *slot = Some(state);
                    true
                }
                Some(current) => {
                    let before = current.clone();
                    walk.join(current, &state);
                    *current != before
                }
            };
            if changed && position[to as usize] != usize::MAX {
                work.insert(position[to as usize]);
            }
        }
    }
    for (block, _) in &body.order {
        let Some(mut state) = inputs[*block as usize].clone() else { continue };
        let unwind = body.blocks[*block as usize].unwind;
        for (at, op) in body.block_ops(*block) {
            walk.before(cx, at, op, &state);
            if unwind.is_none() && throws(cx, at, op) {
                let mut thrown = state.clone();
                walk.unwind(cx, *block, Edge::of(at, op), &mut thrown);
                walk.leave(cx, Leave::Throw(Edge::of(at, op)), &thrown);
            }
            walk.op(cx, at, op, &mut state);
        }
        match body.blocks[*block as usize].term {
            Term::Return(value) => walk.leave(cx, Leave::Return { block: *block, value }, &state),
            Term::Throw(_) if unwind.is_none() => {
                walk.unwind(cx, *block, Edge::Throw(*block), &mut state);
                walk.leave(cx, Leave::Throw(Edge::Throw(*block)), &state);
            }
            _ => {}
        }
    }
    true
}

/// Whether the op may throw: a call whose callee's summary or platform row says it throws (a call
/// of an `async` function rejects its promise instead), an `await` of anything but a promise that
/// cannot reject, a `yield`.
pub(super) fn throws(cx: &Cx, at: u32, op: &Op) -> bool {
    match op {
        Op::Call { .. } => match resolve(cx, at) {
            Target::Function { summary, .. } => matches!(summary.throws, Throws::May { sync: true, .. }),
            Target::Platform(row) => row.throws,
            Target::Unknown => false,
        },
        Op::Await { of, .. } => !def(cx, root(cx, *of)).is_some_and(|d| fulfils(cx, d, 1)),
        Op::Yield { .. } => true,
        _ => false,
    }
}

/// Whether the promise the call at `at` returns cannot reject: a function proved to settle, a
/// `new Promise` whose executor takes no `reject`, a `.catch` whose handler cannot throw, or a
/// function (`depth` deep) that returns one of those on every path.
fn fulfils(cx: &Cx, at: u32, depth: u8) -> bool {
    let Op::Call { callee, new, args, .. } = &cx.body.ops[at as usize] else { return false };
    let executor = |local: Local| closure_id(cx, local).and_then(|id| Cx::new(cx.program, &cx.program.summaries, id));
    if *new && matches!(callee, CalleeRef::Global(g) if cx.atom(*g) == "Promise") {
        return args.first().and_then(|a| executor(a.value)).is_some_and(|e| e.body.params < 2 && !e.function.is_async);
    }
    if method(cx, at).is_some_and(|(_, m)| m == "catch") {
        return args.first().and_then(|a| executor(a.value)).is_some_and(|handler| !handler.function.is_async && cannot_throw(&handler));
    }
    match resolve(cx, at) {
        Target::Function { summary, .. } if summary.ret.promise == PromiseFact::Settles => true,
        Target::Function { .. } if depth > 0 => {
            target(cx, at).and_then(|id| Cx::new(cx.program, &cx.program.summaries, id)).is_some_and(|f| {
                let returns: Vec<Local> =
                    f.body.blocks.iter().filter_map(|b| if let Term::Return(v) = b.term { Some(v) } else { None }).flatten().collect();
                !f.function.is_async
                    && !returns.is_empty()
                    && returns.iter().all(|v| def(&f, root(&f, *v)).is_some_and(|d| fulfils(&f, d, depth - 1)))
            })
        }
        _ => false,
    }
}

/// Whether no op or `throw` of the body can leave it by a throw.
pub(super) fn cannot_throw(cx: &Cx) -> bool {
    cx.body.order.iter().all(|(block, _)| {
        let b = &cx.body.blocks[*block as usize];
        b.unwind.is_some() || !matches!(b.term, Term::Throw(_)) && !cx.body.block_ops(*block).any(|(at, op)| throws(cx, at, op))
    })
}

// ---- Reading a body.

/// The op that defines `local`, when exactly one does.
pub(super) fn def(cx: &Cx, local: Local) -> Option<u32> {
    cx.defs[local as usize]
}

/// The op that defines `local` after `Copy` and `Assert` are followed back.
pub(super) fn def_op<'p>(cx: &Cx<'p>, local: Local) -> Option<&'p Op> {
    def(cx, root(cx, local)).map(|d| &cx.body.ops[d as usize])
}

/// The local a value was first computed in: `Copy` and `Assert` followed back.
pub(super) fn root(cx: &Cx, mut local: Local) -> Local {
    let mut remaining = cx.body.locals.len();
    // A longer chain revisits a local, so it cannot lead to a unique definition.
    while remaining > 0 {
        remaining -= 1;
        match def(cx, local).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            _ => break,
        }
    }
    local
}

/// `local` and every local it is copied into.
pub(super) fn aliases(cx: &Cx, local: Local) -> BTreeSet<Local> {
    let mut seen = BTreeSet::from([local]);
    let mut stack = vec![local];
    while let Some(from) = stack.pop() {
        for op in &cx.body.ops {
            if let Op::Copy { to, from: f } | Op::Assert { to, from: f, .. } = *op
                && f == from
                && seen.insert(to)
            {
                stack.push(to);
            }
        }
    }
    seen
}

/// Whether a closure written in the function can see one of `names`.
pub(super) fn captured(cx: &Cx, names: &BTreeSet<Local>) -> bool {
    names.iter().any(|l| cx.body.locals[*l as usize].captured)
}

/// The name a value goes by: its variable's, or the variable it is copied into.
pub(super) fn name<'p>(cx: &Cx<'p>, local: Local) -> Option<&'p str> {
    let params = Local::from(cx.body.params);
    aliases(cx, local).into_iter().find_map(|l| match cx.body.locals[l as usize].name {
        Some(atom) => Some(cx.atom(atom)),
        None if l < params => cx.function.params.get(l as usize).and_then(|p| p.name.as_deref()),
        None => None,
    })
}

/// The name the call at `at` goes by: `push` in `items.push(x)`, `f` in `f()`.
pub(super) fn callee_name<'p>(cx: &Cx<'p>, at: u32) -> Option<&'p str> {
    let Op::Call { callee, .. } = &cx.body.ops[at as usize] else { return None };
    match callee {
        CalleeRef::Site(site) => cx.function.calls.get(*site as usize).map(|c| c.name.as_str()),
        CalleeRef::Member { key } | CalleeRef::Global(key) => Some(cx.atom(*key)),
        CalleeRef::Value(value) => name(cx, *value),
    }
}

/// A method call `receiver.name(…)`: the receiver and the method's name.
pub(super) fn method<'p>(cx: &Cx<'p>, at: u32) -> Option<(Local, &'p str)> {
    let Op::Call { this: Some(receiver), new: false, .. } = &cx.body.ops[at as usize] else { return None };
    Some((*receiver, callee_name(cx, at)?))
}

/// A call of an undeclared global function: `setTimeout(…)`, `fetch(…)`.
pub(super) fn global<'p>(cx: &Cx<'p>, at: u32) -> Option<&'p str> {
    let Op::Call { callee, this: None, .. } = &cx.body.ops[at as usize] else { return None };
    match callee {
        CalleeRef::Global(name) => Some(cx.atom(*name)),
        CalleeRef::Site(site) if cx.function.calls.get(*site as usize).is_some_and(|c| c.callee == Callee::Unknown) => {
            match callee_slot(cx, at) {
                Some(Slot::Global(name)) => Some(cx.atom(name)),
                _ => None,
            }
        }
        CalleeRef::Value(value) => match def(cx, *value).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::LoadOuter { slot: Slot::Global(name), .. }) => Some(cx.atom(*name)),
            _ => None,
        },
        _ => None,
    }
}

/// The outer state a plain call `f(…)` loads its callee from: the lowering reads the callee just
/// before the arguments, into a local only the call uses.
pub(super) fn callee_slot(cx: &Cx, at: u32) -> Option<Slot> {
    let Op::Call { callee: CalleeRef::Site(_), this: None, .. } = &cx.body.ops[at as usize] else { return None };
    let start = cx.body.spans[at as usize].start;
    let block = cx.body.blocks.iter().find(|b| b.ops.contains(&at))?;
    (block.ops.start..at).rev().map(|i| (i, &cx.body.ops[i as usize])).take_while(|(_, op)| !matches!(op, Op::Call { .. })).find_map(
        |(i, op)| match op {
            Op::LoadOuter { to, slot } if cx.reads[*to as usize] == 0 && cx.body.spans[i as usize].start == start => Some(slot.clone()),
            _ => None,
        },
    )
}

/// The Node built-in module and export a call reaches: `fs.readFileSync(p)` and `readFile(p, cb)`
/// give `("fs", …)`, `fs.promises.open(p)` gives `("fs/promises", "open")`.
pub(super) fn builtin<'p>(cx: &Cx<'p>, at: u32) -> Option<(&'p str, &'p str)> {
    let Op::Call { this, .. } = &cx.body.ops[at as usize] else { return None };
    let module_of = |import: usize| {
        let resolved = cx.program.resolutions[cx.file].get(import) == Some(&Resolution::Builtin);
        resolved.then(|| cx.facts.imports[import].specifier.trim_start_matches("node:"))
    };
    match this {
        Some(receiver) => {
            let name = callee_name(cx, at)?;
            match def_op(cx, *receiver) {
                Some(Op::LoadOuter { slot: Slot::Import { import, name: imported }, .. })
                    if matches!(cx.atom(*imported), "default" | "*") =>
                {
                    Some((module_of(*import)?, name))
                }
                Some(Op::Load { base, key: Key::Static(key), .. }) if cx.atom(*key) == "promises" => match def_op(cx, *base) {
                    Some(Op::LoadOuter { slot: Slot::Import { import, .. }, .. }) if module_of(*import)? == "fs" => {
                        Some(("fs/promises", name))
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        None => match callee_slot(cx, at)? {
            Slot::Import { import, name } => Some((module_of(import)?, cx.atom(name))),
            _ => None,
        },
    }
}

/// A value computed from a parameter: the parameter, a field of it, or text built from either.
pub(super) fn from_param(cx: &Cx, local: Local) -> bool {
    fn walk(cx: &Cx, local: Local, depth: u8) -> bool {
        if local < Local::from(cx.body.params) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        match def(cx, local).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => walk(cx, *from, depth - 1),
            Some(Op::Load { base, .. }) => walk(cx, *base, depth - 1),
            Some(Op::Concat { parts, .. }) => parts.iter().any(|p| matches!(p, Piece::Hole(h) if walk(cx, *h, depth - 1))),
            Some(Op::Binary { a, b, .. }) => walk(cx, *a, depth - 1) || walk(cx, *b, depth - 1),
            _ => false,
        }
    }
    walk(cx, local, 6)
}

/// The blocks from which control reaches one of `ops` without a throw.
pub(super) fn reaching(cx: &Cx, ops: &[u32]) -> Vec<bool> {
    let blocks = &cx.body.blocks;
    let mut predecessors: Vec<Vec<BlockId>> = vec![Vec::new(); blocks.len()];
    for b in 0..blocks.len() as BlockId {
        for s in cx.body.successors(b) {
            predecessors[s as usize].push(b);
        }
    }
    let mut reach = vec![false; blocks.len()];
    let mut stack: Vec<BlockId> = ops.iter().filter_map(|at| block_of(cx, *at)).collect();
    while let Some(b) = stack.pop() {
        if !std::mem::replace(&mut reach[b as usize], true) {
            stack.extend(&predecessors[b as usize]);
        }
    }
    reach
}

/// The block a throw starts in.
pub(super) fn edge_block(cx: &Cx, edge: Edge) -> Option<BlockId> {
    match edge {
        Edge::Throw(block) => Some(block),
        Edge::Suspend(at) | Edge::Op(at) => block_of(cx, at),
    }
}

pub(super) fn block_of(cx: &Cx, at: u32) -> Option<BlockId> {
    cx.body.blocks.iter().position(|b| b.ops.contains(&at)).map(|b| b as BlockId)
}

/// Whether control would have gone on from `edge` to one of `targets` had nothing thrown: a target
/// later in the same block or in a block it reaches; for a `throw`, a block whose branch led to it.
pub(super) fn skips(cx: &Cx, reach: &[bool], targets: &[u32], block: BlockId, edge: Edge) -> bool {
    match edge {
        Edge::Suspend(at) | Edge::Op(at) => {
            targets.iter().any(|t| *t > at && cx.body.blocks[block as usize].ops.contains(t))
                || cx.body.successors(block).any(|s| reach[s as usize])
        }
        Edge::Throw(_) => (0..cx.body.blocks.len() as BlockId).any(|p| reach[p as usize] && cx.body.successors(p).any(|s| s == block)),
    }
}

/// Of the release calls in `targets`, the first the edge leaves behind, for the trace.
pub(super) fn bypassed(targets: &[u32], edge: Edge) -> u32 {
    edge.op().and_then(|at| targets.iter().copied().filter(|t| *t > at).min()).unwrap_or(targets[0])
}

/// Every lowered function of the program's source files, test and generated files excluded.
pub(super) fn functions(program: &Program) -> impl Iterator<Item = Cx<'_>> {
    (0..program.calls.functions.len()).filter_map(move |id| {
        let (file, _) = program.calls.functions[id];
        (program.files[file].kind == FileKind::Source)
            .then(|| Cx::new(program, &program.summaries, id))
            .flatten()
            .filter(|cx| !cx.body.opaque)
    })
}

/// The function a `Closure` op creates.
pub(super) fn closure_id(cx: &Cx, local: Local) -> Option<FunctionId> {
    match def_op(cx, local) {
        Some(Op::Closure { function, .. }) => Some(cx.program.calls.functions.partition_point(|(f, _)| *f < cx.file) + function),
        _ => None,
    }
}

/// The function the call at `at` reaches through the call graph, or a closure of the same body.
pub(super) fn target(cx: &Cx, at: u32) -> Option<FunctionId> {
    match &cx.body.ops[at as usize] {
        Op::Call { callee: CalleeRef::Site(site), .. } => cx.program.calls.targets[cx.id].get(*site as usize).copied().flatten(),
        Op::Call { callee: CalleeRef::Value(value), .. } => closure_id(cx, *value),
        _ => None,
    }
}

/// The index of the function in its file's `functions`.
pub(super) fn index(cx: &Cx) -> usize {
    cx.program.calls.functions[cx.id].1
}

/// Whether some block ends by returning one of `names`.
pub(super) fn returned(cx: &Cx, names: &BTreeSet<Local>) -> bool {
    cx.body.blocks.iter().any(|b| matches!(b.term, Term::Return(Some(v)) if names.contains(&v)))
}

pub(super) fn step(cx: &Cx, span: Span, note: impl Into<String>) -> TraceStep {
    TraceStep { path: cx.facts.path.clone(), span, note: note.into() }
}

pub(super) fn finding(cx: &Cx, kind: FlowKind, span: Span, message: String, steps: Vec<TraceStep>) -> FlowFinding {
    FlowFinding { kind, function: cx.id, span, message, trace: Trace::new(steps, None) }
}

pub(super) fn quoted(name: Option<&str>, fallback: &str) -> String {
    name.map_or_else(|| fallback.to_string(), |n| format!("`{n}`"))
}

// ---- `resource-leak-on-error-path` and `use-after-close`: handles.

const HELD: u8 = 1;
const RELEASED: u8 = 1 << 1;
const ESCAPED: u8 = 1 << 2;
/// In a local's handle bits: the local may hold something other than a handle.
const OTHER: u32 = 1 << 31;
const MAX_HANDLES: usize = 31;

/// What an op does to the handle held in a local.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Act {
    Release(Local),
    /// Needs the handle open: a read from a released reader, a write to a closed file.
    Use(Local),
    /// A body read: a use that also releases.
    Consume(Local),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Hand {
    bits: u8,
    /// The earliest throw that left this handle held on its way to the handler or the exit.
    unwound: Option<Edge>,
}

#[derive(Clone, Debug, PartialEq)]
struct Held {
    /// Per local, the handles it may hold, and `OTHER`.
    locals: Vec<u32>,
    hands: Vec<Hand>,
}

/// The handles of one body: which op acquires each, and what each op does to them.
struct Handles {
    /// Per handle, the op that acquires it.
    acquires: Vec<u32>,
    /// Per handle, the ops that release it.
    releases: Vec<Vec<u32>>,
    acts: BTreeMap<u32, Act>,
    /// Per handle, the blocks from which a release of it is reachable.
    reach: Vec<Vec<bool>>,
    /// Per handle, the ops whose throw says the handle itself failed: a reader's `read()`.
    own: Vec<BTreeSet<u32>>,
    /// Report a handle a throw left held (`resource-leak-on-error-path`); else, a use of a handle
    /// every path released (`use-after-close`).
    leaks: bool,
    found: BTreeMap<usize, (Edge, Leave)>,
    used: BTreeMap<u32, usize>,
}

impl Handles {
    /// Whether a throw from `edge` skips a release of handle `h` that `hand` still owes.
    fn skipped(&self, cx: &Cx, h: usize, block: BlockId, edge: Edge, hand: &Hand) -> bool {
        hand.bits & HELD != 0
            && !edge.op().is_some_and(|at| self.own[h].contains(&at))
            && skips(cx, &self.reach[h], &self.releases[h], block, edge)
    }

    fn bits(locals: &[u32], local: Local) -> impl Iterator<Item = usize> + use<> {
        let bits = locals[local as usize];
        (0..MAX_HANDLES).filter(move |h| bits & (1 << h) != 0)
    }

    fn escape(state: &mut Held, local: Local) {
        for h in Self::bits(&state.locals, local) {
            state.hands[h].bits |= ESCAPED;
        }
    }

    /// The handle `local` holds on every path, and nothing else.
    fn only(state: &Held, local: Local) -> Option<usize> {
        let bits = state.locals[local as usize];
        (bits.count_ones() == 1 && bits & OTHER == 0).then(|| bits.trailing_zeros() as usize)
    }
}

impl Walk for Handles {
    type State = Held;

    fn entry(&self, cx: &Cx) -> Held {
        Held { locals: vec![OTHER; cx.body.locals.len()], hands: vec![Hand::default(); self.acquires.len()] }
    }

    fn join(&self, into: &mut Held, other: &Held) {
        for (a, b) in into.locals.iter_mut().zip(&other.locals) {
            *a |= *b;
        }
        for (a, b) in into.hands.iter_mut().zip(&other.hands) {
            a.bits |= b.bits;
            a.unwound = match (a.unwound, b.unwound) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, y) => x.or(y),
            };
        }
    }

    fn op(&mut self, _cx: &Cx, at: u32, op: &Op, state: &mut Held) {
        if let Some(h) = self.acquires.iter().position(|a| *a == at) {
            let to = op.defines().expect("an acquire defines its handle");
            state.locals[to as usize] = 1 << h;
            state.hands[h] = Hand { bits: HELD, unwound: None };
            return;
        }
        match *op {
            Op::Copy { to, from } | Op::Assert { to, from, .. } => state.locals[to as usize] = state.locals[from as usize],
            Op::Store { from, .. } | Op::StoreOuter { from, .. } => Self::escape(state, from),
            Op::Call { to, ref callee, ref args, .. } => {
                let act = self.acts.get(&at).copied();
                if let Some(Act::Release(l) | Act::Consume(l)) = act {
                    for h in Self::bits(&state.locals, l) {
                        state.hands[h].bits = RELEASED | (state.hands[h].bits & ESCAPED);
                    }
                }
                let released = if let Some(Act::Release(l)) = act { Some(l) } else { None };
                let value = if let CalleeRef::Value(v) = callee { Some(*v) } else { None };
                for passed in args.iter().map(|a| a.value).chain(value).filter(|l| Some(*l) != released) {
                    Self::escape(state, passed);
                }
                state.locals[to as usize] = OTHER;
            }
            ref op => {
                if let Some(to) = op.defines() {
                    state.locals[to as usize] = OTHER;
                }
            }
        }
    }

    fn unwind(&self, cx: &Cx, block: BlockId, edge: Edge, state: &mut Held) {
        if !self.leaks {
            return;
        }
        // A release that throws has still given the handle up.
        if let Some(at) = edge.op()
            && let Some(Act::Release(l)) = self.acts.get(&at)
        {
            for h in Self::bits(&state.locals, *l) {
                state.hands[h].bits = RELEASED | (state.hands[h].bits & ESCAPED);
            }
        }
        for h in 0..state.hands.len() {
            if self.skipped(cx, h, block, edge, &state.hands[h]) {
                let hand = &mut state.hands[h];
                hand.unwound = Some(hand.unwound.map_or(edge, |e| e.min(edge)));
            }
        }
    }

    fn narrow(&self, cx: &Cx, on: Local, test: &Test, holds: bool, state: &mut Held) {
        // Where the value is falsy or nullish, the acquire gave nothing to release.
        let absent = match test {
            Test::Truthy => !holds,
            Test::Nullish | Test::Null | Test::Undefined => holds,
            _ => return,
        };
        if !absent {
            return;
        }
        // Unless another variable holds the handle too, this path never acquired it.
        for h in Self::bits(&state.locals, on) {
            let shared = state
                .locals
                .iter()
                .enumerate()
                .any(|(l, bits)| l as Local != on && bits & (1 << h) != 0 && cx.body.locals[l].name.is_some());
            if !shared || Self::only(state, on) == Some(h) {
                state.hands[h].bits &= !HELD;
            }
        }
    }

    fn before(&mut self, _cx: &Cx, at: u32, _op: &Op, state: &Held) {
        if self.leaks {
            return;
        }
        if let Some(Act::Use(l) | Act::Consume(l)) = self.acts.get(&at).copied()
            && let Some(h) = Self::only(state, l)
            && state.hands[h].bits == RELEASED
        {
            self.used.entry(at).or_insert(h);
        }
    }

    fn leave(&mut self, cx: &Cx, leave: Leave, state: &Held) {
        if !self.leaks {
            return;
        }
        let returned = match leave {
            Leave::Return { value: Some(v), .. } => state.locals[v as usize],
            _ => 0,
        };
        for (h, hand) in state.hands.iter().enumerate() {
            // A throw out of the function is blamed on itself when it skipped the release.
            let own = match leave {
                Leave::Throw(edge) => edge_block(cx, edge).filter(|b| self.skipped(cx, h, *b, edge, hand)).map(|_| edge),
                Leave::Return { .. } => None,
            };
            if let Some(edge) = own.or(hand.unwound)
                && hand.bits & (HELD | ESCAPED) == HELD
                && returned & (1 << h) == 0
            {
                let entry = self.found.entry(h).or_insert((edge, leave));
                if edge < entry.0 {
                    *entry = (edge, leave);
                }
            }
        }
    }
}

/// The call an acquire op makes: the op itself, or the call whose result the op awaits.
fn acquire_call(cx: &Cx, at: u32) -> Option<u32> {
    match &cx.body.ops[at as usize] {
        Op::Call { .. } => Some(at),
        Op::Await { of, .. } => def(cx, root(cx, *of)).filter(|d| matches!(cx.body.ops[*d as usize], Op::Call { .. })),
        _ => None,
    }
}

/// The name of the call that makes a value, past the `.catch(…)` or `.then(…)` it is chained with.
pub(super) fn maker<'p>(cx: &Cx<'p>, mut call: u32) -> Option<&'p str> {
    while let Some((receiver, "catch" | "then" | "finally")) = method(cx, call) {
        call = def(cx, root(cx, receiver)).filter(|d| matches!(cx.body.ops[*d as usize], Op::Call { .. }))?;
    }
    callee_name(cx, call)
}

/// Whether the call at `call` makes something its caller owns: a constructor, a platform acquire,
/// a function proved to return a fresh object, or anything awaited (`await pool.connect()`).
fn owned(cx: &Cx, call: u32, awaited: bool) -> bool {
    let Op::Call { new, .. } = &cx.body.ops[call as usize] else { return false };
    *new || awaited
        || global(cx, call).is_some_and(|g| ACQUIRE_GLOBALS.contains(&g))
        || method(cx, call).is_some_and(|(_, m)| m == "getReader")
        || builtin(cx, call).is_some_and(|b| ACQUIRE_BUILTINS.contains(&b))
        || matches!(resolve(cx, call), Target::Function { summary, .. } if summary.ret.origin == Origin::Fresh)
}

/// The handle an op releases: `x.close()`, `clearTimeout(x)`, `fs.closeSync(fd)`.
fn release(cx: &Cx, at: u32) -> Option<Local> {
    if let Some((receiver, name)) = method(cx, at)
        && RELEASE_METHODS.contains(&name)
        && builtin(cx, at).is_none()
    {
        return Some(receiver);
    }
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return None };
    let first = args.first().filter(|a| !a.spread)?.value;
    let releases = global(cx, at).is_some_and(|g| RELEASE_GLOBALS.contains(&g))
        || builtin(cx, at).is_some_and(|(module, name)| module == "fs" && FS_CLOSES.contains(&name));
    releases.then_some(first)
}

/// The handles of a body for `resource-leak-on-error-path`: what the function acquires and itself
/// releases on some path. A handle a closure can see is the closure's to release.
fn owned_handles(cx: &Cx) -> Option<Handles> {
    let acts: BTreeMap<u32, Act> = (0..cx.body.ops.len() as u32).filter_map(|at| Some((at, Act::Release(release(cx, at)?)))).collect();
    if acts.is_empty() {
        return None;
    }
    let mut acquires = Vec::new();
    let mut releases = Vec::new();
    let mut own = Vec::new();
    for (at, op) in cx.body.ops.iter().enumerate() {
        let at = at as u32;
        let Some(to) = op.defines() else { continue };
        let Some(call) = acquire_call(cx, at) else { continue };
        if call == at && cx.body.ops.iter().any(|o| matches!(o, Op::Await { of, .. } if root(cx, *of) == to)) {
            // The handle is what the `await` gives, not the promise.
            continue;
        }
        if !owned(cx, call, call != at) {
            continue;
        }
        let names = aliases(cx, to);
        if captured(cx, &names) {
            continue;
        }
        let released: Vec<u32> =
            acts.iter().filter(|(_, act)| matches!(act, Act::Release(l) if names.contains(l))).map(|(at, _)| *at).collect();
        if !released.is_empty() && acquires.len() < MAX_HANDLES {
            acquires.push(at);
            releases.push(released);
            own.push(if method(cx, call).is_some_and(|(_, m)| m == "getReader") { failed_reads(cx, &names) } else { BTreeSet::new() });
        }
    }
    if acquires.is_empty() {
        return None;
    }
    let reach = releases.iter().map(|r| reaching(cx, r)).collect();
    Some(Handles { acquires, releases, acts, reach, own, leaks: true, found: BTreeMap::new(), used: BTreeMap::new() })
}

/// A reader's `read()` and its `await`: when one rejects, the stream has errored and its lock is moot.
fn failed_reads(cx: &Cx, names: &BTreeSet<Local>) -> BTreeSet<u32> {
    let reads: BTreeSet<u32> =
        (0..cx.body.ops.len() as u32).filter(|at| method(cx, *at).is_some_and(|(r, m)| m == "read" && names.contains(&r))).collect();
    let awaits = cx.body.ops.iter().enumerate().filter_map(|(at, op)| match op {
        Op::Await { of, .. } if def(cx, root(cx, *of)).is_some_and(|d| reads.contains(&d)) => Some(at as u32),
        _ => None,
    });
    awaits.chain(reads.iter().copied()).collect()
}

pub fn resource_leaks(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        let Some(mut handles) = owned_handles(&cx) else { continue };
        if !walk(&cx, &mut handles) {
            continue;
        }
        for (h, (edge, leave)) in &handles.found {
            let acquire = handles.acquires[*h];
            let to = cx.body.ops[acquire as usize].defines().expect("an acquire defines its handle");
            let held = quoted(name(&cx, to), "the handle");
            let call = acquire_call(&cx, acquire).and_then(|c| maker(&cx, c)).unwrap_or("the call");
            let message = format!("{held} from `{call}()` is released on the normal path but not when {}", edge.cause(&cx));
            let mut steps =
                vec![step(&cx, cx.body.spans[acquire as usize], format!("acquires {held}")), step(&cx, edge.span(&cx), edge.note(&cx))];
            match leave {
                Leave::Return { block, .. } => {
                    steps.push(step(&cx, cx.body.blocks[*block as usize].span, format!("returns with {held} still held")));
                }
                Leave::Throw(_) => steps.push(step(&cx, edge.span(&cx), format!("the throw leaves the function with {held} still held"))),
            }
            steps.push(step(
                &cx,
                cx.body.spans[bypassed(&handles.releases[*h], *edge) as usize],
                "released here, on the path without the throw",
            ));
            out.push(finding(&cx, FlowKind::ResourceLeakOnErrorPath, cx.body.spans[acquire as usize], message, steps));
        }
    }
    out
}

/// The protocol of a handle `use-after-close` checks, by how it was acquired.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A `Response` or `Request`: its body reads once.
    Body,
    /// A stream reader: no `read()` after `releaseLock()`.
    Reader,
    /// A `FileHandle`: nothing after `close()`.
    File,
}

fn kind_of(cx: &Cx, at: u32) -> Option<Kind> {
    let call = acquire_call(cx, at)?;
    let awaited = call != at;
    let constructs = |names: &[&str]| matches!(&cx.body.ops[call as usize], Op::Call { callee: CalleeRef::Global(g), new: true, .. } if names.contains(&cx.atom(*g)));
    if awaited && global(cx, call) == Some("fetch") || !awaited && constructs(&["Response", "Request"]) {
        Some(Kind::Body)
    } else if !awaited && method(cx, call).is_some_and(|(_, m)| m == "getReader") {
        Some(Kind::Reader)
    } else if awaited && builtin(cx, call) == Some(("fs/promises", "open")) {
        Some(Kind::File)
    } else {
        None
    }
}

fn kind_act(kind: Kind, receiver: Local, name: &str) -> Option<Act> {
    match kind {
        Kind::Body if BODY_READS.contains(&name) => Some(Act::Consume(receiver)),
        Kind::Body if name == "clone" => Some(Act::Use(receiver)),
        Kind::Reader if matches!(name, "releaseLock" | "cancel") => Some(Act::Release(receiver)),
        Kind::Reader if name == "read" => Some(Act::Use(receiver)),
        Kind::File if name == "close" => Some(Act::Release(receiver)),
        Kind::File => Some(Act::Use(receiver)),
        _ => None,
    }
}

pub fn uses_after_close(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        let mut acquires = Vec::new();
        let mut kinds = Vec::new();
        for at in 0..cx.body.ops.len() as u32 {
            let Some(kind) = kind_of(&cx, at) else { continue };
            let Some(to) = cx.body.ops[at as usize].defines() else { continue };
            if acquires.len() < MAX_HANDLES && !captured(&cx, &aliases(&cx, to)) {
                acquires.push(at);
                kinds.push(kind);
            }
        }
        if acquires.is_empty() {
            continue;
        }
        let mut acts = BTreeMap::new();
        for (h, acquire) in acquires.iter().enumerate() {
            let names = aliases(&cx, cx.body.ops[*acquire as usize].defines().expect("an acquire defines its handle"));
            for at in 0..cx.body.ops.len() as u32 {
                if let Some((receiver, m)) = method(&cx, at).filter(|(r, _)| names.contains(r))
                    && let Some(act) = kind_act(kinds[h], receiver, m)
                {
                    acts.insert(at, act);
                }
            }
        }
        let count = acquires.len();
        let mut handles = Handles {
            acquires: acquires.clone(),
            releases: vec![Vec::new(); count],
            acts,
            reach: vec![Vec::new(); count],
            own: vec![BTreeSet::new(); count],
            leaks: false,
            found: BTreeMap::new(),
            used: BTreeMap::new(),
        };
        if !walk(&cx, &mut handles) {
            continue;
        }
        for (at, h) in &handles.used {
            let acquire = acquires[*h];
            let to = cx.body.ops[acquire as usize].defines().expect("an acquire defines its handle");
            let names = aliases(&cx, to);
            let held = quoted(name(&cx, to), "the handle");
            let used = callee_name(&cx, *at).unwrap_or("use");
            let ended =
                (0..*at).rev().find(|e| matches!(handles.acts.get(e), Some(Act::Release(l) | Act::Consume(l)) if names.contains(l)));
            let (message, first) = match kinds[*h] {
                Kind::Body => (format!("{held}'s body is read again with `{used}()` after every path already read it"), "reads the body"),
                Kind::Reader => (format!("`{used}()` on {held} runs after every path released the reader"), "releases the reader"),
                Kind::File => (format!("`{used}()` on {held} runs after every path closed the file"), "closes the file"),
            };
            let mut steps = vec![step(&cx, cx.body.spans[acquire as usize], format!("acquires {held}"))];
            if let Some(e) = ended {
                steps.push(step(&cx, cx.body.spans[e as usize], first));
            }
            steps.push(step(&cx, cx.body.spans[*at as usize], format!("`{used}()` needs it open")));
            out.push(finding(&cx, FlowKind::UseAfterClose, cx.body.spans[*at as usize], message, steps));
        }
    }
    out
}

// ---- `unchecked-fetch-status`.

pub fn unchecked_fetch_statuses(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Await { to, of } = *op else { continue };
            let Some(call) = def(&cx, root(&cx, of)) else { continue };
            let Op::Call { args, .. } = &cx.body.ops[call as usize] else { continue };
            if global(&cx, call) != Some("fetch") {
                continue;
            }
            // Only a URL with a path/query hole the caller fills (not a port/host-only local URL):
            // then the caller's input picks the resource that comes back, an error page included.
            let Some(url) = args.first().map(|a| a.value) else { continue };
            let hole = matches!(def_op(&cx, url), Some(Op::Concat { parts, .. }) if has_caller_path_hole(&cx, parts));
            let names = aliases(&cx, to);
            if !hole || captured(&cx, &names) || returned(&cx, &names) {
                continue;
            }
            let mut read = None;
            let mut checked = false;
            let mut escapes = false;
            for (i, op) in cx.body.ops.iter().enumerate() {
                match op {
                    Op::Load { base, key, .. } if names.contains(base) => {
                        checked |= !matches!(key, Key::Static(k) if !matches!(cx.atom(*k), "ok" | "status"));
                    }
                    Op::Call { this, args, callee, .. } => {
                        let value = if let CalleeRef::Value(v) = callee { Some(*v) } else { None };
                        escapes |= args.iter().map(|a| a.value).chain(value).any(|l| names.contains(&l));
                        if this.is_some_and(|t| names.contains(&t))
                            && let Some(m) = callee_name(&cx, i as u32).filter(|m| BODY_READS.contains(m))
                        {
                            read = read.or(Some((i, m)));
                        }
                    }
                    Op::Store { from, .. } | Op::StoreOuter { from, .. } | Op::Spread { from, .. } => escapes |= names.contains(from),
                    _ => {}
                }
            }
            let Some((read, method)) = read.filter(|_| !checked && !escapes) else { continue };
            let response = quoted(name(&cx, to), "the response");
            let message =
                format!("{response} of a `fetch` of the caller's URL is read with `{method}()` without checking `ok` or `status`");
            let steps = vec![
                step(&cx, cx.body.spans[call as usize], "fetches a URL built from the caller's input"),
                step(&cx, cx.body.spans[read], "reads the body of whatever came back, an error page included"),
            ];
            out.push(finding(&cx, FlowKind::UncheckedFetchStatus, cx.body.spans[at], message, steps));
        }
    }
    out
}

/// True when `parts` interpolates a caller-supplied value into the URL path or query (after the
/// authority's `/` if a scheme is present), skipping host/port-only templates like `http://127.0.0.1:${port}/status`.
fn has_caller_path_hole(cx: &Cx<'_>, parts: &[Piece]) -> bool {
    let mut prefix = String::new();
    for piece in parts {
        match *piece {
            Piece::Text(atom) => prefix.push_str(cx.atom(atom)),
            Piece::Hole(h) => {
                let in_path = match prefix.find("://") {
                    Some(scheme) => prefix[scheme + 3..].contains('/'),
                    None => prefix.contains('/') || prefix.contains('?'),
                };
                if in_path && from_param(cx, h) {
                    return true;
                }
            }
        }
    }
    false
}

// ---- `dropped-disposer`: a function that returns the only way to undo what it registered.

/// Methods that add a value to a collection or register it on a target: the value's argument.
fn adds(name: &str) -> Option<usize> {
    match name {
        "add" | "push" | "unshift" => Some(0),
        "set" | "on" | "addListener" | "addEventListener" => Some(1),
        _ => None,
    }
}

const REMOVES: &[&str] = &["delete", "splice", "filter", "removeEventListener", "off", "removeListener"];

/// Where a collection lives, named the same way from the function that fills it and from the
/// closure it returns: the outer slot holding it, and the field read from that slot.
fn collection(cx: &Cx, local: Local) -> Option<(Slot, Option<String>)> {
    let base = |l: Local| -> Option<Slot> {
        let l = root(cx, l);
        match def(cx, l).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::LoadOuter { slot, .. }) => Some(slot.clone()),
            None if l <= Local::from(cx.body.params) => Some(Slot::Captured { function: index(cx), local: l }),
            _ => None,
        }
    };
    match def_op(cx, local) {
        Some(Op::Load { base: b, key: Key::Static(key), .. }) => Some((base(*b)?, Some(cx.atom(*key).to_string()))),
        _ => Some((base(local)?, None)),
    }
}

/// The proof `ReturnFact::disposer` asks for: the function adds a parameter to a collection it does
/// not own and returns a closure that removes that same value from that same collection. The ops of
/// the add, the closure, and the closure's removal.
fn disposer(cx: &Cx) -> Option<(u32, FunctionId, u32)> {
    let returns: Vec<Local> =
        cx.body.blocks.iter().filter_map(|b| if let Term::Return(Some(v)) = b.term { Some(v) } else { None }).collect();
    let [returned] = returns[..] else { return None };
    let closure = closure_id(cx, returned)?;
    let inner = Cx::new(cx.program, &cx.program.summaries, closure)?;
    let me = index(cx);
    for at in 0..cx.body.ops.len() as u32 {
        let Some((receiver, m)) = method(cx, at) else { continue };
        let Some(arg) = adds(m) else { continue };
        let Op::Call { args, .. } = &cx.body.ops[at as usize] else { continue };
        let Some(added) = args.get(arg).map(|a| root(cx, a.value)).filter(|l| *l < Local::from(cx.body.params)) else { continue };
        let Some(place) = collection(cx, receiver) else { continue };
        if matches!(place, (Slot::Captured { function, .. }, None) if function == me) {
            // A collection of the function's own is gone when it returns.
            continue;
        }
        let names_added =
            |op: &Op| matches!(op, Op::LoadOuter { slot: Slot::Captured { function, local }, .. } if *function == me && *local == added);
        if !inner.body.ops.iter().any(names_added) {
            continue;
        }
        let removal = (0..inner.body.ops.len() as u32)
            .find(|r| method(&inner, *r).is_some_and(|(on, rm)| REMOVES.contains(&rm) && collection(&inner, on).as_ref() == Some(&place)));
        if let Some(removal) = removal {
            return Some((at, closure, removal));
        }
    }
    None
}

pub fn dropped_disposers(program: &Program) -> Vec<FlowFinding> {
    let mut proved: BTreeMap<FunctionId, Option<(u32, FunctionId, u32)>> = BTreeMap::new();
    let mut out = Vec::new();
    for cx in functions(program) {
        for at in 0..cx.body.ops.len() as u32 {
            let Op::Call { to, args, .. } = &cx.body.ops[at as usize] else { continue };
            if cx.reads[*to as usize] != 0 {
                continue;
            }
            let Some(callee) = target(&cx, at) else { continue };
            let proof = *proved.entry(callee).or_insert_with(|| Cx::new(program, &program.summaries, callee).and_then(|c| disposer(&c)));
            let Some((register, closure, removal)) = proof else { continue };
            // An `AbortSignal` passed along is the other way to undo the registration.
            let signal = args.iter().any(|a| match def_op(&cx, a.value) {
                Some(Op::Load { key: Key::Static(k), .. }) => cx.atom(*k) == "signal",
                Some(Op::Alloc { .. }) => cx.body.ops.iter().any(|o| {
                    matches!(o, Op::Store { base, key: Key::Static(k), .. } if root(&cx, *base) == root(&cx, a.value) && cx.atom(*k) == "signal")
                }),
                _ => false,
            });
            let (Some(registrar), Some(remover)) =
                (Cx::new(program, &program.summaries, callee), Cx::new(program, &program.summaries, closure))
            else {
                continue;
            };
            if signal {
                continue;
            }
            let called = callee_name(&cx, at).unwrap_or("the call");
            let message = format!(
                "the function `{called}()` returns to undo what it registered is thrown away: the registration can never be removed"
            );
            let steps = vec![
                step(&registrar, registrar.body.spans[register as usize], format!("`{called}()` registers the value it is given")),
                step(&remover, remover.body.spans[removal as usize], "the function it returns is the only thing that removes it"),
                step(&cx, cx.body.spans[at as usize], "this call drops that function"),
            ];
            out.push(finding(&cx, FlowKind::DroppedDisposer, cx.body.spans[at as usize], message, steps));
        }
    }
    out
}

// ---- `stream-pipe-unhandled-error`.

pub fn unhandled_pipes(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Some(to) = op.defines() else { continue };
            let Some((module, created)) = builtin(&cx, at as u32).filter(|b| READABLES.contains(b)) else { continue };
            let names = aliases(&cx, to);
            if captured(&cx, &names) || returned(&cx, &names) {
                continue;
            }
            let mut pipe = None;
            let mut handled = false;
            for (i, op) in cx.body.ops.iter().enumerate() {
                match op {
                    Op::Store { from, .. } | Op::StoreOuter { from, .. } => handled |= names.contains(from),
                    Op::Call { this, args, .. } => {
                        handled |= args.iter().any(|a| names.contains(&a.value));
                        if !this.is_some_and(|t| names.contains(&t)) {
                            continue;
                        }
                        match callee_name(&cx, i as u32) {
                            Some("pipe") => pipe = pipe.or(Some(i)),
                            Some(m) if LISTENS.contains(&m) => {
                                let event = args.first().and_then(|a| def_op(&cx, a.value));
                                handled |= !matches!(event, Some(Op::Const { value: Const::String(s), .. }) if cx.atom(*s) != "error");
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            let Some(pipe) = pipe.filter(|_| !handled) else { continue };
            let stream = quoted(name(&cx, to), "the stream");
            let message = format!(
                "{stream} from `{module}.{created}()` is piped with no `'error'` listener: a read error is unhandled and the destination stays open"
            );
            let steps = vec![
                step(&cx, cx.body.spans[at], format!("creates {stream}")),
                step(&cx, cx.body.spans[pipe], "pipes it; `pipe` does not forward its errors"),
            ];
            out.push(finding(&cx, FlowKind::StreamPipeUnhandledError, cx.body.spans[pipe], message, steps));
        }
    }
    out
}

// ---- `reentrant-acquire`: a promise-chain lock taken again by the work it guards.

/// A function that runs its parameter after the promise kept in a module slot and stores the result
/// back into that slot: `queue = queue.then(fn)`, so each call waits for every earlier one. The slot,
/// and the parameter that runs under the lock.
fn lock(cx: &Cx) -> Option<(Slot, usize)> {
    for (at, op) in cx.body.ops.iter().enumerate() {
        let Op::StoreOuter { slot: slot @ Slot::Module(_), from } = op else { continue };
        let mut value = root(cx, *from);
        for _ in 0..4 {
            let Some(d) = def(cx, value) else { break };
            let Some((receiver, m)) = method(cx, d).filter(|(_, m)| matches!(*m, "then" | "catch" | "finally")) else { break };
            let queued = matches!(def_op(cx, receiver), Some(Op::LoadOuter { slot: s, .. }) if s == slot);
            if m == "then" && queued && (d as usize) < at {
                let Op::Call { args, .. } = &cx.body.ops[d as usize] else { break };
                let param = args.iter().map(|a| root(cx, a.value)).find(|l| *l < Local::from(cx.body.params))?;
                return Some((slot.clone(), param as usize));
            }
            value = root(cx, receiver);
        }
    }
    None
}

type Locks = BTreeMap<FunctionId, Option<(Slot, usize)>>;

fn lock_of(program: &Program, locks: &mut Locks, id: FunctionId) -> Option<(Slot, usize)> {
    locks.entry(id).or_insert_with(|| Cx::new(program, &program.summaries, id).and_then(|c| lock(&c))).clone()
}

pub fn reentrant_acquires(program: &Program) -> Vec<FlowFinding> {
    let mut locks = Locks::new();
    let mut out = Vec::new();
    for cx in functions(program) {
        for at in 0..cx.body.ops.len() as u32 {
            let Some(callee) = target(&cx, at) else { continue };
            let Some((slot, param)) = lock_of(program, &mut locks, callee) else { continue };
            let Op::Call { args, .. } = &cx.body.ops[at as usize] else { continue };
            let Some(work) = args.get(param).and_then(|a| closure_id(&cx, a.value)) else { continue };
            let file = program.calls.functions[callee].0;
            let Some(path) = awaits_again(program, &mut locks, work, (file, &slot), 3) else { continue };
            let called = callee_name(&cx, at).unwrap_or("the lock");
            let message = format!(
                "the work passed to `{called}()` waits for `{called}()` again: the second call queues behind the first, which waits for it"
            );
            let mut steps = vec![step(&cx, cx.body.spans[at as usize], format!("`{called}()` runs this work after every earlier call"))];
            steps.extend(path);
            out.push(finding(&cx, FlowKind::ReentrantAcquire, cx.body.spans[at as usize], message, steps));
        }
    }
    out
}

/// The awaited calls from `function` down to an awaited call of a lock on `lock`, at most `depth` deep.
fn awaits_again(program: &Program, locks: &mut Locks, function: FunctionId, lock: (usize, &Slot), depth: u8) -> Option<Vec<TraceStep>> {
    let cx = Cx::new(program, &program.summaries, function)?;
    for at in 0..cx.body.ops.len() as u32 {
        let Op::Call { to, .. } = &cx.body.ops[at as usize] else { continue };
        let awaited = cx.body.ops.iter().any(|o| matches!(o, Op::Await { of, .. } if root(&cx, *of) == *to))
            || (cx.function.is_async && cx.body.blocks.iter().any(|b| matches!(b.term, Term::Return(Some(v)) if root(&cx, v) == *to)));
        let Some(callee) = target(&cx, at).filter(|_| awaited) else { continue };
        if program.calls.functions[callee].0 == lock.0 && lock_of(program, locks, callee).is_some_and(|(s, _)| s == *lock.1) {
            return Some(vec![step(&cx, cx.body.spans[at as usize], "and waits here for the same lock")]);
        }
        if depth > 0
            && let Some(mut rest) = awaits_again(program, locks, callee, lock, depth - 1)
        {
            rest.insert(0, step(&cx, cx.body.spans[at as usize], "waits for this call"));
            return Some(rest);
        }
    }
    None
}

// ---- `unbounded-retention-chain`.

pub fn retention_chains(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    let mut cleared: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for cx in functions(program) {
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::StoreOuter { slot: Slot::Module(slot), from } = op else { continue };
            let node = root(&cx, *from);
            if !matches!(def_op(&cx, node), Some(Op::Alloc { .. } | Op::Call { new: true, .. })) {
                continue;
            }
            let link = cx.body.ops[..at].iter().enumerate().find_map(|(i, op)| match op {
                Op::Store { base, key: Key::Static(key), from } if root(&cx, *base) == node => {
                    let old = matches!(def_op(&cx, *from), Some(Op::LoadOuter { slot: Slot::Module(s), .. }) if s == slot);
                    old.then_some((i, *key))
                }
                _ => None,
            });
            let Some((link, key)) = link else { continue };
            let field = cx.atom(key);
            if cleared.entry(cx.file).or_insert_with(|| cleared_fields(program, cx.file)).contains(field) {
                continue;
            }
            let state = cx.atom(*slot);
            let message = format!(
                "each call links a new object to the previous `{state}` through `.{field}` and nothing clears `.{field}`: every earlier object stays alive"
            );
            let steps = vec![
                step(&cx, cx.body.spans[link], format!("the new object points at the old `{state}`")),
                step(&cx, cx.body.spans[at], format!("and becomes `{state}`: the chain grows by one per call")),
            ];
            out.push(finding(&cx, FlowKind::UnboundedRetentionChain, cx.body.spans[at], message, steps));
        }
    }
    out
}

/// The fields some function of the file sets to `null` or `undefined`, or deletes.
fn cleared_fields(program: &Program, file: usize) -> BTreeSet<String> {
    let facts = &program.files[file];
    let mut fields = BTreeSet::new();
    for body in facts.flows.iter().flatten() {
        for op in &body.ops {
            match op {
                Op::Store { key: Key::Static(key), from, .. }
                    if body.ops.iter().any(|o| matches!(o, Op::Const { to, value: Const::Null | Const::Undefined } if to == from)) =>
                {
                    fields.insert(facts.atoms[*key as usize].clone());
                }
                Op::Delete { key: Key::Static(key), .. } => {
                    fields.insert(facts.atoms[*key as usize].clone());
                }
                _ => {}
            }
        }
    }
    fields
}

// ---- `unhandled-node-callback-error` and `sync-io-in-async-handler`.

pub fn unread_callback_errors(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        for at in 0..cx.body.ops.len() as u32 {
            let Some((module, name)) = builtin(&cx, at) else { continue };
            if !NODE_CALLBACKS.iter().any(|(m, names)| *m == module && names.contains(&name)) {
                continue;
            }
            let Op::Call { args, .. } = &cx.body.ops[at as usize] else { continue };
            let Some(callback) = args.last().and_then(|a| closure_id(&cx, a.value)) else { continue };
            let Some(inner) = Cx::new(program, &program.summaries, callback) else { continue };
            if inner.body.opaque || inner.function.params.first().is_some_and(|p| p.rest) {
                continue;
            }
            if inner.body.params > 0 && (inner.reads[0] > 0 || inner.body.locals[0].captured) {
                continue;
            }
            let named = inner.function.params.first().and_then(|p| p.name.as_deref());
            // A leading underscore says the error is ignored on purpose.
            if named.is_some_and(|n| n.starts_with('_')) {
                continue;
            }
            let error = named.map_or_else(|| "its error".to_string(), |n| format!("`{n}`"));
            let message = format!(
                "the callback of `{module}.{name}()` never reads {error}: when the call fails, the code goes on as if it had succeeded"
            );
            let steps = vec![
                step(&cx, cx.body.spans[at as usize], format!("`{name}()` calls back with an error first")),
                step(&inner, inner.function.span, format!("this callback ignores {error}")),
            ];
            out.push(finding(&cx, FlowKind::UnhandledNodeCallbackError, cx.body.spans[at as usize], message, steps));
        }
    }
    out
}

pub fn blocking_calls(program: &Program) -> Vec<FlowFinding> {
    let served = super::tick::served(program);
    let mut out = Vec::new();
    for cx in functions(program) {
        if !cx.function.is_async || !served[cx.file] {
            continue;
        }
        let Some(suspends) = cx.body.ops.iter().position(|op| matches!(op, Op::Await { .. })) else { continue };
        for at in 0..cx.body.ops.len() as u32 {
            let Some((module, name)) = builtin(&cx, at) else { continue };
            if !BLOCKING.iter().any(|(m, names)| *m == module && names.contains(&name)) {
                continue;
            }
            let message =
                format!("`{module}.{name}()` blocks the event loop inside an `async` function: all other work waits while it runs");
            let steps = vec![
                step(&cx, cx.body.spans[suspends], "the function awaits, so it runs among other work"),
                step(&cx, cx.body.spans[at as usize], format!("`{name}()` stops all of it until the I/O is done")),
            ];
            out.push(finding(&cx, FlowKind::SyncIoInAsyncHandler, cx.body.spans[at as usize], message, steps));
        }
    }
    out
}
