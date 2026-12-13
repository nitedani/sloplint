//! Resolves calls to the functions they reach and summarizes what each function does through
//! everything it calls. A function's own effects include those of functions written inside it:
//! a callback passed to `waitFor` or `forEach` runs as part of it.

use super::link::Linker;
use crate::finding::Span;
use crate::model::{BodyShape, Call, CallGraph, Callee, Effects, FileFacts, FileId, FunctionId, Owner};
use crate::rules::lexicon;
use std::collections::{BTreeSet, HashMap};

pub fn graph(files: &[FileFacts], linker: &Linker) -> CallGraph {
    let mut graph = CallGraph::default();
    // Per file, the id of its first function.
    let mut first = Vec::with_capacity(files.len());
    let mut exported: HashMap<(FileId, &str), usize> = HashMap::new();
    let mut class_methods: HashMap<(FileId, &str, &str), usize> = HashMap::new();
    let mut inline_children: Vec<Vec<Vec<usize>>> = Vec::with_capacity(files.len());
    for (file, facts) in files.iter().enumerate() {
        first.push(graph.functions.len());
        let mut children = vec![Vec::new(); facts.functions.len()];
        for (index, function) in facts.functions.iter().enumerate() {
            graph.functions.push((file, index));
            for name in &function.exported_as {
                exported.insert((file, name.as_str()), index);
            }
            if let (Some(class), Some(name)) = (function.class.as_deref(), function.name.as_deref()) {
                class_methods.entry((file, class, name)).or_insert(index);
            }
            if function.inline
                && let Some(p) = function.parent
                && p < index
            {
                children[p].push(index);
            }
        }
        inline_children.push(children);
    }
    let id = |file: FileId, index: usize| first[file] + index;
    let resolve = |file: FileId, caller: usize, callee: &Callee| -> Option<FunctionId> {
        let facts = &files[file];
        let index = match callee {
            Callee::Local(index) => Some(*index),
            Callee::Import { import, name } => {
                let (declaring, name) = linker.declared(file, *import, name)?;
                return exported.get(&(declaring, name)).map(|index| id(declaring, *index));
            }
            Callee::This(method) => {
                let class = ancestry(facts, caller).find_map(|f| facts.functions[f].class.as_deref())?;
                class_methods.get(&(file, class, method.as_str())).copied()
            }
            Callee::Method { class, name } => return method(files, linker, linker.type_decl(file, class)?, name).map(|(f, i)| id(f, i)),
            Callee::Unknown => None,
        };
        index.map(|index| id(file, index))
    };
    graph.targets.reserve(graph.functions.len());
    graph.forwards.reserve(graph.functions.len());
    graph.inner.reserve(graph.functions.len());
    let mut stack = Vec::new();
    for &(file, index) in &graph.functions {
        let function = &files[file].functions[index];
        graph.targets.push(function.calls.iter().map(|c| resolve(file, index, &c.callee)).collect());
        graph.forwards.push(match &function.body {
            BodyShape::Forward { callee, .. } => resolve(file, index, callee),
            BodyShape::Other => None,
        });
        let children = &inline_children[file];
        let mut inner = vec![id(file, index)];
        if !children[index].is_empty() {
            stack.clear();
            stack.push(index);
            while let Some(cur) = stack.pop() {
                for &child in &children[cur] {
                    inner.push(id(file, child));
                    if !children[child].is_empty() {
                        stack.push(child);
                    }
                }
            }
            inner.sort_unstable();
        }
        graph.inner.push(inner);
    }
    graph
}

/// Per function, whether it or the callbacks that run as part of it assert or retry, joined over
/// every function they call: the two bits a call's name decides, which the interpreter cannot.
pub fn named(files: &[FileFacts], graph: &CallGraph) -> Vec<Effects> {
    let own: Vec<Effects> = (0..graph.functions.len()).map(|id| named_own(files, graph, id)).collect();
    let callees: Vec<Vec<FunctionId>> = (0..graph.functions.len())
        .map(|id| graph.inner[id].iter().flat_map(|g| graph.targets[*g].iter().flatten().copied()).collect())
        .collect();
    let mut callers: Vec<Vec<FunctionId>> = vec![Vec::new(); graph.functions.len()];
    for (caller, targets) in callees.iter().enumerate() {
        for callee in targets {
            callers[*callee].push(caller);
        }
    }
    // Least fixed point: the bits only grow, so cycles and recursion settle on their own.
    let mut effects = own;
    let mut queue: Vec<FunctionId> = (0..graph.functions.len()).collect();
    while let Some(callee) = queue.pop() {
        for caller in &callers[callee] {
            let joined = effects[*caller].with(effects[callee]);
            if joined != effects[*caller] {
                effects[*caller] = joined;
                queue.push(*caller);
            }
        }
    }
    effects
}

/// Method `name` of a class, or of the classes it extends.
fn method(files: &[FileFacts], linker: &Linker, mut class: (FileId, usize), name: &str) -> Option<(FileId, usize)> {
    let mut seen = BTreeSet::new();
    while seen.insert(class) {
        let (file, index) = class;
        let decl = &files[file].types[index];
        if let Some(index) =
            files[file].functions.iter().position(|f| f.class.as_ref() == Some(&decl.name) && f.name.as_deref() == Some(name))
        {
            return Some((file, index));
        }
        class = linker.type_decl(file, decl.extends.first()?)?;
    }
    None
}

/// The function itself, then each function it is written in, innermost first.
fn ancestry(facts: &FileFacts, index: usize) -> impl Iterator<Item = usize> + '_ {
    std::iter::successors(Some(index), |i| facts.functions[*i].parent)
}

/// Whether the function and the callbacks that run as part of it assert or retry themselves.
fn named_own(files: &[FileFacts], graph: &CallGraph, id: FunctionId) -> Effects {
    let mut effects = Effects::default();
    for inner in &graph.inner[id] {
        let (file, index) = graph.functions[*inner];
        let function = &files[file].functions[index];
        if function.calls.iter().any(|c| lexicon::asserts(&c.name, c.root.as_deref())) {
            effects = effects.with(Effects::ASSERTS);
        }
        // A resolved callee that retries shows in its own summary, not here.
        let calls = function.calls.iter().zip(&graph.targets[*inner]);
        if function.retry_loop || calls.clone().any(|(c, target)| target.is_none() && lexicon::retries(&c.name)) {
            effects = effects.with(Effects::RETRIES);
        }
    }
    effects
}

/// Globals whose every member touches the world outside the program.
const IO_GLOBALS: &[&str] = &[
    "Bun",
    "Deno",
    "console",
    "crypto",
    "document",
    "globalThis",
    "history",
    "indexedDB",
    "localStorage",
    "location",
    "navigator",
    "performance",
    "process",
    "sessionStorage",
    "window",
];

/// Global functions that read time, randomness, the network or the event loop.
const IO_FUNCTIONS: &[&str] = &[
    "EventSource",
    "WebSocket",
    "XMLHttpRequest",
    "alert",
    "cancelAnimationFrame",
    "clearInterval",
    "clearTimeout",
    "confirm",
    "fetch",
    "postMessage",
    "prompt",
    "queueMicrotask",
    "requestAnimationFrame",
    "requestIdleCallback",
    "setImmediate",
    "setInterval",
    "setTimeout",
];

/// Node modules whose exports touch the file system, processes, the network or the clock.
const IO_MODULES: &[&str] = &[
    "child_process",
    "cluster",
    "crypto",
    "dgram",
    "dns",
    "fs",
    "fs/promises",
    "http",
    "http2",
    "https",
    "net",
    "os",
    "perf_hooks",
    "process",
    "readline",
    "timers",
    "timers/promises",
    "tls",
    "worker_threads",
];

/// Whether reading the global `name` reads the world outside the program: `process.env`, `window.location`.
pub fn io_global(name: &str) -> bool {
    IO_GLOBALS.contains(&name)
}

/// Whether a call nothing resolves touches the world outside the program, by what it names: an
/// export of a Node I/O module, a member of an I/O global, the clock, or an I/O global function.
pub fn does_io(facts: &FileFacts, call: &Call) -> bool {
    match (&call.callee, call.receiver) {
        (Callee::Import { import, .. }, _) => {
            let specifier = facts.imports[*import].specifier.as_str();
            IO_MODULES.contains(&specifier.strip_prefix("node:").unwrap_or(specifier))
        }
        (Callee::Unknown, Owner::Global) => {
            let root = call.root.as_deref().unwrap_or_default();
            matches!((root, call.name.as_str()), ("Date", "now") | ("Math", "random")) || IO_GLOBALS.contains(&root)
        }
        (Callee::Unknown, Owner::NoReceiver) => IO_FUNCTIONS.contains(&call.name.as_str()),
        _ => false,
    }
}

/// Whether a write by function `inner`, which runs as part of `outer`, reaches state `outer` does not own.
fn nonlocal(facts: &FileFacts, outer: usize, inner: usize, owner: Owner) -> bool {
    let depth = |index: usize| ancestry(facts, index).count();
    match owner {
        Owner::This | Owner::Module | Owner::Global => true,
        // A callback's own parameter is an element it was handed, not the caller's argument.
        Owner::Param => inner == outer,
        Owner::Captured(declaring) => depth(declaring) < depth(outer),
        Owner::Local | Owner::NoReceiver => false,
    }
}

/// A write to state a function does not own.
pub struct NonlocalWrite {
    pub span: Span,
    pub text: String,
}

/// Writes to state the function does not own, by itself or by a callback that runs as part of
/// it, outside a lazy cache filling itself.
pub fn nonlocal_writes(files: &[FileFacts], graph: &CallGraph, id: FunctionId) -> Vec<NonlocalWrite> {
    let (file, outer) = graph.functions[id];
    let facts = &files[file];
    let mut out = Vec::new();
    for inner in &graph.inner[id] {
        let index = graph.functions[*inner].1;
        let function = &facts.functions[index];
        for write in function.writes.iter().filter(|w| !w.memo_guarded && nonlocal(facts, outer, index, w.target)) {
            out.push(NonlocalWrite { span: write.span, text: write.text.clone() });
        }
        for call in
            function.calls.iter().filter(|c| !c.memo_guarded && lexicon::mutates(&c.name) && nonlocal(facts, outer, index, c.receiver))
        {
            out.push(NonlocalWrite { span: call.span, text: format!("{}()", call.name) });
        }
    }
    out
}

/// Where a chain of forwarders that pass their parameters on unchanged ends.
pub fn forwards_to(files: &[FileFacts], graph: &CallGraph, id: FunctionId) -> Option<FunctionId> {
    let verbatim = |f: FunctionId| {
        let (file, index) = graph.functions[f];
        matches!(files[file].functions[index].body, BodyShape::Forward { args_verbatim: true, .. })
    };
    let mut seen = BTreeSet::from([id]);
    let mut current = graph.forwards[id].filter(|_| verbatim(id))?;
    while verbatim(current)
        && let Some(next) = graph.forwards[current]
    {
        if seen.contains(&next) {
            break;
        }
        seen.insert(current);
        current = next;
    }
    Some(current)
}
