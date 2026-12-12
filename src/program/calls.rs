//! Resolves calls to the functions they reach and summarizes what each function does through
//! everything it calls. A function's own effects include those of functions written inside it:
//! a callback passed to `waitFor` or `forEach` runs as part of it.

use super::link::Linker;
use crate::finding::Span;
use crate::model::{BodyShape, Call, CallGraph, Callee, Effects, FileFacts, FileId, FunctionId, Owner};
use crate::rules::lexicon;
use std::collections::BTreeMap;

pub fn graph(files: &[FileFacts], linker: &Linker) -> CallGraph {
    let mut graph = CallGraph::default();
    // Per file, the id of its first function.
    let mut first = Vec::with_capacity(files.len());
    let mut exported: BTreeMap<(FileId, &str), usize> = BTreeMap::new();
    for (file, facts) in files.iter().enumerate() {
        first.push(graph.functions.len());
        for (index, function) in facts.functions.iter().enumerate() {
            graph.functions.push((file, index));
            exported.extend(function.exported_as.iter().map(|name| ((file, name.as_str()), index)));
        }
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
                let class = ancestry(facts, caller).find_map(|f| facts.functions[f].class.as_ref())?;
                let methods = facts.functions.iter().enumerate();
                methods.filter(|(_, f)| f.class.as_ref() == Some(class) && f.name.as_ref() == Some(method)).map(|(i, _)| i).next()
            }
            Callee::Method { class, name } => return method(files, linker, linker.type_decl(file, class)?, name, 0).map(|(f, i)| id(f, i)),
            Callee::Unknown => None,
        };
        index.map(|index| id(file, index))
    };
    for (file, index) in graph.functions.clone() {
        let function = &files[file].functions[index];
        graph.targets.push(function.calls.iter().map(|c| resolve(file, index, &c.callee)).collect());
        graph.forwards.push(match &function.body {
            BodyShape::Forward { callee, .. } => resolve(file, index, callee),
            BodyShape::Other => None,
        });
        let mut inner = vec![id(file, index)];
        let facts = &files[file];
        let mut inline = vec![index];
        for (i, f) in facts.functions.iter().enumerate().skip(index + 1) {
            if f.inline && f.parent.is_some_and(|p| inline.contains(&p)) {
                inline.push(i);
                inner.push(id(file, i));
            }
        }
        graph.inner.push(inner);
    }
    graph
}

/// Per function, what it and the callbacks that run as part of it do, joined over every function
/// they call: the call graph's own reading of effects, before any body is interpreted.
pub fn effects(files: &[FileFacts], graph: &CallGraph) -> Vec<Effects> {
    // Per file, the innermost function around each environment read; functions are in source order.
    let env_readers: Vec<Vec<usize>> = files
        .iter()
        .map(|f| f.env_reads.iter().filter_map(|read| f.functions.iter().rposition(|g| g.span.contains(read.span))).collect())
        .collect();
    let own: Vec<Effects> = (0..graph.functions.len()).map(|id| own_effects(files, graph, &env_readers, id)).collect();
    let callees: Vec<Vec<FunctionId>> = (0..graph.functions.len())
        .map(|id| graph.inner[id].iter().flat_map(|g| graph.targets[*g].iter().flatten().copied()).collect())
        .collect();
    let mut callers: Vec<Vec<FunctionId>> = vec![Vec::new(); graph.functions.len()];
    for (caller, targets) in callees.iter().enumerate() {
        for callee in targets {
            callers[*callee].push(caller);
        }
    }
    // Least fixed point: effects only grow, so cycles and recursion settle on their own.
    let mut effects = own.clone();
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
fn method(files: &[FileFacts], linker: &Linker, (file, class): (FileId, usize), name: &str, depth: usize) -> Option<(FileId, usize)> {
    const MAX_DEPTH: usize = 8;
    let decl = &files[file].types[class];
    let own = files[file].functions.iter().position(|f| f.class.as_ref() == Some(&decl.name) && f.name.as_deref() == Some(name));
    match own {
        Some(index) => Some((file, index)),
        None if depth < MAX_DEPTH => {
            let parent = decl.extends.first().and_then(|r| linker.type_decl(file, r))?;
            method(files, linker, parent, name, depth + 1)
        }
        None => None,
    }
}

/// The function itself, then each function it is written in, innermost first.
fn ancestry(facts: &FileFacts, index: usize) -> impl Iterator<Item = usize> + '_ {
    std::iter::successors(Some(index), |i| facts.functions[*i].parent)
}

/// What the function and the callbacks that run as part of it do themselves; what the functions
/// they call do joins in through the call graph.
fn own_effects(files: &[FileFacts], graph: &CallGraph, env_readers: &[Vec<usize>], id: FunctionId) -> Effects {
    let mut effects = Effects::default();
    let outer = graph.functions[id].1;
    for inner in &graph.inner[id] {
        let (file, index) = graph.functions[*inner];
        let facts = &files[file];
        let function = &facts.functions[index];
        let calls = function.calls.iter().zip(&graph.targets[*inner]);
        if function.calls.iter().any(|c| lexicon::asserts(&c.name, c.root.as_deref())) {
            effects = effects.with(Effects::ASSERTS);
        }
        // A resolved callee that retries shows in its own summary, not here.
        if function.retry_loop || calls.clone().any(|(c, target)| target.is_none() && lexicon::retries(&c.name)) {
            effects = effects.with(Effects::RETRIES);
        }
        let writes = function.writes.iter().any(|w| nonlocal(facts, outer, index, w.target))
            || function.calls.iter().any(|c| lexicon::mutates(&c.name) && nonlocal(facts, outer, index, c.receiver));
        let unresolved = calls.filter(|(_, target)| target.is_none()).map(|(c, _)| reach(facts, c));
        let (io, unknown) = unresolved.fold((false, false), |(io, unknown), r| (io || r == Reach::Io, unknown || r == Reach::Unknown));
        let flags = [
            (writes, Effects::WRITES_OUTER),
            (io || env_readers[file].contains(&index), Effects::IO),
            (function.is_async, Effects::AWAITS),
            (unknown, Effects::UNKNOWN),
            (function.throws > 0 || !function.invariants.is_empty(), Effects::THROWS),
        ];
        effects = flags.into_iter().filter(|(set, _)| *set).fold(effects, |e, (_, bit)| e.with(bit));
    }
    effects
}

/// What a call the graph does not resolve reaches.
#[derive(PartialEq, Eq)]
enum Reach {
    /// A builtin that only computes from its arguments or changes its receiver, which a write records.
    Pure,
    Io,
    Unknown,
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

/// Global functions, and members of global namespaces, that compute only from their arguments.
const PURE_GLOBALS: &[(&str, &[&str])] = &[
    ("Array", &["from", "isArray", "of"]),
    ("BigInt", &["*"]),
    ("Boolean", &["*"]),
    ("Date", &["UTC", "parse"]),
    ("Error", &["*"]),
    ("JSON", &["parse", "stringify"]),
    ("Map", &["*"]),
    ("Math", &["*"]),
    ("Number", &["*"]),
    ("Object", &["create", "entries", "fromEntries", "getOwnPropertyNames", "getPrototypeOf", "groupBy", "hasOwn", "is", "keys", "values"]),
    ("Promise", &["all", "allSettled", "any", "race", "reject", "resolve", "withResolvers"]),
    ("RegExp", &["*"]),
    ("Set", &["*"]),
    ("String", &["*"]),
    ("Symbol", &["*"]),
    ("TypeError", &["*"]),
    ("URL", &["*"]),
    ("URLSearchParams", &["*"]),
    ("WeakMap", &["*"]),
    ("WeakSet", &["*"]),
    ("atob", &["*"]),
    ("btoa", &["*"]),
    ("decodeURI", &["*"]),
    ("decodeURIComponent", &["*"]),
    ("encodeURI", &["*"]),
    ("encodeURIComponent", &["*"]),
    ("isFinite", &["*"]),
    ("isNaN", &["*"]),
    ("parseFloat", &["*"]),
    ("parseInt", &["*"]),
    ("structuredClone", &["*"]),
];

/// Methods of arrays, strings, maps, sets and promises that compute from their receiver.
const PURE_METHODS: &[&str] = &[
    "at",
    "catch",
    "charAt",
    "charCodeAt",
    "codePointAt",
    "concat",
    "endsWith",
    "entries",
    "every",
    "exec",
    "filter",
    "finally",
    "find",
    "findIndex",
    "findLast",
    "findLastIndex",
    "flat",
    "flatMap",
    "forEach",
    "get",
    "has",
    "includes",
    "indexOf",
    "join",
    "keys",
    "lastIndexOf",
    "localeCompare",
    "map",
    "match",
    "matchAll",
    "normalize",
    "padEnd",
    "padStart",
    "reduce",
    "reduceRight",
    "repeat",
    "replace",
    "replaceAll",
    "slice",
    "some",
    "split",
    "startsWith",
    "substring",
    "test",
    "then",
    "toFixed",
    "toLowerCase",
    "toReversed",
    "toSorted",
    "toSpliced",
    "toString",
    "toUpperCase",
    "trim",
    "trimEnd",
    "trimStart",
    "values",
    "with",
];

fn reach(facts: &FileFacts, call: &Call) -> Reach {
    let global = |names: &[&str], name: &str| names.contains(&name);
    match (&call.callee, call.receiver) {
        (Callee::Import { import, .. }, _) => {
            let specifier = facts.imports[*import].specifier.as_str();
            match IO_MODULES.contains(&specifier.strip_prefix("node:").unwrap_or(specifier)) {
                true => Reach::Io,
                false => Reach::Unknown,
            }
        }
        (Callee::Unknown, Owner::Global) => {
            let root = call.root.as_deref().unwrap_or_default();
            let clock = matches!((root, call.name.as_str()), ("Date", "now") | ("Math", "random"));
            if clock || global(IO_GLOBALS, root) {
                return Reach::Io;
            }
            let pure = PURE_GLOBALS.iter().any(|(g, names)| *g == root && (names.contains(&"*") || names.contains(&call.name.as_str())));
            if pure { Reach::Pure } else { Reach::Unknown }
        }
        (Callee::Unknown, Owner::NoReceiver) if global(IO_FUNCTIONS, &call.name) => Reach::Io,
        (Callee::Unknown, Owner::NoReceiver) if PURE_GLOBALS.iter().any(|(g, _)| *g == call.name) => Reach::Pure,
        (Callee::Unknown, Owner::NoReceiver) => Reach::Unknown,
        (_, Owner::NoReceiver) => Reach::Unknown,
        (_, _) if global(PURE_METHODS, &call.name) || lexicon::mutates(&call.name) => Reach::Pure,
        _ => Reach::Unknown,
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
    let mut seen = vec![id];
    let mut current = graph.forwards[id].filter(|_| verbatim(id))?;
    while verbatim(current)
        && let Some(next) = graph.forwards[current]
    {
        if seen.contains(&next) {
            break;
        }
        seen.push(current);
        current = next;
    }
    Some(current)
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::{Effects, Program};
    use crate::snapshot::Snapshot;

    fn program(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    /// The effects of each named function of `src/a.ts`, in source order.
    fn effects(text: &str) -> Vec<(String, Effects)> {
        let program = program(&[("src/a.ts", text)]);
        let named = (0..program.calls.functions.len()).filter_map(|id| Some((program.function(id).name.clone()?, id)));
        named.map(|(name, id)| (name, program.summaries[id].effects.only(Effects::LEGACY))).collect()
    }

    fn of(bits: &[Effects]) -> Effects {
        bits.iter().fold(Effects::default(), |all, bit| all.with(*bit))
    }

    #[test]
    fn each_effect_is_set_by_what_a_function_does_and_joined_over_what_it_calls() {
        let text = "import { readFileSync } from 'node:fs'\nimport { thing } from 'some-package'\nlet count = 0\n\
            export const pure = (xs: number[]) => xs.map((x) => Math.max(x, 0)).filter((x) => x > 1).join(',')\n\
            export const local = () => {\n  const xs: number[] = []\n  xs.push(1)\n  return JSON.stringify(xs)\n}\n\
            export const clock = () => Date.now()\n\
            export const env = () => process.env.HOME\n\
            export const log = () => console.log('hi')\n\
            export const read = (p: string) => readFileSync(p, 'utf8')\n\
            export const viaClock = () => clock() + 1\n\
            export const bump = () => {\n  count += 1\n}\n\
            export const viaBump = () => bump()\n\
            export const fill = (xs: number[]) => xs.push(1)\n\
            export async function wait() {\n  await Promise.resolve(1)\n}\n\
            export const viaWait = () => wait()\n\
            export const external = () => thing()\n\
            export function fail(x: number) {\n  if (x < 0) throw new Error('negative')\n  return x\n}\n\
            export const viaFail = () => fail(1)\n";
        let none = Effects::default();
        let expected = [
            ("pure", none),
            ("local", none),
            ("clock", Effects::IO),
            ("env", Effects::IO),
            ("log", Effects::IO),
            ("read", Effects::IO),
            ("viaClock", Effects::IO),
            ("bump", Effects::WRITES_OUTER),
            ("viaBump", Effects::WRITES_OUTER),
            ("fill", Effects::WRITES_OUTER),
            ("wait", Effects::AWAITS),
            ("viaWait", Effects::AWAITS),
            ("external", Effects::UNKNOWN),
            ("fail", Effects::THROWS),
            ("viaFail", Effects::THROWS),
        ];
        let expected: Vec<(String, Effects)> = expected.into_iter().map(|(n, e)| (n.to_string(), e)).collect();
        assert_eq!(effects(text), expected);
    }

    #[test]
    fn a_callback_that_runs_as_part_of_a_function_brings_its_effects_and_chains_join_transitively() {
        let text = "let seen: string[] = []\n\
            export function first(xs: string[]) {\n  xs.forEach((x) => {\n    seen.push(x)\n  })\n  return second()\n}\n\
            function second() {\n  return third()\n}\n\
            async function third() {\n  if (Math.random() > 2) throw new Error('never')\n}\n";
        let found = effects(text);
        let all = of(&[Effects::WRITES_OUTER, Effects::IO, Effects::AWAITS, Effects::THROWS]);
        assert_eq!(found[0], ("first".to_string(), all));
        assert_eq!(found[1], ("second".to_string(), of(&[Effects::IO, Effects::AWAITS, Effects::THROWS])));
    }
}
