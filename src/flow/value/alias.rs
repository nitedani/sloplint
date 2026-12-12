//! `aliased-input-mutation`: an exported function changes an argument's own object in place, and a
//! caller hands it an object that outlives the call: one the caller reads afterwards, or a
//! module-level literal. Without such a caller the change may be the contract, and nothing is said.

use super::{FileInfo, ParamMutation};
use crate::finding::{Span, TraceStep};
use crate::flow::interp::Cx;
use crate::model::{BlockId, CalleeRef, FileKind, FlowBody, FlowFinding, FlowKind, FunctionId, Key, Local, Op, Program, Slot, Term, Trace};
use std::collections::{BTreeMap, HashSet};

/// Names that say the function changes what it is given.
const CHANGES: &[&str] = &[
    "mutate",
    "apply",
    "patch",
    "assign",
    "set",
    "update",
    "init",
    "normalize",
    "fill",
    "add",
    "push",
    "register",
    "merge",
    "extend",
    "install",
    "configure",
    "prepare",
    "reset",
    "clear",
    "remove",
    "delete",
    "sort",
    "shuffle",
    "decorate",
    "augment",
    "inject",
    "attach",
    "populate",
    "ensure",
    "mark",
    "strip",
    "sanitize",
    "fix",
    "polyfill",
    "enhance",
    "hydrate",
    "write",
    "append",
    "insert",
    "upsert",
];

/// Parameters handed over to be changed: a builder, a context, a draft, an output.
const HANDED_OVER: &[&str] = &["Builder", "Context", "State", "Mutable", "Draft", "Request", "Response", "Store", "Writable"];
const HANDED_OVER_NAMES: &[&str] = &["ctx", "context", "state", "draft", "acc", "target", "dest", "out", "into", "req", "res", "builder"];

fn changes_by_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    CHANGES.iter().any(|prefix| lower.starts_with(prefix))
}

pub(super) fn findings(program: &Program, infos: &[FileInfo], mutations: Vec<ParamMutation>) -> Vec<FlowFinding> {
    let mut first: BTreeMap<(FunctionId, usize), ParamMutation> = BTreeMap::new();
    for m in mutations {
        let function = program.function(m.function);
        let param = function.params.get(m.param);
        let handed = param.is_some_and(|p| {
            p.type_text.as_deref().is_some_and(|t| HANDED_OVER.iter().any(|w| t.contains(w)))
                || p.name.as_deref().is_some_and(|n| HANDED_OVER_NAMES.contains(&n))
        });
        if handed || function.name.as_deref().is_some_and(changes_by_name) {
            continue;
        }
        first.entry((m.function, m.param)).or_insert(m);
    }
    if first.is_empty() {
        return Vec::new();
    }
    let wanted: HashSet<FunctionId> = first.keys().map(|(f, _)| *f).collect();
    let mut evidence: BTreeMap<(FunctionId, usize), (FunctionId, Span, String)> = BTreeMap::new();
    for caller in 0..program.calls.functions.len() {
        let (file, _) = program.calls.functions[caller];
        if program.files[file].kind != FileKind::Source {
            continue;
        }
        let Some(cx) = Cx::new(program, &program.summaries, caller) else { continue };
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { callee: CalleeRef::Site(site), args, .. } = op else { continue };
            let Some(target) = program.calls.targets[caller].get(*site as usize).copied().flatten() else { continue };
            if !wanted.contains(&target) || target == caller {
                continue;
            }
            for (i, arg) in args.iter().take_while(|a| !a.spread).enumerate() {
                if !first.contains_key(&(target, i)) || evidence.contains_key(&(target, i)) {
                    continue;
                }
                if let Some(why) = outlives(&cx, &infos[file], at as u32, arg.value, first[&(target, i)].key.as_deref()) {
                    evidence.insert((target, i), (caller, cx.body.spans[at], why));
                }
            }
        }
    }
    let mut out = Vec::new();
    for ((function, param), m) in first {
        let Some((caller, call, why)) = evidence.remove(&(function, param)) else { continue };
        let name = program.function(function).name.clone().unwrap_or_else(|| "it".to_string());
        let param_name =
            program.function(function).params.get(param).and_then(|p| p.name.clone()).unwrap_or_else(|| format!("argument {}", param + 1));
        let message = format!("{} `{param_name}` of `{name}`, and a caller {why}: the caller's object changes under it", m.what);
        let steps = vec![
            TraceStep { path: program.function_path(function).clone(), span: m.span, note: "changed in place here".to_string() },
            TraceStep {
                path: program.function_path(caller).clone(),
                span: call,
                note: "a caller passes an object that outlives the call".to_string(),
            },
        ];
        out.push(FlowFinding {
            kind: FlowKind::AliasedInputMutation,
            function,
            span: m.span,
            message,
            trace: Trace { steps, input: None },
        });
    }
    out
}

/// Why the object `arg` holds outlives the call at `at`: the caller reads it afterwards (the field
/// `key` the callee changed, when it changed one), or it is a module-level literal.
fn outlives(cx: &Cx, info: &FileInfo, at: u32, arg: Local, key: Option<&str>) -> Option<String> {
    let body = cx.body;
    if let Some(Op::LoadOuter { slot: Slot::Module(name), .. }) = cx.defs[arg as usize].map(|d| &body.ops[d as usize])
        && info.literals.contains_key(cx.atom(*name))
    {
        return Some(format!("passes the module-level literal `{}`", cx.atom(*name)));
    }
    let local = cx.atom(body.locals[arg as usize].name?);
    match key {
        Some(key) => read_after(
            body,
            at,
            |op| matches!(op, Op::Load { base, key: Key::Static(k), .. } if *base == arg && cx.atom(*k) == key),
            arg,
            false,
        )
        .then(|| format!("reads `{local}.{key}` after passing `{local}`")),
        None => read_after(body, at, |op| op.uses().contains(&arg), arg, true).then(|| format!("reads `{local}` after passing it")),
    }
}

/// Some path from after the op at `at` makes a `read` before writing `local`; with `whole`,
/// returning, throwing or branching on `local` reads it too.
fn read_after(body: &FlowBody, at: u32, read: impl Fn(&Op) -> bool, local: Local, whole: bool) -> bool {
    let start = body.blocks.iter().position(|b| b.ops.contains(&at)).unwrap_or(0) as BlockId;
    let mut seen = vec![false; body.blocks.len()];
    let mut work = vec![(start, at + 1)];
    while let Some((b, from)) = work.pop() {
        let block = &body.blocks[b as usize];
        let mut written = false;
        for o in from..block.ops.end {
            let op = &body.ops[o as usize];
            if read(op) {
                return true;
            }
            if op.defines() == Some(local) {
                written = true;
                break;
            }
        }
        if written {
            continue;
        }
        match block.term {
            Term::Return(Some(v)) | Term::Throw(v) if whole && v == local => return true,
            Term::Branch { on, .. } if whole && on == local => return true,
            _ => {}
        }
        for s in body.successors(b) {
            if !std::mem::replace(&mut seen[s as usize], true) {
                work.push((s, body.blocks[s as usize].ops.start));
            }
        }
    }
    false
}
