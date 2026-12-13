//! A computed key and a JSON value can also be one line of a plain text report.

use crate::flow::interp::{self, Cx, Target};
use crate::flow::platform::Of;
use crate::flow::protocol::{self, method};
use crate::model::{CalleeRef, FunctionId, Key, Local, Op, Slot, Term, TyTag};
use std::collections::BTreeSet;

pub(super) fn only_text(source: &Cx, value: Local) -> bool {
    let program = source.program;
    let mut pending = vec![(source.id, value)];
    let mut seen = BTreeSet::new();
    let mut observed = false;
    while let Some((id, local)) = pending.pop() {
        if !seen.insert((id, local)) {
            continue;
        }
        let Some(cx) = Cx::new(program, &program.summaries, id) else { return false };
        let index = local as usize;
        if cx.body.opaque || cx.body.locals[index].captured || cx.reads[index] == 0 {
            return false;
        }
        let parameter = local < Local::from(cx.body.params);
        if !parameter && cx.defs[index].is_none() {
            return false;
        }
        let mut reads = 0;
        for (at, op) in cx.body.ops.iter().enumerate() {
            if parameter && op.defines() == Some(local) {
                return false;
            }
            let count = op.uses().iter().filter(|&&v| v == local).count();
            if count == 0 {
                continue;
            }
            reads += count as u32;
            match op {
                Op::Copy { to, .. } | Op::Assert { to, .. } | Op::Concat { to, .. } => pending.push((id, *to)),
                Op::Call { args, new: false, .. } if !args.iter().any(|a| a.spread) => {
                    let at = at as u32;
                    if text_sink(&cx, at, local) {
                        observed = true;
                        continue;
                    }
                    let Some(target) = protocol::target(&cx, at) else { return false };
                    let Some(pos) = args.iter().position(|a| a.value == local) else { return false };
                    if count != 1
                        || !matches!(op, Op::Call { this: None, .. })
                        || program.function(target).params.get(pos).is_none_or(|p| p.rest)
                    {
                        return false;
                    }
                    pending.push((target, pos as Local));
                }
                _ => return false,
            }
        }
        for block in &cx.body.blocks {
            if matches!(block.term, Term::Return(Some(v)) if v == local) {
                reads += 1;
                if returns(&cx, &mut pending).is_none() {
                    return false;
                }
            }
        }
        if reads != cx.reads[index] {
            return false;
        }
    }
    observed
}

fn text_sink(cx: &Cx, at: u32, local: Local) -> bool {
    if matches!(interp::resolve(cx, at), Target::Platform(row) if row.of == Of::Namespace("console")) {
        return true;
    }
    let Some((receiver, "writeText")) = method(cx, at) else { return false };
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return false };
    if args.first().is_none_or(|a| a.value != local) {
        return false;
    }
    let Some(load) = cx.definition(receiver, at) else { return false };
    let Op::Load { base, key: Key::Static(key), .. } = cx.body.ops[load as usize] else { return false };
    let Some(global) = cx.definition(base, load) else { return false };
    cx.atom(key) == "clipboard"
        && matches!(cx.body.ops[global as usize], Op::LoadOuter { slot: Slot::Global(name), .. } if cx.atom(name) == "navigator")
}

fn returns(cx: &Cx, pending: &mut Vec<(FunctionId, Local)>) -> Option<()> {
    let program = cx.program;
    let index = protocol::index(cx);
    if cx.function.inline {
        let parent = program.functions_of(cx.file).start + cx.function.parent?;
        let outer = Cx::new(program, &program.summaries, parent)?;
        pending.push((parent, joined_map(&outer, index)?));
        return Some(());
    }
    let callers = &program.demand.callers[cx.id];
    if !program.frontier.closed[cx.id]
        || cx.function.used_as_value
        || callers.is_empty()
        || !program.demand.renders[cx.id].is_empty()
        || *cx.facts.references.module_calls.get(index)? != 0
    {
        return None;
    }
    for &(caller, site) in callers {
        let (file, function) = program.calls.functions[caller];
        let body = program.files[file].flows[function].as_ref()?;
        let result = body.ops.iter().find_map(|op| match op {
            Op::Call { callee: CalleeRef::Site(s), to, .. } if *s as usize == site => Some(*to),
            _ => None,
        })?;
        pending.push((caller, result));
    }
    Some(())
}

/// A mapping callback's result goes into the fresh array, then into its sole reader, join.
fn joined_map(cx: &Cx, index: usize) -> Option<Local> {
    let callback = cx.body.ops.iter().find_map(|op| match op {
        Op::Closure { function, to } if *function == index => Some(*to),
        _ => None,
    })?;
    let mut mapped = None;
    for (at, op) in cx.body.ops.iter().enumerate() {
        let Op::Call { args, to, .. } = op else { continue };
        match method(cx, at as u32) {
            Some((array, "map")) if args.first().is_some_and(|a| !a.spread && a.value == callback) => {
                let origin = cx.definition(array, at as u32)?;
                if cx.reads[callback as usize] != 1
                    || cx.reads[*to as usize] != 1
                    || !matches!(interp::resolve(cx, origin), Target::Platform(row) if row.tag == TyTag::Array)
                {
                    return None;
                }
                mapped = Some(*to);
            }
            Some((array, "join")) if Some(array) == mapped => return Some(*to),
            _ => {}
        }
    }
    None
}
