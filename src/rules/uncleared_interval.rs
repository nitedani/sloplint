//! `uncleared-interval` through a wrapper: `unrefTimer(setInterval(…))` as a statement, where the
//! wrapper's summary returns the handle it was given and writes nothing outside, so the handle is still lost.

use crate::finding::Finding;
use crate::flow::interp::Cx;
use crate::front::local::uncleared_interval::RULE;
use crate::model::{CalleeRef, Effects, FileKind, Op, Origin, Program};

pub fn wrapped(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let Some(cx) = Cx::new(program, &program.summaries, id).filter(|cx| cx.facts.kind == FileKind::Source && !cx.body.opaque) else {
            continue;
        };
        for op in &cx.body.ops {
            let Op::Call { to, callee: CalleeRef::Site(site), .. } = op else { continue };
            let resolved = program.calls.targets[id].get(*site as usize).copied().flatten();
            if resolved.is_some() || cx.function.calls[*site as usize].name != "setInterval" {
                continue;
            }
            // Follow the handle through each wrapper that hands it back; a bare statement is the local check's.
            let (mut handle, mut wrapper) = (*to, None);
            while cx.reads[handle as usize] == 1 {
                let Some((at, next)) = handed_back(&cx, handle) else { break };
                (handle, wrapper) = (next, Some(at));
            }
            if let Some(at) = wrapper.filter(|_| cx.reads[handle as usize] == 0) {
                let function = cx.function;
                let span = cx.body.spans[at];
                let message = "this interval can never be cleared: the call around it hands the handle back and it is dropped".to_string();
                out.push(Finding::new(&RULE, &cx.facts.path, span, &function.anchor, &message, message.clone()));
            }
        }
    }
}

/// The call that takes `handle` and returns it, and the local it returns it in.
fn handed_back(cx: &Cx, handle: u32) -> Option<(usize, u32)> {
    let (at, op) = cx.body.ops.iter().enumerate().find(|(_, op)| op.uses().contains(&handle))?;
    let Op::Call { to, callee: CalleeRef::Site(site), args, .. } = op else { return None };
    let index = args.iter().position(|a| a.value == handle && !a.spread)?;
    let target = cx.program.calls.targets[cx.id].get(*site as usize).copied().flatten()?;
    let summary = cx.program.summaries.get(target)?;
    // A wrapper that writes state outside it may keep the handle there.
    let kept = summary.param(index).is_some_and(|p| p.escapes.stored || p.escapes.captured)
        || summary.effects.any(Effects::WRITES_OUTER.with(Effects::WRITES_SLOT));
    (summary.ret.origin == Origin::Param(index as u8) && !kept).then_some((at, *to))
}
