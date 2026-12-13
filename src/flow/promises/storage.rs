//! A map stores a function, so the return contract belongs to the readers of
//! that particular map. Follow the allocation through captures and publication.
use super::{Consumption, ResultUse, use_of_result};
use crate::flow::interp::Cx;
use crate::flow::protocol::{callee_name, def_op, index, method, root, target};
use crate::model::{CalleeRef, FunctionId, Key, Local, Op, Slot, Term};
use crate::program::places::{Body, Place, Root};
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Map,
    Callback,
}

type Use = (FunctionId, Local, Value);

fn allocation(cx: &Cx, receiver: Local) -> Option<Use> {
    let mut id = cx.id;
    let mut local = receiver;
    loop {
        let f = Cx::new(cx.program, cx.summaries, id)?;
        match def_op(&f, local)? {
            Op::LoadOuter { slot: Slot::Captured { function, local: outer }, .. } if *function < index(&f) => {
                id = cx.program.functions_of(cx.file).start + function;
                local = *outer;
            }
            Op::Call { callee: CalleeRef::Global(name), new: true, to, .. } if matches!(f.atom(*name), "Map" | "WeakMap") => {
                return Some((id, *to, Value::Map));
            }
            _ => return None,
        }
    }
}

fn binding(cx: &Cx, key: Local) -> Option<Place> {
    let Op::LoadOuter { slot, .. } = def_op(cx, key)? else { return None };
    Place::binding(cx.program, cx.file, slot, None)
}

/// Match computed properties by the binding of the key, including renamed imports.
fn readers(cx: &Cx, key: Local, pending: &mut Vec<Use>) -> bool {
    let Some(place @ Place(Root::Module(_), _)) = binding(cx, key) else { return false };
    let before = pending.len();
    for id in 0..cx.program.calls.functions.len() {
        let Some(body) = Body::Function(id).flow(cx.program) else { continue };
        for &(block, _) in &body.order {
            for (_, op) in body.block_ops(block) {
                if let Op::Load { to, key: Key::Dynamic(k), .. } = op
                    && let Some(reader) = Cx::new(cx.program, cx.summaries, id)
                    && binding(&reader, *k).as_ref() == Some(&place)
                {
                    pending.push((id, *to, Value::Map));
                }
            }
        }
    }
    pending.len() != before
}

fn returned(cx: &Cx, kind: Value, pending: &mut Vec<Use>) -> bool {
    let before = pending.len();
    for &(id, site) in &cx.program.demand.callers[cx.id] {
        let Some(body) = Body::Function(id).flow(cx.program) else { return false };
        for op in &body.ops {
            if let Op::Call { to, callee: CalleeRef::Site(s), .. } = op
                && *s as usize == site
            {
                pending.push((id, *to, kind));
            }
        }
    }
    pending.len() != before
}

pub(super) fn consumption(cx: &Cx, at: u32, receiver: Local) -> Option<Consumption> {
    let origin = allocation(cx, receiver)?;
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return None };
    let key = root(cx, args.first()?.value);
    let mut pending = vec![origin];
    let mut seen = BTreeSet::new();
    let mut observed = false;
    let mut open = false;
    while let Some((id, local, kind)) = pending.pop() {
        let Some(f) = Cx::new(cx.program, cx.summaries, id).filter(|f| !f.body.opaque) else {
            open = true;
            continue;
        };
        let local = root(&f, local);
        if !seen.insert((id, local, kind)) {
            continue;
        }
        let same = |v| root(&f, v) == local;
        for &(block, _) in &f.body.order {
            for (i, op) in f.body.block_ops(block) {
                match op {
                    Op::Copy { from, to } | Op::Assert { from, to, .. } if same(*from) => open |= !same(*to),
                    Op::Call { this: Some(v), to, args, .. } if kind == Value::Map && same(*v) => {
                        match callee_name(&f, i) {
                            Some("get") => {
                                // Distinct allocations in the same invocation cannot be the same key.
                                if id == cx.id
                                    && let Some(arg) = args.first()
                                    && root(&f, arg.value) != key
                                    && matches!(def_op(&f, key), Some(Op::Alloc { .. }))
                                    && matches!(def_op(&f, arg.value), Some(Op::Alloc { .. }))
                                {
                                    continue;
                                }
                                pending.push((id, *to, Value::Callback));
                            }
                            Some("set") if f.reads[*to as usize] != 0 => pending.push((id, *to, Value::Map)),
                            Some("set" | "has" | "delete" | "clear") => {}
                            _ => open = true,
                        }
                    }
                    Op::Call { callee: CalleeRef::Value(v), .. } if kind == Value::Callback && same(*v) => match use_of_result(&f, i) {
                        ResultUse::Observed => observed = true,
                        ResultUse::Dropped(drop) => return Some(Consumption::Dropped(drop)),
                        ResultUse::Returned | ResultUse::Open => open = true,
                    },
                    Op::Call { args, this, .. } => {
                        open |= this.is_some_and(same);
                        for (p, _) in args.iter().enumerate().filter(|(_, a)| same(a.value)) {
                            if args[..=p].iter().any(|a| a.spread) {
                                open = true;
                            } else if let Some(to) = target(&f, i)
                                && let Some(callee) = Cx::new(cx.program, cx.summaries, to)
                                && let Some(param) = super::Binding::Argument(to, p as Local).local(&callee)
                            {
                                pending.push((to, param, kind));
                            } else if !(kind == Value::Callback
                                && p == 1
                                && method(&f, i).is_some_and(|(v, n)| n == "set" && allocation(&f, v) == Some(origin)))
                            {
                                open = true;
                            }
                        }
                    }
                    Op::Store { key: Key::Dynamic(k), from, .. } if same(*from) && kind == Value::Map => {
                        open |= !readers(&f, *k, &mut pending);
                    }
                    _ if op.uses().into_iter().any(same) => open = true,
                    _ => {}
                }
            }
            match f.body.blocks[block as usize].term {
                Term::Return(Some(v)) if same(v) => open |= !returned(&f, kind, &mut pending),
                Term::Throw(v) if same(v) => open = true,
                _ => {}
            }
        }
        if f.body.locals.iter().enumerate().any(|(i, l)| l.captured && same(i as Local)) {
            let owner = index(&f);
            for nested in
                cx.program.functions_of(f.file).skip(owner + 1).take_while(|&n| f.function.span.contains(cx.program.function(n).span))
            {
                let Some(body) = Body::Function(nested).flow(cx.program) else { continue };
                for op in &body.ops {
                    match op {
                        Op::LoadOuter { to, slot: Slot::Captured { function, local } } if *function == owner && same(*local) => {
                            pending.push((nested, *to, kind));
                        }
                        Op::StoreOuter { slot: Slot::Captured { function, local }, .. } if *function == owner && same(*local) => {
                            open = true
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    Some(if observed && !open { Consumption::Observed } else { Consumption::Open })
}
