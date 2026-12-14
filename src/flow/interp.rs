//! The abstract interpreter every flow engine shares: a worklist over a `FlowBody`'s weak topological
//! order with joins, widening at loop heads, narrowing on both edges of a branch, an unwind edge from
//! each op that may throw, call targets resolved to summaries or the platform table, and one transfer
//! for a callee nothing knows (`apply_unknown`). A domain is one type implementing `Domain`; adding one
//! touches no line of this file.

use super::platform::{self, Row};
use crate::model::{
    BlockId, Callee, CalleeRef, Effects, FileFacts, FileId, FlowBody, Function, FunctionId, Local, Op, Program, Slot, Summary, Term, Test,
    Trust,
};
use std::collections::BTreeSet;
use std::fmt::Debug;

/// One function, as the interpreter reads it.
pub struct Cx<'p> {
    pub program: &'p Program,
    /// The summaries known so far: final ones when reporting, the fixed point's while it runs.
    pub summaries: &'p [Summary],
    pub id: FunctionId,
    pub file: FileId,
    pub facts: &'p FileFacts,
    pub function: &'p Function,
    pub body: &'p FlowBody,
    /// Per local, the op that defines it when exactly one op does.
    pub defs: Vec<Option<u32>>,
    /// Per local, how many ops and terminators read it.
    pub reads: Vec<u32>,
}

impl<'p> Cx<'p> {
    /// The context of function `id`, or `None` when its body was not lowered.
    pub fn new(program: &'p Program, summaries: &'p [Summary], id: FunctionId) -> Option<Self> {
        let &(file, index) = program.calls.functions.get(id)?;
        let facts = program.files.get(file)?;
        let body = facts.flows.get(index)?.as_ref()?;
        let mut defs: Vec<Option<u32>> = vec![None; body.locals.len()];
        let mut defined = vec![0u32; body.locals.len()];
        let mut reads = vec![0u32; body.locals.len()];
        for (at, op) in body.ops.iter().enumerate() {
            if let Some(to) = op.defines() {
                defined[to as usize] += 1;
                defs[to as usize] = Some(at as u32);
            }
            for used in op.uses() {
                reads[used as usize] += 1;
            }
        }
        for block in &body.blocks {
            match block.term {
                Term::Branch { on, ref test, .. } => {
                    reads[on as usize] += 1;
                    if let Test::Eq { other, .. } | Test::InstanceOf(other) | Test::In { key: other } | Test::Compare(_, other) = *test {
                        reads[other as usize] += 1;
                    }
                }
                Term::Return(Some(value)) | Term::Throw(value) => reads[value as usize] += 1,
                _ => {}
            }
        }
        for (def, count) in defs.iter_mut().zip(&defined) {
            if *count != 1 {
                *def = None;
            }
        }
        Some(Cx { program, summaries, id, file, facts, function: &facts.functions[index], body, defs, reads })
    }

    /// Recover a definition at a particular use, even after an earlier assignment.
    pub fn definition(&self, mut local: Local, mut at: u32) -> Option<u32> {
        use super::query::{self, Def, Order};
        let mut seen = BTreeSet::new();
        while seen.insert((local, at)) {
            let def = if self.body.locals[local as usize].name.is_none() {
                self.defs[local as usize]?
            } else {
                let span = self.body.spans[at as usize];
                let writes = query::reaching_writes(self.body, local, span);
                let [Def::Op(def)] = writes.as_slice() else { return None };
                if query::order(self.body, self.body.spans[*def as usize], span) != Order::Always {
                    return None;
                }
                *def
            };
            match self.body.ops[def as usize] {
                Op::Copy { from, .. } | Op::Assert { from, .. } => {
                    local = from;
                    at = def;
                }
                _ => return Some(def),
            }
        }
        None
    }

    pub fn atom(&self, atom: u32) -> &'p str {
        &self.facts.atoms[atom as usize]
    }
}

/// What a call reaches.
pub enum Target<'p> {
    /// A function of the program whose summary is exact.
    Function { id: FunctionId, summary: &'p Summary },
    /// A built-in of the platform table.
    Platform(&'static Row),
    /// Nothing known: the call is `apply_unknown`.
    Unknown,
}

/// Resolves the call at `ops[at]`: through the call graph, a closure created in the same body, the
/// platform table by the receiver's tag, the global or the import it names, or a library's summary.
pub fn resolve<'p>(cx: &Cx<'p>, at: u32) -> Target<'p> {
    let Op::Call { callee, this, new, .. } = &cx.body.ops[at as usize] else { return Target::Unknown };
    let function = |id: FunctionId| match cx.summaries.get(id) {
        Some(summary) if summary.trust == Trust::Exact => Target::Function { id, summary },
        _ => Target::Unknown,
    };
    let global_of = |local: Local| match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::LoadOuter { slot: Slot::Global(name), .. }) => Some(cx.atom(*name)),
        _ => None,
    };
    let imported =
        |import: usize, name: &str| platform::import(&cx.program.resolutions[cx.file][import], &cx.facts.imports[import].specifier, name);
    // `fs.readFileSync()` on `import fs from 'node:fs'` or `import * as fs from 'node:fs'`.
    let module_of = |local: Local| match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::LoadOuter { slot: Slot::Import { import, name }, .. }) if matches!(cx.atom(*name), "*" | "default") => Some(*import),
        _ => None,
    };
    let method = |name: &str| {
        let receiver = (*this)?;
        if let Some(import) = module_of(receiver) {
            return imported(import, name);
        }
        match global_of(receiver) {
            Some(owner) => platform::namespace(owner, name),
            None => platform::method(cx.body.locals[receiver as usize].tag, name),
        }
    };
    let found = match callee {
        CalleeRef::Site(site) => {
            if let Some(id) = cx.program.calls.targets[cx.id].get(*site as usize).copied().flatten() {
                return function(id);
            }
            let call = &cx.function.calls[*site as usize];
            if let Callee::Import { import, name } = &call.callee
                && let Some(row) = imported(*import, name)
            {
                return Target::Platform(row);
            }
            if let Some((index, summary)) = cx.program.installed.library.callee(cx.file, &call.callee) {
                // Library functions are numbered after the program's.
                let id = cx.program.calls.functions.len() + index;
                return if summary.trust == Trust::Exact { Target::Function { id, summary } } else { Target::Unknown };
            }
            match this {
                Some(_) => method(&call.name),
                None if call.callee == Callee::Unknown => platform::function(&call.name),
                None => None,
            }
        }
        CalleeRef::Member { key } => method(cx.atom(*key)),
        CalleeRef::Global(name) if *new => platform::constructor(cx.atom(*name)),
        CalleeRef::Global(name) => platform::function(cx.atom(*name)),
        CalleeRef::Value(value) => match cx.definition(*value, at).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Closure { function: index, .. }) => {
                let first = cx.program.calls.functions.partition_point(|(f, _)| *f < cx.file);
                return function(first + index);
            }
            Some(Op::LoadOuter { slot: Slot::Global(name), .. }) if *new => platform::constructor(cx.atom(*name)),
            Some(Op::LoadOuter { slot: Slot::Global(name), .. }) => platform::function(cx.atom(*name)),
            _ => None,
        },
    };
    found.map_or(Target::Unknown, Target::Platform)
}

/// The facts at one program point: one value per local and what the domain keeps besides.
#[derive(Debug)]
pub struct State<D: Domain + ?Sized> {
    pub locals: Vec<D::Value>,
    pub extra: D::Extra,
}

impl<D: Domain + ?Sized> Clone for State<D> {
    fn clone(&self) -> Self {
        State { locals: self.locals.clone(), extra: self.extra.clone() }
    }
}

impl<D: Domain + ?Sized> PartialEq for State<D> {
    fn eq(&self, other: &Self) -> bool {
        self.locals == other.locals && self.extra == other.extra
    }
}

/// How control leaves the function.
#[derive(Clone, Copy, Debug)]
pub enum Exit {
    Return {
        value: Option<Local>,
        block: BlockId,
    },
    /// A throw no handler of the function catches: from a `throw` (`at` is `None`) or from the op at `at`.
    Throw {
        value: Option<Local>,
        at: Option<u32>,
    },
}

/// One abstract domain: what it tracks per local and besides, and how each op changes it.
pub trait Domain {
    type Value: Clone + PartialEq + Debug;
    type Extra: Clone + PartialEq + Debug + Default;

    /// The value of `local` when the function starts.
    fn entry(&self, cx: &Cx, local: Local) -> Self::Value;
    /// What an unknown callee's result resolves to: a value from which no rule reports (I2).
    fn silent(&self) -> Self::Value;
    fn join(&self, a: &Self::Value, b: &Self::Value) -> Self::Value;
    /// At a loop head visited more than `WIDEN_AFTER` times: a value that stops ascending.
    fn widen(&self, old: &Self::Value, new: &Self::Value) -> Self::Value {
        self.join(old, new)
    }
    /// Sparse values and heap facts must use the same loop edge as dense locals.
    fn join_extra(&self, into: &mut Self::Extra, other: &Self::Extra, widen: bool);
    /// Every op but a call.
    fn transfer(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut State<Self>);
    /// A call whose target is known; an unknown one goes through `apply_unknown`.
    fn call(&mut self, cx: &Cx, at: u32, op: &Op, target: &Target, state: &mut State<Self>);
    /// `value` was handed to a callee nothing knows: forget what that callee may change about it.
    fn escape(&self, _cx: &Cx, _state: &mut State<Self>, _value: Local) {}
    /// A call or a suspension may have done what `effects` names: drop the facts it invalidates and
    /// keep the rest, so a call that writes no slot keeps every slot fact.
    fn clobber(&self, _cx: &Cx, _state: &mut State<Self>, _effects: Effects) {}
    /// The branch on `on` took the edge where `test` holds (`holds`) or fails.
    fn narrow(&self, _cx: &Cx, _on: Local, _test: &Test, _holds: bool, _state: &mut State<Self>) {}
    fn exit(&mut self, _cx: &Cx, _exit: Exit, _state: &State<Self>) {}
    /// Whether loading through `base` may throw in this state (a nullish base): adds an unwind edge.
    fn load_may_throw(&self, _cx: &Cx, _base: Local, _state: &State<Self>) -> bool {
        false
    }
    /// After the fixed point, once per reachable op with the state before it: where findings are recorded.
    fn report(&mut self, _cx: &Cx, _at: u32, _op: &Op, _state: &State<Self>) {}
}

/// A loop head joins this many times before it widens.
pub const WIDEN_AFTER: u32 = 3;

/// The transfer of a call nothing knows: everything handed to it escapes, it may have done anything a
/// call can do, and its result is the domain's silent value. Every line here can only remove what a
/// domain knows, so an unknown callee never adds a finding (I2).
pub fn apply_unknown<D: Domain + ?Sized>(cx: &Cx, domain: &D, op: &Op, state: &mut State<D>) {
    let Op::Call { to, callee, this, args, .. } = op else { return };
    let value = if let CalleeRef::Value(value) = callee { Some(*value) } else { None };
    for passed in args.iter().map(|a| a.value).chain(*this).chain(value) {
        domain.escape(cx, state, passed);
    }
    domain.clobber(cx, state, Effects::CLOBBERS);
    state.locals[*to as usize] = domain.silent();
}

/// How a run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    /// The body contains a construct the lowering cannot represent.
    pub truncated: bool,
}

/// Runs `domain` over the body to its fixed point, then, when `report` is set, once more over each
/// reachable op with the final states.
pub fn run<D: Domain>(cx: &Cx, domain: &mut D, report: bool) -> Outcome {
    let body = cx.body;
    if body.opaque || body.blocks.is_empty() {
        return Outcome { truncated: body.opaque };
    }
    let mut position = vec![usize::MAX; body.blocks.len()];
    for (i, (block, _)) in body.order.iter().enumerate() {
        position[*block as usize] = i;
    }
    let mut inputs: Vec<Option<State<D>>> = vec![None; body.blocks.len()];
    let mut visits = vec![0u32; body.blocks.len()];
    let entry = State { locals: (0..body.locals.len() as Local).map(|l| domain.entry(cx, l)).collect(), extra: D::Extra::default() };
    inputs[0] = Some(entry);
    let mut work = BTreeSet::from([0usize]);
    #[cfg(feature = "profiling")]
    let mut processed = vec![false; body.blocks.len()];
    while let Some(pos) = work.pop_first() {
        let (block, _) = body.order[pos];
        let Some(mut state) = inputs[block as usize].clone() else { continue };
        #[cfg(feature = "profiling")]
        {
            use crate::program::profile;
            use std::sync::atomic::Ordering::Relaxed;
            profile::BLOCKS.fetch_add(1, Relaxed);
            if std::mem::replace(&mut processed[block as usize], true) {
                profile::REVISITS.fetch_add(1, Relaxed);
            }
        }
        let mut out: Vec<(BlockId, State<D>)> = Vec::new();
        let mut handler_state = None;
        let unwind = body.blocks[block as usize].unwind;
        for (at, op) in body.block_ops(block) {
            if may_throw(cx, domain, at, op, &state) {
                match unwind {
                    Some(_) => match &mut handler_state {
                        None => handler_state = Some(state.clone()),
                        Some(current) => {
                            merge(domain, current, &state, false);
                        }
                    },
                    None => domain.exit(cx, Exit::Throw { value: None, at: Some(at) }, &state),
                }
            }
            step(cx, domain, at, op, &mut state);
        }
        if let Some(edge) = unwind.zip(handler_state) {
            out.push(edge);
        }
        match &body.blocks[block as usize].term {
            Term::Goto(to) => out.push((*to, state)),
            Term::Branch { on, test, then, otherwise } => {
                let mut yes = state.clone();
                domain.narrow(cx, *on, test, true, &mut yes);
                domain.narrow(cx, *on, test, false, &mut state);
                out.push((*then, yes));
                out.push((*otherwise, state));
            }
            Term::Return(value) => domain.exit(cx, Exit::Return { value: *value, block }, &state),
            Term::Throw(value) => match unwind {
                Some(handler) => out.push((handler, state)),
                None => domain.exit(cx, Exit::Throw { value: Some(*value), at: None }, &state),
            },
            Term::Unreachable => {}
        }
        for (to, state) in out {
            let index = to as usize;
            let head = body.order.get(position[index]).is_some_and(|(_, head)| *head);
            let changed = match &mut inputs[index] {
                slot @ None => {
                    *slot = Some(state);
                    true
                }
                Some(current) => {
                    #[cfg(feature = "profiling")]
                    crate::program::profile::JOINS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    // An empty latch has no last instruction. The traversal order
                    // still identifies the edge, including exceptional backedges.
                    let back = head && position[index] <= pos;
                    if back {
                        visits[index] = visits[index].saturating_add(1);
                        #[cfg(feature = "profiling")]
                        if visits[index] >= 128 && visits[index].is_power_of_two() {
                            eprintln!(
                                "{}",
                                serde_json::json!({"stage":"loop","file":cx.facts.path.as_str(),
                                "function_at":cx.function.span.start,"block":index,"iterations":visits[index],
                                "domain":std::any::type_name::<D>()})
                            );
                        }
                    }
                    let widen = back && visits[index] > WIDEN_AFTER;
                    merge(domain, current, &state, widen)
                }
            };
            if changed && position[index] != usize::MAX {
                work.insert(position[index]);
            }
        }
    }
    if report {
        for (block, _) in &body.order {
            let Some(mut state) = inputs[*block as usize].clone() else { continue };
            for (at, op) in body.block_ops(*block) {
                domain.report(cx, at, op, &state);
                step(cx, domain, at, op, &mut state);
            }
        }
    }
    Outcome { truncated: false }
}

/// Joins `new` into `current`, widening at a loop head; whether anything changed.
fn merge<D: Domain>(domain: &D, current: &mut State<D>, new: &State<D>, widen: bool) -> bool {
    let mut changed = false;
    for (a, b) in current.locals.iter_mut().zip(&new.locals) {
        let joined = if widen { domain.widen(a, &domain.join(a, b)) } else { domain.join(a, b) };
        if joined != *a {
            *a = joined;
            changed = true;
        }
    }
    let before = current.extra.clone();
    domain.join_extra(&mut current.extra, &new.extra, widen);
    changed || current.extra != before
}

fn may_throw<D: Domain>(cx: &Cx, domain: &D, at: u32, op: &Op, state: &State<D>) -> bool {
    match op {
        Op::Call { .. } => match resolve(cx, at) {
            Target::Function { summary, .. } => summary.throws.may(),
            Target::Platform(row) => row.throws,
            Target::Unknown => true,
        },
        // A promise may reject; a generator may be resumed with a throw.
        Op::Await { .. } | Op::Yield { .. } => true,
        Op::Load { base, .. } => domain.load_may_throw(cx, *base, state),
        _ => false,
    }
}

/// One op: calls resolved and clobbered by what their target may do, suspensions clobbering what
/// other code may change meanwhile.
fn step<D: Domain>(cx: &Cx, domain: &mut D, at: u32, op: &Op, state: &mut State<D>) {
    match op {
        Op::Call { .. } => match resolve(cx, at) {
            Target::Unknown => apply_unknown(cx, domain, op, state),
            target => {
                let effects = match &target {
                    Target::Function { summary, .. } => summary.effects,
                    Target::Platform(row) => row.effects,
                    Target::Unknown => unreachable!("handled above"),
                };
                domain.call(cx, at, op, &target, state);
                domain.clobber(cx, state, effects.only(Effects::CLOBBERS));
            }
        },
        Op::Await { .. } | Op::Yield { .. } => {
            domain.clobber(cx, state, Effects::EPOCH_AWAIT);
            domain.transfer(cx, at, op, state);
        }
        op => domain.transfer(cx, at, op, state),
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    pub fn program(text: &str) -> Program {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    /// Reports each store of a tainted value. Parameter 1 starts tainted; nothing else does.
    struct Probe {
        findings: usize,
    }

    impl Domain for Probe {
        type Value = bool;
        type Extra = ();

        fn entry(&self, _: &Cx, local: Local) -> bool {
            local == 1
        }
        fn silent(&self) -> bool {
            false
        }
        fn join(&self, a: &bool, b: &bool) -> bool {
            *a || *b
        }
        fn join_extra(&self, _: &mut (), _: &(), _: bool) {}
        fn transfer(&mut self, _: &Cx, _: u32, op: &Op, state: &mut State<Self>) {
            match *op {
                Op::Copy { to, from } | Op::Assert { to, from, .. } => state.locals[to as usize] = state.locals[from as usize],
                ref op => {
                    if let Some(to) = op.defines() {
                        state.locals[to as usize] = false;
                    }
                }
            }
        }
        fn call(&mut self, _: &Cx, _: u32, op: &Op, _: &Target, state: &mut State<Self>) {
            if let Some(to) = op.defines() {
                state.locals[to as usize] = false;
            }
        }
        fn report(&mut self, _: &Cx, _: u32, op: &Op, state: &State<Self>) {
            if let Op::Store { from, .. } = op
                && state.locals[*from as usize]
            {
                self.findings += 1;
            }
        }
    }

    fn probe(text: &str) -> usize {
        let program = program(text);
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some("f")).unwrap();
        let cx = Cx::new(&program, &program.summaries, id).unwrap();
        let mut probe = Probe { findings: 0 };
        run(&cx, &mut probe, true);
        probe.findings
    }

    #[test]
    fn unknown_adds_no_finding() {
        // The probe reports the tainted parameter stored directly; an unknown call's result is silent.
        assert_eq!(probe("export function f(o: any, t: string) {\n  o.direct = t\n}\n"), 1);
        assert_eq!(probe("import { g } from 'lib'\nexport function f(o: any, t: string) {\n  const v = g(t)\n  o.x = v\n}\n"), 0);
    }

    #[test]
    fn a_loop_keeps_propagating_until_the_last_alias_is_reached() {
        let mut source = String::from("export function f(o: any, t: string, go: boolean) {");
        for i in 0..180 {
            source.push_str(&format!("let a{i} = '';\n"));
        }
        source.push_str("while (go) {");
        for i in (1..180).rev() {
            source.push_str(&format!("a{i} = a{};\n", i - 1));
        }
        source.push_str("a0 = t; } o.last = a179 }");
        assert_eq!(probe(&source), 1);
    }
}

#[cfg(test)]
mod loop_tests {
    #[test]
    fn loop_counters_in_sparse_locals_and_fields_reach_the_later_operation() {
        for advance in ["if (choose()) i++; else i += 2", "if (choose()) item.n++; else item.n += 2"] {
            let code = format!(
                "export function step() {{ let i = 0; const item = {{n: 0}}; while (tick()) {{ {advance} }} const user = null; return [i,item.n,user.name] }}"
            );
            let p = super::tests::program(&code);
            let start = code.find("user.name").unwrap() as u32;
            assert!(
                p.flow.findings.iter().any(|f| f.kind == crate::model::FlowKind::NullDerefOnFeasiblePath && f.span.start == start),
                "{advance}"
            );
        }
    }
}
