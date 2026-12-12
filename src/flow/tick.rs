//! Engine 3, ticks: a caller's value put in module state that outlives the tick it was put there in.
//! On a server, the code that runs in a later tick may serve another request; in a browser one
//! page has one user, so only modules a server can load are checked.

use super::interp::Cx;
use super::protocol::{Walk, closure_id, def_op, finding, from_param, functions, global, method, name, quoted, step, walk};
use super::settle::{LATER_GLOBALS, LATER_METHODS};
use crate::model::{FileId, FlowFinding, FlowKind, ImportKind, Key, Op, Program, Resolution, Slot};
use crate::workspace::cli_path;
use std::collections::BTreeMap;

/// Module state: a module binding, or a field of the object one holds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    binding: String,
    field: Option<String>,
}

impl Place {
    fn show(&self) -> String {
        match &self.field {
            Some(field) => format!("`{}.{field}`", self.binding),
            None => format!("`{}`", self.binding),
        }
    }
}

/// The module state an op writes, with the value it writes.
fn written(cx: &Cx, op: &Op) -> Option<(Place, u32)> {
    match op {
        Op::StoreOuter { slot: Slot::Module(m), from } => Some((Place { binding: cx.atom(*m).to_string(), field: None }, *from)),
        Op::Store { base, key: Key::Static(k), from } => match def_op(cx, *base) {
            Some(Op::LoadOuter { slot: Slot::Module(m), .. }) => {
                Some((Place { binding: cx.atom(*m).to_string(), field: Some(cx.atom(*k).to_string()) }, *from))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Whether the op reads `place`.
fn reads(cx: &Cx, op: &Op, place: &Place) -> bool {
    match (op, &place.field) {
        (Op::LoadOuter { slot: Slot::Module(m), .. }, None) => cx.atom(*m) == place.binding,
        (Op::Load { base, key: Key::Static(k), .. }, Some(field)) => {
            cx.atom(*k) == field
                && matches!(def_op(cx, *base), Some(Op::LoadOuter { slot: Slot::Module(m), .. }) if cx.atom(*m) == place.binding)
        }
        _ => false,
    }
}

/// Per file, whether a server can load it: it imports a Node built-in, or a file that can is
/// importing it.
fn server_side(program: &Program) -> Vec<bool> {
    let seeds: Vec<FileId> = (0..program.files.len())
        .filter(|f| {
            program.files[*f]
                .imports
                .iter()
                .zip(&program.resolutions[*f])
                .any(|(i, r)| !i.type_only && i.kind != ImportKind::Mock && *r == Resolution::Builtin)
        })
        .collect();
    reachable(program, seeds)
}

/// Per file, whether an entry other than a command line or a script loads it: a script's work is
/// its process's own, a served module's runs among other requests.
pub(super) fn served(program: &Program) -> Vec<bool> {
    let script = |f: &FileId| {
        let path = &program.files[*f].path;
        cli_path(path) || path.as_str().split('/').rev().skip(1).any(|dir| dir == "scripts")
    };
    reachable(program, program.roots.iter().copied().filter(|f| !script(f)).collect())
}

/// The files `seeds` reach through value imports, the seeds included.
fn reachable(program: &Program, seeds: Vec<FileId>) -> Vec<bool> {
    let mut seen = vec![false; program.files.len()];
    let mut stack = seeds;
    while let Some(file) = stack.pop() {
        if std::mem::replace(&mut seen[file], true) {
            continue;
        }
        for (import, resolution) in program.files[file].imports.iter().zip(&program.resolutions[file]) {
            if let (false, Resolution::File(path)) = (import.type_only, resolution)
                && let Some(next) = program.file(path)
            {
                stack.push(next);
            }
        }
    }
    seen
}

/// How a restore of the state reaches it: later in the function, or in a callback a later tick runs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Restore {
    /// After an `await`: the op of the `await`, and of the restore.
    AfterAwait(u32, u32),
    /// In a callback a later tick runs: the op that schedules it.
    Later(u32),
}

const DIRTY: u8 = 1;

/// Per written place, whether a path holds the caller's value, and the first `await` it held across.
struct Ambient {
    places: Vec<Place>,
    writes: Vec<Vec<u32>>,
    found: BTreeMap<usize, Restore>,
    later: Vec<Option<u32>>,
}

impl Walk for Ambient {
    type State = Vec<(u8, Option<u32>)>;

    fn entry(&self, _cx: &Cx) -> Self::State {
        vec![(0, None); self.places.len()]
    }

    fn join(&self, into: &mut Self::State, other: &Self::State) {
        for (a, b) in into.iter_mut().zip(other) {
            a.0 |= b.0;
            a.1 = match (a.1, b.1) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, y) => x.or(y),
            };
        }
    }

    fn op(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut Self::State) {
        if matches!(op, Op::Await { .. } | Op::Yield { .. }) {
            for held in state.iter_mut().filter(|(bits, _)| bits & DIRTY != 0) {
                held.1 = Some(held.1.map_or(at, |a| a.min(at)));
            }
            return;
        }
        let Some((place, _)) = written(cx, op) else { return };
        let Some(p) = self.places.iter().position(|q| *q == place) else { return };
        if self.writes[p].contains(&at) {
            state[p] = (DIRTY, None);
        } else {
            if let Some(suspended) = state[p].1.filter(|_| state[p].0 & DIRTY != 0) {
                self.found.entry(p).or_insert(Restore::AfterAwait(suspended, at));
            }
            state[p] = (0, None);
        }
    }

    fn leave(&mut self, _cx: &Cx, _leave: super::protocol::Leave, state: &Self::State) {
        for (p, (bits, _)) in state.iter().enumerate() {
            if bits & DIRTY != 0
                && let Some(scheduled) = self.later[p]
            {
                self.found.entry(p).or_insert(Restore::Later(scheduled));
            }
        }
    }
}

/// A callback the call at `at` runs in a later tick, which writes `place`.
fn restores_later(cx: &Cx, at: u32, place: &Place) -> bool {
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return false };
    let later =
        method(cx, at).is_some_and(|(_, m)| LATER_METHODS.contains(&m)) || global(cx, at).is_some_and(|g| LATER_GLOBALS.contains(&g));
    later
        && args.iter().filter_map(|a| closure_id(cx, a.value)).any(|id| {
            Cx::new(cx.program, &cx.program.summaries, id)
                .is_some_and(|inner| inner.body.ops.iter().any(|op| written(&inner, op).is_some_and(|(p, _)| p == *place)))
        })
}

pub fn ambient_states(program: &Program) -> Vec<FlowFinding> {
    let server = server_side(program);
    let mut out = Vec::new();
    for cx in functions(program).filter(|cx| server[cx.file]) {
        let mut places: Vec<Place> = Vec::new();
        let mut writes: Vec<Vec<u32>> = Vec::new();
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Some((place, value)) = written(&cx, op) else { continue };
            if !from_param(&cx, value) {
                continue;
            }
            match places.iter().position(|p| *p == place) {
                Some(p) => writes[p].push(at as u32),
                None => {
                    places.push(place);
                    writes.push(vec![at as u32]);
                }
            }
        }
        if places.is_empty() {
            continue;
        }
        let later = places.iter().map(|p| (0..cx.body.ops.len() as u32).find(|at| restores_later(&cx, *at, p))).collect();
        let mut check = Ambient { places, writes, found: BTreeMap::new(), later };
        if !walk(&cx, &mut check) {
            continue;
        }
        for (p, restore) in &check.found {
            let place = &check.places[*p];
            // Another function reads the state, so what it holds between the two ticks is seen.
            let reader = functions(program).filter(|r| r.file == cx.file && r.id != cx.id).find_map(|r| {
                let at = r.body.ops.iter().position(|op| reads(&r, op, place))?;
                let restoring = r.body.ops.iter().any(|op| written(&r, op).is_some_and(|(q, _)| q == *place));
                (!restoring).then(|| step(&r, r.body.spans[at], "another function reads it in between"))
            });
            let Some(reader) = reader else { continue };
            let write = check.writes[*p][0];
            let shown = place.show();
            let Some((_, value)) = written(&cx, &cx.body.ops[write as usize]) else { continue };
            let held = quoted(name(&cx, value), "the caller's value");
            let mut steps = vec![step(&cx, cx.body.spans[write as usize], format!("stores {held} in {shown}"))];
            let when = match restore {
                Restore::AfterAwait(suspended, restored) => {
                    steps.push(step(&cx, cx.body.spans[*suspended as usize], "suspends while it is set"));
                    steps.push(step(&cx, cx.body.spans[*restored as usize], "restores it only after the `await`"));
                    "after an `await`"
                }
                Restore::Later(scheduled) => {
                    steps.push(step(&cx, cx.body.spans[*scheduled as usize], "restores it only in a callback of a later tick"));
                    "in a later tick"
                }
            };
            steps.push(reader);
            let message = format!("{shown} holds {held} until it is restored {when}: another request that runs in between reads it");
            // At the misplaced restore: the `.then` that defers it, or the store the `await` keeps alive.
            let at = match restore {
                Restore::Later(scheduled) => *scheduled,
                Restore::AfterAwait(..) => write,
            };
            out.push(finding(&cx, FlowKind::AmbientStateAcrossAwait, cx.body.spans[at as usize], message, steps));
        }
    }
    out
}
