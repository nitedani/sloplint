//! Cancellation Deadlock / Closed-Wait-Cycle Prover (`--study wake`).
//!
//! Track pending pulls and the effects of each disconnect handler over the shared flow graph.

use crate::finding::Span;
use crate::flow::{interp::Cx, promises};
use crate::model::{BinOp, BlockId, CalleeRef, Const, FileKind, FlowBody, FunctionId, Key, Local, Op, Program, Slot, Term, Test, UnOp};
use crate::program::places::{Body, Place};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const QUIET_INPUT_ASSUMPTION: &str = "quiet-input assumption: no further producer data event arrives after client disconnect";

#[derive(Clone, Copy, PartialEq, Eq)]
enum PullKind {
    PromiseRace,
    DirectNext,
    ForAwait,
    Deferred,
}

impl PullKind {
    fn label(self) -> &'static str {
        match self {
            Self::PromiseRace => "Promise.race pull loop",
            Self::DirectNext => "direct pull loop",
            Self::ForAwait => "for-await pull loop",
            Self::Deferred => "deferred iterator waiter",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProducerKind {
    AsyncGeneratorFifo,
    Interruptible,
    Deferred,
    Opaque,
}

struct Trigger {
    kind: String,
    handler_name: String,
    queued: bool,
    wakes: bool,
    wakes_drain_only: bool,
    site: StudySite,
}

struct WakeSiteIr {
    file_path: String,
    source_digest: String,
    function_name: String,
    pull_kind: PullKind,
    producer_kind: ProducerKind,
    sites: Vec<StudySite>,
    disconnect_triggers: Vec<Trigger>,
    release: String,
    hold_count: usize,
    wake_modes: usize,
    sink_modes: usize,
    checks_cancelled_before_first_pull: bool,
    independent: bool,
    unknown_reason: Option<String>,
}

type Value = usize;

#[derive(Clone, Copy, Debug)]
enum Kind<'p> {
    Unknown,
    Global(&'p str),
    Text(&'p str),
    Bool(bool),
    Number(f64),
    QueuedReturn,
    Field(Value, &'p str),
    Closure(FunctionId),
    Generator(FunctionId),
    Reader,
    Pull(Value),
    Race(Value),
    Promise,
    Resolver(Value),
    Test(Value),
}

#[derive(Clone, Copy)]
struct Point {
    id: FunctionId,
    span: Span,
}

impl Point {
    fn site(self, program: &Program, label: impl Into<String>) -> StudySite {
        let path = program.function_path(self.id);
        let text = program.snapshot.text(path).expect("lowered source");
        let excerpt = text
            .get(self.span.start as usize..self.span.end as usize)
            .unwrap_or_default()
            .lines()
            .next()
            .unwrap_or_default()
            .trim()
            .chars()
            .take(120)
            .collect();
        StudySite { path: path.to_string(), line: self.span.line, column: self.span.column, label: label.into(), excerpt }
    }
}

#[derive(Clone, Copy)]
struct Listener {
    event: &'static str,
    callback: Value,
    site: Point,
}

#[derive(Clone, Default)]
struct Effects<'p> {
    writes: BTreeSet<Value>,
    wakes: BTreeSet<Value>,
    methods: Vec<(Value, &'p str)>,
    escaped: BTreeSet<Value>,
    timers: bool,
}

#[derive(Clone, Copy)]
struct Wait {
    block: BlockId,
    point: Point,
    value: Value,
    for_await: bool,
}

// Each invocation gets fresh values. Captures and property loads keep the identity of the stored value.
#[derive(Clone)]
struct Trace<'p> {
    program: &'p Program,
    root: FunctionId,
    values: Vec<Kind<'p>>,
    locals: BTreeMap<(FunctionId, Local), Value>,
    outer: BTreeMap<Place, Value>,
    fields: BTreeMap<(Value, &'p str), Value>,
    items: BTreeMap<Value, Vec<Value>>,
    active: BTreeSet<FunctionId>,
    outstanding: Option<Value>,
    listeners: Vec<Listener>,
    exposed: Vec<Listener>,
    sinks: Vec<Value>,
    guards: BTreeSet<Value>,
    deferred: BTreeSet<Value>,
    timed: BTreeSet<Value>,
    effects: Effects<'p>,
}

fn name<'p>(cx: &Cx<'p>, callee: &CalleeRef) -> Option<&'p str> {
    match *callee {
        CalleeRef::Site(site) => Some(&cx.function.calls[site as usize].name),
        CalleeRef::Global(atom) | CalleeRef::Member { key: atom } => Some(cx.atom(atom)),
        CalleeRef::Value(v) => cx.body.locals[v as usize].name.map(|a| cx.atom(a)),
    }
}

fn parent(program: &Program, id: FunctionId) -> Option<FunctionId> {
    Some(program.functions_of(program.calls.functions[id].0).start + program.function(id).parent?)
}

fn functions(program: &Program) -> impl Iterator<Item = FunctionId> + '_ {
    program.calls.functions.iter().enumerate().filter_map(|(id, &(file, index))| {
        let facts = &program.files[file];
        (facts.kind == FileKind::Source
            && facts.parsed
            && facts.flows.get(index)?.as_ref().is_some_and(|b| !b.opaque)
            && !facts.path.as_str().split('/').any(|p| NON_PROD_SEGMENTS.contains(&p)))
        .then_some(id)
    })
}

impl<'p> Trace<'p> {
    fn new(program: &'p Program, root: FunctionId) -> Self {
        Self {
            program,
            root,
            values: vec![],
            locals: BTreeMap::new(),
            outer: BTreeMap::new(),
            fields: BTreeMap::new(),
            items: BTreeMap::new(),
            active: BTreeSet::new(),
            outstanding: None,
            listeners: vec![],
            exposed: vec![],
            sinks: vec![],
            guards: BTreeSet::new(),
            deferred: BTreeSet::new(),
            timed: BTreeSet::new(),
            effects: Effects::default(),
        }
    }

    fn fresh(&mut self, kind: Kind<'p>) -> Value {
        let id = self.values.len();
        self.values.push(kind);
        id
    }

    fn field(&mut self, base: Value, key: &'p str) -> Value {
        if let Some(&v) = self.fields.get(&(base, key)) {
            return v;
        }
        let v = self.fresh(Kind::Field(base, key));
        self.fields.insert((base, key), v);
        v
    }

    fn load(&mut self, cx: &Cx<'p>, slot: &Slot, to: Local) -> Value {
        if let Slot::Global(a) = slot {
            return self.fresh(Kind::Global(cx.atom(*a)));
        }
        if let Slot::Captured { function, local } = slot {
            let id = self.program.functions_of(cx.file).start + function;
            if let Some(&v) = self.locals.get(&(id, *local)) {
                return v;
            }
        }
        if let Some(id) = promises::callback(cx, to) {
            return self.fresh(Kind::Closure(id));
        }
        let Some(place) = Place::binding(self.program, cx.file, slot, None) else { return self.fresh(Kind::Unknown) };
        if let Some(&v) = self.outer.get(&place) {
            return v;
        }
        let v = self.fresh(Kind::Unknown);
        self.outer.insert(place, v);
        v
    }

    fn write(&mut self, old: Option<Value>, value: Value) {
        if let Some(old) = old {
            if matches!((self.values[old], self.values[value]), (Kind::Bool(a), Kind::Bool(b)) if a == b) {
                return;
            }
            self.effects.writes.insert(old);
        }
        if let Kind::Resolver(p) = self.values[value] {
            self.deferred.insert(p);
        }
    }

    fn invoke(&mut self, id: FunctionId, args: &[Value]) -> Option<Value> {
        self.walk(id, args, &mut Vec::new())
    }

    fn walk(&mut self, id: FunctionId, args: &[Value], waits: &mut Vec<(Wait, Self)>) -> Option<Value> {
        if self.active.contains(&id) || id == self.root && !self.active.is_empty() {
            return None;
        }
        let cx = Cx::new(self.program, &self.program.summaries, id).filter(|c| !c.body.opaque)?;
        self.active.insert(id);
        for i in 0..cx.body.locals.len() {
            let v = args.get(i).copied().filter(|_| i < cx.body.params as usize).unwrap_or_else(|| self.fresh(Kind::Unknown));
            self.locals.insert((id, i as Local), v);
        }
        let mut result = None;
        let mut reachable = BTreeSet::from([0]);
        for &(block, _) in &cx.body.order {
            if !reachable.contains(&block) {
                continue;
            }
            for (at, op) in cx.body.block_ops(block) {
                if let Op::Await { of, .. } = *op
                    && id != self.root
                {
                    let v = self.locals[&(id, of)];
                    if matches!(self.values[v], Kind::QueuedReturn) {
                        self.active.remove(&id);
                        return Some(v);
                    }
                    if cx.function.is_async && matches!(self.values[v], Kind::Promise | Kind::Race(_) | Kind::Pull(_)) {
                        result = Some(v);
                    }
                }
                if let Op::Await { of, .. } = *op
                    && id == self.root
                {
                    let iter = cx.defs[of as usize].and_then(|d| match cx.body.ops[d as usize] {
                        Op::Iterate { of, .. } => Some(self.locals[&(id, of)]),
                        _ => None,
                    });
                    let value = match iter {
                        Some(source) => self.fresh(Kind::Pull(source)),
                        None => self.locals[&(id, of)],
                    };
                    let point = Point { id, span: cx.body.spans[at as usize] };
                    self.suspend(Wait { block, point, value, for_await: iter.is_some() }, waits);
                }
                let v = self.transfer(&cx, at, op);
                if let Some(to) = op.defines()
                    && let Some(v) = v
                {
                    self.locals.insert((id, to), v);
                }
            }
            let b = &cx.body.blocks[block as usize];
            if let Term::Branch { on, ref test, then, otherwise } = b.term
                && let Some(taken) = self.branch(id, on, test)
            {
                reachable.insert(if taken { then } else { otherwise });
            } else {
                reachable.extend(cx.body.successors(block));
            }
            match &b.term {
                Term::Return(Some(local)) => {
                    let v = self.locals[&(id, *local)];
                    result = Some(v);
                    if id == self.root && !cx.function.is_generator {
                        self.suspend(Wait { block, point: Point { id, span: b.span }, value: v, for_await: false }, waits);
                    }
                    if id == self.root || self.active.len() == 1 {
                        self.expose(v, Point { id, span: b.span });
                    }
                }
                Term::Branch { on, .. } if id == self.root => {
                    let v = self.locals[&(id, *on)];
                    self.guards.insert(v);
                    if let Kind::Test(x) = self.values[v] {
                        self.guards.insert(x);
                    }
                }
                _ => {}
            }
        }
        self.active.remove(&id);
        result
    }

    fn branch(&self, id: FunctionId, on: Local, test: &Test) -> Option<bool> {
        let kind = |v| self.values[self.locals[&(id, v)]];
        match (kind(on), test) {
            (Kind::Bool(b), Test::Truthy) => Some(b),
            (Kind::Number(n), Test::Truthy) => Some(n != 0.0),
            (Kind::Number(n), Test::Eq { other, .. }) => match kind(*other) {
                Kind::Number(m) => Some(n == m),
                _ => None,
            },
            (Kind::Resolver(_) | Kind::Closure(_), Test::Nullish) => Some(false),
            _ => None,
        }
    }

    // A resolver called by the continuation or its finally block cannot enable that continuation.
    fn suspend(&self, wait: Wait, waits: &mut Vec<(Wait, Self)>) {
        if matches!(self.values[wait.value], Kind::Pull(_) | Kind::Race(_) | Kind::Promise) {
            waits.push((wait, self.clone()));
        }
    }

    fn expose(&mut self, object: Value, site: Point) {
        for (&(base, key), &value) in &self.fields {
            if base == object && matches!(self.values[value], Kind::Closure(_)) && key != "next" {
                self.exposed.push(Listener { event: if key == "return" { "return" } else { "cancel" }, callback: value, site });
            }
        }
    }

    fn transfer(&mut self, cx: &Cx<'p>, at: u32, op: &Op) -> Option<Value> {
        let id = cx.id;
        let point = Point { id, span: cx.body.spans[at as usize] };
        let get = |l| self.locals[&(id, l)];
        let kind = match *op {
            Op::Const { value: Const::String(a), .. } => Kind::Text(cx.atom(a)),
            Op::Const { value: Const::Bool(v), .. } => Kind::Bool(v),
            Op::Const { value: Const::Number(n), .. } => Kind::Number(n),
            Op::Closure { function, .. } => Kind::Closure(self.program.functions_of(cx.file).start + function),
            Op::Copy { from, .. } | Op::Assert { from, .. } => return Some(get(from)),
            Op::LoadOuter { ref slot, to } => return Some(self.load(cx, slot, to)),
            Op::StoreOuter { ref slot, from } => {
                let v = get(from);
                let old = match slot {
                    Slot::Captured { function, local } => {
                        self.locals.insert((self.program.functions_of(cx.file).start + function, *local), v)
                    }
                    _ => self.outer.insert(Place::binding(self.program, cx.file, slot, None)?, v),
                };
                self.write(old, v);
                return None;
            }
            Op::Load { base, key: Key::Static(k), .. } => return Some(self.field(get(base), cx.atom(k))),
            Op::Store { base, key: Key::Static(k), from } => {
                let (base, v) = (get(base), get(from));
                let old = self.fields.insert((base, cx.atom(k)), v);
                self.write(old, v);
                return None;
            }
            Op::Store { base, key: Key::Index(_), from } => {
                self.items.entry(get(base)).or_default().push(get(from));
                return None;
            }
            Op::Spread { to, from, shallow: false } => {
                let values = self.items.get(&get(from)).cloned().unwrap_or_default();
                self.items.entry(get(to)).or_default().extend(values);
                return None;
            }
            Op::Iterate { of, .. } => return self.items.get(&get(of))?.first().copied(),
            Op::Unary { op: UnOp::Not, a, .. } => Kind::Test(get(a)),
            Op::Binary { a, b, op, .. } => match (self.values[get(a)], self.values[get(b)], op) {
                (Kind::Number(x), Kind::Number(y), BinOp::Add) => Kind::Number(x + y),
                (Kind::Number(x), Kind::Number(y), BinOp::Sub) => Kind::Number(x - y),
                _ => Kind::Test(get(a)),
            },
            Op::Call { .. } => return self.call(cx, at, point),
            Op::Await { of, .. } if id != self.root => return Some(get(of)),
            _ => return None,
        };
        Some(self.fresh(kind))
    }

    fn call(&mut self, cx: &Cx<'p>, at: u32, site: Point) -> Option<Value> {
        let Op::Call { callee, this, args, new, .. } = &cx.body.ops[at as usize] else { return None };
        let get = |v| self.locals[&(cx.id, v)];
        let receiver = this.map(get);
        let args: Vec<_> = args.iter().map(|a| get(a.value)).collect();
        let target = match callee {
            CalleeRef::Site(s) => self.program.calls.targets[cx.id][*s as usize],
            _ => None,
        };
        if let Some(id) = target {
            return self.helper(id, &args);
        }
        let method = name(cx, callee);
        let called = match *callee {
            CalleeRef::Value(v) => Some(get(v)),
            CalleeRef::Site(_) if this.is_none() => {
                // A typed captured function is loaded at the callee span even for a static call site.
                (0..at)
                    .rev()
                    .find_map(|i| match cx.body.ops[i as usize] {
                        Op::LoadOuter { to, .. } if cx.body.spans[i as usize].start == site.span.start => Some(get(to)),
                        _ => None,
                    })
                    .or_else(|| {
                        cx.body
                            .locals
                            .iter()
                            .enumerate()
                            .find_map(|(i, l)| (l.name.is_some_and(|a| Some(cx.atom(a)) == method)).then(|| get(i as Local)))
                    })
            }
            _ => receiver.and_then(|r| self.fields.get(&(r, method?)).copied()),
        };
        if let Some(called) = called {
            match self.values[called] {
                Kind::Resolver(p) => {
                    self.effects.wakes.insert(p);
                    return None;
                }
                Kind::Closure(id) => return self.helper(id, &args),
                Kind::Global("setTimeout" | "setInterval") => {
                    self.effects.timers = true;
                    return None;
                }
                _ => {}
            }
        }
        if *new && matches!(callee, CalleeRef::Global(a) if cx.atom(*a) == "Promise") {
            let &executor = args.first()?;
            let Kind::Closure(id) = self.values[executor] else { return None };
            let p = self.fresh(Kind::Promise);
            let r = self.fresh(Kind::Resolver(p));
            let before = std::mem::take(&mut self.effects.timers);
            self.invoke(id, &[r, r]);
            if self.effects.timers {
                self.timed.insert(p);
            }
            self.effects.timers = before;
            return Some(p);
        }
        if let (Some(base), Some(key)) = (receiver, method) {
            if matches!(self.values[base], Kind::Global("Promise")) {
                match key {
                    "race" => return Some(self.fresh(Kind::Race(*args.first()?))),
                    "withResolvers" => {
                        let group = self.fresh(Kind::Unknown);
                        let p = self.fresh(Kind::Promise);
                        let r = self.fresh(Kind::Resolver(p));
                        self.fields.insert((group, "promise"), p);
                        self.fields.insert((group, "resolve"), r);
                        self.fields.insert((group, "reject"), r);
                        self.deferred.insert(p);
                        return Some(group);
                    }
                    _ => {}
                }
            }
            self.effects.methods.push((base, key));
            match (key, args.as_slice()) {
                ("addEventListener" | "on" | "once", [event, callback, ..])
                    if matches!(self.values[*event], Kind::Text("abort" | "aborted" | "close")) =>
                {
                    self.listeners.push(Listener { event: "abort", callback: *callback, site });
                    return None;
                }
                ("return", _) if self.outstanding == Some(base) => return Some(self.fresh(Kind::QueuedReturn)),
                ("next" | "read", _) => return Some(self.fresh(Kind::Pull(base))),
                ("getReader", _) => return Some(self.fresh(Kind::Reader)),
                ("then" | "catch" | "finally", _) => return Some(base),
                ("push" | "unshift", [v, ..]) => {
                    self.items.entry(base).or_default().push(*v);
                    self.write(None, *v);
                    return None;
                }
                ("splice" | "slice", _) => return Some(base),
                ("pop" | "shift", _) => return self.items.get(&base)?.first().copied(),
                ("map" | "forEach", [callback, ..]) => {
                    let element = self.items.get(&base).and_then(|v| v.first()).copied().unwrap_or_else(|| self.fresh(Kind::Unknown));
                    let mapped = self.dispatch(*callback, &[element])?;
                    let array = self.fresh(Kind::Unknown);
                    self.items.insert(array, vec![mapped]);
                    return Some(array);
                }
                _ => {}
            }
        }
        if let [first, second, ..] = args.as_slice()
            && matches!(self.values[*first], Kind::Closure(_))
            && matches!(self.values[*second], Kind::Closure(_))
        {
            self.sinks.push(*first);
            self.exposed.push(Listener { event: "cancel", callback: *first, site });
        }
        if *new
            && matches!(callee, CalleeRef::Global(a) if matches!(cx.atom(*a), "ReadableStream" | "Readable"))
            && let Some(&v) = args.first()
        {
            self.expose(v, site);
        }
        for arg in args {
            if let Kind::Resolver(p) = self.values[arg] {
                self.effects.escaped.insert(p);
            }
        }
        None
    }

    fn helper(&mut self, id: FunctionId, args: &[Value]) -> Option<Value> {
        if self.program.function(id).is_generator && self.program.function(id).is_async {
            return Some(self.fresh(Kind::Generator(id)));
        }
        self.invoke(id, args)
    }

    fn dispatch(&mut self, callback: Value, args: &[Value]) -> Option<Value> {
        match self.values[callback] {
            Kind::Closure(id) => self.helper(id, args),
            Kind::Resolver(p) => {
                self.effects.wakes.insert(p);
                None
            }
            _ => None,
        }
    }
}

fn origin(cx: &Cx, mut local: Local) -> Local {
    let mut seen = BTreeSet::new();
    while seen.insert(local) {
        let Some(at) = cx.defs[local as usize] else { break };
        match cx.body.ops[at as usize] {
            Op::Copy { from, .. } | Op::Assert { from, .. } => local = from,
            _ => break,
        }
    }
    local
}

fn definition<'p>(cx: &Cx<'p>, v: Local) -> Option<&'p Op> {
    Some(&cx.body.ops[cx.defs[origin(cx, v) as usize]? as usize])
}

fn counter(cx: &Cx, change: BinOp) -> Option<Place> {
    cx.body.ops.iter().find_map(|op| {
        let Op::StoreOuter { slot, from } = op else { return None };
        let Op::Binary { a, op, b, .. } = definition(cx, *from)? else { return None };
        if *op != change
            || !matches!(definition(cx, *b), Some(Op::Const { value: Const::Number(1.0), .. }))
            || !matches!(definition(cx, *a), Some(Op::LoadOuter { slot: read, .. }) if read == slot)
        {
            return None;
        }
        if change == BinOp::Sub
            && !cx.body.blocks.iter().any(|block| {
                let Term::Branch { on, ref test, .. } = block.term else { return false };
                let zero = |v| matches!(definition(cx, v), Some(Op::Const { value: Const::Number(0.0), .. }));
                let count = |v| v == *from || matches!(definition(cx, v), Some(Op::LoadOuter { slot: read, .. }) if read == slot);
                match *test {
                    Test::Eq { other, .. } | Test::Compare(_, other) => count(on) && zero(other) || zero(on) && count(other),
                    Test::Truthy => count(on),
                    _ => false,
                }
            })
        {
            return None;
        }
        Place::binding(cx.program, cx.file, slot, None)
    })
}

struct Hold<'p> {
    acquire: FunctionId,
    member: Option<&'p str>,
    site: Point,
    modes: usize,
}

fn hold<'p>(program: &'p Program, id: FunctionId) -> Option<Hold<'p>> {
    let cx = Cx::new(program, &program.summaries, id)?;
    let cell = counter(&cx, BinOp::Add)?;
    let release = cx.body.blocks.iter().find_map(|b| {
        let Term::Return(Some(v)) = b.term else { return None };
        promises::callback(&cx, v)
    })?;
    let release = Cx::new(program, &program.summaries, release)?;
    if counter(&release, BinOp::Sub)? != cell {
        return None;
    }
    let owner = parent(program, id).unwrap_or(id);
    let context = Cx::new(program, &program.summaries, owner)?;
    let member = context.body.ops.iter().find_map(|op| match op {
        Op::Store { key: Key::Static(k), from, .. } if promises::callback(&context, *from) == Some(id) => Some(context.atom(*k)),
        _ => None,
    });
    let signal = context
        .body
        .ops
        .iter()
        .any(|op| matches!(op, Op::Call { callee: CalleeRef::Global(a), new: true, .. } if context.atom(*a) == "AbortController"));
    let callbacks = context.body.ops.iter().any(|op| {
        let Op::Call { callee, args, .. } = op else { return false };
        name(&context, callee) == Some("push") && args.first().is_some_and(|a| promises::callback(&context, a.value).is_some())
    });
    Some(Hold { acquire: id, member, site: Point { id: owner, span: context.function.span }, modes: 1 + usize::from(signal && callbacks) })
}

struct Wrapper<'p> {
    field: &'p str,
    stop: &'p str,
    site: Point,
}

fn wrapper<'p>(program: &'p Program, id: FunctionId) -> Option<Wrapper<'p>> {
    let owner = parent(program, id)?;
    let cx = Cx::new(program, &program.summaries, owner)?;
    let (obj, field, iterator) = cx.body.ops.iter().find_map(|op| {
        let Op::Store { base, key: Key::Static(k), from } = op else { return None };
        let Op::Call { callee: CalleeRef::Value(f), .. } = definition(&cx, *from)? else { return None };
        (promises::callback(&cx, *f) == Some(id)).then_some((*base, cx.atom(*k), *from))
    })?;
    let stop = cx.body.ops.iter().find_map(|op| {
        let Op::Store { base, key: Key::Static(k), from } = op else { return None };
        if obj != *base {
            return None;
        }
        let handler = Cx::new(program, &program.summaries, promises::callback(&cx, *from)?)?;
        let queues_return = handler.body.ops.iter().any(|op| {
            let Op::Call { callee, this: Some(v), .. } = op else { return false };
            let Some(Op::LoadOuter { slot: Slot::Captured { function, local }, .. }) = definition(&handler, *v) else { return false };
            name(&handler, callee) == Some("return") && *function == program.calls.functions[owner].1 && *local == iterator
        });
        queues_return.then_some(cx.atom(*k))
    })?;
    Some(Wrapper { field, stop, site: Point { id, span: program.function(id).span } })
}

#[derive(Default)]
struct Workspace<'p> {
    wrappers: Vec<Wrapper<'p>>,
    holds: Vec<Hold<'p>>,
    manual: BTreeSet<FunctionId>,
}

fn workspace(program: &Program) -> Workspace<'_> {
    let mut facts = Workspace::default();
    for id in functions(program) {
        let f = program.function(id);
        if f.is_generator
            && f.is_async
            && let Some(w) = wrapper(program, id)
        {
            facts.wrappers.push(w);
        }
        let body = Body::Function(id).flow(program).unwrap();
        if body.ops.iter().any(|op| matches!(op, Op::Binary { op: BinOp::Add, .. }))
            && let Some(h) = hold(program, id)
        {
            facts.holds.push(h);
        }
        let file = &program.files[program.calls.functions[id].0];
        for op in &body.ops {
            if let Op::Store { base, key: Key::Static(k), from } = op
                && file.atoms[*k as usize] == "next"
                && body.ops.iter().any(
                    |op| matches!(op, Op::Store { base: b, key: Key::Static(a), .. } if b == base && file.atoms[*a as usize] == "return"),
                )
                && let Some(cx) = Cx::new(program, &program.summaries, id)
                && let Some(next) = promises::callback(&cx, *from)
            {
                facts.manual.insert(next);
            }
        }
    }
    facts
}

fn finally_release<'p>(cx: &Cx<'p>, wait: Wait) -> Option<(&'p str, Point)> {
    let mut block = cx.body.blocks[wait.block as usize].unwind?;
    while cx.body.handlers.iter().any(|(b, _)| *b == block) {
        block = cx.body.blocks[block as usize].unwind?;
    }
    let (_, Op::Catch { .. }) = cx.body.block_ops(block).next()? else { return None };
    let scope = cx.body.spans[cx.body.blocks[block as usize].ops.start as usize];
    cx.body.ops.iter().enumerate().rev().find_map(|(i, op)| {
        let Op::Call { callee, .. } = op else { return None };
        let span = cx.body.spans[i];
        if !scope.contains(span) {
            return None;
        }
        let label = name(cx, callee)
            .or_else(|| {
                let CalleeRef::Value(v) = callee else { return None };
                let Op::LoadOuter { slot: Slot::Captured { function, local }, .. } = definition(cx, *v)? else { return None };
                Some(cx.atom(cx.facts.flows[*function].as_ref()?.locals[*local as usize].name?))
            })
            .unwrap_or("cleanup");
        (!matches!(label, "return" | "removeEventListener")).then_some((label, Point { id: cx.id, span }))
    })
}

fn wiring<'p>(program: &'p Program, workspace: &'p Workspace<'p>, pump: FunctionId, release: &str) -> Option<(&'p Hold<'p>, Vec<String>)> {
    if workspace.holds.is_empty() {
        return None;
    }
    for owner in functions(program) {
        let f = program.function(owner);
        if owner != pump
            && !program.calls.targets[owner].contains(&Some(pump))
            && !f.calls.iter().any(|c| workspace.holds.iter().any(|h| h.member == Some(&c.name)))
        {
            continue;
        }
        let Some(cx) = Cx::new(program, &program.summaries, owner) else { continue };
        for h in &workspace.holds {
            let mut acquired = BTreeMap::new();
            for op in &cx.body.ops {
                let Op::Call { callee: CalleeRef::Site(s), to, this, .. } = op else { continue };
                if program.calls.targets[owner][*s as usize] == Some(h.acquire)
                    || this.is_some() && h.member == Some(&f.calls[*s as usize].name)
                {
                    let label = cx
                        .body
                        .locals
                        .iter()
                        .enumerate()
                        .find_map(|(i, l)| l.name.filter(|_| origin(&cx, i as Local) == *to).map(|k| cx.atom(k).to_owned()))
                        .unwrap_or_else(|| "sibling".to_owned());
                    acquired.insert(*to, label);
                }
            }
            if acquired.is_empty() {
                continue;
            }
            let mut linked = false;
            for op in &cx.body.ops {
                let Op::Call { callee, args, .. } = op else { continue };
                if let CalleeRef::Value(v) = callee
                    && acquired.remove(&origin(&cx, *v)).is_some()
                {
                    linked |= owner == pump;
                }
                for arg in args {
                    let v = origin(&cx, arg.value);
                    if matches!(callee, CalleeRef::Site(s) if program.calls.targets[owner][*s as usize] == Some(pump))
                        && acquired.remove(&v).is_some()
                    {
                        linked = true;
                    }
                    for field in &cx.body.ops {
                        if let Op::Store { base, key: Key::Static(key), from } = field
                            && *base == v
                            && cx.atom(*key) == release
                            && acquired.remove(&origin(&cx, *from)).is_some()
                        {
                            linked = true;
                        }
                    }
                }
            }
            if linked {
                return Some((h, acquired.into_values().collect()));
            }
        }
    }
    None
}

impl<'p> Trace<'p> {
    fn analyze(&self, cx: &Cx<'p>, workspace: &Workspace<'p>, wait: Wait) -> Option<WakeSiteIr> {
        let v = wait.value;
        let race = matches!(self.values[v], Kind::Race(_));
        let contestants = match self.values[v] {
            Kind::Race(a) => self.items.get(&a)?.as_slice(),
            _ => std::slice::from_ref(&v),
        };
        let pull = contestants.iter().find_map(|&p| match self.values[p] {
            Kind::Pull(source) => Some(source),
            _ => None,
        });
        let deferred = pull.is_none()
            && (cx.function.is_generator || workspace.manual.contains(&cx.id))
            && contestants.iter().any(|p| self.deferred.contains(p));
        if pull.is_none() && !deferred || contestants.iter().any(|p| self.effects.wakes.contains(p) || self.effects.escaped.contains(p)) {
            return None;
        }
        let mut sites = vec![wait.point.site(self.program, if deferred { "suspended iterator waiter" } else { "awaited iterator pull" })];
        let cleanup = finally_release(cx, wait);
        if !deferred && (cleanup.is_none() || !in_loop(cx.body, wait.block)) {
            return None;
        }
        let mut producer = if deferred { ProducerKind::Deferred } else { ProducerKind::Opaque };
        let mut wrapper = None;
        if let Some(source) = pull {
            match self.values[source] {
                Kind::Reader => producer = ProducerKind::Interruptible,
                Kind::Generator(id) => {
                    producer = ProducerKind::AsyncGeneratorFifo;
                    sites.push(Point { id, span: self.program.function(id).span }.site(self.program, "async generator"));
                }
                Kind::Field(base, key) => wrapper = Some((base, key)),
                _ => {
                    if cx.function.params.iter().enumerate().any(|(i, param)| {
                        self.locals[&(cx.id, i as Local)] == source
                            && param.type_text.as_deref().is_some_and(|t| t.split('<').next() == Some("AsyncGenerator"))
                    }) {
                        producer = ProducerKind::AsyncGeneratorFifo;
                    }
                }
            }
        }
        let mut triggers = Vec::new();
        let mut wrapper_site = None;
        let mut seen = BTreeSet::new();
        let mut sink_modes = 1;
        for listener in self.listeners.iter().chain(&self.exposed) {
            if !seen.insert((listener.event, listener.callback)) {
                continue;
            }
            let mut action = self.clone();
            action.effects = Effects::default();
            action.outstanding = pull;
            action.dispatch(listener.callback, &[]);
            let eff = &action.effects;
            let wakes = contestants.iter().any(|p| {
                eff.wakes.contains(p) || matches!(self.values[*p], Kind::Field(base, _) if eff.methods.contains(&(base, "abort")))
            });
            let mut queued = pull.is_some_and(|s| eff.methods.contains(&(s, "return")));
            let interrupts = pull.is_some_and(|s| eff.methods.contains(&(s, "cancel")));
            if let Some((base, key)) = wrapper
                && let Some(w) = workspace.wrappers.iter().find(|w| w.field == key && eff.methods.contains(&(base, w.stop)))
            {
                queued = true;
                producer = ProducerKind::AsyncGeneratorFifo;
                wrapper_site = Some(w.site);
            }
            let terminal = !eff.writes.is_disjoint(&self.guards) || listener.event == "return" && workspace.manual.contains(&cx.id);
            if !terminal && !queued && !interrupts && !wakes {
                continue;
            }
            if !deferred && !wakes && !queued && !interrupts && producer == ProducerKind::Opaque {
                continue;
            }
            if contestants.iter().any(|p| eff.escaped.contains(p)) {
                return None;
            }
            let handler_name = match self.values[listener.callback] {
                Kind::Closure(id) => self.program.function(id).name.clone(),
                _ => None,
            }
            .unwrap_or_else(|| listener.event.to_owned());
            let site = listener.site.site(self.program, format!("disconnect trigger ({} -> {handler_name})", listener.event));
            sink_modes = sink_modes.max(self.sinks.iter().filter(|&&v| v == listener.callback).count());
            triggers.push(Trigger {
                kind: listener.event.to_owned(),
                handler_name,
                queued,
                wakes: wakes || interrupts && producer == ProducerKind::Interruptible,
                wakes_drain_only: !wakes && !eff.wakes.is_empty(),
                site,
            });
        }
        if triggers.is_empty() {
            return None;
        }
        let mut unknown_reason = None;
        if contestants.iter().any(|p| self.timed.contains(p)) {
            unknown_reason = Some("An unmanaged timer can settle this wait independently of disconnect.".to_owned());
        } else if producer == ProducerKind::Opaque
            || contestants.iter().any(|&v| !matches!(self.values[v], Kind::Pull(_) | Kind::Promise | Kind::Field(..)))
        {
            unknown_reason = Some("The iterator or a race contestant is opaque, so its independent wake behavior is unknown.".to_owned());
        }
        let release = cleanup.map_or("next", |(s, _)| s);
        let owner = if cx.function.inline { parent(self.program, cx.id).unwrap_or(cx.id) } else { cx.id };
        let mut hold_count = 1;
        let mut wake_modes = 1;
        if let Some(point) = wrapper_site {
            sites.push(point.site(self.program, "async-generator producer wrapper"));
        }
        sites.extend(triggers.iter().map(|t| t.site.clone()));
        if let Some((_, point)) = cleanup {
            sites.push(point.site(self.program, format!("finally release ({release})")));
            if let Some((hold, extra)) = wiring(self.program, workspace, owner, release) {
                sites.push(hold.site.site(self.program, "pending-hold lifecycle context"));
                wake_modes = hold.modes;
                hold_count += extra.len();
                if !extra.is_empty() {
                    unknown_reason = Some(format!("Additional hold ({}) is managed outside this pump's finally block.", extra.join(", ")));
                }
            }
        }
        let text = self.program.snapshot.text(&cx.facts.path).expect("lowered source");
        let checks_cancelled_before_first_pull = cx.body.blocks.iter().any(|b| {
            let Term::Branch { on, .. } = b.term else { return false };
            b.span.start < wait.point.span.start && matches!(self.values[self.locals[&(cx.id, on)]], Kind::Field(_, "aborted"))
        });
        let pull_kind = if deferred {
            PullKind::Deferred
        } else if race {
            PullKind::PromiseRace
        } else if wait.for_await {
            PullKind::ForAwait
        } else {
            PullKind::DirectNext
        };
        Some(WakeSiteIr {
            file_path: cx.facts.path.to_string(),
            source_digest: format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes())),
            function_name: self.program.function(owner).name.clone().unwrap_or_else(|| cx.function.anchor.clone()),
            pull_kind,
            producer_kind: producer,
            sites,
            disconnect_triggers: triggers,
            release: release.to_owned(),
            hold_count,
            wake_modes,
            sink_modes,
            checks_cancelled_before_first_pull,
            independent: contestants.iter().any(|&v| matches!(self.values[v], Kind::Field(..))),
            unknown_reason,
        })
    }
}

fn in_loop(body: &FlowBody, block: BlockId) -> bool {
    let edges: Vec<_> = (0..body.blocks.len()).map(|b| body.successors(b as BlockId).map(|s| s as usize).collect()).collect();
    crate::graph::shortest_cycle(&edges, block as usize, |_| true).is_some()
}

fn extract_program(program: &Program) -> Vec<WakeSiteIr> {
    let facts = workspace(program);
    let mut sites = vec![];
    for id in functions(program) {
        let f = program.function(id);
        let body = Body::Function(id).flow(program).unwrap();
        if !(facts.manual.contains(&id)
            || f.is_async && (f.is_generator || body.order.iter().any(|(_, head)| *head) && body.blocks.iter().any(|b| b.unwind.is_some())))
        {
            continue;
        }
        let mut trace = Trace::new(program, id);
        let ancestors: Vec<_> = std::iter::successors(parent(program, id), |&p| parent(program, p)).collect();
        for &p in ancestors.iter().rev() {
            trace.invoke(p, &[]);
        }
        let mut waits = Vec::new();
        trace.walk(id, &[], &mut waits);
        let cx = Cx::new(program, &program.summaries, id).unwrap();
        let mut seen = BTreeSet::new();
        for (wait, mut snapshot) in waits {
            snapshot.guards.clone_from(&trace.guards);
            if seen.insert(wait.point.span.start)
                && let Some(site) = snapshot.analyze(&cx, &facts, wait)
            {
                sites.push(site);
            }
        }
    }
    sites
}

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EventRole {
    Trigger,
    Queue,
    Wait,
    Race,
    Unwind,
    Release,
    Closed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeEventIr {
    pub id: String,
    pub label: String,
    pub role: EventRole,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeClauseIr {
    pub id: String,
    pub prerequisites: Vec<String>,
    pub target: String,
    pub label: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HornGraph {
    pub events: Vec<WakeEventIr>,
    pub clauses: Vec<WakeClauseIr>,
    index: BTreeMap<String, usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LfpResult {
    pub reached: BTreeSet<String>,
    pub order: Vec<String>,
    pub fired_clauses: Vec<String>,
}

impl LfpResult {
    pub fn contains(&self, event_id: &str) -> bool {
        self.reached.contains(event_id)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockedCycle {
    pub blocked_set: BTreeSet<String>,
    pub quiet_inputs: Vec<String>,
    pub cycle: Vec<String>,
    pub closed_invariant_holds: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WakeRepair {
    pub edge_label: String,
    pub repaired_graph: HornGraph,
    pub disconnect_lfp: LfpResult,
    pub normal_lfp: LfpResult,
    pub duplicate_cancel_safe: bool,
    pub same_turn_tie_safe: bool,
    pub code: String,
}

#[derive(Debug, Clone, Serialize)]
struct WakeEventView {
    id: String,
    label: String,
    fired: bool,
    in_cycle: bool,
}

#[derive(Debug, Clone, Serialize)]
struct WakeScenarioView {
    id: String,
    label: String,
    reaches_closed: bool,
    summary: String,
    events: Vec<WakeEventView>,
}

#[derive(Debug, Clone, Serialize)]
struct WakeInteractive {
    kind: &'static str,
    assumption: String,
    cycle: Vec<String>,
    repair_code: Option<String>,
    scenarios: Vec<WakeScenarioView>,
}

impl HornGraph {
    pub fn from_ir(events: &[WakeEventIr], clauses: &[WakeClauseIr]) -> Self {
        let mut index = BTreeMap::new();
        let mut dedup_events = Vec::new();
        for ev in events {
            if !index.contains_key(&ev.id) {
                index.insert(ev.id.clone(), dedup_events.len());
                dedup_events.push(ev.clone());
            }
        }
        let mut valid_clauses = Vec::new();
        for cl in clauses {
            if index.contains_key(&cl.target) && cl.prerequisites.iter().all(|p| index.contains_key(p)) {
                valid_clauses.push(cl.clone());
            }
        }
        Self { events: dedup_events, clauses: valid_clauses, index }
    }

    pub fn with_added_event_and_clauses(&self, new_events: &[WakeEventIr], new_clauses: &[WakeClauseIr]) -> Self {
        let mut events = self.events.clone();
        events.extend(new_events.iter().cloned());
        let mut clauses = self.clauses.clone();
        clauses.extend(new_clauses.iter().cloned());
        Self::from_ir(&events, &clauses)
    }

    /// Computes the exact least fixed point in `O(V + L)` time and space using unsatisfied
    /// prerequisite counters and reverse adjacency lists.
    pub fn solve_lfp(&self, seeds: &[&str]) -> LfpResult {
        let v = self.events.len();
        let c_len = self.clauses.len();
        let mut remaining = vec![0usize; c_len];
        let mut targets = vec![0usize; c_len];
        let mut reverse_adj: Vec<Vec<usize>> = vec![Vec::new(); v];

        for (ci, clause) in self.clauses.iter().enumerate() {
            targets[ci] = self.index[&clause.target];
            let mut uniq_prereqs: BTreeSet<usize> = BTreeSet::new();
            for p in &clause.prerequisites {
                uniq_prereqs.insert(self.index[p]);
            }
            remaining[ci] = uniq_prereqs.len();
            for pi in uniq_prereqs {
                reverse_adj[pi].push(ci);
            }
        }

        let mut reached_flags = vec![false; v];
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut order: Vec<String> = Vec::new();
        let mut fired_clauses: Vec<String> = Vec::new();

        for &seed in seeds {
            if let Some(&idx) = self.index.get(seed)
                && !reached_flags[idx]
            {
                reached_flags[idx] = true;
                order.push(self.events[idx].id.clone());
                queue.push_back(idx);
            }
        }

        for (ci, &rem) in remaining.iter().enumerate() {
            if rem == 0 {
                let target = targets[ci];
                fired_clauses.push(self.clauses[ci].id.clone());
                if !reached_flags[target] {
                    reached_flags[target] = true;
                    order.push(self.events[target].id.clone());
                    queue.push_back(target);
                }
            }
        }

        while let Some(ev_idx) = queue.pop_front() {
            for &ci in &reverse_adj[ev_idx] {
                if remaining[ci] > 0 {
                    remaining[ci] -= 1;
                    if remaining[ci] == 0 {
                        fired_clauses.push(self.clauses[ci].id.clone());
                        let target = targets[ci];
                        if !reached_flags[target] {
                            reached_flags[target] = true;
                            order.push(self.events[target].id.clone());
                            queue.push_back(target);
                        }
                    }
                }
            }
        }

        let reached: BTreeSet<String> = order.iter().cloned().collect();
        LfpResult { reached, order, fired_clauses }
    }

    /// Extracts the backward set of blocked prerequisites for `target`, checks the closed-wait
    /// invariant (every incoming clause of every blocked internal node has at least one blocked
    /// prerequisite), and returns the directed wait cycle (`a <- b <- ... <- a`).
    pub fn extract_blocked_cycle(&self, lfp: &LfpResult, target: &str) -> Option<BlockedCycle> {
        if !self.index.contains_key(target) || lfp.contains(target) {
            return None;
        }

        // Map each event -> all incoming clauses targeting it.
        let mut incoming: BTreeMap<&str, Vec<&WakeClauseIr>> = BTreeMap::new();
        for cl in &self.clauses {
            incoming.entry(cl.target.as_str()).or_default().push(cl);
        }

        // Backward BFS from `target` through unreached prerequisites of every incoming clause.
        let mut blocked_set: BTreeSet<String> = BTreeSet::new();
        let mut work: VecDeque<String> = VecDeque::new();
        blocked_set.insert(target.to_owned());
        work.push_back(target.to_owned());

        let mut closed_invariant_holds = true;
        let mut quiet_inputs: BTreeSet<String> = BTreeSet::new();
        // Directed backward wait edges between blocked internal nodes: `node -> prereq`.
        let mut back_edges: BTreeMap<String, Vec<String>> = BTreeMap::new();

        while let Some(node) = work.pop_front() {
            let Some(cls) = incoming.get(node.as_str()) else {
                quiet_inputs.insert(node);
                continue;
            };
            for cl in cls {
                let unreached_prereqs: Vec<&String> = cl.prerequisites.iter().filter(|p| !lfp.contains(p.as_str())).collect();
                if unreached_prereqs.is_empty() {
                    closed_invariant_holds = false;
                    continue;
                }
                for prereq in unreached_prereqs {
                    back_edges.entry(node.clone()).or_default().push(prereq.clone());
                    if blocked_set.insert(prereq.clone()) {
                        work.push_back(prereq.clone());
                    }
                }
            }
        }

        // Find a simple directed cycle in `back_edges` (excluding zero-incoming quiet inputs).
        let internal_nodes: BTreeSet<&str> = blocked_set.iter().map(String::as_str).filter(|n| !quiet_inputs.contains(*n)).collect();
        let cycle = find_directed_cycle(target, &back_edges, &internal_nodes);

        Some(BlockedCycle { blocked_set, quiet_inputs: quiet_inputs.into_iter().collect(), cycle, closed_invariant_holds })
    }
}

fn find_directed_cycle(start: &str, back_edges: &BTreeMap<String, Vec<String>>, internal: &BTreeSet<&str>) -> Vec<String> {
    let mut stack: Vec<String> = Vec::new();
    let mut on_stack: BTreeMap<String, usize> = BTreeMap::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();

    if let Some(cycle) = dfs_cycle(start, back_edges, internal, &mut stack, &mut on_stack, &mut visited) {
        return cycle;
    }
    for &node in internal {
        if !visited.contains(node)
            && let Some(cycle) = dfs_cycle(node, back_edges, internal, &mut stack, &mut on_stack, &mut visited)
        {
            return cycle;
        }
    }
    Vec::new()
}

fn dfs_cycle(
    node: &str,
    back_edges: &BTreeMap<String, Vec<String>>,
    internal: &BTreeSet<&str>,
    stack: &mut Vec<String>,
    on_stack: &mut BTreeMap<String, usize>,
    visited: &mut BTreeSet<String>,
) -> Option<Vec<String>> {
    if let Some(&pos) = on_stack.get(node) {
        let mut cyc = stack[pos..].to_vec();
        cyc.push(node.to_owned());
        return Some(cyc);
    }
    if !internal.contains(node) || visited.contains(node) {
        return None;
    }
    visited.insert(node.to_owned());
    let pos = stack.len();
    stack.push(node.to_owned());
    on_stack.insert(node.to_owned(), pos);

    if let Some(nexts) = back_edges.get(node) {
        for nxt in nexts {
            if internal.contains(nxt.as_str())
                && let Some(cyc) = dfs_cycle(nxt, back_edges, internal, stack, on_stack, visited)
            {
                return Some(cyc);
            }
        }
    }

    stack.pop();
    on_stack.remove(node);
    None
}

// ---------------------------------------------------------------------------
// Study entry point
// ---------------------------------------------------------------------------

fn build_graph(site: &WakeSiteIr) -> HornGraph {
    let mut events = vec![];
    let mut clauses = vec![];
    let mut event = |id: &str, role, label: &str| events.push(WakeEventIr { id: id.to_owned(), role, label: label.to_owned() });
    let mut edge = |from: &[&str], to: &str, label: &str| {
        clauses.push(WakeClauseIr {
            id: format!("{}-{to}", from.join("-")),
            prerequisites: from.iter().map(|s| s.to_string()).collect(),
            target: to.to_owned(),
            label: label.to_owned(),
        });
    };
    event("disconnect", EventRole::Trigger, "Disconnect handler runs");
    event("update", EventRole::Trigger, "Producer supplies data");
    event("next_update", EventRole::Wait, "Suspended waiter settles");
    event("race_winner", EventRole::Race, "Awaited operation settles");
    event("release", EventRole::Release, &site.release);
    event("closed", EventRole::Closed, "Iteration completes");
    edge(&["update"], "next_update", "Data wakes the producer");
    edge(&["next_update"], "race_winner", "Producer settles the pull");
    edge(&["race_winner"], "release", "The suspended continuation runs");
    let mut holds = vec!["release".to_owned()];
    for n in 1..site.hold_count {
        let id = format!("sibling-{n}");
        event(&id, EventRole::Release, "An independently managed hold releases");
        holds.push(id);
    }
    edge(&holds.iter().map(String::as_str).collect::<Vec<_>>(), "closed", "All holds release");
    if site.producer_kind == ProducerKind::AsyncGeneratorFifo {
        edge(&["closed"], "next_update", "Close can wake the upstream generator");
    }
    for trigger in &site.disconnect_triggers {
        let kind = &trigger.kind;
        event(kind, EventRole::Trigger, &trigger.handler_name);
        edge(&[kind], "disconnect", "Dispatch cancellation");
        if trigger.queued {
            event("iter_return_queued", EventRole::Queue, "Iterator return queues behind next");
            event("return_settled", EventRole::Queue, "Iterator return completes");
            edge(&[kind], "iter_return_queued", "Queue return");
            edge(&["iter_return_queued", "next_update"], "return_settled", "Service return after next");
        }
        if trigger.wakes {
            edge(&[kind], "race_winner", "Cancellation settles the awaited operation");
        }
        if trigger.wakes_drain_only {
            event("drain_woken", EventRole::Queue, "A different resolver runs");
            edge(&[kind], "drain_woken", "Wake a different wait");
        }
    }
    if site.independent {
        event("response_abort", EventRole::Trigger, "Independent external event");
        edge(&["response_abort"], "race_winner", "An independent contestant wins");
    }
    if site.checks_cancelled_before_first_pull {
        event("disconnect_before_pull", EventRole::Trigger, "Already disconnected");
        edge(&["disconnect_before_pull"], "release", "Skip the first pull");
    }
    HornGraph::from_ir(&events, &clauses)
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let base_sites = base.map(extract_program).unwrap_or_default();
    let mut used_ids = BTreeSet::new();
    let base_by_id: BTreeMap<_, _> = base_sites.iter().map(|s| ((s.file_path.as_str(), unique_id(s, &mut used_ids)), s)).collect();
    used_ids.clear();
    extract_program(head)
        .iter()
        .map(|site| {
            let id = unique_id(site, &mut used_ids);
            let before = base_by_id.get(&(site.file_path.as_str(), id.clone())).copied();
            evaluate_site(site, before, id)
        })
        .collect()
}

struct SiteEval {
    status: StudyStatus,
    graph: HornGraph,
    trigger_kinds: Vec<String>,
    stalled_count: usize,
    total_cancel_cases: usize,
    normal_passed: usize,
    total_normal_cases: usize,
    disconnect_lfp: LfpResult,
    normal_lfp: LfpResult,
    rescue_lfp: LfpResult,
    blocked: Option<BlockedCycle>,
    repair: Option<WakeRepair>,
}

fn evaluate_graph(site: &WakeSiteIr) -> SiteEval {
    let graph = build_graph(site);
    let mut trigger_kinds: Vec<String> = site.disconnect_triggers.iter().map(|t| t.kind.clone()).collect();
    trigger_kinds.sort();
    trigger_kinds.dedup();
    if trigger_kinds.is_empty() {
        trigger_kinds.push("cancel".to_owned());
    }

    let sinks = site.sink_modes;
    let wakes = site.wake_modes;
    let total_cancel_cases = sinks * wakes * trigger_kinds.len();
    let total_normal_cases = sinks * wakes;

    let mut stalled_triggers = Vec::new();
    let mut first_disconnect_lfp: Option<LfpResult> = None;
    for tk in &trigger_kinds {
        let lfp = graph.solve_lfp(&[tk.as_str()]);
        if !lfp.contains("closed") {
            stalled_triggers.push(tk.clone());
        }
        if first_disconnect_lfp.is_none()
            || (!lfp.contains("closed") && first_disconnect_lfp.as_ref().is_some_and(|f| f.contains("closed")))
        {
            first_disconnect_lfp = Some(lfp);
        }
    }

    let disconnect_lfp = first_disconnect_lfp.unwrap_or_else(|| graph.solve_lfp(&["cancel"]));
    let normal_lfp = graph.solve_lfp(&["update"]);
    let primary_trig = trigger_kinds.first().map_or("cancel", String::as_str);
    let rescue_lfp = graph.solve_lfp(&[primary_trig, "update"]);

    let stalled_count = sinks * wakes * stalled_triggers.len();
    let normal_passed = if normal_lfp.contains("closed") { total_normal_cases } else { 0 };

    if site.unknown_reason.is_some() {
        let blocked = graph.extract_blocked_cycle(&disconnect_lfp, "closed");
        return SiteEval {
            status: StudyStatus::Unknown,
            graph,
            trigger_kinds,
            stalled_count: 0,
            total_cancel_cases,
            normal_passed,
            total_normal_cases,
            disconnect_lfp,
            normal_lfp,
            rescue_lfp,
            blocked,
            repair: None,
        };
    }

    if !stalled_triggers.is_empty() {
        let blocked = graph.extract_blocked_cycle(&disconnect_lfp, "closed");
        let repair = synthesize_wake_repair(&graph, site, &trigger_kinds);
        let status = match &blocked {
            Some(b) if b.closed_invariant_holds && (!b.cycle.is_empty() || site.producer_kind == ProducerKind::Deferred) => {
                StudyStatus::Witness
            }
            _ => StudyStatus::Unknown,
        };
        SiteEval {
            status,
            graph,
            trigger_kinds,
            stalled_count,
            total_cancel_cases,
            normal_passed,
            total_normal_cases,
            disconnect_lfp,
            normal_lfp,
            rescue_lfp,
            blocked,
            repair,
        }
    } else {
        SiteEval {
            status: StudyStatus::ExhaustiveWithinScope,
            graph,
            trigger_kinds,
            stalled_count: 0,
            total_cancel_cases,
            normal_passed,
            total_normal_cases,
            disconnect_lfp,
            normal_lfp,
            rescue_lfp,
            blocked: None,
            repair: None,
        }
    }
}

/// Synthesizes the minimum additional single wake edge (`disconnect -> cancelled_promise -> race_winner`)
/// and verifies it closes every disconnect trigger without breaking normal completion, duplicate
/// cancellation, or same-turn ties.
fn synthesize_wake_repair(graph: &HornGraph, site: &WakeSiteIr, trigger_kinds: &[String]) -> Option<WakeRepair> {
    let deferred = site.pull_kind == PullKind::Deferred;
    let added_events = vec![WakeEventIr {
        id: "cancelled_promise".to_owned(),
        label: "dedicated cancelledPromise resolved on disconnect before producer cleanup".to_owned(),
        role: EventRole::Race,
    }];
    let added_clauses = vec![
        WakeClauseIr {
            id: "repair-disconnect-resolves-cancel".to_owned(),
            prerequisites: vec!["disconnect".to_owned()],
            target: "cancelled_promise".to_owned(),
            label: "disconnect handler resolves cancelledPromise before iterator.return()/cancel()".to_owned(),
        },
        WakeClauseIr {
            id: "repair-cancel-wins-race".to_owned(),
            prerequisites: vec!["cancelled_promise".to_owned()],
            target: "race_winner".to_owned(),
            label: "cancelledPromise wins Promise.race and exits loop to finally".to_owned(),
        },
    ];

    let repaired = if deferred {
        graph.with_added_event_and_clauses(
            &[],
            &[WakeClauseIr {
                id: "repair-waiter".to_owned(),
                prerequisites: vec!["disconnect".to_owned()],
                target: "next_update".to_owned(),
                label: "Disconnect settles the stored waiter".to_owned(),
            }],
        )
    } else {
        graph.with_added_event_and_clauses(&added_events, &added_clauses)
    };

    // 1. Every disconnect trigger under quiet input must reach `release` and `closed`.
    let mut primary_disconnect_lfp = None;
    for tk in trigger_kinds {
        let lfp = repaired.solve_lfp(&[tk.as_str()]);
        if !lfp.contains("release") || !lfp.contains("closed") {
            return None;
        }
        if primary_disconnect_lfp.is_none() {
            primary_disconnect_lfp = Some(lfp);
        }
    }

    // 2. Normal update control must still reach `release` and `closed`.
    let normal_lfp = repaired.solve_lfp(&["update"]);
    if !normal_lfp.contains("release") || !normal_lfp.contains("closed") {
        return None;
    }

    // 3. Duplicate cancellation (all triggers firing together) reaches `closed` with one-shot release.
    let all_trig_refs: Vec<&str> = trigger_kinds.iter().map(String::as_str).collect();
    let dup_lfp = repaired.solve_lfp(&all_trig_refs);
    let duplicate_cancel_safe = dup_lfp.contains("closed");

    // 4. Same-turn tie (`disconnect` + `update` together) reaches `closed` without emitting post-cancel frames.
    let mut tie_seeds = all_trig_refs;
    tie_seeds.push("update");
    let tie_lfp = repaired.solve_lfp(&tie_seeds);
    let same_turn_tie_safe = tie_lfp.contains("closed");

    let code = render_repair_code(site);

    Some(WakeRepair {
        edge_label: if site.pull_kind == PullKind::Deferred {
            "disconnect -> settle stored waiter"
        } else {
            "disconnect -> cancelledPromise -> Promise.race winner"
        }
        .to_owned(),
        repaired_graph: repaired,
        disconnect_lfp: primary_disconnect_lfp?,
        normal_lfp,
        duplicate_cancel_safe,
        same_turn_tie_safe,
        code,
    })
}

fn render_repair_code(site: &WakeSiteIr) -> String {
    let handler = site.disconnect_triggers.first().map_or("onDisconnect", |t| t.handler_name.as_str());
    match site.pull_kind {
        PullKind::Deferred => format!("// In {handler}, settle the stored resolver before waiting for cleanup.\nresolveWaiter?.()"),
        PullKind::PromiseRace => format!(
            "let resolveCancelled!: (value: {{ type: 'cancelled' }}) => void\n\
             const cancelledPromise = new Promise<{{ type: 'cancelled' }}>((resolve) => (resolveCancelled = resolve))\n\n\
             // In {handler} (before calling producer.cancel() / iterator.return()):\n\
             resolveCancelled({{ type: 'cancelled' }})\n\n\
             // In the pull loop:\n\
             const winner = await Promise.race([cancelledPromise, /* existing contestants */])\n\
             if (winner.type === 'cancelled' || cancelled) return // exits to finally -> {}()",
            site.release
        ),
        PullKind::DirectNext | PullKind::ForAwait => format!(
            "let resolveCancelled!: (value: {{ type: 'cancelled' }}) => void\n\
             const cancelledPromise = new Promise<{{ type: 'cancelled' }}>((resolve) => (resolveCancelled = resolve))\n\n\
             // In {handler} (before calling iterator.return()):\n\
             resolveCancelled({{ type: 'cancelled' }})\n\n\
             // Replace direct await pull with Promise.race:\n\
             const winner = await Promise.race([\n  cancelledPromise,\n  iter.next().then((result) => ({{ type: 'chunk' as const, result }})),\n])\n\
             if (winner.type === 'cancelled' || cancelled) return // exits to finally -> {}()",
            site.release
        ),
    }
}

fn evaluate_site(site: &WakeSiteIr, base_site: Option<&WakeSiteIr>, id: String) -> StudyCase {
    let head_eval = evaluate_graph(site);
    let base_eval = base_site.map(evaluate_graph);

    let title = format!("{} · {}", site.function_name, site.file_path);

    let headline = build_headline(site, &head_eval, base_eval.as_ref());
    let sites = site.sites.clone();
    let summary_metrics = build_metrics(site, &head_eval, base_eval.as_ref());
    let observations = build_observations(site, &head_eval, base_eval.as_ref());
    let alternatives = build_alternatives(site, &head_eval);
    let interactive = build_interactive(&head_eval);

    let mut source_digests = vec![(site.file_path.clone(), site.source_digest.clone())];
    if let Some(bs) = base_site
        && bs.source_digest != site.source_digest
    {
        source_digests.push((format!("{} (base)", bs.file_path), bs.source_digest.clone()));
    }

    let mut assumptions = vec![QUIET_INPUT_ASSUMPTION.to_owned()];
    if site.producer_kind == ProducerKind::AsyncGeneratorFifo {
        assumptions.push("Async generator return() queues behind an outstanding next() and cannot interrupt its suspension.".to_owned());
        assumptions.push("Cleanup runs once the pull loop unwinds. Close requires all holds to release.".to_owned());
    }
    if site.independent {
        assumptions.push(
            "Independent error/response-abort contestants do not fire on an ordinary client disconnect unless explicitly triggered by the disconnect handler."
                .to_owned(),
        );
    }

    let cycle_str = head_eval.blocked.as_ref().map(|b| format_cycle(&b.cycle)).unwrap_or_default();
    let input = format!(
        "Suspended pull ({}) + disconnect ({}) with no further producer update{}",
        site.pull_kind.label(),
        head_eval.trigger_kinds.join(" / "),
        if cycle_str.is_empty() { String::new() } else { format!(" -> cycle: {cycle_str}") }
    );

    let coverage = format!(
        "{} disconnect case(s) ({} sink(s) x {} wake mode(s) x {} trigger(s)) + {} normal update control(s); {} Horn events, {} clauses",
        head_eval.total_cancel_cases,
        site.sink_modes,
        site.wake_modes,
        head_eval.trigger_kinds.len(),
        head_eval.total_normal_cases,
        head_eval.graph.events.len(),
        head_eval.graph.clauses.len(),
    );

    let unknown_reason = site.unknown_reason.clone().or_else(|| {
        if head_eval.status == StudyStatus::Unknown {
            Some("blocked release did not form a verified closed wait cycle within modeled scope".to_owned())
        } else {
            None
        }
    });

    StudyCase {
        study: "wake".to_owned(),
        id,
        title,
        headline,
        status: head_eval.status,
        scope: format!("Horn-clause closed-wait fixed point · {} · quiet-input disconnect", site.pull_kind.label()),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(serde_json::to_value(interactive).expect("WakeInteractive serializes")),
        coverage,
        unknown_reason,
    }
}

fn build_headline(site: &WakeSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> String {
    match head.status {
        StudyStatus::Witness if site.pull_kind == PullKind::Deferred => format!(
            "{}/{} cancellation paths leave the stored waiter unresolved and next() suspended",
            head.stalled_count, head.total_cancel_cases
        ),
        StudyStatus::Witness => {
            let base_note = match base {
                Some(b) if b.status == StudyStatus::ExhaustiveWithinScope => " (regression from base: 0 -> stalled)",
                _ => "",
            };
            format!(
                "{}/{} client disconnect paths stall before finally releases `{}`{base_note}; 0/{} after racing a cancellation promise",
                head.stalled_count, head.total_cancel_cases, site.release, head.total_cancel_cases
            )
        }
        StudyStatus::ExhaustiveWithinScope => {
            if let Some(b) = base
                && b.status == StudyStatus::Witness
            {
                return format!(
                    "Fixed cancellation deadlock: {}/{} stalled in base -> 0/{} in head; `{}` releases on every disconnect path",
                    b.stalled_count, b.total_cancel_cases, head.total_cancel_cases, site.release
                );
            }
            if site.pull_kind == PullKind::Deferred {
                return "Cancellation settles the stored waiter.".to_owned();
            }
            if site.producer_kind == ProducerKind::Interruptible {
                format!(
                    "0/{} stalled cancellations: interruptible source directly settles pending pull on disconnect",
                    head.total_cancel_cases
                )
            } else {
                format!(
                    "0/{} stalled cancellations: disconnect wakes pull loop and reaches finally `{}` ({}/{} normal controls pass)",
                    head.total_cancel_cases, site.release, head.normal_passed, head.total_normal_cases
                )
            }
        }
        StudyStatus::Unknown => {
            site.unknown_reason.clone().unwrap_or_else(|| "Cancellation reachability is outside modeled scope".to_owned())
        }
    }
}

fn build_metrics(site: &WakeSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> Vec<(String, String)> {
    let mut metrics = vec![
        ("Stalled cancellations".to_owned(), format!("{}/{}", head.stalled_count, head.total_cancel_cases)),
        ("Normal controls".to_owned(), format!("{}/{}", head.normal_passed, head.total_normal_cases)),
        (
            "After wake repair".to_owned(),
            if head.repair.is_some() {
                format!("0/{}", head.total_cancel_cases)
            } else if head.status == StudyStatus::ExhaustiveWithinScope {
                format!("0/{} (already safe)", head.total_cancel_cases)
            } else {
                "n/a".to_owned()
            },
        ),
        ("Pending holds".to_owned(), site.hold_count.to_string()),
    ];
    if let Some(b) = base {
        let diff_label = match (b.stalled_count, head.stalled_count) {
            (0, h) if h > 0 => format!("regression (0 -> {h} stalled)"),
            (bs, 0) if bs > 0 => format!("fixed ({bs} -> 0 stalled)"),
            (bs, h) if bs > 0 && h > 0 => format!("persists ({bs} -> {h} stalled)"),
            _ => "clean (0 -> 0 stalled)".to_owned(),
        };
        metrics.push(("Diff".to_owned(), diff_label));
    }
    metrics
}

fn build_observations(site: &WakeSiteIr, head: &SiteEval, base: Option<&SiteEval>) -> Vec<String> {
    let mut obs = Vec::new();
    obs.push(format!("Assumption: {QUIET_INPUT_ASSUMPTION}."));

    if let Some(blocked) = &head.blocked
        && !blocked.cycle.is_empty()
    {
        obs.push(format!("Closed wait cycle: {}.", format_cycle(&blocked.cycle)));
        if !blocked.quiet_inputs.is_empty() {
            obs.push(format!(
                "Every incoming clause of the blocked set depends on another blocked event or quiet external input ({}).",
                blocked.quiet_inputs.join(", ")
            ));
        }
    }

    if head.status == StudyStatus::Witness {
        if site.disconnect_triggers.iter().any(|t| t.wakes_drain_only) {
            obs.push("The disconnect handler settles a different promise. The suspended wait remains unresolved.".to_owned());
        }
        if head.rescue_lfp.contains("closed") {
            obs.push("External rescue check: forcing a producer `update` after disconnect settles the pending .next() and unblocks finally release.".to_owned());
        }
        if let Some(rep) = &head.repair {
            obs.push(format!(
                "Minimal single-edge repair ({}) closes all {} disconnect paths while keeping {}/{} normal controls passing.",
                rep.edge_label, head.total_cancel_cases, head.total_normal_cases, head.total_normal_cases
            ));
        }
    } else if head.status == StudyStatus::ExhaustiveWithinScope {
        if let Some(trig) = site.disconnect_triggers.iter().find(|t| t.wakes) {
            obs.push(format!("Disconnect handler `{}` settles the pending wait.", trig.handler_name));
        } else if site.producer_kind == ProducerKind::Interruptible {
            obs.push(
                "Producer uses a directly interruptible source (no AsyncGenerator FIFO .return() queue); cancel settles the pending pull."
                    .to_owned(),
            );
        }
    }

    if site.checks_cancelled_before_first_pull {
        obs.push("Pre-pull cancellation guard skips the loop cleanly when already aborted before the first pull.".to_owned());
    }

    if let Some(b) = base {
        obs.push(format!(
            "Base vs head contrast: base had {}/{} stalled cancellations; head has {}/{} stalled cancellations.",
            b.stalled_count, b.total_cancel_cases, head.stalled_count, head.total_cancel_cases
        ));
    }

    obs
}

fn build_alternatives(site: &WakeSiteIr, head: &SiteEval) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();

    let disconnect_breaks = !head.disconnect_lfp.contains("closed");
    alts.push(StudyAlternative {
        id: "disconnect-quiet".to_owned(),
        label: "Disconnect (quiet input)".to_owned(),
        summary: if disconnect_breaks {
            format!("Client {} leaves the awaited operation pending", head.trigger_kinds.join("/"))
        } else {
            format!("Client {} settles the awaited operation", head.trigger_kinds.join("/"))
        },
        outcome: vec![
            format!("release reached: {}", head.disconnect_lfp.contains("release")),
            format!("closed reached: {}", head.disconnect_lfp.contains("closed")),
            format!("events fired: {}", head.disconnect_lfp.order.len()),
        ],
        code: None,
        highlight: head.blocked.as_ref().filter(|b| !b.cycle.is_empty()).map(|b| format_cycle(&b.cycle)),
        breaks: disconnect_breaks,
    });

    alts.push(StudyAlternative {
        id: "normal-update".to_owned(),
        label: "Normal update".to_owned(),
        summary: format!("Producer data settles the {}", site.pull_kind.label()),
        outcome: vec![
            format!("release reached: {}", head.normal_lfp.contains("release")),
            format!("closed reached: {}", head.normal_lfp.contains("closed")),
            format!("controls passing: {}/{}", head.normal_passed, head.total_normal_cases),
        ],
        code: None,
        highlight: None,
        breaks: !head.normal_lfp.contains("closed"),
    });

    if let Some(rep) = &head.repair {
        alts.push(StudyAlternative {
            id: "wake-repair".to_owned(),
            label: "With wake repair".to_owned(),
            summary: format!("Add single wake edge ({}) and exit before emitting completion frames", rep.edge_label),
            outcome: vec![
                format!("disconnect closed: {}", rep.disconnect_lfp.contains("closed")),
                format!("normal closed: {}", rep.normal_lfp.contains("closed")),
                format!("duplicate cancel one-shot safe: {}", rep.duplicate_cancel_safe),
                format!("same-turn tie safe: {}", rep.same_turn_tie_safe),
            ],
            code: Some(rep.code.clone()),
            highlight: Some(rep.edge_label.clone()),
            breaks: false,
        });
    }

    alts
}

fn build_interactive(head: &SiteEval) -> WakeInteractive {
    let cycle = head.blocked.as_ref().map_or_else(Vec::new, |b| b.cycle.clone());
    let cycle_set: BTreeSet<&str> = cycle.iter().map(String::as_str).collect();

    let make_views = |graph: &HornGraph, lfp: &LfpResult, mark_cycle: bool| -> Vec<WakeEventView> {
        graph
            .events
            .iter()
            .map(|ev| WakeEventView {
                id: ev.id.clone(),
                label: ev.label.clone(),
                fired: lfp.contains(&ev.id),
                in_cycle: mark_cycle && !lfp.contains(&ev.id) && cycle_set.contains(ev.id.as_str()),
            })
            .collect()
    };

    let mut scenarios = vec![
        WakeScenarioView {
            id: "disconnect".to_owned(),
            label: "Disconnect (quiet input)".to_owned(),
            reaches_closed: head.disconnect_lfp.contains("closed"),
            summary: if head.disconnect_lfp.contains("closed") {
                "Disconnect settles the awaited operation.".to_owned()
            } else {
                "The disconnect handler leaves the awaited operation pending.".to_owned()
            },
            events: make_views(&head.graph, &head.disconnect_lfp, true),
        },
        WakeScenarioView {
            id: "normal".to_owned(),
            label: "Normal update".to_owned(),
            reaches_closed: head.normal_lfp.contains("closed"),
            summary: "An external update lets the pending iteration complete.".to_owned(),
            events: make_views(&head.graph, &head.normal_lfp, false),
        },
    ];

    if let Some(rep) = &head.repair {
        scenarios.push(WakeScenarioView {
            id: "repaired".to_owned(),
            label: "With wake repair".to_owned(),
            reaches_closed: rep.disconnect_lfp.contains("closed"),
            summary: "The added wake lets the suspended operation complete.".to_owned(),
            events: make_views(&rep.repaired_graph, &rep.disconnect_lfp, false),
        });
    }

    WakeInteractive {
        kind: "wake",
        assumption: QUIET_INPUT_ASSUMPTION.to_owned(),
        cycle,
        repair_code: head.repair.as_ref().map(|r| r.code.clone()),
        scenarios,
    }
}

fn format_cycle(cycle: &[String]) -> String {
    if cycle.is_empty() {
        return String::new();
    }
    cycle.join(" <- ")
}

fn unique_id(site: &WakeSiteIr, used: &mut BTreeSet<String>) -> String {
    let base: String = site
        .function_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '-' })
        .collect::<String>()
        .trim_matches('-')
        .to_owned();
    let stem = if base.is_empty() { "wake".to_owned() } else { base };
    if used.insert(stem.clone()) {
        return stem;
    }
    let mut n = 2usize;
    loop {
        let cand = format!("{stem}-{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ev(id: &str, role: EventRole) -> WakeEventIr {
        WakeEventIr { id: id.to_owned(), label: id.to_owned(), role }
    }

    fn cl(id: &str, prereqs: &[&str], target: &str) -> WakeClauseIr {
        WakeClauseIr {
            id: id.to_owned(),
            prerequisites: prereqs.iter().map(|s| (*s).to_owned()).collect(),
            target: target.to_owned(),
            label: id.to_owned(),
        }
    }

    fn telefunc_buggy_graph() -> HornGraph {
        HornGraph::from_ir(
            &[
                ev("cancel", EventRole::Trigger),
                ev("abort", EventRole::Trigger),
                ev("update", EventRole::Trigger),
                ev("response_abort", EventRole::Trigger),
                ev("disconnect", EventRole::Trigger),
                ev("iter_return_queued", EventRole::Queue),
                ev("next_update", EventRole::Wait),
                ev("inner_next", EventRole::Wait),
                ev("wrapped_next", EventRole::Wait),
                ev("return_settled", EventRole::Queue),
                ev("race_winner", EventRole::Race),
                ev("loop_exit", EventRole::Unwind),
                ev("finally_block", EventRole::Unwind),
                ev("release", EventRole::Release),
                ev("closed", EventRole::Closed),
            ],
            &[
                cl("c1", &["cancel"], "disconnect"),
                cl("c2", &["abort"], "disconnect"),
                cl("c3", &["disconnect"], "iter_return_queued"),
                cl("c4", &["update"], "next_update"),
                cl("c5", &["closed"], "next_update"),
                cl("c6", &["next_update"], "inner_next"),
                cl("c7", &["inner_next"], "wrapped_next"),
                cl("c8", &["wrapped_next", "iter_return_queued"], "return_settled"),
                cl("c9", &["wrapped_next"], "race_winner"),
                cl("c10", &["response_abort"], "race_winner"),
                cl("c11", &["race_winner"], "loop_exit"),
                cl("c12", &["loop_exit"], "finally_block"),
                cl("c13", &["finally_block"], "release"),
                cl("c14", &["release"], "closed"),
            ],
        )
    }

    #[test]
    fn horn_lfp_proves_telefunc_closed_wait_cycle_and_repair() {
        let g = telefunc_buggy_graph();

        // Disconnect (quiet input): stalls before release & closed.
        for trig in ["cancel", "abort"] {
            let lfp = g.solve_lfp(&[trig]);
            assert!(lfp.contains("iter_return_queued"));
            assert!(!lfp.contains("release"));
            assert!(!lfp.contains("closed"));
            let blocked = g.extract_blocked_cycle(&lfp, "closed").expect("blocked cycle");
            assert!(blocked.closed_invariant_holds);
            assert!(blocked.cycle.contains(&"closed".to_owned()));
            assert!(blocked.cycle.contains(&"next_update".to_owned()));
            assert!(blocked.cycle.contains(&"race_winner".to_owned()));
        }

        // Normal update control: completes cleanly.
        let normal = g.solve_lfp(&["update"]);
        assert!(normal.contains("release"));
        assert!(normal.contains("closed"));

        // External rescue (`cancel` + forced `update`): unblocks & services queued return().
        let rescue = g.solve_lfp(&["cancel", "update"]);
        assert!(rescue.contains("closed"));
        assert!(rescue.contains("return_settled"));

        // Single-edge repair: disconnect -> cancelled_promise -> race_winner closes both triggers.
        let repaired = g.with_added_event_and_clauses(
            &[ev("cancelled_promise", EventRole::Race)],
            &[cl("r1", &["disconnect"], "cancelled_promise"), cl("r2", &["cancelled_promise"], "race_winner")],
        );
        for trig in ["cancel", "abort", "update"] {
            let lfp = repaired.solve_lfp(&[trig]);
            assert!(lfp.contains("release"), "trigger {trig}");
            assert!(lfp.contains("closed"), "trigger {trig}");
        }
        assert!(repaired.solve_lfp(&["cancel"]).contains("return_settled"));
    }

    #[test]
    fn multi_hold_release_requires_every_hold_token() {
        let g = HornGraph::from_ir(
            &[
                ev("disconnect", EventRole::Trigger),
                ev("hold_1", EventRole::Release),
                ev("hold_2", EventRole::Release),
                ev("sibling_done", EventRole::Trigger),
                ev("closed", EventRole::Closed),
            ],
            &[cl("h1", &["disconnect"], "hold_1"), cl("h2", &["sibling_done"], "hold_2"), cl("close", &["hold_1", "hold_2"], "closed")],
        );

        // Releasing only hold_1 cannot close the context.
        let one_hold = g.solve_lfp(&["disconnect"]);
        assert!(one_hold.contains("hold_1"));
        assert!(!one_hold.contains("closed"));

        // Releasing both distinct holds reaches closed.
        let both_holds = g.solve_lfp(&["disconnect", "sibling_done"]);
        assert!(both_holds.contains("closed"));
    }

    #[test]
    fn independent_rejecting_winner_unwinds_on_error_not_quiet_disconnect() {
        let g = telefunc_buggy_graph();

        // Independent response-wide abort wins the race and reaches release/closed.
        let on_error = g.solve_lfp(&["response_abort"]);
        assert!(on_error.contains("race_winner"));
        assert!(on_error.contains("release"));
        assert!(on_error.contains("closed"));

        // Quiet client disconnect alone does not fire `response_abort`.
        let on_disconnect = g.solve_lfp(&["cancel"]);
        assert!(!on_disconnect.contains("response_abort"));
        assert!(!on_disconnect.contains("closed"));
    }

    #[test]
    fn same_turn_tie_exits_without_post_cancel_output_or_duplicate_release() {
        let repaired = telefunc_buggy_graph().with_added_event_and_clauses(
            &[ev("cancelled_promise", EventRole::Race)],
            &[cl("r1", &["disconnect"], "cancelled_promise"), cl("r2", &["cancelled_promise"], "race_winner")],
        );
        // Both `cancel` and `update` arrive in the same turn.
        let tie = repaired.solve_lfp(&["cancel", "update"]);
        assert!(tie.contains("cancelled_promise"));
        assert!(tie.contains("wrapped_next"));
        assert!(tie.contains("release"));
        assert!(tie.contains("closed"));
        // `finally-releases-hold` (c13) fires at most once in the fixed-point firing list.
        let release_fires = tie.fired_clauses.iter().filter(|id| id.as_str() == "c13").count();
        assert_eq!(release_fires, 1);
    }

    #[test]
    fn cancellation_before_pull_reaches_closed_immediately() {
        let g = telefunc_buggy_graph().with_added_event_and_clauses(
            &[ev("disconnect_before_pull", EventRole::Trigger)],
            &[cl("pre", &["disconnect_before_pull"], "loop_exit")],
        );
        let pre = g.solve_lfp(&["disconnect_before_pull"]);
        assert!(pre.contains("loop_exit"));
        assert!(pre.contains("release"));
        assert!(pre.contains("closed"));
        // `closed` fires directly from `disconnect_before_pull -> loop_exit -> finally_block -> release`
        // without depending on `wrapped_next` or `race_winner`.
        let closed_pos = pre.order.iter().position(|e| e == "closed").unwrap();
        let next_pos = pre.order.iter().position(|e| e == "wrapped_next").unwrap();
        assert!(closed_pos < next_pos, "expected closed before wrapped_next: {:?}", pre.order);
    }

    #[test]
    fn duplicate_cancellation_preserves_single_release() {
        let repaired = telefunc_buggy_graph().with_added_event_and_clauses(
            &[ev("cancelled_promise", EventRole::Race)],
            &[cl("r1", &["disconnect"], "cancelled_promise"), cl("r2", &["cancelled_promise"], "race_winner")],
        );
        // Both sink cancel and AbortSignal abort fire.
        let dup = repaired.solve_lfp(&["cancel", "abort"]);
        assert!(dup.contains("release"));
        assert!(dup.contains("closed"));
        let release_fires = dup.fired_clauses.iter().filter(|id| id.as_str() == "c13").count();
        assert_eq!(release_fires, 1);
    }

    #[test]
    fn interruptible_iterator_reaches_closed_on_disconnect() {
        let g = HornGraph::from_ir(
            &[
                ev("cancel", EventRole::Trigger),
                ev("disconnect", EventRole::Trigger),
                ev("pull_settled", EventRole::Wait),
                ev("race_winner", EventRole::Race),
                ev("loop_exit", EventRole::Unwind),
                ev("finally_block", EventRole::Unwind),
                ev("release", EventRole::Release),
                ev("closed", EventRole::Closed),
            ],
            &[
                cl("c1", &["cancel"], "disconnect"),
                cl("c2", &["disconnect"], "pull_settled"),
                cl("c3", &["pull_settled"], "race_winner"),
                cl("c4", &["race_winner"], "loop_exit"),
                cl("c5", &["loop_exit"], "finally_block"),
                cl("c6", &["finally_block"], "release"),
                cl("c7", &["release"], "closed"),
            ],
        );
        let lfp = g.solve_lfp(&["cancel"]);
        assert!(lfp.contains("pull_settled"));
        assert!(lfp.contains("release"));
        assert!(lfp.contains("closed"));
        assert!(g.extract_blocked_cycle(&lfp, "closed").is_none());
    }
}
