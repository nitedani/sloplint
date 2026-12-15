//! Slot identity, collection elements and control dependencies across linked calls.

use super::StudySite;
pub(super) use super::order_flow::{digests, functions, name};
use crate::finding::Span;
use crate::flow::{
    interp::Cx,
    observe::{self, ResolvedTarget},
};
use crate::model::{AllocKind, BinOp, CalleeRef, Cmp, Const, FlowBody, FunctionId, Key, Local, Op, Piece, Program, Slot, Term, Test, UnOp};
use crate::program::places::{Body, Place, Root, Selector};
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Value = usize;
pub(super) const UNKNOWN: Value = 0;

#[derive(Clone, Copy, Debug)]
pub(super) struct Origin {
    pub id: FunctionId,
    pub span: Span,
}

impl Origin {
    pub fn function(p: &Program, id: FunctionId) -> Self {
        Self { id, span: p.function(id).span }
    }

    pub fn source(self, p: &Program) -> &str {
        p.snapshot.text(p.function_path(self.id)).and_then(|s| s.get(self.span.start as usize..self.span.end as usize)).unwrap_or_default()
    }

    pub fn site(self, p: &Program, label: &str) -> StudySite {
        let excerpt = self.source(p).split_whitespace().collect::<Vec<_>>().join(" ").chars().take(180).collect();
        StudySite {
            path: p.function_path(self.id).to_string(),
            line: self.span.line,
            column: self.span.column,
            label: label.into(),
            excerpt,
        }
    }
}

#[derive(Debug)]
pub(super) enum Kind<'p> {
    Unknown,
    Undefined,
    Input(Local),
    This,
    Outer(Place),
    Global(&'p str),
    Closure(FunctionId),
    Bool(bool),
    Number(f64),
    Text(&'p str),
    Object(AllocKind),
    Field(Value, &'p str),
    Index(Value, Value),
    Element(Value),
    Unary(UnOp, Value),
    Binary(BinOp, Value, Value),
    Choice(Value, Value, Value),
    Parts(Vec<Value>),
    Call(usize),
}

#[derive(Debug)]
pub(super) struct Call<'p> {
    pub name: &'p str,
    pub callee: Value,
    pub receiver: Value,
    pub args: Vec<Value>,
    pub target: ResolvedTarget<'p>,
    pub result: Value,
    pub returned: Option<Value>,
    pub guard: Value,
    pub at: Origin,
    pub callback_result: Option<Value>,
}

#[derive(Debug)]
pub(super) struct Write {
    pub position: usize,
    pub cell: Value,
    pub value: Value,
    pub guard: Value,
    pub at: Origin,
}

#[derive(Clone)]
struct State {
    locals: Vec<Value>,
    guard: Value,
}

pub(super) struct Trace<'p> {
    pub p: &'p Program,
    pub root: FunctionId,
    pub values: Vec<Kind<'p>>,
    pub origins: Vec<Origin>,
    pub names: BTreeMap<Value, &'p str>,
    pub writes: Vec<Write>,
    pub updates: Vec<Write>,
    pub loops: BTreeSet<Value>,
    pub first_guards: BTreeMap<Value, Value>,
    pub calls: Vec<Call<'p>>,
    pub branches: Vec<(Value, Origin)>,
    pub exits: Vec<Value>,
    pub returns: Vec<(Value, Value)>,
    pub spreads: Vec<(Value, Value, Origin)>,
    pub incomplete: bool,
    fields: BTreeMap<(Value, &'p str), Value>,
    outer: BTreeMap<Place, Value>,
    active: BTreeSet<FunctionId>,
    visits: usize,
}

impl<'p> Trace<'p> {
    pub fn new(p: &'p Program, root: FunctionId) -> Self {
        let mut tr = Self {
            p,
            root,
            values: vec![Kind::Unknown],
            origins: vec![Origin::function(p, root)],
            names: BTreeMap::new(),
            writes: vec![],
            updates: vec![],
            loops: BTreeSet::new(),
            first_guards: BTreeMap::new(),
            calls: vec![],
            branches: vec![],
            exits: vec![],
            returns: vec![],
            spreads: vec![],
            incomplete: false,
            fields: BTreeMap::new(),
            outer: BTreeMap::new(),
            active: BTreeSet::new(),
            visits: 0,
        };
        tr.invoke(root, UNKNOWN, &[], UNKNOWN);
        tr
    }

    fn node(&mut self, at: Origin, kind: Kind<'p>) -> Value {
        let id = self.values.len();
        self.values.push(kind);
        self.origins.push(at);
        id
    }

    pub fn site(&self, v: Value, label: &str) -> StudySite {
        self.origins[v].site(self.p, label)
    }

    pub fn path(&self, mut v: Value) -> Option<Vec<String>> {
        let mut path = vec![];
        loop {
            let name = match &self.values[v] {
                Kind::This => "this",
                Kind::Outer(Place(_, Selector::Field(name))) => name,
                Kind::Outer(_) | Kind::Input(_) => self.names.get(&v)?,
                Kind::Field(base, key) => {
                    path.push((*key).to_owned());
                    v = *base;
                    continue;
                }
                _ => return None,
            };
            path.push(name.to_string());
            path.reverse();
            return Some(path);
        }
    }

    pub fn same_slot(&self, a: Value, b: Value) -> bool {
        a == b
            || matches!((&self.values[a], &self.values[b]),
            (Kind::Index(x,i), Kind::Index(y,j)) if x == y && i == j && *i != UNKNOWN)
    }

    pub fn alternatives(&self, v: Value) -> Vec<Value> {
        let mut pending = vec![v];
        let mut seen = BTreeSet::new();
        let mut result = vec![];
        while let Some(v) = pending.pop() {
            if !seen.insert(v) {
                continue;
            }
            if let Kind::Choice(_, a, b) = self.values[v] {
                pending.extend([a, b]);
            } else {
                result.push(v)
            }
        }
        result
    }

    // Follow the returned value of a linked helper, excluding arguments it discarded.
    pub fn dependencies(&self, v: Value) -> BTreeSet<Value> {
        self.dependencies_without(v, UNKNOWN)
    }

    pub fn dependencies_without(&self, v: Value, cut: Value) -> BTreeSet<Value> {
        let mut seen = BTreeSet::new();
        let mut stack = vec![v];
        while let Some(v) = stack.pop() {
            if v == UNKNOWN || v == cut || !seen.insert(v) {
                continue;
            }
            match &self.values[v] {
                Kind::Field(a, _) | Kind::Unary(_, a) | Kind::Element(a) => stack.push(*a),
                Kind::Index(a, b) | Kind::Binary(_, a, b) => stack.extend([*a, *b]),
                Kind::Choice(g, a, b) => stack.extend([*g, *a, *b]),
                Kind::Parts(parts) => stack.extend(parts),
                Kind::Call(i) => {
                    let c = &self.calls[*i];
                    stack.push(c.receiver);
                    stack.extend(&c.args);
                    stack.extend(c.callback_result);
                }
                Kind::Object(_) => {
                    for w in &self.writes {
                        if matches!(self.values[w.cell], Kind::Field(base, _) | Kind::Index(base, _) if base == v) {
                            stack.extend([w.value, w.guard]);
                        }
                    }
                    stack.extend(self.spreads.iter().filter(|(to, ..)| *to == v).map(|&(_, from, _)| from));
                    for c in &self.calls {
                        if c.receiver == v && matches!(c.name, "push" | "unshift" | "add" | "set" | "splice") {
                            stack.extend(&c.args);
                            stack.push(c.guard);
                        }
                    }
                }
                _ => {}
            }
        }
        seen
    }

    pub fn collection(&self, mut v: Value) -> Value {
        loop {
            match self.values[v] {
                Kind::Call(i) => {
                    let c = &self.calls[i];
                    match (c.name, c.target) {
                        ("entries" | "keys" | "values", _) => v = c.receiver,
                        ("from", _) if matches!(self.values[c.receiver], Kind::Global("Array")) => {
                            v = c.args.first().copied().unwrap_or(UNKNOWN)
                        }
                        (_, ResolvedTarget::Global { name: "Set" | "Map", constructor: true }) => {
                            v = c.args.first().copied().unwrap_or(UNKNOWN)
                        }
                        _ => break,
                    }
                }
                Kind::Object(AllocKind::Array) => {
                    let Some(&(_, from, _)) = self.spreads.iter().find(|&&(to, from, _)| to == v && from < v) else { break };
                    v = from;
                }
                _ => break,
            }
        }
        v
    }

    fn cell(&mut self, at: Origin, cx: &Cx<'p>, locals: &[Value], base: Local, key: &Key) -> Value {
        let base = locals[base as usize];
        let index = match *key {
            Key::Static(k) => {
                let key = cx.atom(k);
                if let Some(&cell) = self.fields.get(&(base, key)) {
                    return cell;
                }
                let cell = self.node(at, Kind::Field(base, key));
                self.fields.insert((base, key), cell);
                return cell;
            }
            Key::Index(i) => self.node(at, Kind::Number(f64::from(i))),
            Key::Dynamic(i) => locals[i as usize],
        };
        self.node(at, Kind::Index(base, index))
    }

    fn outer(&mut self, cx: &Cx<'p>, at: Origin, slot: &Slot) -> Value {
        if let Slot::Global(a) = *slot {
            return self.node(at, Kind::Global(cx.atom(a)));
        }
        let Some(place) = Place::binding(self.p, cx.file, slot, None) else { return self.node(at, Kind::Unknown) };
        if let Some(&v) = self.outer.get(&place) {
            return v;
        }
        let v = self.node(at, Kind::Outer(place.clone()));
        if let Place(Root::Closure(id, _), Selector::Captured(l)) = place
            && let Some(a) = Body::Function(id).flow(self.p).and_then(|b| b.locals[l as usize].name)
        {
            self.names.insert(v, cx.atom(a));
        }
        self.outer.insert(place, v);
        v
    }

    fn join(&mut self, at: Origin, guard: Value, a: Value, b: Value) -> Value {
        if a == b || b == UNKNOWN {
            return a;
        }
        if a == UNKNOWN {
            return b;
        }
        self.node(at, Kind::Choice(guard, a, b))
    }

    fn invoke(&mut self, id: FunctionId, receiver: Value, args: &[Value], inherited: Value) -> Option<Value> {
        let cx = Cx::new(self.p, &self.p.summaries, id)?;
        let body = cx.body;
        if body.opaque || body.order.is_empty() || self.active.contains(&id) {
            return None;
        }
        if self.active.len() >= 16 || self.visits >= 96 {
            self.incomplete = true;
            return None;
        }
        self.visits += 1;
        self.active.insert(id);
        let at = Origin::function(self.p, id);
        let mut locals = vec![UNKNOWN; body.locals.len()];
        for i in 0..=body.this() {
            let v = if i == body.this() {
                if receiver != UNKNOWN { receiver } else { self.node(at, Kind::This) }
            } else {
                args.get(i as usize).copied().unwrap_or_else(|| self.node(at, Kind::Input(i)))
            };
            locals[i as usize] = v;
            self.bind(&cx, i, v);
        }
        let joins = branch_joins(body);
        let mut resume = vec![None; body.blocks.len()];
        let mut incoming = vec![None; body.blocks.len()];
        incoming[0] = Some(State { locals, guard: inherited });
        let mut result = None;
        let mut return_guard = UNKNOWN;
        for &(block, loop_head) in &body.order {
            let block = block as usize;
            let Some(mut state) = incoming[block].take() else { continue };
            if let Some(g) = resume[block] {
                state.guard = g
            }
            let b = &body.blocks[block];
            for index in b.ops.clone() {
                let at = Origin { id, span: body.spans[index as usize] };
                let op = &body.ops[index as usize];
                let v = self.transfer(&cx, index, at, &state);
                if let Some(l) = op.defines() {
                    let previous = state.locals[l as usize];
                    if previous != UNKNOWN && previous != v && body.locals[l as usize].name.is_some() {
                        self.updates.push(Write { position: self.values.len(), cell: previous, value: v, guard: state.guard, at });
                    }
                    state.locals[l as usize] = v;
                    self.bind(&cx, l, v);
                }
            }
            let at = Origin { id, span: b.span };
            let mut successors = vec![];
            if matches!(b.term, Term::Return(_) | Term::Throw(_)) {
                self.exits.push(state.guard);
            }
            match b.term {
                Term::Return(Some(l)) => {
                    let v = state.locals[l as usize];
                    if id == self.root {
                        self.returns.push((v, state.guard));
                    }
                    let joined = self.join(at, state.guard, result.unwrap_or(UNKNOWN), v);
                    if result.is_some() && Some(joined) != result && joined != v {
                        self.first_guards.insert(joined, return_guard);
                    }
                    result = Some(joined);
                    return_guard = state.guard;
                }
                Term::Branch { on, ref test, then, otherwise } => {
                    let a = state.locals[on as usize];
                    let condition = match *test {
                        Test::Call(i) => body.ops[i as usize].defines().map_or(a, |l| state.locals[l as usize]),
                        Test::Eq { other, strict } => {
                            self.node(at, Kind::Binary(if strict { BinOp::StrictEq } else { BinOp::Eq }, a, state.locals[other as usize]))
                        }
                        Test::Undefined => {
                            let absent = self.node(at, Kind::Undefined);
                            self.node(at, Kind::Binary(BinOp::StrictEq, a, absent))
                        }
                        Test::InstanceOf(class) => self.node(at, Kind::Binary(BinOp::InstanceOf, a, state.locals[class as usize])),
                        Test::In { key } => self.node(at, Kind::Binary(BinOp::In, state.locals[key as usize], a)),
                        Test::Compare(cmp, other) => {
                            let op = match cmp {
                                Cmp::Lt => BinOp::Lt,
                                Cmp::Le => BinOp::Le,
                                Cmp::Gt => BinOp::Gt,
                                Cmp::Ge => BinOp::Ge,
                            };
                            self.node(at, Kind::Binary(op, a, state.locals[other as usize]))
                        }
                        _ => a,
                    };
                    if loop_head {
                        self.loops.insert(condition);
                    }
                    self.branches.push((condition, at));
                    if let Some(join) = joins[block] {
                        resume[join].get_or_insert(state.guard);
                    }
                    let no = self.node(at, Kind::Unary(UnOp::Not, condition));
                    for (to, g) in [(then, condition), (otherwise, no)] {
                        let guard = if state.guard == UNKNOWN { g } else { self.node(at, Kind::Parts(vec![state.guard, g])) };
                        successors.push((to, guard));
                    }
                }
                Term::Goto(to) => successors.push((to, state.guard)),
                _ => {}
            }
            for (to, g) in successors {
                let target = &mut incoming[to as usize];
                if let Some(other) = target {
                    for (v, &next) in other.locals.iter_mut().zip(&state.locals) {
                        let joined = self.join(at, g, *v, next);
                        if joined != *v && joined != next {
                            self.first_guards.insert(joined, other.guard);
                        }
                        *v = joined;
                    }
                    other.guard = self.join(at, UNKNOWN, other.guard, g);
                } else {
                    *target = Some(State { guard: g, locals: state.locals.clone() });
                }
            }
        }
        self.active.remove(&id);
        result
    }

    fn bind(&mut self, cx: &Cx<'p>, local: Local, v: Value) {
        let info = &cx.body.locals[local as usize];
        if info.captured {
            self.outer.insert(Place(Root::Closure(cx.id, None), Selector::Captured(local)), v);
        }
        if cx.id == self.root
            && let Some(a) = info.name
        {
            self.names.insert(v, cx.atom(a));
        }
    }

    fn transfer(&mut self, cx: &Cx<'p>, index: u32, at: Origin, state: &State) -> Value {
        let get = |l: Local| state.locals[l as usize];
        let guard = state.guard;
        let kind = match &cx.body.ops[index as usize] {
            Op::Copy { from, .. } | Op::Assert { from, .. } => return get(*from),
            Op::Await { of, .. } => return get(*of),
            Op::Const { value: Const::Undefined, .. } => Kind::Undefined,
            Op::Const { value: Const::String(a), .. } => Kind::Text(cx.atom(*a)),
            Op::Const { value: Const::Bool(b), .. } => Kind::Bool(*b),
            Op::Const { value: Const::Number(n), .. } => Kind::Number(*n),
            Op::Alloc { kind, .. } => Kind::Object(*kind),
            Op::Closure { function, .. } => Kind::Closure(self.p.functions_of(cx.file).start + function),
            Op::LoadOuter { slot, .. } => return self.outer(cx, at, slot),
            Op::StoreOuter { slot, from } => {
                let cell = self.outer(cx, at, slot);
                self.writes.push(Write { position: self.values.len(), cell, value: get(*from), guard, at });
                return UNKNOWN;
            }
            Op::Load { base, key, .. } => {
                let cell = self.cell(at, cx, &state.locals, *base, key);
                if matches!(self.values[get(*base)], Kind::Object(_))
                    && let Some(w) = self.writes.iter().rfind(|w| w.cell == cell)
                {
                    return w.value;
                }
                return cell;
            }
            Op::Store { base, key, from } => {
                let cell = self.cell(at, cx, &state.locals, *base, key);
                self.writes.push(Write { position: self.values.len(), cell, value: get(*from), guard, at });
                return UNKNOWN;
            }
            Op::Spread { to, from, .. } => {
                self.spreads.push((get(*to), get(*from), at));
                return get(*to);
            }
            Op::Iterate { of, .. } => Kind::Element(get(*of)),
            Op::Unary { op, a, .. } => Kind::Unary(*op, get(*a)),
            Op::Binary { op, a, b, .. } => Kind::Binary(*op, get(*a), get(*b)),
            Op::Concat { parts, .. } => Kind::Parts(
                parts
                    .iter()
                    .map(|part| match part {
                        Piece::Text(t) => self.node(at, Kind::Text(cx.atom(*t))),
                        Piece::Hole(h) => get(*h),
                    })
                    .collect(),
            ),
            Op::Call { callee, this, args, new, .. } => {
                let receiver = this.map_or(UNKNOWN, get);
                let args: Vec<_> = args.iter().map(|a| get(a.value)).collect();
                let mut target = observe::target(cx, index);
                let name = match *callee {
                    CalleeRef::Site(i) => &*cx.function.calls[i as usize].name,
                    CalleeRef::Member { key } | CalleeRef::Global(key) => cx.atom(key),
                    CalleeRef::Value(l) => {
                        if let Some((&first, holes)) = args.split_first()
                            && matches!(self.values[first], Kind::Object(AllocKind::Array))
                            && self.origins[first].span == at.span
                        {
                            return self.tagged(at, holes);
                        }
                        if let Kind::Closure(id) = self.values[get(l)] {
                            target = ResolvedTarget::Function(id)
                        }
                        self.names.get(&get(l)).copied().unwrap_or_default()
                    }
                };
                let i = self.calls.len();
                let result = self.node(at, Kind::Call(i));
                self.calls.push(Call {
                    name,
                    callee: if let CalleeRef::Value(l) = callee { get(*l) } else { UNKNOWN },
                    receiver,
                    args: args.clone(),
                    target,
                    result,
                    returned: None,
                    callback_result: None,
                    guard,
                    at,
                });
                let returned = if let ResolvedTarget::Function(f) = target
                    && !new
                {
                    self.invoke(f, receiver, &args, guard)
                } else if name == "from"
                    && matches!(self.values[receiver], Kind::Global("Array"))
                    && let Some(&cb) = args.get(1)
                    && let Kind::Closure(f) = self.values[cb]
                {
                    self.calls[i].callback_result = self.invoke(f, UNKNOWN, &[], guard);
                    None
                } else if matches!(name, "forEach" | "every" | "some" | "find" | "findIndex" | "map" | "filter")
                    && let Some(&cb) = args.first()
                    && let Kind::Closure(f) = self.values[cb]
                {
                    let item = self.node(at, Kind::Element(receiver));
                    let callback = self.invoke(f, UNKNOWN, &[item], guard);
                    self.calls[i].callback_result = callback;
                    None
                } else {
                    None
                };
                self.calls[i].returned = returned;
                return returned.unwrap_or(result);
            }
            _ => Kind::Unknown,
        };
        self.node(at, kind)
    }

    // Only the literal gaps of a tagged template are absent from its lowered arguments.
    fn tagged(&mut self, at: Origin, holes: &[Value]) -> Value {
        let Some((_, tail)) = at.source(self.p).split_once('`') else { return UNKNOWN };
        let Some(mut tail) = tail.strip_suffix('`') else { return UNKNOWN };
        let mut parts = vec![];
        for &hole in holes {
            let Some((text, after)) = tail.split_once("${") else { return UNKNOWN };
            let Some((expr, rest)) = after.split_once('}') else { return UNKNOWN };
            if expr.contains('{') {
                self.incomplete = true;
                return UNKNOWN;
            }
            parts.push(self.node(at, Kind::Text(text)));
            parts.push(hole);
            tail = rest;
        }
        parts.push(self.node(at, Kind::Text(tail)));
        self.node(at, Kind::Parts(parts))
    }
}

// Drop guards at the first common successor, keeping early-return guards on the surviving path.
fn branch_joins(body: &FlowBody) -> Vec<Option<usize>> {
    let exit = body.order.len();
    let mut rank = vec![exit; body.blocks.len()];
    let mut next = vec![exit; exit];
    let mut joins = vec![None; body.blocks.len()];
    for (i, &(block, _)) in body.order.iter().enumerate().rev() {
        let mut successors = body.successors(block).map(|id| rank[id as usize]);
        let mut a = successors.next().unwrap_or(exit);
        if let Some(mut b) = successors.next() {
            while a != b {
                if a < b { a = next[a] } else { b = next[b] }
            }
            if a != exit {
                joins[block as usize] = Some(body.order[a].0 as usize)
            }
        }
        next[i] = a;
        rank[block as usize] = i;
    }
    joins
}

// Collect calling contexts as well as definitions: arguments can identify the shared table or queue.
pub(super) fn callers(p: &Program, mut seed: impl FnMut(FunctionId, &FlowBody) -> bool) -> BTreeSet<FunctionId> {
    let mut pending = vec![];
    let mut incoming = BTreeMap::<_, Vec<_>>::new();
    for (id, body) in functions(p) {
        if seed(id, body) {
            pending.push(id);
        }
        for &target in p.calls.targets[id].iter().flatten() {
            incoming.entry(target).or_default().push(id);
        }
        let facts = &p.files[p.calls.functions[id].0];
        let mut cx = None;
        for (i, op) in body.ops.iter().enumerate() {
            let span = body.spans[i];
            if matches!(op, Op::Call { this: Some(_), .. })
                && facts.oracle_types.get(&(span.start, span.end)).is_some_and(|ty| ty.callee.is_some())
                && let Some(cx) = cx.get_or_insert_with(|| Cx::new(p, &p.summaries, id))
                && let ResolvedTarget::Function(target) = observe::target(cx, i as u32)
            {
                incoming.entry(target).or_default().push(id);
            }
        }
    }
    let mut result = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if result.insert(id)
            && let Some(users) = incoming.remove(&id)
        {
            pending.extend(users);
        }
    }
    result
}

impl<'p> Trace<'p> {
    pub fn integer(&self, v: Value) -> Option<i32> {
        match self.values[v] {
            Kind::Number(n) if f64::from(n as i32) == n => Some(n as i32),
            Kind::Unary(UnOp::Neg, a) => self.integer(a)?.checked_neg(),
            _ => None,
        }
    }

    pub fn field(&self, v: Value, base: Value) -> Option<&'p str> {
        if let Kind::Field(b, key) = self.values[v]
            && b == base
        {
            Some(key)
        } else {
            None
        }
    }

    pub fn properties(&self, object: Value) -> BTreeMap<&'p str, Value> {
        self.writes.iter().filter_map(|w| Some((self.field(w.cell, object)?, w.value))).collect()
    }

    pub fn terms(&self, guard: Value) -> Vec<Value> {
        let mut pending = vec![guard];
        let mut terms = vec![];
        while let Some(v) = pending.pop() {
            if let Kind::Parts(parts) = &self.values[v] {
                pending.extend(parts);
            } else if v != UNKNOWN {
                terms.push(v);
            }
        }
        terms
    }

    pub fn ascending(&self, v: Value) -> Option<(Value, Value)> {
        match self.values[v] {
            Kind::Binary(BinOp::Lt, a, b) | Kind::Binary(BinOp::Gt, b, a) => Some((a, b)),
            _ => None,
        }
    }

    pub fn returned_closures(&mut self) {
        let mut closures = BTreeSet::new();
        for &(value, _) in &self.returns {
            for v in std::iter::once(value).chain(self.properties(value).into_values()) {
                if let Kind::Closure(id) = self.values[v] {
                    closures.insert(id);
                }
            }
        }
        for id in closures {
            self.invoke(id, UNKNOWN, &[], UNKNOWN);
        }
    }
}

pub(super) fn typed_array(name: &str) -> bool {
    matches!(
        name,
        "Uint8Array"
            | "Int8Array"
            | "Uint8ClampedArray"
            | "Int16Array"
            | "Uint16Array"
            | "Int32Array"
            | "Uint32Array"
            | "Float16Array"
            | "Float32Array"
            | "Float64Array"
            | "BigInt64Array"
            | "BigUint64Array"
    )
}
