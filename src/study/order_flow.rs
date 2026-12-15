//! Call paths, storage versions and the guards that reach each handoff.

use super::StudySite;
use crate::flow::{
    interp::Cx,
    observe::{self, ResolvedTarget},
    promises,
    query::Def,
};
use crate::model::{
    BinOp, BlockId, CalleeRef, Const, FileId, FileKind, FlowBody, FunctionId, Key, Local, Op, Program, Slot, Term, Test, TypeRef, UnOp,
};
use crate::program::places::{Body, Place};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

pub(super) fn functions(p: &Program) -> impl Iterator<Item = (FunctionId, &FlowBody)> {
    const EXCLUDED: &[&str] = &[
        "fixtures",
        "__fixtures__",
        "snapshots",
        "__snapshots__",
        "codegen",
        "generated",
        "__generated__",
        "mocks",
        "__mocks__",
        "__tests__",
    ];
    p.calls.functions.iter().enumerate().filter_map(|(id, &(file, index))| {
        let facts = &p.files[file];
        let body = facts.flows.get(index)?.as_ref()?;
        (facts.kind == FileKind::Source && facts.parsed && !body.opaque && !facts.path.as_str().split('/').any(|s| EXCLUDED.contains(&s)))
            .then_some((id, body))
    })
}

pub(super) fn name(p: &Program, id: FunctionId) -> &str {
    let f = p.function(id);
    f.name.as_deref().unwrap_or(&f.anchor)
}

pub(super) fn digests(p: &Program, sites: &[StudySite]) -> Vec<(String, String)> {
    sites
        .iter()
        .map(|s| &s.path)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|path| {
            let text = p.snapshot.text(&crate::model::RepoPath::new(path.clone())).expect("lowered source");
            (path.clone(), format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes())))
        })
        .collect()
}

pub(super) type Value = usize;
pub(super) type Class = (FileId, usize);

pub(super) fn methods(p: &Program, (file, index): Class) -> impl Iterator<Item = FunctionId> + '_ {
    p.functions_of(file).filter(move |&id| p.function(id).class.as_ref() == Some(&p.files[file].types[index].name))
}

fn annotated_class(p: &Program, file: FileId, ty: &str) -> Option<Class> {
    let facts = &p.files[file];
    let import = facts.member_reads.iter().find(|r| r.receiver.name == ty).and_then(|r| r.receiver.import.clone()).or_else(|| {
        facts.imports.iter().enumerate().find_map(|(i, import)| {
            let crate::model::Uses::Names(names) = &import.uses else { return None };
            names.iter().any(|n| n.name == ty).then(|| (i, ty.to_owned()))
        })
    });
    p.linker().type_decl(file, &TypeRef { name: ty.into(), import })
}

fn method(p: &Program, mut class: Class, key: &str) -> Option<FunctionId> {
    let mut seen = BTreeSet::new();
    while seen.insert(class) {
        if let Some(id) = methods(p, class).find(|&id| name(p, id) == key) {
            return Some(id);
        }
        class = p.linker().type_decl(class.0, p.files[class.0].types[class.1].extends.first()?)?;
    }
    None
}

pub(super) fn declaring_class(p: &Program, id: FunctionId) -> Option<Class> {
    let file = p.calls.functions[id].0;
    let class = p.function(id).class.as_ref()?;
    p.linker().type_decl(file, &TypeRef { name: class.clone(), import: None })
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Kind<'p> {
    Unknown,
    Binding(FunctionId, Local),
    Global(&'p str),
    Field(Value, &'p str),
    Read { cell: Value, source: Value, base: Option<Value>, at: usize },
    Bool(bool),
    One,
    Zero,
    Array(Option<usize>),
    Indexed(Value, Value),
    Element(Value),
    Spread(Value),
    Text(&'p str),
    Not(Value),
    BitNot(Value),
    Binary(BinOp, Value, Value),
    Closure(FunctionId),
    Call(usize),
    Choice(Value, Value),
}

#[derive(Clone, Debug)]
pub(super) struct Call<'p> {
    pub name: &'p str,
    pub receiver: Option<Value>,
    pub callee: Option<Value>,
    pub args: Vec<Value>,
    pub target: Option<FunctionId>,
    pub new: bool,
    pub result: Value,
    pub end: usize,
    pub returned: Option<Value>,
    pub binding: ResolvedTarget<'p>,
}

#[derive(Clone, Debug)]
pub(super) enum Action<'p> {
    Call(Call<'p>),
    Write { cell: Value, value: Value },
    Suspend,
    Await(Value),
    Delete(Value),
    Branch { value: Value, then: BlockId, otherwise: BlockId },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Point {
    id: FunctionId,
    block: BlockId,
    at: u32,
}

#[derive(Clone, Debug)]
pub(super) struct Event<'p> {
    pub action: Action<'p>,
    pub guards: Vec<(Value, bool)>,
    path: Vec<Point>,
}

impl<'p> Event<'p> {
    pub fn block(&self) -> BlockId {
        self.path.last().unwrap().block
    }

    pub fn root_block(&self) -> BlockId {
        self.path[0].block
    }

    pub fn depth(&self) -> usize {
        self.path.len() - 1
    }

    pub fn id(&self) -> FunctionId {
        self.path.last().unwrap().id
    }

    pub fn site(&self, p: &Program, label: impl Into<String>) -> StudySite {
        Self::point_site(self.path.last().unwrap(), p, label)
    }

    pub fn root_site(&self, p: &Program, label: impl Into<String>) -> StudySite {
        Self::point_site(&self.path[0], p, label)
    }

    fn point_site(point: &Point, p: &Program, label: impl Into<String>) -> StudySite {
        let path = p.function_path(point.id);
        let body = Body::Function(point.id).flow(p).unwrap();
        let block = &body.blocks[point.block as usize];
        let span = if point.at == block.ops.end { block.span } else { body.spans[point.at as usize] };
        let text = p.snapshot.text(path).expect("lowered source");
        let excerpt = text
            .get(span.start as usize..span.end as usize)
            .unwrap_or_default()
            .lines()
            .next()
            .unwrap_or_default()
            .trim()
            .chars()
            .take(120)
            .collect();
        StudySite { path: path.to_string(), line: span.line, column: span.column, excerpt, label: label.into() }
    }

    pub fn call(&self) -> Option<&Call<'p>> {
        if let Action::Call(c) = &self.action { Some(c) } else { None }
    }

    // Lowering duplicates finally blocks on the normal and exceptional continuations.
    pub fn unwinds_through(&self, p: &Program, cleanup: &Self) -> bool {
        let Some((cut, stop)) = self.path.iter().zip(&cleanup.path).find(|(a, b)| a != b) else { return false };
        if cut.id != stop.id {
            return false;
        }
        let b = Body::Function(cut.id).flow(p).unwrap();
        let Some(handler) = b.blocks[cut.block as usize].unwind else { return false };
        b.block_ops(handler).any(|(i, _)| b.spans[i as usize] == b.spans[stop.at as usize])
    }
}

#[derive(Debug)]
pub(super) struct Run {
    pub events: Range<usize>,
    pub result: Option<Value>,
}

#[derive(Clone)]
pub(super) struct Trace<'p> {
    pub p: &'p Program,
    pub events: Vec<Event<'p>>,
    pub values: Vec<Kind<'p>>,
    pub classes: BTreeMap<Value, Class>,
    members: BTreeMap<Value, Value>,
    pub incomplete: bool,
    fields: BTreeMap<(Value, &'p str), Value>,
    bindings: BTreeMap<(FunctionId, Local), Value>,
    outer: BTreeMap<Place, Value>,
    versions: BTreeMap<Value, Value>,
    active: BTreeSet<FunctionId>,
    expand_async: bool,
    elements: BTreeMap<Value, Vec<Value>>,
    path: Vec<Point>,
    guards: Vec<(Value, bool)>,
}

impl<'p> Trace<'p> {
    pub fn new(p: &'p Program) -> Self {
        Self {
            p,
            events: vec![],
            values: vec![],
            classes: BTreeMap::new(),
            members: BTreeMap::new(),
            incomplete: false,
            fields: BTreeMap::new(),
            bindings: BTreeMap::new(),
            outer: BTreeMap::new(),
            versions: BTreeMap::new(),
            active: BTreeSet::new(),
            expand_async: false,
            elements: BTreeMap::new(),
            path: vec![],
            guards: vec![],
        }
    }

    // Protocols that reason about joins need the callee body and the promise returned to the caller.
    pub fn expanded(p: &'p Program) -> Self {
        Self { expand_async: true, ..Self::new(p) }
    }

    pub fn instance(&mut self, class: Class) -> Value {
        let v = self.fresh(Kind::Unknown);
        self.classes.insert(v, class);
        v
    }

    pub fn elements(&self, v: Value) -> &[Value] {
        self.elements.get(&self.resolve(v)).map_or(&[], Vec::as_slice)
    }

    pub fn awaits(&self, range: Range<usize>) -> impl Iterator<Item = (usize, Value)> + '_ {
        range.filter_map(|i| match self.events[i].action {
            Action::Await(v) => Some((i, v)),
            _ => None,
        })
    }

    fn fresh(&mut self, kind: Kind<'p>) -> Value {
        let id = self.values.len();
        self.values.push(kind);
        id
    }

    pub fn resolve(&self, mut v: Value) -> Value {
        while let Kind::Read { source, .. } = self.values[v] {
            v = source;
        }
        v
    }

    pub fn cell(&self, v: Value) -> Value {
        if let Kind::Read { cell, .. } = self.values[v] { cell } else { v }
    }

    pub fn closure(&self, v: Value) -> Option<FunctionId> {
        match self.values[self.resolve(v)] {
            Kind::Closure(id) => Some(id),
            _ => None,
        }
    }

    pub fn label(&self, v: Value) -> &'p str {
        match self.values[self.cell(v)] {
            Kind::Binding(id, l) => {
                let file = &self.p.files[self.p.calls.functions[id].0];
                Body::Function(id).flow(self.p).unwrap().locals[l as usize].name.map_or("callback", |a| &file.atoms[a as usize])
            }
            Kind::Field(_, k) | Kind::Global(k) => k,
            Kind::Closure(id) => name(self.p, id),
            _ => "value",
        }
    }

    pub fn bool_value(&self, v: Value) -> Option<bool> {
        match self.values[self.resolve(v)] {
            Kind::Bool(b) => Some(b),
            Kind::Not(a) => Some(!self.bool_value(a)?),
            _ => None,
        }
    }

    pub fn calls(&self, range: Range<usize>) -> impl Iterator<Item = (usize, &Call<'p>)> {
        range.filter_map(|i| Some((i, self.events[i].call()?)))
    }

    pub fn writes(&self, range: Range<usize>) -> impl DoubleEndedIterator<Item = (usize, Value, Value)> + '_ {
        range.filter_map(|i| match self.events[i].action {
            Action::Write { cell, value } => Some((i, cell, value)),
            _ => None,
        })
    }

    fn field(&mut self, base: Value, key: &'p str) -> Value {
        if let Some(&v) = self.fields.get(&(base, key)) {
            return v;
        }
        let v = self.fresh(Kind::Field(base, key));
        self.fields.insert((base, key), v);
        if self.expand_async
            && let Some(&class) = self.classes.get(&base)
            && let Some(ctor) = method(self.p, class, "constructor")
            && let Some(param) = self.p.function(ctor).params.iter().find(|p| p.name.as_deref() == Some(key))
            && let Some(ty) = &param.type_text
            && let Some(field_class) = annotated_class(self.p, self.p.calls.functions[ctor].0, ty)
        {
            self.classes.insert(v, field_class);
        }
        v
    }

    fn binding(&mut self, id: FunctionId, local: Local) -> Value {
        if let Some(&v) = self.bindings.get(&(id, local)) {
            return v;
        }
        let v = self.fresh(Kind::Binding(id, local));
        self.bindings.insert((id, local), v);
        v
    }

    fn slot(&mut self, cx: &Cx<'p>, slot: &Slot) -> Value {
        match *slot {
            Slot::Captured { function, local } => return self.binding(self.p.functions_of(cx.file).start + function, local),
            Slot::Global(a) => return self.fresh(Kind::Global(cx.atom(a))),
            _ => {}
        }
        let Some(place) = Place::binding(self.p, cx.file, slot, None) else { return self.fresh(Kind::Unknown) };
        if let Some(&v) = self.outer.get(&place) {
            return v;
        }
        let v = self.fresh(Kind::Unknown);
        self.outer.insert(place, v);
        let reference = match *slot {
            Slot::Import { import, name } => TypeRef { name: cx.atom(name).into(), import: Some((import, cx.atom(name).into())) },
            Slot::Module(name) => TypeRef { name: cx.atom(name).into(), import: None },
            _ => unreachable!(),
        };
        if let Some(class) = self.p.linker().type_decl(cx.file, &reference) {
            self.classes.insert(v, class);
        }
        v
    }

    // A delayed assignment of an old read cannot refresh a snapshot.
    fn read(&mut self, cell: Value, base: Option<Value>) -> Value {
        let source = self.versions.get(&cell).copied().unwrap_or(cell);
        self.fresh(Kind::Read { cell, source, base, at: self.events.len() })
    }

    fn emit(&mut self, action: Action<'p>) -> usize {
        let index = self.events.len();
        self.events.push(Event { action, guards: self.guards.clone(), path: self.path.clone() });
        index
    }

    fn write(&mut self, cell: Value, value: Value) {
        self.emit(Action::Write { cell, value });
        self.versions.insert(cell, value);
    }

    pub fn run(&mut self, id: FunctionId, receiver: Option<Value>, args: &[Value]) -> Run {
        let start = self.events.len();
        let result = self.invoke(id, receiver, args);
        Run { events: start..self.events.len(), result }
    }

    fn invoke(&mut self, id: FunctionId, receiver: Option<Value>, args: &[Value]) -> Option<Value> {
        let cx = Cx::new(self.p, &self.p.summaries, id)?;
        if cx.body.opaque || cx.function.is_generator || !self.active.insert(id) {
            self.incomplete = true;
            return None;
        }
        let body = cx.body;
        let mut locals = Vec::with_capacity(body.locals.len());
        for i in 0..body.locals.len() as Local {
            let cell = self.fresh(Kind::Binding(id, i));
            if body.locals[i as usize].captured || i <= body.this() {
                self.bindings.insert((id, i), cell);
            }
            let arg = if i < body.this() {
                args.get(i as usize).copied()
            } else if i == body.this() {
                receiver
            } else {
                None
            };
            let v = arg.unwrap_or(cell);
            if arg.is_none()
                && let Some(ty) = cx.function.params.get(i as usize).and_then(|param| param.type_text.as_ref())
                && let Some(class) = annotated_class(self.p, cx.file, ty)
            {
                self.classes.insert(v, class);
            }
            if v != cell && (body.locals[i as usize].captured || i == body.this()) {
                self.versions.insert(cell, v);
            }
            locals.push(v);
        }
        if receiver.is_none()
            && self.expand_async
            && let Some(class) = declaring_class(self.p, id)
        {
            self.classes.insert(locals[body.this() as usize], class);
        }
        let entry = locals.clone();
        let mut defs = BTreeMap::new();
        let mut result = None;
        let mut reachable = BTreeSet::from([0]);
        for &(block, _) in &body.order {
            if !reachable.contains(&block) {
                continue;
            }
            reachable.extend(body.successors(block));
            for (at, op) in body.block_ops(block) {
                let point = Point { id, block, at };
                self.path.push(point);
                let before = self.guards.len();
                if matches!(op, Op::Call { .. } | Op::Store { .. } | Op::StoreOuter { .. } | Op::Delete { .. } | Op::Await { .. })
                    || op.defines().is_some_and(|l| body.locals[l as usize].captured)
                {
                    for g in observe::guards(&cx, at) {
                        let mut v = locals[g.on as usize];
                        let mut holds = g.holds;
                        match *g.test {
                            Test::Truthy => {
                                if let Kind::Not(a) = self.values[v] {
                                    v = a;
                                    holds = !holds;
                                }
                            }
                            Test::Call(i) => {
                                if let Op::Call { to, .. } = body.ops[i as usize] {
                                    v = locals[to as usize];
                                }
                            }
                            Test::Nullish | Test::Null | Test::Undefined if self.expand_async => holds = !holds,
                            Test::In { key } => v = self.fresh(Kind::Binary(BinOp::In, locals[key as usize], v)),
                            Test::Eq { other, .. } => v = self.fresh(Kind::Binary(BinOp::Eq, v, locals[other as usize])),
                            _ => {}
                        }
                        self.guards.push((v, holds));
                    }
                }
                for l in op.uses() {
                    if cx.defs[l as usize].is_none() && locals[l as usize] != entry[l as usize] {
                        let reaching = observe::reaching(&cx, l, at);
                        let values = reaching.into_iter().filter_map(|d| match d {
                            Def::Entry => Some(entry[l as usize]),
                            Def::Op(i) => defs.get(&i).copied(),
                        });
                        if let Some(v) = values.reduce(|a, b| if a == b { a } else { self.fresh(Kind::Choice(a, b)) }) {
                            locals[l as usize] = v;
                        }
                    }
                }
                let value = self.transfer(&cx, at, &locals);
                if let Some(to) = op.defines() {
                    let v = value.unwrap_or_else(|| self.fresh(Kind::Unknown));
                    locals[to as usize] = v;
                    defs.insert(at, v);
                    if body.locals[to as usize].captured || to < body.this() {
                        self.write(self.bindings[&(id, to)], v);
                    }
                }
                self.guards.truncate(before);
                self.path.pop();
            }
            if self.expand_async
                && let Term::Branch { on, ref test, then, otherwise } = body.blocks[block as usize].term
            {
                let mut value = locals[on as usize];
                if let Test::Call(i) = *test
                    && let Op::Call { to, .. } = body.ops[i as usize]
                {
                    value = locals[to as usize];
                }
                self.path.push(Point { id, block, at: body.blocks[block as usize].ops.end });
                self.emit(Action::Branch { value, then, otherwise });
                self.path.pop();
            }
            if let Term::Return(Some(l)) = body.blocks[block as usize].term {
                let v = locals[l as usize];
                result = Some(match result {
                    Some(prev) if prev != v => self.fresh(Kind::Choice(prev, v)),
                    _ => v,
                });
            }
        }
        self.active.remove(&id);
        result
    }

    fn transfer(&mut self, cx: &Cx<'p>, at: u32, locals: &[Value]) -> Option<Value> {
        let get = |l: Local| locals[l as usize];
        let kind = match cx.body.ops[at as usize] {
            Op::Const { value: Const::Bool(v), .. } => Kind::Bool(v),
            Op::Const { value: Const::Number(0.0), .. } => Kind::Zero,
            Op::Alloc { to, kind: crate::model::AllocKind::Array } if self.expand_async => {
                Kind::Array(cx.body.array_lengths.get(&to).copied())
            }
            Op::Const { value: Const::Number(1.0), .. } => Kind::One,
            Op::Const { value: Const::String(a), .. } => Kind::Text(cx.atom(a)),
            Op::Closure { function, .. } => Kind::Closure(self.p.functions_of(cx.file).start + function),
            Op::Copy { from, .. } | Op::Assert { from, .. } => return Some(get(from)),
            Op::Unary { op: UnOp::Not, a, .. } => Kind::Not(get(a)),
            Op::Unary { op: UnOp::BitNot, a, .. } => Kind::BitNot(get(a)),
            Op::Binary { op, a, b, .. } => Kind::Binary(op, get(a), get(b)),
            Op::LoadOuter { ref slot, to } => {
                if let Some(id) = promises::callback(cx, to) {
                    return Some(self.fresh(Kind::Closure(id)));
                }
                let cell = self.slot(cx, slot);
                return Some(self.read(cell, None));
            }
            Op::StoreOuter { ref slot, from } => {
                let cell = self.slot(cx, slot);
                self.write(cell, get(from));
                return None;
            }
            Op::Load { base, key: Key::Static(k), .. } => {
                let cell = self.field(self.resolve(get(base)), cx.atom(k));
                return Some(self.read(cell, Some(get(base))));
            }
            Op::Store { base, key: Key::Static(k), from } => {
                let cell = self.field(self.resolve(get(base)), cx.atom(k));
                self.write(cell, get(from));
                return None;
            }
            Op::Load { base, key: Key::Dynamic(k), .. } => Kind::Indexed(self.resolve(get(base)), get(k)),
            Op::Store { base, key: Key::Dynamic(k), from } => {
                let cell = self.fresh(Kind::Indexed(self.resolve(get(base)), get(k)));
                self.write(cell, get(from));
                return None;
            }
            Op::Delete { base, key: Key::Dynamic(k), .. } => {
                let cell = self.fresh(Kind::Indexed(self.resolve(get(base)), get(k)));
                self.emit(Action::Delete(cell));
                return None;
            }
            Op::Store { base, key: Key::Index(_), from } if self.expand_async => {
                self.elements.entry(self.resolve(get(base))).or_default().push(get(from));
                return None;
            }
            Op::Load { base, key: Key::Index(0), .. } => {
                let Kind::Call(i) = self.values[self.resolve(get(base))] else { return None };
                let init = self.closure(*self.events[i].call()?.args.first()?)?;
                return self.invoke(init, None, &[]);
            }
            Op::Spread { from, shallow: false, .. } if self.expand_async => Kind::Spread(get(from)),
            Op::Iterate { of, .. } => {
                let collection = self.resolve(get(of));
                if !self.expand_async || self.members.contains_key(&collection) {
                    return self.members.get(&collection).copied();
                }
                Kind::Element(collection)
            }
            Op::Await { of, .. } if self.expand_async => {
                self.emit(Action::Await(get(of)));
                return Some(get(of));
            }
            Op::Call { .. } => return self.call(cx, at, locals),
            Op::Await { .. } | Op::Yield { .. } => {
                self.emit(Action::Suspend);
                return None;
            }
            _ => return None,
        };
        Some(self.fresh(kind))
    }

    fn call(&mut self, cx: &Cx<'p>, at: u32, locals: &[Value]) -> Option<Value> {
        let Op::Call { ref callee, this, ref args, new, .. } = cx.body.ops[at as usize] else { unreachable!() };
        let get = |l: Local| locals[l as usize];
        let mut receiver = this.map(|v| self.resolve(get(v)));
        let args: Vec<_> = args.iter().map(|a| get(a.value)).collect();
        let called = match *callee {
            CalleeRef::Value(l) => Some(get(l)),
            CalleeRef::Site(_) if this.is_none() => (0..at as usize).rev().find_map(|i| match cx.body.ops[i] {
                Op::LoadOuter { to, .. } if cx.body.spans[i].start == cx.body.spans[at as usize].start => Some(get(to)),
                _ => None,
            }),
            _ => None,
        };
        let key = match *callee {
            CalleeRef::Site(i) => &*cx.function.calls[i as usize].name,
            CalleeRef::Member { key } | CalleeRef::Global(key) => cx.atom(key),
            CalleeRef::Value(v) => self.label(get(v)),
        };
        let binding = observe::target(cx, at);
        let mut class = if new { called.map(|c| self.resolve(c)) } else { receiver }.and_then(|v| self.classes.get(&v).copied());
        if self.expand_async && receiver.is_some_and(|v| matches!(self.values[v], Kind::Global("super"))) {
            receiver = Some(get(cx.body.this()));
            class = declaring_class(self.p, cx.id)
                .and_then(|(file, index)| self.p.linker().type_decl(file, self.p.files[file].types[index].extends.first()?));
        }
        // An inherited method can call an override on the concrete receiver.
        let target = class.and_then(|c| method(self.p, c, if new { "constructor" } else { key })).or_else(|| match binding {
            ResolvedTarget::Function(id) => Some(id),
            ResolvedTarget::Unknown(_) => called.and_then(|v| self.closure(v)),
            _ => None,
        });
        let target = target.or_else(|| {
            let field = self.fields.get(&(receiver?, key))?;
            self.closure(*self.versions.get(field)?)
        });
        let result = self.fresh(Kind::Call(self.events.len()));
        let index = self.emit(Action::Call(Call {
            name: key,
            receiver,
            callee: called,
            args: args.clone(),
            target,
            new,
            result,
            end: 0,
            returned: None,
            binding,
        }));
        if let Some(base) = if new { Some(result) } else { receiver }
            && let Some(class) = class.or_else(|| target.and_then(|id| declaring_class(self.p, id)))
        {
            self.classes.insert(base, class);
        }
        let mut returned = None;
        if let Some(id) = target {
            if self.p.function(id).is_async && !self.expand_async {
                self.emit(Action::Suspend);
            } else {
                returned = self.invoke(id, if new { Some(result) } else { receiver }, &args);
            }
        } else if self.expand_async
            && matches!(binding, ResolvedTarget::Global { name: "Promise", constructor: true })
            && let Some(init) = args.first().and_then(|v| self.closure(*v))
        {
            self.invoke(init, None, &[]);
        } else if let (Some(base), Some(&arg)) = (receiver, args.first()) {
            match key {
                "add" | "push" => {
                    self.members.insert(base, self.resolve(arg));
                }
                "forEach" => {
                    if let (Some(&item), Some(id)) = (self.members.get(&base), self.closure(arg)) {
                        self.invoke(id, None, &[item]);
                    }
                }
                _ => {}
            }
        }
        let end = self.events.len();
        if let Action::Call(c) = &mut self.events[index].action {
            c.end = end;
            c.returned = returned;
        }
        if new || target.is_some_and(|id| self.p.function(id).is_async) { Some(result) } else { Some(returned.unwrap_or(result)) }
    }
}

impl Trace<'_> {
    pub fn same(&self, a: Value, b: Value) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));
        a == b || matches!((self.values[a], self.values[b]), (Kind::Text(x), Kind::Text(y)) if x == y)
    }

    pub fn registrations(&self, range: Range<usize>) -> impl Iterator<Item = (usize, Value)> + '_ {
        self.calls(range).filter_map(|(i, c)| {
            let collection = c.receiver?;
            if !matches!(c.name, "add" | "push") || c.target.is_some() || !self.members.contains_key(&collection) {
                return None;
            }
            let field = self
                .writes(0..i)
                .rfind(|&(_, cell, v)| matches!(self.values[cell], Kind::Field(..)) && self.resolve(v) == collection)
                .map_or(collection, |(_, field, _)| field);
            Some((i, field))
        })
    }

    pub fn choices(&self, value: Value) -> Vec<Value> {
        let mut pending = vec![value];
        let mut values = Vec::new();
        while let Some(v) = pending.pop() {
            match self.values[self.resolve(v)] {
                Kind::Choice(a, b) => pending.extend([a, b]),
                _ => values.push(v),
            }
        }
        values
    }

    pub fn depends_on(&self, value: Value, cell: Value, until: usize) -> bool {
        self.read_between(value, cell, 0..until)
    }

    pub fn read_between(&self, value: Value, cell: Value, range: Range<usize>) -> bool {
        let mut pending = vec![value];
        let mut seen = BTreeSet::new();
        while let Some(v) = pending.pop() {
            if v == cell && range.start == 0 {
                return true;
            }
            if !seen.insert(v) {
                continue;
            }
            match self.values[v] {
                Kind::Field(base, _) | Kind::Element(base) | Kind::Spread(base) | Kind::Not(base) => pending.push(base),
                Kind::Read { cell: address, source, base, at } => {
                    if at < range.start {
                        continue;
                    }
                    if address == cell {
                        return true;
                    }
                    pending.extend(base);
                    pending.push(source);
                }
                Kind::Binary(_, a, b) | Kind::Indexed(a, b) | Kind::Choice(a, b) => pending.extend([a, b]),
                Kind::Call(i) => {
                    if let Some(call) = self.events[i].call() {
                        pending.extend(&call.args);
                        pending.extend(call.receiver);
                    }
                }
                Kind::Unknown => {
                    for (_, field, source) in self.writes(range.clone()) {
                        if matches!(self.values[field], Kind::Field(base, _) if base == v) {
                            pending.push(source)
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub fn deferred(&self, range: Range<usize>) -> bool {
        self.events[range].iter().any(|e| match &e.action {
            Action::Suspend | Action::Await(_) => true,
            Action::Call(c) if c.target.is_none() => {
                matches!(c.name, "then" | "queueMicrotask" | "setTimeout" | "setInterval" | "setImmediate" | "requestAnimationFrame")
            }
            _ => false,
        })
    }
}
