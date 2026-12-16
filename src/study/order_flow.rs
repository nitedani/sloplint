//! Call paths, storage versions and the guards that reach each handoff.

use super::StudySite;
use crate::finding::Span;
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

pub(super) fn global_users<'a>(p: &'a Program, global: &'a str) -> impl Iterator<Item = FunctionId> + 'a {
    functions(p).filter_map(move |(id, body)| {
        let facts = &p.files[p.calls.functions[id].0];
        body.ops
            .iter()
            .any(|op| match op {
                Op::LoadOuter { slot: Slot::Global(a), .. } | Op::Call { callee: CalleeRef::Global(a), .. } => {
                    facts.atoms[*a as usize] == global
                }
                _ => false,
            })
            .then_some(id)
    })
}

// Start with platform calls and walk back to the callers that may supply their arguments.
pub(super) fn callers(p: &Program, global: &str) -> BTreeMap<FunctionId, Vec<FunctionId>> {
    callers_of(p, global_users(p, global).collect())
}

pub(super) fn callers_of(p: &Program, mut pending: Vec<FunctionId>) -> BTreeMap<FunctionId, Vec<FunctionId>> {
    if pending.is_empty() {
        return BTreeMap::new();
    }
    let mut incoming: Vec<Vec<FunctionId>> = vec![Vec::new(); p.calls.functions.len()];
    for (id, _) in functions(p) {
        for &target in p.calls.targets[id].iter().flatten() {
            incoming[target].push(id);
        }
    }
    let mut selected = BTreeMap::new();
    while let Some(id) = pending.pop() {
        if let std::collections::btree_map::Entry::Vacant(entry) = selected.entry(id) {
            let parents = std::mem::take(&mut incoming[id]);
            pending.extend(&parents);
            entry.insert(parents);
        }
    }
    selected
}

pub(super) fn parent(p: &Program, id: FunctionId) -> Option<FunctionId> {
    Some(p.functions_of(p.calls.functions[id].0).start + p.function(id).parent?)
}

pub(super) fn name(p: &Program, id: FunctionId) -> &str {
    let f = p.function(id);
    f.name.as_deref().unwrap_or(&f.anchor)
}

pub(super) fn site(p: &Program, file: FileId, span: Span, label: impl Into<String>) -> StudySite {
    let path = &p.files[file].path;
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

// Seed traces from the imported API name even when the local binding has an alias.
pub(super) fn api_users<'p>(p: &'p Program, matches: impl Fn(&str) -> bool + 'p) -> impl Iterator<Item = FunctionId> + 'p {
    functions(p).filter_map(move |(id, _)| {
        p.function(id)
            .calls
            .iter()
            .any(|call| match &call.callee {
                crate::model::Callee::Import { name, .. } => matches(name),
                _ => matches(&call.name),
            })
            .then_some(id)
    })
}

pub(super) fn method_users<'p>(p: &'p Program, names: &'p [&str]) -> impl Iterator<Item = FunctionId> + 'p {
    functions(p).filter_map(move |(id, body)| {
        let facts = &p.files[p.calls.functions[id].0];
        body.ops
            .iter()
            .any(|op| match op {
                Op::Call { callee: CalleeRef::Member { key }, .. } => names.contains(&facts.atoms[*key as usize].as_str()),
                Op::Call { callee: CalleeRef::Site(i), this: Some(_), .. } => {
                    names.contains(&p.function(id).calls[*i as usize].name.as_str())
                }
                _ => false,
            })
            .then_some(id)
    })
}

pub(super) fn digest(p: &Program, path: &crate::model::RepoPath) -> String {
    let text = p.snapshot.text(path).expect("lowered source");
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

pub(super) fn digests(p: &Program, sites: &[StudySite]) -> Vec<(String, String)> {
    sites
        .iter()
        .map(|s| &s.path)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|path| (path.clone(), digest(p, &crate::model::RepoPath::new(path.clone()))))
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
    Object,
    Nullish,
    Binding(FunctionId, Local),
    Global(&'p str),
    Field(Value, &'p str),
    Read { cell: Value, source: Value, base: Option<Value>, at: usize },
    Bool(bool),
    One,
    Zero,
    Number(f64),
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

impl<'p> Call<'p> {
    pub fn api(&self) -> Option<&'p str> {
        if self.target.is_some() {
            return None;
        }
        match self.binding {
            ResolvedTarget::Imported { name, .. } | ResolvedTarget::Global { name, .. } | ResolvedTarget::Method { name, .. } => Some(name),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Action<'p> {
    Call(Call<'p>),
    Write { cell: Value, value: Value },
    Suspend,
    Consume(Value),
    Exit(Option<Value>),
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
    pub fn flow<'a>(&self, p: &'a Program) -> &'a FlowBody {
        Body::Function(self.id()).flow(p).unwrap()
    }

    pub fn block(&self) -> BlockId {
        self.path.last().unwrap().block
    }

    pub fn stored_name<'a>(&self, p: &'a Program) -> Option<&'a str> {
        let body = self.flow(p);
        let from = match body.ops.get(self.path.last()?.at as usize)? {
            Op::Store { from, .. } | Op::StoreOuter { from, .. } => *from,
            _ => return None,
        };
        let name = body.locals[from as usize].name?;
        Some(&p.files[p.calls.functions[self.id()].0].atoms[name as usize])
    }

    pub fn receiver_tag(&self, p: &Program) -> Option<crate::model::TyTag> {
        let cx = Cx::new(p, &p.summaries, self.id())?;
        let at = self.path.last()?.at;
        let Op::Call { this: Some(base), .. } = cx.body.ops[at as usize] else { return None };
        let span = cx.body.spans[cx.definition(base, at)? as usize];
        Some(cx.facts.oracle_types.get(&(span.start, span.end))?.tag)
    }

    pub fn in_loop(&self, p: &Program) -> bool {
        self.repeats_with(p, self)
    }

    // Calls in different helpers can still be on the same back edge in their caller.
    pub fn repeats_with(&self, p: &Program, other: &Self) -> bool {
        for (a, b) in self.path.iter().zip(&other.path) {
            if a.id != b.id {
                return false;
            }
            let body = Body::Function(a.id).flow(p).unwrap();
            let reaches = |from, to| {
                let mut work: Vec<_> = body.successors(from).collect();
                let mut seen = BTreeSet::new();
                while let Some(block) = work.pop() {
                    if block == to {
                        return true;
                    }
                    if seen.insert(block) {
                        work.extend(body.successors(block));
                    }
                }
                false
            };
            if reaches(a.block, b.block) && (a.block == b.block || reaches(b.block, a.block)) {
                return true;
            }
            if a != b {
                break;
            }
        }
        false
    }

    pub fn on_edge(&self, branch: &Self, block: BlockId) -> bool {
        let depth = branch.depth();
        self.path.get(depth).is_some_and(|p| p.id == branch.id() && p.block == block && self.path[..depth] == branch.path[..depth])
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
        let body = Body::Function(point.id).flow(p).unwrap();
        let block = &body.blocks[point.block as usize];
        let span = if point.at == block.ops.end { block.span } else { body.spans[point.at as usize] };
        site(p, p.calls.functions[point.id].0, span, label)
    }

    pub fn call(&self) -> Option<&Call<'p>> {
        if let Action::Call(c) = &self.action { Some(c) } else { None }
    }

    // A caller can catch an exception raised by a helper in another module.
    pub fn handler<'a>(&'a self, p: &Program, error: &str) -> Option<impl Fn(&Self) -> bool + 'a> {
        let (depth, point, handler) = self.path.iter().enumerate().rev().find_map(|(depth, point)| {
            let flow = Body::Function(point.id).flow(p)?;
            Some((depth, point, flow.blocks[point.block as usize].unwind?))
        })?;
        let body = Body::Function(point.id).flow(p)?;
        let mut pending = vec![handler];
        let mut blocks = BTreeSet::new();
        while let Some(block) = pending.pop() {
            if !blocks.insert(block) {
                continue;
            }
            if let Term::Branch { on, test: Test::InstanceOf(local), then, .. } = body.blocks[block as usize].term {
                let check = Initializer { p, file: p.calls.functions[point.id].0, body, local };
                if check.global() == Some(error) && matches!(check.at(on).op(), Some(Op::Catch { .. })) {
                    pending.push(then);
                    continue;
                }
            }
            pending.extend(body.successors(block));
        }
        Some(move |event: &Self| {
            event.depth() == depth && event.id() == point.id && event.path[..depth] == self.path[..depth] && blocks.contains(&event.block())
        })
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
    lifecycle: bool,
    iteration: bool,
    for_each: bool,
    elements: BTreeMap<Value, Vec<Value>>,
    path: Vec<Point>,
    guards: Vec<(Value, bool)>,
    visits: usize,
    annotated_cache: BTreeMap<(FileId, &'p str), Option<Class>>,
    declaring_cache: BTreeMap<FunctionId, Option<Class>>,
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
            lifecycle: false,
            iteration: false,
            for_each: false,
            elements: BTreeMap::new(),
            path: vec![],
            guards: vec![],
            visits: 0,
            annotated_cache: BTreeMap::new(),
            declaring_cache: BTreeMap::new(),
        }
    }

    // Protocols that reason about joins need the callee body and the promise returned to the caller.
    pub fn expanded(p: &'p Program) -> Self {
        Self { expand_async: true, ..Self::new(p) }
    }

    // Keep exception paths and exit values when a protocol distinguishes normal and abrupt exits.
    pub fn lifecycle(p: &'p Program) -> Self {
        Self { lifecycle: true, ..Self::expanded(p) }
    }

    // A generator body only runs when the consumer explicitly drives it.
    pub fn iterating(p: &'p Program) -> Self {
        Self { iteration: true, ..Self::lifecycle(p) }
    }

    // Model one synchronous callback even when the collection comes from a parameter.
    pub fn for_each(p: &'p Program) -> Self {
        Self { for_each: true, ..Self::lifecycle(p) }
    }

    pub fn kind(&self, value: Value) -> Kind<'p> {
        self.values[self.resolve(value)]
    }

    pub fn origin(&self, value: Value) -> Option<(usize, &Call<'p>)> {
        let Kind::Call(i) = self.kind(value) else { return None };
        Some((i, self.events[i].call()?))
    }

    pub fn parameter(&self, id: FunctionId, index: Local) -> Option<Value> {
        self.bindings.get(&(id, index)).copied()
    }

    pub fn property(&self, base: Value, key: &str) -> Option<Value> {
        let field = self.fields.get(&(self.resolve(base), key))?;
        self.versions.get(field).copied()
    }

    pub fn run_until(&mut self, callback: FunctionId, stop: FunctionId) -> Run {
        self.run_stopping_at(callback, None, stop)
    }

    pub fn run_stopping_at(&mut self, callback: FunctionId, receiver: Option<Value>, stop: FunctionId) -> Run {
        self.active.insert(stop);
        let run = self.run(callback, receiver, &[]);
        self.active.remove(&stop);
        run
    }

    pub fn unknown(&mut self) -> Value {
        self.fresh(Kind::Unknown)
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

    pub fn fulfilled(&self, mut v: Value) -> Value {
        let mut depth = 0;
        while depth < 16
            && let Kind::Call(i) = self.values[self.resolve(v)]
            && let Some(call) = self.events[i].call()
        {
            depth += 1;
            if let Some(result) = call.returned {
                v = result;
            } else if call.target.is_none()
                && matches!(call.name, "catch" | "finally")
                && let Some(receiver) = call.receiver
            {
                v = receiver;
            } else {
                break;
            }
        }
        v
    }

    pub fn cell(&self, v: Value) -> Value {
        if let Kind::Read { cell, .. } = self.values[v] { cell } else { v }
    }

    pub fn nullish(&self, value: Value) -> bool {
        matches!(self.values[self.resolve(value)], Kind::Nullish | Kind::Global("undefined"))
    }

    pub fn module_binding(&self, cell: Value) -> Option<(FileId, &str)> {
        use crate::program::places::{Root, Selector};
        let (place, _) = self.outer.iter().find(|&(_, &candidate)| candidate == cell)?;
        let Place(Root::Module(file), Selector::Field(key)) = place else { return None };
        Some((*file, key))
    }

    // Only storage outside this invocation can be overwritten by the next invocation.
    pub fn shared(&self, id: FunctionId, cell: Value) -> bool {
        match self.values[cell] {
            Kind::Field(base, _) | Kind::Indexed(base, _) => self.shared(id, base),
            Kind::Binding(owner, local) => {
                if owner == id {
                    return Body::Function(id).flow(self.p).is_some_and(|b| local == b.this());
                }
                std::iter::successors(parent(self.p, id), |&f| parent(self.p, f)).any(|f| f == owner)
            }
            Kind::Unknown => self.module_binding(cell).is_some(),
            _ => false,
        }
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

    fn comparison(&mut self, cmp: crate::model::Cmp, a: Value, b: Value) -> Value {
        use crate::model::Cmp;
        let op = match cmp {
            Cmp::Lt => BinOp::Lt,
            Cmp::Le => BinOp::Le,
            Cmp::Gt => BinOp::Gt,
            Cmp::Ge => BinOp::Ge,
        };
        self.fresh(Kind::Binary(op, a, b))
    }

    fn invoke(&mut self, id: FunctionId, receiver: Option<Value>, args: &[Value]) -> Option<Value> {
        let cx = Cx::new(self.p, &self.p.summaries, id)?;
        if self.active.is_empty() {
            self.visits = 0;
        }
        if cx.body.opaque
            || (cx.function.is_generator && !(self.iteration && self.path.is_empty()))
            || self.active.len() >= 12
            || self.visits >= 96
            || self.events.len() >= 4096
            || !self.active.insert(id)
        {
            self.incomplete = true;
            return None;
        }
        self.visits += 1;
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
                && let Some(ty) = cx.function.params.get(i as usize).and_then(|param| param.type_text.as_deref())
                && let Some(class) = *self.annotated_cache.entry((cx.file, ty)).or_insert_with(|| annotated_class(self.p, cx.file, ty))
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
            && let Some(class) = *self.declaring_cache.entry(id).or_insert_with(|| declaring_class(self.p, id))
        {
            self.classes.insert(locals[body.this() as usize], class);
        }
        let entry = locals.clone();
        let mut defs = BTreeMap::new();
        // Repeated reads at the same join must address the same object fields.
        let mut joins = BTreeMap::new();
        let mut result = None;
        let mut reachable = BTreeSet::from([0]);
        for &(block, _) in &body.order {
            if !reachable.contains(&block) {
                continue;
            }
            reachable.extend(body.successors(block));
            if self.lifecycle {
                reachable.extend(body.blocks[block as usize].unwind);
            }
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
                            Test::Compare(cmp, other) if self.lifecycle => v = self.comparison(cmp, v, locals[other as usize]),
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
                        if let Some(v) = values.reduce(|a, b| {
                            if a == b { a } else { *joins.entry((l, a, b)).or_insert_with(|| self.fresh(Kind::Choice(a, b))) }
                        }) {
                            locals[l as usize] = v;
                            if self.lifecycle && body.locals[l as usize].captured {
                                self.versions.insert(self.bindings[&(id, l)], v);
                            }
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
                    } else if self.lifecycle && cx.defs[to as usize].is_none() && self.bool_value(v).is_some() {
                        self.emit(Action::Write { cell: entry[to as usize], value: v });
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
                if self.lifecycle {
                    match *test {
                        Test::Truthy if cx.defs[on as usize].is_none() && self.bool_value(value).is_some() => value = entry[on as usize],
                        Test::Compare(cmp, other) => value = self.comparison(cmp, value, locals[other as usize]),
                        Test::Eq { other, .. } => value = self.fresh(Kind::Binary(BinOp::Eq, value, locals[other as usize])),
                        _ => {}
                    }
                }
                self.path.push(Point { id, block, at: body.blocks[block as usize].ops.end });
                self.emit(Action::Branch { value, then, otherwise });
                self.path.pop();
            }
            if self.lifecycle
                && let term @ (Term::Return(_) | Term::Throw(_)) = &body.blocks[block as usize].term
            {
                let value = if let Term::Return(Some(l)) = term { Some(locals[*l as usize]) } else { None };
                self.path.push(Point { id, block, at: body.blocks[block as usize].ops.end });
                self.emit(Action::Exit(value));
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
            Op::Const { value: Const::Undefined | Const::Null, .. } if self.lifecycle => Kind::Nullish,
            Op::Alloc { kind: crate::model::AllocKind::Object, .. } if self.lifecycle => Kind::Object,
            Op::Const { value: Const::Bool(v), .. } => Kind::Bool(v),
            Op::Const { value: Const::Number(0.0), .. } => Kind::Zero,
            Op::Alloc { to, kind: crate::model::AllocKind::Array } if self.expand_async => {
                Kind::Array(cx.body.array_lengths.get(&to).copied())
            }
            Op::Const { value: Const::Number(1.0), .. } => Kind::One,
            Op::Const { value: Const::Number(n), .. } if self.lifecycle => Kind::Number(n),
            Op::Const { value: Const::String(a), .. } => Kind::Text(cx.atom(a)),
            Op::Closure { function, .. } => Kind::Closure(self.p.functions_of(cx.file).start + function),
            Op::Copy { from, .. } | Op::Assert { from, .. } => return Some(get(from)),
            Op::Concat { ref parts, .. } if self.lifecycle => {
                let mut value = None;
                for part in parts {
                    let piece = match *part {
                        crate::model::Piece::Hole(local) => get(local),
                        crate::model::Piece::Text(atom) => self.fresh(Kind::Text(cx.atom(atom))),
                    };
                    value = Some(match value {
                        None => piece,
                        Some(left) => self.fresh(Kind::Binary(BinOp::Add, left, piece)),
                    });
                }
                return value.or_else(|| Some(self.fresh(Kind::Text(""))));
            }
            Op::Unary { op: UnOp::Neg, a, .. } if self.lifecycle => Kind::Number(-self.number(get(a))?),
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
            Op::Load { base, key: Key::Index(idx), .. } => {
                let resolved = self.resolve(get(base));
                if let Some(&elem) = self.elements.get(&resolved).and_then(|elems| elems.get(idx as usize)) {
                    return Some(elem);
                }
                if let Kind::Call(i) = self.values[resolved]
                    && let Some(call) = self.events[i].call()
                {
                    if call.name == "all"
                        && call.receiver.is_some_and(|r| matches!(self.values[self.resolve(r)], Kind::Global("Promise")))
                        && let Some(&arr) = call.args.first()
                        && let Some(&elem) = self.elements(arr).get(idx as usize)
                    {
                        return Some(elem);
                    }
                    if idx == 0
                        && let Some(init) = call.args.first().and_then(|&a| self.closure(a))
                    {
                        return self.invoke(init, None, &[]);
                    }
                }
                if self.lifecycle {
                    let key = self.fresh(Kind::Number(f64::from(idx)));
                    Kind::Indexed(resolved, key)
                } else {
                    return None;
                }
            }
            Op::Spread { from, shallow: false, .. } if self.expand_async => {
                if self.iteration {
                    self.emit(Action::Consume(get(from)));
                }
                Kind::Spread(get(from))
            }
            Op::Iterate { of, keys, .. } => {
                if self.iteration && !keys {
                    self.emit(Action::Consume(get(of)));
                }
                let collection = self.resolve(get(of));
                if !self.expand_async || self.members.contains_key(&collection) {
                    return self.members.get(&collection).copied();
                }
                Kind::Element(collection)
            }
            Op::Await { of, .. } if self.expand_async => {
                self.emit(Action::Await(get(of)));
                return Some(if self.lifecycle { self.fulfilled(get(of)) } else { get(of) });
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
            if self.lifecycle
                && let Some(v) = called
                && let Kind::Choice(_, _) = self.values[self.resolve(v)]
            {
                let mut options = self.choices(v).into_iter().filter_map(|v| self.closure(v));
                let id = options.next()?;
                return options.next().is_none().then_some(id);
            }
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
                    if let Some(id) = self.closure(arg) {
                        let item = self.members.get(&base).copied().or_else(|| self.for_each.then(|| self.fresh(Kind::Element(base))));
                        if let Some(item) = item {
                            self.invoke(id, None, &[item]);
                        }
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
                Kind::Array(_) => pending.extend(self.elements(v)),
                Kind::Unknown | Kind::Object => {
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

impl Trace<'_> {
    pub fn number(&self, v: Value) -> Option<f64> {
        match self.values[self.resolve(v)] {
            Kind::Zero => Some(0.),
            Kind::One => Some(1.),
            Kind::Number(n) => Some(n),
            Kind::Unknown if self.module_binding(self.cell(v)).is_some() => self.constant(v).map(|(n, _)| n),
            Kind::Binary(op, a, b) => arithmetic(op, self.number(a)?, self.number(b)?),
            Kind::Call(i) => {
                let call = self.events[i].call()?;
                if call.name != "pow" || !matches!(self.values[call.receiver?], Kind::Global("Math")) {
                    return None;
                }
                Some(self.number(*call.args.first()?)?.powf(self.number(*call.args.get(1)?)?))
            }
            _ => None,
        }
    }

    pub fn constant(&self, v: Value) -> Option<(f64, StudySite)> {
        let cell = self.cell(v);
        let (body, binding, local) = match self.values[cell] {
            Kind::Binding(owner, slot) => (Body::Function(owner), None, Some(slot)),
            _ => {
                let (place, _) = self.outer.iter().find(|&(_, &candidate)| candidate == cell)?;
                let crate::program::places::Root::Module(file) = place.0 else { return None };
                (Body::Module(file), Some(place), None)
            }
        };
        let file = body.file(self.p);
        let facts = &self.p.files[file];
        let body = body.flow(self.p)?;
        let mut numbers = vec![None; body.locals.len()];
        let mut math = BTreeSet::new();
        let mut found = None;
        for (i, op) in body.ops.iter().enumerate() {
            let number = |l: Local| numbers[l as usize];
            let value = match *op {
                Op::Const { value: Const::Number(n), .. } => Some(n),
                Op::Copy { from, .. } | Op::Assert { from, .. } => number(from),
                Op::LoadOuter { to, slot: Slot::Global(k) } if facts.atoms[k as usize] == "Math" => {
                    math.insert(to);
                    None
                }
                Op::Binary { op, a, b, .. } => number(a).zip(number(b)).and_then(|(a, b)| arithmetic(op, a, b)),
                Op::Call { callee: CalleeRef::Member { key }, this: Some(base), ref args, .. }
                    if math.contains(&base) && facts.atoms[key as usize] == "pow" && args.len() == 2 =>
                {
                    number(args[0].value).zip(number(args[1].value)).map(|(a, b)| a.powf(b))
                }
                _ => None,
            };
            let written = match op {
                Op::StoreOuter { slot, from } => {
                    binding.is_some_and(|place| Place::binding(self.p, file, slot, None).as_ref() == Some(place)).then_some(*from)
                }
                _ => op.defines().filter(|to| Some(*to) == local),
            };
            if let Some(to) = op.defines() {
                numbers[to as usize] = value;
            }
            if let Some(to) = written {
                if found.is_some() {
                    return None;
                }
                let span = body.spans[i];
                let n = numbers[to as usize]?;
                found = Some((
                    n,
                    StudySite {
                        path: facts.path.to_string(),
                        line: span.line,
                        column: span.column,
                        excerpt: n.to_string(),
                        label: "numeric constant".into(),
                    },
                ));
            }
        }
        found
    }
}

fn arithmetic(op: BinOp, a: f64, b: f64) -> Option<f64> {
    Some(match op {
        BinOp::Add => a + b,
        BinOp::Sub => a - b,
        BinOp::Mul => a * b,
        BinOp::Div => a / b,
        BinOp::Exp => a.powf(b),
        BinOp::Shl => ((a as i64 as i32).wrapping_shl(b as u32)) as f64,
        BinOp::UShr => ((a as i64 as u32).wrapping_shr(b as u32)) as f64,
        _ => return None,
    })
}

// A frame identifies one invocation, so separate calls of the same helper keep distinct exits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Cursor {
    frame: usize,
    block: BlockId,
    offset: usize,
}

pub(super) struct Paths<'a, 'p> {
    trace: &'a Trace<'p>,
    frames: BTreeMap<usize, FunctionId>,
    blocks: BTreeMap<(usize, BlockId), Vec<usize>>,
    positions: Vec<Cursor>,
}

impl<'a, 'p> Paths<'a, 'p> {
    pub fn new(trace: &'a Trace<'p>, root: FunctionId) -> Self {
        Self::for_run(trace, root, 0..trace.events.len())
    }

    pub fn for_run(trace: &'a Trace<'p>, root: FunctionId, range: Range<usize>) -> Self {
        let mut paths = Self { trace, frames: BTreeMap::from([(0, root)]), blocks: BTreeMap::new(), positions: vec![] };
        let mut stack = vec![0];
        paths.positions.resize(range.start, Cursor { frame: 0, block: 0, offset: 0 });
        for i in range {
            let e = &trace.events[i];
            stack.truncate(e.depth() + 1);
            if e.depth() == stack.len() {
                stack.push(i);
                paths.frames.insert(i, e.id());
            }
            let frame = stack[e.depth()];
            let block = e.block();
            let events = paths.blocks.entry((frame, block)).or_default();
            paths.positions.push(Cursor { frame, block, offset: events.len() });
            events.push(i);
        }
        paths
    }

    pub fn entry(&self) -> Cursor {
        Cursor { frame: 0, block: 0, offset: 0 }
    }

    pub fn at(&self, index: usize) -> Cursor {
        self.positions[index]
    }

    pub fn event(&self, cursor: Cursor) -> Option<usize> {
        self.blocks.get(&(cursor.frame, cursor.block))?.get(cursor.offset).copied()
    }

    pub fn next(&self, mut cursor: Cursor, branch: Option<bool>) -> Vec<Cursor> {
        let frame = cursor.frame;
        let flow = Body::Function(self.frames[&frame]).flow(self.trace.p).unwrap();
        let block = &flow.blocks[cursor.block as usize];
        if let Some(i) = self.event(cursor) {
            match self.trace.events[i].action {
                Action::Call(_) if self.frames.contains_key(&(i + 1)) => return vec![Cursor { frame: i + 1, block: 0, offset: 0 }],
                Action::Branch { then, otherwise, .. } => {
                    return [(then, true), (otherwise, false)]
                        .into_iter()
                        .filter(|&(_, edge)| branch.is_none_or(|b| b == edge))
                        .map(|(block, _)| Cursor { frame, block, offset: 0 })
                        .collect();
                }
                Action::Exit(_) => {}
                _ => return vec![Cursor { offset: cursor.offset + 1, ..cursor }],
            }
        }
        let throwing = matches!(block.term, Term::Throw(_));
        if let Term::Goto(to) = block.term {
            return vec![Cursor { frame, block: to, offset: 0 }];
        }
        if throwing && let Some(to) = block.unwind {
            return vec![Cursor { frame, block: to, offset: 0 }];
        }
        if frame == 0 {
            return vec![];
        }
        cursor = self.positions[frame - 1];
        if !throwing {
            return vec![Cursor { offset: cursor.offset + 1, ..cursor }];
        }
        loop {
            let b = Body::Function(self.frames[&cursor.frame]).flow(self.trace.p).unwrap();
            if let Some(to) = b.blocks[cursor.block as usize].unwind {
                return vec![Cursor { frame: cursor.frame, block: to, offset: 0 }];
            }
            if cursor.frame == 0 {
                return vec![];
            }
            cursor = self.positions[cursor.frame - 1];
        }
    }
}

// An initializer uses the same linked storage address as a read in a later invocation.
#[derive(Clone, Copy)]
pub(super) struct Initializer<'p> {
    pub p: &'p Program,
    pub file: FileId,
    pub body: &'p FlowBody,
    pub local: Local,
}

impl<'p> Initializer<'p> {
    pub fn module(p: &'p Program, file: FileId, key: &str) -> Option<Self> {
        let body = Body::Module(file).flow(p)?;
        let mut writes = body.ops.iter().filter_map(|op| match *op {
            Op::StoreOuter { slot: Slot::Module(name), from } if p.files[file].atoms[name as usize] == key => Some(from),
            _ => None,
        });
        let local = writes.next()?;
        writes.next().is_none().then_some(Self { p, file, body, local })
    }

    pub fn at(self, local: Local) -> Self {
        Self { local, ..self }
    }

    pub fn op(mut self) -> Option<&'p Op> {
        let mut seen = BTreeSet::new();
        while seen.insert(self.local) {
            let mut defs = self.body.ops.iter().filter(|op| op.defines() == Some(self.local));
            let op = defs.next()?;
            if defs.next().is_some() {
                return None;
            }
            match *op {
                Op::Copy { from, .. } | Op::Assert { from, .. } => self.local = from,
                _ => return Some(op),
            }
        }
        None
    }

    pub fn global(self) -> Option<&'p str> {
        let Op::LoadOuter { slot: Slot::Global(a), .. } = *self.op()? else { return None };
        Some(&self.p.files[self.file].atoms[a as usize])
    }

    pub fn function(self) -> Option<FunctionId> {
        use crate::program::places::{Root, Selector};
        let init = if let Op::LoadOuter { slot, .. } = self.op()? {
            let Place(Root::Module(file), Selector::Field(name)) = Place::binding(self.p, self.file, slot, None)? else { return None };
            Self::module(self.p, file, &name)?
        } else {
            self
        };
        let Op::Closure { function, .. } = *init.op()? else { return None };
        Some(self.p.functions_of(init.file).start + function)
    }
}

impl<'p> Trace<'p> {
    pub fn initializer(&self, cell: Value) -> Option<Initializer<'p>> {
        if let Kind::Binding(id, local) = self.values[cell] {
            let body = Body::Function(id).flow(self.p)?;
            Some(Initializer { p: self.p, file: self.p.calls.functions[id].0, body, local })
        } else {
            let (file, name) = self.module_binding(cell)?;
            Initializer::module(self.p, file, name)
        }
    }
}
