//! Trace values, guards and effects through linked bodies for the value proofs.

use super::StudySite;
use super::captured_constant::{CapturedConstantCaseIr, SinkKind};
use super::elapsed::{DisambiguationMode, ElapsedArithmeticIr, ElapsedPlacement, ElapsedUnit, UnitMultiplierIr};
use super::half_open::{BitStep, EndpointPolicy, ExclusionContract, FractionSource, HalfOpenCandidateIr, TransformKind, ZeroCase};
use super::histogram::{
    BucketAllocationKind, BucketUpdateKind, ExporterKind, HistogramExporterIr, HistogramPipelineIr, HistogramProducerIr,
    HistogramProgramIr, NumericBoundPolicy, NumericCountStep, NumericLoopIr, NumericTailPolicy, SentinelCapabilities, SnapshotShapeKind,
    TextBoundPolicy, TextLoopIr, TextTailPolicy,
};
use super::invalidation::{CoercionKind, CompareOp, InvalidationPipelineIr};
use super::limits::{ClauseIr, ClauseKind, ClauseValue, CmpOp, GuardExpr, LimitQueryIr, LogicalOp, QueryBlockIr, QueryBlockKind};
use super::namespace_default::{self, BranchKind, DefaultAssignMode, NamespaceDefaultEmitterIr, SetterBranchIr, SetterOp};
use super::same_value::{CollectionKind, ExprSlot, ReadbackKind, SameValueEvaluatorIr, SlotExtractionIr, TagPolicy};
use super::thenable_slot::{SlotRetentionPolicy, ThenableSlotDispatcherIr};
use crate::finding::Span;
use crate::flow::{
    interp::Cx,
    observe::{self, ResolvedTarget},
};
use crate::model::{
    AllocKind, BinOp, CalleeRef, Cmp, Const, FileId, FileKind, FlowBody, FunctionId, Key, Local, Op, Piece, Program, Slot, Term, Test, UnOp,
};
use crate::program::places::{Body, Place, Root, Selector};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Demand {
    Query,
    Range,
    Evaluator,
    Elapsed,
    Invalidation,
    Slot,
    Constant,
    Setter,
    Histogram,
}

type Id = usize;
const UNKNOWN: Id = 0;
const ALWAYS: Id = 1;

#[derive(Debug)]
enum Value<'p> {
    Unknown,
    Bool(bool),
    Null,
    Undefined,
    Number(f64),
    Text(&'p str),
    Global(&'p str),
    Input(FunctionId, Local),
    Function(FunctionId),
    Object(AllocKind),
    Field(Id, &'p str),
    Index(Id, Option<u32>),
    Unary(UnOp, Id),
    Binary(BinOp, Id, Id),
    And(Id, Id),
    Or(Id, Id),
    Choice(Id, Id, Id),
    TextParts(Vec<Id>),
    Call { receiver: Id, name: &'p str, args: Vec<Id>, new: bool },
    Element(Id),
}

#[derive(Clone, Copy, Debug)]
struct Origin {
    body: Body,
    span: Span,
}

impl Origin {
    fn source(self, p: &Program) -> &str {
        let path = &p.files[self.body.file(p)].path;
        p.snapshot.text(path).and_then(|s| s.get(self.span.start as usize..self.span.end as usize)).unwrap_or_default()
    }

    fn site(self, p: &Program, label: &str) -> StudySite {
        let excerpt = self.source(p).lines().next().unwrap_or_default().trim().chars().take(120).collect();
        StudySite {
            path: p.files[self.body.file(p)].path.to_string(),
            line: self.span.line,
            column: self.span.column,
            label: label.into(),
            excerpt,
        }
    }
}

struct Node<'p> {
    value: Value<'p>,
    at: Origin,
    guard: Id,
}

#[derive(Clone)]
struct State {
    guard: Id,
    locals: Vec<Id>,
}

struct Invocation {
    at: Origin,
    function: FunctionId,
    args: Vec<Id>,
    result: Id,
}

struct Trace<'p> {
    p: &'p Program,
    demand: Demand,
    nodes: Vec<Node<'p>>,
    bindings: BTreeMap<Place, Id>,
    fields: BTreeMap<Id, BTreeMap<String, Id>>,
    stack: Vec<Body>,
    tests: Vec<Id>,
    retries: Vec<Id>,
    providers: BTreeMap<(FunctionId, Local), Id>,
    widths: BTreeMap<Id, u32>,
    digests: BTreeMap<FileId, String>,
    overrides: BTreeSet<(FileId, &'p str)>,
    imported: BTreeMap<Id, &'p str>,
    updates: Vec<Id>,
    calls: Vec<Invocation>,
    stores: Vec<(Id, Id, Id)>,
    exports: BTreeMap<FileId, Id>,
    registrations: BTreeMap<FunctionId, Origin>,
}

fn relevant(body: &FlowBody, atoms: &[String], calls: &[crate::model::Call], demand: Demand) -> bool {
    match demand {
        Demand::Constant => {
            let splice = calls.iter().any(|c| match c.name.as_str() {
                "overwrite" | "replace" => c.args.len() == 3,
                "replaceWith" | "replaceWithSourceString" => c.args.len() == 1,
                "slice" => calls.iter().filter(|c| c.name == "slice").count() >= 2,
                _ => false,
            });
            return splice
                || body.ops.iter().any(|op| match op {
                    Op::Call { callee: CalleeRef::Value(_), .. } => true,
                    Op::Const { value: Const::String(a), .. } => {
                        matches!(atoms[*a as usize].as_str(), "undefined" | "NaN" | "Infinity" | "-Infinity")
                    }
                    _ => false,
                });
        }
        Demand::Setter => {
            let register = |a: u32| atoms[a as usize].split(|c: char| !c.is_alphanumeric()).any(|s| s == "System");
            return body.ops.iter().any(|op| match op {
                Op::Store { key: Key::Static(k), .. } => atoms[*k as usize] == "setters",
                Op::Const { value: Const::String(a), .. } | Op::LoadOuter { slot: Slot::Global(a), .. } => register(*a),
                Op::Concat { parts, .. } => parts.iter().any(|part| matches!(part,Piece::Text(a) if register(*a))),
                _ => false,
            });
        }
        Demand::Histogram => {
            return body.ops.iter().any(|op| match op {
                Op::Call { callee: CalleeRef::Global(a), new: true, .. } => counter_array(&atoms[*a as usize]),
                Op::Load { key: Key::Index(1), .. } => true,
                Op::Const { value: Const::Number(n), .. } => *n == f64::INFINITY,
                Op::Load { key: Key::Static(a), .. } => atoms[*a as usize] == "POSITIVE_INFINITY",
                _ => false,
            });
        }
        Demand::Elapsed => {
            return calls
                .iter()
                .any(|c| matches!(c.name.as_str(), "setTime" | "setHours" | "setMinutes" | "setSeconds" | "setMilliseconds" | "setDate"));
        }
        Demand::Invalidation => {
            return body.ops.iter().any(|op| matches!(op, Op::LoadOuter {slot: Slot::Global(a), ..} if atoms[*a as usize] == "Reflect"));
        }
        Demand::Slot => {
            return calls.iter().any(|c| matches!(c.name.as_str(), "shift" | "then" | "finally"))
                || body.blocks.iter().any(|b| matches!(b.term, Term::Branch { test: Test::InstanceOf(_), .. }))
                || body.ops.iter().any(|op| matches!(op, Op::Binary { op: BinOp::InstanceOf, .. }));
        }
        _ => {}
    }
    let sql = |a: u32| {
        atoms[a as usize]
            .split(|c: char| !c.is_ascii_alphanumeric())
            .any(|s| ["select", "limit", "offset"].iter().any(|kw| s.eq_ignore_ascii_case(kw)))
    };
    body.ops.iter().any(|op| match (demand, op) {
        (Demand::Query, Op::Const { value: Const::String(a), .. }) => sql(*a),
        (Demand::Query, Op::Concat { parts, .. }) => parts.iter().any(|part| matches!(part, Piece::Text(a) if sql(*a))),
        (Demand::Query, Op::Call { callee: CalleeRef::Value(_), this: None, args, .. }) => {
            args.first().is_some_and(|a| body.locals[a.value as usize].tag == crate::model::TyTag::Array)
        }
        (Demand::Range, Op::Binary { op: BinOp::Mul, .. }) => true,
        (Demand::Evaluator, Op::Const { value: Const::String(a), .. }) => {
            matches!(atoms[*a as usize].as_str(), "UnaryExpression" | "BinaryExpression")
        }
        _ => false,
    })
}

// The first common successor retires a branch condition, including both arms of a short-circuit test.
fn joins(body: &FlowBody) -> Vec<Option<usize>> {
    let exit = body.order.len();
    let mut rank = vec![exit; body.blocks.len()];
    let mut next = vec![exit; exit];
    let mut joins = vec![None; body.blocks.len()];
    for (i, &(block, _)) in body.order.iter().enumerate().rev() {
        let mut successors = body.successors(block).map(|id| rank[id as usize]);
        let mut a = successors.next().unwrap_or(exit);
        if let Some(mut b) = successors.next() {
            while a != b {
                if a < b {
                    a = next[a];
                } else {
                    b = next[b];
                }
            }
            if a != exit {
                joins[block as usize] = Some(body.order[a].0 as usize);
            }
        }
        next[i] = a;
        rank[block as usize] = i;
    }
    joins
}

fn collect<T>(p: &Program, demand: Demand, mut extract: impl FnMut(&mut Trace, FunctionId, Id, usize) -> Option<T>) -> Vec<T> {
    let mut roots = BTreeSet::new();
    let mut callers = BTreeMap::<FunctionId, Vec<FunctionId>>::new();
    let mut providers = Vec::new();
    for (id, &(file, _)) in p.calls.functions.iter().enumerate() {
        let facts = &p.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        if matches!(demand, Demand::Setter | Demand::Histogram | Demand::Constant)
            && facts.path.as_str().split('/').any(|dir| {
                matches!(
                    dir,
                    "fixtures"
                        | "__fixtures__"
                        | "snapshots"
                        | "__snapshots__"
                        | "codegen"
                        | "generated"
                        | "__generated__"
                        | "mocks"
                        | "__mocks__"
                        | "__tests__"
                )
            })
        {
            continue;
        }
        let Some(body) = Body::Function(id).flow(p) else { continue };
        if relevant(body, &facts.atoms, &p.function(id).calls, demand) {
            roots.insert(id);
        }
        if demand == Demand::Evaluator && body.ops.iter().any(|op| matches!(op, Op::Call { new: true, callee: CalleeRef::Value(_), .. })) {
            providers.push(id);
        }
        for &target in p.calls.targets[id].iter().flatten() {
            callers.entry(target).or_default().push(id);
        }
        if p.function(id).inline
            && let Some(parent) = p.function(id).parent
        {
            callers.entry(id).or_default().push(p.functions_of(file).start + parent);
        }
    }
    let mut pending: Vec<_> = roots.iter().copied().collect();
    while let Some(id) = pending.pop() {
        if let Some(users) = callers.get(&id) {
            pending.extend(users.iter().copied().filter(|u| roots.insert(*u)));
        }
    }
    if roots.is_empty() {
        return vec![];
    }
    let mut tr = Trace {
        p,
        demand,
        nodes: vec![],
        bindings: BTreeMap::new(),
        fields: BTreeMap::new(),
        stack: vec![],
        tests: vec![],
        retries: vec![],
        providers: BTreeMap::new(),
        widths: BTreeMap::new(),
        digests: BTreeMap::new(),
        overrides: BTreeSet::new(),
        imported: BTreeMap::new(),
        updates: vec![],
        calls: vec![],
        stores: vec![],
        exports: BTreeMap::new(),
        registrations: BTreeMap::new(),
    };
    let at = Origin { body: Body::Module(0), span: Span::default() };
    tr.node(at, ALWAYS, Value::Unknown);
    tr.node(at, ALWAYS, Value::Bool(true));
    for (file, facts) in p.files.iter().enumerate() {
        if facts.kind == FileKind::Source {
            tr.visit(Body::Module(file), &[], ALWAYS);
        }
    }
    for id in providers {
        tr.visit(Body::Function(id), &[], ALWAYS);
    }
    let mut out = vec![];
    for id in roots {
        if demand == Demand::Slot
            && !Body::Function(id).flow(p).is_some_and(|body| body.ops.iter().any(|op| matches!(op, Op::Binary { op: BinOp::Add, .. })))
        {
            continue;
        }
        if demand == Demand::Range && p.function(id).params.len() < 2 {
            continue;
        }
        tr.calls.clear();
        tr.stores.clear();
        tr.tests.clear();
        tr.retries.clear();
        tr.updates.clear();
        let start = tr.nodes.len();
        let result = tr.visit(Body::Function(id), &[], ALWAYS);
        if let Some(c) = extract(&mut tr, id, result, start) {
            out.push(c);
        }
    }
    out
}

impl<'p> Trace<'p> {
    fn node(&mut self, at: Origin, guard: Id, value: Value<'p>) -> Id {
        let id = self.nodes.len();
        self.nodes.push(Node { at, guard, value });
        id
    }

    fn val(&self, id: Id) -> &Value<'p> {
        &self.nodes[id].value
    }

    fn at(&self, id: Id) -> Origin {
        self.nodes[id].at
    }

    fn origin(&self, id: FunctionId) -> Origin {
        Origin { body: Body::Function(id), span: self.p.function(id).span }
    }

    fn digest(&mut self, file: FileId) -> (String, String) {
        let path = &self.p.files[file].path;
        let hash = self.digests.entry(file).or_insert_with(|| {
            let bytes = self.p.snapshot.text(path).map_or(&[][..], |s| s.as_bytes());
            if self.demand == Demand::Query {
                return format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(bytes));
            }
            let hash = bytes.iter().fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x100000001b3));
            if self.demand == Demand::Range { format!("{hash:016x}") } else { format!("fnv1a:{hash:016x}") }
        });
        (path.to_string(), hash.clone())
    }

    fn field(&self, obj: Id, k: &str) -> Option<Id> {
        self.fields.get(&obj)?.get(k).copied()
    }

    fn global(&self, id: Id, key: &str) -> bool {
        matches!(self.val(id), Value::Global(name) if *name == key)
    }

    fn number(&self, id: Id) -> Option<f64> {
        match self.val(id) {
            Value::Number(n) => Some(*n),
            Value::Field(base, "MIN_VALUE") if self.global(*base, "Number") => Some(f64::from_bits(1)),
            Value::Field(base, "EPSILON") if self.global(*base, "Number") => Some(f64::EPSILON),
            _ => None,
        }
    }

    fn and(&mut self, at: Origin, a: Id, b: Id) -> Id {
        if a == ALWAYS {
            b
        } else if b == ALWAYS || a == b {
            a
        } else {
            self.node(at, ALWAYS, Value::And(a, b))
        }
    }

    fn merge(&mut self, at: Origin, left: &mut State, right: State) {
        let (a, b) = (left.guard, right.guard);
        for (x, y) in left.locals.iter_mut().zip(right.locals) {
            if *x == UNKNOWN {
                *x = y;
            } else if y != UNKNOWN && *x != y {
                *x = self.node(at, ALWAYS, Value::Choice(b, y, *x));
            }
        }
        left.guard = if a == b { a } else { self.node(at, ALWAYS, Value::Or(a, b)) };
    }

    fn test(&mut self, at: Origin, locals: &[Id], on: Local, test: &Test) -> Id {
        let v = |i: Local| locals[i as usize];
        let a = v(on);
        let mut literal = |value| self.node(at, ALWAYS, value);
        let value = match *test {
            Test::Truthy => return a,
            Test::Nullish => Value::Binary(BinOp::Eq, a, literal(Value::Null)),
            Test::Null => Value::Binary(BinOp::StrictEq, a, literal(Value::Null)),
            Test::Undefined => Value::Binary(BinOp::StrictEq, a, literal(Value::Undefined)),
            Test::TypeOf(key) => {
                let text = &self.p.files[at.body.file(self.p)].atoms[key as usize];
                let ty = self.node(at, ALWAYS, Value::Unary(UnOp::TypeOf, a));
                Value::Binary(BinOp::StrictEq, ty, self.node(at, ALWAYS, Value::Text(text)))
            }
            Test::Eq { other, strict } => Value::Binary(if strict { BinOp::StrictEq } else { BinOp::Eq }, a, v(other)),
            Test::Compare(c, other) => Value::Binary(
                match c {
                    Cmp::Lt => BinOp::Lt,
                    Cmp::Le => BinOp::Le,
                    Cmp::Gt => BinOp::Gt,
                    Cmp::Ge => BinOp::Ge,
                },
                a,
                v(other),
            ),
            Test::InstanceOf(class) => Value::Binary(BinOp::InstanceOf, a, v(class)),
            Test::In { key } => Value::Binary(BinOp::In, v(key), a),
            Test::Call(i) => return at.body.flow(self.p).unwrap().ops[i as usize].defines().map_or(UNKNOWN, v),
            _ => Value::Unknown,
        };
        self.node(at, ALWAYS, value)
    }

    fn visit(&mut self, owner: Body, args: &[Id], inherited: Id) -> Id {
        self.invoke(owner, args, inherited, UNKNOWN)
    }

    fn invoke(&mut self, owner: Body, args: &[Id], inherited: Id, receiver: Id) -> Id {
        let p = self.p;
        let file = owner.file(p);
        let Some(body) = owner.flow(p) else { return UNKNOWN };
        if body.opaque
            || body.order.is_empty()
            || self.stack.contains(&owner)
            || self.stack.len() >= 16
            || p.files[file].kind != FileKind::Source
        {
            return UNKNOWN;
        }
        self.stack.push(owner);
        let mut locals = vec![UNKNOWN; body.locals.len()];
        let cx = if let Body::Function(id) = owner {
            for i in 0..Local::from(body.params) {
                let v = args
                    .get(i as usize)
                    .copied()
                    .or_else(|| self.providers.get(&(id, i)).copied())
                    .unwrap_or_else(|| self.node(self.origin(id), ALWAYS, Value::Input(id, i)));
                if self.demand == Demand::Range
                    && v != UNKNOWN
                    && let Some(t) = p.function(id).params.get(i as usize).and_then(|param| param.type_text.as_deref())
                {
                    let bits = match t {
                        "Uint8Array" | "Buffer" => 8,
                        "Uint16Array" => 16,
                        "Uint32Array" => 32,
                        _ => 0,
                    };
                    if bits > 0 {
                        self.widths.insert(v, bits);
                    }
                }
                locals[i as usize] = v;
                if body.locals[i as usize].captured {
                    self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(i)), v);
                }
            }
            locals[body.this() as usize] =
                if receiver == UNKNOWN { self.node(self.origin(id), ALWAYS, Value::Object(AllocKind::Object)) } else { receiver };
            if self.demand == Demand::Slot {
                self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(body.this())), locals[body.this() as usize]);
            }
            Cx::new(p, &p.summaries, id)
        } else {
            None
        };
        let joins = joins(body);
        let mut resumed = vec![None; body.blocks.len()];
        let mut incoming = vec![None; body.blocks.len()];
        incoming[0] = Some(State { guard: ALWAYS, locals });
        let mut returns = None;
        let mut seen = BTreeSet::new();
        for &(block, _) in &body.order {
            let Some(mut state) = incoming[block as usize].take() else { continue };
            if let Some(path) = resumed[block as usize] {
                state.guard = path;
            }
            if let Some(join) = joins[block as usize] {
                resumed[join].get_or_insert(state.guard);
            }
            seen.insert(block);
            let b = &body.blocks[block as usize];
            let at = Origin { body: owner, span: b.span };
            let guard = self.and(at, inherited, state.guard);
            for (i, op) in body.block_ops(block) {
                let point = Origin { body: owner, span: body.spans[i as usize] };
                let next = self.step(point, guard, cx.as_ref(), i, op, &state.locals);
                if let Some(to) = op.defines() {
                    state.locals[to as usize] = next;
                    if body.locals[to as usize].captured
                        && let Body::Function(id) = owner
                    {
                        self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(to)), next);
                    }
                }
            }
            let mut successor = |tr: &mut Self, dest, u: State| {
                if seen.contains(&dest) {
                    tr.retries.push(u.guard);
                    return;
                }
                let slot = &mut incoming[dest as usize];
                if let Some(prev) = slot {
                    tr.merge(at, prev, u);
                } else {
                    *slot = Some(u);
                }
            };
            match b.term {
                Term::Branch { on, ref test, then, otherwise } => {
                    let condition = self.test(at, &state.locals, on, test);
                    self.tests.push(condition);
                    let neg = self.node(at, ALWAYS, Value::Unary(UnOp::Not, condition));
                    let mut alt = state.clone();
                    state.guard = self.and(at, state.guard, condition);
                    alt.guard = self.and(at, alt.guard, neg);
                    successor(self, then, state);
                    successor(self, otherwise, alt);
                }
                Term::Goto(dest) => successor(self, dest, state),
                Term::Return(Some(local)) => {
                    let v = state.locals[local as usize];
                    returns = Some(match returns {
                        Some(old) => self.node(at, ALWAYS, Value::Choice(state.guard, v, old)),
                        None => v,
                    });
                }
                _ => {}
            }
        }
        self.stack.pop();
        returns.unwrap_or(UNKNOWN)
    }

    fn record_update(&mut self, old: Id, value: Id) {
        if let Value::Binary(BinOp::Add | BinOp::Sub, a, b) = *self.val(value)
            && a == old
            && self.number(b) == Some(1.)
        {
            self.updates.push(value);
        }
    }

    fn step(&mut self, at: Origin, guard: Id, cx: Option<&Cx<'p>>, i: u32, op: &Op, locals: &[Id]) -> Id {
        let p = self.p;
        let file = at.body.file(p);
        let atom = |a: u32| p.files[file].atoms[a as usize].as_str();
        let v = |index: Local| locals[index as usize];
        let value = match *op {
            Op::Const { ref value, .. } => match *value {
                Const::Undefined => Value::Undefined,
                Const::Null => Value::Null,
                Const::Number(n) => Value::Number(n),
                Const::BigInt(a) if atom(a).trim_end_matches('n') == "1" => Value::Number(1.),
                Const::String(a) => Value::Text(atom(a)),
                Const::Bool(b) => Value::Bool(b),
                _ => Value::Unknown,
            },
            Op::Alloc { kind, .. } => Value::Object(kind),
            Op::Closure { function, .. } => Value::Function(p.functions_of(file).start + function),
            Op::Await { .. } if self.demand == Demand::Slot => Value::Unknown,
            Op::Assert { from, .. } | Op::Copy { from, .. } | Op::Spread { from, .. } | Op::Await { of: from, .. } => return v(from),
            Op::LoadOuter { slot: Slot::Global(k), .. } => Value::Global(atom(k)),
            Op::LoadOuter { ref slot, .. } => {
                if self.demand == Demand::Constant
                    && let Slot::Import { import, name } = *slot
                    && let Some(target) = p.imports.target(file, import)
                    && let Some(&exports) = self.exports.get(&target)
                {
                    if atom(name) == "*" {
                        return exports;
                    }
                    if let Some(value) = self.field(exports, atom(name)) {
                        return value;
                    }
                }
                let Some(key) = Place::binding(p, file, slot, None) else { return UNKNOWN };
                if let Some(&v) = self.bindings.get(&key) {
                    return v;
                }
                if matches!(self.demand, Demand::Slot | Demand::Invalidation | Demand::Constant) {
                    let v = self.node(at, guard, Value::Unknown);
                    self.bindings.insert(key, v);
                    return v;
                }
                return UNKNOWN;
            }
            Op::StoreOuter { ref slot, from } => {
                if let Some(key) = Place::binding(p, file, slot, None) {
                    if matches!(self.demand, Demand::Slot | Demand::Histogram)
                        && let Some(&old) = self.bindings.get(&key)
                    {
                        self.record_update(old, v(from));
                    }
                    self.bindings.insert(key, v(from));
                }
                return UNKNOWN;
            }
            Op::Load { base, ref key, .. } => {
                let base = v(base);
                match *key {
                    Key::Static(k) => {
                        let k = atom(k);
                        if let Some(value) = self.field(base, k) {
                            return value;
                        }
                        if self.global(base, "globalThis") {
                            Value::Global(k)
                        } else {
                            if matches!(k, "toPrimitive" | "hasInstance") && self.global(base, "Symbol") {
                                self.overrides.insert((file, k));
                            }
                            let next = self.node(at, guard, Value::Field(base, k));
                            if base != UNKNOWN {
                                self.fields.entry(base).or_default().insert(k.into(), next);
                            }
                            return next;
                        }
                    }
                    Key::Index(k) => Value::Index(base, Some(k)),
                    Key::Dynamic(_) => Value::Index(base, None),
                }
            }
            Op::Store { base, ref key, from } => {
                if let Key::Dynamic(index) = *key
                    && matches!(self.demand, Demand::Histogram | Demand::Setter)
                {
                    self.stores.push((v(base), v(index), v(from)));
                }
                let k = match *key {
                    Key::Static(k) => atom(k).into(),
                    Key::Index(n) => n.to_string(),
                    Key::Dynamic(_) => return UNKNOWN,
                };
                if self.demand == Demand::Constant && matches!(at.body, Body::Module(_)) {
                    if self.global(v(base), "module") && k == "exports" {
                        self.exports.insert(file, v(from));
                    }
                    if self.global(v(base), "exports") {
                        let object = *self.exports.entry(file).or_insert(v(base));
                        self.fields.entry(object).or_default().insert(k.clone(), v(from));
                    }
                }
                if v(base) != UNKNOWN {
                    if matches!(self.demand, Demand::Slot | Demand::Histogram)
                        && let Some(old) = self.field(v(base), &k)
                    {
                        self.record_update(old, v(from));
                    }
                    self.fields.entry(v(base)).or_default().insert(k, v(from));
                }
                return UNKNOWN;
            }
            Op::Unary { op: UnOp::Neg, a, .. } if let Some(n) = self.number(v(a)) => Value::Number(-n),
            Op::Unary { op, a, .. } => Value::Unary(op, v(a)),
            Op::Binary { op, a, b, .. } => match (op, self.number(v(a)), self.number(v(b))) {
                (BinOp::Exp, Some(base), Some(power)) => Value::Number(base.powf(power)),
                _ => Value::Binary(op, v(a), v(b)),
            },
            Op::Iterate { of, .. } => Value::Element(v(of)),
            Op::Concat { ref parts, .. } => Value::TextParts(
                parts
                    .iter()
                    .map(|piece| match *piece {
                        Piece::Hole(l) => v(l),
                        Piece::Text(a) => self.node(at, guard, Value::Text(atom(a))),
                    })
                    .collect(),
            ),
            Op::Call { ref callee, this, ref args, new, .. } => {
                let receiver = this.map_or(UNKNOWN, v);
                let inputs: Vec<_> = args.iter().map(|a| v(a.value)).collect();
                let target = cx.map(|c| observe::target(c, i));
                let callee_value = match *callee {
                    CalleeRef::Value(l) => v(l),
                    CalleeRef::Site(_)
                        if this.is_none()
                            && matches!(
                                self.demand,
                                Demand::Elapsed
                                    | Demand::Invalidation
                                    | Demand::Slot
                                    | Demand::Constant
                                    | Demand::Setter
                                    | Demand::Histogram
                            ) =>
                    {
                        let body = at.body.flow(p).unwrap();
                        (0..i as usize)
                            .rev()
                            .find_map(|n| match body.ops[n] {
                                Op::LoadOuter { to, .. } if body.spans[n].start == at.span.start => Some(v(to)),
                                _ => None,
                            })
                            .unwrap_or(UNKNOWN)
                    }
                    _ => UNKNOWN,
                };
                if self.demand == Demand::Invalidation
                    && let Value::Field(base, "isArray") = *self.val(callee_value)
                    && self.global(base, "Array")
                {
                    return self.node(at, guard, Value::Call { receiver: base, name: "isArray", args: inputs, new });
                }
                let name = match target {
                    Some(ResolvedTarget::Method { name, .. } | ResolvedTarget::Global { name, .. }) => name,
                    Some(ResolvedTarget::Imported { name, .. }) if self.demand == Demand::Invalidation => name,
                    _ => match *callee {
                        CalleeRef::Member { key } | CalleeRef::Global(key) => atom(key),
                        _ => match self.val(callee_value) {
                            Value::Global(s) => *s,
                            _ => "",
                        },
                    },
                };
                if self.demand == Demand::Setter
                    && name == "register"
                    && self.global(receiver, "System")
                    && let Some(&last) = inputs.last()
                    && let Value::Function(f) = *self.val(last)
                {
                    self.registrations.insert(f, at);
                }
                if self.demand == Demand::Constant
                    && new
                    && cx.is_some()
                    && let Some(proto) = self.field(callee_value, "prototype")
                    && let Some(ctor) = self.field(proto, "constructor")
                    && let Value::Function(f) = *self.val(ctor)
                {
                    let obj = self.node(at, guard, Value::Object(AllocKind::Object));
                    self.invoke(Body::Function(f), &inputs, guard, obj);
                    self.patch_methods(callee_value, obj, guard);
                    return obj;
                }
                if self.demand == Demand::Elapsed
                    && matches!(at.body, Body::Module(_))
                    && let [arity, callback] = inputs.as_slice()
                    && let Value::Function(f) = *self.val(*callback)
                    && self.number(*arity).is_some_and(|n| n >= 1. && n <= p.function(f).params.len() as f64)
                {
                    return *callback;
                }
                if self.demand == Demand::Slot
                    && new
                    && (name == "Promise" || name.is_empty())
                    && cx.is_some()
                    && let Some(&cb) = inputs.first()
                    && let Value::Function(f) = *self.val(cb)
                {
                    self.visit(Body::Function(f), &[], guard);
                }
                if matches!(self.demand, Demand::Setter | Demand::Histogram)
                    && matches!(name, "map" | "forEach")
                    && let Some(&cb) = inputs.first()
                    && let Value::Function(f) = *self.val(cb)
                {
                    let item = self.node(at, guard, Value::Element(receiver));
                    let mapped = self.visit(Body::Function(f), &[item, UNKNOWN, receiver], guard);
                    if name == "map" {
                        return mapped;
                    }
                }
                if self.demand == Demand::Invalidation
                    && name == "forEach"
                    && let Some(&cb) = inputs.first()
                    && let Value::Function(f) = *self.val(cb)
                {
                    let key = self.node(at, guard, Value::Element(receiver));
                    self.visit(Body::Function(f), &[UNKNOWN, key, receiver], guard);
                }
                if self.demand == Demand::Query
                    && let Some((&first, holes)) = inputs.split_first()
                    && matches!(self.val(first), Value::Object(AllocKind::Array))
                    && self.at(first).span == at.span
                    && matches!(callee, CalleeRef::Value(_))
                {
                    return self.tagged(at, guard, holes);
                }
                if new
                    && self.demand == Demand::Evaluator
                    && let Some(proto) = self.field(callee_value, "prototype")
                    && let Some(ctor) = self.field(proto, "constructor")
                    && let Value::Function(id) = *self.val(ctor)
                {
                    for (n, &arg) in inputs.iter().enumerate() {
                        self.providers.insert((id, n as Local), arg);
                    }
                }
                let function = match target {
                    Some(ResolvedTarget::Function(id)) => Some(id),
                    _ => match self.val(self.field(receiver, name).unwrap_or(callee_value)) {
                        Value::Function(id) => Some(*id),
                        _ => None,
                    },
                };
                if !new
                    && (self.demand == Demand::Range || at.body != Body::Module(file))
                    && let Some(id) = function
                    && !args.iter().any(|a| a.spread)
                    && !self.stack.contains(&Body::Function(id))
                {
                    let this = if self.demand == Demand::Slot { receiver } else { UNKNOWN };
                    let result = self.invoke(Body::Function(id), &inputs, guard, this);
                    if self.demand == Demand::Constant {
                        self.calls.push(Invocation { at, function: id, args: inputs.clone(), result });
                    }
                    if self.demand != Demand::Range || !matches!(self.val(result), Value::Object(_)) {
                        return result;
                    }
                    if let Some(&arg) = inputs.first()
                        && let Value::Function(f) = *self.val(arg)
                        && self.fields.get(&result).is_some_and(|m| m.values().any(|&v| v == arg))
                    {
                        return self.visit(Body::Function(f), &[], guard);
                    }
                    return result;
                }
                if self.demand == Demand::Range
                    && name == "BigInt"
                    && let [arg] = inputs.as_slice()
                {
                    return *arg;
                }
                if self.demand == Demand::Invalidation
                    && let Some(ResolvedTarget::Imported { module, resolution: crate::model::Resolution::External(_), .. }) = target
                {
                    self.imported.insert(self.nodes.len(), module);
                }
                Value::Call { receiver, name, args: inputs, new }
            }
            _ => Value::Unknown,
        };
        self.node(at, guard, value)
    }

    // The synthetic strings array and tag call share a span. Only its literal gaps are absent from the IR.
    fn tagged(&mut self, at: Origin, guard: Id, holes: &[Id]) -> Id {
        let Some((_, tail)) = at.source(self.p).split_once('`') else { return UNKNOWN };
        let Some(mut tail) = tail.strip_suffix('`') else { return UNKNOWN };
        let mut parts = vec![];
        for &hole in holes {
            let Some((literal, after)) = tail.split_once("${") else { return UNKNOWN };
            let origin = self.at(hole);
            let expression = origin.source(self.p);
            let rest = if origin.body == at.body && !expression.is_empty() && after.trim_start().starts_with(expression) {
                after.trim_start()[expression.len()..].trim_start().strip_prefix('}')
            } else {
                after.split_once('}').filter(|(expr, _)| !expr.contains('{')).map(|(_, tail)| tail)
            };
            let Some(rest) = rest else { return UNKNOWN };
            parts.push(self.node(at, guard, Value::Text(literal)));
            parts.push(hole);
            tail = rest;
        }
        parts.push(self.node(at, guard, Value::Text(tail)));
        self.node(at, guard, Value::TextParts(parts))
    }
}

impl Trace<'_> {
    fn input_name(&self, id: Id) -> Option<&str> {
        match *self.val(id) {
            Value::Input(f, i) => self.p.function(f).params.get(i as usize)?.name.as_deref(),
            Value::Field(_, k) => Some(k),
            _ => None,
        }
    }

    fn guard(&self, id: Id, param: Id, budget: &mut usize) -> GuardExpr {
        use GuardExpr as G;
        if *budget == 0 {
            return G::Opaque("guard is outside the bounded comparison model".into());
        }
        *budget -= 1;
        if id == param {
            return G::Param;
        }
        let mut sub = |v| Box::new(self.guard(v, param, budget));
        match *self.val(id) {
            Value::Bool(v) => G::Bool(v),
            Value::Null => G::Null,
            Value::Undefined | Value::Global("undefined") => G::Undefined,
            Value::Number(n) if n.fract() == 0. => G::Number(n as i64),
            Value::Text(s) => G::Str(s.into()),
            Value::Unary(UnOp::Not, v) => G::Not(sub(v)),
            Value::Unary(UnOp::TypeOf, v) => G::TypeOf(sub(v)),
            Value::And(a, b) => G::Logical { op: LogicalOp::And, left: sub(a), right: sub(b) },
            Value::Or(a, b) => G::Logical { op: LogicalOp::Or, left: sub(a), right: sub(b) },
            Value::Choice(t, a, b) => G::Conditional { test: sub(t), consequent: sub(a), alternate: sub(b) },
            Value::Binary(BinOp::In, key, obj) if matches!((self.val(key), self.val(param)), (Value::Text(k), Value::Field(base, name)) if obj == *base && k == name) => {
                G::ParamPresent
            }
            Value::Binary(bin, a, b) => {
                let op = match bin {
                    BinOp::Eq => CmpOp::LooseEq,
                    BinOp::NotEq => CmpOp::LooseNeq,
                    BinOp::StrictEq => CmpOp::StrictEq,
                    BinOp::StrictNotEq => CmpOp::StrictNeq,
                    BinOp::Lt => CmpOp::Lt,
                    BinOp::Gt => CmpOp::Gt,
                    BinOp::Le => CmpOp::Le,
                    BinOp::Ge => CmpOp::Ge,
                    _ => return G::Opaque("non-comparison in pagination guard".into()),
                };
                G::Binary { op, left: sub(a), right: sub(b) }
            }
            Value::Call { receiver, name, ref args, .. } if args.len() == 1 && (self.global(receiver, "Number") || receiver == UNKNOWN) => {
                match name {
                    "isFinite" | "isInteger" | "isSafeInteger" => G::IsFiniteNumber(sub(args[0])),
                    "isNaN" => G::IsNaN { global: receiver == UNKNOWN, arg: sub(args[0]) },
                    _ => G::Opaque("unverified pagination predicate".into()),
                }
            }
            _ => G::OtherIdent(self.input_name(id).unwrap_or("unresolved guard").into()),
        }
    }
}

#[derive(Clone, Copy)]
enum Sql<'p> {
    Word(&'p str, Id),
    Hole(Id, Id),
    Open,
    Close,
    Raw,
}

impl<'p> Trace<'p> {
    fn sql_parts(&self, v: Id, guard: Id, out: &mut Vec<Sql<'p>>, budget: &mut usize) {
        if *budget == 0 {
            return;
        }
        *budget -= 1;
        let mut append = |id, guard| self.sql_parts(id, guard, out, budget);
        match self.val(v) {
            Value::Text(s) => {
                let mut rest = *s;
                while !rest.is_empty() {
                    if let Some(after) = rest.strip_prefix("--") {
                        rest = after.split_once('\n').map_or("", |(_, s)| s);
                        continue;
                    }
                    if let Some(after) = rest.strip_prefix("/*") {
                        rest = after.split_once("*/").map_or("", |(_, s)| s);
                        continue;
                    }
                    let c = rest.chars().next().unwrap();
                    if c.is_alphanumeric() || c == '_' {
                        let n = rest.find(|ch: char| !(ch.is_alphanumeric() || ch == '_')).unwrap_or(rest.len());
                        out.push(Sql::Word(&rest[..n], v));
                        rest = &rest[n..];
                        continue;
                    }
                    rest = &rest[c.len_utf8()..];
                    match c {
                        '(' => out.push(Sql::Open),
                        ')' => out.push(Sql::Close),
                        '\'' | '"' | '`' => rest = rest.split_once(c).map_or("", |(_, s)| s),
                        _ => {}
                    }
                }
            }
            Value::TextParts(parts) => {
                for &part in parts {
                    append(part, guard)
                }
            }
            Value::Binary(BinOp::Add, a, b) => {
                append(*a, guard);
                append(*b, guard);
            }
            Value::Choice(_, a, b) if self.number(*a).is_some() || self.number(*b).is_some() => out.push(Sql::Hole(v, guard)),
            Value::Choice(t, a, b) => {
                // A compound append already contains the old prefix.
                if matches!(self.val(*a), Value::Binary(BinOp::Add, l, _) if l == b) {
                    append(*a, guard)
                } else if matches!(self.val(*b), Value::Binary(BinOp::Add, l, _) if l == a) {
                    append(*b, guard)
                } else {
                    for &arm in [a, b] {
                        if !matches!(self.val(arm), Value::Undefined | Value::Null | Value::Global("undefined") | Value::Bool(false)) {
                            let path = self.nodes[arm].guard;
                            append(arm, if path == ALWAYS { *t } else { path });
                        }
                    }
                }
            }
            Value::Call { receiver, name: "join", .. } if matches!(self.val(*receiver), Value::Object(AllocKind::Array)) => {
                let mut index = 0;
                while let Some(item) = self.field(*receiver, &index.to_string()) {
                    append(item, guard);
                    index += 1;
                }
                for n in &self.nodes[*receiver..v] {
                    if let Value::Call { receiver: r, name: "push", args, .. } = &n.value
                        && receiver == r
                    {
                        for &item in args {
                            append(item, n.guard);
                        }
                    }
                }
            }
            Value::Call { name: "raw", .. } => out.push(Sql::Raw),
            _ => out.push(Sql::Hole(v, guard)),
        }
    }

    fn clause(&self, kind: ClauseKind, word: Id, next: Sql) -> Option<ClauseIr> {
        let (value, guard) = match next {
            Sql::Word(s, _) => (ClauseValue::Literal(s.parse().ok()?), GuardExpr::Bool(true)),
            Sql::Hole(v, g) => {
                let guard = if g != ALWAYS { g } else { self.nodes[word].guard };
                let (input, default) = match *self.val(v) {
                    Value::Choice(_, a, b) if self.number(a).is_some() => (b, self.number(a)),
                    Value::Choice(_, a, b) if self.number(b).is_some() => (a, self.number(b)),
                    _ => (v, None),
                };
                let (optional, coercion) = match *self.val(input) {
                    Value::Input(f, i) => {
                        let p = self.p.function(f).params.get(i as usize)?;
                        (p.optional || p.type_text.as_ref().is_none_or(|ty| ty.contains("undefined") || ty.contains("null")), None)
                    }
                    Value::Field(..) => (true, None),
                    Value::Number(n) => return Some(self.literal_clause(kind, word, n as i64)),
                    _ => (false, Some("unverified numeric value".to_string())),
                };
                let name = self.input_name(input).unwrap_or("value").to_string();
                let value = ClauseValue::Param {
                    name,
                    root: None,
                    optional,
                    default_value: default.map(|n| n as i64),
                    coercion,
                    explicit_zero_sentinel: default == Some(0.),
                };
                (value, self.guard(guard, v, &mut 128))
            }
            _ => return None,
        };
        let site = self.at(word).site(self.p, kind.keyword());
        Some(ClauseIr { kind, guard, value, guard_excerpt: site.excerpt.clone(), site, fragment_var: None, tag_name: None })
    }

    fn literal_clause(&self, kind: ClauseKind, word: Id, n: i64) -> ClauseIr {
        ClauseIr {
            kind,
            guard: GuardExpr::Bool(true),
            value: ClauseValue::Literal(n),
            site: self.at(word).site(self.p, kind.keyword()),
            guard_excerpt: "unconditional".into(),
            fragment_var: None,
            tag_name: None,
        }
    }

    fn block(&self, tokens: &[Sql], depth: usize, unknown: &mut Option<String>) -> Option<QueryBlockIr> {
        if depth > super::limits::MAX_NESTED_BLOCKS {
            *unknown = Some("nested query exceeds the proof scope".into());
            return None;
        }
        let mut kind = QueryBlockKind::SimpleSelect;
        let (mut select, mut limit, mut offset) = (false, None, None);
        let mut children = vec![];
        let mut holes = 0;
        let mut i = 0;
        while i < tokens.len() {
            let item = tokens[i];
            i += 1;
            let next = tokens.get(i).copied();
            match item {
                Sql::Open => {
                    let start = i;
                    let mut nesting = 1;
                    while i < tokens.len() && nesting > 0 {
                        match tokens[i] {
                            Sql::Open => nesting += 1,
                            Sql::Close => nesting -= 1,
                            _ => {}
                        }
                        i += 1;
                    }
                    if nesting == 0
                        && let Some(inner) = self.block(&tokens[start..i - 1], depth + 1, unknown)
                    {
                        children.push(Box::new(inner));
                    }
                }
                Sql::Hole(..) => holes += 1,
                Sql::Raw if limit.is_some() || offset.is_some() => *unknown = Some("unverified raw SQL after pagination".into()),
                Sql::Raw => holes += 1,
                Sql::Word(word, id) => match word.to_ascii_uppercase().as_str() {
                    "SELECT" => select = true,
                    "UNION" if matches!(next, Some(Sql::Word(s, _)) if s.eq_ignore_ascii_case("all")) => {
                        kind = QueryBlockKind::CompoundUnionAll
                    }
                    "UNION" | "INTERSECT" | "EXCEPT" => kind = QueryBlockKind::UnsupportedSetOp(word.into()),
                    "LIMIT" | "OFFSET" => {
                        if matches!(next, Some(Sql::Raw)) {
                            *unknown = Some("unverified raw pagination value".into());
                        }
                        let (k, dest) = if word.eq_ignore_ascii_case("limit") {
                            (ClauseKind::Limit, &mut limit)
                        } else {
                            (ClauseKind::Offset, &mut offset)
                        };
                        if let Some(c) = next.and_then(|t| self.clause(k, id, t)) {
                            if dest.replace(c).is_some() {
                                *unknown = Some("multiple pagination clauses".into())
                            }
                            i += 1;
                        }
                    }
                    "FETCH" if matches!(next, Some(Sql::Word(s, _)) if s.eq_ignore_ascii_case("first") || s.eq_ignore_ascii_case("next")) => {
                        *unknown = Some("unsupported FETCH pagination".into())
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        if !select && matches!(kind, QueryBlockKind::SimpleSelect) {
            if holes < 3 && children.len() < 2 {
                return None;
            }
            kind = QueryBlockKind::CompoundUnionAll;
        }
        let mut children = children.into_iter();
        let (inner, left, right) =
            if kind == QueryBlockKind::CompoundUnionAll { (None, children.next(), children.next()) } else { (children.next(), None, None) };
        Some(QueryBlockIr { kind, limit, offset, inner, left, right })
    }
}

fn presence_check(p: &Program, id: FunctionId, limit: Option<&ClauseIr>) -> Option<StudySite> {
    let ClauseValue::Param { name, .. } = &limit?.value else { return None };
    let class = p.function(id).class.as_ref()?;
    let file = p.calls.functions[id].0;
    let facts = &p.files[file];
    for owner in p.functions_of(file) {
        if owner == id || p.function(owner).class.as_ref() != Some(class) {
            continue;
        }
        let Some(body) = Body::Function(owner).flow(p) else { continue };
        for b in &body.blocks {
            let Term::Branch { on, test: Test::Undefined | Test::Nullish, .. } = b.term else { continue };
            let ops = &body.ops[b.ops.start as usize..b.ops.end as usize];
            if let Some(Op::Load { key: Key::Static(k), .. }) = ops.iter().rev().find(|op| op.defines() == Some(on))
                && facts.atoms[*k as usize] == *name
            {
                let at = Origin { body: Body::Function(owner), span: b.span };
                return Some(at.site(p, "independent presence check"));
            }
        }
    }
    None
}

pub(super) fn queries(p: &Program) -> Vec<LimitQueryIr> {
    collect(p, Demand::Query, |tr, id, result, _| {
        let mut tokens = vec![];
        let mut budget = 512;
        tr.sql_parts(result, ALWAYS, &mut tokens, &mut budget);
        let mut unknown_reason = (budget == 0).then(|| "SQL assembly exceeds the proof scope".into());
        let block = tr.block(&tokens, 1, &mut unknown_reason)?;
        if block.limit.is_none()
            && block.offset.is_none()
            && block.inner.as_ref().is_none_or(|c| c.limit.is_none())
            && unknown_reason.is_none()
        {
            return None;
        }
        let (path, source_digest) = tr.digest(p.calls.functions[id].0);
        let assembly_site = tr.at(result).site(p, "SQL query assembly");
        let fn_name = p.function(id).label().to_string();
        let fragment_count = tokens.iter().filter(|t| matches!(t, Sql::Hole(..))).count();
        let nesting_depth = block.depth();
        let independent_presence_site = presence_check(p, id, block.limit.as_ref());
        Some(LimitQueryIr {
            path,
            source_digest,
            fn_name,
            assembly_site,
            block,
            fragment_count,
            nesting_depth,
            independent_presence_site,
            unknown_reason,
        })
    })
}

struct Affine {
    scaled: Id,
    lo: Id,
    hi: Id,
    draw: Id,
    transform: TransformKind,
}

impl Trace<'_> {
    fn affine(&self, scaled: Id) -> Option<Affine> {
        let Value::Binary(BinOp::Add, a, b) = *self.val(scaled) else { return None };
        for (lo, product) in [(a, b), (b, a)] {
            let Value::Binary(BinOp::Mul, x, y) = *self.val(product) else { continue };
            for (width, draw) in [(x, y), (y, x)] {
                if let Value::Binary(BinOp::Sub, hi, low) = *self.val(width)
                    && low == lo
                    && lo != hi
                    && !matches!(self.val(draw), Value::Input(..))
                {
                    let transform = if matches!(self.val(draw), Value::Call { receiver, name: "pow" | "sqrt" | "round" | "floor", .. } if self.global(*receiver, "Math"))
                    {
                        TransformKind::NonAffine { detail: self.at(draw).source(self.p).into() }
                    } else {
                        TransformKind::CanonicalAffine
                    };
                    return Some(Affine { scaled, lo, hi, draw, transform });
                }
            }
        }
        if let Value::Binary(BinOp::Mul, weight, lo) = *self.val(a)
            && let Value::Binary(BinOp::Sub, one, draw) = *self.val(weight)
            && self.number(one) == Some(1.)
            && let Value::Binary(BinOp::Mul, d, hi) = *self.val(b)
            && d == draw
        {
            return Some(Affine {
                scaled,
                lo,
                hi,
                draw,
                transform: TransformKind::ChangedRoundingOrder { detail: "convex combination".into() },
            });
        }
        None
    }

    fn result_map(&self, result: Id) -> Option<Affine> {
        let mut pending = vec![result];
        let mut seen = BTreeSet::new();
        while let Some(v) = pending.pop() {
            if !seen.insert(v) {
                continue;
            }
            match self.val(v) {
                Value::Choice(_, a, b) => pending.extend([*a, *b]),
                Value::Call { receiver, name: "min" | "max", args, .. } if self.global(*receiver, "Math") => pending.extend(args),
                _ => {
                    if let Some(map) = self.affine(v) {
                        return Some(map);
                    }
                }
            }
        }
        None
    }

    // A set bit represents one occupied position in an unsigned integer assembled from disjoint pieces.
    fn bits(&self, v: Id, budget: &mut usize) -> Option<u64> {
        *budget = budget.checked_sub(1)?;
        match *self.val(v) {
            Value::Index(base, _) => Some((1u64 << self.widths.get(&base)?) - 1),
            Value::Binary(BinOp::UShr, _, shift) => Some(u64::from(u32::MAX >> (self.number(shift)? as u32 & 31))),
            Value::Binary(BinOp::BitAnd, a, b) => {
                let mask = self.number(b).or_else(|| self.number(a))? as u64;
                (mask <= u64::from(u32::MAX) && (mask + 1).is_power_of_two()).then_some(mask)
            }
            Value::Binary(BinOp::Add | BinOp::BitOr, a, b) => {
                let (x, y) = (self.bits(a, budget)?, self.bits(b, budget)?);
                (x & y == 0).then_some(x | y)
            }
            Value::Binary(BinOp::Mul, a, b) => {
                let (x, scale) = if let Some(n) = self.number(a) { (b, n) } else { (a, self.number(b)?) };
                let n = scale as u64;
                if !n.is_power_of_two() || n as f64 != scale {
                    return None;
                }
                self.bits(x, budget)?.checked_mul(n)
            }
            _ => None,
        }
    }

    fn fraction(&self, draw: Id) -> FractionSource {
        let detail = self.at(draw).source(self.p).to_string();
        let ratio = match *self.val(draw) {
            Value::Call { receiver, name: "random", .. } if self.global(receiver, "Math") => return FractionSource::MathRandom,
            Value::Binary(BinOp::Div, n, d) => self.number(d).map(|den| (n, den)),
            Value::Binary(BinOp::Mul, a, b) => self.number(a).map(|n| (b, 1. / n)).or_else(|| self.number(b).map(|n| (a, 1. / n))),
            _ => None,
        };
        if let Some((n, scale)) = ratio {
            if scale == (1u64 << 53) as f64 && self.bits(n, &mut 128) == Some((1u64 << 53) - 1) {
                FractionSource::Bits53 { detail }
            } else {
                FractionSource::Non53Bit { detail }
            }
        } else {
            FractionSource::Unverified { reason: detail }
        }
    }

    fn clamp(&self, result: Id, m: &Affine) -> Option<Id> {
        let Value::Call { receiver, name: "min", args, .. } = self.val(result) else { return None };
        if !self.global(*receiver, "Math") || args.len() != 2 || !args.contains(&m.scaled) {
            return None;
        }
        args.iter().copied().find(|&v| v != m.scaled)
    }

    fn contract(&self, id: FunctionId, m: &Affine, result: Id) -> ExclusionContract {
        let (file, index) = self.p.calls.functions[id];
        let facts = &self.p.files[file];
        let span = facts.decls.iter().find(|d| d.function == Some(index)).map_or(self.p.function(id).span, |d| d.span);
        let prefix = self.p.snapshot.text(&facts.path).and_then(|s| s.get(..span.start as usize)).unwrap_or("").trim_end();
        let doc = prefix
            .strip_suffix("*/")
            .and_then(|s| s.rsplit_once("/*"))
            .map(|(_, doc)| doc)
            .or_else(|| prefix.lines().next_back()?.trim().strip_prefix("//"))
            .unwrap_or("")
            .to_ascii_lowercase();
        let interval = doc.split('[').skip(1).find_map(|s| s.split_once(',').and_then(|(_, r)| r.chars().find(|c| matches!(c, ']' | ')'))));
        if interval == Some(']') || doc.contains("closed interval") || doc.contains("inclusive upper") {
            return ExclusionContract::ExplicitClosed { detail: doc.trim().into() };
        }
        if interval == Some(')')
            || [
                "half-open",
                "half open",
                "exclusive upper",
                "upper exclusive",
                "upper-exclusive",
                "upper bound exclusive",
                "excluding the upper",
            ]
            .iter()
            .any(|s| doc.contains(s))
        {
            return ExclusionContract::DocHalfOpen { detail: doc.trim().into() };
        }
        if self.clamp(result, m).is_some() {
            return ExclusionContract::EndpointGuard { detail: self.at(result).source(self.p).into() };
        }
        for &t in &self.tests {
            if let Value::Binary(op, a, b) = *self.val(t) {
                if (a == m.scaled && b == m.hi) || (a == m.hi && b == m.scaled) {
                    return ExclusionContract::EndpointGuard { detail: self.at(t).source(self.p).into() };
                }
                if matches!(op, BinOp::Ge | BinOp::Lt) && a == m.lo && b == m.hi
                    || matches!(op, BinOp::Gt | BinOp::Le) && a == m.hi && b == m.lo
                {
                    return ExclusionContract::RuntimeOrderGuard { detail: self.at(t).source(self.p).into() };
                }
            }
        }
        ExclusionContract::Ambiguous
    }

    // Only the path where rounding hits the excluded endpoint contributes to this proof.
    fn hit_test(&self, t: Id, m: &Affine, hi: f64, budget: &mut usize) -> Option<bool> {
        *budget = budget.checked_sub(1)?;
        let mut check = |v| self.hit_test(v, m, hi, budget);
        let number = |v| {
            if v == m.scaled || v == m.hi {
                Some(hi)
            } else if v == m.lo {
                Some(hi - 1.)
            } else {
                self.number(v)
            }
        };
        match *self.val(t) {
            Value::Unary(UnOp::Not, n) => Some(!check(n)?),
            Value::And(a, b) => Some(check(a)? && check(b)?),
            Value::Or(a, b) => Some(check(a)? || check(b)?),
            Value::Bool(v) => Some(v),
            Value::Call { receiver, name: "isFinite", ref args, .. } if self.global(receiver, "Number") => {
                Some(number(*args.first()?)?.is_finite())
            }
            Value::Binary(op, a, b) => {
                let (x, y) = (number(a)?, number(b)?);
                Some(match op {
                    BinOp::Eq | BinOp::StrictEq => x == y,
                    BinOp::NotEq | BinOp::StrictNotEq => x != y,
                    BinOp::Lt => x < y,
                    BinOp::Gt => x > y,
                    BinOp::Le => x <= y,
                    BinOp::Ge => x >= y,
                    _ => return None,
                })
            }
            _ => None,
        }
    }

    fn hit_value(&self, mut v: Id, m: &Affine, hi: f64) -> Option<Id> {
        while let Value::Choice(test, a, b) = *self.val(v) {
            v = if self.hit_test(test, m, hi, &mut 128)? { a } else { b };
        }
        Some(v)
    }

    fn bit_step(&self, view: Id, adjusted: Id, m: &Affine, sign: f64) -> Option<BitStep> {
        let v = self.hit_value(adjusted, m, sign)?;
        let (bits, step) = match *self.val(v) {
            Value::Binary(BinOp::Add, a, b) if self.number(b) == Some(1.) => (a, BitStep::Add1),
            Value::Binary(BinOp::Sub, a, b) if self.number(b) == Some(1.) => (a, BitStep::Sub1),
            _ => (v, BitStep::Unchanged),
        };
        matches!(self.val(bits), Value::Call { receiver, name: "getBigUint64" | "getBigInt64", .. } if *receiver == view).then_some(step)
    }

    fn endpoint(&self, result: Id, m: &Affine) -> Option<EndpointPolicy> {
        use EndpointPolicy::*;
        let result = self.clamp(result, m).unwrap_or(result);
        let v = self.hit_value(result, m, 1.)?;
        if v == m.scaled {
            if self.retries.iter().any(|&test| self.hit_test(test, m, 1., &mut 128) == Some(true)) {
                return Some(RejectionRetry { mechanism: "draw again on the upper endpoint".into() });
            }
            return Some(Raw);
        }
        if v == m.hi {
            return Some(ClampedToMax);
        }
        if v == m.lo {
            return Some(ClampedToLo);
        }
        match *self.val(v) {
            Value::Binary(BinOp::Sub, hi, delta) if hi == m.hi => {
                Some(SubtractConstant { delta: self.number(delta)?, expr: self.at(v).source(self.p).into() })
            }
            Value::Call { receiver: view, name: "getFloat64", .. } => {
                let mut adjusted = None;
                let mut initialized = false;
                for n in &self.nodes[view..v] {
                    if let Value::Call { receiver, name, args, .. } = &n.value
                        && *receiver == view
                    {
                        match *name {
                            "setFloat64" => initialized = args.get(1) == Some(&m.hi),
                            "setBigUint64" | "setBigInt64" => adjusted = args.get(1).copied(),
                            _ => {}
                        }
                    }
                }
                if !initialized {
                    return None;
                }
                let zero_case = match self.number(self.hit_value(result, m, 0.)?) {
                    Some(n) if n == -f64::from_bits(1) => ZeroCase::NegMinValue,
                    Some(n) if n == f64::from_bits(1) => ZeroCase::PosMinValue,
                    Some(0.) => ZeroCase::Zero,
                    _ => ZeroCase::Fallthrough,
                };
                Some(PrevFloat {
                    zero_case,
                    positive_step: self.bit_step(view, adjusted?, m, 1.)?,
                    negative_step: self.bit_step(view, adjusted?, m, -1.)?,
                    helper_name: None,
                })
            }
            _ => None,
        }
    }
}

pub(super) fn ranges(p: &Program) -> Vec<HalfOpenCandidateIr> {
    collect(p, Demand::Range, |tr, id, result, _| {
        let m = tr.result_map(result)?;
        let (Value::Input(a, _), Value::Input(b, _)) = (tr.val(m.lo), tr.val(m.hi)) else { return None };
        if *a != id || *b != id {
            return None;
        }
        let fraction_source = tr.fraction(m.draw);
        let contract = tr.contract(id, &m, result);
        if matches!(fraction_source, FractionSource::Unverified { .. }) && !contract.proves_exclusive() {
            return None;
        }
        let policy = tr.endpoint(result, &m).unwrap_or_else(|| EndpointPolicy::Opaque { reason: "unverified endpoint fallback".into() });
        let file = p.calls.functions[id].0;
        let mut source_digests = vec![tr.digest(file)];
        let mut sites = vec![tr.origin(id).site(p, "range function")];
        for (v, label) in [(m.draw, "fraction draw"), (m.scaled, "affine map"), (result, "returned range")] {
            let origin = tr.at(v);
            sites.push(origin.site(p, label));
            let digest = tr.digest(origin.body.file(p));
            if !source_digests.contains(&digest) {
                source_digests.push(digest)
            }
        }
        Some(HalfOpenCandidateIr {
            path: p.files[file].path.to_string(),
            fn_name: p.function(id).parent.map_or_else(
                || p.function(id).label().into(),
                |parent| format!("{}.{}", p.files[file].functions[parent].label(), p.function(id).label()),
            ),
            lo_param: tr.input_name(m.lo)?.into(),
            hi_param: tr.input_name(m.hi)?.into(),
            fraction_source,
            contract,
            transform: m.transform,
            policy,
            sites,
            source_digests,
        })
    })
}

impl Trace<'_> {
    fn case(&self, mut path: Id) -> Option<&str> {
        loop {
            let (prefix, test) = if let Value::And(a, b) = *self.val(path) { (Some(a), b) } else { (None, path) };
            if let Value::Binary(BinOp::StrictEq | BinOp::Eq, a, b) = *self.val(test)
                && let (Value::Field(_, "type" | "kind"), Value::Text(label)) = (self.val(a), self.val(b))
            {
                return Some(label);
            }
            path = prefix?;
        }
    }

    fn collection(&self, v: Id) -> CollectionKind {
        match *self.val(v) {
            Value::Call { new: true, name: "Set", receiver: UNKNOWN, .. } => CollectionKind::BuiltInSet,
            Value::Call { new: true, name: "Map", receiver: UNKNOWN, .. } => CollectionKind::BuiltInMap,
            Value::Choice(_, a, b) => {
                let fallback = if matches!(self.val(a), Value::Input(..)) { b } else { a };
                if matches!(self.val(fallback), Value::Call { new: true, .. }) {
                    return self.collection(fallback);
                }
                CollectionKind::Parameterized { detail: "unverified collection alternative".into() }
            }
            _ => CollectionKind::Parameterized { detail: "unverified constructor or receiver".into() },
        }
    }

    fn symbol(&self, v: Id) -> bool {
        matches!(self.val(v), Value::Call { receiver: UNKNOWN, name: "Symbol", new: false, .. })
    }

    fn branches(&self, t: Id, a: Id, b: Id) -> (Id, Id, Id) {
        let t = if let Value::And(_, last) = *self.val(t) { last } else { t };
        if let Value::Unary(UnOp::Not, n) = *self.val(t) { (n, b, a) } else { (t, a, b) }
    }

    fn tagged_key(&self, v: Id) -> (Id, TagPolicy, Option<Id>) {
        let Value::Choice(t, a, b) = *self.val(v) else { return (v, TagPolicy::Untagged, None) };
        let (test, sentinel, raw) = self.branches(t, a, b);
        if !self.symbol(sentinel) {
            return (v, TagPolicy::Untagged, None);
        }
        let negative_zero = |x| self.number(x).is_some_and(|n| n.to_bits() == (-0.0f64).to_bits());
        let policy = match self.val(test) {
            Value::Call { receiver, name: "is", args, .. }
                if self.global(*receiver, "Object") && args.len() == 2 && args.contains(&raw) && args.iter().any(|&v| negative_zero(v)) =>
            {
                TagPolicy::ExactNegZeroSymbol
            }
            Value::Binary(BinOp::Eq | BinOp::StrictEq, x, y)
                if (*x == raw && self.number(*y) == Some(0.)) || (*y == raw && self.number(*x) == Some(0.)) =>
            {
                TagPolicy::BrokenEqZeroSymbol
            }
            _ => TagPolicy::Unmodeled("unverified signed-zero discriminator".into()),
        };
        (raw, policy, Some(sentinel))
    }

    fn operator_table(&self, table: Id, slot: ExprSlot) -> Result<Vec<String>, String> {
        let mut ops = vec![];
        let Some(fields) = self.fields.get(&table) else { return Ok(ops) };
        for (key, &handler) in fields {
            let Value::Function(f) = *self.val(handler) else { continue };
            let Some(body) = Body::Function(f).flow(self.p) else { continue };
            let valid = match (slot, key.as_str()) {
                (ExprSlot::Unary, "-") => body.ops.iter().any(|op| matches!(op, Op::Unary { op: UnOp::Neg, a: 0, .. })),
                (ExprSlot::Binary, "*" | "/" | "%") => body.ops.iter().any(|op| {
                    matches!(
                        (key.as_str(), op),
                        ("*", Op::Binary { op: BinOp::Mul, a: 0, b: 1, .. })
                            | ("/", Op::Binary { op: BinOp::Div, a: 0, b: 1, .. })
                            | ("%", Op::Binary { op: BinOp::Rem, a: 0, b: 1, .. })
                    )
                }),
                (ExprSlot::Logical, "&&" | "??") => body.blocks.iter().any(|b| {
                    matches!(
                        (key.as_str(), &b.term),
                        ("&&", Term::Branch { on: 0, test: Test::Truthy, .. }) | ("??", Term::Branch { on: 0, test: Test::Nullish, .. })
                    )
                }),
                _ => continue,
            };
            if !valid {
                return Err(format!("unverified numeric operator `{key}`"));
            }
            ops.push(key.clone());
        }
        Ok(ops)
    }

    fn operations(&self, slot: ExprSlot, v: Id) -> Result<Option<Vec<String>>, String> {
        let ops = match (slot, self.val(v)) {
            (_, Value::Call { new: true, .. }) => return Err("boxed or symbolic constant".into()),
            (ExprSlot::Literal, Value::Field(_, "value")) => vec![],
            (ExprSlot::Unary, Value::Unary(UnOp::Neg, _)) => vec!["-".into()],
            (ExprSlot::Binary, Value::Binary(op, _, _)) => vec![
                match op {
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Rem => "%",
                    _ => return Ok(None),
                }
                .into(),
            ],
            (ExprSlot::Call, Value::Call { .. }) => vec!["Math.trunc".into()],
            (_, Value::Call { receiver, .. }) => {
                let ops = self.operator_table(*receiver, slot)?;
                if ops.is_empty() {
                    return Ok(None);
                }
                ops
            }
            _ => return Ok(None),
        };
        Ok(Some(ops))
    }

    fn impure_table(&self, v: Id) -> bool {
        let Value::Index(table, None) = *self.val(v) else { return false };
        self.fields.get(&table).is_some_and(|m| {
            m.values().any(|&entry| {
                self.field(entry, "1").is_some_and(
                    |f| matches!(self.val(f), Value::Field(obj, "random" | "now") if self.global(*obj, "Math") || self.global(*obj, "Date")),
                )
            })
        })
    }

    fn key_read(&self, v: Id, collection: Id) -> bool {
        let map = self.collection(collection) == CollectionKind::BuiltInMap;
        let keys = |id| match self.val(id) {
            Value::Call { receiver, name: "keys", .. } => *receiver == collection,
            Value::Call { receiver, name: "values", .. } => !map && *receiver == collection,
            _ => false,
        };
        match *self.val(v) {
            Value::Element(x) | Value::Index(x, Some(0)) => (!map && x == collection) || keys(x),
            Value::Field(x, "value") => {
                matches!(self.val(x), Value::Call { receiver, name: "next", .. } if keys(*receiver))
            }
            _ => false,
        }
    }

    fn restores(&self, v: Id, collection: Id, sentinel: Id) -> bool {
        let Value::Choice(t, a, b) = *self.val(v) else { return false };
        let (test, n, _) = self.branches(t, a, b);
        let Value::Binary(BinOp::StrictEq | BinOp::Eq, x, y) = *self.val(test) else { return false };
        let same_token = (x == sentinel && self.key_read(y, collection)) || (y == sentinel && self.key_read(x, collection));
        same_token && self.number(n).is_some_and(|value| value.to_bits() == (-0f64).to_bits())
    }

    fn evaluator(&mut self, id: FunctionId, start: usize) -> Option<SameValueEvaluatorIr> {
        let p = self.p;
        let mut slots = ExprSlot::ALL.map(SlotExtractionIr::absent);
        let mut unknown_reasons = vec![];
        let mut join_site = None;
        let mut joins = 0;
        let mut tagger_site = None;
        let mut sentinels = BTreeSet::new();
        let mut target = None;
        for v in start..self.nodes.len() {
            if self.impure_table(v) {
                unknown_reasons.push("impure builtin in executable operator table".into());
            }
            let Value::Call { receiver, name: "add" | "set", ref args, .. } = *self.val(v) else { continue };
            let Some(&key) = args.first() else { continue };
            let Some(label) = self.case(self.nodes[v].guard) else { continue };
            if label == "ConditionalExpression" && matches!(self.val(key), Value::Element(_)) {
                joins += 1;
                join_site = Some(self.at(v).site(p, "conditional union"));
                continue;
            }
            let Some(slot) =
                ExprSlot::ALL.into_iter().find(|s| s.label() == label || (*s == ExprSlot::Literal && label == "NumericLiteral"))
            else {
                continue;
            };
            let (raw, tag, sentinel) = self.tagged_key(key);
            let ops = match self.operations(slot, raw) {
                Ok(Some(ops)) => ops,
                Ok(None) => continue,
                Err(reason) => {
                    unknown_reasons.push(reason);
                    vec![]
                }
            };
            if let Some(s) = sentinel {
                sentinels.insert(s);
                tagger_site = Some(self.at(key).site(p, "signed-zero discriminator"));
            }
            if *target.get_or_insert(receiver) != receiver {
                unknown_reasons.push("different collections on evaluator paths".into());
            }
            let entry = &mut slots[slot.index()];
            if entry.present && entry.tag != tag {
                unknown_reasons.push(format!("inconsistent signed-zero handling for {}", slot.label()));
            }
            entry.present = true;
            entry.tag = tag;
            entry.supported_ops.extend(ops);
            entry.site = Some(self.at(v).site(p, slot.label()));
        }
        let receiver = target?;
        if !slots[ExprSlot::Unary.index()].present && !slots[ExprSlot::Binary.index()].present {
            return None;
        }
        let collection = self.collection(receiver);
        let size = self.field(receiver, "size")?;
        let &check = self.tests.iter().find(
            |&&t| matches!(self.val(t), Value::Binary(BinOp::Eq | BinOp::StrictEq | BinOp::Gt, a, b) if *a == size && self.number(*b) == Some(1.)),
        )?;
        let read = (start..self.nodes.len()).find(|&v| self.key_read(v, receiver))?;
        let restored = sentinels.len() == 1 && (start..self.nodes.len()).any(|v| self.restores(v, receiver, *sentinels.first().unwrap()));
        let readback = if matches!(self.val(read), Value::Element(_)) {
            ReadbackKind::LoopAndSizeCheck { restores_sentinel: restored, sentinel_matches_tagger: restored }
        } else {
            ReadbackKind::DirectSingleton { restores_sentinel: restored, sentinel_matches_tagger: restored }
        };
        let (path, source_digest) = self.digest(p.calls.functions[id].0);
        let function = p.function(id);
        let name = function.class.as_ref().map_or_else(|| function.label().to_string(), |c| format!("{c}.{}", function.label()));
        Some(SameValueEvaluatorIr {
            path,
            source_digest,
            name,
            site: self.at(check).site(p, "singleton size check"),
            collection_site: Some(self.at(receiver).site(p, "constant collection")),
            tagger_site,
            readback_site: Some(self.at(read).site(p, "constant readback")),
            join_site,
            collection,
            slots,
            has_conditional_join: joins != 0,
            conditional_merges_sets: joins >= 2,
            readback,
            unknown_reasons,
        })
    }
}

pub(super) fn evaluators(p: &Program) -> Vec<SameValueEvaluatorIr> {
    collect(p, Demand::Evaluator, |tr, id, _, start| tr.evaluator(id, start))
}

impl Trace<'_> {
    fn contains(&self, root: Id, predicate: impl Fn(Id) -> bool) -> bool {
        let mut pending = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(v) = pending.pop() {
            if !seen.insert(v) {
                continue;
            }
            if predicate(v) {
                return true;
            }
            match *self.val(v) {
                Value::Unary(_, a) => pending.push(a),
                Value::Binary(_, a, b) | Value::And(a, b) | Value::Or(a, b) => pending.extend([a, b]),
                Value::Choice(t, a, b) => pending.extend([t, a, b]),
                _ => {}
            }
        }
        false
    }

    fn elapsed_term(&self, mut v: Id) -> Option<(ElapsedUnit, i64, bool)> {
        let mut scale = 1i64;
        let mut clipped = false;
        loop {
            match *self.val(v) {
                Value::Binary(BinOp::Mul, a, b) => {
                    let (term, n) = if let Some(n) = self.number(b) { (a, n) } else { (b, self.number(a)?) };
                    if n.fract() != 0. {
                        return None;
                    }
                    scale = scale.checked_mul(n as i64)?;
                    v = term;
                }
                Value::Call { receiver, name: "floor" | "ceil" | "round" | "trunc", ref args, .. } if self.global(receiver, "Math") => {
                    clipped = true;
                    v = *args.first()?;
                }
                Value::Field(_, k) => {
                    let unit = match k {
                        "milliseconds" | "millisecond" | "millis" | "ms" => ElapsedUnit::Milliseconds,
                        "seconds" | "second" | "secs" => ElapsedUnit::Seconds,
                        "minutes" | "minute" | "mins" => ElapsedUnit::Minutes,
                        "hours" | "hour" | "hrs" => ElapsedUnit::Hours,
                        _ => return None,
                    };
                    return Some((unit, scale, clipped));
                }
                _ => return None,
            }
        }
    }

    fn date_delta(&self, receiver: Id, getter: &str, value: Id) -> Option<Id> {
        let Value::Binary(op @ (BinOp::Add | BinOp::Sub), a, b) = *self.val(value) else { return None };
        let matches_getter =
            |id| matches!(self.val(id),Value::Call{receiver:r,name,args,..} if *r==receiver && *name==getter && args.is_empty());
        if matches_getter(a) {
            Some(b)
        } else if op == BinOp::Add && matches_getter(b) {
            Some(a)
        } else {
            None
        }
    }

    fn civil_date(&self, v: Id) -> bool {
        match *self.val(v) {
            Value::Call { name: "Date", new: true, receiver: UNKNOWN, .. } => true,
            Value::Input(f, i) => {
                self.p.function(f).params.get(i as usize).is_some_and(|p| p.type_text.as_deref().is_none_or(|t| t == "Date"))
            }
            _ => false,
        }
    }

    fn elapsed(&mut self, id: FunctionId, start: Id) -> Option<ElapsedArithmeticIr> {
        let p = self.p;
        let mut projection = None;
        let mut disambiguation = DisambiguationMode::Compatible;
        let mut reasons = vec![];
        let mut inverse = None;
        let mut day_site = None;
        let mut units = ElapsedUnit::SUBDAY.map(UnitMultiplierIr::absent).to_vec();
        let mut local = false;
        let mut epoch = None;
        let mut wall = None;
        for v in start..self.nodes.len() {
            match *self.val(v) {
                Value::Text(s) if inverse.is_none() => match s {
                    "earlier" => disambiguation = DisambiguationMode::Earlier,
                    "later" => disambiguation = DisambiguationMode::Later,
                    "reject" => disambiguation = DisambiguationMode::Reject,
                    _ => {}
                },
                Value::Binary(BinOp::Sub, t, offset)
                    if projection.is_some()
                        && matches!(self.val(t), Value::Call { name: "getTime", .. })
                        && matches!(self.val(offset), Value::Call { .. }) =>
                {
                    inverse.get_or_insert(v);
                }
                _ => {}
            }
            let Value::Call { receiver, name, ref args, .. } = *self.val(v) else { continue };
            let Some(&arg) = args.first() else { continue };
            if name == "formatToParts"
                && let Value::Call { ref args, .. } = *self.val(receiver)
            {
                projection = Some(v);
                if let Some(calendar) = args.get(1).and_then(|&options| self.field(options, "calendar"))
                    && !matches!(self.val(calendar), Value::Text("iso8601" | "gregory"))
                {
                    reasons.push("custom calendar prevents Gregorian elapsed-time proof".into());
                }
            }
            if name == "toLocaleString" || (name == "format" && self.field(receiver, "timeZone").is_some()) {
                projection = Some(v);
                reasons.push("formatter string round-trip has implementation-dependent parsing".into());
            }
            let Some(suffix) = name.strip_prefix("set") else { continue };
            let getter = format!("get{suffix}");
            let Some(delta) = self.date_delta(receiver, &getter, arg) else { continue };
            if suffix == "UTCDate" && matches!(self.val(delta), Value::Field(_, "days" | "day")) {
                day_site = Some(self.at(v).site(p, "calendar day shift"));
                continue;
            }
            let (unit, multiplier, clipped, on_wall) = if suffix == "Time" {
                let Some((u, n, c)) = self.elapsed_term(delta) else { continue };
                (u, n, c, projection.is_some())
            } else {
                if !self.civil_date(receiver) || (self.at(v).body != Body::Function(id) && self.at(arg).body != Body::Function(id)) {
                    continue;
                }
                let u = match suffix {
                    "Hours" => ElapsedUnit::Hours,
                    "Minutes" => ElapsedUnit::Minutes,
                    "Seconds" => ElapsedUnit::Seconds,
                    "Milliseconds" => ElapsedUnit::Milliseconds,
                    "Date" => ElapsedUnit::Days,
                    _ => continue,
                };
                local = true;
                if u == ElapsedUnit::Days && units.len() == 4 {
                    units.push(UnitMultiplierIr::absent(u));
                }
                (u, u.canonical_ms(), false, true)
            };
            let site = self.at(v).site(p, "elapsed date update");
            if on_wall {
                wall = Some(site.clone());
            } else {
                epoch = Some(site.clone());
            }
            let slot = &mut units[unit.index()];
            if clipped {
                reasons.push(format!("fractional clipping on `{}`", unit.label()));
            }
            if multiplier.unsigned_abs() > (1u64 << 53) / 24 {
                reasons.push("multiplier exceeds the exact integer domain".into());
            }
            *slot = UnitMultiplierIr { unit, multiplier_ms: Some(multiplier), on_wall, has_fractional_clipping: clipped, site: Some(site) };
        }
        if wall.is_none() && epoch.is_none() || !local && projection.is_none() {
            return None;
        }
        if !local && inverse.is_none() {
            reasons.push("unverified wall-clock inversion".into());
        }
        let guarded = projection.is_some_and(|v| {
            self.contains(self.nodes[v].guard, |g| matches!(self.val(g), Value::Field(_, "days" | "day" | "months" | "weeks" | "years")))
        });
        let placement = if wall.is_some() {
            ElapsedPlacement::ProjectedWall
        } else if guarded {
            ElapsedPlacement::EpochThenConditionalWall
        } else {
            ElapsedPlacement::EpochThenUnconditionalWall
        };
        let file = p.calls.functions[id].0;
        let name = p
            .function(id)
            .name
            .clone()
            .or_else(|| {
                self.bindings.iter().find_map(|(place, &v)| match place {
                    Place(Root::Module(f), Selector::Field(k))
                        if *f == file && matches!(self.val(v),Value::Function(owner) if *owner==id) =>
                    {
                        Some(k.to_string())
                    }
                    _ => None,
                })
            })
            .unwrap_or_else(|| p.function(id).label().into());
        Some(ElapsedArithmeticIr {
            path: p.files[file].path.to_string(),
            source_digests: self.sources(start, self.nodes.len()),
            fn_name: name,
            site: self.origin(id).site(p, "elapsed date arithmetic"),
            elapsed_wrapper_site: epoch,
            wall_wrapper_site: wall,
            projection_site: projection.map(|v| self.at(v).site(p, "wall projection")),
            inverse_site: inverse.map(|v| self.at(v).site(p, "offset inversion")),
            early_return_site: projection.filter(|_| guarded).map(|v| self.at(self.nodes[v].guard).site(p, "calendar guard")),
            placement,
            disambiguation,
            units,
            handles_days: day_site.is_some(),
            day_site,
            unknown_reasons: reasons,
        })
    }
}

pub(super) fn elapsed(p: &Program) -> Vec<ElapsedArithmeticIr> {
    collect(p, Demand::Elapsed, |tr, id, _, start| tr.elapsed(id, start))
}

impl Trace<'_> {
    fn admission(&mut self, id: FunctionId, queue: Id) -> Option<FunctionId> {
        let p = self.p;
        let function = p.function(id);
        let file = p.calls.functions[id].0;
        let this = if let Value::Field(obj, _) = *self.val(queue) { obj } else { UNKNOWN };
        for f in p.functions_of(file) {
            let outer = p.function(f);
            if f == id || outer.class != function.class || outer.parent != function.parent {
                continue;
            }
            let Some(flow) = Body::Function(f).flow(p) else { continue };
            if !flow.ops.iter().any(|op| matches!(op, Op::Closure { .. }))
                || !flow.ops.iter().any(|op| matches!(op, Op::Call { new: true, .. }))
            {
                continue;
            }
            let start = self.nodes.len();
            self.stack.push(Body::Function(id));
            self.invoke(Body::Function(f), &[], ALWAYS, this);
            self.stack.pop();
            if (start..self.nodes.len()).any(|n| matches!(self.val(n),Value::Call{receiver,name:"push",..} if *receiver==queue)) {
                return Some(f);
            }
        }
        None
    }

    fn excludes_thenable(&self, path: Id, result: Id) -> bool {
        self.requires(path, |g| {
            let Value::Unary(UnOp::Not, test) = *self.val(g) else { return false };
            let Value::Binary(BinOp::StrictEq | BinOp::Eq, ty, literal) = *self.val(test) else { return false };
            let Value::Unary(UnOp::TypeOf, field) = *self.val(ty) else { return false };
            matches!(self.val(literal), Value::Text("function"))
                && self.contains(field, |v| matches!(self.val(v), Value::Field(base, "then") if *base == result))
        })
    }

    fn slot(&mut self, id: FunctionId, start: Id) -> Option<ThenableSlotDispatcherIr> {
        use SlotRetentionPolicy::*;
        let p = self.p;
        let end = self.nodes.len();
        let reserve = self
            .updates
            .iter()
            .copied()
            .find(|&v| self.at(v).body == Body::Function(id) && matches!(self.val(v), Value::Binary(BinOp::Add, ..)))?;
        let Value::Binary(_, counter, _) = *self.val(reserve) else { return None };
        let capped = self.contains(self.nodes[reserve].guard, |g| {
            let Value::Binary(op, a, b) = *self.val(g) else { return false };
            matches!(op, BinOp::Ge | BinOp::Gt | BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::StrictEq) && (a == counter || b == counter)
        });
        if !capped {
            return None;
        }
        let release = self.updates.iter().copied().find(|&v| matches!(self.val(v),Value::Binary(BinOp::Sub,a,_) if *a==reserve));
        let queued = (start..reserve).find(|&v| matches!(self.val(v), Value::Call { name: "shift", .. }));
        let mut reasons = vec![];
        let admit = if let Some(item) = queued
            && let Value::Call { receiver, .. } = *self.val(item)
        {
            self.admission(id, receiver)?
        } else {
            id
        };
        let api = p.function(admit);
        if api
            .params
            .iter()
            .filter_map(|v| v.type_text.as_deref())
            .any(|t| matches!(t.split_once("=>"), Some((_, "number" | "string" | "boolean" | "bigint" | "symbol" | "null" | "undefined"))))
        {
            reasons.push("synchronous-only admission signature".into());
        }
        let work = |v| match self.val(v) {
            Value::Call { receiver, name, .. } => {
                v > reserve && !self.global(*receiver, "Promise") && *name != "finally" && queued.is_none_or(|item| *receiver == item)
            }
            _ => false,
        };
        let mut decision = None;
        for v in reserve + 1..end {
            match *self.val(v) {
                Value::Binary(BinOp::InstanceOf, result, class) if work(result) => {
                    let Some(dec) = release else { continue };
                    let fallback = self.nodes[dec].guard;
                    if !self.contains(fallback, |g| matches!(self.val(g),Value::Unary(UnOp::Not,t) if *t==v))
                        || self.excludes_thenable(fallback, result)
                    {
                        continue;
                    }
                    if !(v + 1..end).any(|n| {
                        matches!(self.val(n), Value::Call{receiver, name:"then" | "finally",..} if *receiver==result)
                            && self.contains(self.nodes[n].guard, |g| g == v)
                    }) {
                        continue;
                    }
                    if !self.global(class, "Promise") {
                        if matches!(self.val(class), Value::Global(_)) {
                            continue;
                        }
                        reasons.push("shadowed Promise intrinsic".into());
                    }
                    if self.overrides.contains(&(self.at(v).body.file(p), "hasInstance")) {
                        reasons.push("custom Symbol.hasInstance overrides the native Promise check".into());
                    }
                    decision = Some((v, InstanceOfPromiseOnly));
                    break;
                }
                Value::Call { receiver, name: "then" | "finally", .. } => {
                    if let Value::Call { receiver: base, name: "resolve", ref args, .. } = *self.val(receiver)
                        && self.global(base, "Promise")
                        && let Some(&arg) = args.first()
                    {
                        if let Value::Unary(UnOp::Void, call) = *self.val(arg)
                            && work(call)
                        {
                            decision = Some((receiver, DropResultBeforeAssimilation));
                        } else if work(arg) {
                            decision = Some((receiver, NormalizeAll));
                        }
                    } else if work(receiver)
                        && self.contains(self.nodes[v].guard, |t| matches!(self.val(t),Value::Field(x,"then") if *x==receiver))
                    {
                        decision = Some((v, NormalizeAll));
                    }
                }
                _ => {}
            }
        }
        let (primary, retention_policy) = if let Some(d) = decision {
            d
        } else {
            let item = queued?;
            if api.params.is_empty() {
                reasons.push("slot is released by an external completion token".into());
            } else {
                reasons.push("opaque executor or unverified slot retention policy".into());
            }
            (item, NormalizeAll)
        };
        let (file, index) = p.calls.functions[id];
        let f = &p.files[file].functions[index];
        let container = f.class.as_deref().or_else(|| f.parent.map(|n| p.files[file].functions[n].label()));
        let name = container.map_or_else(|| f.label().into(), |c| format!("{c}.{}", f.label()));
        let mut sites = vec![self.at(primary).site(p, retention_policy.label()), self.at(reserve).site(p, "slot reservation")];
        if let Some(v) = release {
            sites.push(self.at(v).site(p, "synchronous slot release"));
        }
        if queued.is_some() {
            sites.push(self.origin(admit).site(p, "queue admission"));
        }
        let source_digests = self.sources(start, end);
        Some(ThenableSlotDispatcherIr {
            path: p.files[file].path.to_string(),
            name,
            source_digests,
            sites,
            retention_policy,
            unknown_reasons: reasons,
        })
    }

    fn sources(&mut self, start: Id, end: Id) -> Vec<(String, String)> {
        let files = self.nodes[start..end].iter().map(|n| n.at.body.file(self.p)).collect::<BTreeSet<_>>();
        files.into_iter().map(|f| self.digest(f)).collect()
    }
}

pub(super) fn dispatchers(p: &Program) -> Vec<ThenableSlotDispatcherIr> {
    collect(p, Demand::Slot, |tr, id, _, start| tr.slot(id, start))
}

struct Registration {
    getter: String,
    track: String,
    site: StudySite,
    map: Id,
}

enum Trap {
    Read(Registration),
    Write(Id, Box<InvalidationPipelineIr>),
}

impl Trace<'_> {
    fn map_root(&self, receiver: Id, target: Id) -> Id {
        let mut bucket = receiver;
        while let Value::Choice(_, a, b) = *self.val(bucket) {
            bucket = if matches!(self.val(a), Value::Call { new: true, .. }) { b } else { a };
        }
        match self.val(bucket) {
            Value::Call { receiver: map, name: "get", args, .. } if args.first() == Some(&target) => *map,
            _ => bucket,
        }
    }

    fn key_map(&self, key: Id, target: Id) -> Option<Id> {
        let map = match *self.val(key) {
            Value::Element(v) => match *self.val(v) {
                Value::Call { receiver, name: "keys", .. } => receiver,
                _ => v,
            },
            Value::Index(pair, Some(0)) => {
                let Value::Element(v) = *self.val(pair) else { return None };
                match *self.val(v) {
                    Value::Call { receiver, name: "entries", .. } => receiver,
                    _ => v,
                }
            }
            _ => return None,
        };
        Some(self.map_root(map, target))
    }

    fn coerced(&self, v: Id) -> (Id, CoercionKind) {
        let numeric = |base, method: &str| {
            (base, CoercionKind::Numeric { mechanism: method.into(), helper_site: Some(self.at(v).site(self.p, "numeric conversion")) })
        };
        match *self.val(v) {
            Value::Unary(UnOp::Plus, x) => numeric(x, "unary +"),
            Value::Call { receiver, name: "Number" | "parseFloat", ref args, .. }
                if args.len() == 1 && (receiver == UNKNOWN || self.global(receiver, "Number")) =>
            {
                numeric(args[0], "numeric conversion")
            }
            Value::Choice(t, a, b) => {
                let (test, raw, parsed) = self.branches(t, a, b);
                if matches!(self.val(test),Value::Call{name:"isNaN",args,..} if args.first()==Some(&parsed))
                    && matches!(self.val(parsed),Value::Call{name:"parseFloat"|"Number",args,..} if args.first()==Some(&raw))
                {
                    return numeric(raw, "checked decimal conversion");
                }
                (v, CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None })
            }
            Value::Call { ref args, .. } if args.len() == 1 => {
                let name = self.owner_label(v);
                (
                    args[0],
                    CoercionKind::Opaque {
                        reason: format!("unverified conversion in `{name}`"),
                        site: Some(self.at(v).site(self.p, "opaque conversion")),
                    },
                )
            }
            _ => (v, CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None }),
        }
    }

    fn owner_label(&self, v: Id) -> &str {
        match self.at(v).body {
            Body::Function(f) => self.p.function(f).label(),
            Body::Module(_) => "module",
        }
    }

    // An unlinked API may only assume a contract shared by all visible implementations.
    fn exported_contract(&mut self, predicate: Id, conversion: Option<Id>) -> bool {
        let Value::Call { name: guard, .. } = *self.val(predicate) else { return false };
        let mut found = false;
        for (file, facts) in self.p.files.iter().enumerate() {
            if !facts.exports.iter().any(|e| e.name == guard) {
                continue;
            }
            let binding = |name: &str| self.bindings.get(&Place(Root::Module(file), Selector::Field(name.into()))).copied();
            let Some(v) = binding(guard) else { return false };
            if !matches!(self.val(v),Value::Field(base,"isArray") if self.global(*base,"Array")) {
                return false;
            }
            if let Some(call) = conversion {
                let Value::Call { name, .. } = *self.val(call) else { return false };
                if !facts.exports.iter().any(|e| e.name == name) {
                    return false;
                }
                let Some(Value::Function(id)) = binding(name).map(|v| self.val(v)) else { return false };
                let id = *id;
                let arg = self.node(self.origin(id), ALWAYS, Value::Input(id, 0));
                let result = self.visit(Body::Function(id), &[arg], ALWAYS);
                let (base, kind) = self.coerced(result);
                if base != arg || !kind.is_numeric() {
                    return false;
                }
            }
            found = true;
        }
        found
    }

    fn requires(&self, path: Id, condition: impl Fn(Id) -> bool) -> bool {
        let mut pending = vec![path];
        while let Some(v) = pending.pop() {
            if condition(v) {
                return true;
            }
            if let Value::And(a, b) = *self.val(v) {
                pending.extend([a, b]);
            }
        }
        false
    }

    fn trap(&mut self, id: FunctionId, start: Id) -> Option<Trap> {
        let p = self.p;
        let end = self.nodes.len();
        let file = p.calls.functions[id].0;
        let reflect =
            (start..end).find(|&v| matches!(self.val(v),Value::Call{receiver,name:"get"|"set",..} if self.global(*receiver,"Reflect")))?;
        let Value::Call { name, ref args, .. } = *self.val(reflect) else { return None };
        let &[target, key, ref rest @ ..] = args.as_slice() else { return None };
        if !matches!(self.val(target),Value::Input(f,0) if *f==id) || !matches!(self.val(key),Value::Input(f,1) if *f==id) {
            return None;
        }
        if name == "get" {
            return (start..end).find_map(|v| {
                let Value::Call { receiver, name: "set", ref args, .. } = *self.val(v) else { return None };
                if args.first() != Some(&key) {
                    return None;
                }
                Some(Trap::Read(Registration {
                    map: self.map_root(receiver, target),
                    getter: p.function(id).label().into(),
                    track: self.owner_label(v).into(),
                    site: self.at(v).site(p, "dependency registration"),
                }))
            });
        }
        let &written = rest.first()?;
        let mut blocking_reasons = vec![];
        if (start..end).any(|v| matches!(self.val(v),Value::Call{receiver,name:"splice",..} if *receiver==target)) {
            blocking_reasons.push("non-standard array-length mutation in write trap".into());
        }
        let length = self.tests.iter().copied().find(|&v| {
            let Value::Binary(BinOp::StrictEq | BinOp::Eq, a, b) = *self.val(v) else { return false };
            (a == key && matches!(self.val(b), Value::Text("length"))) || (b == key && matches!(self.val(a), Value::Text("length")))
        });
        let mut comparison = None;
        for &v in &self.tests {
            let Value::Binary(op, a, b) = *self.val(v) else { continue };
            let op = match op {
                BinOp::Ge => CompareOp::Ge,
                BinOp::Gt => CompareOp::Gt,
                BinOp::Lt => CompareOp::Lt,
                BinOp::Le => CompareOp::Le,
                _ => continue,
            };
            for (lhs, rhs, op) in [(a, b, op), (b, a, op.flip())] {
                let (index, ic) = self.coerced(lhs);
                let Some(map) = self.key_map(index, target) else { continue };
                let (value, vc) = self.coerced(rhs);
                let path = self.nodes[index].guard;
                if value == written && length.is_some_and(|g| self.requires(path, |t| t == g)) {
                    let effect =
                        (v + 1..end).find(|&n| matches!(self.val(n), Value::Call { .. }) && self.contains(self.nodes[n].guard, |g| g == v));
                    let Some(effect) = effect else { continue };
                    let negated = self.contains(self.nodes[effect].guard, |g| matches!(self.val(g),Value::Unary(UnOp::Not,t) if *t==v));
                    let op = if negated { op.negate() } else { op };
                    comparison = Some((map, v, op, ic, vc, rhs, path));
                    break;
                }
            }
        }
        let mut sites = vec![self.at(reflect).site(p, "array write trap")];
        let (map, trigger, op, ic, vc) = if let Some((map, v, op, ic, mut vc, rhs, path)) = comparison {
            sites.push(self.at(v).site(p, "index comparison"));
            let array = self.tests.iter().copied().find(|&test| {
                let Value::Call { receiver, name, ref args, .. } = *self.val(test) else { return false };
                args.first() == Some(&target)
                    && self.requires(path, |t| t == test)
                    && (self.imported.contains_key(&test) || name == "isArray" && self.global(receiver, "Array"))
            });
            if let Some(test) = array {
                if let Some(module) = self.imported.get(&test) {
                    let conversion = (self.imported.get(&rhs) == Some(module)).then_some(rhs);
                    if !self.exported_contract(test, conversion) {
                        blocking_reasons.push("unverified external array operations".into());
                    } else if conversion.is_some() {
                        vc = CoercionKind::Numeric {
                            mechanism: "exported decimal conversion contract".into(),
                            helper_site: Some(self.at(rhs).site(p, "decimal conversion")),
                        };
                    }
                }
            } else {
                blocking_reasons.push("unverified array guard".into());
            }
            (map, length.unwrap_or(v), Some(op), ic, vc)
        } else {
            let call = (reflect + 1..end).find(
                |&v| matches!(self.val(v),Value::Call{args,..} if args.contains(&target)&&args.contains(&key)&&args.contains(&written)),
            )?;
            blocking_reasons.push("unresolved trigger target".into());
            let raw = CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None };
            (UNKNOWN, call, None, raw.clone(), raw)
        };
        sites.push(self.at(trigger).site(p, "length dispatch"));
        let trigger_file = self.at(trigger).body.file(p);
        if (start..end).any(|v| self.overrides.contains(&(self.at(v).body.file(p), "toPrimitive"))) {
            blocking_reasons.push("custom Symbol.toPrimitive changes numeric comparison".into());
        }
        let dep_map_name = self
            .bindings
            .iter()
            .find_map(|(place, &value)| match place {
                Place(_, Selector::Field(k)) if value == map => Some(k.to_string()),
                _ => None,
            })
            .unwrap_or_else(|| "dependency map".into());
        let pipe = InvalidationPipelineIr {
            handler_path: p.files[file].path.to_string(),
            trigger_path: p.files[trigger_file].path.to_string(),
            getter_name: String::new(),
            setter_name: p.function(id).label().into(),
            track_name: String::new(),
            trigger_name: self.owner_label(trigger).into(),
            dep_map_name,
            compare_op: op,
            key_coercion: ic,
            length_coercion: vc,
            blocking_reasons,
            sites,
            source_digests: self.sources(start, end),
        };
        Some(Trap::Write(map, Box::new(pipe)))
    }
}

pub(super) fn invalidations(p: &Program) -> Vec<InvalidationPipelineIr> {
    let traps = collect(p, Demand::Invalidation, |tr, id, _, start| tr.trap(id, start));
    let mut reads = vec![];
    let mut writes = vec![];
    for trap in traps {
        match trap {
            Trap::Read(read) => reads.push(read),
            Trap::Write(map, pipe) => writes.push((map, *pipe)),
        }
    }
    writes
        .into_iter()
        .filter_map(|(map, mut pipe)| {
            let read = reads
                .iter()
                .find(|r| r.map == map && map != UNKNOWN)
                .or_else(|| reads.iter().find(|r| r.site.path == pipe.handler_path || map == UNKNOWN))?;
            if read.map != map || map == UNKNOWN {
                pipe.blocking_reasons.push("cannot verify shared dependency map".into());
            }
            pipe.getter_name = read.getter.clone();
            pipe.track_name = read.track.clone();
            pipe.sites.push(read.site.clone());
            Some(pipe)
        })
        .collect()
}
#[derive(Clone, PartialEq)]
enum Primitive {
    Missing,
    Null,
    Bool(bool),
    Number(f64),
    Text(String),
}

impl Primitive {
    fn string(&self) -> String {
        match self {
            Self::Missing => "undefined".into(),
            Self::Null => "null".into(),
            Self::Bool(b) => b.to_string(),
            Self::Number(n) if n.is_infinite() => if *n > 0. { "Infinity" } else { "-Infinity" }.into(),
            Self::Number(n) => n.to_string(),
            Self::Text(s) => s.clone(),
        }
    }

    fn truthy(&self) -> bool {
        match self {
            Self::Missing | Self::Null => false,
            Self::Bool(b) => *b,
            Self::Number(n) => *n != 0. && !n.is_nan(),
            Self::Text(s) => !s.is_empty(),
        }
    }

    fn binary(self, op: BinOp, rhs: Self) -> Option<Self> {
        use Primitive::*;
        match op {
            BinOp::StrictEq => Some(Bool(self == rhs)),
            BinOp::StrictNotEq => Some(Bool(self != rhs)),
            BinOp::Eq | BinOp::NotEq => {
                let both_null = matches!(self, Missing | Null) && matches!(rhs, Missing | Null);
                Some(Bool((self == rhs || both_null) == (op == BinOp::Eq)))
            }
            BinOp::Add if matches!(self, Text(_)) || matches!(rhs, Text(_)) => Some(Text(self.string() + &rhs.string())),
            _ => {
                let (Number(a), Number(b)) = (self, rhs) else { return None };
                Some(match op {
                    BinOp::Lt => Bool(a < b),
                    BinOp::Le => Bool(a <= b),
                    BinOp::Gt => Bool(a > b),
                    BinOp::Ge => Bool(a >= b),
                    BinOp::Add => Number(a + b),
                    BinOp::Sub => Number(a - b),
                    BinOp::Mul => Number(a * b),
                    BinOp::Div => Number(a / b),
                    _ => return None,
                })
            }
        }
    }
}

impl Trace<'_> {
    fn primitive(
        &self,
        v: Id,
        input: Id,
        sample: &Primitive,
        depth: usize,
        cache: &mut BTreeMap<Id, Option<Primitive>>,
    ) -> Option<Primitive> {
        use Primitive::*;
        if v == input {
            return Some(sample.clone());
        }
        let depth = depth.checked_sub(1)?;
        let mut eval = |v| {
            if let Some(value) = cache.get(&v) {
                return value.clone();
            }
            let value = self.primitive(v, input, sample, depth, cache);
            cache.insert(v, value.clone());
            value
        };
        Some(match *self.val(v) {
            Value::Undefined | Value::Global("undefined") => Missing,
            Value::Null => Null,
            Value::Bool(b) => Bool(b),
            Value::Number(n) => Number(n),
            Value::Global("NaN") => Number(f64::NAN),
            Value::Global("Infinity") => Number(f64::INFINITY),
            Value::Field(base, "POSITIVE_INFINITY") if self.global(base, "Number") => Number(f64::INFINITY),
            Value::Field(base, "NEGATIVE_INFINITY") if self.global(base, "Number") => Number(f64::NEG_INFINITY),
            Value::Text(s) => Text(s.into()),
            Value::And(a, b) => Bool(eval(a)?.truthy() && eval(b)?.truthy()),
            Value::Or(a, b) => Bool(eval(a)?.truthy() || eval(b)?.truthy()),
            Value::Unary(UnOp::Not, a) => Bool(!eval(a)?.truthy()),
            Value::Unary(UnOp::Void, _) => Missing,
            Value::Unary(UnOp::Neg, a) => {
                let Number(n) = eval(a)? else { return None };
                Number(-n)
            }
            Value::Unary(UnOp::TypeOf, a) => Text(
                match eval(a)? {
                    Missing => "undefined",
                    Number(_) => "number",
                    Null => "object",
                    Bool(_) => "boolean",
                    Text(_) => "string",
                }
                .into(),
            ),
            Value::Binary(BinOp::InstanceOf, a, base) if self.global(base, "RegExp") => {
                eval(a)?;
                Bool(false)
            }
            Value::Binary(op, a, b) => eval(a)?.binary(op, eval(b)?)?,
            Value::Choice(test, a, b) => {
                if let Some(condition) = eval(test) {
                    return eval(if condition.truthy() { a } else { b });
                }
                let (Text(x), Text(y)) = (eval(a)?, eval(b)?) else { return None };
                // Expression-position wrappers can differ only by a leading ASI barrier and parentheses.
                let plain = |s: &str| s.trim_start_matches(';').trim_matches(['(', ')']).to_owned();
                if plain(&x) != plain(&y) {
                    return None;
                }
                Text(plain(&x))
            }
            Value::TextParts(ref parts) => {
                let mut out = String::new();
                for &part in parts {
                    out.push_str(&eval(part)?.string());
                }
                Text(out)
            }
            Value::Call { receiver, name, ref args, new: false } => match (name, args.as_slice()) {
                ("Number", [a]) if receiver == UNKNOWN => eval(*a)?,
                ("String", [a]) if receiver == UNKNOWN => Text(eval(*a)?.string()),
                ("toString", []) => Text(eval(receiver)?.string()),
                ("isNaN", [a]) if self.global(receiver, "Number") || receiver == UNKNOWN => {
                    Bool(matches!(eval(*a)?,Number(n) if n.is_nan()))
                }
                ("isFinite", [a]) if self.global(receiver, "Number") || receiver == UNKNOWN => {
                    Bool(matches!(eval(*a)?,Number(n) if n.is_finite()))
                }
                ("is", [a, b]) if self.global(receiver, "Object") => Bool(match (eval(*a)?, eval(*b)?) {
                    (Number(x), Number(y)) => x.to_bits() == y.to_bits() || x.is_nan() && y.is_nan(),
                    (x, y) => x == y,
                }),
                _ => return None,
            },
            _ => return None,
        })
    }

    fn emitted(&self, result: Id, input: Id) -> Option<[String; 4]> {
        use Primitive::*;
        let mut out = std::array::from_fn(|_| String::new());
        for (target, sample) in out.iter_mut().zip([Missing, Number(f64::NAN), Number(f64::INFINITY), Number(f64::NEG_INFINITY)]) {
            let Text(s) = self.primitive(result, input, &sample, 96, &mut BTreeMap::new())? else { return None };
            *target = s;
        }
        Some(out)
    }
}

impl Trace<'_> {
    // A patch may edit its own saved range, or delegate to a template class with the patch as an argument.
    fn patch_methods(&mut self, class: Id, obj: Id, guard: Id) {
        let classes = std::iter::once(class).chain(self.fields.get(&class).into_iter().flat_map(|m| m.values().copied()));
        let mut methods = vec![];
        for c in classes {
            let Some(proto) = self.field(c, "prototype") else { continue };
            for &method in self.fields.get(&proto).into_iter().flat_map(|m| m.values()) {
                if let Value::Function(f) = *self.val(method)
                    && self.p.function(f).calls.iter().any(|call| matches!(call.name.as_str(), "replace" | "overwrite"))
                {
                    methods.push((f, c == class));
                }
            }
        }
        for (f, own) in methods {
            if own {
                self.invoke(Body::Function(f), &[], guard, obj);
            } else {
                self.visit(Body::Function(f), &[obj], guard);
            }
        }
    }

    fn replacement(&self, v: Id) -> Option<(Id, SinkKind)> {
        use SinkKind::*;
        match self.val(v) {
            Value::Call { name, args, .. } => match (*name, args.as_slice()) {
                ("replace" | "overwrite", [_, _, code]) => {
                    let kind = if self.at(v).body.file(self.p) != self.at(*code).body.file(self.p) {
                        DependencyRangeReplace
                    } else {
                        DirectRangeReplace
                    };
                    Some((*code, kind))
                }
                ("replaceWithSourceString", [code]) => Some((*code, AstExpressionSplice)),
                ("replaceWith", [expr]) => {
                    let Value::Call { name: "parseExpression", args, .. } = self.val(*expr) else { return None };
                    Some((*args.first()?, AstExpressionSplice))
                }
                _ => None,
            },
            Value::Binary(BinOp::Add, prefix, tail) => {
                let Value::Binary(BinOp::Add, head, code) = *self.val(*prefix) else { return None };
                self.slices(head, *tail).then_some((code, SliceSplice))
            }
            Value::TextParts(parts) => {
                let [head, code, tail] = parts.as_slice() else { return None };
                self.slices(*head, *tail).then_some((*code, SliceSplice))
            }
            _ => None,
        }
    }

    fn slices(&self, a: Id, b: Id) -> bool {
        matches!((self.val(a),self.val(b)),(Value::Call{receiver:x,name:"slice",..},Value::Call{receiver:y,name:"slice",..}) if x==y)
    }

    fn constant_case(
        &mut self,
        root: FunctionId,
        start: Id,
        code: Id,
        sink: Option<(Id, SinkKind)>,
    ) -> Option<(FunctionId, CapturedConstantCaseIr)> {
        if code == UNKNOWN || (sink.is_none() && !matches!(self.val(code), Value::Choice(..))) {
            return None;
        }
        let p = self.p;
        let call = self.calls.iter().rev().find(|c| c.result == code && !c.args.is_empty());
        let id = call.map_or(root, |c| c.function);
        let at = call.map(|c| c.at);
        let inputs = call.map_or_else(
            || (start..self.nodes.len()).filter(|&v| matches!(self.val(v),Value::Input(f,_) if *f==root)).collect(),
            |c| c.args.clone(),
        );
        let mut emitted = None;
        for input in inputs {
            if input == UNKNOWN
                || !self.contains(code, |v| {
                    v == input
                        || matches!(self.val(v),Value::Call{args,..} if args.contains(&input))
                        || matches!(self.val(v),Value::TextParts(parts) if parts.contains(&input))
                })
            {
                continue;
            }
            if let Some(values) = self.emitted(code, input)
                && values.iter().any(|s| s != &values[0])
            {
                emitted = Some(values);
                break;
            }
        }
        if emitted.is_none() && (sink.is_none() || call.is_none()) {
            return None;
        }
        if sink.is_none() && id != root {
            return None;
        }
        let file = p.calls.functions[id].0;
        let mut unknown_reasons = vec![];
        if (start..self.nodes.len()).any(|n| matches!(self.val(n), Value::Call { name: "eval" | "Function", receiver: UNKNOWN, .. })) {
            unknown_reasons.push("dynamic evaluation in constant emitter".into());
        }
        if p.files[file]
            .decls
            .iter()
            .flat_map(|d| &d.names)
            .any(|s| matches!(s.as_str(), "Number" | "String" | "Object" | "RegExp" | "Boolean" | "NaN" | "Infinity" | "undefined"))
        {
            unknown_reasons.push("shadowed intrinsic in constant emitter".into());
        }
        let (path, source_digest) = self.digest(file);
        let extra_digests = self.sources(start, self.nodes.len());
        let fn_name = p.function(id).label().into();
        Some((
            id,
            CapturedConstantCaseIr {
                path,
                source_digest,
                extra_digests,
                fn_name,
                emitted,
                sink_kind: sink.map(|(_, kind)| kind),
                emitter_site: self.origin(id).site(p, "constant emitter"),
                call_site: at.map(|a| a.site(p, "constant emission")),
                helper_site: None,
                sink_site: sink.map(|(v, kind)| self.at(v).site(p, kind.label())),
                unknown_reasons,
            },
        ))
    }
}

pub(super) fn constants(p: &Program) -> Vec<CapturedConstantCaseIr> {
    let cases = collect(p, Demand::Constant, |tr, id, result, start| {
        let mut cases = Vec::new();
        for v in start..tr.nodes.len() {
            if let Some((code, kind)) = tr.replacement(v)
                && let Some(case) = tr.constant_case(id, start, code, Some((v, kind)))
            {
                cases.push(case);
            }
        }
        if cases.is_empty()
            && let Some(case) = tr.constant_case(id, start, result, None)
        {
            cases.push(case);
        }
        Some(cases)
    });
    let mut by_emitter = BTreeMap::new();
    for (id, case) in cases.into_iter().flatten() {
        if case.sink_kind.is_some() {
            by_emitter.insert(id, case);
        } else {
            by_emitter.entry(id).or_insert(case);
        }
    }
    by_emitter.into_values().collect()
}

impl Trace<'_> {
    fn pushes(&self, start: Id, end: Id) -> impl Iterator<Item = (Id, Id, Id)> + '_ {
        (start..end).filter_map(|v| {
            let Value::Call { receiver, name: "push", args, .. } = self.val(v) else { return None };
            Some((v, *receiver, *args.first()?))
        })
    }

    fn selected_property(&self, part: Id, guard: Id) -> bool {
        let Value::Call { args, .. } = self.val(part) else { return false };
        if !args.first().is_some_and(|&a| matches!(self.val(a), Value::Object(AllocKind::Array))) {
            return false;
        }
        self.requires(guard, |g| {
            let Value::Binary(BinOp::StrictEq | BinOp::Eq, a, b) = *self.val(g) else { return false };
            matches!(self.val(a), Value::Text("default")) || matches!(self.val(b), Value::Text("default"))
        })
    }

    fn generated_text(&self, v: Id, out: &mut String, budget: &mut usize, depth: usize) -> Option<()> {
        let depth = depth.checked_sub(1)?;
        *budget = budget.checked_sub(1)?;
        match self.val(v) {
            Value::Text(s) => out.push_str(s),
            Value::TextParts(parts) => {
                for (i, &part) in parts.iter().enumerate() {
                    if i == 1 && self.selected_property(part, self.nodes[v].guard) {
                        // A selected export can be assigned a different slot from the wildcard default.
                        out.push_str(&format!("$v{part}.default"));
                    } else {
                        self.generated_text(part, out, budget, depth)?;
                    }
                }
            }
            Value::Binary(BinOp::Add, a, b) => {
                self.generated_text(*a, out, budget, depth)?;
                self.generated_text(*b, out, budget, depth)?;
            }
            Value::Choice(_, a, b) => {
                for &arm in [a, b] {
                    if !matches!(self.val(arm), Value::Text("" | "function() {}")) {
                        self.generated_text(arm, out, budget, depth)?;
                    }
                }
            }
            Value::Object(AllocKind::Array) => {
                let mut i = 0;
                while let Some(item) = self.field(v, &i.to_string()) {
                    self.generated_text(item, out, budget, depth)?;
                    out.push('\n');
                    i += 1;
                }
                for (_, _, item) in self.pushes(v, self.nodes.len()).filter(|&(_, receiver, _)| receiver == v) {
                    self.generated_text(item, out, budget, depth)?;
                    out.push('\n');
                }
            }
            Value::Call { receiver, name: "join", .. } => self.generated_text(*receiver, out, budget, depth)?,
            Value::Call { args, new: true, .. } => self.generated_text(*args.first()?, out, budget, depth)?,
            Value::Call { args, name, .. }
                if args.len() == 1
                    && !matches!(*name, "stringify" | "replace" | "replaceAll")
                    && matches!(
                        self.val(args[0]),
                        Value::Object(AllocKind::Array) | Value::Call { name: "join", .. } | Value::TextParts(_)
                    ) =>
            {
                self.generated_text(args[0], out, budget, depth)?;
            }
            _ => out.push_str(&format!("$v{v}")),
        }
        Some(())
    }

    fn direct_setters(&mut self, obj: Id) -> Option<(String, Vec<SetterBranchIr>)> {
        let setters = self.field(obj, "setters")?;
        let mut branches = vec![];
        let mut param = None;
        let mut i = 0;
        while let Some(cb) = self.field(setters, &i.to_string()) {
            i += 1;
            let Value::Function(f) = *self.val(cb) else { return None };
            let input = self.node(self.origin(f), ALWAYS, Value::Input(f, 0));
            let start = self.nodes.len();
            let stores = self.stores.len();
            self.visit(Body::Function(f), &[input], ALWAYS);
            let Some(default) = self.field(input, "default") else { continue };
            for v in start..self.nodes.len() {
                let Value::Choice(t, a, b) = *self.val(v) else { continue };
                let (test, yes, no) = self.branches(t, a, b);
                let mode = match *self.val(test) {
                    _ if test == default && yes == default && no == input => DefaultAssignMode::LogicalOr,
                    Value::Binary(BinOp::Eq, x, n)
                        if x == default && matches!(self.val(n), Value::Null) && yes == input && no == default =>
                    {
                        DefaultAssignMode::NullishCoalescing
                    }
                    Value::Binary(BinOp::In, key, x)
                        if x == input && matches!(self.val(key), Value::Text("default")) && yes == default && no == input =>
                    {
                        DefaultAssignMode::InPresenceCheck
                    }
                    _ => continue,
                };
                let dest = self.fields.iter().find_map(|(&obj, m)| (m.get("default") == Some(&v)).then_some(obj));
                if dest.is_none() && !self.bindings.values().any(|&value| value == v) {
                    continue;
                }
                let mut ops = vec![SetterOp::AssignDefault { mode, fallback_is_namespace: true }];
                let mut kind = BranchKind::Selected;
                for &(target, key, item) in &self.stores[stores..] {
                    if Some(target) != dest || item < v || !matches!(self.val(item),Value::Index(base,None) if *base==input) {
                        continue;
                    }
                    let Value::Element(keys) = *self.val(key) else { continue };
                    if keys != input
                        && !matches!(self.val(keys),Value::Call{receiver,name:"keys",args,..} if self.global(*receiver,"Object") && args.first()==Some(&input))
                    {
                        continue;
                    }
                    let skips_default = self.contains(self.nodes[item].guard, |g| matches!(self.val(g), Value::Text("default")));
                    ops.push(SetterOp::ForInCopy { skips_default, copies_own_enumerable: true });
                    kind = BranchKind::Enumerate;
                }
                param.get_or_insert(self.input_name(input)?.to_owned());
                branches.push(SetterBranchIr {
                    kind,
                    label: kind.label().into(),
                    ops,
                    site: self.origin(f).site(self.p, "registered setter"),
                });
            }
        }
        Some((param?, branches))
    }

    fn setter(&mut self, id: FunctionId, result: Id, start: Id) -> Option<NamespaceDefaultEmitterIr> {
        let p = self.p;
        let file = p.calls.functions[id].0;
        let direct = self.registrations.get(&id).copied();
        let mut sites = vec![];
        let mut unknown_reasons = vec![];
        let (setter_param, branches) = if let Some(at) = direct {
            sites.push(at.site(p, "System.register"));
            self.direct_setters(result)?
        } else {
            let register = (start..self.nodes.len())
                .find(|&v| matches!(self.val(v),Value::Text(s) if s.split(|c:char| !c.is_alphanumeric()).any(|s|s=="System")))?;
            if self.at(register).body != Body::Function(id) {
                return None;
            }
            let site = self.at(register).site(p, "generated System.register setter");
            sites.push(site.clone());
            let mut code = String::new();
            if matches!(self.val(result),Value::Call{new:false,name,..} if *name!="join") {
                unknown_reasons.push("opaque transform of generated setter".into());
            }
            let generated = self
                .generated_text(result, &mut code, &mut 2048, 64)
                .ok_or("setter assembly exceeds proof scope".to_string())
                .and_then(|_| namespace_default::generated(&code, &site));
            match generated {
                Ok(pair) => pair,
                Err(reason) => {
                    unknown_reasons.push(reason);
                    (String::new(), vec![])
                }
            }
        };
        let name = p.function(id).label().into();
        Some(NamespaceDefaultEmitterIr {
            path: p.files[file].path.to_string(),
            name,
            source_digests: self.sources(start, self.nodes.len()),
            setter_param,
            branches,
            sites,
            unknown_reasons,
        })
    }
}

pub(super) fn setters(p: &Program) -> Vec<NamespaceDefaultEmitterIr> {
    collect(p, Demand::Setter, |tr, id, result, start| tr.setter(id, result, start))
}

fn counter_array(name: &str) -> bool {
    matches!(name, "Array" | "Uint8Array" | "Uint16Array" | "Uint32Array" | "Int8Array" | "Int16Array" | "Int32Array" | "Float64Array")
}

#[derive(Default)]
struct HistogramFacts {
    producer: Option<HistogramProducerIr>,
    exporter: Option<HistogramExporterIr>,
    infinity: Option<StudySite>,
    unsorted: Option<StudySite>,
}

impl Trace<'_> {
    fn infinity(&self, v: Id) -> bool {
        self.number(v) == Some(f64::INFINITY)
            || self.global(v, "Infinity")
            || matches!(self.val(v),Value::Field(base,"POSITIVE_INFINITY") if self.global(*base,"Number"))
    }

    fn drops_last(&self, guard: Id, entries: Id) -> bool {
        self.requires(guard, |g| {
            let Value::Binary(BinOp::Lt, _, end) = *self.val(g) else { return false };
            let Value::Binary(BinOp::Sub, len, one) = *self.val(end) else { return false };
            self.number(one) == Some(1.) && matches!(self.val(len),Value::Field(base,"length") if *base==entries)
        })
    }

    fn finite_only(&self, guard: Id, cut: Id) -> bool {
        self.requires(guard, |g| {
            let (test, positive) = if let Value::Unary(UnOp::Not, t) = *self.val(g) { (t, false) } else { (g, true) };
            match self.val(test) {
                Value::Call { receiver, name: "isFinite", args, .. }
                    if positive && (self.global(*receiver, "Number") || *receiver == UNKNOWN) =>
                {
                    args.first() == Some(&cut)
                }
                Value::Binary(op, x, y) if (*x == cut && self.infinity(*y)) || (*y == cut && self.infinity(*x)) => {
                    matches!((op, positive), (BinOp::Eq | BinOp::StrictEq, false) | (BinOp::NotEq | BinOp::StrictNotEq | BinOp::Lt, true))
                }
                _ => false,
            }
        })
    }

    fn producer(&mut self, id: FunctionId, result: Id, start: Id) -> Option<HistogramProducerIr> {
        let p = self.p;
        let file = p.calls.functions[id].0;
        let end = self.nodes.len();
        let (alloc, cuts, allocation, wrap) = (start..end).find_map(|v| {
            let Value::Call { new: true, name, ref args, .. } = *self.val(v) else { return None };
            if !counter_array(name) {
                return None;
            }
            let &[size] = args.as_slice() else { return None };
            let (len, allocation) = match *self.val(size) {
                Value::Binary(BinOp::Add, n, one) if self.number(one) == Some(1.) => (n, BucketAllocationKind::BoundariesPlusOverflow),
                _ => (size, BucketAllocationKind::BoundariesOnly),
            };
            let Value::Field(cuts, "length") = *self.val(len) else { return None };
            Some((v, cuts, allocation, !matches!(name, "Array" | "Float64Array")))
        })?;
        let slots =
            (alloc + 1..end).find(|&v| matches!(self.val(v),Value::Call{receiver,name:"fill",..} if *receiver==alloc)).unwrap_or(alloc);
        let mut snapshots = vec![result];
        let f = p.function(id);
        if let Some(class) = &f.class
            && f.name.as_deref() == Some("constructor")
        {
            let this = start + f.params.len();
            for method in p.functions_of(file).filter(|&m| m != id && p.function(m).class.as_ref() == Some(class)) {
                snapshots.push(self.invoke(Body::Function(method), &[], ALWAYS, this));
            }
        } else {
            for n in start..end {
                if let Value::Function(method) = *self.val(n)
                    && self.fields.get(&result).is_some_and(|m| m.values().any(|&v| v == n))
                {
                    snapshots.push(self.visit(Body::Function(method), &[], ALWAYS));
                }
            }
        }
        let indexed = |v, base| matches!(self.val(v),Value::Index(b,None) if *b==base);
        let &(_, _, increment) = self.stores.iter().find(|&&(obj, _, value)| {
            obj == slots && matches!(self.val(value),Value::Binary(BinOp::Add,a,b) if indexed(*a,slots) && self.number(*b)==Some(1.))
        })?;
        let search = self.tests.iter().any(|&t| {
            matches!(self.val(t),Value::Binary(BinOp::Le|BinOp::Gt,_,b) if indexed(*b,cuts))
                || matches!(self.val(t),Value::Binary(BinOp::Ge|BinOp::Lt,a,_) if indexed(*a,cuts))
        });
        let (push, output, cumulative) = self.pushes(start, self.nodes.len()).find_map(|(v, output, pair)| {
            if !indexed(self.field(pair, "0")?, cuts) {
                return None;
            }
            let count = self.field(pair, "1")?;
            if indexed(count, slots) {
                return Some((v, output, false));
            }
            matches!(self.val(count),Value::Binary(BinOp::Add,_,b) if indexed(*b,slots)).then_some((v, output, true))
        })?;
        let (buckets_prop, total_prop) = snapshots.iter().find_map(|obj| {
            let fields = self.fields.get(obj)?;
            let buckets = fields.iter().find(|&(_, v)| *v == output)?.0.clone();
            let total = fields
                .iter()
                .find(|&(_, v)| self.updates.iter().any(|&u| u == *v || matches!(self.val(u),Value::Binary(BinOp::Add,a,_) if a==v)))?
                .0
                .clone();
            Some((buckets, total))
        })?;
        let snapshot = if self.drops_last(self.nodes[push].guard, cuts) {
            SnapshotShapeKind::CumulativeTruncatedLast
        } else if cumulative {
            SnapshotShapeKind::CumulativePairsWithTotal
        } else {
            SnapshotShapeKind::NonCumulativePairsWithTotal
        };
        let update = if !search {
            BucketUpdateKind::Unmodeled("unverified bucket search".into())
        } else if !cumulative
            && self.contains(self.nodes[increment].guard, |t| matches!(self.val(t),Value::Binary(BinOp::Le,_,b) if indexed(*b,cuts)))
        {
            BucketUpdateKind::CumulativeOnWrite
        } else {
            BucketUpdateKind::FirstBoundAtLeastSample
        };
        let mut blockers = vec![];
        if wrap {
            blockers.push(("fixed-width counter wrap".into(), Some(self.at(alloc).site(p, "counter storage"))));
        }
        for v in start..self.nodes.len() {
            let reason = match *self.val(v) {
                Value::Call { receiver, name: "fill", .. } if receiver == slots => "temporal delta reset during snapshot",
                Value::Call { name: "isNaN", .. } | Value::Global("NaN") => "NaN handling changes bucket updates",
                _ => continue,
            };
            blockers.push((reason.into(), Some(self.at(v).site(p, "producer operation"))));
        }
        let (path, source_digest) = self.digest(file);
        Some(HistogramProducerIr {
            path,
            source_digest,
            name: f.class.as_deref().unwrap_or_else(|| f.label()).into(),
            buckets_prop,
            total_prop,
            allocation,
            update,
            snapshot,
            sentinels: SentinelCapabilities {
                allows_finite_only: true,
                allows_explicit_infinity: false,
                finite_only_site: Some(self.at(alloc).site(p, "supplied boundaries")),
                explicit_infinity_site: None,
            },
            allocation_site: self.at(alloc).site(p, "bucket allocation"),
            update_site: Some(self.at(increment).site(p, "bucket increment")),
            snapshot_site: self.at(push).site(p, "snapshot pairs"),
            blockers,
        })
    }

    fn bucket_export(&mut self, id: FunctionId, result: Id, start: Id) -> Option<HistogramExporterIr> {
        let p = self.p;
        let end = self.nodes.len();
        let pushes: Vec<_> = self.pushes(start, end).collect();
        let (pair, cut, count, entries, sliced) = (start..end).find_map(|cut| {
            let Value::Index(pair, Some(0)) = *self.val(cut) else { return None };
            let items = match *self.val(pair) {
                Value::Element(v) | Value::Index(v, None) => v,
                _ => return None,
            };
            let (entries, sliced) = match self.val(items) {
                Value::Call { receiver, name: "slice", args, .. } if args.last().is_some_and(|&a| self.number(a) == Some(-1.)) => {
                    (*receiver, true)
                }
                _ => (items, false),
            };
            if !matches!(self.val(entries), Value::Field(..)) {
                return None;
            }
            let count = (pair..end).find(|&v| matches!(self.val(v),Value::Index(base,Some(1)) if *base==pair))?;
            Some((pair, cut, count, entries, sliced))
        })?;
        let Value::Field(state, prop) = *self.val(entries) else { return None };
        let field = |v| {
            if let Value::Field(base, key) = *self.val(v)
                && base == state
            {
                Some(key)
            } else {
                None
            }
        };
        let mut blockers = vec![];
        if self.tests.iter().any(|&v| matches!(self.val(v),Value::Call{receiver,name:"isFinite",args,..} if args.first()==Some(&cut) && *receiver != UNKNOWN && !self.global(*receiver,"Number"))) {
            blockers.push(("unverified finite-boundary predicate".into(),None));
        }
        let mut total = None;
        let mut tail = None;
        let (site, kind) = if let Some(&(site, bounds, _)) = pushes.iter().find(|&&(_, _, v)| v == cut) {
            let (step, counts, count_step, previous) = pushes.iter().find_map(|&(v, receiver, item)| {
                if receiver == bounds {
                    return None;
                }
                match self.val(item) {
                    Value::Binary(BinOp::Sub, c, prev) if *c == count => Some((v, receiver, NumericCountStep::CumulativeDiff, Some(*prev))),
                    _ if item == count => Some((v, receiver, NumericCountStep::RawCumulative, None)),
                    Value::Call { args, .. } if args.iter().any(|&a| self.contains(a, |n| n == count)) => {
                        blockers
                            .push(("unresolved custom aggregation of bucket counts".into(), Some(self.at(item).site(p, "aggregation"))));
                        Some((v, receiver, NumericCountStep::CumulativeDiff, None))
                    }
                    _ => None,
                }
            })?;
            let mut tail_policy = NumericTailPolicy::None;
            for &(v, receiver, arg) in &pushes {
                if receiver != counts || v <= step {
                    continue;
                }
                tail = Some(v);
                tail_policy = match *self.val(arg) {
                    Value::Binary(BinOp::Sub, n, prev) if field(n).is_some() => {
                        total = field(n);
                        if previous == Some(prev) {
                            NumericTailPolicy::TotalMinusLastCumulative
                        } else if self.number(prev) == Some(0.) {
                            NumericTailPolicy::FullTotal
                        } else {
                            blockers.push(("unverified overflow subtraction".into(), None));
                            NumericTailPolicy::None
                        }
                    }
                    _ if field(arg).is_some() => {
                        total = field(arg);
                        NumericTailPolicy::FullTotal
                    }
                    Value::Number(0.) => NumericTailPolicy::ConstantZero,
                    _ => {
                        blockers.push(("unresolved custom aggregation of overflow".into(), None));
                        NumericTailPolicy::None
                    }
                };
            }
            let returned = self.fields.get(&result)?;
            let exports = |obj| returned.values().any(|&v| v == obj || self.fields.get(&v).is_some_and(|m| m.values().any(|&x| x == obj)));
            if !exports(bounds) || !exports(counts) {
                return None;
            }
            let mut fields = returned.values().filter_map(|&v| field(v)).filter(|&name| name != prop);
            let returned_total = fields.next();
            if total.is_none() && fields.next().is_none() {
                total = returned_total;
            }
            let guard = self.nodes[site].guard;
            let bound_policy = if self.finite_only(guard, cut) {
                NumericBoundPolicy::SkipPosInfinity
            } else if self.drops_last(guard, entries) {
                NumericBoundPolicy::DropLastIndex
            } else {
                NumericBoundPolicy::EmitAll
            };
            (
                site,
                ExporterKind::Numeric(NumericLoopIr {
                    bound_policy,
                    count_step,
                    tail_policy,
                    skip_count_when_bound_skipped: self.nodes[step].guard == guard,
                    loop_excludes_last_entry: sliced || self.drops_last(self.nodes[pair].guard, entries),
                    exports_total: returned_total.is_some(),
                }),
            )
        } else {
            let (site, lines, mapped) = pushes.iter().find_map(|&(v, target, item)| {
                let Value::TextParts(parts) = self.val(item) else { return None };
                if !parts.contains(&count) || !parts.iter().any(|&a| matches!(self.val(a),Value::Text(s) if s.contains("le="))) {
                    return None;
                }
                let mapped = parts.iter().any(|&a| {
                    matches!(self.val(a), Value::Choice(..))
                        && self.contains(a, |n| n == cut)
                        && self.contains(a, |n| matches!(self.val(n), Value::Text("+Inf")))
                });
                (mapped || parts.contains(&cut)).then_some((v, target, mapped))
            })?;
            let mut tail_policy = TextTailPolicy::None;
            for &(v, target, item) in &pushes {
                if target != lines || v <= site {
                    continue;
                }
                let Value::TextParts(parts) = self.val(item) else { continue };
                if !parts.iter().any(|&a| matches!(self.val(a),Value::Text(s) if s.contains("le=\"+Inf\""))) {
                    continue;
                }
                total = parts.iter().find_map(|&a| field(a));
                tail = Some(v);
                tail_policy = if matches!(self.val(self.nodes[v].guard), Value::And(..)) {
                    TextTailPolicy::AppendPlusInfIfMissing
                } else {
                    TextTailPolicy::AppendPlusInfTotal
                };
            }
            let bound_policy = if mapped {
                TextBoundPolicy::MapPosInfinityToPlusInf
            } else if self.finite_only(self.nodes[site].guard, cut) {
                TextBoundPolicy::SkipPosInfinity
            } else {
                TextBoundPolicy::PrintAllRaw
            };
            (site, ExporterKind::Text(TextLoopIr { bound_policy, tail_policy, emits_cumulative: true, exports_total: total.is_some() }))
        };
        let (path, source_digest) = self.digest(p.calls.functions[id].0);
        Some(HistogramExporterIr {
            path,
            name: p.function(id).label().into(),
            source_digest,
            kind,
            buckets_prop_hint: Some(prop.into()),
            total_prop_hint: total.map(str::to_string),
            site: self.origin(id).site(p, "histogram exporter"),
            loop_site: self.at(site).site(p, "bucket emission"),
            tail_site: tail.map(|v| self.at(v).site(p, "terminal bucket")),
            blockers,
        })
    }
}

pub(super) fn histograms(p: &Program) -> HistogramProgramIr {
    let facts = collect(p, Demand::Histogram, |tr, id, result, start| {
        let file = p.calls.functions[id].0;
        let mut facts = HistogramFacts::default();
        for (v, _, arg) in tr.pushes(start, tr.nodes.len()) {
            if tr.infinity(arg) {
                facts.infinity = Some(tr.at(v).site(p, "explicit infinite boundary"))
            }
        }
        let producer = tr.producer(id, result, start);
        if producer.is_some() {
            for (&obj, fields) in &tr.fields {
                if tr.at(obj).body != Body::Module(file) || !matches!(tr.val(obj), Value::Object(AllocKind::Array)) {
                    continue;
                }
                let values = (0..fields.len())
                    .map(|i| {
                        let item = tr.field(obj, &i.to_string())?;
                        if tr.infinity(item) { Some(f64::INFINITY) } else { tr.number(item) }
                    })
                    .collect::<Option<Vec<_>>>();
                let Some(values) = values else { continue };
                if values.last() == Some(&f64::INFINITY) {
                    facts.infinity = Some(tr.at(obj).site(p, "explicit infinite boundary"));
                }
                if values.windows(2).any(|w| w[0] >= w[1] || w[0].is_nan() || w[1].is_nan()) {
                    facts.unsorted = Some(tr.at(obj).site(p, "literal boundaries"));
                }
            }
            facts.producer = producer;
        } else {
            facts.exporter = tr.bucket_export(id, result, start);
        }
        Some((file, facts))
    });
    let mut result = HistogramProgramIr::default();
    let mut linked = BTreeSet::new();
    let mut exporters = vec![];
    let mut producers = vec![];
    let mut sentinels = BTreeMap::new();
    for (file, fact) in facts {
        if let Some(site) = fact.infinity {
            sentinels.insert(file, site);
        }
        if let Some(mut producer) = fact.producer {
            if let Some(site) = fact.unsorted {
                producer.blockers.push(("unsorted, NaN or duplicate boundaries".into(), Some(site)));
            }
            producers.push((file, producer));
        }
        if let Some(exporter) = fact.exporter {
            exporters.push((file, exporter));
        }
    }
    for (file, mut producer) in producers {
        if let Some(site) = sentinels.get(&file).or_else(|| p.imports.of(file).find_map(|(_, target, _)| sentinels.get(&target))) {
            producer.sentinels.allows_explicit_infinity = true;
            producer.sentinels.explicit_infinity_site = Some(site.clone());
        }
        let mut matches = vec![];
        let mut blockers = producer.blockers.clone();
        let mut sources = BTreeMap::from([(producer.path.clone(), producer.source_digest.clone())]);
        for (i, (owner, exp)) in exporters.iter().enumerate() {
            if exp.buckets_prop_hint.as_ref() != Some(&producer.buckets_prop)
                || exp.total_prop_hint.as_ref().is_some_and(|k| k != &producer.total_prop)
            {
                continue;
            }
            if *owner != file
                && !p.imports.imports(*owner, file)
                && !p.files[file]
                    .exports
                    .iter()
                    .enumerate()
                    .any(|(idx, _)| p.referrers.get(&(file, idx)).is_some_and(|refs| refs.iter().any(|r| r.file == *owner)))
            {
                continue;
            }
            linked.insert(i);
            sources.insert(exp.path.clone(), exp.source_digest.clone());
            blockers.extend(exp.blockers.clone());
            matches.push(exp.clone());
        }
        if !matches.is_empty() {
            result.pipelines.push(HistogramPipelineIr {
                producer,
                exporters: matches,
                source_digests: sources.into_iter().collect(),
                blockers,
            });
        }
    }
    for (i, (_, exp)) in exporters.into_iter().enumerate() {
        if !linked.contains(&i)
            && let Some((reason, _)) = exp.blockers.first().cloned()
        {
            result.orphan_blockers.push((exp, reason));
        }
    }
    result
}
