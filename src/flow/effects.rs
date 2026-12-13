//! The core domain: where each value comes from (allocated here, a parameter, outer state, a thrown
//! value), and from that what the function mutates, lets escape, invokes, tests, reads and writes
//! outside itself, returns and throws. Its result is the function's `Summary`, and every bit of its
//! `Effects` but the two the call graph names (`ASSERTS`, `RETRIES`) is derived here.

use super::interp::{self, Cx, Domain, Exit, State, Target};
use super::platform::{self, Returns, Row};
use crate::finding::Span;
use crate::model::{
    Access, Atom, CalleeRef, Const, Effects, FalsySet, FunctionId, Invoked, Key, Local, Mutation, MutationKind, Nullish, Op, Origin,
    OuterFact, ParamFact, PromiseFact, Restore, ReturnFact, Slot, Summary, Term, Test, Throws, Tick, Trust, TyTag,
};
use crate::program::calls;
use crate::rules::lexicon;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// Most values come from at most one argument. Only a join needs a set.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
enum Params {
    #[default]
    None,
    One(usize),
    Many(Arc<BTreeSet<usize>>),
}

impl Params {
    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        let single = match self {
            Self::One(i) => Some(*i),
            _ => None,
        };
        let many = match self {
            Self::Many(set) => Some(set.iter().copied()),
            _ => None,
        };
        single.into_iter().chain(many.into_iter().flatten())
    }

    fn union(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::None, x) | (x, Self::None) => x.clone(),
            (a, b) if a == b => a.clone(),
            (a, b) => Self::Many(Arc::new(a.iter().chain(b.iter()).collect())),
        }
    }
}

/// Where a value may come from: a union over the paths into the op.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Value {
    /// Allocated by this function, or returned fresh by a callee.
    pub fresh: bool,
    params: Params,
    fields: Params,
    pub this: bool,
    pub this_field: bool,
    /// Module-level, captured or global state, or an object reached from it.
    pub outer: Outer,
    pub caught: bool,
    /// Anything else: a primitive, a callee's result of unknown origin.
    pub other: bool,
    /// Bits of `NULL`, `UNDEFINED`, `EMPTY`, `ZERO`, `NAN`, `FALSE`: the falsy constants it may be.
    pub falsy: u8,
    /// An `Error` made by the platform's constructors.
    pub error: bool,
}

/// The outer state a value may come from: none, one slot, or more than one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Outer {
    #[default]
    None,
    One(OuterSlot),
    Many,
}

impl Outer {
    fn join(self, other: Outer) -> Outer {
        match (self, other) {
            (Outer::None, o) | (o, Outer::None) => o,
            (a, b) if a == b => a,
            _ => Outer::Many,
        }
    }

    fn any(self) -> bool {
        self != Outer::None
    }
}

/// A `Slot` the domain can copy with a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuterSlot {
    Module(Atom),
    Captured { function: usize, local: Local },
    Global(Atom),
    Import { import: usize, name: Atom },
}

impl OuterSlot {
    fn of(slot: &Slot) -> OuterSlot {
        match *slot {
            Slot::Module(atom) => OuterSlot::Module(atom),
            Slot::Captured { function, local } => OuterSlot::Captured { function, local },
            Slot::Global(atom) => OuterSlot::Global(atom),
            Slot::Import { import, name } => OuterSlot::Import { import, name },
        }
    }

    fn slot(self) -> Slot {
        match self {
            OuterSlot::Module(atom) => Slot::Module(atom),
            OuterSlot::Captured { function, local } => Slot::Captured { function, local },
            OuterSlot::Global(atom) => Slot::Global(atom),
            OuterSlot::Import { import, name } => Slot::Import { import, name },
        }
    }
}

const NULL: u8 = 1;
const UNDEFINED: u8 = 1 << 1;
const EMPTY: u8 = 1 << 2;
const ZERO: u8 = 1 << 3;
const NAN: u8 = 1 << 4;
const FALSE: u8 = 1 << 5;

impl Value {
    const OTHER: Value = Value {
        fresh: false,
        params: Params::None,
        fields: Params::None,
        this: false,
        this_field: false,
        outer: Outer::None,
        caught: false,
        other: true,
        falsy: 0,
        error: false,
    };
    const FRESH: Value = Value { fresh: true, other: false, ..Value::OTHER };

    fn join(&self, b: &Value) -> Value {
        Value {
            fresh: self.fresh || b.fresh,
            params: self.params.union(&b.params),
            fields: self.fields.union(&b.fields),
            this: self.this || b.this,
            this_field: self.this_field || b.this_field,
            outer: self.outer.join(b.outer),
            caught: self.caught || b.caught,
            other: self.other || b.other,
            falsy: self.falsy | b.falsy,
            error: self.error && b.error,
        }
    }

    /// An object this function did not allocate: writing it is visible outside.
    fn foreign(&self) -> bool {
        self.params != Params::None
            || self.fields != Params::None
            || self.this
            || self.this_field
            || self.outer.any()
            || self.caught
            || self.other
    }

    /// What a field read of it gives.
    fn field(&self) -> Value {
        Value {
            fields: self.params.union(&self.fields),
            this_field: self.this || self.this_field,
            outer: self.outer,
            other: self.fresh || self.other || self.caught,
            ..Value::default()
        }
    }

    fn origin(&self) -> Origin {
        let mut v = self.clone();
        v.falsy = 0;
        v.error = false;
        let param = |index, field| match u8::try_from(index) {
            Ok(i) if field => Origin::ParamField(i),
            Ok(i) => Origin::Param(i),
            Err(_) => Origin::WideParam { index, field },
        };
        match (&v.params, &v.fields) {
            (Params::One(i), _) if v == Value { params: Params::One(*i), ..Value::default() } => param(*i, false),
            (_, Params::One(i)) if v == Value { fields: Params::One(*i), ..Value::default() } => param(*i, true),
            _ if v == Value::FRESH => Origin::Fresh,
            _ if v.outer.any() && v == Value { outer: v.outer, ..Value::default() } => Origin::Outer,
            _ if v == Value { caught: true, ..Value::default() } => Origin::Caught,
            _ if *self == Value::default() || v == Value::OTHER => Origin::Unknown,
            _ => Origin::Mixed,
        }
    }
}

/// What the domain keeps besides the values: whether some path into the op suspended.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Extra {
    pub awaited: bool,
}

/// What one run of the domain collects: may-facts, joined over every path it reaches.
#[derive(Default)]
pub struct Collected {
    effects: Effects,
    params: Vec<ParamFact>,
    this: ParamFact,
    returned: Option<Value>,
    return_tag: Option<TyTag>,
    nullish: Nullish,
    falsy: FalsySet,
    outer: BTreeMap<Slot, OuterFact>,
    throws: Option<(bool, bool)>,
    errors_only: bool,
}

/// The effects domain over one function.
pub struct EffectsDomain {
    facts: Collected,
    /// Per local, whether an `await` reads it.
    awaited: Vec<bool>,
    /// Callees whose non-captured `summary.outer` entries have already been folded for a given `awaited` state,
    /// mapped to whether the callee mutates any variable captured from this function.
    absorbed_outer: HashMap<(FunctionId, bool), bool>,
}

impl EffectsDomain {
    pub fn new(cx: &Cx) -> Self {
        let count = usize::from(cx.body.params);
        let mut facts = Collected { params: vec![ParamFact::default(); count], errors_only: true, ..Collected::default() };
        for (i, param) in facts.params.iter_mut().enumerate() {
            param.escapes.captured = cx.body.locals[i].captured;
        }
        let mut awaited = vec![false; cx.body.locals.len()];
        for op in &cx.body.ops {
            if let Op::Await { of, .. } = op {
                awaited[*of as usize] = true;
            }
        }
        EffectsDomain { facts, awaited, absorbed_outer: HashMap::new() }
    }

    /// `value` is changed in place, by `kind`, through `key` when a field is written.
    fn mutate(&mut self, cx: &Cx, extra: Extra, value: &Value, kind: MutationKind, key: Option<&str>, span: Span) {
        let mutation = |path: Vec<String>| Mutation { kind, path, span: Some(span) };
        let direct = key.map(|k| vec![k.to_string()]).unwrap_or_default();
        for i in value.params.iter() {
            raise(&mut self.facts.params[i].mutates, mutation(direct.clone()));
        }
        for i in value.fields.iter() {
            raise(&mut self.facts.params[i].mutates, mutation(vec!["*".to_string()]));
        }
        if value.this || value.this_field {
            raise(&mut self.facts.this.mutates, mutation(if value.this { direct } else { vec!["*".to_string()] }));
        }
        match value.outer {
            Outer::One(slot) => self.outer(cx, &slot.slot(), true, None, extra),
            // Some outer state, not one slot: the write is real, which slot is not known.
            Outer::Many => self.facts.effects = self.facts.effects.with(Effects::WRITES_SLOT),
            Outer::None => {}
        }
        if value.foreign() {
            self.facts.effects = self.facts.effects.with(Effects::WRITES_ELEM);
        }
    }

    /// `value` is kept somewhere that outlives the call.
    fn store(&mut self, value: &Value) {
        for i in value.params.iter() {
            self.facts.params[i].escapes.stored = true;
        }
        if value.this {
            self.facts.this.escapes.stored = true;
        }
    }

    /// An access to state outside the function; a write sets the bit callers clobber by.
    fn outer(&mut self, cx: &Cx, slot: &Slot, write: bool, from: Option<&Value>, extra: Extra) {
        if write {
            let bit = if matches!(slot, Slot::Global(_)) { Effects::WRITES_GLOBAL } else { Effects::WRITES_SLOT };
            self.facts.effects = self.facts.effects.with(bit);
        }
        let from_param = from.and_then(|v| v.params.iter().next());
        let tick = if extra.awaited { Tick::AfterAwait } else { Tick::Same };
        let fact = self.facts.outer.entry(slot.clone()).or_insert(OuterFact {
            file: cx.file,
            slot: slot.clone(),
            access: if write { Access::Write } else { Access::Read },
            from_param,
            tick,
            restored: Restore::Never,
        });
        let both = (fact.access == Access::Write) != write || fact.access == Access::ReadWrite;
        fact.access = if both { Access::ReadWrite } else { fact.access };
        fact.from_param = fact.from_param.or(from_param);
        if tick == Tick::AfterAwait {
            fact.tick = Tick::AfterAwait;
        }
    }

    fn key<'c>(&self, cx: &'c Cx, key: &Key) -> Option<&'c str> {
        match key {
            Key::Static(atom) => Some(cx.atom(*atom)),
            Key::Index(_) | Key::Dynamic(_) => None,
        }
    }

    /// The function's summary: the facts collected, plus `named`, the bits the call graph reads off
    /// the names of what the function calls.
    pub fn summary(self, cx: &Cx, named: Effects, truncated: bool) -> Summary {
        let facts = self.facts;
        let origin = facts.returned.as_ref().map_or(Origin::Unknown, Value::origin);
        let mut effects = facts.effects.with(named);
        if origin == Origin::Fresh {
            effects = effects.with(Effects::OWNED_RETURN);
        }
        if matches!(origin, Origin::Param(_) | Origin::WideParam { field: false, .. }) {
            effects = effects.with(Effects::RETURNS_ARG);
        }
        let mutated = facts.params.iter().chain([&facts.this]).any(|p| p.mutates.kind != MutationKind::None);
        if mutated || effects.any(Effects::WRITES_SLOT.with(Effects::WRITES_GLOBAL)) {
            effects = effects.with(Effects::WRITES_OUTER);
        }
        let throws = match facts.throws {
            None => Throws::Never,
            Some((sync, rejects)) => Throws::May { sync, rejects, errors_only: facts.errors_only },
        };
        if throws.may() {
            effects = effects.with(Effects::THROWS);
        }
        if throws.may() && cx.function.is_async {
            effects = effects.with(Effects::REJECTS);
        }
        // What the run did not finish seeing may be anything.
        if truncated {
            effects = effects.with(Effects::UNKNOWN);
        }
        // `Throws` holds only the throws something proves; that the promise never rejects needs every
        // call known and nothing awaited, whose rejection would pass through.
        let promise = match (cx.function.is_async, throws) {
            (false, _) => PromiseFact::NotAPromise,
            (true, Throws::Never) if !effects.any(Effects::UNKNOWN.with(Effects::AWAITS)) => PromiseFact::Settles,
            (true, _) => PromiseFact::MayReject,
        };
        Summary {
            effects,
            forwards_to: None,
            params: facts.params,
            this: facts.this,
            ret: ReturnFact {
                tag: facts.return_tag.unwrap_or_default(),
                nullish: facts.nullish,
                falsy: facts.falsy,
                origin,
                promise,
                ..ReturnFact::default()
            },
            outer: facts.outer.into_values().collect(),
            throws,
            trust: if truncated { Trust::Truncated } else { Trust::Exact },
        }
    }

    /// What calling a function whose summary is `summary` at `span` does to the caller's own effects:
    /// its transitive bits, and its writes to state outside the caller. A closure's write to a
    /// variable of the caller itself is a change to what that variable holds now: the caller's own
    /// object stays inside it, a parameter's is the caller's caller's.
    fn absorb(&mut self, cx: &Cx, state: &State<Self>, span: Span, (id, summary): (FunctionId, &Summary), attribute: bool) {
        let index = cx.program.calls.functions[cx.id].1;
        let passed = summary.effects.only(Effects::TRANSITIVE).without(Effects::THROWS.with(Effects::WRITES_SLOT));
        self.facts.effects = self.facts.effects.with(passed);
        let key = (id, state.extra.awaited);
        let prev_has_captured = self.absorbed_outer.get(&key).copied();
        let first_outer = prev_has_captured.is_none();
        if first_outer || (attribute && prev_has_captured == Some(true)) {
            let mut has_named_write = false;
            let mut has_captured = false;
            for fact in &summary.outer {
                let write = fact.access != Access::Read;
                if write {
                    has_named_write = true;
                }
                match fact.slot {
                    Slot::Captured { function, local } if fact.file == cx.file && function == index => {
                        has_captured = true;
                        let value = &state.locals[local as usize];
                        if attribute && write && !value.fresh && value.foreign() && !value.other && !rebinds(cx, id, local) {
                            self.mutate(cx, state.extra, value, MutationKind::Writes, None, span);
                        }
                    }
                    _ if first_outer && fact.file == cx.file => self.outer(cx, &fact.slot, write, None, state.extra),
                    _ if first_outer && write => self.facts.effects = self.facts.effects.with(Effects::WRITES_SLOT),
                    _ => {}
                }
            }
            if first_outer {
                self.absorbed_outer.insert(key, has_captured);
                // A write the callee could not name a slot for.
                if summary.effects.has(Effects::WRITES_SLOT) && !has_named_write {
                    self.facts.effects = self.facts.effects.with(Effects::WRITES_SLOT);
                }
            }
        }
    }

    /// The function `local` holds when a closure of this body made it.
    fn closure(&self, cx: &Cx, local: Local) -> Option<FunctionId> {
        match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Closure { function, .. }) => Some(cx.program.calls.functions.partition_point(|(f, _)| *f < cx.file) + function),
            _ => None,
        }
    }

    /// `local` is called before the call it is passed to returns, or `may` be: when it is a closure of
    /// this body, what it does is done by this function. What a closure only may do adds to the
    /// function's effects, never to what the function is proved to change.
    fn runs(&mut self, cx: &Cx, state: &State<Self>, span: Span, local: Local, may: bool) {
        let Some(id) = self.closure(cx, local) else { return };
        match cx.summaries.get(id) {
            Some(summary) if summary.trust == Trust::Exact => self.absorb(cx, state, span, (id, summary), !may),
            _ => self.facts.effects = self.facts.effects.with(Effects::UNKNOWN),
        }
    }

    fn row_call(&mut self, cx: &Cx, at: u32, op: &Op, row: &Row, state: &mut State<Self>) {
        let Op::Call { to, this, args, .. } = op else { return };
        let span = cx.body.spans[at as usize];
        self.facts.effects = self.facts.effects.with(row.effects.only(Effects::TRANSITIVE));
        if let Some(receiver) = this {
            let value = &state.locals[*receiver as usize];
            if row.receiver != MutationKind::None {
                self.mutate(cx, state.extra, value, row.receiver, None, span);
            }
            if row.handles_promise {
                self.handles(value);
            }
        }
        if let Some(arg) = row.writes_arg.and_then(|i| args.get(usize::from(i))) {
            self.mutate(cx, state.extra, &state.locals[arg.value as usize], MutationKind::Writes, None, span);
        }
        for (i, arg) in args.iter().enumerate() {
            let value = &state.locals[arg.value as usize];
            let bit = 1u8.checked_shl(i as u32).unwrap_or_default();
            let invoked = Invoked { now: row.now & bit != 0, later: row.later & bit != 0, result_dropped: false };
            self.invoke(value, invoked);
            if invoked.later {
                self.store(value);
            }
            if invoked.now {
                self.runs(cx, state, span, arg.value, false);
            }
        }
        let result = match row.returns {
            Returns::Fresh => Value::FRESH,
            Returns::Receiver => this.map_or(Value::OTHER, |t| state.locals[t as usize].clone()),
            Returns::Arg(i) => args.get(usize::from(i)).map_or(Value::OTHER, |a| state.locals[a.value as usize].clone()),
            Returns::Other => Value::OTHER,
        };
        state.locals[*to as usize] = Value { error: row.tag == TyTag::Error, ..result };
    }

    fn invoke(&mut self, value: &Value, invoked: Invoked) {
        if !invoked.now && !invoked.later {
            return;
        }
        for i in value.params.iter() {
            let fact = &mut self.facts.params[i].invoked;
            fact.now |= invoked.now;
            fact.later |= invoked.later;
            fact.result_dropped |= invoked.result_dropped;
        }
    }

    fn handles(&mut self, value: &Value) {
        if value.params != Params::None {
            self.facts.effects = self.facts.effects.with(Effects::HANDLES_PROMISE);
        }
    }

    /// A call nothing resolves: it may do anything, so the function is not pure. What its name says
    /// is kept where a rule read it before there were summaries: a mutating method changes its
    /// receiver, a known I/O call does I/O, a `use*` call is a hook, `.catch(f)` handles a promise.
    fn unknown(&mut self, cx: &Cx, at: u32, op: &Op, state: &State<Self>) {
        let Op::Call { to, callee, this, args, .. } = op else { return };
        self.facts.effects = self.facts.effects.with(Effects::UNKNOWN);
        if let CalleeRef::Value(local) = callee {
            self.invoke(
                &state.locals[*local as usize],
                Invoked { now: !state.extra.awaited, later: state.extra.awaited, result_dropped: cx.reads[*to as usize] == 0 },
            );
        }
        let span = cx.body.spans[at as usize];
        let site = match callee {
            CalleeRef::Site(site) => cx.function.calls.get(*site as usize),
            _ => None,
        };
        let name = match callee {
            CalleeRef::Site(_) => site.map_or("", |c| c.name.as_str()),
            CalleeRef::Member { key } | CalleeRef::Global(key) => cx.atom(*key),
            CalleeRef::Value(_) => "",
        };
        if site.is_some_and(|c| calls::does_io(cx.facts, c)) {
            self.facts.effects = self.facts.effects.with(Effects::IO);
        }
        if lexicon::is_hook(name) {
            self.facts.effects = self.facts.effects.with(Effects::HOOKS);
        }
        // A method named as an array's that calls its callback before returning (`forEach`, `map`) does
        // so on whatever it is called on; any other callback only may run.
        let now = this.and(platform::method(TyTag::Array, name)).map_or(0, |row| row.now);
        for (i, arg) in args.iter().enumerate() {
            self.runs(cx, state, span, arg.value, now & 1u8.checked_shl(i as u32).unwrap_or_default() == 0);
        }
        let Some(receiver) = this.map(|r| &state.locals[r as usize]) else { return };
        if name == "catch" && !args.is_empty() || name == "then" && args.len() >= 2 {
            self.handles(receiver);
        }
        // `await store.set(k, v)` and `return store.set(k, v)` ask a service for an answer; an
        // array's, a `Map`'s or a `Set`'s method is a statement. A collection's `clear()` takes no
        // key and its `delete(key)` one: `starts.clear(id)` and `file.delete()` are some other object's.
        let answer = self.awaited[*to as usize] || matches!(name, "set" | "add" | "delete" | "clear") && cx.reads[*to as usize] > 0;
        let arity = match name {
            "clear" => args.is_empty(),
            "delete" => !args.is_empty(),
            _ => true,
        };
        if lexicon::mutates(name) && arity && !answer {
            let kind = match name {
                "push" | "unshift" | "add" | "set" => MutationKind::Appends,
                "delete" | "clear" => MutationKind::Writes,
                _ => MutationKind::Reorders,
            };
            self.mutate(cx, state.extra, receiver, kind, None, span);
        }
    }
}

/// Keeps the stronger of two mutations: a write over a reorder over an append.
fn raise(into: &mut Mutation, mutation: Mutation) {
    if mutation.kind > into.kind {
        *into = mutation;
    }
}

impl Domain for EffectsDomain {
    type Value = Value;
    type Extra = Extra;

    fn entry(&self, cx: &Cx, local: Local) -> Value {
        let params = Local::from(cx.body.params);
        match local {
            l if l < params => Value { params: Params::One(l as usize), ..Value::default() },
            l if l == params => Value { this: true, ..Value::default() },
            _ => Value { falsy: UNDEFINED, ..Value::OTHER },
        }
    }

    fn silent(&self) -> Value {
        Value::OTHER
    }

    fn join(&self, a: &Value, b: &Value) -> Value {
        a.join(b)
    }

    fn widen(&self, old: &Value, new: &Value) -> Value {
        if old == new {
            return old.clone();
        }
        let joined = old.join(new);
        Value {
            fresh: joined.fresh,
            params: joined.params,
            fields: joined.fields,
            this: joined.this,
            this_field: joined.this_field,
            outer: if old.outer != joined.outer { Outer::Many } else { joined.outer },
            caught: joined.caught,
            other: true,
            falsy: if old.falsy != joined.falsy { NULL | UNDEFINED | EMPTY | ZERO | NAN | FALSE } else { joined.falsy },
            error: joined.error,
        }
    }

    fn join_extra(&self, into: &mut Extra, other: &Extra, _: bool) {
        into.awaited |= other.awaited;
    }

    fn transfer(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut State<Self>) {
        let span = cx.body.spans[at as usize];
        let value = |l: Local| &state.locals[l as usize];
        let result = match op {
            Op::Const { value: constant, .. } => {
                let falsy = match constant {
                    Const::Null => NULL,
                    Const::Undefined => UNDEFINED,
                    Const::String(atom) if cx.atom(*atom).is_empty() => EMPTY,
                    Const::Number(n) if *n == 0.0 => ZERO,
                    Const::Number(n) if n.is_nan() => NAN,
                    Const::Bool(false) => FALSE,
                    _ => 0,
                };
                Value { falsy, ..Value::OTHER }
            }
            Op::Alloc { .. } | Op::Closure { .. } => Value::FRESH,
            Op::Copy { from, .. } | Op::Assert { from, .. } => value(*from).clone(),
            Op::Load { base, key, .. } => {
                if let Key::Dynamic(k) = key {
                    for i in value(*k).params.iter() {
                        self.facts.params[i].tested.key = true;
                    }
                }
                value(*base).field()
            }
            Op::Iterate { of, .. } => value(*of).field(),
            Op::Store { base, key, from } => {
                let (base, from) = (value(*base), value(*from));
                self.mutate(cx, state.extra, base, MutationKind::Writes, self.key(cx, key), span);
                if base.foreign() {
                    self.store(from);
                }
                return;
            }
            Op::Delete { base, key, .. } => {
                self.mutate(cx, state.extra, value(*base), MutationKind::Writes, self.key(cx, key), span);
                Value::OTHER
            }
            Op::Spread { to, from: _, shallow: _ } => {
                self.mutate(cx, state.extra, value(*to), MutationKind::Writes, None, span);
                return;
            }
            Op::LoadOuter { slot, .. } => {
                if let Slot::Global(name) = slot
                    && calls::io_global(cx.atom(*name))
                {
                    self.facts.effects = self.facts.effects.with(Effects::IO);
                }
                self.outer(cx, slot, false, None, state.extra);
                Value { outer: Outer::One(OuterSlot::of(slot)), ..Value::default() }
            }
            Op::StoreOuter { slot, from } => {
                let from = value(*from);
                self.store(from);
                self.outer(cx, slot, true, Some(from), state.extra);
                return;
            }
            Op::Await { of, .. } => {
                self.facts.effects = self.facts.effects.with(Effects::EPOCH_AWAIT.with(Effects::AWAITS));
                self.handles(value(*of));
                state.extra.awaited = true;
                Value::OTHER
            }
            Op::Yield { .. } => {
                self.facts.effects = self.facts.effects.with(Effects::EPOCH_AWAIT.with(Effects::AWAITS));
                state.extra.awaited = true;
                Value::OTHER
            }
            Op::Catch { .. } => Value { caught: true, ..Value::default() },
            Op::Unary { .. } | Op::Binary { .. } | Op::Concat { .. } | Op::Call { .. } => Value::OTHER,
        };
        if let Some(to) = op.defines() {
            state.locals[to as usize] = result;
        }
    }

    fn call(&mut self, cx: &Cx, at: u32, op: &Op, target: &Target, state: &mut State<Self>) {
        let summary = match target {
            Target::Platform(row) => return self.row_call(cx, at, op, row, state),
            Target::Function { id, summary } => (*id, *summary),
            Target::Unknown => return,
        };
        let (id, summary) = summary;
        let Op::Call { to, this, args, callee, .. } = op else { return };
        let span = cx.body.spans[at as usize];
        self.absorb(cx, state, span, (id, summary), true);
        let dropped = cx.reads[*to as usize] == 0;
        // Arguments after a spread are at unknown positions.
        let positional = args.iter().take_while(|a| !a.spread);
        for (i, arg) in positional.enumerate() {
            let Some(fact) = summary.params.get(i) else { break };
            let value = &state.locals[arg.value as usize];
            // The callee changes objects it is given; a primitive passed in has no fields to change.
            let primitive = matches!(
                cx.body.locals[arg.value as usize].tag,
                TyTag::Undefined | TyTag::Null | TyTag::Bool | TyTag::Number | TyTag::BigInt | TyTag::String | TyTag::Symbol
            );
            if fact.mutates.kind != MutationKind::None && !primitive {
                self.mutate(cx, state.extra, value, fact.mutates.kind, fact.mutates.path.first().map(String::as_str), span);
            }
            if fact.escapes.stored || fact.escapes.captured {
                self.store(value);
            }
            self.invoke(value, Invoked { result_dropped: dropped && fact.invoked.result_dropped, ..fact.invoked });
            if fact.invoked.now {
                self.runs(cx, state, span, arg.value, false);
            }
        }
        if let Some(receiver) = this {
            let value = &state.locals[*receiver as usize];
            if summary.this.mutates.kind != MutationKind::None {
                self.mutate(cx, state.extra, value, summary.this.mutates.kind, None, span);
            }
        }
        // The callee awaits or catches a promise it is given: the caller's promises it passes are handled.
        if summary.effects.has(Effects::HANDLES_PROMISE) {
            for arg in args {
                self.handles(&state.locals[arg.value as usize]);
            }
        }
        if let CalleeRef::Value(callee) = callee {
            self.invoke(&state.locals[*callee as usize], Invoked { now: true, later: false, result_dropped: dropped });
        }
        let arg = |i: usize| args.get(i).filter(|a| !a.spread).map_or(Value::OTHER, |a| state.locals[a.value as usize].clone());
        let result = match summary.ret.origin {
            Origin::Fresh => Value::FRESH,
            Origin::Param(i) => arg(usize::from(i)),
            Origin::ParamField(i) => arg(usize::from(i)).field(),
            Origin::WideParam { index, field } => {
                if field {
                    arg(index).field()
                } else {
                    arg(index)
                }
            }
            Origin::Outer => Value { outer: Outer::Many, ..Value::default() },
            Origin::Caught => Value { caught: true, ..Value::default() },
            Origin::Unknown | Origin::Mixed => Value::OTHER,
        };
        state.locals[*to as usize] = Value { error: summary.ret.tag == TyTag::Error, ..result };
    }

    fn escape(&self, _cx: &Cx, _state: &mut State<Self>, _value: Local) {}

    /// On the edge where `on` is falsy or nullish it is a primitive, so nothing reached through it
    /// can change; nor through the result of `on && …`, which copies `on` just before branching on it.
    fn narrow(&self, cx: &Cx, on: Local, test: &Test, holds: bool, state: &mut State<Self>) {
        let primitive = match test {
            Test::Truthy => !holds,
            Test::Nullish | Test::Null | Test::Undefined => holds,
            _ => false,
        };
        if !primitive {
            return;
        }
        let copies = cx.body.blocks.iter().filter_map(|block| match (&block.term, block.ops.end.checked_sub(1)) {
            (Term::Branch { on: tested, .. }, Some(last)) if *tested == on && block.ops.start <= last => match cx.body.ops[last as usize] {
                Op::Copy { to, from } if from == on => Some(to),
                _ => None,
            },
            _ => None,
        });
        for local in std::iter::once(on).chain(copies.collect::<Vec<_>>()) {
            let value = &mut state.locals[local as usize];
            *value = Value { other: true, falsy: value.falsy, ..Value::default() };
        }
    }

    fn exit(&mut self, cx: &Cx, exit: Exit, state: &State<Self>) {
        match exit {
            Exit::Return { value, block } => {
                let span = cx.body.blocks[block as usize].span;
                let returned = value.map_or(Value { falsy: UNDEFINED, ..Value::default() }, |v| state.locals[v as usize].clone());
                let tag = value.map_or(TyTag::Undefined, |v| cx.body.locals[v as usize].tag);
                self.facts.return_tag = match self.facts.return_tag {
                    None => Some(tag),
                    Some(t) if t == tag => Some(t),
                    Some(_) => Some(TyTag::Unknown),
                };
                for i in returned.params.iter() {
                    self.facts.params[i].escapes.returned = true;
                }
                self.facts.this.escapes.returned |= returned.this;
                // An explicit `return null` or `return undefined` is on purpose; falling off the end is not.
                if value.is_some() {
                    let mark = |bit: u8, slot: &mut Option<Span>| {
                        if returned.falsy & bit != 0 && slot.is_none() {
                            *slot = Some(span);
                        }
                    };
                    mark(NULL, &mut self.facts.nullish.null);
                    mark(UNDEFINED, &mut self.facts.nullish.undefined);
                    mark(EMPTY, &mut self.facts.falsy.empty_string);
                    mark(ZERO, &mut self.facts.falsy.zero);
                    mark(NAN, &mut self.facts.falsy.nan);
                    mark(FALSE, &mut self.facts.falsy.r#false);
                }
                self.facts.returned = Some(self.facts.returned.as_ref().map_or_else(|| returned.clone(), |r| r.join(&returned)));
            }
            Exit::Throw { value, at, .. } => {
                // Only a throw something proves: a `throw`, or a callee whose summary or row throws.
                let proved = match at {
                    None => true,
                    Some(at) => matches!(cx.body.ops[at as usize], Op::Call { .. }) && !matches!(interp::resolve(cx, at), Target::Unknown),
                };
                if !proved {
                    return;
                }
                let error = value.is_some_and(|v| state.locals[v as usize].error);
                self.facts.errors_only &= error;
                let (sync, rejects) = if cx.function.is_async { (false, true) } else { (true, false) };
                let (s, r) = self.facts.throws.unwrap_or((false, false));
                self.facts.throws = Some((s || sync, r || rejects));
            }
        }
    }

    /// Calls nothing resolves, once each, with the final state: the interpreter hands them to
    /// `apply_unknown`, which tells the domain nothing it could record.
    fn report(&mut self, cx: &Cx, at: u32, op: &Op, state: &State<Self>) {
        if matches!(op, Op::Call { .. }) && matches!(interp::resolve(cx, at), Target::Unknown) {
            self.unknown(cx, at, op, state);
        }
    }
}

/// Whether function `id` assigns the variable `local` of the function that encloses it: a closure
/// that rebinds `let current` leaves the value `current` held as it was.
fn rebinds(cx: &Cx, id: FunctionId, local: Local) -> bool {
    let (file, index) = cx.program.calls.functions[id];
    let Some(Some(body)) = cx.program.files[file].flows.get(index) else { return false };
    body.ops.iter().any(|op| matches!(op, Op::StoreOuter { slot: Slot::Captured { local: stored, .. }, .. } if *stored == local))
}

#[cfg(test)]
mod tests {
    use crate::model::{MutationKind, Program};

    fn program(text: &str) -> Program {
        super::super::interp::tests::program(text)
    }

    fn summary<'p>(program: &'p Program, name: &str) -> &'p crate::model::Summary {
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some(name)).unwrap();
        &program.summaries[id]
    }

    #[test]
    fn a_throwing_await_reaches_the_handler() {
        // The handler writes the parameter only when the awaited promise rejects.
        let program = program(
            "export async function f(o: { failed?: boolean }, p: Promise<void>) {\n  try {\n    await p\n  } catch {\n    o.failed = true\n  }\n}\n",
        );
        assert_eq!(summary(&program, "f").params[0].mutates.kind, MutationKind::Writes);
    }

    #[test]
    fn mutual_recursion_reaches_a_fixed_point() {
        // `a` mutates its argument only through `b`, which comes after it in the component.
        let text = "export function a(o: { x?: number }, n: number) {\n  if (n > 0) b(o, n - 1)\n}\n\
            function b(o: { x?: number }, n: number) {\n  if (n > 1) a(o, n - 1)\n  else o.x = n\n}\n";
        let program = program(text);
        assert_eq!(summary(&program, "b").params[0].mutates.kind, MutationKind::Writes);
        assert_eq!(summary(&program, "a").params[0].mutates.kind, MutationKind::Writes);
    }

    #[test]
    fn a_fresh_copy_is_no_mutation_of_the_parameter() {
        let program = program(
            "export function sorted(xs: number[]) {\n  const copy = [...xs]\n  copy.sort()\n  return copy\n}\n\
             export function inPlace(xs: number[]) {\n  return xs.sort()\n}\n",
        );
        assert_eq!(summary(&program, "sorted").params[0].mutates.kind, MutationKind::None);
        assert!(summary(&program, "sorted").effects.has(crate::model::Effects::OWNED_RETURN));
        assert_eq!(summary(&program, "inPlace").params[0].mutates.kind, MutationKind::Reorders);
        assert!(summary(&program, "inPlace").effects.has(crate::model::Effects::RETURNS_ARG));
    }

    #[test]
    fn large_bodies_keep_the_last_write_and_every_capture() {
        let captures = (0..40).map(|i| format!("let c{i} = 0;")).collect::<String>();
        let updates = (0..40).map(|i| format!("c{i}++;")).collect::<String>();
        let text = format!(
            "export function run(x: any) {{ {captures} function bump() {{ {updates} }} bump(); const values = [{}]; x.last = 1; }}",
            "0,".repeat(25_001)
        );
        let p = program(&text);
        let body = p.files[0].flows[0].as_ref().unwrap();
        assert!(!body.opaque && body.ops.len() > 50_000);
        assert_eq!(summary(&p, "bump").outer.len(), 40);
        assert_eq!(summary(&p, "run").params[0].mutates.path, ["last"]);
    }

    #[test]
    fn every_argument_has_an_independent_origin_even_after_a_join() {
        for count in [7, 8, 9, 37, 260] {
            let last = count - 1;
            let params = (0..count).map(|i| format!("a{i}: any")).collect::<Vec<_>>().join(",");
            let p = program(&format!("export function run({params}) {{ const x = a1 ? a0 : a{last}; x.last = 1; return a{last} }}"));
            let run = summary(&p, "run");
            assert_eq!(run.params.len(), count);
            assert!(run.params[last].escapes.returned);
            assert_eq!(run.params[last].mutates.path, ["last"]);
            assert_eq!(run.params[0].mutates.path, ["last"]);
            assert!(run.params[1..last].iter().all(|param| param.mutates.kind == MutationKind::None));
        }
    }

    #[test]
    fn a_late_mutation_travels_around_the_whole_recursive_component() {
        let mut source = String::new();
        for i in 0..100 {
            source.push_str(&format!("function f{i}(x: any, cb: () => void) {{ f{}(x, cb) }}\n", i + 1));
        }
        source.push_str("function f100(x: any, cb: () => void) { if (x.repeat) f0(x, cb); else { x.last = 1; cb() } }");
        let p = program(&source);
        let first = summary(&p, "f0");
        assert_eq!(first.trust, crate::model::Trust::Exact);
        assert_eq!(first.params[0].mutates.path, ["last"]);
        assert!(first.params[1].invoked.now);
    }
}
