//! The core domain: where each value comes from (allocated here, a parameter, outer state, a thrown
//! value), and from that what the function mutates, lets escape, invokes, tests, reads and writes
//! outside itself, returns and throws. Its result is the function's `Summary`.

use super::interp::{Cx, Domain, Exit, State, Target};
use super::platform::{Returns, Row};
use crate::finding::Span;
use crate::model::{
    Access, CalleeRef, Const, Effects, FalsySet, Invoked, Key, Local, Mutation, MutationKind, Nullish, Op, Origin, OuterFact, ParamFact,
    PromiseFact, Restore, ReturnFact, Slot, Summary, Test, Throws, Tick, Trust, TyTag,
};
use std::collections::BTreeMap;

/// Where a value may come from: a union over the paths into the op.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Value {
    /// Allocated by this function, or returned fresh by a callee.
    pub fresh: bool,
    /// Bit `i`: parameter `i` itself.
    pub params: u8,
    /// Bit `i`: an object reached through parameter `i`'s fields.
    pub fields: u8,
    pub this: bool,
    pub this_field: bool,
    /// Module-level, captured or global state, or an object reached from it.
    pub outer: bool,
    pub caught: bool,
    /// Anything else: a primitive, a callee's result of unknown origin.
    pub other: bool,
    /// Bits of `NULL`, `UNDEFINED`, `EMPTY`, `ZERO`, `NAN`, `FALSE`: the falsy constants it may be.
    pub falsy: u8,
    /// An `Error` made by the platform's constructors.
    pub error: bool,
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
        params: 0,
        fields: 0,
        this: false,
        this_field: false,
        outer: false,
        caught: false,
        other: true,
        falsy: 0,
        error: false,
    };
    const FRESH: Value = Value { fresh: true, other: false, ..Value::OTHER };

    fn join(self, b: Value) -> Value {
        Value {
            fresh: self.fresh || b.fresh,
            params: self.params | b.params,
            fields: self.fields | b.fields,
            this: self.this || b.this,
            this_field: self.this_field || b.this_field,
            outer: self.outer || b.outer,
            caught: self.caught || b.caught,
            other: self.other || b.other,
            falsy: self.falsy | b.falsy,
            error: self.error && b.error,
        }
    }

    /// An object this function did not allocate: writing it is visible outside.
    fn foreign(self) -> bool {
        self.params != 0 || self.fields != 0 || self.this || self.this_field || self.outer || self.caught || self.other
    }

    /// What a field read of it gives.
    fn field(self) -> Value {
        Value {
            fields: self.params | self.fields,
            this_field: self.this || self.this_field,
            outer: self.outer,
            other: self.fresh || self.other || self.caught,
            ..Value::default()
        }
    }

    fn origin(self) -> Origin {
        let only = |v: Value| v == Value { falsy: v.falsy, error: v.error, ..Value::default() };
        let single = |bits: u8| bits.count_ones() == 1;
        match self {
            v if v.fresh && only(Value { fresh: false, ..v }) => Origin::Fresh,
            v if single(v.params) && only(Value { params: 0, ..v }) => Origin::Param(v.params.trailing_zeros() as u8),
            v if single(v.fields) && only(Value { fields: 0, ..v }) => Origin::ParamField(v.fields.trailing_zeros() as u8),
            v if v.outer && only(Value { outer: false, ..v }) => Origin::Outer,
            v if v.caught && only(Value { caught: false, ..v }) => Origin::Caught,
            v if v == Value::default() => Origin::Unknown,
            v if v.other && only(Value { other: false, ..v }) => Origin::Unknown,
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
    count: usize,
}

impl EffectsDomain {
    pub fn new(cx: &Cx) -> Self {
        let count = usize::from(cx.body.params).min(Summary::MAX_PARAMS);
        let mut facts = Collected { params: vec![ParamFact::default(); count], errors_only: true, ..Collected::default() };
        for (i, param) in facts.params.iter_mut().enumerate() {
            param.escapes.captured = cx.body.locals[i].captured;
        }
        EffectsDomain { facts, count }
    }

    fn params(&self, value: Value) -> impl Iterator<Item = usize> + '_ {
        (0..self.count).filter(move |i| value.params & (1 << i) != 0)
    }

    /// `value` is changed in place, by `kind`, through `key` when a field is written.
    fn mutate(&mut self, value: Value, kind: MutationKind, key: Option<&str>, span: Span) {
        let mutation = |path: Vec<String>| Mutation { kind, path, span: Some(span) };
        let direct = key.map(|k| vec![k.to_string()]).unwrap_or_default();
        for i in self.params(value).collect::<Vec<_>>() {
            raise(&mut self.facts.params[i].mutates, mutation(direct.clone()));
        }
        for i in (0..self.count).filter(|i| value.fields & (1 << i) != 0) {
            raise(&mut self.facts.params[i].mutates, mutation(vec!["*".to_string()]));
        }
        if value.this || value.this_field {
            raise(&mut self.facts.this.mutates, mutation(if value.this { direct } else { vec!["*".to_string()] }));
        }
        if value.foreign() {
            self.facts.effects = self.facts.effects.with(Effects::WRITES_ELEM);
        }
    }

    /// `value` is kept somewhere that outlives the call.
    fn store(&mut self, value: Value) {
        for i in self.params(value).collect::<Vec<_>>() {
            self.facts.params[i].escapes.stored = true;
        }
        if value.this {
            self.facts.this.escapes.stored = true;
        }
    }

    fn outer(&mut self, cx: &Cx, slot: &Slot, write: bool, from: Option<Value>, extra: Extra) {
        if self.facts.outer.len() >= Summary::MAX_OUTER && !self.facts.outer.contains_key(slot) {
            return;
        }
        let from_param = from.and_then(|v| self.params(v).next()).map(|i| i as u8);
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

    /// The function's summary: the facts collected, plus `legacy`, the bits the call graph computed.
    pub fn summary(self, cx: &Cx, legacy: Effects, truncated: bool) -> Summary {
        let facts = self.facts;
        let returned = facts.returned.unwrap_or_default();
        let origin = if facts.returned.is_some() { returned.origin() } else { Origin::Unknown };
        let mut effects = facts.effects;
        if origin == Origin::Fresh {
            effects = effects.with(Effects::OWNED_RETURN);
        }
        if matches!(origin, Origin::Param(_)) {
            effects = effects.with(Effects::RETURNS_ARG);
        }
        let throws = match facts.throws {
            None => Throws::Never,
            Some((sync, rejects)) => Throws::May { sync, rejects, errors_only: facts.errors_only },
        };
        if throws.may() && cx.function.is_async {
            effects = effects.with(Effects::REJECTS);
        }
        let promise = match (cx.function.is_async, throws) {
            (false, _) => PromiseFact::NotAPromise,
            (true, Throws::Never) => PromiseFact::Settles,
            (true, _) => PromiseFact::MayReject,
        };
        Summary {
            effects: effects.without(Effects::LEGACY).with(legacy),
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

    fn row_call(&mut self, cx: &Cx, at: u32, op: &Op, row: &Row, state: &mut State<Self>) {
        let Op::Call { to, this, args, .. } = op else { return };
        let span = cx.body.spans[at as usize];
        self.facts.effects = self.facts.effects.with(row.effects.only(Effects::TRANSITIVE.without(Effects::LEGACY)));
        if let Some(receiver) = this {
            let value = state.locals[*receiver as usize];
            if row.receiver != MutationKind::None {
                self.mutate(value, row.receiver, None, span);
            }
            if row.handles_promise {
                self.handles(value);
            }
        }
        if let Some(arg) = row.writes_arg.and_then(|i| args.get(usize::from(i))) {
            self.mutate(state.locals[arg.value as usize], MutationKind::Writes, None, span);
        }
        for (i, arg) in args.iter().enumerate().take(8) {
            let value = state.locals[arg.value as usize];
            let invoked = Invoked { now: row.now & (1 << i) != 0, later: row.later & (1 << i) != 0, result_dropped: false };
            self.invoke(value, invoked);
            if invoked.later {
                self.store(value);
            }
        }
        let result = match row.returns {
            Returns::Fresh => Value::FRESH,
            Returns::Receiver => this.map_or(Value::OTHER, |t| state.locals[t as usize]),
            Returns::Arg(i) => args.get(usize::from(i)).map_or(Value::OTHER, |a| state.locals[a.value as usize]),
            Returns::Other => Value::OTHER,
        };
        state.locals[*to as usize] = Value { error: row.tag == TyTag::Error, ..result };
    }

    fn invoke(&mut self, value: Value, invoked: Invoked) {
        if !invoked.now && !invoked.later {
            return;
        }
        for i in self.params(value).collect::<Vec<_>>() {
            let fact = &mut self.facts.params[i].invoked;
            fact.now |= invoked.now;
            fact.later |= invoked.later;
            fact.result_dropped |= invoked.result_dropped;
        }
    }

    fn handles(&mut self, value: Value) {
        if value.params != 0 {
            self.facts.effects = self.facts.effects.with(Effects::HANDLES_PROMISE);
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
            l if l < params && (l as usize) < self.count => Value { params: 1 << l, ..Value::default() },
            l if l < params => Value::OTHER,
            l if l == params => Value { this: true, ..Value::default() },
            _ => Value { falsy: UNDEFINED, ..Value::OTHER },
        }
    }

    fn silent(&self) -> Value {
        Value::OTHER
    }

    fn join(&self, a: &Value, b: &Value) -> Value {
        a.join(*b)
    }

    fn join_extra(&self, into: &mut Extra, other: &Extra) {
        into.awaited |= other.awaited;
    }

    fn transfer(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut State<Self>) {
        let span = cx.body.spans[at as usize];
        let value = |l: Local| state.locals[l as usize];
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
            Op::Copy { from, .. } | Op::Assert { from, .. } => value(*from),
            Op::Load { base, key, .. } => {
                if let Key::Dynamic(k) = key {
                    for i in self.params(value(*k)).collect::<Vec<_>>() {
                        self.facts.params[i].tested.key = true;
                    }
                }
                value(*base).field()
            }
            Op::Iterate { of, .. } => value(*of).field(),
            Op::Store { base, key, from } => {
                let (base, from) = (value(*base), value(*from));
                self.mutate(base, MutationKind::Writes, self.key(cx, key), span);
                if base.foreign() {
                    self.store(from);
                }
                return;
            }
            Op::Delete { base, key, .. } => {
                self.mutate(value(*base), MutationKind::Writes, self.key(cx, key), span);
                Value::OTHER
            }
            Op::Spread { to, from: _, shallow: _ } => {
                self.mutate(value(*to), MutationKind::Writes, None, span);
                return;
            }
            Op::LoadOuter { slot, .. } => {
                self.outer(cx, slot, false, None, state.extra);
                Value { outer: true, ..Value::default() }
            }
            Op::StoreOuter { slot, from } => {
                let from = value(*from);
                let bit = if matches!(slot, Slot::Global(_)) { Effects::WRITES_GLOBAL } else { Effects::WRITES_SLOT };
                self.facts.effects = self.facts.effects.with(bit);
                self.store(from);
                self.outer(cx, slot, true, Some(from), state.extra);
                return;
            }
            Op::Await { of, .. } => {
                self.facts.effects = self.facts.effects.with(Effects::EPOCH_AWAIT);
                self.handles(value(*of));
                state.extra.awaited = true;
                Value::OTHER
            }
            Op::Yield { .. } => {
                self.facts.effects = self.facts.effects.with(Effects::EPOCH_AWAIT);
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
            Target::Function { summary, .. } => *summary,
            Target::Unknown => return,
        };
        let Op::Call { to, this, args, callee, .. } = op else { return };
        let span = cx.body.spans[at as usize];
        self.facts.effects = self.facts.effects.with(summary.effects.only(Effects::TRANSITIVE.without(Effects::LEGACY)));
        let dropped = cx.reads[*to as usize] == 0;
        // Arguments after a spread are at unknown positions.
        let positional = args.iter().take_while(|a| !a.spread);
        for (i, arg) in positional.enumerate() {
            let Some(fact) = summary.params.get(i) else { break };
            let value = state.locals[arg.value as usize];
            if fact.mutates.kind != MutationKind::None {
                self.mutate(value, fact.mutates.kind, fact.mutates.path.first().map(String::as_str), span);
            }
            if fact.escapes.stored || fact.escapes.captured {
                self.store(value);
            }
            self.invoke(value, Invoked { result_dropped: dropped && fact.invoked.result_dropped, ..fact.invoked });
        }
        if let Some(receiver) = this {
            let value = state.locals[*receiver as usize];
            if summary.this.mutates.kind != MutationKind::None {
                self.mutate(value, summary.this.mutates.kind, None, span);
            }
        }
        if let CalleeRef::Value(callee) = callee {
            self.invoke(state.locals[*callee as usize], Invoked { now: true, later: false, result_dropped: dropped });
        }
        for fact in &summary.outer {
            if fact.file == cx.file {
                self.outer(cx, &fact.slot, fact.access != Access::Read, None, state.extra);
            }
        }
        let arg = |i: u8| args.get(usize::from(i)).filter(|a| !a.spread).map_or(Value::OTHER, |a| state.locals[a.value as usize]);
        let result = match summary.ret.origin {
            Origin::Fresh => Value::FRESH,
            Origin::Param(i) => arg(i),
            Origin::ParamField(i) => arg(i).field(),
            Origin::Outer => Value { outer: true, ..Value::default() },
            Origin::Caught => Value { caught: true, ..Value::default() },
            Origin::Unknown | Origin::Const | Origin::Mixed => Value::OTHER,
        };
        state.locals[*to as usize] = Value { error: summary.ret.tag == TyTag::Error, ..result };
    }

    fn escape(&self, _cx: &Cx, _state: &mut State<Self>, _value: Local) {}

    fn narrow(&self, _cx: &Cx, _on: Local, _test: &Test, _holds: bool, _state: &mut State<Self>) {}

    fn exit(&mut self, cx: &Cx, exit: Exit, state: &State<Self>) {
        match exit {
            Exit::Return { value, block } => {
                let span = cx.body.blocks[block as usize].span;
                let returned = value.map_or(Value { falsy: UNDEFINED, ..Value::default() }, |v| state.locals[v as usize]);
                let tag = value.map_or(TyTag::Undefined, |v| cx.body.locals[v as usize].tag);
                self.facts.return_tag = match self.facts.return_tag {
                    None => Some(tag),
                    Some(t) if t == tag => Some(t),
                    Some(_) => Some(TyTag::Unknown),
                };
                for i in self.params(returned).collect::<Vec<_>>() {
                    self.facts.params[i].escapes.returned = true;
                }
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
                self.facts.returned = Some(self.facts.returned.map_or(returned, |r| r.join(returned)));
            }
            Exit::Throw { value, at, .. } => {
                // Only a throw something proves: a `throw`, or a callee whose summary or row throws.
                let proved = match at {
                    None => true,
                    Some(at) => {
                        matches!(cx.body.ops[at as usize], Op::Call { .. }) && !matches!(super::interp::resolve(cx, at), Target::Unknown)
                    }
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
}
