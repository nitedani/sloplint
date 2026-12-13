//! Engine 1, values: per local, which `null`, `undefined` and falsy values reach it and from where,
//! whether the function's own test or an element read can leave it absent, where the object was
//! allocated (here, a parameter, a module-level literal, a thrown value), its number interval and
//! its text grammar. Each finding comes with the path that proves it: the op or test that produced
//! the fault's value, and the op where the fault happens.

mod alias;
mod shape;

use super::interp::{self, Cx, Domain, State, Target};
use super::numeric::{self, Arith, NONE, Num};
use super::presence::{Presence, Producer};
use super::representation::{self, Parser};
use super::text::{self, Host, SplitRead, Text};
use crate::finding::{Span, TraceStep};
use crate::model::{
    AllocKind, BinOp, BlockId, Callee, CalleeRef, Claim, Cmp, Const, DeclKind, Effects, FileFacts, FileKind, FlowFinding, FlowKind,
    FunctionId, Init, Key, Local, Op, OracleType, Origin, Program, Slot, Summary, Term, Test, Trace, TyTag, UnOp,
};
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// A witness that is a branch's test rather than an op: the block's index with this bit set.
const ON_BLOCK: u32 = 1 << 31;
const ON_PARAM: u32 = 1 << 30;

// Bits of `AbsVal::bits`.
/// The domain computed it; a local still holding `silent()` is the result of a call the
/// interpreter did not resolve, and is computed from the platform's semantics when read.
const RESOLVED: u16 = 1;
/// Allocated here, or a new object from a callee or the platform.
const FRESH: u16 = 1 << 1;
/// A parameter, or an object reached through one.
const PARAM: u16 = 1 << 2;
/// Module-level, captured or global state.
const OUTER: u16 = 1 << 3;
/// Any other origin: a callee's result nothing proved.
const OTHER: u16 = 1 << 4;
/// A collection that may have no elements: `filter`, `Object.keys`, `[]` before any `push`.
const MAYBE_EMPTY: u16 = 1 << 5;
/// An object some store gave a computed key: a dictionary.
const DICT: u16 = 1 << 6;
/// Holds a `Map`, a `Set` or a `bigint`, which `JSON.stringify` loses or throws on.
const HOLDS_LOSSY: u16 = 1 << 7;
const TO_JSON: u16 = 1 << 8;
/// A `Map` built from entries it was given (`new Map(pairs)`): which keys it holds is not known here.
const FILLED: u16 = 1 << 9;
const EXTERNAL_KEY: u16 = 1 << 10;
const SPARSE: u16 = 1 << 11;
const STORED_UNDEFINED: u16 = 1 << 12;
const TUPLE: u16 = 1 << 13;
const NORMAL_PROTOTYPE: u16 = 1 << 14;

/// A text-only walker yields Text nodes, whose nodeValue is a string.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Dom {
    Unknown,
    TextWalker,
    TextNode,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Parameter {
    None,
    One(Local),
    Several,
}

impl Parameter {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, p) | (p, Self::None) => p,
            (a, b) if a == b => a,
            _ => Self::Several,
        }
    }
}

/// What the domain knows about one value. Every witness is an op index, or a block with `ON_BLOCK`,
/// or `NONE`; a join keeps a witness either side has, so each one is a path that exists.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AbsVal {
    pub tag: TyTag,
    pub presence: Presence,
    pub bits: u16,
    pub host: Host,
    dom: Dom,
    closure: Option<usize>,
    /// Purposeful falsy values: an explicit `null`, `undefined`, `''`, `0` or `false`, or a callee's
    /// explicit `return` of one.
    pub null: u32,
    pub undef: u32,
    pub empty: u32,
    pub zero: u32,
    pub r#false: u32,
    /// The function's own nullish test, or a `?.`, found it absent on this path.
    pub tested: u32,
    /// An element or entry read that can be missing: `xs[0]` of a list that may be empty, `m.get(k)`.
    pub absent: u32,
    /// `let x;`: nothing has assigned it on this path.
    pub unassigned: u32,
    /// A thrown value: the `catch` that received it.
    pub caught: u32,
    /// An object a module-level literal allocated: the op that read the binding.
    pub module: u32,
    /// `JSON.parse` or a response's `json()`: any JSON value, `null` included.
    pub json: u32,
    /// After `typeof x === 'object'` on a JSON value: the test, which does not rule out `null`.
    pub object_test: u32,
    /// An object literal with a field written as a witnessed `undefined`: the store.
    pub undef_field: u32,
    /// An object literal that spread a parameter's or outer state's fields first: the spread.
    pub kept: u32,
    /// Where it holds a `Map`, `Set` or `bigint`: the store.
    pub lossy_at: u32,
    /// `xs.length - len_off` when `len_of` is the local `xs`.
    pub len_of: u32,
    pub len_off: i32,
    /// A fresh array with at least this many elements; `NONE` when not tracked.
    pub elems: u32,
    /// The object whose keys this key, or array of keys, comes from.
    pub key_of: u32,
    /// An exact parameter identity survives copies and joins at any arity.
    params: Parameter,
    pub num: Num,
    pub text: Text,
}

impl AbsVal {
    const UNKNOWN: AbsVal = AbsVal {
        tag: TyTag::Unknown,
        presence: Presence::UNKNOWN,
        bits: OTHER,
        host: Host::None,
        dom: Dom::Unknown,
        closure: None,
        null: NONE,
        undef: NONE,
        empty: NONE,
        zero: NONE,
        r#false: NONE,
        tested: NONE,
        absent: NONE,
        unassigned: NONE,
        caught: NONE,
        module: NONE,
        json: NONE,
        object_test: NONE,
        undef_field: NONE,
        kept: NONE,
        lossy_at: NONE,
        len_of: NONE,
        len_off: 0,
        elems: NONE,
        key_of: NONE,
        params: Parameter::None,
        num: Num::UNKNOWN,
        text: Text::NOTHING,
    };

    /// A value the domain computed, of origin `bits`.
    fn new(tag: TyTag, bits: u16) -> AbsVal {
        AbsVal { tag, presence: Presence::from_tag(tag), bits: bits | RESOLVED, ..AbsVal::UNKNOWN }
    }

    fn join(&self, b: &AbsVal) -> AbsVal {
        let same = |x: u32, y: u32| if x == y { x } else { NONE };
        AbsVal {
            tag: if self.tag == b.tag { self.tag } else { TyTag::Unknown },
            presence: self.presence.join(b.presence),
            bits: self.bits | b.bits,
            closure: self.closure.filter(|id| Some(*id) == b.closure),
            host: if self.host == b.host { self.host } else { Host::None },
            dom: if self.dom == b.dom { self.dom } else { Dom::Unknown },
            null: self.null.min(b.null),
            undef: self.undef.min(b.undef),
            empty: self.empty.min(b.empty),
            zero: self.zero.min(b.zero),
            r#false: self.r#false.min(b.r#false),
            tested: self.tested.min(b.tested),
            absent: self.absent.min(b.absent),
            unassigned: self.unassigned.min(b.unassigned),
            caught: self.caught.min(b.caught),
            module: self.module.min(b.module),
            json: self.json.min(b.json),
            object_test: self.object_test.min(b.object_test),
            undef_field: self.undef_field.min(b.undef_field),
            kept: self.kept.min(b.kept),
            lossy_at: self.lossy_at.min(b.lossy_at),
            len_of: if self.len_of == b.len_of && self.len_off == b.len_off { self.len_of } else { NONE },
            len_off: if self.len_of == b.len_of && self.len_off == b.len_off { self.len_off } else { 0 },
            elems: if self.elems == NONE || b.elems == NONE { NONE } else { self.elems.min(b.elems) },
            key_of: same(self.key_of, b.key_of),
            params: self.params.join(b.params),
            num: self.num.join(b.num),
            text: self.text.join(b.text),
        }
    }

    /// It holds `null` or `undefined` on no path this domain witnessed.
    fn clear_absent(&mut self) {
        self.presence.exclude(true, true);
        self.null = NONE;
        self.undef = NONE;
        self.tested = NONE;
        self.absent = NONE;
        self.unassigned = NONE;
        self.object_test = NONE;
        self.json = NONE;
    }

    fn clear_falsy(&mut self) {
        self.clear_absent();
        self.empty = NONE;
        self.zero = NONE;
        self.r#false = NONE;
        self.num.nan = NONE;
    }

    fn is_text(&self) -> bool {
        self.tag == TyTag::String || self.text.kinds != 0 || self.text.exact != NONE
    }

    fn is_list(&self) -> bool {
        self.tag == TyTag::Array || self.elems != NONE || self.bits & MAYBE_EMPTY != 0 || self.text.split != NONE
    }

    fn maybe_empty(&self) -> bool {
        self.bits & MAYBE_EMPTY != 0 || self.elems == 0
    }

    /// Syntax and producer identity survive a missing declaration, a union or a cast.
    fn typed(mut self, cx: &Cx, at: u32, producer: Producer) -> AbsVal {
        let span = cx.body.spans[at as usize];
        let Some(t) = oracle(cx, span) else { return self };
        if self.tag == TyTag::Unknown {
            self.tag = t.tag;
        }
        if let Some(required) = t.tuple {
            self.elems = required;
            self.bits |= TUPLE;
        }
        if t.tag == TyTag::Map && t.index_element_nullable {
            self.bits |= STORED_UNDEFINED;
        }
        self.presence = self.presence.join(Presence::typed(t, producer, at));
        self
    }
}

/// What the checker infers for `span`, when it says something: `any`, `unknown` and `never` claim nothing.
fn oracle<'c>(cx: &Cx<'c>, span: Span) -> Option<&'c OracleType> {
    cx.facts.oracle_types.get(&(span.start, span.end)).filter(|t| !(t.is_any || t.is_unknown || t.is_never))
}

/// A place a local's value was read from, so a test of the local narrows the place too.
#[derive(Clone, Debug, PartialEq)]
enum Place {
    Local(Local),
    Field(Local, Key),
}

impl Place {
    fn mentions(&self, local: Local) -> bool {
        match self {
            Place::Local(l) => *l == local,
            Place::Field(base, key) => *base == local || *key == Key::Dynamic(local),
        }
    }
}

/// A boolean implication names the operation that interned its test and the outcome that proves it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Guard {
    op: u32,
    when: bool,
    holds: bool,
    subject: Local,
}

/// Only live definitions and their guard dependencies travel across control-flow edges.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Extra {
    /// An assertion which always throws does not contribute to a later join.
    unreachable: bool,
    values: BTreeMap<Local, AbsVal>,
    guards: BTreeMap<Local, BTreeSet<Guard>>,
    impossible: BTreeSet<(Local, bool)>,
    checked: BTreeSet<(Local, Local)>,
    validation: BTreeMap<Local, representation::Validation>,
    /// `(local, place)`: the local holds what the place held when it was read.
    eq: Vec<(Local, Place)>,
    /// What reading a field through a local gives, after a test narrowed it.
    fields: Vec<(Local, Key, AbsVal)>,
    /// `map.has(key)` held, or `map.set(key, …)` ran.
    has: Vec<(Local, Local)>,
    /// `xs.length >= n`.
    min_len: Vec<(Local, u32)>,
    /// `i < xs.length`.
    below: Vec<(Local, Local)>,
    /// The last op this domain transferred: which branch a test belongs to.
    last: u32,
}

impl Extra {
    fn min_len(&self, list: Local) -> u32 {
        self.min_len.iter().find(|(l, _)| *l == list).map_or(0, |(_, n)| *n)
    }

    fn set_min_len(&mut self, list: Local, n: u32) {
        self.min_len.retain(|(l, _)| *l != list);
        if n > 0 {
            self.min_len.push((list, n));
        }
    }

    fn field(&self, base: Local, key: &Key) -> Option<AbsVal> {
        self.fields.iter().find(|(b, k, _)| *b == base && k == key).map(|(_, _, v)| *v)
    }

    fn set_field(&mut self, base: Local, key: Key, value: AbsVal) {
        self.fields.retain(|(b, k, _)| !(*b == base && *k == key));
        self.fields.push((base, key, value));
    }

    /// `local` gets a new value: every fact about its old one goes.
    fn forget(&mut self, local: Local) {
        self.impossible.retain(|(l, _)| *l != local);
        self.guards.remove(&local);
        self.guards.retain(|_, guards| {
            guards.retain(|g| g.subject != local);
            !guards.is_empty()
        });
        self.validation.remove(&local);
        self.checked.retain(|(m, k)| *m != local && *k != local);
        self.eq.retain(|(l, p)| *l != local && !p.mentions(local));
        self.fields.retain(|(b, k, _)| *b != local && *k != Key::Dynamic(local));
        self.has.retain(|(m, k)| *m != local && *k != local);
        self.min_len.retain(|(l, _)| *l != local);
        self.below.retain(|(i, l)| *i != local && *l != local);
    }

    /// A store through some object to `key`: any object may be the one written.
    fn forget_key(&mut self, key: &Key) {
        let dynamic = matches!(key, Key::Dynamic(_));
        self.fields.retain(|(_, k, _)| !dynamic && k != key);
        self.eq.retain(|(_, p)| !matches!(p, Place::Field(_, k) if dynamic || k == key));
    }

    /// Exact copies keep the same collection identity until either binding is replaced.
    fn aliases(&self, local: Local) -> BTreeSet<Local> {
        let mut aliases = BTreeSet::from([local]);
        let mut work = vec![local];
        while let Some(l) = work.pop() {
            for (to, place) in &self.eq {
                let Place::Local(from) = place else { continue };
                let next = if *from == l {
                    *to
                } else if *to == l {
                    *from
                } else {
                    continue;
                };
                if aliases.insert(next) {
                    work.push(next);
                }
            }
        }
        aliases
    }

    fn resize(&mut self, list: Local, value: AbsVal) {
        for alias in self.aliases(list) {
            self.invalidate_length(alias);
            self.fields.retain(|(base, key, _)| *base != alias || matches!(key, Key::Static(_)));
            self.values.insert(alias, value);
        }
    }

    fn invalidate_length(&mut self, list: Local) {
        self.min_len.retain(|(l, _)| *l != list);
        self.below.retain(|(_, l)| *l != list);
        for value in self.values.values_mut().filter(|v| v.len_of == list) {
            value.len_of = NONE;
        }
    }

    fn forget_fields(&mut self) {
        self.fields.clear();
        self.checked.clear();
        self.eq.retain(|(_, p)| matches!(p, Place::Local(_)));
    }
}

/// What a branch's test saw: recorded on every visit, so the last one, made with the final state,
/// is what stays.
#[derive(Clone, Copy, Debug)]
struct Seen {
    value: AbsVal,
    /// For `key in object`: the object.
    object: Option<AbsVal>,
}

/// What the domain needs to know about the file a function is in.
struct FileInfo {
    callers: super::presence::Callers,
    forwarded: BTreeSet<(FunctionId, Local)>,
    elements: BTreeSet<(u32, u32)>,
    /// Module-level `const` bindings initialized by an object or array literal, by name.
    literals: HashMap<String, TyTag>,
    /// Functions passed to `.catch(f)` or as `.then`'s second argument of a promise some unresolved
    /// call made: their first parameter is a thrown value.
    handlers: HashSet<usize>,
    /// Classes the file exports.
    exported_classes: HashSet<String>,
}

impl FileInfo {
    fn new(program: &Program, facts: &FileFacts) -> FileInfo {
        let text = program.snapshot.text(&facts.path).map(|t| &**t).unwrap_or("");
        let mut literals = HashMap::new();
        let mut exported_classes = HashSet::new();
        for decl in &facts.decls {
            if decl.kind == DeclKind::Class && !decl.exports.is_empty() {
                exported_classes.extend(decl.names.iter().cloned());
            }
            if decl.kind != DeclKind::Const || decl.init != Init::Inert || decl.function.is_some() || decl.names.len() != 1 {
                continue;
            }
            let source = text.get(decl.span.start as usize..decl.span.end as usize).unwrap_or("");
            // The initializer starts after the first `=` that is not part of `=>` in the annotation.
            let assign = source.match_indices('=').map(|(i, _)| i).find(|&i| source.as_bytes().get(i + 1) != Some(&b'>'));
            let tag = assign.map(|i| source[i + 1..].trim_start()).and_then(|init| match init.chars().next() {
                Some('{') => Some(TyTag::PlainObject),
                Some('[') => Some(TyTag::Array),
                _ => None,
            });
            if let Some(tag) = tag {
                literals.insert(decl.names[0].clone(), tag);
            }
        }
        FileInfo {
            callers: Default::default(),
            forwarded: BTreeSet::new(),
            elements: crate::front::oracle::dom::present(program, facts),
            literals,
            handlers: handlers(program, facts),
            exported_classes,
        }
    }
}

/// The functions of `facts` that receive a thrown value as their first parameter.
fn handlers(program: &Program, facts: &FileFacts) -> HashSet<usize> {
    let mut found = HashSet::new();
    let first =
        program.files.iter().position(|f| std::ptr::eq(f, facts)).map(|file| program.calls.functions.partition_point(|(f, _)| *f < file));
    let Some(first) = first else { return found };
    for (index, body) in facts.flows.iter().enumerate() {
        let Some(body) = body else { continue };
        let Some(cx) = Cx::new(program, &program.summaries, first + index) else { continue };
        for (at, op) in body.ops.iter().enumerate() {
            let Op::Call { this: Some(receiver), args, .. } = op else { continue };
            let handler = match named(&cx, at as u32) {
                Named::Method("catch", _) => args.first(),
                Named::Method("then", _) => args.get(1),
                _ => None,
            };
            let closure = handler.and_then(|a| cx.defs[a.value as usize]).map(|d| &body.ops[d as usize]);
            let Some(Op::Closure { function, .. }) = closure else { continue };
            // The promise must come from code nothing here knows: it may reject with anything.
            let producer = cx.defs[*receiver as usize];
            let foreign = producer
                .is_some_and(|p| matches!(body.ops[p as usize], Op::Call { .. }) && matches!(interp::resolve(&cx, p), Target::Unknown));
            if foreign {
                found.insert(*function);
            }
        }
    }
    found
}

/// `local` holds `x === undefined`, `x != null` or the like: `x`, the test it makes, and whether
/// the comparison is an equality.
fn absence_comparison(cx: &Cx, local: Local) -> Option<(Local, Test, bool)> {
    let Op::Binary { op, a, b, .. } = &cx.body.ops[cx.defs[local as usize]? as usize] else { return None };
    let (equal, strict) = match op {
        BinOp::StrictEq => (true, true),
        BinOp::StrictNotEq => (false, true),
        BinOp::Eq => (true, false),
        BinOp::NotEq => (false, false),
        _ => return None,
    };
    let absent = |l: Local| match cx.defs[l as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::Const { value: Const::Undefined, .. }) => Some(if strict { Test::Undefined } else { Test::Nullish }),
        Some(Op::Const { value: Const::Null, .. }) => Some(if strict { Test::Null } else { Test::Nullish }),
        _ => None,
    };
    match (absent(*a), absent(*b)) {
        (None, Some(test)) => Some((*a, test, equal)),
        (Some(test), None) => Some((*b, test, equal)),
        _ => None,
    }
}

/// `local` holds `Boolean(x)` or `!!x`: `x`, whose truthiness it is.
fn truthiness_of(cx: &Cx, local: Local) -> Option<Local> {
    let at = cx.defs[local as usize]?;
    match &cx.body.ops[at as usize] {
        Op::Call { args, .. } if args.len() == 1 && !args[0].spread && named(cx, at) == Named::Global("Boolean") => Some(args[0].value),
        Op::Unary { op: UnOp::Not, a, .. } => match cx.defs[*a as usize].map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Unary { op: UnOp::Not, a: inner, .. }) => Some(*inner),
            _ => None,
        },
        _ => None,
    }
}

/// A short circuit resolves to one of two definitions of the same temporary.
fn implications(cx: &Cx, x: &Extra, local: Local) -> BTreeSet<Guard> {
    if let Some(guards) = x.guards.get(&local) {
        return guards.clone();
    }
    let Some(op) = cx.defs[local as usize] else { return BTreeSet::new() };
    let subject = match &cx.body.ops[op as usize] {
        Op::Load { to, .. } => Some(*to),
        Op::Binary { .. } => absence_comparison(cx, local).map(|(l, _, _)| l),
        Op::Call { args, .. } => match named(cx, op) {
            Named::Method("startsWith", receiver) => Some(receiver),
            _ => args.first().filter(|a| !a.spread).map(|a| a.value),
        },
        _ => None,
    };
    subject.into_iter().flat_map(|subject| [true, false].map(|when| Guard { op, when, holds: when, subject })).collect()
}

fn original(cx: &Cx, mut local: Local) -> Local {
    let mut seen = BTreeSet::new();
    while seen.insert(local)
        && let Some(i) = cx.defs[local as usize]
    {
        match cx.body.ops[i as usize] {
            Op::Assert { from, .. } | Op::Copy { from, .. } => local = from,
            _ => break,
        }
    }
    local
}

/// How a call names what it calls, for the platform's semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Named<'c> {
    /// `receiver.name(…)`.
    Method(&'c str, Local),
    /// `Owner.name(…)` on a global namespace: `JSON.parse`, `Object.keys`, `process.kill`.
    Namespace(&'c str, &'c str),
    /// An undeclared function or class: `decodeURIComponent(…)`, `new URL(…)`.
    Global(&'c str),
    None,
}

fn named<'c>(cx: &Cx<'c>, at: u32) -> Named<'c> {
    let Op::Call { callee, this, .. } = &cx.body.ops[at as usize] else { return Named::None };
    let global_of = |local: Local| match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::LoadOuter { slot: Slot::Global(name), .. }) => Some(cx.atom(*name)),
        _ => None,
    };
    let method = |name: &'c str| match this {
        Some(receiver) => match global_of(*receiver) {
            Some(owner) => Named::Namespace(owner, name),
            None => Named::Method(name, *receiver),
        },
        None => Named::None,
    };
    match callee {
        CalleeRef::Site(site) => {
            let call = &cx.function.calls[*site as usize];
            match this {
                Some(_) => method(call.name.as_str()),
                None if call.callee == Callee::Unknown => Named::Global(call.name.as_str()),
                None => Named::None,
            }
        }
        CalleeRef::Member { key } => method(cx.atom(*key)),
        CalleeRef::Global(name) => Named::Global(cx.atom(*name)),
        CalleeRef::Value(value) => global_of(*value).map_or(Named::None, Named::Global),
    }
}

fn text_filter(cx: &Cx, at: u32) -> bool {
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return false };
    let Some(mask) = args.get(1).filter(|a| !a.spread && !args[0].spread) else { return false };
    let Some(read) = cx.defs[original(cx, mask.value) as usize] else { return false };
    let Op::Load { base, key: Key::Static(name), .. } = cx.body.ops[read as usize] else { return false };
    cx.atom(name) == "SHOW_TEXT"
        && cx.defs[base as usize]
            .is_some_and(|d| matches!(cx.body.ops[d as usize],Op::LoadOuter {slot:Slot::Global(s),..} if cx.atom(s)=="NodeFilter"))
}

fn own_check(cx: &Cx, at: u32) -> bool {
    match named(cx, at) {
        Named::Namespace("Object", "hasOwn") => true,
        Named::Method("call", f) => cx.defs[f as usize]
            .is_some_and(|i| matches!(cx.body.ops[i as usize],Op::Load {key:Key::Static(k),..} if cx.atom(k)=="hasOwnProperty")),
        _ => false,
    }
}

fn target<'p>(cx: &Cx<'p>, at: u32) -> Target<'p> {
    let resolved = interp::resolve(cx, at);
    if !matches!(resolved, Target::Unknown) {
        return resolved;
    }
    let span = cx.body.spans[at as usize];
    let Some(declaration) = cx.facts.oracle_types.get(&(span.start, span.end)).and_then(|t| t.callee) else { return resolved };
    let Some(id) = crate::front::oracle::implementation(cx.program, declaration) else { return resolved };
    let summary = &cx.summaries[id];
    if summary.trust == crate::model::Trust::Exact { Target::Function { id, summary } } else { resolved }
}

fn missing_argument(callers: &super::presence::Callers, cx: &Cx, at: u32) -> Option<TraceStep> {
    let span = cx.body.spans[at as usize];
    if let Some((file, span)) = cx.facts.oracle_types.get(&(span.start, span.end)).and_then(|t| t.initial_state) {
        return Some(TraceStep {
            path: cx.program.files[file].path.clone(),
            span,
            note: "the reducer initializes this field to null".into(),
        });
    }
    let Target::Function { id, .. } = target(cx, at) else { return None };
    callers.missing_field(cx, at, id)
}

fn predicate(cx: &Cx, at: u32) -> bool {
    if let Target::Function { id, .. } = target(cx, at)
        && id < cx.program.calls.functions.len()
    {
        let f = cx.program.function(id);
        if let (Some(ret), Some(parameter)) = (&f.returns, f.params.first().and_then(|p| p.name.as_deref())) {
            return ret.strip_prefix(parameter).is_some_and(|r| r.starts_with("is"));
        }
    }
    false
}

/// A mutation of a parameter's own object, for `aliased-input-mutation`.
#[derive(Clone, Debug)]
pub struct ParamMutation {
    pub function: FunctionId,
    pub param: usize,
    pub span: Span,
    pub what: String,
    /// The field written or deleted; a caller that reads it afterwards sees the change.
    pub key: Option<String>,
}

/// How an op changes an object in place, as the finding words it.
#[derive(Clone, Copy)]
enum Change<'k> {
    /// Adds elements or entries: how an accumulator is filled.
    Append(&'static str),
    /// Reorders, empties or merges into the whole object.
    Whole(&'static str),
    /// Writes or deletes one field.
    Field(&'static str, &'k Key),
}

/// The value domain over one function, and what it reports there.
struct ValueDomain<'p> {
    info: &'p FileInfo,
    computed: HashSet<u32>,
    live: Vec<BTreeSet<Local>>,
    initial: Vec<AbsVal>,
    text: &'p str,
    /// Per op, its block.
    op_block: Vec<BlockId>,
    /// Per block, the blocks with an edge into it.
    preds: Vec<Vec<BlockId>>,
    /// Per local, the blocks that branch on it.
    branches_on: HashMap<Local, Vec<BlockId>>,
    /// Blocks only an optional chain's nullish test enters: the chain's short circuit.
    short: HashSet<BlockId>,
    /// Locals some `message`, `stack` or `cause` is read from by name.
    error_copied: HashSet<Local>,
    /// Arrays a destructuring with a rest reads from.
    rested: HashSet<Local>,
    seen: RefCell<BTreeMap<BlockId, Seen>>,
    found: BTreeMap<(FlowKind, u32), FlowFinding>,
    mutations: Vec<ParamMutation>,
    /// The parameter mutations to report: the function is exported or a public method.
    public: bool,
}

impl<'p> ValueDomain<'p> {
    fn new(program: &'p Program, info: &'p FileInfo, cx: &Cx<'p>) -> Self {
        let body = cx.body;
        let mut op_block = vec![0; body.ops.len()];
        let mut preds = vec![Vec::new(); body.blocks.len()];
        let mut branches_on: HashMap<Local, Vec<BlockId>> = HashMap::new();
        for (b, block) in body.blocks.iter().enumerate() {
            for at in block.ops.clone() {
                op_block[at as usize] = b as BlockId;
            }
            for next in body.successors(b as BlockId) {
                preds[next as usize].push(b as BlockId);
            }
            if let Term::Branch { on, .. } = block.term {
                branches_on.entry(on).or_default().push(b as BlockId);
            }
        }
        let short = (0..body.blocks.len())
            .filter(|&b| {
                !preds[b].is_empty()
                    && preds[b].iter().all(|&p| {
                        matches!(body.blocks[p as usize].term, Term::Branch { test: Test::Nullish, then, otherwise, .. } if then == b as BlockId && otherwise != b as BlockId)
                    })
            })
            .map(|b| b as BlockId)
            .collect();
        let mut error_copied = HashSet::new();
        let mut rested = HashSet::new();
        for op in &body.ops {
            match op {
                Op::Load { base, key: Key::Static(atom), .. } if matches!(cx.atom(*atom), "message" | "stack" | "cause") => {
                    error_copied.insert(*base);
                }
                Op::Spread { from, shallow: false, to } if body.locals[*to as usize].name.is_none() => {
                    rested.insert(*from);
                }
                _ => {}
            }
        }
        let function = cx.function;
        let text = program.snapshot.text(&cx.facts.path).map(|t| &**t).unwrap_or("");
        // `private run()`, `protected run()`: the modifier sits on the method's line before it.
        let line_start = text.get(..function.span.start as usize).and_then(|t| t.rfind('\n')).map_or(0, |i| i + 1);
        let modifiers = text.get(line_start..function.span.start as usize).unwrap_or("");
        let hidden = ["private ", "protected "]
            .iter()
            .any(|m| modifiers.contains(m) || text.get(function.span.start as usize..).is_some_and(|t| t.starts_with(m)));
        // A function that returns nothing and changes its argument exists to change it.
        let returns = body.blocks.iter().any(|b| matches!(b.term, Term::Return(Some(_))));
        let public = returns
            && !hidden
            && (!function.exported_as.is_empty()
                || function.class.as_ref().is_some_and(|c| {
                    info.exported_classes.contains(c)
                        && function.name.as_deref().is_some_and(|n| !n.starts_with('#') && !n.starts_with('_') && n != "constructor")
                }));
        let index = cx.program.calls.functions[cx.id].1;
        ValueDomain {
            info,
            computed: body
                .ops
                .iter()
                .enumerate()
                .filter_map(|(i, op)| {
                    let Op::Call { callee: CalleeRef::Value(method), this: Some(_), .. } = op else { return None };
                    let d = cx.defs[*method as usize]?;
                    (body.spans[d as usize] == body.spans[i]).then_some(d)
                })
                .collect(),
            live: live_in(cx, &preds),
            initial: (0..=body.this())
                .map(|local| initial(cx, local, info.handlers.contains(&index), info.forwarded.contains(&(cx.id, local))))
                .collect(),
            text,
            op_block,
            preds,
            branches_on,
            short,
            error_copied,
            rested,
            seen: RefCell::new(BTreeMap::new()),
            found: BTreeMap::new(),
            mutations: Vec::new(),
            public,
        }
    }

    // Reading values.

    /// The value of `local`, computing the result of a call the interpreter could not resolve from
    /// the platform's semantics, through the domain's own tags.
    fn value(&self, cx: &Cx, state: &State<Self>, local: Local) -> AbsVal {
        if let Some(v) = self.known(state, local) {
            return v;
        }
        let call = |l: Local| cx.defs[l as usize].filter(|&i| matches!(cx.body.ops[i as usize], Op::Call { .. }));
        let Some(at) = call(local) else { return AbsVal::UNKNOWN };
        // An unresolved call has no transfer hook. Evaluate its dependencies in postorder.
        let mut pending = vec![];
        let mut seen = HashSet::new();
        let mut scratch = None;
        let mut current = at;
        loop {
            let ready = scratch.as_ref().unwrap_or(state);
            let dependency = cx.body.ops[current as usize]
                .uses()
                .into_iter()
                .find_map(|l| self.known(ready, l).is_none().then(|| call(l)).flatten().filter(|i| seen.insert(*i)));
            if let Some(dependency) = dependency {
                pending.push(current);
                current = dependency;
                continue;
            }
            let v = self.call_value(cx, ready, current);
            let Some(parent) = pending.pop() else { return v };
            if let Some(to) = cx.body.ops[current as usize].defines() {
                scratch.get_or_insert_with(|| state.clone()).extra.values.insert(to, v);
            }
            current = parent;
        }
    }

    fn known(&self, state: &State<Self>, local: Local) -> Option<AbsVal> {
        state.extra.values.get(&local).copied().or_else(|| self.initial.get(local as usize).copied())
    }

    fn prepare(&self, cx: &Cx, at: u32, state: &mut State<Self>) {
        let block = self.op_block[at as usize] as usize;
        if cx.body.blocks[block].ops.start != at {
            return;
        }
        let live = &self.live[block];
        let x = &mut state.extra;
        x.values.retain(|l, _| live.contains(l));
        x.impossible.retain(|(l, _)| live.contains(l));
        x.guards.retain(|l, _| live.contains(l));
        let tested: BTreeSet<_> = x.guards.values().flatten().map(|g| g.subject).collect();
        x.eq.retain(|(l, _)| live.contains(l) || tested.contains(l));
        x.fields.retain(|(l, _, _)| live.contains(l));
        x.min_len.retain(|(l, _)| live.contains(l));
        x.below.retain(|(i, l)| live.contains(i) && live.contains(l));
        x.has.retain(|(l, _)| live.contains(l));
        x.checked.retain(|(l, _)| live.contains(l));
        x.validation.retain(|l, _| live.contains(l));
    }

    fn snippet(&self, span: Span) -> String {
        let text = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let line = text.lines().next().unwrap_or("").trim();
        if line.chars().count() > 48 { format!("{}…", line.chars().take(47).collect::<String>()) } else { line.to_string() }
    }

    fn witness_span(cx: &Cx, witness: u32) -> Span {
        if witness & ON_BLOCK != 0 {
            cx.body.blocks[(witness & !ON_BLOCK) as usize].span
        } else if witness & ON_PARAM != 0 {
            cx.body.locals[(witness & !ON_PARAM) as usize].span
        } else {
            cx.body.spans[witness as usize]
        }
    }

    fn add(&mut self, cx: &Cx, kind: FlowKind, span: Span, mut message: String, steps: &[(u32, &str)], input: Option<String>) {
        if let Some(input) = &input {
            message.push_str(&format!(" (breaks on `{input}`)"));
        }
        let path = &cx.facts.path;
        let trace: Vec<TraceStep> = steps
            .iter()
            .filter(|(w, _)| *w != NONE)
            .map(|(w, note)| TraceStep { path: path.clone(), span: Self::witness_span(cx, *w), note: (*note).to_string() })
            .collect();
        self.found.entry((kind, span.start)).or_insert(FlowFinding {
            kind,
            function: cx.id,
            span,
            message,
            trace: Trace::new(trace, input),
        });
    }

    // The branch a test belongs to.

    /// The block whose terminator is the branch on `on` by `test` that the interpreter is narrowing.
    fn branch(&self, cx: &Cx, on: Local, test: &Test, state: &State<Self>) -> Option<BlockId> {
        let candidates: Vec<BlockId> = self
            .branches_on
            .get(&on)?
            .iter()
            .copied()
            .filter(|b| matches!(&cx.body.blocks[*b as usize].term, Term::Branch { test: t, .. } if t == test))
            .collect();
        if candidates.len() == 1 {
            return Some(candidates[0]);
        }
        let last = state.extra.last;
        if last == NONE {
            return None;
        }
        let block = self.op_block[last as usize];
        if candidates.contains(&block) {
            return Some(block);
        }
        let mut entered =
            candidates.iter().filter(|c| cx.body.blocks[**c as usize].ops.is_empty() && self.preds[**c as usize].contains(&block));
        match (entered.next(), entered.next()) {
            (Some(b), None) => Some(*b),
            _ => None,
        }
    }

    // Calls.

    fn call_value(&self, cx: &Cx, state: &State<Self>, at: u32) -> AbsVal {
        let mut v = self.syntax_call_value(cx, state, at);
        let before = v.presence;
        v = v.typed(cx, at, Producer::Return);
        let span = cx.body.spans[at as usize];
        if oracle(cx, span).is_some_and(|ty| ty.bundled) {
            if self.info.elements.contains(&(span.start, span.end)) {
                v.clear_absent();
            }
            match named(cx, at) {
                Named::Namespace("document", "createTreeWalker") if text_filter(cx, at) => v.dom = Dom::TextWalker,
                Named::Method("nextNode" | "previousNode", receiver)
                    if self.known(state, receiver).is_some_and(|r| r.dom == Dom::TextWalker) =>
                {
                    v.dom = Dom::TextNode;
                }
                _ => {}
            }
        }
        // A selected overload can exclude a conditional fallback from the shared body.
        // An unconditional null or a concrete missing argument remains independent evidence.
        if let Some(t) = oracle(cx, span)
            && !t.nullable()
            && t.callee.is_some()
            && t.callee != t.declaration
            && t.callee_candidates.len() > 1
            && !matches!(v.tag, TyTag::Null | TyTag::Undefined)
            && missing_argument(&self.info.callers, cx, at).is_none()
        {
            v.clear_absent();
        }
        if cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|t| t.initial_state.is_some())
            && let Op::Call { args, .. } = &cx.body.ops[at as usize]
            && args.first().is_some_and(|arg| arg.value < cx.body.this())
        {
            v.null = at;
            v.presence = v.presence.join(Presence::from_tag(TyTag::Null).witness(Producer::Return, at));
        }
        if let Named::Method(name, receiver) = named(cx, at) {
            let r = self.known(state, receiver).unwrap_or(AbsVal::UNKNOWN);
            if name == "address" && v.presence.may_be_null() && super::presence::listening(cx, at, receiver).is_some() {
                v.presence.exclude(true, false);
            }
            if r.tag == TyTag::Map && name == "get" {
                let Op::Call { args, .. } = &cx.body.ops[at as usize] else { unreachable!() };
                let entry =
                    args.first().and_then(|k| state.extra.has.iter().find(|(m, key)| *m == receiver && same_key(cx, *key, k.value)));
                if let Some(&(_, key)) = entry {
                    if let Some(item) = state.extra.field(receiver, &Key::Dynamic(key)) {
                        v = item;
                    } else if r.bits & STORED_UNDEFINED == 0 {
                        v.presence.exclude(false, true);
                    }
                }
                if v.presence.may_be_undefined() {
                    v.absent = at;
                }
            }
            if matches!(name, "find" | "findLast" | "at" | "pop" | "shift") && r.is_list() {
                if v.absent == NONE && state.extra.min_len(receiver) > 0 && !matches!(name, "find" | "findLast") {
                    v.presence = before;
                } else if v.presence.may_be_undefined() {
                    v.absent = at;
                }
            }
        }
        if let Target::Function { id, summary } = target(cx, at) {
            // Calling a generator (`function*` or `async function*`) immediately returns
            // a fresh Generator/AsyncGenerator object regardless of its body's returns.
            if id < cx.program.calls.functions.len() && cx.program.function(id).is_generator {
                v.tag = TyTag::OtherObject;
                v.presence = Presence::from_tag(TyTag::OtherObject);
                v.absent = NONE;
                return v;
            }
            // The body of an async function describes its fulfillment. The call itself
            // always produces an object, even for an explicit `return null`.
            if id < cx.program.calls.functions.len() && cx.program.function(id).is_async {
                v.tag = TyTag::Promise;
                v.presence = Presence::from_tag(TyTag::Promise);
                v.absent = NONE;
                return v;
            }
            if matches!(summary.ret.origin, Origin::Param(_))
                || summary.ret.origin == Origin::Fresh && summary.ret.nullish == Default::default()
            {
                v.presence = before;
            }
            if id < cx.program.calls.functions.len() && summary.ret.origin == Origin::Fresh && summary.ret.tag == TyTag::PlainObject {
                v.bits |= NORMAL_PROTOTYPE;
            }
        }
        v
    }

    fn coercion_hook(&self, cx: &Cx, state: &State<Self>, object: Local, parser: Parser) -> Option<usize> {
        let object = match cx.defs[object as usize].map(|i| &cx.body.ops[i as usize]) {
            Some(Op::Assert { from, .. }) => *from,
            _ => object,
        };
        let hook = |name| {
            state.extra.fields.iter().find_map(|(base, key, value)| {
                if *base != object {
                    return None;
                }
                let matches = match key {
                    Key::Static(atom) => cx.atom(*atom) == name,
                    Key::Dynamic(local) if name == "Symbol.toPrimitive" => cx.defs[*local as usize].is_some_and(|at| {
                        let Op::Load { base, key: Key::Static(k), .. } = cx.body.ops[at as usize] else { return false };
                        cx.atom(k) == "toPrimitive"
                            && cx.defs[base as usize].is_some_and(
                                |i| matches!(cx.body.ops[i as usize],Op::LoadOuter {slot:Slot::Global(s),..} if cx.atom(s)=="Symbol"),
                            )
                    }),
                    _ => false,
                };
                matches.then_some(value.closure).flatten()
            })
        };
        hook("Symbol.toPrimitive")
            .or_else(|| if parser == Parser::Number { hook("valueOf").or_else(|| hook("toString")) } else { hook("toString") })
    }

    fn coerce(&self, cx: &Cx, state: &State<Self>, object: Local, parser: Parser, at: u32) -> Option<Num> {
        let input = original(cx, object);
        let atom = |id| cx.atom(id).to_string();
        if let Some(i) = cx.defs[input as usize]
            && let Op::Const { ref value, .. } = cx.body.ops[i as usize]
        {
            return Some(Num::constant(parser.primitive(value, atom), at));
        }
        let hook = self.coercion_hook(cx, state, object, parser)?;
        let body = cx.facts.flows[hook].as_ref()?;
        parser.hook_result(body, atom).map(|n| Num::constant(n, at))
    }

    fn coercion_effects(&self, cx: &Cx, state: &mut State<Self>, object: Local, parser: Parser) {
        let Some(hook) = self.coercion_hook(cx, state, object, parser) else { return };
        let summary = &cx.summaries[cx.program.functions_of(cx.file).start + hook];
        let effects = if summary.effects.has(Effects::UNKNOWN) { Effects::CLOBBERS } else { summary.effects };
        self.clobber(cx, state, effects);
    }

    fn syntax_call_value(&self, cx: &Cx, state: &State<Self>, at: u32) -> AbsVal {
        let Op::Call { args, new, .. } = &cx.body.ops[at as usize] else { return AbsVal::UNKNOWN };
        let arg = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| self.known(state, a.value).unwrap_or(AbsVal::UNKNOWN));
        if let Target::Function { id, summary } = target(cx, at) {
            // A library function is numbered after the program's, and its text is not in the snapshot.
            let path = (id < cx.program.calls.functions.len()).then(|| cx.program.function_path(id));
            let text = path.and_then(|p| cx.program.snapshot.text(p)).map_or("", |t| &**t);
            // Set on purpose: the callee returns the literal, not whatever an optional chain gave.
            let literal = |span: Span| {
                let written = text.get(span.start as usize..span.end as usize).unwrap_or("").trim();
                let written = written.strip_prefix("return").map_or(written, str::trim);
                matches!(written, "null" | "undefined" | "''" | "\"\"" | "``" | "0" | "false")
            };
            return from_summary(summary, at, arg, literal);
        }
        let exact = |i: usize| arg(i).and_then(|v| (v.text.exact != NONE).then(|| cx.atom(v.text.exact)));
        let radix = || arg(1).and_then(|v| v.num.exact()).unwrap_or_default() as u32;
        let parse = |parser: Parser| {
            let int = matches!(parser, Parser::Integer(_));
            let num = if let Some(num) = args.first().and_then(|a| self.coerce(cx, state, a.value, parser, at)) {
                num
            } else {
                match (exact(0), arg(0)) {
                    (Some(text), _) => Num::constant(parser.parse(text).value, at),
                    (_, Some(v)) if v.num.known || v.tag == TyTag::Number => {
                        if int {
                            v.num.integer(false)
                        } else {
                            v.num
                        }
                    }
                    (_, Some(v)) if v.is_text() => {
                        let capture = if let Parser::Integer(radix) = parser
                            && !v.presence.may_be_undefined()
                            && !v.presence.may_be_null()
                        {
                            representation::captured_integer(cx, args[0].value, radix, at)
                        } else {
                            None
                        };
                        capture.unwrap_or_else(|| Num::parsed(at, int))
                    }
                    (_, Some(v)) if parser == Parser::Number && v.tag == TyTag::Null => Num::constant(0.0, at),
                    (_, Some(v)) if v.tag == TyTag::Undefined => Num::constant(f64::NAN, at),
                    (None, None) if parser == Parser::Number => Num::constant(0.0, at),
                    _ => Num::UNKNOWN,
                }
            };
            AbsVal { num, ..AbsVal::new(TyTag::Number, OTHER) }
        };
        let fresh = |tag: TyTag| AbsVal::new(tag, FRESH);
        let maybe_empty = |tag: TyTag| AbsVal { bits: FRESH | MAYBE_EMPTY | RESOLVED, ..AbsVal::new(tag, FRESH) };
        match named(cx, at) {
            Named::Namespace("JSON", "parse") => AbsVal { json: at, ..AbsVal::new(TyTag::Unknown, FRESH) },
            Named::Namespace("JSON", "stringify") => AbsVal::new(TyTag::String, OTHER),
            Named::Namespace("Object", "keys") => {
                let of = args.first().map_or(NONE, |a| a.value);
                AbsVal { key_of: of, ..maybe_empty(TyTag::Array) }
            }
            Named::Namespace("Object", "values" | "entries" | "getOwnPropertyNames") => maybe_empty(TyTag::Array),
            Named::Namespace("Object", "create") => {
                let null = arg(0).is_some_and(|v| v.null != NONE && v.tag == TyTag::Null);
                fresh(if null { TyTag::OtherObject } else { TyTag::PlainObject })
            }
            Named::Namespace("Object", "fromEntries") => fresh(TyTag::PlainObject),
            Named::Namespace("Object", "assign") => arg(0).unwrap_or(AbsVal::UNKNOWN),
            Named::Namespace("Array", "from") => {
                AbsVal { params: arg(0).map_or(Parameter::None, |v| v.params), ..maybe_empty(TyTag::Array) }
            }
            Named::Namespace("Array", "of") => fresh(TyTag::Array),
            Named::Namespace("Number", "parseInt") => parse(Parser::Integer(radix())),
            Named::Namespace("Number", "parseFloat") => parse(Parser::Float),
            Named::Namespace("Math", "floor" | "ceil" | "round" | "trunc") => {
                AbsVal { num: arg(0).map_or(Num::UNKNOWN, |v| v.num).integer(false), ..AbsVal::new(TyTag::Number, OTHER) }
            }
            Named::Namespace("Math", "max") if args.len() == 2 => {
                let (a, b) = (arg(0).map_or(Num::UNKNOWN, |v| v.num), arg(1).map_or(Num::UNKNOWN, |v| v.num));
                let bound = a.exact().or(b.exact());
                let other = if a.exact().is_some() { b } else { a };
                let num = match bound {
                    Some(c) if other.known => Num { lo: other.lo.max(c), hi: other.hi.max(c), low_at: NONE, high_at: NONE, ..other },
                    _ => Num { nan: a.nan.min(b.nan), ..Num::UNKNOWN },
                };
                AbsVal { num, ..AbsVal::new(TyTag::Number, OTHER) }
            }
            Named::Namespace(owner, name) => match text::method(text::global(owner), name) {
                (host, kinds) if host != Host::None || kinds != 0 => AbsVal {
                    host,
                    text: if kinds != 0 { Text::external(kinds, at) } else { Text::NOTHING },
                    ..AbsVal::new(TyTag::String, OTHER)
                },
                _ => AbsVal::new(TyTag::Unknown, OTHER),
            },
            Named::Global("Number") => parse(Parser::Number),
            Named::Global("parseInt") => parse(Parser::Integer(radix())),
            Named::Global("parseFloat") => parse(Parser::Float),
            Named::Global("String") => {
                AbsVal { text: arg(0).map_or(Text::NOTHING, |v| v.text.derived()), ..AbsVal::new(TyTag::String, OTHER) }
            }
            Named::Global("decodeURIComponent" | "decodeURI" | "atob" | "btoa") => {
                AbsVal { text: arg(0).map_or(Text::NOTHING, |v| v.text.derived()), ..AbsVal::new(TyTag::String, OTHER) }
            }
            Named::Global("encodeURIComponent" | "encodeURI") => AbsVal::new(TyTag::String, OTHER),
            Named::Global("structuredClone") => fresh(arg(0).map_or(TyTag::Unknown, |v| v.tag)),
            Named::Global("BigInt") => AbsVal::new(TyTag::BigInt, OTHER),
            Named::Global("Map" | "WeakMap") if *new => {
                AbsVal { bits: if args.is_empty() { FRESH | RESOLVED } else { FRESH | FILLED | RESOLVED }, ..fresh(TyTag::Map) }
            }
            Named::Global("Set" | "WeakSet") if *new => fresh(TyTag::Set),
            Named::Global("Array") if *new => fresh(TyTag::Array),
            Named::Global("Date") => fresh(TyTag::Date),
            Named::Global("RegExp") => fresh(TyTag::Regex),
            Named::Global("Promise") if *new => fresh(TyTag::Promise),
            Named::Global(name) if name.ends_with("Error") => fresh(TyTag::Error),
            Named::Global(name) => match text::made_by(name, *new) {
                Host::None if *new => fresh(TyTag::OtherObject),
                Host::None => AbsVal::UNKNOWN,
                host => AbsVal { host, ..fresh(if *new { TyTag::OtherObject } else { TyTag::Promise }) },
            },
            Named::Method(name, receiver) => self.method_value(cx, state, at, name, receiver),
            Named::None if *new => fresh(TyTag::OtherObject),
            Named::None => AbsVal::UNKNOWN,
        }
    }

    fn method_value(&self, cx: &Cx, state: &State<Self>, at: u32, name: &str, receiver: Local) -> AbsVal {
        let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return AbsVal::UNKNOWN };
        let r = self.known(state, receiver).unwrap_or(AbsVal::UNKNOWN);
        let arg = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| self.known(state, a.value).unwrap_or(AbsVal::UNKNOWN));
        let tag = if r.tag == TyTag::Unknown { cx.body.locals[receiver as usize].tag } else { r.tag };
        let fresh = |tag: TyTag| AbsVal::new(tag, FRESH);
        let other = |tag: TyTag| AbsVal::new(tag, OTHER);
        if r.host != Host::None {
            if r.host == Host::Response && name == "json" {
                return AbsVal { json: at, ..other(TyTag::Promise) };
            }
            let (host, kinds) = text::method(r.host, name);
            if host != Host::None || kinds != 0 {
                return AbsVal { host, text: if kinds != 0 { Text::external(kinds, at) } else { Text::NOTHING }, ..other(TyTag::String) };
            }
        }
        // Only strings have a `split`: a receiver of unknown type calling it is one.
        if r.is_text() || tag == TyTag::String || (tag == TyTag::Unknown && (name == "split" || r.bits & EXTERNAL_KEY != 0)) {
            match name {
                "split" => {
                    let sep = arg(0).map_or(NONE, |v| v.text.exact);
                    let split = if args.len() == 1 { sep } else { NONE };
                    let text = Text { split, split_at: at, ..r.text.derived() };
                    return AbsVal { elems: 1, text, ..fresh(TyTag::Array) };
                }
                "match" => return AbsVal { absent: at, text: Text { split: NONE, ..r.text.derived() }, ..fresh(TyTag::Array) },
                n if text::keeps_grammar(n) => {
                    return AbsVal { text: r.text.derived(), ..AbsVal::new(TyTag::String, OTHER | (r.bits & EXTERNAL_KEY)) };
                }
                "indexOf" | "lastIndexOf" | "charCodeAt" | "codePointAt" | "localeCompare" | "search" => return other(TyTag::Number),
                "startsWith" | "endsWith" | "includes" => return other(TyTag::Bool),
                _ => {}
            }
        }
        if tag == TyTag::Regex && name == "exec" {
            return AbsVal { absent: at, ..fresh(TyTag::Array) };
        }
        if tag == TyTag::Number && matches!(name, "toFixed" | "toPrecision" | "toString") {
            return other(TyTag::String);
        }
        if tag == TyTag::Map && name == "get" {
            let key = args.first().map(|a| a.value);
            let has = key.is_some_and(|k| state.extra.has.iter().any(|(m, kk)| *m == receiver && same_key(cx, *kk, k)));
            // Only a map this function made empty is known to lack a key nothing `set`.
            let empty_made = r.bits & FRESH != 0 && r.bits & FILLED == 0;
            return AbsVal { absent: if has || !empty_made { NONE } else { at }, ..other(TyTag::Unknown) };
        }
        if r.is_list() || tag == TyTag::Array {
            let keyed = |v: AbsVal| AbsVal { key_of: r.key_of, ..v };
            return match name {
                // A copy is the caller's own new array; it remembers which parameter it copies.
                "filter" | "slice" | "flatMap" | "flat" | "toSpliced" => {
                    keyed(AbsVal { bits: FRESH | MAYBE_EMPTY | RESOLVED, params: r.params, ..fresh(TyTag::Array) })
                }
                "map" | "toSorted" | "toReversed" | "with" => {
                    let bits = FRESH | RESOLVED | (r.bits & MAYBE_EMPTY);
                    AbsVal { bits, elems: r.elems, params: r.params, ..fresh(TyTag::Array) }
                }
                "concat" => AbsVal { params: r.params, ..fresh(TyTag::Array) },
                // After `push`, the first and last elements are there.
                "pop" | "shift" if state.extra.min_len(receiver) > 0 => other(TyTag::Unknown),
                "at" if state.extra.min_len(receiver) > 0 && arg(0).and_then(|a| a.num.exact()).is_some_and(|n| n == 0.0 || n == -1.0) => {
                    other(TyTag::Unknown)
                }
                // An array nothing says can be empty: its last element is there as often as not.
                "at" | "pop" | "shift" if r.bits & MAYBE_EMPTY == 0 => other(TyTag::Unknown),
                "find" | "findLast" | "at" | "pop" | "shift" => AbsVal { absent: at, key_of: r.key_of, ..other(TyTag::Unknown) },
                "sort" | "reverse" | "fill" | "copyWithin" => r,
                "join" => AbsVal { text: Text { split: NONE, ..r.text.derived() }, ..other(TyTag::String) },
                "indexOf" | "lastIndexOf" | "findIndex" | "findLastIndex" | "push" | "unshift" => other(TyTag::Number),
                "includes" | "some" | "every" => other(TyTag::Bool),
                _ => AbsVal::UNKNOWN,
            };
        }
        AbsVal::UNKNOWN
    }

    /// What a resolved call does to the values and facts it touches, besides its result.
    fn call_effects(&self, cx: &Cx, at: u32, target: &Target, state: &mut State<Self>) {
        let Op::Call { this, args, .. } = &cx.body.ops[at as usize] else { return };
        if let Target::Function { summary, .. } = target {
            for (i, arg) in args.iter().enumerate() {
                if summary.params.get(i).is_none_or(|p| p.mutates.kind != crate::model::MutationKind::None) {
                    self.escape(cx, state, arg.value);
                }
            }
            if let Some(receiver) = this
                && summary.this.mutates.kind != crate::model::MutationKind::None
            {
                self.escape(cx, state, *receiver);
            }
            return;
        }
        let (name, receiver) = match named(cx, at) {
            Named::Method(name, receiver) => (name, receiver),
            Named::Namespace("Object", "assign") => {
                let Some(target) = args.first() else { return };
                let mut t = self.value(cx, state, target.value);
                for source in &args[1..] {
                    let s = self.value(cx, state, source.value);
                    t.bits |= s.bits & (HOLDS_LOSSY | TO_JSON);
                    t.lossy_at = t.lossy_at.min(s.lossy_at);
                }
                state.extra.values.insert(target.value, t);
                state.extra.forget_fields();
                return;
            }
            _ => return,
        };
        let mut r = self.value(cx, state, receiver);
        let tag = if r.tag == TyTag::Unknown { cx.body.locals[receiver as usize].tag } else { r.tag };
        match (tag, name) {
            (TyTag::Map, "set") => {
                if let Some(key) = args.first() {
                    for map in state.extra.aliases(receiver) {
                        state.extra.has.retain(|(m, k)| *m != map || !same_key(cx, *k, key.value));
                        state.extra.has.push((map, key.value));
                        if let Some(value) = args.get(1) {
                            let item = self.value(cx, state, value.value);
                            state.extra.set_field(map, Key::Dynamic(key.value), item);
                        }
                    }
                }
            }
            (TyTag::Map, "delete" | "clear") => {
                let key = args.first().filter(|_| name == "delete");
                let aliases = state.extra.aliases(receiver);
                let affected = |m: Local, k: Local| aliases.contains(&m) && key.is_none_or(|arg| same_key(cx, k, arg.value));
                state.extra.has.retain(|(m, k)| !affected(*m, *k));
                state.extra.fields.retain(|(m, k, _)| !matches!(k,Key::Dynamic(k) if affected(*m,*k)));
            }
            (_, "push" | "unshift") if r.is_list() || tag == TyTag::Array => {
                if r.elems != NONE {
                    r.elems += args.len() as u32;
                }
                if !args.is_empty() {
                    r.bits &= !MAYBE_EMPTY;
                    let n = state.extra.min_len(receiver) + args.len() as u32;
                    state.extra.set_min_len(receiver, n);
                }
                state.extra.values.insert(receiver, r);
            }
            (_, "pop" | "shift" | "splice") if r.is_list() || tag == TyTag::Array => {
                let before = state.extra.min_len(receiver).max(if r.elems == NONE { 0 } else { r.elems });
                r.elems = if name == "splice" { 0 } else { before.saturating_sub(1) };
                r.bits |= MAYBE_EMPTY;
                state.extra.resize(receiver, r);
            }
            _ => {}
        }
    }

    // Tests.

    /// What `value` is on the edge where `test` holds (`holds`) or fails.
    fn narrowed(&self, cx: &Cx, mut v: AbsVal, test: &Test, holds: bool, witness: u32, state: &State<Self>) -> AbsVal {
        match test {
            Test::Truthy if holds => v.clear_falsy(),
            Test::Truthy => {}
            Test::Nullish | Test::Null | Test::Undefined if holds => {
                v.empty = NONE;
                v.zero = NONE;
                v.r#false = NONE;
                if v.tested == NONE {
                    v.tested = witness;
                }
                if witness != NONE {
                    v.absent = NONE;
                }
            }
            Test::Nullish => v.clear_absent(),
            Test::Null => {
                if v.presence.may_be_null() && !v.presence.may_be_undefined() && v.absent == v.presence.at {
                    v.absent = NONE;
                }
                v.presence.exclude(true, false);
                v.null = NONE;
                if !v.presence.may_be_undefined() && v.undef == NONE && v.absent == NONE {
                    v.tested = NONE;
                }
                v.object_test = NONE;
                v.json = NONE;
            }
            Test::Undefined => {
                v.presence.exclude(false, true);
                v.undef = NONE;
                v.absent = NONE;
                v.unassigned = NONE;
                // `x !== undefined` after an optional chain is the check its author meant.
                v.tested = NONE;
            }
            Test::TypeOf(atom) if holds => match cx.atom(*atom) {
                "object" => {
                    v.presence.exclude(false, true);
                    let json = v.json;
                    v.undef = NONE;
                    v.absent = NONE;
                    v.unassigned = NONE;
                    v.empty = NONE;
                    v.zero = NONE;
                    v.r#false = NONE;
                    if json != NONE && v.object_test == NONE {
                        v.object_test = witness;
                    }
                }
                "undefined" => v.presence = Presence::from_tag(TyTag::Undefined).witness(Producer::Value, witness),
                other => {
                    v.clear_falsy();
                    v.tag = match other {
                        "string" => TyTag::String,
                        "number" => TyTag::Number,
                        "boolean" => TyTag::Bool,
                        "function" => TyTag::Function,
                        "bigint" => TyTag::BigInt,
                        _ => v.tag,
                    };
                }
            },
            Test::TypeOf(atom) if cx.atom(*atom) == "undefined" => v.presence.exclude(false, true),
            Test::TypeOf(_) => {}
            Test::Eq { other, .. } => {
                let o = self.value(cx, state, *other);
                if holds {
                    if o.text.exact != NONE || o.num.exact().is_some() || o.tag == TyTag::Bool {
                        v.clear_absent();
                        if o.text.exact != NONE {
                            v.text = Text { exact: o.text.exact, ..v.text };
                        }
                        if let Some(n) = o.num.exact() {
                            v.num = v.num.equal(n, true);
                        }
                    }
                } else if let Some(n) = o.num.exact() {
                    v.num = v.num.equal(n, false);
                }
            }
            Test::InstanceOf(class) if holds => {
                v.clear_falsy();
                let name = match cx.defs[*class as usize].map(|d| &cx.body.ops[d as usize]) {
                    Some(Op::LoadOuter { slot: Slot::Global(name), .. }) => Some(cx.atom(*name)),
                    _ => None,
                };
                v.tag = match name {
                    Some(n) if n.ends_with("Error") => TyTag::Error,
                    Some("Map") => TyTag::Map,
                    Some("Set") => TyTag::Set,
                    Some("Array") => TyTag::Array,
                    _ => TyTag::OtherObject,
                };
            }
            Test::In { .. } if holds => v.clear_absent(),
            Test::Compare(cmp, other) => {
                if let Some(bound) = self.value(cx, state, *other).num.exact() {
                    v.num = v.num.narrow(*cmp, bound, holds);
                }
            }
            Test::Call(at) => {
                if let Some(op) = cx.body.ops.get(*at as usize) {
                    v = self.narrowed_by_call(cx, v, *at, op, holds);
                }
            }
            _ => {}
        }
        v.bits |= RESOLVED;
        v
    }

    fn narrowed_by_call(&self, cx: &Cx, mut v: AbsVal, at: u32, op: &Op, holds: bool) -> AbsVal {
        let Op::Call { .. } = op else { return v };
        match named(cx, at) {
            Named::Namespace("Array", "isArray") if holds => {
                v.clear_falsy();
                v.tag = TyTag::Array;
            }
            Named::Namespace("Number", "isNaN") | Named::Global("isNaN") if !holds => v.num.nan = NONE,
            Named::Namespace("Number", "isInteger" | "isSafeInteger") if holds => {
                v.clear_falsy();
                v.num.int = true;
            }
            Named::Namespace("Number", "isFinite") | Named::Global("isFinite") if holds => v.clear_falsy(),
            Named::Method("startsWith", _) if holds => {
                if let Op::Call { args, .. } = op
                    && let Some(prefix) = args.first()
                    && let Some(i) = cx.defs[prefix.value as usize]
                    && let Op::Const { value: Const::String(s), .. } = cx.body.ops[i as usize]
                    && cx.atom(s).contains(['/', ':', '.', '-'])
                {
                    v.text.checked = true;
                }
            }
            _ if holds && predicate(cx, at) => v.clear_absent(),
            _ => {}
        }
        v
    }

    /// Facts about other locals the test at a branch on `on` proves: a length bound, a key checked
    /// against the object it indexes, a map entry present.
    fn narrow_facts(&self, cx: &Cx, on: Local, test: &Test, holds: bool, v: &AbsVal, state: &mut State<Self>) {
        match test {
            Test::Compare(cmp, other) => {
                let o = self.value(cx, state, *other);
                // `i < xs.length`.
                if holds && *cmp == Cmp::Lt && o.len_of != NONE && o.len_off == 0 {
                    state.extra.below.push((on, o.len_of));
                }
                // `xs.length > 0` and `0 < xs.length`.
                let bound = |len: &AbsVal, cmp: Cmp, n: f64| -> Option<(Local, u32)> {
                    if len.len_of == NONE || len.len_off != 0 || n < 0.0 {
                        return None;
                    }
                    let cmp = if holds { cmp } else { numeric::negate(cmp) };
                    let at_least = match cmp {
                        Cmp::Gt => n + 1.0,
                        Cmp::Ge => n,
                        _ => return None,
                    };
                    Some((len.len_of, at_least as u32))
                };
                let found = o
                    .num
                    .exact()
                    .and_then(|n| bound(v, *cmp, n))
                    .or_else(|| v.num.exact().and_then(|n| bound(&o, numeric::mirror(*cmp), n)));
                if let Some((list, n)) = found {
                    let n = n.max(state.extra.min_len(list));
                    state.extra.set_min_len(list, n);
                }
            }
            Test::Truthy if holds && v.len_of != NONE && v.len_off == 0 => {
                let n = state.extra.min_len(v.len_of).max(1);
                state.extra.set_min_len(v.len_of, n);
            }
            // `xs.length === n`, and `xs.length !== 0` on the edge where it fails.
            Test::Eq { other, .. } => {
                let o = self.value(cx, state, *other);
                let (len, n) = match (v.len_of != NONE && v.len_off == 0, o.len_of != NONE && o.len_off == 0) {
                    (true, _) => (v.len_of, o.num.exact()),
                    (_, true) => (o.len_of, v.num.exact()),
                    _ => return,
                };
                let at_least = match n {
                    Some(n) if holds => n as u32,
                    Some(0.0) => 1,
                    _ => return,
                };
                let at_least = state.extra.min_len(len).max(at_least);
                state.extra.set_min_len(len, at_least);
            }
            Test::In { key } if holds => {
                state.extra.checked.insert((on, *key));
            }
            Test::Call(at) if holds => {
                let Some(Op::Call { this, args, .. }) = cx.body.ops.get(*at as usize) else { return };
                match named(cx, *at) {
                    Named::Method("has", map) if this == &Some(map) && self.value(cx, state, map).tag != TyTag::Set => {
                        if let Some(key) = args.first() {
                            state.extra.has.push((map, key.value));
                        }
                    }
                    // `Object.hasOwn(o, k)` and `Object.prototype.hasOwnProperty.call(o, k)`: the key is checked.
                    Named::Namespace("Object", "hasOwn") | Named::Method("call", _) if own_check(cx, *at) => {
                        if let [base, key, ..] = args.as_slice() {
                            state.extra.checked.insert((base.value, key.value));
                        }
                    }
                    Named::Method("hasOwnProperty", base) => {
                        if let Some(key) = args.first() {
                            state.extra.checked.insert((base, key.value));
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    fn validation(&self, cx: &Cx, at: u32, holds: bool, state: &mut State<Self>) {
        let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return };
        let Some(arg) = args.first() else { return };
        let arg = original(cx, arg.value);
        let name = named(cx, at);
        let finite = matches!(name, Named::Global("isFinite") | Named::Namespace("Number", "isFinite"));
        let nan = matches!(name, Named::Global("isNaN") | Named::Namespace("Number", "isNaN"));
        if finite && holds || nan && !holds {
            if let Some(i) = cx.defs[arg as usize]
                && let Op::Call { args, .. } = &cx.body.ops[i as usize]
                && matches!(named(cx, i), Named::Global("parseFloat") | Named::Namespace("Number", "parseFloat"))
                && let Some(raw) = args.first()
            {
                let validation = state.extra.validation.entry(original(cx, raw.value)).or_default();
                validation.float = Some(i);
                validation.finite |= finite;
            } else if matches!(name, Named::Global("isFinite")) {
                // Number.isFinite never coerces a raw lexeme, so no string is accepted.
                state.extra.validation.entry(arg).or_default().finite = true;
            }
        }
        if holds
            && let Named::Method("test", regex) = name
            && let Some(i) = cx.defs[original(cx, regex) as usize]
            && let Op::Alloc { kind: AllocKind::Regex(id), .. } = cx.body.ops[i as usize]
            && matches!(cx.facts.regexes[id as usize].pattern.as_str(), r"^\d+$" | r"^[0-9]+$" | r"^-?\d+$" | r"^[+-]?\d+$")
        {
            state.extra.validation.entry(arg).or_default().digits = true;
        }
    }

    fn parser_agreement(&mut self, cx: &Cx, at: u32, state: &State<Self>) {
        let Op::Call { args, to, .. } = &cx.body.ops[at as usize] else { return };
        let Some(raw) = args.first() else { return };
        if args.get(1).is_some_and(|arg| self.value(cx, state, arg.value).num.exact() != Some(10.0)) {
            return;
        }
        let local = original(cx, raw.value);
        let Some(validation) = state.extra.validation.get(&local) else { return };
        let Some(checked) = validation.float.filter(|_| validation.finite && !validation.digits) else { return };
        if !cx.body.blocks.iter().any(|b| matches!(b.term,Term::Return(Some(l)) if original(cx,l) == *to)) {
            return;
        }
        let value = self.value(cx, state, local);
        if !value.is_text() && value.tag != TyTag::Unknown {
            return;
        }
        let raw = if value.text.exact != NONE { cx.atom(value.text.exact) } else { "1e2" };
        let Some((accepted, returned)) = representation::disagreement(raw) else { return };
        self.add(
            cx,
            FlowKind::NumericContractViolation,
            cx.body.spans[at as usize],
            format!("The numeric check accepts `{raw}` as {accepted}, but the base-ten integer parser returns {returned}"),
            &[(checked, "the validator reads the exponent"), (at, "the returned integer stops at the prefix")],
            Some(raw.into()),
        );
    }

    // Checks at ops.

    /// `base` is read through: a property, a method call, iteration.
    fn deref(&mut self, cx: &Cx, at: u32, base: Local, state: &State<Self>) {
        let v = self.value(cx, state, base);
        let span = cx.body.spans[at as usize];
        let what = self.snippet(span);
        // A type can discharge a type alternative at this use. A concrete miss or literal
        // still needs a guard, even when the declared type excludes it.
        if (v.presence.at != NONE || v.absent != NONE || v.tested != NONE) && self.asserted(cx, at, base) {
            return;
        }
        if v.tested != NONE {
            if !self.straight_from_absent(cx, v.tested, self.op_block[at as usize]) {
                // A later branch may rule the absent path out; this domain does not relate them.
                return;
            }
            let message = format!("`{what}` reads through a value this function's own test found `null` or `undefined` on this path");
            self.add(
                cx,
                FlowKind::NullDerefOnFeasiblePath,
                span,
                message,
                &[(v.tested, "tested here: absent on this path"), (at, "read through here")],
                None,
            );
        } else if v.unassigned != NONE {
            if self.assigned_in_try(cx, v.unassigned) {
                // The gap is a throw the `catch` swallowed: `catch-falls-through` reports that.
                return;
            }
            let name = self.name(cx, base);
            let message = format!("`{what}` reads through `{name}` on a path where nothing assigned it: it is `undefined`");
            self.add(
                cx,
                FlowKind::UnassignedVariableRead,
                span,
                message,
                &[(v.unassigned, "declared without a value"), (at, "read here")],
                None,
            );
        } else if v.absent != NONE {
            if v.presence.may_be_undefined()
                && oracle(cx, cx.body.spans[v.absent as usize]).is_some_and(OracleType::nullable)
                && self.narrowed_receiver(cx, span, base)
            {
                return;
            }
            let source = self.snippet(Self::witness_span(cx, v.absent));
            let message = if v.presence.may_be_null() && !v.presence.may_be_undefined() {
                format!("`{what}` reads through `{source}`, which is `null` when there is no match, and nothing checks it")
            } else {
                format!(
                    "`{what}` reads through `{source}`, which is `undefined` when the element or entry is missing, and nothing checks it"
                )
            };
            self.add(cx, FlowKind::UncheckedIndexDeref, span, message, &[(v.absent, "may be missing"), (at, "read through here")], None);
        } else if v.presence.at != NONE {
            if (v.presence.source != Producer::Value && v.null == NONE && v.undef == NONE || v.tag == TyTag::Unknown)
                && self.narrowed_receiver(cx, span, base)
            {
                return;
            }
            let source = match v.presence.source {
                Producer::Getter => "the getter can return without a value",
                Producer::Field => "this field can be absent",
                Producer::Parameter => "the argument can be nullish",
                Producer::Fulfillment => "this promise can fulfill with a nullish value",
                Producer::Return => "this call can return a nullish value",
                Producer::Value => "a nullish value originates here",
            };
            let input = if v.presence.may_be_null() { "null" } else { "undefined" };
            self.add(
                cx,
                FlowKind::NullDerefOnFeasiblePath,
                span,
                format!("`{what}` reads through a value that can be `{input}`: {source}"),
                &[(v.presence.at, source), (at, "read through here")],
                Some(input.to_string()),
            );
            if v.presence.source == Producer::Return
                && let Some(step) = missing_argument(&self.info.callers, cx, v.presence.at)
                && let Some(found) = self.found.get_mut(&(FlowKind::NullDerefOnFeasiblePath, span.start))
            {
                found.trace.steps.insert(0, step);
            }
        } else if v.json != NONE && v.object_test != NONE {
            let message = format!("`{what}` reads through a JSON value whose only guard is `typeof … === 'object'`, which `null` passes");
            let steps = [(v.json, "parsed from external JSON"), (v.object_test, "`typeof null` is `'object'`"), (at, "read through here")];
            self.add(cx, FlowKind::NullableGuardGapOnAny, span, message, &steps, Some("null".to_string()));
        }
    }

    fn narrowed_receiver(&self, cx: &Cx, span: Span, base: Local) -> bool {
        let Some(name) = cx.body.locals[base as usize].name else { return false };
        oracle(cx, Span { end: span.start + cx.atom(name).len() as u32, ..span }).is_some_and(|t| !t.nullable())
    }

    /// The built-in assertion has no body in a source-only snapshot. An intervening
    /// assignment, escaping call or suspension must not let it bless a later version.
    fn asserted(&self, cx: &Cx, at: u32, base: Local) -> bool {
        let read = cx.defs[base as usize].and_then(|i| match &cx.body.ops[i as usize] {
            Op::Load { base, key, .. } => Some((*base, key)),
            _ => None,
        });
        let mut block = self.op_block[at as usize];
        let mut end = at;
        let mut seen = BTreeSet::new();
        while seen.insert(block) {
            let start = cx.body.blocks[block as usize].ops.start;
            for i in (start..end).rev() {
                let op = &cx.body.ops[i as usize];
                if let Op::Call { callee: CalleeRef::Site(site), args, .. } = op
                    && let Callee::Import { import, name } = &cx.function.calls[*site as usize].callee
                    && matches!(
                        cx.facts.imports[*import].specifier.as_str(),
                        "node:assert" | "node:assert/strict" | "assert" | "assert/strict"
                    )
                    && matches!(name.as_str(), "default" | "ok" | "strict")
                    && let Some(arg) = args.first().filter(|a| !a.spread)
                    && (arg.value == base || read.is_some() && same_key(cx, arg.value, base))
                {
                    return true;
                }
                if read.is_none() && op.defines() == Some(base)
                    || read.is_some_and(|(b, k)| {
                        op.defines() == Some(b)
                            || op.defines().is_some_and(|l| k == &Key::Dynamic(l))
                            || matches!(op, Op::Store { .. } | Op::Delete { .. })
                    })
                {
                    return false;
                }
                if (read.is_some() || cx.body.locals[base as usize].captured)
                    && matches!(op, Op::Call { .. } | Op::Await { .. } | Op::Yield { .. })
                {
                    return false;
                }
            }
            let [pred] = self.preds[block as usize].as_slice() else { break };
            block = *pred;
            end = cx.body.blocks[block as usize].ops.end;
        }
        false
    }

    fn name(&self, cx: &Cx, local: Local) -> String {
        match cx.body.locals[local as usize].name {
            Some(atom) => cx.atom(atom).to_string(),
            None => cx.defs[local as usize].map_or_else(|| "it".to_string(), |d| self.snippet(cx.body.spans[d as usize])),
        }
    }

    /// Whether the edge where the test at block `tested` found the value absent reaches the block
    /// `target` through blocks that only fall through: no later branch can rule that path out.
    fn straight_from_absent(&self, cx: &Cx, tested: u32, target: BlockId) -> bool {
        if tested & ON_BLOCK == 0 {
            return false;
        }
        let Term::Branch { then, .. } = cx.body.blocks[(tested & !ON_BLOCK) as usize].term else { return false };
        let mut block = then;
        for _ in 0..cx.body.blocks.len() {
            if block == target {
                return true;
            }
            match cx.body.blocks[block as usize].term {
                Term::Goto(next) => block = next,
                _ => return false,
            }
        }
        false
    }

    /// Whether the variable `let x` declared at `declared` is assigned inside a `try` block.
    fn assigned_in_try(&self, cx: &Cx, declared: u32) -> bool {
        let Some(Op::Copy { to: var, .. }) = cx.body.ops.get(declared as usize + 1) else { return false };
        cx.body.ops.iter().enumerate().any(|(at, op)| {
            matches!(op, Op::Copy { to, .. } if to == var)
                && at != declared as usize + 1
                && cx.body.blocks[self.op_block[at] as usize].unwind.is_some()
        })
    }

    /// `receiver` is changed in place by the op at `at`: a store, a `delete`, a reordering method.
    fn mutation(&mut self, cx: &Cx, at: u32, receiver: Local, change: Change, state: &State<Self>) {
        let (what, appends, key) = match change {
            Change::Append(what) => (what, true, None),
            Change::Whole(what) => (what, false, None),
            Change::Field(what, key) => (what, false, Some(key)),
        };
        let r = self.value(cx, state, receiver);
        let span = cx.body.spans[at as usize];
        // A module-level literal reached through a value that is sometimes something else: the
        // literal is the default, and changing it changes every later default.
        if r.module != NONE && r.bits & (FRESH | PARAM | OTHER) != 0 {
            let name = self.snippet(Self::witness_span(cx, r.module));
            let message = format!(
                "`{}` {what} `{name}`, a module-level literal this value falls back to: every later use sees the change",
                self.snippet(span)
            );
            self.add(cx, FlowKind::SharedConstantMutation, span, message, &[(r.module, "the shared literal"), (at, "changed here")], None);
        }
        // The freshness test: a copy (`[...xs]`, `xs.slice()`) is the function's own.
        let fresh = r.bits & FRESH != 0;
        if self.public
            && !appends
            && !fresh
            && let Parameter::One(index) = r.params
        {
            self.mutations.push(ParamMutation {
                function: cx.id,
                param: index as usize,
                span,
                what: format!("`{}` {what} the argument", self.snippet(span)),
                key: match key {
                    Some(Key::Static(atom)) => Some(cx.atom(*atom).to_string()),
                    _ => None,
                },
            });
        }
    }

    fn check_call(&mut self, cx: &Cx, at: u32, state: &State<Self>) {
        let Op::Call { to, this, args, new, callee, .. } = &cx.body.ops[at as usize] else { return };
        if let Some(receiver) = this {
            self.deref(cx, at, *receiver, state);
        }
        if let CalleeRef::Value(f) = callee
            && !matches!(cx.defs[*f as usize].map(|d| &cx.body.ops[d as usize]), Some(Op::Closure { .. }))
        {
            self.deref(cx, at, *f, state);
        }
        let span = cx.body.spans[at as usize];
        let arg = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| a.value);
        let named = named(cx, at);
        if matches!(named, Named::Global("parseInt") | Named::Namespace("Number", "parseInt")) {
            self.parser_agreement(cx, at, state);
        }
        // Numeric contracts.
        let contract = match named {
            Named::Method(name, receiver) => {
                let r = self.value(cx, state, receiver);
                let tag = if r.tag != TyTag::Unknown {
                    r.tag
                } else if r.num.known {
                    TyTag::Number
                } else {
                    cx.body.locals[receiver as usize].tag
                };
                numeric::method_contract(tag, name)
            }
            Named::Namespace(owner, name) => numeric::namespace_contract(owner, name),
            Named::Global(name) if *new && args.len() == 1 => numeric::constructor_contract(name),
            _ => None,
        };
        if let Some(contract) = contract
            && let Some(value) = arg(contract.arg)
            && let Some((witness, shown)) = numeric::violation(contract, self.value(cx, state, value).num)
        {
            let message = format!(
                "`{}` can be out of range here, from `{}`: `{}` {}",
                self.snippet(cx.body.spans[cx.defs[value as usize].unwrap_or(at) as usize]),
                self.snippet(Self::witness_span(cx, witness)),
                self.snippet(span),
                contract.fault
            );
            self.add(
                cx,
                FlowKind::NumericContractViolation,
                span,
                message,
                &[(witness, "the value comes from here"), (at, "the platform rejects it here")],
                Some(shown),
            );
        }
        // Throwing parsers on external text.
        if let Named::Global(name) = named
            && let Some(partial) = text::partial(name, *new, args.len())
            && let Some(value) = arg(0)
        {
            let v = self.value(cx, state, value);
            let in_try = cx.body.blocks[self.op_block[at as usize] as usize].unwind.is_some();
            let root = !cx.function.exported_as.is_empty() || cx.function.inline || cx.function.used_as_value;
            if v.text.kinds != 0 && !in_try && root {
                let message = format!(
                    "`{}` on {} that nothing has validated, with no handler between here and the caller: malformed text {}",
                    self.snippet(span),
                    text::grammar_name(v.text.kinds),
                    partial.fault
                );
                self.add(
                    cx,
                    FlowKind::PartialFunctionOnExternalText,
                    span,
                    message,
                    &[(v.text.source, "the text comes from outside"), (at, "throws on malformed text")],
                    Some(partial.input.to_string()),
                );
            }
        }
        match named {
            Named::Namespace("JSON", "stringify") => {
                if let Some(value) = arg(0) {
                    let v = self.value(cx, state, value);
                    if args.len() == 1
                        && v.bits & TO_JSON == 0
                        && (matches!(v.tag, TyTag::Map | TyTag::Set | TyTag::BigInt) || v.bits & HOLDS_LOSSY != 0)
                    {
                        let what = match v.tag {
                            TyTag::Map => "a `Map`, which becomes `{}`",
                            TyTag::Set => "a `Set`, which becomes `{}`",
                            TyTag::BigInt => "a `bigint`, which throws a `TypeError`",
                            _ => "a `Map`, `Set` or `bigint` inside, which becomes `{}` or throws",
                        };
                        let message = format!("`{}` serializes {what}", self.snippet(span));
                        let source = if v.lossy_at != NONE { v.lossy_at } else { cx.defs[value as usize].unwrap_or(NONE) };
                        self.add(cx, FlowKind::LossyJsonStringify, span, message, &[(source, "made here"), (at, "serialized here")], None);
                    }
                    self.error_copy(cx, at, value, state);
                }
            }
            Named::Namespace("Object", "assign") => {
                for source in args.iter().skip(1) {
                    self.error_copy(cx, at, source.value, state);
                }
                if let Some(target) = arg(0) {
                    self.mutation(cx, at, target, Change::Whole("assigns fields of"), state);
                    self.override_check(cx, at, target, args.iter().skip(1).map(|a| a.value).collect(), state);
                }
            }
            Named::Method(name, receiver) => {
                let r = self.value(cx, state, receiver);
                let tag = if r.tag == TyTag::Unknown { cx.body.locals[receiver as usize].tag } else { r.tag };
                // Part of a module-level literal: what the literal holds is an array or a plain object.
                let list = r.is_list() || tag == TyTag::Array || r.module != NONE;
                match name {
                    "push" | "unshift" if list => self.mutation(cx, at, receiver, Change::Append("appends to"), state),
                    "sort" | "reverse" | "splice" | "shift" | "pop" | "fill" | "copyWithin" if list => {
                        self.mutation(cx, at, receiver, Change::Whole("reorders"), state);
                    }
                    "set" | "add" if matches!(tag, TyTag::Map | TyTag::Set) => {
                        self.mutation(cx, at, receiver, Change::Append("adds to"), state)
                    }
                    "delete" | "clear" if matches!(tag, TyTag::Map | TyTag::Set) => {
                        self.mutation(cx, at, receiver, Change::Whole("deletes from"), state)
                    }
                    _ => {}
                }
                if matches!(name, "sort" | "toSorted") && list {
                    shape::comparator(self, cx, at, arg(0));
                }
                if r.text.split != NONE {
                    let last =
                        name == "pop" || (name == "at" && arg(0).is_some_and(|a| self.value(cx, state, a).num.exact() == Some(-1.0)));
                    if last {
                        self.split_read(cx, at, receiver, &r, SplitRead::Last, *to);
                    }
                }
            }
            _ => {}
        }
    }

    /// `JSON.stringify(err)`, `{ ...err }`, `Object.assign({}, err)` on an `Error`.
    fn error_copy(&mut self, cx: &Cx, at: u32, value: Local, state: &State<Self>) {
        let v = self.value(cx, state, value);
        if v.tag != TyTag::Error || self.error_copied.contains(&value) {
            return;
        }
        let span = cx.body.spans[at as usize];
        let message = format!("`{}` copies only an error's enumerable fields: `message`, `stack` and `cause` are lost", self.snippet(span));
        let source = cx.defs[value as usize].unwrap_or(at);
        self.add(cx, FlowKind::ErrorEnumerationLoss, span, message, &[(source, "an `Error`"), (at, "its own fields copied here")], None);
    }

    /// `{ ...kept, ...next }` or `Object.assign(kept, next)` where `next` writes a field as `undefined`.
    fn override_check(&mut self, cx: &Cx, at: u32, target: Local, sources: Vec<Local>, state: &State<Self>) {
        let t = self.value(cx, state, target);
        let kept = if t.kept != NONE {
            t.kept
        } else if t.params != Parameter::None || t.bits & OUTER != 0 {
            cx.defs[target as usize].unwrap_or(at)
        } else {
            return;
        };
        for source in sources {
            let s = self.value(cx, state, source);
            if s.undef_field != NONE && s.bits & FRESH != 0 {
                let span = cx.body.spans[at as usize];
                let message = format!(
                    "`{}` copies a field written as `undefined` over a kept value: the stored value is erased, not kept",
                    self.snippet(span)
                );
                let steps = [(kept, "the kept object"), (s.undef_field, "this field can be `undefined`"), (at, "copied over here")];
                self.add(cx, FlowKind::ExplicitUndefinedOverride, span, message, &steps, None);
                return;
            }
        }
    }

    /// A part of `s.split(sep)` read as if `sep` occurred exactly once.
    fn split_read(&mut self, cx: &Cx, at: u32, list: Local, r: &AbsVal, read: SplitRead, result: Local) {
        if self.rested.contains(&list) || r.text.split == NONE || r.text.kinds == 0 {
            return;
        }
        let sep = cx.atom(r.text.split);
        if !text::sep_varies(r.text.kinds, sep) {
            return;
        }
        // A default in a destructuring (`const [, b = ''] = …`) tests the part for `undefined`.
        let defaulted = cx.body.blocks.iter().any(|b| matches!(b.term, Term::Branch { on, test: Test::Undefined, .. } if on == result));
        let Some(input) = text::split_counterexample(sep, read).filter(|_| !defaulted) else { return };
        let span = cx.body.spans[at as usize];
        let meant = match read {
            SplitRead::Index(_) => "the rest after the separator",
            SplitRead::Last => "the part after a separator",
        };
        let message = format!(
            "`{}` assumes `{sep}` occurs exactly once in {}, whose grammar allows it zero times or more often: then it does not give {meant}",
            self.snippet(span),
            text::grammar_name(r.text.kinds)
        );
        let steps = [(r.text.source, "the text comes from outside"), (r.text.split_at, "split here"), (at, "one part read here")];
        self.add(cx, FlowKind::LossySplitIndex, span, message, &steps, Some(input));
    }

    /// `table[key]` on a plain object with a key from text, read as present.
    fn lookup(&mut self, cx: &Cx, at: u32, base: Local, key: Local, result: Option<Local>, state: &State<Self>) {
        let b = self.value(cx, state, base);
        let k = self.value(cx, state, key);
        let plain = b.tag == TyTag::PlainObject || (b.bits & DICT != 0 && b.tag != TyTag::OtherObject && b.tag != TyTag::Map);
        // Only an object proved to be a literal here or in this module: a parameter typed
        // `Record<…>` may be prototype-free or already checked by whoever built it.
        let literal = b.bits & NORMAL_PROTOTYPE != 0 || b.module != NONE;
        let text_key = k.bits & EXTERNAL_KEY != 0 || k.text.kinds != 0;
        if state.extra.checked.iter().any(|(m, i)| same_key(cx, *m, base) && same_key(cx, *i, key)) {
            return;
        }
        if !plain || !literal || !text_key || k.text.exact != NONE || k.text.checked || k.key_of == base {
            return;
        }
        if result.is_some_and(|r| !self.used_as_present(cx, r)) {
            return;
        }
        let span = cx.body.spans[at as usize];
        let message = format!(
            "`{}` looks up a text key on a plain object: `constructor`, `toString` and `__proto__` are found on its prototype",
            self.snippet(span)
        );
        let key_from = if k.text.source != NONE { k.text.source } else { cx.defs[key as usize].unwrap_or(NONE) };
        self.add(
            cx,
            FlowKind::PrototypeChainLookup,
            span,
            message,
            &[(key_from, "the key"), (at, "looked up here")],
            Some("constructor".to_string()),
        );
    }

    /// The value is called, read through, branched on or defaulted with `??` or `||`.
    fn used_as_present(&self, cx: &Cx, local: Local) -> bool {
        let mut locals = vec![local];
        for op in &cx.body.ops {
            if let Op::Copy { to, from } = op
                && *from == local
                && cx.body.locals[*to as usize].name.is_some()
            {
                locals.push(*to);
            }
        }
        let read = |l: Local| {
            cx.body.ops.iter().any(|op| match op {
                Op::Load { base, .. } | Op::Iterate { of: base, .. } => *base == l,
                Op::Call { callee, this, .. } => *this == Some(l) || *callee == CalleeRef::Value(l),
                _ => false,
            }) || cx.body.blocks.iter().any(|b| matches!(b.term, Term::Branch { on, test: Test::Truthy | Test::Nullish, .. } if on == l))
        };
        locals.into_iter().any(read)
    }

    /// `total += x` where `total` was declared without a value.
    fn accumulate(&mut self, cx: &Cx, at: u32, a: Local, b: Local, to: Local, state: &State<Self>) {
        let Some(Op::Copy { to: target, from }) = cx.body.ops.get(at as usize + 1) else { return };
        if *from != to {
            return;
        }
        for operand in [a, b] {
            if operand != *target {
                continue;
            }
            let v = self.value(cx, state, operand);
            if v.unassigned == NONE {
                continue;
            }
            let span = cx.body.spans[at as usize];
            let name = self.name(cx, operand);
            let message =
                format!("`{}` reads `{name}` before anything assigns it: the first pass computes with `undefined`", self.snippet(span));
            self.add(
                cx,
                FlowKind::UnassignedVariableRead,
                span,
                message,
                &[(v.unassigned, "declared without a value"), (at, "read here")],
                None,
            );
        }
    }

    // Checks at branches, after the run.

    fn branch_checks(&mut self, cx: &Cx) {
        let seen = std::mem::take(&mut *self.seen.borrow_mut());
        for (block, seen) in seen {
            let Term::Branch { on, test, then, otherwise } = &cx.body.blocks[block as usize].term else { continue };
            let witness = block | ON_BLOCK;
            let span = cx.body.blocks[block as usize].span;
            let v = seen.value;
            match test {
                Test::Truthy => {
                    if v.caught != NONE
                        && self.foreign_throw(cx, v.caught)
                        && exits_apart(cx.body, *then, *otherwise)
                        && completes(cx.body, *otherwise)
                    {
                        let name = self.name(cx, *on);
                        let message = format!(
                            "`{}` tells \"something was thrown\" by `{name}` being truthy: a thrown `null`, `0` or `''` takes the edge meant for \"nothing was thrown\"",
                            self.snippet(span)
                        );
                        self.add(
                            cx,
                            FlowKind::FalsyCaughtValue,
                            span,
                            message,
                            &[(v.caught, "the thrown value"), (witness, "tested for truthiness")],
                            Some("throw null".to_string()),
                        );
                    }
                    let kinds = [(v.null.min(v.undef), "`null`"), (v.empty, "`''`"), (v.zero, "`0`"), (v.r#false, "`false`")];
                    let present: Vec<&(u32, &str)> = kinds.iter().filter(|(w, _)| *w != NONE).collect();
                    // `null` against `false` means "no" twice; `''` or `0` is data a missing value hides.
                    let data = v.empty != NONE || v.zero != NONE;
                    if present.len() >= 2 && data && v.tag != TyTag::Bool && !reaches(cx.body, *otherwise, *then) {
                        let name = self.name(cx, *on);
                        let message = format!(
                            "`{}` treats {} and {} in `{name}` alike, and the code sets each on purpose",
                            self.snippet(span),
                            present[0].1,
                            present[1].1
                        );
                        let steps = [
                            (present[0].0, "set on purpose here"),
                            (present[1].0, "and this one here"),
                            (witness, "both take the falsy edge"),
                        ];
                        self.add(cx, FlowKind::MeaningfulFalsyConflation, span, message, &steps, None);
                    }
                }
                Test::In { .. } => {
                    let Some(object) = seen.object else { continue };
                    if object.json != NONE && object.object_test != NONE {
                        let message = format!(
                            "`{}` on a JSON value whose only guard is `typeof … === 'object'`: `in` throws on `null`",
                            self.snippet(span)
                        );
                        let steps = [
                            (object.json, "parsed from external JSON"),
                            (object.object_test, "`typeof null` is `'object'`"),
                            (witness, "`in` throws here"),
                        ];
                        self.add(cx, FlowKind::NullableGuardGapOnAny, span, message, &steps, Some("null".to_string()));
                    } else if object.tested != NONE && self.straight_from_absent(cx, object.tested, block) {
                        let message = format!(
                            "`{}` on a value this function's own test found `null` or `undefined` on this path",
                            self.snippet(span)
                        );
                        self.add(
                            cx,
                            FlowKind::NullDerefOnFeasiblePath,
                            span,
                            message,
                            &[(object.tested, "tested here"), (witness, "`in` throws here")],
                            None,
                        );
                    }
                }
                _ => {}
            }
        }
    }

    /// Something other than this function's own `throw new Error(…)` can reach the handler that
    /// received the value: a call nothing here knows, or a callback the caller passed.
    fn foreign_throw(&self, cx: &Cx, caught: u32) -> bool {
        if caught & ON_BLOCK != 0 {
            return true;
        }
        if !matches!(cx.body.ops.get(caught as usize), Some(Op::Catch { .. })) {
            return false;
        }
        let handler = self.op_block[caught as usize];
        cx.body.blocks.iter().filter(|b| b.unwind == Some(handler)).any(|b| {
            b.ops.clone().any(|at| match &cx.body.ops[at as usize] {
                Op::Call { callee: CalleeRef::Value(f), .. } if *f < Local::from(cx.body.params) => true,
                Op::Call { .. } => matches!(interp::resolve(cx, at), Target::Unknown),
                Op::Await { .. } => true,
                _ => false,
            })
        })
    }
}

/// Two keys name the same entry: the same local, or reads of the same field of the same local.
fn same_key(cx: &Cx, a: Local, b: Local) -> bool {
    if a == b {
        return true;
    }
    if let (Some(i), Some(j)) = (cx.defs[a as usize], cx.defs[b as usize])
        && let (Op::LoadOuter { slot: x, .. }, Op::LoadOuter { slot: y, .. }) = (&cx.body.ops[i as usize], &cx.body.ops[j as usize])
    {
        return x == y;
    }
    if let (Some(i), Some(j)) = (cx.defs[a as usize], cx.defs[b as usize])
        && let (Op::Const { value: Const::Number(x), .. }, Op::Const { value: Const::Number(y), .. }) =
            (&cx.body.ops[i as usize], &cx.body.ops[j as usize])
    {
        return representation::same_value_zero(*x, *y);
    }
    let field = |l: Local| match cx.defs[l as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::Load { base, key, .. }) => Some((*base, key.clone())),
        Some(Op::Const { value: Const::String(atom), .. }) => Some((Local::MAX, Key::Static(*atom))),
        _ => None,
    };
    field(a).is_some_and(|f| Some(f) == field(b))
}

/// A callee's summary, instantiated at the call `at`.
fn from_summary(summary: &Summary, at: u32, arg: impl Fn(usize) -> Option<AbsVal>, literal: impl Fn(Span) -> bool) -> AbsVal {
    let ret = &summary.ret;
    let mut v = match ret.origin {
        Origin::Fresh => AbsVal::new(ret.tag, FRESH),
        Origin::Param(i) => arg(usize::from(i)).unwrap_or(AbsVal::UNKNOWN),
        Origin::Outer => AbsVal::new(ret.tag, OUTER),
        _ => AbsVal::new(ret.tag, OTHER),
    };
    let mark = |set: Option<Span>| if set.is_some_and(&literal) { at } else { NONE };
    v.null = mark(ret.nullish.null);
    v.undef = mark(ret.nullish.undefined);
    v.empty = mark(ret.falsy.empty_string);
    v.zero = mark(ret.falsy.zero);
    v.r#false = mark(ret.falsy.r#false);
    v.bits |= RESOLVED;
    if v.null != NONE {
        v.presence = v.presence.join(Presence::from_tag(TyTag::Null).witness(Producer::Return, at));
    }
    if v.undef != NONE {
        v.presence = v.presence.join(Presence::from_tag(TyTag::Undefined).witness(Producer::Return, at));
    }
    v
}

/// The blocks reachable from `from` without a throw.
fn reach(body: &crate::model::FlowBody, from: BlockId) -> Vec<bool> {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![from];
    while let Some(b) = stack.pop() {
        if std::mem::replace(&mut seen[b as usize], true) {
            continue;
        }
        stack.extend(body.successors(b));
    }
    seen
}

fn reaches(body: &crate::model::FlowBody, from: BlockId, to: BlockId) -> bool {
    reach(body, from)[to as usize]
}

/// The two edges of a branch never meet again: the first leaves the function, or loops, on every path.
fn exits_apart(body: &crate::model::FlowBody, then: BlockId, otherwise: BlockId) -> bool {
    let from_then = reach(body, then);
    let from_otherwise = reach(body, otherwise);
    !from_then.iter().zip(&from_otherwise).any(|(a, b)| *a && *b)
}

/// Some path from `block` returns normally.
fn completes(body: &crate::model::FlowBody, block: BlockId) -> bool {
    reach(body, block).iter().enumerate().any(|(b, seen)| *seen && matches!(body.blocks[b].term, Term::Return(_)))
}

/// Propagate uses back to their definitions, including exceptional successors.
fn live_in(cx: &Cx, preds: &[Vec<BlockId>]) -> Vec<BTreeSet<Local>> {
    let body = cx.body;
    let mut live = vec![BTreeSet::new(); body.blocks.len()];
    let mut predecessors = preds.to_vec();
    for (i, b) in body.blocks.iter().enumerate() {
        if let Some(handler) = b.unwind {
            predecessors[handler as usize].push(i as BlockId);
        }
    }
    let mut queue: VecDeque<_> = body.order.iter().rev().map(|(b, _)| *b).collect();
    let mut queued = vec![true; body.blocks.len()];
    while let Some(block) = queue.pop_front() {
        let index = block as usize;
        queued[index] = false;
        let b = &body.blocks[index];
        let mut needed: BTreeSet<_> = body.successors(block).flat_map(|next| live[next as usize].iter().copied()).collect();
        match &b.term {
            Term::Branch { on, test, .. } => {
                needed.insert(*on);
                match test {
                    Test::Eq { other, .. } | Test::Compare(_, other) | Test::InstanceOf(other) | Test::In { key: other } => {
                        needed.insert(*other);
                    }
                    Test::Call(at) => needed.extend(body.ops[*at as usize].uses()),
                    _ => {}
                }
            }
            Term::Return(Some(l)) | Term::Throw(l) => {
                needed.insert(*l);
            }
            _ => {}
        }
        for at in b.ops.clone().rev() {
            let op = &body.ops[at as usize];
            if let Some(to) = op.defines()
                && !(matches!(op, Op::Copy { .. }) && cx.defs[to as usize].is_none() && body.locals[to as usize].name.is_none())
            {
                needed.remove(&to);
            }
            needed.extend(op.uses());
            if let Some(handler) = b.unwind {
                needed.extend(&live[handler as usize]);
            }
        }
        if needed != live[index] {
            live[index] = needed;
            for &pred in &predecessors[index] {
                if !std::mem::replace(&mut queued[pred as usize], true) {
                    queue.push_back(pred);
                }
            }
        }
    }
    live
}

fn initial(cx: &Cx, local: Local, handler: bool, forwarded: bool) -> AbsVal {
    let info = &cx.body.locals[local as usize];
    if local == cx.body.this() {
        return AbsVal::new(info.tag, OUTER);
    }
    let t = oracle(cx, info.span);
    let tag = if info.tag == TyTag::Unknown { t.map_or(info.tag, |t| t.tag) } else { info.tag };
    let mut v = AbsVal::new(tag, PARAM);
    v.params = Parameter::One(local);
    if handler && local == 0 {
        v.caught = ON_BLOCK;
    }
    if (forwarded || !cx.function.exported_as.is_empty() || cx.function.used_as_value || cx.function.inline)
        && tag == TyTag::String
        && t.is_none_or(|t| t.literals.is_empty())
    {
        v.bits |= EXTERNAL_KEY;
    }
    if let Some(t) = t {
        v.presence = Presence::typed(t, Producer::Parameter, ON_PARAM | local);
        if let Some(required) = t.tuple {
            v.elems = required;
            v.bits |= TUPLE;
        }
        if tag == TyTag::Map && t.index_element_nullable {
            v.bits |= STORED_UNDEFINED;
        }
    }
    v
}

impl Domain for ValueDomain<'_> {
    // The interpreter owns the CFG worklist. All of this domain's live values travel in Extra.
    type Value = ();
    type Extra = Extra;

    fn entry(&self, _: &Cx, _: Local) {}
    fn silent(&self) {}
    fn join(&self, _: &(), _: &()) {}

    fn join_extra(&self, into: &mut Extra, other: &Extra, widen: bool) {
        if other.unreachable {
            return;
        }
        if into.unreachable {
            *into = other.clone();
            return;
        }
        let initial = |l: &Local| self.initial.get(*l as usize).copied().unwrap_or(AbsVal::UNKNOWN);
        for (l, value) in &mut into.values {
            let old = *value;
            *value = old.join(other.values.get(l).unwrap_or(&initial(l)));
            if widen {
                value.num = old.num.widen(value.num);
            }
        }
        for (l, value) in &other.values {
            into.values.entry(*l).or_insert_with(|| initial(l).join(value));
        }
        into.guards.retain(|l, guards| {
            guards.retain(|g| other.impossible.contains(&(*l, g.when)) || other.guards.get(l).is_some_and(|s| s.contains(g)));
            !guards.is_empty()
        });
        for &(l, outcome) in &into.impossible {
            if let Some(guards) = other.guards.get(&l) {
                into.guards.entry(l).or_default().extend(guards.iter().filter(|g| g.when == outcome));
            }
        }
        into.impossible.retain(|e| other.impossible.contains(e));
        into.checked.retain(|key| other.checked.contains(key));
        into.validation.retain(|l, v| other.validation.get(l) == Some(v));
        into.eq.retain(|e| other.eq.contains(e));
        into.fields.retain_mut(|(base, key, value)| {
            let Some(other) = other.field(*base, key) else { return false };
            let old = *value;
            *value = old.join(&other);
            if widen {
                value.num = old.num.widen(value.num);
            }
            true
        });
        into.has.retain(|e| other.has.contains(e));
        into.min_len =
            into.min_len.iter().filter_map(|(l, n)| other.min_len.iter().find(|(o, _)| o == l).map(|(_, m)| (*l, (*n).min(*m)))).collect();
        into.below.retain(|e| other.below.contains(e));
        if into.last != other.last {
            into.last = NONE;
        }
    }

    fn transfer(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut State<Self>) {
        self.prepare(cx, at, state);
        let value = |l: Local, state: &State<Self>| self.value(cx, state, l);
        let span_is_declaration = |to: Local| {
            matches!(cx.body.ops.get(at as usize + 1), Some(Op::Copy { to: var, from }) if *from == to
                && cx.body.locals[*var as usize].name.is_some() && cx.body.locals[*var as usize].span == cx.body.spans[at as usize])
        };
        let result = match op {
            Op::Const { to, value: constant } => {
                let mut v = AbsVal::new(cx.body.locals[*to as usize].tag, OTHER);
                v.presence = v.presence.witness(Producer::Value, at);
                match constant {
                    Const::Null => v.null = at,
                    Const::Undefined if span_is_declaration(*to) => v.unassigned = at,
                    Const::Undefined if self.short.contains(&self.op_block[at as usize]) => v.tested = at,
                    Const::Undefined => v.undef = at,
                    Const::String(atom) => {
                        v.text = Text::exact(*atom);
                        if cx.atom(*atom).is_empty() {
                            v.empty = at;
                        }
                    }
                    Const::Number(n) => {
                        v.num = Num::constant(*n, at);
                        if *n == 0.0 {
                            v.zero = at;
                        }
                    }
                    Const::Bool(false) => v.r#false = at,
                    Const::Bool(true) | Const::BigInt(_) => {}
                }
                v
            }
            Op::Alloc { kind, .. } => match kind {
                AllocKind::Object => AbsVal::new(TyTag::PlainObject, FRESH | NORMAL_PROTOTYPE),
                AllocKind::Array => AbsVal { elems: 0, ..AbsVal::new(TyTag::Array, FRESH) },
                AllocKind::Class => AbsVal::new(TyTag::Function, FRESH),
                AllocKind::Regex(_) => AbsVal::new(TyTag::Regex, FRESH),
                AllocKind::Jsx => AbsVal::new(TyTag::OtherObject, FRESH),
            },
            Op::Copy { to, from } => {
                let v = value(*from, state);
                let mut guards = implications(cx, &state.extra, *from);
                if cx.body.locals[*to as usize].name.is_none() && cx.defs[*to as usize].is_none() {
                    guards.insert(Guard { op: at, when: true, holds: true, subject: *from });
                    // The other arm of an optional chain produces undefined. A truthy
                    // result therefore proves the receiver used on the live arm existed.
                    if let Some(i) = cx.defs[*from as usize]
                        && let Op::Load { base, ref key, .. } = cx.body.ops[i as usize]
                        && state.extra.eq.contains(&(*from, Place::Field(base, key.clone())))
                    {
                        guards.insert(Guard { op: i, when: true, holds: true, subject: base });
                    }
                }
                if cx.body.locals[*to as usize].name.is_none()
                    && cx.defs[*to as usize].is_none()
                    && let Some(previous) = state.extra.guards.get(to)
                {
                    guards.extend(previous.iter().filter(|g| !state.extra.impossible.contains(&(*to, g.when))));
                }
                let alias = state.extra.eq.iter().find(|(l, _)| l == from).map(|(_, p)| p.clone());
                let fields: Vec<_> = state.extra.fields.iter().filter(|(l, _, _)| l == from).cloned().collect();
                state.extra.forget(*to);
                if !guards.is_empty() {
                    state.extra.guards.insert(*to, guards);
                }
                for (_, key, f) in fields {
                    state.extra.set_field(*to, key, f);
                }
                state.extra.values.insert(*to, v);
                if to != from {
                    state.extra.eq.push((*to, Place::Local(*from)));
                    if let Some(place) = alias
                        && place != Place::Local(*to)
                    {
                        state.extra.eq.push((*to, place));
                    }
                }
                state.extra.last = at;
                return;
            }
            Op::Load { to, base, key } => {
                let loaded = match state.extra.field(*base, key) {
                    Some(v) => v,
                    None => self.load(cx, at, *base, key, state),
                };
                state.extra.forget(*to);
                state.extra.values.insert(*to, loaded);
                state.extra.eq.push((*to, Place::Field(*base, key.clone())));
                state.extra.last = at;
                return;
            }
            Op::Store { base, key, from } => {
                state.extra.forget_key(key);
                let f = value(*from, state);
                let mut b = value(*base, state);
                if b.bits & FRESH != 0 {
                    if matches!(f.tag, TyTag::Map | TyTag::Set | TyTag::BigInt) || f.bits & HOLDS_LOSSY != 0 {
                        b.bits |= HOLDS_LOSSY;
                        b.lossy_at = b.lossy_at.min(if f.lossy_at != NONE { f.lossy_at } else { at });
                    }
                    if matches!(key, Key::Static(k) if cx.atom(*k) == "toJSON") {
                        b.bits |= TO_JSON;
                    }
                    if f.undef != NONE || f.tested != NONE {
                        b.undef_field = b.undef_field.min(at);
                    }
                    if let (Key::Index(i), true) = (key, b.elems != NONE) {
                        if *i == b.elems {
                            b.elems = b.elems.saturating_add(1);
                        }
                        if *i > b.elems {
                            b.bits |= SPARSE;
                        }
                        b.bits &= !MAYBE_EMPTY;
                    }
                }
                if matches!(key, Key::Dynamic(_)) {
                    b.bits |= DICT;
                }
                if matches!(key,Key::Static(k) if cx.atom(*k) == "length") && b.is_list() {
                    let n = f.num.exact().unwrap_or_default() as u32;
                    let before = if b.elems == NONE { state.extra.min_len(*base) } else { b.elems };
                    b.elems = before.min(n);
                    b.bits |= MAYBE_EMPTY;
                    if n > before {
                        b.bits |= SPARSE;
                    }
                    state.extra.resize(*base, b);
                } else {
                    state.extra.set_field(*base, key.clone(), f);
                }
                state.extra.values.insert(*base, b);
                state.extra.last = at;
                return;
            }
            Op::Delete { base, key, .. } => {
                state.extra.forget_key(key);
                let mut b = value(*base, state);
                if b.is_list() {
                    let previous = if b.elems == NONE { state.extra.min_len(*base) } else { b.elems };
                    b.bits |= SPARSE;
                    b.elems = match key {
                        Key::Index(i) => previous.min(*i),
                        _ => 0,
                    };
                    state.extra.resize(*base, b);
                }
                state.extra.set_field(
                    *base,
                    key.clone(),
                    AbsVal {
                        absent: if b.is_list() { at } else { NONE },
                        presence: Presence::missing(Producer::Field, at),
                        ..AbsVal::new(TyTag::Undefined, OTHER)
                    },
                );
                AbsVal::new(TyTag::Bool, OTHER)
            }
            Op::LoadOuter { slot, .. } => match slot {
                Slot::Global(name) => AbsVal { host: text::global(cx.atom(*name)), ..AbsVal::new(TyTag::Unknown, OUTER) },
                Slot::Module(name) => match self.info.literals.get(cx.atom(*name)) {
                    Some(tag) => AbsVal { module: at, ..AbsVal::new(*tag, OUTER) },
                    None => AbsVal::new(TyTag::Unknown, OUTER),
                },
                _ => AbsVal::new(TyTag::Unknown, OUTER),
            },
            Op::StoreOuter { .. } => {
                state.extra.last = at;
                return;
            }
            Op::Unary { op: unary, a, .. } => {
                let v = value(*a, state);
                match unary {
                    UnOp::Not => AbsVal::new(TyTag::Bool, OTHER),
                    UnOp::Neg => AbsVal { num: v.num.negate(), ..AbsVal::new(TyTag::Number, OTHER) },
                    UnOp::Plus => {
                        let converted = self.coerce(cx, state, *a, Parser::Number, at);
                        self.coercion_effects(cx, state, *a, Parser::Number);
                        let num = if let Some(n) = converted {
                            n
                        } else if v.num.known || v.tag == TyTag::Number {
                            v.num
                        } else if v.text.exact != NONE {
                            Num::constant(Parser::Number.parse(cx.atom(v.text.exact)).value, at)
                        } else if v.is_text() {
                            Num::parsed(at, false)
                        } else {
                            Num::UNKNOWN
                        };
                        AbsVal { num, ..AbsVal::new(TyTag::Number, OTHER) }
                    }
                    UnOp::BitNot => AbsVal { num: v.num.integer(true), ..AbsVal::new(TyTag::Number, OTHER) },
                    UnOp::TypeOf => AbsVal::new(TyTag::String, OTHER),
                    UnOp::Void => AbsVal { undef: at, ..AbsVal::new(TyTag::Undefined, OTHER) },
                }
            }
            Op::Binary { op: binary, a, b, .. } => self.binary(*binary, value(*a, state), value(*b, state)),
            Op::Concat { parts, .. } => {
                let mut text = Text::NOTHING;
                let mut holes = 0;
                for part in parts {
                    if let crate::model::Piece::Hole(h) = part {
                        holes += 1;
                        let v = value(*h, state);
                        text.kinds |= v.text.kinds;
                        text.source = text.source.min(v.text.source);
                    }
                }
                if let ([crate::model::Piece::Text(atom)], 0) = (parts.as_slice(), holes) {
                    text.exact = *atom;
                }
                // A literal part outside identifier characters (`${os} ${arch}`) rules out
                // every name on `Object.prototype`.
                text.checked = parts.iter().any(|part| {
                    matches!(part, crate::model::Piece::Text(atom) if cx.atom(*atom).chars().any(|c| !(c.is_alphanumeric() || c == '_' || c == '$')))
                });
                AbsVal { text, ..AbsVal::new(TyTag::String, OTHER) }
            }
            Op::Spread { to, from, shallow } => {
                let f = value(*from, state);
                let mut t = value(*to, state);
                if *shallow {
                    t.bits |= f.bits & (HOLDS_LOSSY | TO_JSON);
                    t.lossy_at = t.lossy_at.min(f.lossy_at);
                    if f.params != Parameter::None || f.bits & OUTER != 0 {
                        t.kept = t.kept.min(at);
                    }
                    if f.undef_field != NONE {
                        t.undef_field = t.undef_field.min(f.undef_field);
                    }
                } else {
                    t.elems = if t.elems != NONE && f.elems != NONE { t.elems + f.elems } else { NONE };
                    t.params = t.params.join(f.params);
                    t.bits = if t.maybe_empty() && f.maybe_empty() { t.bits | MAYBE_EMPTY } else { t.bits & !MAYBE_EMPTY };
                    t.key_of = if t.elems == NONE { f.key_of } else { NONE };
                }
                state.extra.values.insert(*to, t);
                state.extra.last = at;
                return;
            }
            Op::Await { of, .. } => {
                let v = value(*of, state);
                let tag = if v.tag == TyTag::Promise { TyTag::Unknown } else { v.tag };
                let mut result = AbsVal { tag, ..v }.typed(cx, at, Producer::Fulfillment);
                if v.tag == TyTag::Promise {
                    for (witness, tag) in [(v.null, TyTag::Null), (v.undef, TyTag::Undefined)] {
                        if witness != NONE {
                            result.presence = result.presence.join(Presence::from_tag(tag).witness(Producer::Fulfillment, at));
                        }
                    }
                }
                result
            }
            Op::Yield { .. } => AbsVal::new(TyTag::Unknown, OTHER),
            Op::Iterate { of, keys, .. } => {
                let v = value(*of, state);
                if *keys {
                    AbsVal { key_of: *of, ..AbsVal::new(TyTag::String, OTHER) }
                } else if v.key_of != NONE {
                    AbsVal { key_of: v.key_of, ..AbsVal::new(TyTag::String, OTHER) }
                } else if v.text.split != NONE {
                    AbsVal { text: Text { split: NONE, ..v.text.derived() }, ..AbsVal::new(TyTag::String, OTHER) }
                } else {
                    AbsVal { json: v.json, ..AbsVal::new(TyTag::Unknown, OTHER | if v.bits & PARAM != 0 { EXTERNAL_KEY } else { 0 }) }
                }
            }
            Op::Closure { function, .. } => AbsVal { closure: Some(*function), ..AbsVal::new(TyTag::Function, FRESH) },
            Op::Assert { from, claim, .. } => {
                let mut v = value(*from, state);
                let concrete = v.presence.at != NONE
                    && (v.null != NONE || v.undef != NONE)
                    && (v.presence.source != Producer::Return || matches!(v.tag, TyTag::Null | TyTag::Undefined))
                    || v.presence.source == Producer::Return
                        && v.presence.at != NONE
                        && missing_argument(&self.info.callers, cx, v.presence.at).is_some();
                if !concrete && !matches!(claim, Claim::Satisfies | Claim::Const) {
                    v.clear_absent();
                }
                // `key as keyof typeof table`: the author claims which keys it can be.
                v.text.checked |= matches!(claim, Claim::As(_));
                // `xs as [Item]`: the author claims the elements are there.
                let span = cx.body.spans[at as usize];
                let written = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
                if matches!(claim, Claim::As(_)) && written.rsplit_once(" as ").is_some_and(|(_, ty)| ty.trim_start().starts_with('[')) {
                    v.bits &= !MAYBE_EMPTY;
                    v.elems = NONE;
                    v.absent = NONE;
                }
                // A cast names a type; what the domain already proved (`Object.create(null)`) stays.
                if let Claim::As(tag) = claim
                    && *tag != TyTag::Unknown
                    && v.tag == TyTag::Unknown
                {
                    v.tag = *tag;
                }
                v
            }
            Op::Catch { .. } => AbsVal { caught: at, ..AbsVal::new(TyTag::Unknown, OTHER) },
            Op::Call { .. } => self.call_value(cx, state, at),
        };
        if let Some(to) = op.defines() {
            state.extra.forget(to);
            if matches!(op, Op::Const { value: Const::Undefined | Const::Null | Const::Bool(false), .. }) {
                state.extra.impossible.insert((to, true));
            }
            if let Op::Unary { op: UnOp::Not, a, .. } = op {
                let inverted: BTreeSet<_> = implications(cx, &state.extra, *a).into_iter().map(|g| Guard { when: !g.when, ..g }).collect();
                if !inverted.is_empty() {
                    state.extra.guards.insert(to, inverted);
                }
            }
            state.extra.values.insert(to, result);
        }
        state.extra.last = at;
    }

    fn call(&mut self, cx: &Cx, at: u32, op: &Op, target: &Target, state: &mut State<Self>) {
        let Op::Call { to, .. } = op else { return };
        self.prepare(cx, at, state);
        let result = self.call_value(cx, state, at);
        if let Op::Call { args, .. } = op
            && let Some(arg) = args.first()
        {
            match named(cx, at) {
                Named::Global("Number" | "isFinite" | "isNaN") => self.coercion_effects(cx, state, arg.value, Parser::Number),
                Named::Global("parseFloat" | "parseInt") | Named::Namespace("Number", "parseFloat" | "parseInt") => {
                    self.coercion_effects(cx, state, arg.value, Parser::Float)
                }
                _ => {}
            }
        }
        self.call_effects(cx, at, target, state);
        if let Op::Call { args, .. } = op
            && let Some(arg) = args.first()
            && let Target::Function { id, .. } = target
            && *id < cx.program.calls.functions.len()
            && let Some(ret) = cx.program.function(*id).returns.as_deref()
            && ret
                .strip_prefix("asserts")
                .is_some_and(|name| Some(name) == cx.program.function(*id).params.first().and_then(|param| param.name.as_deref()))
        {
            if cx.defs[arg.value as usize].is_some_and(|i| {
                matches!(cx.body.ops[i as usize], Op::Const { value: Const::Bool(false) | Const::Null | Const::Undefined, .. })
            }) {
                state.extra.unreachable = true;
            } else {
                self.narrow(cx, arg.value, &Test::Truthy, true, state);
            }
        }
        state.extra.forget(*to);
        state.extra.values.insert(*to, result);
        state.extra.last = at;
    }

    fn escape(&self, cx: &Cx, state: &mut State<Self>, value: Local) {
        let mut v = self.value(cx, state, value);
        if v.elems != NONE || v.bits & MAYBE_EMPTY != 0 {
            v.elems = NONE;
            v.bits |= MAYBE_EMPTY;
            state.extra.resize(value, v);
        } else {
            state.extra.invalidate_length(value);
        }
        state.extra.fields.retain(|(b, _, _)| *b != value);
        if v.tag == TyTag::Map {
            let aliases = state.extra.aliases(value);
            state.extra.has.retain(|(m, _)| !aliases.contains(m));
        }
    }

    fn clobber(&self, cx: &Cx, state: &mut State<Self>, effects: Effects) {
        if effects.only(Effects::CLOBBERS) == Effects::NONE {
            return;
        }
        state.extra.forget_fields();
        if effects.has(Effects::EPOCH_AWAIT) {
            let escaped =
                |l: Local| cx.body.locals[l as usize].captured || self.known(state, l).is_some_and(|v| v.bits & (PARAM | OUTER) != 0);
            let lists: Vec<_> = state
                .extra
                .min_len
                .iter()
                .map(|(l, _)| *l)
                .chain(state.extra.has.iter().map(|(l, _)| *l))
                .filter(|&l| escaped(l))
                .collect();
            for list in lists {
                self.escape(cx, state, list);
            }
        }
        if effects.has(Effects::WRITES_SLOT) || effects.has(Effects::EPOCH_AWAIT) {
            for (local, info) in cx.body.locals.iter().enumerate() {
                if info.captured && local >= usize::from(cx.body.params) {
                    state.extra.forget(local as Local);
                    state.extra.values.insert(local as Local, AbsVal::new(info.tag, OTHER));
                }
            }
        }
    }

    fn narrow(&self, cx: &Cx, on: Local, test: &Test, holds: bool, state: &mut State<Self>) {
        if *test == Test::Truthy {
            for g in implications(cx, &state.extra, on).into_iter().filter(|g| g.when == holds) {
                match cx.body.ops[g.op as usize] {
                    Op::Load { base, .. } if g.holds && base == g.subject => {
                        let mut receiver = self.value(cx, state, base);
                        receiver.clear_absent();
                        state.extra.values.insert(base, receiver);
                    }
                    Op::Load { base, ref key, .. } if g.holds && state.extra.eq.contains(&(g.subject, Place::Field(base, key.clone()))) => {
                        let mut v = self.value(cx, state, g.subject);
                        v.clear_falsy();
                        state.extra.set_field(base, key.clone(), v);
                        let mut receiver = self.value(cx, state, base);
                        receiver.clear_absent();
                        state.extra.values.insert(base, receiver);
                    }
                    Op::Copy { .. } if g.holds => {
                        let mut v = self.value(cx, state, g.subject);
                        v.clear_falsy();
                        state.extra.values.insert(g.subject, v);
                    }
                    Op::Call { .. } => self.narrow(cx, g.subject, &Test::Call(g.op), g.holds, state),
                    Op::Binary { to, .. } => {
                        if let Some((subject, comparison, eq)) = absence_comparison(cx, to) {
                            self.narrow(cx, subject, &comparison, g.holds == eq, state);
                        }
                    }
                    _ => {}
                }
            }
            if let Some(operand) = truthiness_of(cx, on)
                && operand != on
            {
                self.narrow(cx, operand, test, holds, state);
            }
            for (to, place) in &state.extra.eq {
                if *place == Place::Local(on) && cx.body.locals[*to as usize].name.is_none() && cx.defs[*to as usize].is_none() {
                    state.extra.impossible.insert((*to, !holds));
                }
            }
        }
        if let Test::Call(at) = test {
            self.validation(cx, *at, holds, state);
        }
        let v = self.value(cx, state, on);
        let block = self.branch(cx, on, test, state);
        if holds && let Some(block) = block {
            let object = if let Test::In { .. } = test { Some(v) } else { None };
            // The value tested is `on`; for `key in object` the object is `on` too.
            self.seen.borrow_mut().insert(block, Seen { value: v, object });
        }
        let witness = block.map_or(NONE, |b| b | ON_BLOCK);
        let narrowed = self.narrowed(cx, v, test, holds, witness, state);
        self.narrow_facts(cx, on, test, holds, &v, state);
        state.extra.values.insert(on, narrowed);
        // The places `on` was read from, and the locals copied from it, hold the same value.
        let places: Vec<Place> = state.extra.eq.iter().filter(|(l, _)| *l == on).map(|(_, p)| p.clone()).collect();
        let copies: Vec<Local> = state.extra.eq.iter().filter(|(_, p)| *p == Place::Local(on)).map(|(l, _)| *l).collect();
        for place in places {
            match place {
                Place::Local(l) => {
                    let n = self.narrowed(cx, self.value(cx, state, l), test, holds, witness, state);
                    state.extra.values.insert(l, n);
                }
                Place::Field(base, key) => {
                    state.extra.set_field(base, key, narrowed);
                    if *test == Test::Truthy && holds {
                        let mut receiver = self.value(cx, state, base);
                        receiver.clear_absent();
                        state.extra.values.insert(base, receiver);
                    }
                }
            }
        }
        for l in copies {
            let n = self.narrowed(cx, self.value(cx, state, l), test, holds, witness, state);
            state.extra.values.insert(l, n);
        }
        // `a < b` narrows `b` too.
        if let Test::Compare(cmp, other) = test {
            let o = self.value(cx, state, *other);
            if let Some(bound) = v.num.exact() {
                state.extra.values.insert(*other, AbsVal { num: o.num.narrow(numeric::mirror(*cmp), bound, holds), ..o });
            }
        }
    }

    fn report(&mut self, cx: &Cx, at: u32, op: &Op, state: &State<Self>) {
        if state.extra.unreachable {
            return;
        }
        match op {
            Op::Load { to, base, key } => {
                self.deref(cx, at, *base, state);
                let b = self.value(cx, state, *base);
                if b.text.split != NONE {
                    let index = match key {
                        Key::Index(k) => Some(*k),
                        Key::Dynamic(i) => {
                            self.value(cx, state, *i).num.exact().filter(|n| *n >= 1.0 && n.fract() == 0.0).map(|n| n as u32)
                        }
                        Key::Static(_) => None,
                    };
                    if let Some(k) = index.filter(|k| *k >= 1) {
                        self.split_read(cx, at, *base, &b, SplitRead::Index(k), *to);
                    }
                }
                if let Key::Dynamic(k) = key {
                    self.lookup(cx, at, *base, *k, Some(*to), state);
                }
            }
            Op::Store { base, key, from } => {
                self.deref(cx, at, *base, state);
                // Installing a handler or a patched method (`ws.onclose = done`) is what the
                // object is handed over for.
                if self.value(cx, state, *from).tag != TyTag::Function {
                    self.mutation(cx, at, *base, Change::Field("writes a field of", key), state);
                }
            }
            Op::Delete { base, key, .. } => {
                self.deref(cx, at, *base, state);
                self.mutation(cx, at, *base, Change::Field("deletes a field of", key), state);
            }
            Op::Call { .. } => self.check_call(cx, at, state),
            Op::Iterate { of, keys: false, .. } => self.deref(cx, at, *of, state),
            Op::Spread { from, shallow: false, .. } => self.deref(cx, at, *from, state),
            Op::Spread { to, from, shallow: true } => {
                self.error_copy(cx, at, *from, state);
                if self.value(cx, state, *to).kept != NONE {
                    self.override_check(cx, at, *to, vec![*from], state);
                }
            }
            Op::Binary { to, op: binary, a, b } if is_arith(*binary) => self.accumulate(cx, at, *a, *b, *to, state),
            _ => {}
        }
    }
}

impl ValueDomain<'_> {
    fn load(&self, cx: &Cx, at: u32, base: Local, key: &Key, state: &State<Self>) -> AbsVal {
        let b = self.value(cx, state, base);
        let name = match key {
            Key::Static(atom) => Some(cx.atom(*atom)),
            _ => None,
        };
        let mut v = AbsVal::new(TyTag::Unknown, b.bits & (FRESH | PARAM | OUTER | OTHER));
        if b.bits & FRESH != 0 {
            v.bits = (v.bits & !FRESH) | OTHER;
        }
        v.module = b.module;
        v.json = b.json;
        if name == Some("length") {
            let at_least = if b.elems != NONE { b.elems.max(state.extra.min_len(base)) } else { state.extra.min_len(base) };
            let mut num = Num::count(at);
            num.lo = f64::from(at_least);
            return AbsVal { num, len_of: base, ..AbsVal::new(TyTag::Number, OTHER) };
        }
        let (host, kinds) = text::field(b.host, name);
        v.host = host;
        if kinds != 0 {
            v.text = Text::external(kinds, at);
            v.tag = TyTag::String;
        }
        let index = matches!(key, Key::Index(_) | Key::Dynamic(_));
        if index && b.text.split != NONE {
            v.text = Text { split: NONE, ..b.text.derived() };
            v.tag = TyTag::String;
        }
        if index && b.key_of != NONE {
            v.key_of = b.key_of;
            v.tag = TyTag::String;
        }
        if b.tag == TyTag::Error && matches!(name, Some("message" | "stack")) {
            v.tag = TyTag::String;
        }
        let span = cx.body.spans[at as usize];
        // A computed call has one span for both the synthetic method load and the call.
        if self.computed.contains(&at) {
            if let Some((_, method)) = cx.facts.oracle_types.range((span.start, span.start)..(span.start, span.end)).next_back() {
                v.tag = method.tag;
                if !cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|call| call.optional_call) {
                    v.presence = Presence::typed(method, Producer::Field, at);
                }
            }
            return v;
        }
        let getter = cx.facts.oracle_types.get(&(span.start, span.end)).and_then(|t| t.callee);
        v = v.typed(cx, at, if getter.is_some() { Producer::Getter } else { Producer::Field });
        if b.dom == Dom::TextNode && name == Some("nodeValue") && oracle(cx, span).is_some_and(|ty| ty.bundled) {
            v.presence.exclude(true, false);
        }
        if let Some(id) = getter.and_then(|d| crate::front::oracle::implementation(cx.program, d)) {
            let (file, index) = cx.program.calls.functions[id];
            let facts = &cx.program.files[file];
            if let Some(body) = &facts.flows[index]
                && body.order.iter().any(|(b, _)| matches!(body.blocks[*b as usize].term, Term::Return(None)))
            {
                v.presence = v.presence.join(Presence::from_tag(TyTag::Undefined).witness(Producer::Getter, at));
            }
        }
        if index {
            if v.presence.may_be_undefined() && super::presence::initialized_entry(cx, base, key).is_some() {
                v.presence.exclude(true, true);
                return v;
            }
            let may_miss = self.may_be_missing(cx, base, &b, key, state);
            if may_miss || v.presence.may_be_undefined() && !self.bounded(cx, base, &b, key, state) {
                v.absent = at;
            } else if self.bounded(cx, base, &b, key, state) {
                v.presence.exclude(false, true);
            }
        }
        v
    }

    /// Reading `base[key]` can find nothing: the list may be empty and no test proves the index in
    /// range, or the string may be `''`.
    fn may_be_missing(&self, cx: &Cx, base: Local, b: &AbsVal, key: &Key, state: &State<Self>) -> bool {
        if b.is_text() && b.text.split == NONE {
            return b.empty != NONE && !(matches!(key, Key::Index(0)) && state.extra.min_len(base) > 0);
        }
        (b.maybe_empty() || b.bits & (TUPLE | SPARSE) != 0) && !self.bounded(cx, base, b, key, state)
    }

    fn bounded(&self, cx: &Cx, base: Local, b: &AbsVal, key: &Key, state: &State<Self>) -> bool {
        if let Key::Dynamic(i) = key
            && state.extra.checked.contains(&(base, *i))
        {
            return true;
        }
        let at_least = state.extra.min_len(base).max(if b.elems == NONE { 0 } else { b.elems });
        let at_least = if b.bits & SPARSE != 0 { if b.elems == NONE { 0 } else { b.elems } } else { at_least };
        match key {
            Key::Index(k) => *k < at_least,
            Key::Dynamic(i) => {
                if b.bits & SPARSE == 0 && state.extra.below.contains(&(*i, base)) {
                    return true;
                }
                let iv = self.value(cx, state, *i);
                if iv.len_of == base && iv.len_off >= 1 && iv.len_off as u32 <= at_least {
                    return true;
                }
                iv.num.exact().is_some_and(|n| n.fract() == 0.0 && n >= 0.0 && n < f64::from(at_least))
            }
            Key::Static(_) => false,
        }
    }

    fn binary(&self, op: BinOp, a: AbsVal, b: AbsVal) -> AbsVal {
        let number = |num: Num| AbsVal { num, ..AbsVal::new(TyTag::Number, OTHER) };
        match op {
            BinOp::Add if a.is_text() || b.is_text() => {
                let text = Text { kinds: a.text.kinds | b.text.kinds, source: a.text.source.min(b.text.source), ..Text::NOTHING };
                AbsVal { text, ..AbsVal::new(TyTag::String, OTHER) }
            }
            BinOp::Add | BinOp::Sub => {
                let arith = if op == BinOp::Add { Arith::Add } else { Arith::Sub };
                let mut v = number(a.num.arith(arith, b.num));
                if a.len_of != NONE
                    && let Some(c) = b.num.exact().filter(|c| c.fract() == 0.0 && c.abs() < 1024.0)
                {
                    v.len_of = a.len_of;
                    v.len_off = a.len_off + if op == BinOp::Sub { c as i32 } else { -(c as i32) };
                }
                if a.tag != TyTag::Number && !a.num.known || b.tag != TyTag::Number && !b.num.known {
                    v.tag = TyTag::Unknown;
                }
                v
            }
            BinOp::Mul => number(a.num.arith(Arith::Mul, b.num)),
            BinOp::Div | BinOp::Rem | BinOp::Exp => number(Num { nan: a.num.nan.min(b.num.nan), ..Num::UNKNOWN }),
            BinOp::BitOr | BinOp::BitAnd | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::UShr => {
                let zero = |v: &AbsVal| v.num.exact() == Some(0.0);
                let kept = if zero(&b) {
                    a.num
                } else if zero(&a) {
                    b.num
                } else {
                    Num::UNKNOWN
                };
                number(kept.integer(true))
            }
            _ => AbsVal::new(TyTag::Bool, OTHER),
        }
    }
}

fn is_arith(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Exp)
}

/// A helper gets an external key when an entry point forwards the actual argument
/// unchanged. Follow only direct, unconditional forwarding, before any guard or write.
fn forward_keys(program: &Program, infos: &mut [FileInfo]) {
    let mut edges = HashMap::<_, Vec<_>>::new();
    let mut work = Vec::new();
    for (id, &(file, index)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[file];
        let function = &facts.functions[index];
        let Some(body) = &facts.flows[index] else { continue };
        if body.params == 0 || body.opaque || body.blocks.is_empty() {
            continue;
        }
        for (_, op) in body.block_ops(0) {
            if let Op::Call { callee: CalleeRef::Site(site), args, .. } = op
                && let Some(target) = program.calls.targets[id][*site as usize]
            {
                for (i, arg) in args.iter().take_while(|a| !a.spread).enumerate() {
                    if arg.value >= body.this() {
                        continue;
                    }
                    let input = &body.locals[arg.value as usize];
                    let ty = facts.oracle_types.get(&(input.span.start, input.span.end));
                    if ty.is_some_and(|ty| !ty.literals.is_empty()) {
                        continue;
                    }
                    let from = (id, arg.value);
                    edges.entry(from).or_default().push((target, i as Local));
                    if (!function.exported_as.is_empty() || function.used_as_value || function.inline)
                        && (input.tag == TyTag::String || ty.is_some_and(|t| t.tag == TyTag::String))
                    {
                        work.push(from);
                    }
                }
            }
            if matches!(op, Op::Call { .. } | Op::Await { .. } | Op::Yield { .. }) || op.defines().is_some_and(|l| l < body.this()) {
                break;
            }
        }
    }
    while let Some(from) = work.pop() {
        for &(id, param) in edges.get(&from).into_iter().flatten() {
            if infos[program.calls.functions[id].0].forwarded.insert((id, param)) {
                work.push((id, param));
            }
        }
    }
}

/// Every finding of Engine 1 in the program, in function order.
pub fn findings(program: &Program) -> Vec<FlowFinding> {
    let mut infos: Vec<FileInfo> = program.files.iter().map(|f| FileInfo::new(program, f)).collect();
    forward_keys(program, &mut infos);
    for (caller, targets) in program.calls.targets.iter().enumerate() {
        for (site, target) in targets.iter().enumerate() {
            if let Some(target) = *target {
                let (file, _) = program.calls.functions[target];
                infos[file].callers.record(program, caller, site, target);
            }
        }
    }
    let per: Vec<(Vec<FlowFinding>, Vec<ParamMutation>)> =
        (0..program.calls.functions.len()).into_par_iter().map(|id| function(program, &infos, id)).collect();
    let mut out = Vec::new();
    let mut mutations = Vec::new();
    for (found, changed) in per {
        out.extend(found);
        mutations.extend(changed);
    }
    out.extend(alias::findings(program, &infos, mutations));
    out
}

fn function(program: &Program, infos: &[FileInfo], id: FunctionId) -> (Vec<FlowFinding>, Vec<ParamMutation>) {
    let (file, _) = program.calls.functions[id];
    if program.files[file].kind != FileKind::Source {
        return (Vec::new(), Vec::new());
    }
    let Some(cx) = Cx::new(program, &program.summaries, id) else { return (Vec::new(), Vec::new()) };
    if cx.body.opaque {
        return (Vec::new(), Vec::new());
    }
    let mut domain = ValueDomain::new(program, &infos[file], &cx);
    let outcome = interp::run(&cx, &mut domain, true);
    if outcome.truncated {
        return (Vec::new(), Vec::new());
    }
    domain.branch_checks(&cx);
    shape::check(&mut domain, &cx);
    (domain.found.into_values().collect(), domain.mutations)
}
