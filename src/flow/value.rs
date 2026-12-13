//! Engine 1, values: per local, which `null`, `undefined` and falsy values reach it and from where,
//! whether the function's own test or an element read can leave it absent, where the object was
//! allocated (here, a parameter, a module-level literal, a thrown value), its number interval and
//! its text grammar. Each finding comes with the path that proves it: the op or test that produced
//! the fault's value, and the op where the fault happens.

mod alias;
mod shape;

use super::interp::{self, Cx, Domain, State, Target};
use super::numeric::{self, Arith, NONE, Num};
use super::text::{self, Host, SplitRead, Text};
use crate::finding::{Span, TraceStep};
use crate::model::{
    AllocKind, BinOp, BlockId, Callee, CalleeRef, Claim, Cmp, Const, DeclKind, Effects, FileFacts, FileKind, FlowFinding, FlowKind,
    FunctionId, Init, Key, Local, Op, OracleType, Origin, Program, Slot, Summary, Term, Test, Trace, TyTag, UnOp,
};
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

/// A witness that is a branch's test rather than an op: the block's index with this bit set.
const ON_BLOCK: u32 = 1 << 31;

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

/// What the domain knows about one value. Every witness is an op index, or a block with `ON_BLOCK`,
/// or `NONE`; a join keeps a witness either side has, so each one is a path that exists.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AbsVal {
    pub tag: TyTag,
    pub bits: u16,
    pub host: Host,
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
    /// Bit `i`: parameter `i` itself.
    pub params: u8,
    pub num: Num,
    pub text: Text,
}

impl AbsVal {
    const UNKNOWN: AbsVal = AbsVal {
        tag: TyTag::Unknown,
        bits: OTHER,
        host: Host::None,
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
        params: 0,
        num: Num::UNKNOWN,
        text: Text::NOTHING,
    };

    /// A value the domain computed, of origin `bits`.
    fn new(tag: TyTag, bits: u16) -> AbsVal {
        AbsVal { tag, bits: bits | RESOLVED, ..AbsVal::UNKNOWN }
    }

    fn join(&self, b: &AbsVal) -> AbsVal {
        let same = |x: u32, y: u32| if x == y { x } else { NONE };
        AbsVal {
            tag: if self.tag == b.tag { self.tag } else { TyTag::Unknown },
            bits: self.bits | b.bits,
            host: if self.host == b.host { self.host } else { Host::None },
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
            params: self.params | b.params,
            num: self.num.join(b.num),
            text: self.text.join(b.text),
        }
    }

    /// It holds `null` or `undefined` on no path this domain witnessed.
    fn clear_absent(&mut self) {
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

    /// With the tag the checker infers for the op at `at`, where the syntax named none.
    fn typed(mut self, cx: &Cx, at: u32) -> AbsVal {
        if self.tag == TyTag::Unknown
            && let Some(t) = oracle(cx, cx.body.spans[at as usize])
        {
            self.tag = oracle_tag(t);
        }
        self
    }
}

/// What the checker infers for `span`, when it says something: `any`, `unknown` and `never` claim nothing.
fn oracle<'c>(cx: &Cx<'c>, span: Span) -> Option<&'c OracleType> {
    cx.facts.oracle_types.get(&(span.start, span.end)).filter(|t| !(t.is_any || t.is_unknown || t.is_never))
}

/// The tag of `t`, except that a union of string literals is a closed set of keys, not outside text.
fn oracle_tag(t: &OracleType) -> TyTag {
    if t.tag == TyTag::String && !t.literals.is_empty() { TyTag::Unknown } else { t.tag }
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

/// Facts about more than one local. Each list is bounded; a join keeps what both sides hold.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Extra {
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

const MAX_FACTS: usize = 16;

impl Extra {
    fn min_len(&self, list: Local) -> u32 {
        self.min_len.iter().find(|(l, _)| *l == list).map_or(0, |(_, n)| *n)
    }

    fn set_min_len(&mut self, list: Local, n: u32) {
        self.min_len.retain(|(l, _)| *l != list);
        if n > 0 && self.min_len.len() < MAX_FACTS {
            self.min_len.push((list, n));
        }
    }

    fn field(&self, base: Local, key: &Key) -> Option<AbsVal> {
        self.fields.iter().find(|(b, k, _)| *b == base && k == key).map(|(_, _, v)| *v)
    }

    fn set_field(&mut self, base: Local, key: Key, value: AbsVal) {
        self.fields.retain(|(b, k, _)| !(*b == base && *k == key));
        if self.fields.len() < MAX_FACTS {
            self.fields.push((base, key, value));
        }
    }

    /// `local` gets a new value: every fact about its old one goes.
    fn forget(&mut self, local: Local) {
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

    fn forget_fields(&mut self) {
        self.fields.clear();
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
        FileInfo { literals, handlers: handlers(program, facts), exported_classes }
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

/// `local` holds `f(x, …)` with `x` a named local: `x` and the call.
fn predicate_of(cx: &Cx, local: Local) -> Option<(Local, u32)> {
    let at = cx.defs[local as usize]?;
    let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return None };
    let first = args.first().filter(|a| !a.spread)?.value;
    cx.body.locals[first as usize].name.is_some().then_some((first, at))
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
    /// The function's first parameter is a thrown value.
    handler: bool,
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
            text,
            op_block,
            preds,
            branches_on,
            short,
            error_copied,
            rested,
            handler: info.handlers.contains(&index),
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
        self.value_at(cx, state, local, 0)
    }

    fn value_at(&self, cx: &Cx, state: &State<Self>, local: Local, depth: u32) -> AbsVal {
        let v = state.locals[local as usize];
        if v.bits & RESOLVED != 0 || depth > 12 {
            return v;
        }
        match cx.defs[local as usize] {
            Some(at) if matches!(cx.body.ops[at as usize], Op::Call { .. }) => self.call_value(cx, state, at, depth + 1),
            _ => v,
        }
    }

    fn snippet(&self, span: Span) -> String {
        let text = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let line = text.lines().next().unwrap_or("").trim();
        if line.chars().count() > 48 { format!("{}…", line.chars().take(47).collect::<String>()) } else { line.to_string() }
    }

    fn witness_span(cx: &Cx, witness: u32) -> Span {
        if witness & ON_BLOCK != 0 { cx.body.blocks[(witness & !ON_BLOCK) as usize].span } else { cx.body.spans[witness as usize] }
    }

    fn add(&mut self, cx: &Cx, kind: FlowKind, span: Span, mut message: String, steps: &[(u32, &str)], input: Option<String>) {
        if let Some(input) = &input {
            message.push_str(&format!(" (breaks on `{input}`)"));
        }
        let path = &cx.facts.path;
        let mut trace: Vec<TraceStep> = steps
            .iter()
            .filter(|(w, _)| *w != NONE)
            .map(|(w, note)| TraceStep { path: path.clone(), span: Self::witness_span(cx, *w), note: (*note).to_string() })
            .collect();
        trace.truncate(Trace::MAX_STEPS);
        self.found.entry((kind, span.start)).or_insert(FlowFinding {
            kind,
            function: cx.id,
            span,
            message,
            trace: Trace { steps: trace, input },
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

    /// What the call at `at` returns, from its callee's summary or the platform's semantics; for a
    /// call the interpreter does not resolve, of the type the checker infers where the syntax names none.
    fn call_value(&self, cx: &Cx, state: &State<Self>, at: u32, depth: u32) -> AbsVal {
        let v = self.syntax_call_value(cx, state, at, depth);
        // A callee's summary says what its result is; the checker's type of a `Record` it builds is no more.
        if matches!(interp::resolve(cx, at), Target::Function { .. }) { v } else { v.typed(cx, at) }
    }

    fn syntax_call_value(&self, cx: &Cx, state: &State<Self>, at: u32, depth: u32) -> AbsVal {
        let Op::Call { args, new, .. } = &cx.body.ops[at as usize] else { return AbsVal::UNKNOWN };
        let arg = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| self.value_at(cx, state, a.value, depth));
        if let Target::Function { id, summary } = interp::resolve(cx, at) {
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
        let parse = |int: bool| match arg(0) {
            Some(v) if v.num.known || v.tag == TyTag::Number => {
                AbsVal { num: if int { v.num.integer(false) } else { v.num }, ..AbsVal::new(TyTag::Number, OTHER) }
            }
            Some(v) => match exact(0).and_then(|s| s.trim().parse::<f64>().ok()) {
                Some(n) => AbsVal { num: Num::constant(if int { n.trunc() } else { n }, at), ..AbsVal::new(TyTag::Number, OTHER) },
                None if v.is_text() => AbsVal { num: Num::parsed(at, int), ..AbsVal::new(TyTag::Number, OTHER) },
                None => AbsVal::new(TyTag::Number, OTHER),
            },
            None => AbsVal::new(TyTag::Number, OTHER),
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
            Named::Namespace("Array", "from") => AbsVal { params: arg(0).map_or(0, |v| v.params), ..maybe_empty(TyTag::Array) },
            Named::Namespace("Array", "of") => fresh(TyTag::Array),
            Named::Namespace("Number", "parseInt") => parse(true),
            Named::Namespace("Number", "parseFloat") => parse(false),
            Named::Namespace("Math", "floor" | "ceil" | "round" | "trunc") => {
                AbsVal { num: arg(0).map_or(Num::UNKNOWN, |v| v.num).integer(false), ..AbsVal::new(TyTag::Number, OTHER) }
            }
            Named::Namespace("Math", "max") if args.len() == 2 => {
                let (a, b) = (arg(0).map_or(Num::UNKNOWN, |v| v.num), arg(1).map_or(Num::UNKNOWN, |v| v.num));
                let bound = a.exact().or(b.exact());
                let other = if a.exact().is_some() { b } else { a };
                let num = match bound {
                    Some(c) if other.known => Num { lo: other.lo.max(c), hi: other.hi.max(c), low_at: NONE, ..other },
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
            Named::Global("Number") => parse(false),
            Named::Global("parseInt") => parse(true),
            Named::Global("parseFloat") => parse(false),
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
            Named::Method(name, receiver) => self.method_value(cx, state, at, name, receiver, depth),
            Named::None if *new => fresh(TyTag::OtherObject),
            Named::None => AbsVal::UNKNOWN,
        }
    }

    fn method_value(&self, cx: &Cx, state: &State<Self>, at: u32, name: &str, receiver: Local, depth: u32) -> AbsVal {
        let Op::Call { args, .. } = &cx.body.ops[at as usize] else { return AbsVal::UNKNOWN };
        let r = self.value_at(cx, state, receiver, depth);
        let arg = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| self.value_at(cx, state, a.value, depth));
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
        if r.is_text() || tag == TyTag::String || (name == "split" && tag == TyTag::Unknown) {
            match name {
                "split" => {
                    let sep = arg(0).map_or(NONE, |v| v.text.exact);
                    let split = if args.len() == 1 { sep } else { NONE };
                    let text = Text { split, split_at: at, ..r.text.derived() };
                    return AbsVal { elems: 1, text, ..fresh(TyTag::Array) };
                }
                "match" => return AbsVal { absent: at, text: Text { split: NONE, ..r.text.derived() }, ..fresh(TyTag::Array) },
                n if text::keeps_grammar(n) => return AbsVal { text: r.text.derived(), ..other(TyTag::String) },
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
                state.locals[target.value as usize] = t;
                state.extra.forget_fields();
                return;
            }
            _ => return,
        };
        let mut r = self.value(cx, state, receiver);
        let tag = if r.tag == TyTag::Unknown { cx.body.locals[receiver as usize].tag } else { r.tag };
        match (tag, name) {
            (TyTag::Map, "set") => {
                if let Some(key) = args.first()
                    && state.extra.has.len() < MAX_FACTS
                {
                    state.extra.has.push((receiver, key.value));
                }
            }
            (TyTag::Map, "delete" | "clear") => state.extra.has.retain(|(m, _)| *m != receiver),
            (_, "push" | "unshift") if r.is_list() || tag == TyTag::Array => {
                if r.elems != NONE {
                    r.elems += args.len() as u32;
                }
                if !args.is_empty() {
                    r.bits &= !MAYBE_EMPTY;
                    let n = state.extra.min_len(receiver) + args.len() as u32;
                    state.extra.set_min_len(receiver, n);
                }
                state.locals[receiver as usize] = r;
            }
            (_, "pop" | "shift" | "splice") if r.is_list() || tag == TyTag::Array => {
                if r.elems != NONE {
                    r.elems = r.elems.saturating_sub(1);
                }
                state.extra.set_min_len(receiver, 0);
                state.locals[receiver as usize] = r;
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
                v.absent = NONE;
            }
            Test::Nullish => v.clear_absent(),
            Test::Null => {
                v.null = NONE;
                if v.undef == NONE {
                    v.absent = NONE;
                }
                v.object_test = NONE;
                v.json = NONE;
            }
            Test::Undefined => {
                v.undef = NONE;
                v.absent = NONE;
                v.unassigned = NONE;
                // `x !== undefined` after an optional chain is the check its author meant.
                v.tested = NONE;
            }
            Test::TypeOf(atom) if holds => match cx.atom(*atom) {
                "object" => {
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
            Named::Method("has" | "includes", _) | Named::Method("hasOwnProperty", _) if holds => {
                v.text.checked = true;
                v.clear_absent();
            }
            // A predicate that holds of its argument: a type guard, `Object.hasOwn`.
            _ if holds => v.clear_absent(),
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
                if holds && *cmp == Cmp::Lt && o.len_of != NONE && o.len_off == 0 && state.extra.below.len() < MAX_FACTS {
                    state.extra.below.push((on, o.len_of));
                }
                // `xs.length > 0` and `0 < xs.length`.
                let bound = |len: &AbsVal, cmp: Cmp, n: f64| -> Option<(Local, u32)> {
                    if len.len_of == NONE || len.len_off != 0 || n < 0.0 {
                        return None;
                    }
                    let cmp = if holds { cmp } else { negate(cmp) };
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
            Test::Call(at) if holds => {
                let Some(Op::Call { this, args, .. }) = cx.body.ops.get(*at as usize) else { return };
                match named(cx, *at) {
                    Named::Method("has", map) if this == &Some(map) && self.value(cx, state, map).tag != TyTag::Set => {
                        if let Some(key) = args.first()
                            && state.extra.has.len() < MAX_FACTS
                        {
                            state.extra.has.push((map, key.value));
                        }
                    }
                    // `Object.hasOwn(o, k)` and `Object.prototype.hasOwnProperty.call(o, k)`: the key is checked.
                    Named::Namespace("Object", "hasOwn") | Named::Method("call", _) => {
                        if let Some(key) = args.get(1) {
                            let mut k = self.value(cx, state, key.value);
                            k.text.checked = true;
                            state.locals[key.value as usize] = k;
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    // Checks at ops.

    /// `base` is read through: a property, a method call, iteration.
    fn deref(&mut self, cx: &Cx, at: u32, base: Local, state: &State<Self>) {
        let v = self.value(cx, state, base);
        let span = cx.body.spans[at as usize];
        let what = self.snippet(span);
        let suspect = [v.tested, v.unassigned, v.absent, v.object_test].iter().any(|w| *w != NONE);
        if suspect && self.asserted(cx, base, at) {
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
            let source = self.snippet(Self::witness_span(cx, v.absent));
            let message = format!(
                "`{what}` reads through `{source}`, which is `undefined` when the element or entry is missing, and nothing checks it"
            );
            self.add(cx, FlowKind::UncheckedIndexDeref, span, message, &[(v.absent, "may be missing"), (at, "read through here")], None);
        } else if v.json != NONE && v.object_test != NONE {
            let message = format!("`{what}` reads through a JSON value whose only guard is `typeof … === 'object'`, which `null` passes");
            let steps = [(v.json, "parsed from external JSON"), (v.object_test, "`typeof null` is `'object'`"), (at, "read through here")];
            self.add(cx, FlowKind::NullableGuardGapOnAny, span, message, &steps, Some("null".to_string()));
        }
    }

    fn name(&self, cx: &Cx, local: Local) -> String {
        match cx.body.locals[local as usize].name {
            Some(atom) => cx.atom(atom).to_string(),
            None => cx.defs[local as usize].map_or_else(|| "it".to_string(), |d| self.snippet(cx.body.spans[d as usize])),
        }
    }

    /// Whether an `assert(…)` or `invariant(…)` before `at` names `base`: it throws when `base` is
    /// absent, which this domain does not follow into the callee.
    fn asserted(&self, cx: &Cx, base: Local, at: u32) -> bool {
        let name = self.name(cx, base);
        if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '$') {
            return false;
        }
        let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
        cx.body.ops[..at as usize].iter().zip(&cx.body.spans).any(|(op, span)| {
            let text = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
            matches!(op, Op::Call { .. })
                && (text.starts_with("assert") || text.starts_with("invariant"))
                && text.match_indices(name.as_str()).any(|(i, _)| !text[..i].ends_with(word) && !text[i + name.len()..].starts_with(word))
        })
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
        if self.public && !appends && !fresh && r.params.count_ones() == 1 {
            self.mutations.push(ParamMutation {
                function: cx.id,
                param: r.params.trailing_zeros() as usize,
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
        } else if t.params != 0 || t.bits & OUTER != 0 {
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
        let literal = b.bits & FRESH != 0 || b.module != NONE;
        let text_key = k.tag == TyTag::String || k.text.kinds != 0 || cx.body.locals[key as usize].tag == TyTag::String;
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

fn negate(cmp: Cmp) -> Cmp {
    match cmp {
        Cmp::Lt => Cmp::Ge,
        Cmp::Le => Cmp::Gt,
        Cmp::Gt => Cmp::Le,
        Cmp::Ge => Cmp::Lt,
    }
}

/// Two keys name the same entry: the same local, or reads of the same field of the same local.
fn same_key(cx: &Cx, a: Local, b: Local) -> bool {
    if a == b {
        return true;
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

impl Domain for ValueDomain<'_> {
    type Value = AbsVal;
    type Extra = Extra;

    fn entry(&self, cx: &Cx, local: Local) -> AbsVal {
        let params = Local::from(cx.body.params);
        let tag = cx.body.locals[local as usize].tag;
        if local < params {
            let caught = if self.handler && local == 0 { ON_BLOCK } else { NONE };
            let bit = if local < 8 { 1u8 << local } else { 0 };
            let typed = oracle(cx, cx.body.locals[local as usize].span);
            let tag = match typed {
                Some(t) if tag == TyTag::Unknown => oracle_tag(t),
                _ => tag,
            };
            // A fixed-length tuple holds each of its elements.
            let elems = typed.and_then(|t| t.tuple).unwrap_or(NONE);
            return AbsVal { caught, params: bit, elems, ..AbsVal::new(tag, PARAM) };
        }
        AbsVal::new(tag, if local == params { OUTER } else { OTHER })
    }

    fn silent(&self) -> AbsVal {
        AbsVal::UNKNOWN
    }

    fn join(&self, a: &AbsVal, b: &AbsVal) -> AbsVal {
        a.join(b)
    }

    fn widen(&self, old: &AbsVal, new: &AbsVal) -> AbsVal {
        AbsVal { num: old.num.widen(new.num), ..old.join(new) }
    }

    fn join_extra(&self, into: &mut Extra, other: &Extra) {
        into.eq.retain(|e| other.eq.contains(e));
        let mut fields = Vec::new();
        for (base, key, value) in &into.fields {
            let joined = other.field(*base, key).map_or(*value, |o| value.join(&o));
            fields.push((*base, key.clone(), joined));
        }
        for (base, key, value) in &other.fields {
            if into.field(*base, key).is_none() && fields.len() < MAX_FACTS {
                fields.push((*base, key.clone(), *value));
            }
        }
        into.fields = fields;
        into.has.retain(|e| other.has.contains(e));
        into.min_len =
            into.min_len.iter().filter_map(|(l, n)| other.min_len.iter().find(|(o, _)| o == l).map(|(_, m)| (*l, (*n).min(*m)))).collect();
        into.below.retain(|e| other.below.contains(e));
        if into.last != other.last {
            into.last = NONE;
        }
    }

    fn transfer(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut State<Self>) {
        let value = |l: Local, state: &State<Self>| self.value(cx, state, l);
        let span_is_declaration = |to: Local| {
            matches!(cx.body.ops.get(at as usize + 1), Some(Op::Copy { to: var, from }) if *from == to
                && cx.body.locals[*var as usize].name.is_some() && cx.body.locals[*var as usize].span == cx.body.spans[at as usize])
        };
        let result = match op {
            Op::Const { to, value: constant } => {
                let mut v = AbsVal::new(cx.body.locals[*to as usize].tag, OTHER);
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
                AllocKind::Object => AbsVal::new(TyTag::PlainObject, FRESH),
                AllocKind::Array => AbsVal { elems: 0, ..AbsVal::new(TyTag::Array, FRESH) },
                AllocKind::Class => AbsVal::new(TyTag::Function, FRESH),
                AllocKind::Regex(_) => AbsVal::new(TyTag::Regex, FRESH),
                AllocKind::Jsx => AbsVal::new(TyTag::OtherObject, FRESH),
            },
            Op::Copy { to, from } => {
                let v = value(*from, state);
                state.extra.forget(*to);
                state.locals[*to as usize] = v;
                if to != from && state.extra.eq.len() < MAX_FACTS {
                    state.extra.eq.push((*to, Place::Local(*from)));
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
                state.locals[*to as usize] = loaded;
                if state.extra.eq.len() < MAX_FACTS {
                    state.extra.eq.push((*to, Place::Field(*base, key.clone())));
                }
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
                        b.elems = b.elems.max(i + 1);
                        b.bits &= !MAYBE_EMPTY;
                    }
                }
                if matches!(key, Key::Dynamic(_)) {
                    b.bits |= DICT;
                }
                state.locals[*base as usize] = b;
                state.extra.last = at;
                return;
            }
            Op::Delete { key, .. } => {
                state.extra.forget_key(key);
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
                        let num = if v.num.known || v.tag == TyTag::Number {
                            v.num
                        } else if v.text.exact != NONE {
                            cx.atom(v.text.exact).trim().parse::<f64>().map_or(Num::parsed(at, false), |n| Num::constant(n, at))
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
                    if f.params != 0 || f.bits & OUTER != 0 {
                        t.kept = t.kept.min(at);
                    }
                    if f.undef_field != NONE {
                        t.undef_field = t.undef_field.min(f.undef_field);
                    }
                } else {
                    t.elems = if t.elems != NONE && f.elems != NONE { t.elems + f.elems } else { NONE };
                    t.params |= f.params;
                    t.bits = if t.maybe_empty() && f.maybe_empty() { t.bits | MAYBE_EMPTY } else { t.bits & !MAYBE_EMPTY };
                    t.key_of = if t.elems == NONE { f.key_of } else { NONE };
                }
                state.locals[*to as usize] = t;
                state.extra.last = at;
                return;
            }
            Op::Await { of, .. } => {
                let v = value(*of, state);
                let tag = if v.tag == TyTag::Promise { TyTag::Unknown } else { v.tag };
                AbsVal { host: v.host, json: v.json, text: v.text, ..AbsVal::new(tag, OTHER) }.typed(cx, at)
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
                    AbsVal { json: v.json, ..AbsVal::new(TyTag::Unknown, OTHER) }
                }
            }
            Op::Closure { .. } => AbsVal::new(TyTag::Function, FRESH),
            Op::Assert { from, claim, .. } => {
                let mut v = value(*from, state);
                v.clear_absent();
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
            Op::Call { .. } => self.call_value(cx, state, at, 0),
        };
        if let Some(to) = op.defines() {
            state.extra.forget(to);
            state.locals[to as usize] = result;
        }
        state.extra.last = at;
    }

    fn call(&mut self, cx: &Cx, at: u32, op: &Op, target: &Target, state: &mut State<Self>) {
        let Op::Call { to, .. } = op else { return };
        let result = self.call_value(cx, state, at, 0);
        self.call_effects(cx, at, target, state);
        state.extra.forget(*to);
        state.locals[*to as usize] = result;
        state.extra.last = at;
    }

    fn escape(&self, cx: &Cx, state: &mut State<Self>, value: Local) {
        let mut v = self.value(cx, state, value);
        if v.elems != NONE || v.bits & MAYBE_EMPTY != 0 {
            v.elems = NONE;
            v.bits &= !MAYBE_EMPTY;
            state.locals[value as usize] = v;
        }
        state.extra.fields.retain(|(b, _, _)| *b != value);
        state.extra.has.retain(|(m, _)| *m != value);
        state.extra.min_len.retain(|(l, _)| *l != value);
    }

    fn clobber(&self, cx: &Cx, state: &mut State<Self>, effects: Effects) {
        if effects.only(Effects::CLOBBERS) == Effects::NONE {
            return;
        }
        state.extra.forget_fields();
        if effects.has(Effects::WRITES_SLOT) || effects.has(Effects::EPOCH_AWAIT) {
            for (local, info) in cx.body.locals.iter().enumerate() {
                if info.captured && local >= usize::from(cx.body.params) {
                    state.locals[local] = AbsVal::new(info.tag, OTHER);
                }
            }
        }
    }

    fn narrow(&self, cx: &Cx, on: Local, test: &Test, holds: bool, state: &mut State<Self>) {
        // `card !== undefined && card.status`: a branch on a comparison's result narrows the operand.
        if let (Test::Truthy, Some((operand, compared, equal))) = (test, absence_comparison(cx, on)) {
            self.narrow(cx, operand, &compared, holds == equal, state);
        }
        // `Boolean(last) && last.row`, `!!last && last.row`.
        if let (Test::Truthy, Some(operand)) = (test, truthiness_of(cx, on)) {
            self.narrow(cx, operand, test, holds, state);
        }
        // `isPrompt(next) && next.event`: as a branch on the call narrows its first argument.
        if let (Test::Truthy, Some((operand, at))) = (test, predicate_of(cx, on)) {
            self.narrow(cx, operand, &Test::Call(at), holds, state);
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
        state.locals[on as usize] = narrowed;
        // The places `on` was read from, and the locals copied from it, hold the same value.
        let places: Vec<Place> = state.extra.eq.iter().filter(|(l, _)| *l == on).map(|(_, p)| p.clone()).collect();
        let copies: Vec<Local> = state.extra.eq.iter().filter(|(_, p)| *p == Place::Local(on)).map(|(l, _)| *l).collect();
        for place in places {
            match place {
                Place::Local(l) => {
                    let n = self.narrowed(cx, self.value(cx, state, l), test, holds, witness, state);
                    state.locals[l as usize] = n;
                }
                Place::Field(base, key) => state.extra.set_field(base, key, narrowed),
            }
        }
        for l in copies {
            let n = self.narrowed(cx, self.value(cx, state, l), test, holds, witness, state);
            state.locals[l as usize] = n;
        }
        // `a < b` narrows `b` too.
        if let Test::Compare(cmp, other) = test {
            let o = self.value(cx, state, *other);
            if let Some(bound) = v.num.exact() {
                state.locals[*other as usize] = AbsVal { num: o.num.narrow(numeric::mirror(*cmp), bound, holds), ..o };
            }
        }
    }

    fn report(&mut self, cx: &Cx, at: u32, op: &Op, state: &State<Self>) {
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
        if index && self.may_be_missing(cx, base, &b, key, state) {
            v.absent = at;
        }
        v
    }

    /// Reading `base[key]` can find nothing: the list may be empty and no test proves the index in
    /// range, or the string may be `''`.
    fn may_be_missing(&self, cx: &Cx, base: Local, b: &AbsVal, key: &Key, state: &State<Self>) -> bool {
        if b.is_text() && b.text.split == NONE {
            return b.empty != NONE && !(matches!(key, Key::Index(0)) && state.extra.min_len(base) > 0);
        }
        if !b.maybe_empty() {
            return false;
        }
        let at_least = state.extra.min_len(base).max(if b.elems == NONE { 0 } else { b.elems });
        match key {
            Key::Index(k) => *k >= at_least,
            Key::Dynamic(i) => {
                if state.extra.below.contains(&(*i, base)) {
                    return false;
                }
                let iv = self.value(cx, state, *i);
                if iv.len_of == base && iv.len_off >= 1 && iv.len_off as u32 <= at_least {
                    return false;
                }
                iv.num.exact().is_none_or(|n| n < 0.0 || n >= f64::from(at_least))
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

/// Functions whose state grid is larger than this many local-block cells get no finding: the
/// interpreter keeps one state per block.
const MAX_CELLS: usize = 400_000;

/// Every finding of Engine 1 in the program, in function order.
pub fn findings(program: &Program) -> Vec<FlowFinding> {
    let infos: Vec<FileInfo> = program.files.iter().map(|f| FileInfo::new(program, f)).collect();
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
    if cx.body.opaque || cx.body.locals.len() * cx.body.blocks.len() > MAX_CELLS {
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
