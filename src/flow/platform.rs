//! What the platform's built-ins do, as data: ECMAScript, the Web, Node's modules and React's hooks
//! have no JavaScript the lowering could read. This is the only place a name stands for behavior
//! (I3); no npm package appears here. Every engine reads the platform through these lookups: what a
//! call does to its receiver and arguments, what it returns and throws, the taint it brings in or
//! removes, the sinks it feeds, the protocols it opens and closes, and the numbers it accepts.

mod node;
pub mod protocol;
mod react;
pub mod taint;
mod value;

use crate::model::{Effects, MutationKind, Protocol, Resolution, SinkKind, TaintSet, TyTag};
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

/// What a row is the behavior of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Of {
    /// A method of values with this tag: `Array` `push`.
    Method(TyTag),
    /// A member of a global namespace: `Math.max`, `JSON.parse`, `console.log`.
    Namespace(&'static str),
    /// A global function: `setTimeout`, `parseInt`.
    Global,
    /// `new Name()`.
    New,
    /// An export of a Node built-in module, by specifier without `node:`: `fs` `readFileSync`.
    Module(&'static str),
    /// A React hook, by its imported name.
    Hook,
    /// A member of a value of any tag, the tag being unknown: a DOM element's `addEventListener`.
    Any,
}

/// The value a protocol step applies to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum On {
    Result,
    Receiver,
    Arg(u8),
}

/// The numbers an argument accepts; the call throws or misbehaves outside them. Applies only when the
/// argument is a number: `new Array('a')` is an array of one string.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Contract {
    pub arg: u8,
    pub min: f64,
    pub max: f64,
    /// A fraction is outside the contract too.
    pub integer: bool,
}

impl Contract {
    const fn new(arg: u8, min: f64, max: f64, integer: bool) -> Option<Contract> {
        Some(Contract { arg, min, max, integer })
    }
}

/// `Row::sink`'s argument for a sink every argument reaches: `new Function(a, b, body)`.
pub const EVERY_ARG: u8 = u8::MAX;

/// What a result is, relative to the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Returns {
    /// A new object the caller owns.
    Fresh,
    /// The receiver itself: `sort`, `reverse`, `fill`.
    Receiver,
    /// An argument itself: `Object.assign`'s target.
    Arg(u8),
    /// A primitive, or an object of no proved origin.
    Other,
}

#[derive(Debug)]
pub struct Row {
    pub of: Of,
    pub member: &'static str,
    pub effects: Effects,
    /// What the call does to its receiver.
    pub receiver: MutationKind,
    /// An argument the call writes: `Object.assign(target, …)`.
    pub writes_arg: Option<u8>,
    pub returns: Returns,
    /// The result's tag.
    pub tag: TyTag,
    /// Bit `i`: argument `i` is a callback called before the call returns.
    pub now: u8,
    /// Bit `i`: argument `i` is a callback kept and called later.
    pub later: u8,
    /// It throws on some input: `JSON.parse`, `decodeURIComponent`, `new URL(x)`.
    pub throws: bool,
    /// It attaches a handler to its receiver, a promise.
    pub handles_promise: bool,
    /// The member is read, not called: `location.search`, `response.ok`.
    pub property: bool,
    /// The result may be `null` or `undefined`: `Map.get`, `Array.find`, `RegExp.exec`.
    #[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
    pub nullable: bool,
    /// For a promise, the tag of what it resolves to: `fetch` resolves to a `Response`.
    #[cfg_attr(not(test), expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet"))]
    pub resolves: TyTag,
    /// The taint the result brings in from outside the program.
    #[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
    pub source: TaintSet,
    /// An argument (`EVERY_ARG` for all) whose text the platform parses in the sink's context.
    #[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
    pub sink: Option<(SinkKind, u8)>,
    /// The sanitizers of `taint` the result has been through: `encodeURIComponent`.
    #[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
    pub sanitizes: u16,
    /// The protocol of `protocol::PROTOCOLS` the call opens, and on which value.
    #[cfg_attr(not(test), expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet"))]
    pub acquires: Option<(Protocol, On)>,
    /// The protocol the call closes, and on which value.
    #[cfg_attr(not(test), expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet"))]
    pub releases: Option<(Protocol, On)>,
    #[cfg_attr(not(test), expect(dead_code, reason = "the numeric domain reads its own contract table, not this column"))]
    pub contract: Option<Contract>,
}

impl Row {
    /// A method that computes from its receiver and arguments and changes nothing.
    pub const PURE: Row = Row {
        of: Of::Global,
        member: "",
        effects: Effects::NONE,
        receiver: MutationKind::None,
        writes_arg: None,
        returns: Returns::Other,
        tag: TyTag::Unknown,
        now: 0,
        later: 0,
        throws: false,
        handles_promise: false,
        property: false,
        nullable: false,
        resolves: TyTag::Unknown,
        source: TaintSet(0),
        sink: None,
        sanitizes: 0,
        acquires: None,
        releases: None,
        contract: None,
    };

    const fn pure(of: Of, member: &'static str) -> Row {
        Row { of, member, ..Row::PURE }
    }

    const fn fresh(of: Of, member: &'static str, tag: TyTag) -> Row {
        Row { of, member, returns: Returns::Fresh, tag, ..Row::PURE }
    }

    const fn changes(of: Of, member: &'static str, receiver: MutationKind) -> Row {
        Row { of, member, receiver, ..Row::PURE }
    }

    const fn io(of: Of, member: &'static str) -> Row {
        Row { of, member, effects: Effects::IO, ..Row::PURE }
    }

    /// This row's behavior for another member.
    const fn at(self, of: Of, member: &'static str) -> Row {
        Row { of, member, ..self }
    }

    /// A property read of the value or namespace `of`.
    const fn read(of: Of, member: &'static str, tag: TyTag) -> Row {
        Row { of, member, tag, property: true, ..Row::PURE }
    }

    /// A call that returns a promise of `resolves`.
    const fn promise(of: Of, member: &'static str, effects: Effects, resolves: TyTag) -> Row {
        Row { of, member, effects, tag: TyTag::Promise, returns: Returns::Fresh, resolves, ..Row::PURE }
    }
}

const ARRAY: Of = Of::Method(TyTag::Array);
const MAP: Of = Of::Method(TyTag::Map);
const SET: Of = Of::Method(TyTag::Set);
const STRING: Of = Of::Method(TyTag::String);
const PROMISE: Of = Of::Method(TyTag::Promise);
const REGEX: Of = Of::Method(TyTag::Regex);
const MATH: Of = Of::Namespace("Math");
const JSON: Of = Of::Namespace("JSON");
const OBJECT: Of = Of::Namespace("Object");
const PROMISE_STATIC: Of = Of::Namespace("Promise");
const ARRAY_STATIC: Of = Of::Namespace("Array");
const CONSOLE: Of = Of::Namespace("console");

/// Arrays, collections, strings, promises, timers, `console`, `Math`, `JSON` and `Object`.
static CORE: &[Row] = &[
    // Arrays: in place.
    Row::changes(ARRAY, "push", MutationKind::Appends),
    Row::changes(ARRAY, "unshift", MutationKind::Appends),
    Row { nullable: true, ..Row::changes(ARRAY, "pop", MutationKind::Reorders) },
    Row { nullable: true, ..Row::changes(ARRAY, "shift", MutationKind::Reorders) },
    Row::changes(ARRAY, "splice", MutationKind::Reorders),
    Row { returns: Returns::Receiver, tag: TyTag::Array, ..Row::changes(ARRAY, "sort", MutationKind::Reorders) },
    Row { returns: Returns::Receiver, tag: TyTag::Array, ..Row::changes(ARRAY, "reverse", MutationKind::Reorders) },
    Row { returns: Returns::Receiver, tag: TyTag::Array, ..Row::changes(ARRAY, "fill", MutationKind::Reorders) },
    Row { returns: Returns::Receiver, tag: TyTag::Array, ..Row::changes(ARRAY, "copyWithin", MutationKind::Reorders) },
    // Arrays: a new array.
    Row::fresh(ARRAY, "concat", TyTag::Array),
    Row::fresh(ARRAY, "slice", TyTag::Array),
    Row::fresh(ARRAY, "flat", TyTag::Array),
    Row::fresh(ARRAY, "toReversed", TyTag::Array),
    Row { now: 1, ..Row::fresh(ARRAY, "toSorted", TyTag::Array) },
    Row::fresh(ARRAY, "toSpliced", TyTag::Array),
    Row::fresh(ARRAY, "with", TyTag::Array),
    Row { now: 1, ..Row::fresh(ARRAY, "map", TyTag::Array) },
    Row { now: 1, ..Row::fresh(ARRAY, "filter", TyTag::Array) },
    Row { now: 1, ..Row::fresh(ARRAY, "flatMap", TyTag::Array) },
    Row::fresh(ARRAY, "keys", TyTag::Unknown),
    Row::fresh(ARRAY, "values", TyTag::Unknown),
    Row::fresh(ARRAY, "entries", TyTag::Unknown),
    // Arrays: read only.
    Row { now: 1, ..Row::pure(ARRAY, "forEach") },
    Row { now: 1, nullable: true, ..Row::pure(ARRAY, "find") },
    Row { now: 1, nullable: true, ..Row::pure(ARRAY, "findLast") },
    Row { now: 1, tag: TyTag::Number, ..Row::pure(ARRAY, "findIndex") },
    Row { now: 1, tag: TyTag::Number, ..Row::pure(ARRAY, "findLastIndex") },
    Row { now: 1, tag: TyTag::Bool, ..Row::pure(ARRAY, "some") },
    Row { now: 1, tag: TyTag::Bool, ..Row::pure(ARRAY, "every") },
    Row { now: 1, ..Row::pure(ARRAY, "reduce") },
    Row { now: 1, ..Row::pure(ARRAY, "reduceRight") },
    Row { tag: TyTag::Bool, ..Row::pure(ARRAY, "includes") },
    Row { tag: TyTag::Number, ..Row::pure(ARRAY, "indexOf") },
    Row { tag: TyTag::Number, ..Row::pure(ARRAY, "lastIndexOf") },
    Row { tag: TyTag::String, ..Row::pure(ARRAY, "join") },
    Row { nullable: true, ..Row::pure(ARRAY, "at") },
    // Maps and sets.
    Row { returns: Returns::Receiver, tag: TyTag::Map, ..Row::changes(MAP, "set", MutationKind::Appends) },
    Row { tag: TyTag::Bool, ..Row::changes(MAP, "delete", MutationKind::Writes) },
    Row::changes(MAP, "clear", MutationKind::Writes),
    Row { nullable: true, ..Row::pure(MAP, "get") },
    Row { tag: TyTag::Bool, ..Row::pure(MAP, "has") },
    Row { now: 1, ..Row::pure(MAP, "forEach") },
    Row::fresh(MAP, "keys", TyTag::Unknown),
    Row::fresh(MAP, "values", TyTag::Unknown),
    Row::fresh(MAP, "entries", TyTag::Unknown),
    Row { returns: Returns::Receiver, tag: TyTag::Set, ..Row::changes(SET, "add", MutationKind::Appends) },
    Row { tag: TyTag::Bool, ..Row::changes(SET, "delete", MutationKind::Writes) },
    Row::changes(SET, "clear", MutationKind::Writes),
    Row { tag: TyTag::Bool, ..Row::pure(SET, "has") },
    Row { now: 1, ..Row::pure(SET, "forEach") },
    Row::fresh(SET, "keys", TyTag::Unknown),
    Row::fresh(SET, "values", TyTag::Unknown),
    Row::fresh(SET, "entries", TyTag::Unknown),
    // Strings: primitives.
    Row { tag: TyTag::String, ..Row::pure(STRING, "trim") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "trimStart") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "trimEnd") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "toLowerCase") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "toUpperCase") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "slice") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "substring") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "padStart") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "padEnd") },
    Row { tag: TyTag::String, throws: true, contract: Contract::new(0, 0.0, f64::MAX, false), ..Row::pure(STRING, "repeat") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "replace") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "replaceAll") },
    Row { tag: TyTag::String, ..Row::pure(STRING, "charAt") },
    Row { tag: TyTag::String, throws: true, ..Row::pure(STRING, "normalize") },
    Row { tag: TyTag::Bool, ..Row::pure(STRING, "startsWith") },
    Row { tag: TyTag::Bool, ..Row::pure(STRING, "endsWith") },
    Row { tag: TyTag::Bool, ..Row::pure(STRING, "includes") },
    Row { tag: TyTag::Number, ..Row::pure(STRING, "indexOf") },
    Row { tag: TyTag::Number, ..Row::pure(STRING, "charCodeAt") },
    Row::fresh(STRING, "split", TyTag::Array),
    Row { nullable: true, ..Row::fresh(STRING, "match", TyTag::Array) },
    Row::fresh(STRING, "matchAll", TyTag::Unknown),
    // Regexes: `test` and `exec` move `lastIndex` of a global regex.
    Row { tag: TyTag::Bool, ..Row::changes(REGEX, "test", MutationKind::Writes) },
    Row { returns: Returns::Fresh, tag: TyTag::Array, nullable: true, ..Row::changes(REGEX, "exec", MutationKind::Writes) },
    // Promises.
    Row {
        later: 0b11,
        returns: Returns::Fresh,
        tag: TyTag::Promise,
        handles_promise: true,
        effects: Effects::SCHEDULES,
        ..Row::pure(PROMISE, "then")
    },
    Row {
        later: 1,
        returns: Returns::Fresh,
        tag: TyTag::Promise,
        handles_promise: true,
        effects: Effects::SCHEDULES,
        ..Row::pure(PROMISE, "catch")
    },
    Row { later: 1, returns: Returns::Fresh, tag: TyTag::Promise, effects: Effects::SCHEDULES, ..Row::pure(PROMISE, "finally") },
    Row::fresh(PROMISE_STATIC, "all", TyTag::Promise),
    Row::fresh(PROMISE_STATIC, "allSettled", TyTag::Promise),
    Row::fresh(PROMISE_STATIC, "any", TyTag::Promise),
    Row::fresh(PROMISE_STATIC, "race", TyTag::Promise),
    Row::fresh(PROMISE_STATIC, "resolve", TyTag::Promise),
    Row::fresh(PROMISE_STATIC, "reject", TyTag::Promise),
    Row::fresh(PROMISE_STATIC, "withResolvers", TyTag::PlainObject),
    Row { now: 1, ..Row::fresh(Of::New, "Promise", TyTag::Promise) },
    // Timers: the callback runs later; a string callback is compiled as code; a delay past 2^31 - 1
    // milliseconds fires at once.
    Row {
        later: 1,
        effects: Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES),
        acquires: Some((protocol::TIMEOUT, On::Result)),
        sink: Some((SinkKind::Code, 0)),
        contract: Contract::new(1, 0.0, 2_147_483_647.0, false),
        ..Row::pure(Of::Global, "setTimeout")
    },
    Row {
        later: 1,
        effects: Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES),
        acquires: Some((protocol::INTERVAL, On::Result)),
        sink: Some((SinkKind::Code, 0)),
        contract: Contract::new(1, 0.0, 2_147_483_647.0, false),
        ..Row::pure(Of::Global, "setInterval")
    },
    Row {
        later: 1,
        effects: Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES),
        acquires: Some((protocol::IMMEDIATE, On::Result)),
        ..Row::pure(Of::Global, "setImmediate")
    },
    Row { later: 1, effects: Effects::IO.with(Effects::SCHEDULES), ..Row::pure(Of::Global, "queueMicrotask") },
    Row {
        later: 1,
        effects: Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES),
        tag: TyTag::Number,
        acquires: Some((protocol::ANIMATION_FRAME, On::Result)),
        ..Row::pure(Of::Global, "requestAnimationFrame")
    },
    Row { releases: Some((protocol::TIMEOUT, On::Arg(0))), ..Row::io(Of::Global, "clearTimeout") },
    Row { releases: Some((protocol::INTERVAL, On::Arg(0))), ..Row::io(Of::Global, "clearInterval") },
    Row { releases: Some((protocol::IMMEDIATE, On::Arg(0))), ..Row::io(Of::Global, "clearImmediate") },
    Row { releases: Some((protocol::ANIMATION_FRAME, On::Arg(0))), ..Row::io(Of::Global, "cancelAnimationFrame") },
    // Global functions.
    Row { tag: TyTag::Number, sanitizes: taint::NUMBER, ..Row::pure(Of::Global, "parseInt") },
    Row { tag: TyTag::Number, sanitizes: taint::NUMBER, ..Row::pure(Of::Global, "parseFloat") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Global, "isNaN") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Global, "isFinite") },
    Row { tag: TyTag::Number, sanitizes: taint::NUMBER, ..Row::pure(Of::Global, "Number") },
    Row { tag: TyTag::String, ..Row::pure(Of::Global, "String") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Global, "Boolean") },
    // Each throws on a lone surrogate.
    Row { tag: TyTag::String, throws: true, sanitizes: taint::URL_COMPONENT, ..Row::pure(Of::Global, "encodeURIComponent") },
    Row { tag: TyTag::String, throws: true, sanitizes: taint::URL_TEXT, ..Row::pure(Of::Global, "encodeURI") },
    Row { tag: TyTag::String, throws: true, ..Row::pure(Of::Global, "decodeURIComponent") },
    Row { tag: TyTag::String, throws: true, ..Row::pure(Of::Global, "decodeURI") },
    Row { tag: TyTag::String, throws: true, ..Row::pure(Of::Global, "atob") },
    Row { tag: TyTag::String, throws: true, ..Row::pure(Of::Global, "btoa") },
    Row { returns: Returns::Fresh, throws: true, ..Row::pure(Of::Global, "structuredClone") },
    // `console`.
    Row::io(CONSOLE, "log"),
    Row::io(CONSOLE, "info"),
    Row::io(CONSOLE, "warn"),
    Row::io(CONSOLE, "error"),
    Row::io(CONSOLE, "debug"),
    Row::io(CONSOLE, "trace"),
    Row::io(CONSOLE, "table"),
    Row::io(CONSOLE, "dir"),
    // `Math`: pure but for `random`.
    Row { tag: TyTag::Number, ..Row::pure(MATH, "abs") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "ceil") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "floor") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "round") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "trunc") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "sign") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "max") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "min") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "pow") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "sqrt") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "log") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "log2") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "log10") },
    Row { tag: TyTag::Number, ..Row::pure(MATH, "hypot") },
    Row { tag: TyTag::Number, effects: Effects::IO, ..Row::pure(MATH, "random") },
    // `JSON`.
    Row { returns: Returns::Fresh, throws: true, ..Row::pure(JSON, "parse") },
    Row { tag: TyTag::String, throws: true, sanitizes: taint::JSON_LITERAL, ..Row::pure(JSON, "stringify") },
    // `Object`.
    Row::fresh(OBJECT, "keys", TyTag::Array),
    Row::fresh(OBJECT, "values", TyTag::Array),
    Row::fresh(OBJECT, "entries", TyTag::Array),
    Row::fresh(OBJECT, "fromEntries", TyTag::PlainObject),
    Row::fresh(OBJECT, "create", TyTag::OtherObject),
    Row::fresh(OBJECT, "getOwnPropertyNames", TyTag::Array),
    Row { tag: TyTag::Bool, ..Row::pure(OBJECT, "hasOwn") },
    Row { tag: TyTag::Bool, ..Row::pure(OBJECT, "is") },
    Row { tag: TyTag::Bool, ..Row::pure(OBJECT, "isFrozen") },
    Row { nullable: true, ..Row::pure(OBJECT, "getPrototypeOf") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), ..Row::pure(OBJECT, "assign") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), ..Row::pure(OBJECT, "freeze") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), throws: true, ..Row::pure(OBJECT, "defineProperty") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), throws: true, ..Row::pure(OBJECT, "setPrototypeOf") },
    Row { tag: TyTag::Bool, ..Row::pure(ARRAY_STATIC, "isArray") },
    Row { now: 0b10, ..Row::fresh(ARRAY_STATIC, "from", TyTag::Array) },
    Row::fresh(ARRAY_STATIC, "of", TyTag::Array),
    // Constructors.
    Row::fresh(Of::New, "Map", TyTag::Map),
    Row::fresh(Of::New, "Set", TyTag::Set),
    Row::fresh(Of::New, "WeakMap", TyTag::Map),
    Row::fresh(Of::New, "WeakSet", TyTag::Set),
    Row { contract: Contract::new(0, 0.0, 4_294_967_295.0, true), throws: true, ..Row::fresh(Of::New, "Array", TyTag::Array) },
    Row::fresh(Of::New, "Object", TyTag::PlainObject),
    Row { throws: true, sink: Some((SinkKind::Pattern, 0)), ..Row::fresh(Of::New, "RegExp", TyTag::Regex) },
    Row { effects: Effects::IO, ..Row::fresh(Of::New, "Date", TyTag::Date) },
    Row::fresh(Of::New, "Error", TyTag::Error),
    Row::fresh(Of::New, "TypeError", TyTag::Error),
    Row::fresh(Of::New, "RangeError", TyTag::Error),
    Row::fresh(Of::New, "SyntaxError", TyTag::Error),
    Row::fresh(Of::New, "ReferenceError", TyTag::Error),
    Row::fresh(Of::New, "AggregateError", TyTag::Error),
    Row::fresh(Of::Global, "Error", TyTag::Error),
    Row::fresh(Of::Global, "TypeError", TyTag::Error),
    Row::fresh(Of::Global, "RangeError", TyTag::Error),
];

/// Every table, the core first: a stream's row never shadows a core one.
fn tables() -> [&'static [Row]; 6] {
    [CORE, value::ROWS, taint::ROWS, protocol::ROWS, react::ROWS, node::ROWS]
}

fn index() -> &'static HashMap<(Of, &'static str), &'static Row> {
    static INDEX: OnceLock<HashMap<(Of, &'static str), &'static Row>> = OnceLock::new();
    INDEX.get_or_init(|| {
        let mut index = HashMap::new();
        for row in tables().into_iter().flatten() {
            index.entry((row.of, row.member)).or_insert(row);
        }
        index
    })
}

/// The table's own spelling of a namespace or module name, which the index keys by.
fn owner(name: &str) -> Option<&'static str> {
    static OWNERS: OnceLock<HashSet<&'static str>> = OnceLock::new();
    let owners = OWNERS.get_or_init(|| {
        let rows = tables().into_iter().flatten();
        rows.filter_map(|r| match r.of {
            Of::Namespace(owner) | Of::Module(owner) => Some(owner),
            _ => None,
        })
        .collect()
    });
    owners.get(name).copied()
}

fn call(of: Of, name: &str) -> Option<&'static Row> {
    index().get(&(of, name)).copied().filter(|r| !r.property)
}

#[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
fn read(of: Of, name: &str) -> Option<&'static Row> {
    index().get(&(of, name)).copied().filter(|r| r.property)
}

/// A method of a value with tag `tag`, or of any value when the tag has none of that name.
pub fn method(tag: TyTag, name: &str) -> Option<&'static Row> {
    call(Of::Method(tag), name).or_else(|| call(Of::Any, name))
}

pub fn namespace(owner: &str, name: &str) -> Option<&'static Row> {
    call(Of::Namespace(self::owner(owner)?), name)
}

pub fn function(name: &str) -> Option<&'static Row> {
    call(Of::Global, name)
}

pub fn constructor(name: &str) -> Option<&'static Row> {
    call(Of::New, name)
}

/// A property of a value with tag `tag`, or of any value: `response.ok`, `element.innerHTML`.
#[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
pub fn property(tag: TyTag, name: &str) -> Option<&'static Row> {
    read(Of::Method(tag), name).or_else(|| read(Of::Any, name))
}

/// A property of a global namespace: `location.search`, `process.argv`.
#[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
pub fn global_property(owner: &str, name: &str) -> Option<&'static Row> {
    read(Of::Namespace(self::owner(owner)?), name)
}

/// What calling export `name` of an import does, when the platform defines it: an export of a Node
/// built-in module, or a React hook of any package.
pub fn import(resolution: &Resolution, specifier: &str, name: &str) -> Option<&'static Row> {
    match resolution {
        Resolution::Builtin => {
            let module = specifier.strip_prefix("node:").unwrap_or(specifier);
            let module = match module {
                "assert/strict" => "assert",
                "path/posix" | "path/win32" => "path",
                module => module,
            };
            call(Of::Module(owner(module)?), name)
        }
        Resolution::External(_) => call(Of::Hook, name),
        Resolution::File(_) | Resolution::Asset | Resolution::Unresolved => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_row_is_listed_once() {
        let mut seen = std::collections::HashSet::new();
        for row in tables().into_iter().flatten() {
            assert!(seen.insert((row.of, row.member)), "{:?} {} is listed twice", row.of, row.member);
        }
    }

    #[test]
    fn every_handle_and_protocol_a_row_names_exists() {
        let handle = |tag: TyTag| !matches!(tag, TyTag::Handle(h) if usize::from(h) >= protocol::HANDLES.len());
        for row in tables().into_iter().flatten() {
            let named = format!("{:?} {}", row.of, row.member);
            assert!(handle(row.tag) && handle(row.resolves) && !matches!(row.of, Of::Method(t) if !handle(t)), "{named}");
            for (protocol, _) in row.acquires.iter().chain(&row.releases) {
                assert!(usize::from(protocol.0) < protocol::PROTOCOLS.len(), "{named}");
            }
            assert!(row.contract.is_none_or(|c| c.min <= c.max), "{named}");
            assert!(!row.property || (row.now == 0 && row.later == 0 && row.acquires.is_none()), "{named}: a property is not called");
        }
        assert!(protocol::PROTOCOLS.iter().all(|p| handle(p.handle)));
    }

    /// The effects of `f`, the only function of `text`.
    fn effects(text: &str) -> Effects {
        let program = crate::flow::interp::tests::program(text);
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some("f")).unwrap();
        program.summaries[id].effects
    }

    #[test]
    fn an_import_of_a_builtin_module_reaches_its_row() {
        assert!(
            effects("import { readFileSync } from 'node:fs'\nexport function f(p: string) {\n  return readFileSync(p)\n}\n")
                .has(Effects::BLOCKS)
        );
        assert!(effects("import fs from 'fs'\nexport function f(p: string) {\n  return fs.readFileSync(p)\n}\n").has(Effects::BLOCKS));
        assert!(
            !effects("import { readFileSync } from './fs'\nexport function f(p: string) {\n  return readFileSync(p)\n}\n")
                .has(Effects::BLOCKS)
        );
    }

    #[test]
    fn a_hook_is_known_by_its_name() {
        assert!(effects("import { useState } from 'react'\nexport function f() {\n  return useState(0)\n}\n").has(Effects::HOOKS));
        assert!(!effects("export function f(xs: number[]) {\n  return xs.length\n}\n").has(Effects::HOOKS));
    }
}
