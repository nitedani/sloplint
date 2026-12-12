//! What the platform's built-ins do, as data: ECMAScript, the Web and Node have no JavaScript the
//! lowering could read. This is the only place a name stands for behavior (I3); no npm package
//! appears here. The core rows are the ones the effects domain needs; each stream adds its rows in
//! its own file under `platform/`.

mod node;
mod protocol;
mod react;
mod taint;
mod value;

use crate::model::{Effects, MutationKind, TyTag};
use std::collections::HashMap;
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
}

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
    Row::changes(ARRAY, "pop", MutationKind::Reorders),
    Row::changes(ARRAY, "shift", MutationKind::Reorders),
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
    Row { now: 1, ..Row::pure(ARRAY, "find") },
    Row { now: 1, ..Row::pure(ARRAY, "findLast") },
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
    Row::pure(ARRAY, "at"),
    // Maps and sets.
    Row { returns: Returns::Receiver, tag: TyTag::Map, ..Row::changes(MAP, "set", MutationKind::Appends) },
    Row { tag: TyTag::Bool, ..Row::changes(MAP, "delete", MutationKind::Writes) },
    Row::changes(MAP, "clear", MutationKind::Writes),
    Row::pure(MAP, "get"),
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
    Row { tag: TyTag::String, throws: true, ..Row::pure(STRING, "repeat") },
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
    Row::fresh(STRING, "match", TyTag::Array),
    Row::fresh(STRING, "matchAll", TyTag::Unknown),
    // Regexes: `test` and `exec` move `lastIndex` of a global regex.
    Row { tag: TyTag::Bool, ..Row::changes(REGEX, "test", MutationKind::Writes) },
    Row { returns: Returns::Fresh, tag: TyTag::Array, ..Row::changes(REGEX, "exec", MutationKind::Writes) },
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
    // Timers: the callback runs later.
    Row { later: 1, effects: Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES), ..Row::pure(Of::Global, "setTimeout") },
    Row { later: 1, effects: Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES), ..Row::pure(Of::Global, "setInterval") },
    Row { later: 1, effects: Effects::IO.with(Effects::SCHEDULES), ..Row::pure(Of::Global, "setImmediate") },
    Row { later: 1, effects: Effects::IO.with(Effects::SCHEDULES), ..Row::pure(Of::Global, "queueMicrotask") },
    Row { later: 1, effects: Effects::IO.with(Effects::SCHEDULES), ..Row::pure(Of::Global, "requestAnimationFrame") },
    Row::io(Of::Global, "clearTimeout"),
    Row::io(Of::Global, "clearInterval"),
    Row::io(Of::Global, "clearImmediate"),
    Row::io(Of::Global, "cancelAnimationFrame"),
    // Global functions.
    Row { tag: TyTag::Number, ..Row::pure(Of::Global, "parseInt") },
    Row { tag: TyTag::Number, ..Row::pure(Of::Global, "parseFloat") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Global, "isNaN") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Global, "isFinite") },
    Row { tag: TyTag::Number, ..Row::pure(Of::Global, "Number") },
    Row { tag: TyTag::String, ..Row::pure(Of::Global, "String") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Global, "Boolean") },
    Row { tag: TyTag::String, ..Row::pure(Of::Global, "encodeURIComponent") },
    Row { tag: TyTag::String, ..Row::pure(Of::Global, "encodeURI") },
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
    Row { tag: TyTag::String, throws: true, ..Row::pure(JSON, "stringify") },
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
    Row::pure(OBJECT, "getPrototypeOf"),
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
    Row::fresh(Of::New, "Array", TyTag::Array),
    Row::fresh(Of::New, "Object", TyTag::PlainObject),
    Row { throws: true, ..Row::fresh(Of::New, "RegExp", TyTag::Regex) },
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

pub fn method(tag: TyTag, name: &str) -> Option<&'static Row> {
    index().get(&(Of::Method(tag), name)).copied()
}

pub fn namespace(owner: &str, name: &str) -> Option<&'static Row> {
    // Namespaces are few: find the static name the index keys by.
    let owner = tables().into_iter().flatten().find_map(|r| match r.of {
        Of::Namespace(o) if o == owner => Some(o),
        _ => None,
    })?;
    index().get(&(Of::Namespace(owner), name)).copied()
}

pub fn function(name: &str) -> Option<&'static Row> {
    index().get(&(Of::Global, name)).copied()
}

pub fn constructor(name: &str) -> Option<&'static Row> {
    index().get(&(Of::New, name)).copied()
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
}
