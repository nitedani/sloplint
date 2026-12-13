//! Values and numbers: what may come back `undefined` or `null`, the ranges numeric arguments accept,
//! and facts of the specification the value domain reads (`Object.prototype`'s members, the fields of
//! an `Error` that `JSON.stringify` and spreading skip).

use super::taint::NUMBER;
use super::{Contract, Of, Returns, Row};
use crate::model::{Effects, MutationKind, TyTag};

/// Names every plain object inherits: a lookup by an outside key finds them unless the object has no
/// prototype or the lookup tests own properties.
#[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
pub const OBJECT_PROTOTYPE: &[&str] = &[
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
    "__proto__",
    "constructor",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "toString",
    "valueOf",
];

/// Fields of an `Error` that are own but not enumerable: `JSON.stringify`, `{ ...error }` and
/// `Object.keys` leave them out.
#[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
pub const ERROR_HIDDEN: &[&str] = &["message", "stack", "cause"];

const NUMBER_: Of = Of::Method(TyTag::Number);
const STRING: Of = Of::Method(TyTag::String);
const DATE: Of = Of::Method(TyTag::Date);
const MATH: Of = Of::Namespace("Math");
const OBJECT: Of = Of::Namespace("Object");

const fn number(of: Of, member: &'static str) -> Row {
    Row { tag: TyTag::Number, ..Row::pure(of, member) }
}

const fn text(of: Of, member: &'static str) -> Row {
    Row { tag: TyTag::String, ..Row::pure(of, member) }
}

/// A `Date` setter: changes the date in place.
const fn set(member: &'static str) -> Row {
    Row { receiver: MutationKind::Writes, tag: TyTag::Number, ..Row::pure(DATE, member) }
}

pub static ROWS: &[Row] = &[
    // Number formatting: each throws a `RangeError` outside its range.
    Row { contract: Contract::new(0, 0.0, 100.0, false), throws: true, ..text(NUMBER_, "toFixed") },
    Row { contract: Contract::new(0, 1.0, 100.0, false), throws: true, ..text(NUMBER_, "toPrecision") },
    Row { contract: Contract::new(0, 0.0, 100.0, false), throws: true, ..text(NUMBER_, "toExponential") },
    Row { contract: Contract::new(0, 2.0, 36.0, false), throws: true, ..text(NUMBER_, "toString") },
    Row { throws: true, ..text(NUMBER_, "toLocaleString") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Namespace("Number"), "isInteger") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Namespace("Number"), "isSafeInteger") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Namespace("Number"), "isFinite") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Namespace("Number"), "isNaN") },
    Row { sanitizes: NUMBER, ..number(Of::Namespace("Number"), "parseInt") },
    Row { sanitizes: NUMBER, ..number(Of::Namespace("Number"), "parseFloat") },
    // `BigInt('1.5')` and `BigInt(1.5)` throw.
    Row { throws: true, sanitizes: NUMBER, tag: TyTag::BigInt, ..Row::pure(Of::Global, "BigInt") },
    Row { tag: TyTag::Symbol, ..Row::pure(Of::Global, "Symbol") },
    // Strings: reads past the end give `undefined`.
    Row { nullable: true, ..text(STRING, "at") },
    Row { nullable: true, ..number(STRING, "codePointAt") },
    number(STRING, "lastIndexOf"),
    number(STRING, "search"),
    number(STRING, "localeCompare"),
    text(STRING, "concat"),
    text(STRING, "substr"),
    text(STRING, "toString"),
    text(STRING, "toLocaleLowerCase"),
    text(STRING, "toLocaleUpperCase"),
    text(STRING, "toWellFormed"),
    Row { tag: TyTag::Bool, ..Row::pure(STRING, "isWellFormed") },
    Row::read(STRING, "length", TyTag::Number),
    text(Of::Namespace("String"), "fromCharCode"),
    Row { contract: Contract::new(0, 0.0, 1_114_111.0, true), throws: true, ..text(Of::Namespace("String"), "fromCodePoint") },
    text(Of::Namespace("String"), "raw"),
    // Arrays and collections: sizes.
    Row::read(Of::Method(TyTag::Array), "length", TyTag::Number),
    Row::read(Of::Method(TyTag::Map), "size", TyTag::Number),
    Row::read(Of::Method(TyTag::Set), "size", TyTag::Number),
    Row { now: 0b10, ..Row::fresh(Of::Namespace("Map"), "groupBy", TyTag::Map) },
    // `Object.groupBy`'s result has no prototype.
    Row { now: 0b10, ..Row::fresh(OBJECT, "groupBy", TyTag::OtherObject) },
    Row { nullable: true, ..Row::pure(OBJECT, "getOwnPropertyDescriptor") },
    Row::fresh(OBJECT, "getOwnPropertyDescriptors", TyTag::PlainObject),
    Row::fresh(OBJECT, "getOwnPropertySymbols", TyTag::Array),
    Row { tag: TyTag::Bool, ..Row::pure(OBJECT, "isExtensible") },
    Row { tag: TyTag::Bool, ..Row::pure(OBJECT, "isSealed") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), ..Row::pure(OBJECT, "seal") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), ..Row::pure(OBJECT, "preventExtensions") },
    Row { writes_arg: Some(0), returns: Returns::Arg(0), throws: true, ..Row::pure(OBJECT, "defineProperties") },
    // `Math`, beside the core's.
    number(MATH, "cbrt"),
    number(MATH, "exp"),
    number(MATH, "expm1"),
    number(MATH, "log1p"),
    number(MATH, "fround"),
    number(MATH, "imul"),
    number(MATH, "clz32"),
    number(MATH, "atan2"),
    number(MATH, "sin"),
    number(MATH, "cos"),
    number(MATH, "tan"),
    number(MATH, "asin"),
    number(MATH, "acos"),
    number(MATH, "atan"),
    // Dates: reading the clock is I/O; an invalid date makes `toISOString` throw and `toJSON` give `null`.
    Row { effects: Effects::IO, ..number(Of::Namespace("Date"), "now") },
    number(Of::Namespace("Date"), "parse"),
    number(Of::Namespace("Date"), "UTC"),
    Row { effects: Effects::IO, ..text(Of::Global, "Date") },
    number(DATE, "getTime"),
    number(DATE, "valueOf"),
    number(DATE, "getFullYear"),
    number(DATE, "getMonth"),
    number(DATE, "getDate"),
    number(DATE, "getDay"),
    number(DATE, "getHours"),
    number(DATE, "getMinutes"),
    number(DATE, "getSeconds"),
    number(DATE, "getMilliseconds"),
    number(DATE, "getTimezoneOffset"),
    number(DATE, "getUTCFullYear"),
    number(DATE, "getUTCMonth"),
    number(DATE, "getUTCDate"),
    number(DATE, "getUTCHours"),
    Row { throws: true, ..text(DATE, "toISOString") },
    Row { nullable: true, ..text(DATE, "toJSON") },
    text(DATE, "toString"),
    text(DATE, "toDateString"),
    text(DATE, "toUTCString"),
    Row { throws: true, ..text(DATE, "toLocaleString") },
    Row { throws: true, ..text(DATE, "toLocaleDateString") },
    Row { throws: true, ..text(DATE, "toLocaleTimeString") },
    set("setTime"),
    set("setFullYear"),
    set("setMonth"),
    set("setDate"),
    set("setHours"),
    set("setMinutes"),
    set("setSeconds"),
    set("setMilliseconds"),
    set("setUTCFullYear"),
    set("setUTCDate"),
    set("setUTCHours"),
    // Weak references may have been collected.
    Row::fresh(Of::New, "WeakRef", TyTag::WeakRef),
    Row { nullable: true, ..Row::pure(Of::Method(TyTag::WeakRef), "deref") },
    // Errors.
    Row::read(Of::Method(TyTag::Error), "message", TyTag::String),
    Row { nullable: true, ..Row::read(Of::Method(TyTag::Error), "stack", TyTag::String) },
    Row::read(Of::Method(TyTag::Error), "name", TyTag::String),
    Row::read(Of::Method(TyTag::Error), "cause", TyTag::Unknown),
    Row::fresh(Of::New, "EvalError", TyTag::Error),
    Row::fresh(Of::New, "URIError", TyTag::Error),
    Row::fresh(Of::New, "DOMException", TyTag::Error),
    Row::fresh(Of::Global, "SyntaxError", TyTag::Error),
    Row::fresh(Of::Global, "ReferenceError", TyTag::Error),
    Row::fresh(Of::Global, "AggregateError", TyTag::Error),
    // Text encoding.
    Row::fresh(Of::New, "TextEncoder", TyTag::OtherObject),
    Row { throws: true, ..Row::fresh(Of::New, "TextDecoder", TyTag::OtherObject) },
    Row { now: 0b10, throws: true, ..Row::fresh(Of::Namespace("Array"), "fromAsync", TyTag::Promise) },
];
