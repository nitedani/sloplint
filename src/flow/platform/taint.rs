//! Where outside text enters (sources), where the platform parses text as code, markup, a URL, a path,
//! a pattern or a shell command (sinks), and what removes the danger for one context (sanitizers).

use super::protocol::{HEADERS, MESSAGE_EVENT, READABLE_STREAM, REQUEST, URL, URL_SEARCH_PARAMS};
use super::{EVERY_ARG, Of, Returns, Row};
use crate::model::{Effects, MutationKind, SinkKind, TaintSet, TyTag};

/// Sanitizers, by bit of `TaintFlow::sanitized` and `Row::sanitizes`: the contexts a result is safe in.
/// `encodeURIComponent`: a URL query value or path segment.
pub const URL_COMPONENT: u16 = 1;
/// `encodeURI`: a whole URL, not a component of one.
pub const URL_TEXT: u16 = 1 << 1;
/// `path.basename`: a file name with no directory part.
pub const BASENAME: u16 = 1 << 2;
/// `Number`, `parseInt`: no text left.
pub const NUMBER: u16 = 1 << 3;
/// `JSON.stringify`: a JavaScript string literal; not safe in script data until `<` is escaped.
pub const JSON_LITERAL: u16 = 1 << 4;
/// `RegExp.escape`: literal text inside a pattern.
pub const PATTERN: u16 = 1 << 5;
/// `CSS.escape`: an identifier inside a selector.
pub const CSS_IDENTIFIER: u16 = 1 << 6;

const LOCATION: Of = Of::Namespace("location");
const DOCUMENT: Of = Of::Namespace("document");
const REQUEST_: Of = Of::Method(REQUEST);

/// A property read whose value an attacker can choose.
const fn source(of: Of, member: &'static str, taint: TaintSet) -> Row {
    Row { source: taint, ..Row::read(of, member, TyTag::String) }
}

/// A store into a property that parses the stored text as markup.
const fn markup(member: &'static str) -> Row {
    Row { sink: Some((SinkKind::Html, 0)), ..Row::read(Of::Any, member, TyTag::String) }
}

/// A request body read: what the client sent.
const fn body(member: &'static str, resolves: TyTag) -> Row {
    Row { source: TaintSet::REQUEST, throws: true, ..Row::promise(REQUEST_, member, Effects::IO, resolves) }
}

pub static ROWS: &[Row] = &[
    // The page's own address and what navigated to it. A store into `href` navigates: a `javascript:`
    // URL runs as code.
    Row { sink: Some((SinkKind::Code, 0)), ..source(LOCATION, "href", TaintSet::URL) },
    source(LOCATION, "search", TaintSet::URL),
    source(LOCATION, "hash", TaintSet::URL),
    source(LOCATION, "pathname", TaintSet::URL),
    source(LOCATION, "host", TaintSet::URL),
    source(LOCATION, "hostname", TaintSet::URL),
    Row { sink: Some((SinkKind::Code, 0)), ..Row::io(LOCATION, "assign") },
    Row { sink: Some((SinkKind::Code, 0)), ..Row::io(LOCATION, "replace") },
    Row::io(LOCATION, "reload"),
    source(DOCUMENT, "URL", TaintSet::URL),
    source(DOCUMENT, "documentURI", TaintSet::URL),
    source(DOCUMENT, "baseURI", TaintSet::URL),
    source(DOCUMENT, "referrer", TaintSet::URL),
    source(DOCUMENT, "cookie", TaintSet::STORAGE),
    source(Of::Namespace("window"), "name", TaintSet::URL),
    Row { sink: Some((SinkKind::Code, 0)), nullable: true, ..Row::io(Of::Namespace("window"), "open") },
    Row { sink: Some((SinkKind::Html, EVERY_ARG)), ..Row::io(DOCUMENT, "write") },
    Row { sink: Some((SinkKind::Html, EVERY_ARG)), ..Row::io(DOCUMENT, "writeln") },
    // Markup sinks on any element.
    markup("innerHTML"),
    markup("outerHTML"),
    markup("srcdoc"),
    Row { sink: Some((SinkKind::Html, 1)), throws: true, ..Row::io(Of::Any, "insertAdjacentHTML") },
    Row { sink: Some((SinkKind::Html, 0)), ..Row::io(Of::Any, "setHTMLUnsafe") },
    Row { sink: Some((SinkKind::Html, 0)), returns: Returns::Fresh, ..Row::pure(Of::Any, "createContextualFragment") },
    // Storage, and what a person types.
    Row {
        source: TaintSet::STORAGE,
        nullable: true,
        throws: true,
        tag: TyTag::String,
        ..Row::io(Of::Namespace("localStorage"), "getItem")
    },
    Row { throws: true, ..Row::io(Of::Namespace("localStorage"), "setItem") },
    Row { throws: true, ..Row::io(Of::Namespace("localStorage"), "removeItem") },
    Row { throws: true, ..Row::io(Of::Namespace("localStorage"), "clear") },
    Row {
        source: TaintSet::STORAGE,
        nullable: true,
        throws: true,
        tag: TyTag::String,
        ..Row::io(Of::Namespace("sessionStorage"), "getItem")
    },
    Row { throws: true, ..Row::io(Of::Namespace("sessionStorage"), "setItem") },
    Row { throws: true, ..Row::io(Of::Namespace("sessionStorage"), "removeItem") },
    Row { throws: true, ..Row::io(Of::Namespace("sessionStorage"), "clear") },
    Row { source: TaintSet::TEXT, nullable: true, tag: TyTag::String, ..Row::io(Of::Global, "prompt") },
    Row { tag: TyTag::Bool, ..Row::io(Of::Global, "confirm") },
    Row::io(Of::Global, "alert"),
    // A message from another window: its `origin` says who sent it.
    source(Of::Method(MESSAGE_EVENT), "data", TaintSet::REQUEST),
    Row::read(Of::Method(MESSAGE_EVENT), "origin", TyTag::String),
    Row { nullable: true, ..Row::read(Of::Method(MESSAGE_EVENT), "source", TyTag::Unknown) },
    Row { throws: true, ..Row::io(Of::Global, "postMessage") },
    // An incoming request: everything in it is the client's.
    body("json", TyTag::Unknown),
    body("text", TyTag::String),
    body("formData", TyTag::Unknown),
    body("arrayBuffer", TyTag::Unknown),
    body("blob", TyTag::Unknown),
    body("bytes", TyTag::Unknown),
    source(REQUEST_, "url", TaintSet::URL),
    Row::read(REQUEST_, "method", TyTag::String),
    Row { source: TaintSet::REQUEST, ..Row::read(REQUEST_, "headers", HEADERS) },
    Row { source: TaintSet::REQUEST, nullable: true, ..Row::read(REQUEST_, "body", READABLE_STREAM) },
    Row { source: TaintSet::REQUEST, nullable: true, tag: TyTag::String, ..Row::pure(Of::Method(HEADERS), "get") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Method(HEADERS), "has") },
    Row { receiver: MutationKind::Writes, throws: true, ..Row::pure(Of::Method(HEADERS), "set") },
    Row { receiver: MutationKind::Appends, throws: true, ..Row::pure(Of::Method(HEADERS), "append") },
    Row { receiver: MutationKind::Writes, ..Row::pure(Of::Method(HEADERS), "delete") },
    // URLs: parsing throws on bad input; the parsed components carry what the input carried.
    Row { throws: true, ..Row::fresh(Of::New, "URL", URL) },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Namespace("URL"), "canParse") },
    Row { nullable: true, ..Row::fresh(Of::Namespace("URL"), "parse", URL) },
    Row::read(Of::Method(URL), "href", TyTag::String),
    Row::read(Of::Method(URL), "origin", TyTag::String),
    Row::read(Of::Method(URL), "protocol", TyTag::String),
    Row::read(Of::Method(URL), "host", TyTag::String),
    Row::read(Of::Method(URL), "hostname", TyTag::String),
    Row::read(Of::Method(URL), "pathname", TyTag::String),
    Row::read(Of::Method(URL), "search", TyTag::String),
    Row::read(Of::Method(URL), "hash", TyTag::String),
    Row::read(Of::Method(URL), "searchParams", URL_SEARCH_PARAMS),
    Row { tag: TyTag::String, ..Row::pure(Of::Method(URL), "toString") },
    Row::fresh(Of::New, "URLSearchParams", URL_SEARCH_PARAMS),
    Row { nullable: true, tag: TyTag::String, ..Row::pure(Of::Method(URL_SEARCH_PARAMS), "get") },
    Row::fresh(Of::Method(URL_SEARCH_PARAMS), "getAll", TyTag::Array),
    Row { tag: TyTag::Bool, ..Row::pure(Of::Method(URL_SEARCH_PARAMS), "has") },
    Row { receiver: MutationKind::Writes, ..Row::pure(Of::Method(URL_SEARCH_PARAMS), "set") },
    Row { receiver: MutationKind::Appends, ..Row::pure(Of::Method(URL_SEARCH_PARAMS), "append") },
    Row { receiver: MutationKind::Writes, ..Row::pure(Of::Method(URL_SEARCH_PARAMS), "delete") },
    Row { tag: TyTag::String, sanitizes: URL_COMPONENT, ..Row::pure(Of::Method(URL_SEARCH_PARAMS), "toString") },
    // Code from text.
    Row { sink: Some((SinkKind::Code, 0)), throws: true, ..Row::io(Of::Global, "eval") },
    Row { sink: Some((SinkKind::Code, EVERY_ARG)), throws: true, ..Row::fresh(Of::Global, "Function", TyTag::Function) },
    Row { sink: Some((SinkKind::Code, EVERY_ARG)), throws: true, ..Row::fresh(Of::New, "Function", TyTag::Function) },
    Row { sink: Some((SinkKind::Pattern, 0)), throws: true, ..Row::fresh(Of::Global, "RegExp", TyTag::Regex) },
    // A request the page sends when it unloads.
    Row { sink: Some((SinkKind::Fetch, 0)), tag: TyTag::Bool, ..Row::io(Of::Namespace("navigator"), "sendBeacon") },
    // Sanitizers beside the core's URI encoders and number conversions.
    Row { sanitizes: PATTERN, tag: TyTag::String, ..Row::pure(Of::Namespace("RegExp"), "escape") },
    Row { sanitizes: CSS_IDENTIFIER, tag: TyTag::String, ..Row::pure(Of::Namespace("CSS"), "escape") },
    // Randomness for keys and tokens.
    Row { writes_arg: Some(0), returns: Returns::Arg(0), throws: true, ..Row::io(Of::Namespace("crypto"), "getRandomValues") },
    Row { tag: TyTag::String, ..Row::io(Of::Namespace("crypto"), "randomUUID") },
];
