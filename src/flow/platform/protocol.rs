//! Handles and the protocols that own them: what opens a timer, a listener, a response body, a reader
//! lock, a socket or an observer, and what closes it again. Node's handles are opened in `node.rs`.

use super::{EVERY_ARG, Of, On, Returns, Row};
use crate::model::{Effects, MutationKind, Protocol, SinkKind, TyTag};

/// The platform's handle types, by `TyTag::Handle` index.
#[cfg_attr(not(test), expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet"))]
pub static HANDLES: &[&str] = &[
    "Response",
    "Request",
    "Headers",
    "ReadableStream",
    "ReadableStreamDefaultReader",
    "WritableStream",
    "WritableStreamDefaultWriter",
    "AbortController",
    "AbortSignal",
    "URL",
    "URLSearchParams",
    "Observer",
    "WebSocket",
    "EventSource",
    "Worker",
    "MessagePort",
    "MessageEvent",
    "EventEmitter",
    "Readable",
    "Writable",
    "FileHandle",
    "Server",
    "ServerResponse",
    "ClientRequest",
    "Socket",
    "ChildProcess",
    "FSWatcher",
    "Hash",
    "Interface",
];

pub const RESPONSE: TyTag = TyTag::Handle(0);
pub const REQUEST: TyTag = TyTag::Handle(1);
pub const HEADERS: TyTag = TyTag::Handle(2);
pub const READABLE_STREAM: TyTag = TyTag::Handle(3);
pub const READER: TyTag = TyTag::Handle(4);
pub const WRITABLE_STREAM: TyTag = TyTag::Handle(5);
pub const WRITER: TyTag = TyTag::Handle(6);
pub const ABORT_CONTROLLER: TyTag = TyTag::Handle(7);
pub const ABORT_SIGNAL: TyTag = TyTag::Handle(8);
pub const URL: TyTag = TyTag::Handle(9);
pub const URL_SEARCH_PARAMS: TyTag = TyTag::Handle(10);
pub const OBSERVER: TyTag = TyTag::Handle(11);
pub const WEB_SOCKET: TyTag = TyTag::Handle(12);
pub const EVENT_SOURCE: TyTag = TyTag::Handle(13);
pub const WORKER: TyTag = TyTag::Handle(14);
pub const MESSAGE_PORT: TyTag = TyTag::Handle(15);
pub const MESSAGE_EVENT: TyTag = TyTag::Handle(16);
pub const EVENT_EMITTER: TyTag = TyTag::Handle(17);
pub const NODE_READABLE: TyTag = TyTag::Handle(18);
pub const NODE_WRITABLE: TyTag = TyTag::Handle(19);
pub const FILE_HANDLE: TyTag = TyTag::Handle(20);
pub const SERVER: TyTag = TyTag::Handle(21);
pub const SERVER_RESPONSE: TyTag = TyTag::Handle(22);
pub const CLIENT_REQUEST: TyTag = TyTag::Handle(23);
pub const SOCKET: TyTag = TyTag::Handle(24);
pub const CHILD_PROCESS: TyTag = TyTag::Handle(25);
pub const WATCHER: TyTag = TyTag::Handle(26);
pub const HASH: TyTag = TyTag::Handle(27);
pub const READLINE: TyTag = TyTag::Handle(28);

/// What a protocol owns, and the options of its acquiring call that release it without a call.
#[cfg_attr(not(test), expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet"))]
#[derive(Debug)]
pub struct ProtocolDef {
    #[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
    pub name: &'static str,
    /// The value that owes the release: the handle, or the receiver a listener was added to.
    pub handle: TyTag,
    /// `{ once: true }`, `{ signal }`: options of the acquiring call after which nothing is owed.
    #[expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet")]
    pub released_by_options: &'static [&'static str],
}

/// The protocols, by `Protocol` index.
#[cfg_attr(not(test), expect(dead_code, reason = "the Wave-5 engines do not read this specification data yet"))]
pub static PROTOCOLS: &[ProtocolDef] = &[
    ProtocolDef { name: "timeout", handle: TyTag::Unknown, released_by_options: &[] },
    ProtocolDef { name: "interval", handle: TyTag::Unknown, released_by_options: &[] },
    ProtocolDef { name: "immediate", handle: TyTag::Unknown, released_by_options: &[] },
    ProtocolDef { name: "animation frame", handle: TyTag::Number, released_by_options: &[] },
    ProtocolDef { name: "idle callback", handle: TyTag::Number, released_by_options: &[] },
    ProtocolDef { name: "listener", handle: TyTag::Unknown, released_by_options: &["once", "signal"] },
    ProtocolDef { name: "response body", handle: RESPONSE, released_by_options: &[] },
    ProtocolDef { name: "reader lock", handle: READER, released_by_options: &[] },
    ProtocolDef { name: "writer lock", handle: WRITER, released_by_options: &[] },
    ProtocolDef { name: "abort controller", handle: ABORT_CONTROLLER, released_by_options: &[] },
    ProtocolDef { name: "observer", handle: OBSERVER, released_by_options: &[] },
    ProtocolDef { name: "connection", handle: TyTag::Unknown, released_by_options: &["signal"] },
    ProtocolDef { name: "worker", handle: WORKER, released_by_options: &[] },
    ProtocolDef { name: "message port", handle: MESSAGE_PORT, released_by_options: &[] },
    ProtocolDef { name: "object URL", handle: TyTag::String, released_by_options: &[] },
    ProtocolDef { name: "file handle", handle: FILE_HANDLE, released_by_options: &[] },
    ProtocolDef { name: "file descriptor", handle: TyTag::Number, released_by_options: &[] },
    ProtocolDef { name: "watcher", handle: WATCHER, released_by_options: &["signal"] },
    ProtocolDef { name: "listening server", handle: SERVER, released_by_options: &["signal"] },
    ProtocolDef { name: "response end", handle: SERVER_RESPONSE, released_by_options: &[] },
    ProtocolDef { name: "readline interface", handle: READLINE, released_by_options: &["signal"] },
];

pub const TIMEOUT: Protocol = Protocol(0);
pub const INTERVAL: Protocol = Protocol(1);
pub const IMMEDIATE: Protocol = Protocol(2);
pub const ANIMATION_FRAME: Protocol = Protocol(3);
pub const IDLE_CALLBACK: Protocol = Protocol(4);
pub const LISTENER: Protocol = Protocol(5);
pub const RESPONSE_BODY: Protocol = Protocol(6);
pub const READER_LOCK: Protocol = Protocol(7);
pub const WRITER_LOCK: Protocol = Protocol(8);
pub const ABORT: Protocol = Protocol(9);
pub const OBSERVING: Protocol = Protocol(10);
pub const CONNECTION: Protocol = Protocol(11);
pub const WORKER_THREAD: Protocol = Protocol(12);
pub const PORT: Protocol = Protocol(13);
pub const OBJECT_URL: Protocol = Protocol(14);
pub const FILE: Protocol = Protocol(15);
pub const DESCRIPTOR: Protocol = Protocol(16);
pub const WATCHING: Protocol = Protocol(17);
pub const LISTENING: Protocol = Protocol(18);
pub const RESPONSE_END: Protocol = Protocol(19);
pub const LINE_READER: Protocol = Protocol(20);

/// Registers a callback that runs later and holds something until it is released.
const HOLDS: Effects = Effects::SCHEDULES.with(Effects::ACQUIRES);

const fn opens(of: Of, member: &'static str, tag: TyTag, protocol: Protocol) -> Row {
    Row { returns: Returns::Fresh, tag, acquires: Some((protocol, On::Result)), effects: Effects::ACQUIRES, ..Row::PURE }.at(of, member)
}

const fn closes(of: Of, member: &'static str, protocol: Protocol) -> Row {
    Row { effects: Effects::IO, releases: Some((protocol, On::Receiver)), ..Row::PURE }.at(of, member)
}

const fn read(of: Of, member: &'static str, tag: TyTag) -> Row {
    Row::read(of, member, tag)
}

const ANY: Of = Of::Any;
const RESPONSE_: Of = Of::Method(RESPONSE);
const STREAM: Of = Of::Method(READABLE_STREAM);
const READER_: Of = Of::Method(READER);
const WRITABLE: Of = Of::Method(WRITABLE_STREAM);
const WRITER_: Of = Of::Method(WRITER);
const CONTROLLER: Of = Of::Method(ABORT_CONTROLLER);
const SIGNAL: Of = Of::Method(ABORT_SIGNAL);
const OBSERVER_: Of = Of::Method(OBSERVER);

pub static ROWS: &[Row] = &[
    // `fetch` and the body of its response: read once, or cancelled.
    Row {
        sink: Some((SinkKind::Fetch, 0)),
        acquires: Some((RESPONSE_BODY, On::Result)),
        throws: true,
        ..Row::promise(Of::Global, "fetch", Effects::IO.with(Effects::ACQUIRES), RESPONSE)
    },
    Row { releases: Some((RESPONSE_BODY, On::Receiver)), throws: true, ..Row::promise(RESPONSE_, "json", Effects::IO, TyTag::Unknown) },
    Row { releases: Some((RESPONSE_BODY, On::Receiver)), throws: true, ..Row::promise(RESPONSE_, "text", Effects::IO, TyTag::String) },
    Row {
        releases: Some((RESPONSE_BODY, On::Receiver)),
        throws: true,
        ..Row::promise(RESPONSE_, "arrayBuffer", Effects::IO, TyTag::Unknown)
    },
    Row { releases: Some((RESPONSE_BODY, On::Receiver)), throws: true, ..Row::promise(RESPONSE_, "blob", Effects::IO, TyTag::Unknown) },
    Row { releases: Some((RESPONSE_BODY, On::Receiver)), throws: true, ..Row::promise(RESPONSE_, "formData", Effects::IO, TyTag::Unknown) },
    Row { releases: Some((RESPONSE_BODY, On::Receiver)), throws: true, ..Row::promise(RESPONSE_, "bytes", Effects::IO, TyTag::Unknown) },
    Row { throws: true, ..opens(RESPONSE_, "clone", RESPONSE, RESPONSE_BODY) },
    read(RESPONSE_, "ok", TyTag::Bool),
    read(RESPONSE_, "status", TyTag::Number),
    read(RESPONSE_, "statusText", TyTag::String),
    read(RESPONSE_, "headers", HEADERS),
    Row { nullable: true, ..read(RESPONSE_, "body", READABLE_STREAM) },
    read(RESPONSE_, "bodyUsed", TyTag::Bool),
    read(RESPONSE_, "redirected", TyTag::Bool),
    Row::fresh(Of::New, "Response", RESPONSE),
    Row::fresh(Of::New, "Headers", HEADERS),
    Row { throws: true, ..Row::fresh(Of::New, "Request", REQUEST) },
    // Streams: a reader or writer holds the stream's lock until it releases it.
    Row { throws: true, ..opens(STREAM, "getReader", READER, READER_LOCK) },
    Row { throws: true, ..Row::promise(STREAM, "cancel", Effects::IO, TyTag::Undefined) },
    Row { throws: true, ..Row::promise(STREAM, "pipeTo", Effects::IO, TyTag::Undefined) },
    Row::fresh(STREAM, "pipeThrough", READABLE_STREAM),
    Row::fresh(STREAM, "tee", TyTag::Array),
    read(STREAM, "locked", TyTag::Bool),
    Row { throws: true, ..Row::promise(READER_, "read", Effects::IO, TyTag::PlainObject) },
    Row { releases: Some((READER_LOCK, On::Receiver)), ..Row::pure(READER_, "releaseLock") },
    Row { releases: Some((READER_LOCK, On::Receiver)), ..Row::promise(READER_, "cancel", Effects::IO, TyTag::Undefined) },
    read(READER_, "closed", TyTag::Promise),
    Row { throws: true, ..opens(WRITABLE, "getWriter", WRITER, WRITER_LOCK) },
    Row { throws: true, ..Row::promise(WRITABLE, "close", Effects::IO, TyTag::Undefined) },
    Row { throws: true, ..Row::promise(WRITABLE, "abort", Effects::IO, TyTag::Undefined) },
    Row { throws: true, ..Row::promise(WRITER_, "write", Effects::IO, TyTag::Undefined) },
    Row { releases: Some((WRITER_LOCK, On::Receiver)), throws: true, ..Row::promise(WRITER_, "close", Effects::IO, TyTag::Undefined) },
    Row { releases: Some((WRITER_LOCK, On::Receiver)), ..Row::pure(WRITER_, "releaseLock") },
    Row { releases: Some((WRITER_LOCK, On::Receiver)), ..Row::promise(WRITER_, "abort", Effects::IO, TyTag::Undefined) },
    // Cancellation.
    opens(Of::New, "AbortController", ABORT_CONTROLLER, ABORT),
    Row { receiver: MutationKind::Writes, releases: Some((ABORT, On::Receiver)), ..Row::pure(CONTROLLER, "abort") },
    read(CONTROLLER, "signal", ABORT_SIGNAL),
    Row { effects: Effects::IO.with(Effects::SCHEDULES), ..Row::fresh(Of::Namespace("AbortSignal"), "timeout", ABORT_SIGNAL) },
    Row::fresh(Of::Namespace("AbortSignal"), "any", ABORT_SIGNAL),
    Row::fresh(Of::Namespace("AbortSignal"), "abort", ABORT_SIGNAL),
    Row { throws: true, ..Row::pure(SIGNAL, "throwIfAborted") },
    read(SIGNAL, "aborted", TyTag::Bool),
    read(SIGNAL, "reason", TyTag::Unknown),
    // Listeners on any event target; the callback runs later.
    Row { later: 0b10, effects: HOLDS, acquires: Some((LISTENER, On::Receiver)), ..Row::pure(ANY, "addEventListener") },
    Row { effects: Effects::IO, releases: Some((LISTENER, On::Receiver)), ..Row::pure(ANY, "removeEventListener") },
    Row { effects: Effects::IO, tag: TyTag::Bool, ..Row::pure(ANY, "dispatchEvent") },
    // Observers watch until they disconnect.
    Row { later: 1, ..opens(Of::New, "MutationObserver", OBSERVER, OBSERVING) },
    Row { later: 1, ..opens(Of::New, "ResizeObserver", OBSERVER, OBSERVING) },
    Row { later: 1, ..opens(Of::New, "IntersectionObserver", OBSERVER, OBSERVING) },
    Row { later: 1, ..opens(Of::New, "PerformanceObserver", OBSERVER, OBSERVING) },
    Row { effects: Effects::IO, throws: true, ..Row::pure(OBSERVER_, "observe") },
    Row::io(OBSERVER_, "unobserve"),
    closes(OBSERVER_, "disconnect", OBSERVING),
    Row::fresh(OBSERVER_, "takeRecords", TyTag::Array),
    // Connections, workers and channels stay open until closed.
    Row {
        effects: Effects::IO.with(Effects::ACQUIRES),
        sink: Some((SinkKind::Fetch, 0)),
        throws: true,
        ..opens(Of::New, "WebSocket", WEB_SOCKET, CONNECTION)
    },
    Row {
        effects: Effects::IO.with(Effects::ACQUIRES),
        sink: Some((SinkKind::Fetch, 0)),
        throws: true,
        ..opens(Of::New, "EventSource", EVENT_SOURCE, CONNECTION)
    },
    Row { throws: true, ..Row::io(Of::Method(WEB_SOCKET), "send") },
    closes(Of::Method(WEB_SOCKET), "close", CONNECTION),
    closes(Of::Method(EVENT_SOURCE), "close", CONNECTION),
    Row {
        effects: Effects::IO.with(Effects::ACQUIRES),
        sink: Some((SinkKind::Code, 0)),
        throws: true,
        ..opens(Of::New, "Worker", WORKER, WORKER_THREAD)
    },
    Row { effects: Effects::IO.with(Effects::ACQUIRES), throws: true, ..opens(Of::New, "SharedWorker", WORKER, WORKER_THREAD) },
    Row { throws: true, ..Row::io(Of::Method(WORKER), "postMessage") },
    closes(Of::Method(WORKER), "terminate", WORKER_THREAD),
    opens(Of::New, "BroadcastChannel", MESSAGE_PORT, PORT),
    Row::fresh(Of::New, "MessageChannel", TyTag::PlainObject),
    Row { throws: true, ..Row::io(Of::Method(MESSAGE_PORT), "postMessage") },
    Row::io(Of::Method(MESSAGE_PORT), "start"),
    closes(Of::Method(MESSAGE_PORT), "close", PORT),
    // An object URL keeps its blob alive until revoked.
    Row { effects: Effects::IO.with(Effects::ACQUIRES), tag: TyTag::String, acquires: Some((OBJECT_URL, On::Result)), ..Row::PURE }
        .at(Of::Namespace("URL"), "createObjectURL"),
    Row { effects: Effects::IO, releases: Some((OBJECT_URL, On::Arg(0))), ..Row::PURE }.at(Of::Namespace("URL"), "revokeObjectURL"),
    // Idle callbacks, beside the timers of the core table.
    Row { later: 1, effects: HOLDS.with(Effects::IO), tag: TyTag::Number, acquires: Some((IDLE_CALLBACK, On::Result)), ..Row::PURE }
        .at(Of::Global, "requestIdleCallback"),
    Row { effects: Effects::IO, releases: Some((IDLE_CALLBACK, On::Arg(0))), ..Row::PURE }.at(Of::Global, "cancelIdleCallback"),
    // Scripts a worker loads run as code.
    Row { effects: Effects::IO, sink: Some((SinkKind::Code, EVERY_ARG)), throws: true, ..Row::PURE }.at(Of::Global, "importScripts"),
];
