//! Node's built-in modules (`node:fs`, `node:child_process`, …) and `process`: blocking calls, paths
//! read and written, shells and code run, secrets made, and the handles they open.

use super::protocol::{
    CHILD_PROCESS, CLIENT_REQUEST, DESCRIPTOR, EVENT_EMITTER, FILE, FILE_HANDLE, HASH, LINE_READER, LISTENER, LISTENING, NODE_READABLE,
    NODE_WRITABLE, READLINE, RESPONSE_END, SERVER, SERVER_RESPONSE, SOCKET, URL, WATCHER, WATCHING,
};
use super::taint::BASENAME;
use super::{Contract, EVERY_ARG, Of, On, Returns, Row};
use crate::model::{Effects, MutationKind, SinkKind, TaintSet, TyTag};

const FS: Of = Of::Module("fs");
const FS_PROMISES: Of = Of::Module("fs/promises");
const CHILD: Of = Of::Module("child_process");
const PATH: Of = Of::Module("path");
const CRYPTO: Of = Of::Module("crypto");
const PROCESS: Of = Of::Namespace("process");
const EMITTER: Of = Of::Method(EVENT_EMITTER);

/// A synchronous call that waits on the file system or another process, and throws when it fails.
const BLOCKING: Effects = Effects::IO.with(Effects::BLOCKS);
/// A call whose last arguments include a callback run once the work is done.
const CALLBACK: u8 = 0b1110;

/// A file system call whose first argument is a path.
const fn fs(of: Of, member: &'static str, effects: Effects) -> Row {
    Row { of, member, effects, sink: Some((SinkKind::FsPath, 0)), throws: true, ..Row::PURE }
}

/// A synchronous file system call whose first argument is a path.
const fn fs_sync(member: &'static str) -> Row {
    fs(FS, member, BLOCKING)
}

/// A callback-taking file system call whose first argument is a path.
const fn fs_callback(member: &'static str) -> Row {
    Row { later: CALLBACK, ..fs(FS, member, Effects::IO.with(Effects::SCHEDULES)) }
}

/// A promise-returning file system call whose first argument is a path.
const fn fs_promise(member: &'static str, resolves: TyTag) -> Row {
    Row { sink: Some((SinkKind::FsPath, 0)), throws: true, ..Row::promise(FS_PROMISES, member, Effects::IO, resolves) }
}

const fn path(member: &'static str) -> Row {
    Row { tag: TyTag::String, ..Row::pure(PATH, member) }
}

pub static ROWS: &[Row] = &[
    // `fs`, synchronous: each blocks the event loop.
    Row { source: TaintSet::TEXT, ..fs_sync("readFileSync") },
    Row { tag: TyTag::Array, returns: Returns::Fresh, source: TaintSet::PATH, ..fs_sync("readdirSync") },
    fs_sync("writeFileSync"),
    fs_sync("appendFileSync"),
    Row { tag: TyTag::Bool, throws: false, ..fs_sync("existsSync") },
    Row { returns: Returns::Fresh, ..fs_sync("statSync") },
    Row { returns: Returns::Fresh, ..fs_sync("lstatSync") },
    fs_sync("accessSync"),
    fs_sync("mkdirSync"),
    Row { tag: TyTag::String, source: TaintSet::PATH, ..fs_sync("mkdtempSync") },
    fs_sync("rmSync"),
    fs_sync("rmdirSync"),
    fs_sync("unlinkSync"),
    fs_sync("renameSync"),
    fs_sync("copyFileSync"),
    fs_sync("cpSync"),
    fs_sync("symlinkSync"),
    Row { tag: TyTag::String, source: TaintSet::PATH, ..fs_sync("readlinkSync") },
    Row { tag: TyTag::String, source: TaintSet::PATH, ..fs_sync("realpathSync") },
    fs_sync("chmodSync"),
    fs_sync("utimesSync"),
    fs_sync("truncateSync"),
    Row { tag: TyTag::Number, acquires: Some((DESCRIPTOR, On::Result)), ..fs_sync("openSync") },
    Row { effects: BLOCKING, throws: true, releases: Some((DESCRIPTOR, On::Arg(0))), ..Row::PURE }.at(FS, "closeSync"),
    Row { effects: BLOCKING, throws: true, writes_arg: Some(1), ..Row::PURE }.at(FS, "readSync"),
    Row { effects: BLOCKING, throws: true, ..Row::PURE }.at(FS, "writeSync"),
    // `fs`, with callbacks.
    Row { source: TaintSet::TEXT, ..fs_callback("readFile") },
    Row { source: TaintSet::PATH, ..fs_callback("readdir") },
    fs_callback("writeFile"),
    fs_callback("appendFile"),
    fs_callback("stat"),
    fs_callback("access"),
    fs_callback("mkdir"),
    fs_callback("rm"),
    fs_callback("unlink"),
    fs_callback("rename"),
    fs_callback("copyFile"),
    Row { acquires: Some((DESCRIPTOR, On::Result)), ..fs_callback("open") },
    Row { later: 0b10, effects: Effects::IO.with(Effects::SCHEDULES), releases: Some((DESCRIPTOR, On::Arg(0))), ..Row::PURE }
        .at(FS, "close"),
    // `fs`, streams and watchers.
    Row { tag: NODE_READABLE, returns: Returns::Fresh, source: TaintSet::TEXT, ..fs(FS, "createReadStream", Effects::IO) },
    Row { tag: NODE_WRITABLE, returns: Returns::Fresh, ..fs(FS, "createWriteStream", Effects::IO) },
    Row {
        tag: WATCHER,
        returns: Returns::Fresh,
        later: 0b110,
        acquires: Some((WATCHING, On::Result)),
        ..fs(FS, "watch", Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES))
    },
    Row {
        later: 0b110,
        acquires: Some((WATCHING, On::Receiver)),
        ..fs(FS, "watchFile", Effects::IO.with(Effects::SCHEDULES).with(Effects::ACQUIRES))
    },
    Row { effects: Effects::IO, releases: Some((WATCHING, On::Receiver)), ..Row::PURE }.at(FS, "unwatchFile"),
    Row { effects: Effects::IO, releases: Some((WATCHING, On::Receiver)), ..Row::PURE }.at(Of::Method(WATCHER), "close"),
    // `fs/promises`, and the file handle `open` resolves to.
    Row { source: TaintSet::TEXT, ..fs_promise("readFile", TyTag::Unknown) },
    Row { source: TaintSet::PATH, ..fs_promise("readdir", TyTag::Array) },
    fs_promise("writeFile", TyTag::Undefined),
    fs_promise("appendFile", TyTag::Undefined),
    fs_promise("stat", TyTag::Unknown),
    fs_promise("lstat", TyTag::Unknown),
    fs_promise("access", TyTag::Undefined),
    fs_promise("mkdir", TyTag::Unknown),
    Row { source: TaintSet::PATH, ..fs_promise("mkdtemp", TyTag::String) },
    fs_promise("rm", TyTag::Undefined),
    fs_promise("unlink", TyTag::Undefined),
    fs_promise("rename", TyTag::Undefined),
    fs_promise("copyFile", TyTag::Undefined),
    fs_promise("cp", TyTag::Undefined),
    Row { source: TaintSet::PATH, ..fs_promise("realpath", TyTag::String) },
    Row { acquires: Some((FILE, On::Result)), ..fs_promise("open", FILE_HANDLE) },
    Row { releases: Some((FILE, On::Receiver)), ..Row::promise(Of::Method(FILE_HANDLE), "close", Effects::IO, TyTag::Undefined) },
    Row { source: TaintSet::TEXT, throws: true, ..Row::promise(Of::Method(FILE_HANDLE), "readFile", Effects::IO, TyTag::Unknown) },
    Row { throws: true, ..Row::promise(Of::Method(FILE_HANDLE), "writeFile", Effects::IO, TyTag::Undefined) },
    Row { throws: true, ..Row::promise(Of::Method(FILE_HANDLE), "read", Effects::IO, TyTag::PlainObject) },
    Row { throws: true, ..Row::promise(Of::Method(FILE_HANDLE), "write", Effects::IO, TyTag::PlainObject) },
    Row { throws: true, ..Row::promise(Of::Method(FILE_HANDLE), "stat", Effects::IO, TyTag::Unknown) },
    // `child_process`: a shell parses the command of `exec`; `spawn` and `execFile` take argument arrays.
    Row { later: CALLBACK, sink: Some((SinkKind::Shell, 0)), tag: CHILD_PROCESS, returns: Returns::Fresh, ..Row::io(CHILD, "exec") },
    Row { effects: BLOCKING, sink: Some((SinkKind::Shell, 0)), throws: true, source: TaintSet::TEXT, ..Row::PURE }.at(CHILD, "execSync"),
    Row { tag: CHILD_PROCESS, returns: Returns::Fresh, throws: true, ..Row::io(CHILD, "spawn") },
    Row { effects: BLOCKING, returns: Returns::Fresh, throws: true, ..Row::PURE }.at(CHILD, "spawnSync"),
    Row { later: CALLBACK, tag: CHILD_PROCESS, returns: Returns::Fresh, throws: true, ..Row::io(CHILD, "execFile") },
    Row { effects: BLOCKING, throws: true, source: TaintSet::TEXT, ..Row::PURE }.at(CHILD, "execFileSync"),
    Row { tag: CHILD_PROCESS, returns: Returns::Fresh, throws: true, sink: Some((SinkKind::Code, 0)), ..Row::io(CHILD, "fork") },
    Row { tag: TyTag::Bool, ..Row::io(Of::Method(CHILD_PROCESS), "kill") },
    // `path`: string arithmetic; only `basename` keeps a value inside a directory.
    path("join"),
    path("resolve"),
    path("normalize"),
    path("dirname"),
    path("extname"),
    path("relative"),
    path("format"),
    path("toNamespacedPath"),
    Row { sanitizes: BASENAME, ..path("basename") },
    Row { tag: TyTag::Bool, ..Row::pure(PATH, "isAbsolute") },
    Row::fresh(PATH, "parse", TyTag::PlainObject),
    // `crypto`: randomness reads the world; digests and derived keys are secrets.
    Row {
        tag: TyTag::Unknown,
        returns: Returns::Fresh,
        throws: true,
        contract: Contract::new(0, 0.0, 2_147_483_647.0, true),
        ..Row::io(CRYPTO, "randomBytes")
    },
    Row { tag: TyTag::String, ..Row::io(CRYPTO, "randomUUID") },
    Row { tag: TyTag::Number, throws: true, ..Row::io(CRYPTO, "randomInt") },
    Row { throws: true, ..Row::fresh(CRYPTO, "createHash", HASH) },
    Row { throws: true, ..Row::fresh(CRYPTO, "createHmac", HASH) },
    Row { effects: BLOCKING, throws: true, returns: Returns::Fresh, source: TaintSet::SECRET, ..Row::PURE }.at(CRYPTO, "pbkdf2Sync"),
    Row { effects: BLOCKING, throws: true, returns: Returns::Fresh, source: TaintSet::SECRET, ..Row::PURE }.at(CRYPTO, "scryptSync"),
    Row { later: 1 << 5, throws: true, source: TaintSet::SECRET, ..Row::io(CRYPTO, "pbkdf2") },
    Row { later: 0b11000, throws: true, source: TaintSet::SECRET, ..Row::io(CRYPTO, "scrypt") },
    // Throws when the two buffers differ in length.
    Row { tag: TyTag::Bool, throws: true, ..Row::pure(CRYPTO, "timingSafeEqual") },
    Row { returns: Returns::Fresh, throws: true, ..Row::pure(CRYPTO, "createCipheriv") },
    Row { returns: Returns::Fresh, throws: true, ..Row::pure(CRYPTO, "createDecipheriv") },
    Row { returns: Returns::Receiver, tag: HASH, receiver: MutationKind::Appends, throws: true, ..Row::pure(Of::Method(HASH), "update") },
    Row { source: TaintSet::SECRET, throws: true, ..Row::pure(Of::Method(HASH), "digest") },
    // `process`. A pid below 2 signals a process group, every process, or init.
    Row { contract: Contract::new(0, 2.0, 4_194_304.0, true), tag: TyTag::Bool, throws: true, ..Row::io(PROCESS, "kill") },
    Row::io(PROCESS, "exit"),
    Row::io(PROCESS, "abort"),
    Row { tag: TyTag::String, throws: true, ..Row::io(PROCESS, "cwd") },
    Row { throws: true, ..Row::io(PROCESS, "chdir") },
    Row { later: 1, effects: Effects::SCHEDULES, ..Row::pure(PROCESS, "nextTick") },
    Row {
        later: 0b10,
        effects: Effects::SCHEDULES.with(Effects::ACQUIRES),
        acquires: Some((LISTENER, On::Receiver)),
        ..Row::pure(PROCESS, "on")
    },
    Row { later: 0b10, effects: Effects::SCHEDULES, ..Row::pure(PROCESS, "once") },
    Row { releases: Some((LISTENER, On::Receiver)), ..Row::pure(PROCESS, "off") },
    Row { releases: Some((LISTENER, On::Receiver)), ..Row::pure(PROCESS, "removeListener") },
    Row { tag: TyTag::Array, ..Row::io(PROCESS, "hrtime") },
    Row { returns: Returns::Fresh, ..Row::io(PROCESS, "memoryUsage") },
    Row { tag: TyTag::Number, ..Row::io(PROCESS, "uptime") },
    Row { tag: TyTag::Bool, throws: true, ..Row::io(PROCESS, "send") },
    Row { source: TaintSet::PATH, ..Row::read(PROCESS, "argv", TyTag::Array) },
    Row::read(PROCESS, "env", TyTag::PlainObject),
    Row::read(PROCESS, "platform", TyTag::String),
    Row::read(PROCESS, "pid", TyTag::Number),
    Row { source: TaintSet::TEXT, ..Row::read(PROCESS, "stdin", NODE_READABLE) },
    Row::read(PROCESS, "stdout", NODE_WRITABLE),
    Row::read(PROCESS, "stderr", NODE_WRITABLE),
    // `http`, `https`, `net`: requests are sinks of their URL; servers listen until closed.
    Row {
        tag: CLIENT_REQUEST,
        returns: Returns::Fresh,
        later: 0b110,
        sink: Some((SinkKind::Fetch, 0)),
        throws: true,
        ..Row::io(Of::Module("http"), "request")
    },
    Row {
        tag: CLIENT_REQUEST,
        returns: Returns::Fresh,
        later: 0b110,
        sink: Some((SinkKind::Fetch, 0)),
        throws: true,
        ..Row::io(Of::Module("http"), "get")
    },
    Row {
        tag: CLIENT_REQUEST,
        returns: Returns::Fresh,
        later: 0b110,
        sink: Some((SinkKind::Fetch, 0)),
        throws: true,
        ..Row::io(Of::Module("https"), "request")
    },
    Row {
        tag: CLIENT_REQUEST,
        returns: Returns::Fresh,
        later: 0b110,
        sink: Some((SinkKind::Fetch, 0)),
        throws: true,
        ..Row::io(Of::Module("https"), "get")
    },
    Row { tag: SERVER, returns: Returns::Fresh, later: 0b11, ..Row::pure(Of::Module("http"), "createServer") },
    Row { tag: SERVER, returns: Returns::Fresh, later: 0b11, ..Row::pure(Of::Module("https"), "createServer") },
    Row { tag: SERVER, returns: Returns::Fresh, later: 0b11, ..Row::pure(Of::Module("net"), "createServer") },
    Row { tag: SOCKET, returns: Returns::Fresh, later: 0b110, sink: Some((SinkKind::Fetch, 0)), ..Row::io(Of::Module("net"), "connect") },
    Row {
        later: 0b1110,
        effects: Effects::IO.with(Effects::ACQUIRES),
        returns: Returns::Receiver,
        tag: SERVER,
        acquires: Some((LISTENING, On::Receiver)),
        ..Row::PURE
    }
    .at(Of::Method(SERVER), "listen"),
    Row { later: 1, effects: Effects::IO, releases: Some((LISTENING, On::Receiver)), ..Row::PURE }.at(Of::Method(SERVER), "close"),
    Row { effects: Effects::IO, releases: Some((RESPONSE_END, On::Receiver)), ..Row::PURE }.at(Of::Method(SERVER_RESPONSE), "end"),
    Row { receiver: MutationKind::Writes, throws: true, ..Row::io(Of::Method(SERVER_RESPONSE), "write") },
    Row {
        receiver: MutationKind::Writes,
        throws: true,
        returns: Returns::Receiver,
        tag: SERVER_RESPONSE,
        ..Row::io(Of::Method(SERVER_RESPONSE), "writeHead")
    },
    Row { receiver: MutationKind::Writes, throws: true, ..Row::io(Of::Method(SERVER_RESPONSE), "setHeader") },
    Row::read(Of::Method(SERVER_RESPONSE), "headersSent", TyTag::Bool),
    Row::io(Of::Method(CLIENT_REQUEST), "end"),
    Row::io(Of::Method(CLIENT_REQUEST), "destroy"),
    Row::io(Of::Method(SOCKET), "end"),
    Row::io(Of::Method(SOCKET), "destroy"),
    Row { throws: true, ..Row::io(Of::Method(SOCKET), "write") },
    // Event emitters, and Node's streams, which are emitters.
    Row {
        later: 0b10,
        effects: Effects::SCHEDULES.with(Effects::ACQUIRES),
        acquires: Some((LISTENER, On::Receiver)),
        returns: Returns::Receiver,
        tag: EVENT_EMITTER,
        ..Row::PURE
    }
    .at(EMITTER, "on"),
    Row {
        later: 0b10,
        effects: Effects::SCHEDULES.with(Effects::ACQUIRES),
        acquires: Some((LISTENER, On::Receiver)),
        returns: Returns::Receiver,
        tag: EVENT_EMITTER,
        ..Row::PURE
    }
    .at(EMITTER, "addListener"),
    Row {
        later: 0b10,
        effects: Effects::SCHEDULES.with(Effects::ACQUIRES),
        acquires: Some((LISTENER, On::Receiver)),
        returns: Returns::Receiver,
        tag: EVENT_EMITTER,
        ..Row::PURE
    }
    .at(EMITTER, "prependListener"),
    Row { later: 0b10, effects: Effects::SCHEDULES, returns: Returns::Receiver, tag: EVENT_EMITTER, ..Row::PURE }.at(EMITTER, "once"),
    Row { releases: Some((LISTENER, On::Receiver)), returns: Returns::Receiver, tag: EVENT_EMITTER, ..Row::PURE }.at(EMITTER, "off"),
    Row { releases: Some((LISTENER, On::Receiver)), returns: Returns::Receiver, tag: EVENT_EMITTER, ..Row::PURE }
        .at(EMITTER, "removeListener"),
    Row { releases: Some((LISTENER, On::Receiver)), returns: Returns::Receiver, tag: EVENT_EMITTER, ..Row::PURE }
        .at(EMITTER, "removeAllListeners"),
    // Listeners run before `emit` returns, and an `'error'` event with none throws.
    Row { tag: TyTag::Bool, throws: true, ..Row::io(EMITTER, "emit") },
    Row::fresh(Of::Module("events"), "EventEmitter", EVENT_EMITTER),
    Row::fresh(Of::Module("events"), "default", EVENT_EMITTER),
    Row { throws: true, ..Row::promise(Of::Module("events"), "once", Effects::SCHEDULES, TyTag::Array) },
    Row { returns: Returns::Arg(0), tag: NODE_WRITABLE, ..Row::io(Of::Method(NODE_READABLE), "pipe") },
    Row {
        later: 0b10,
        effects: Effects::SCHEDULES.with(Effects::ACQUIRES),
        acquires: Some((LISTENER, On::Receiver)),
        returns: Returns::Receiver,
        tag: NODE_READABLE,
        ..Row::PURE
    }
    .at(Of::Method(NODE_READABLE), "on"),
    Row::io(Of::Method(NODE_READABLE), "destroy"),
    Row { throws: true, tag: TyTag::Bool, ..Row::io(Of::Method(NODE_WRITABLE), "write") },
    Row::io(Of::Method(NODE_WRITABLE), "end"),
    Row::io(Of::Method(NODE_WRITABLE), "destroy"),
    Row { later: EVERY_ARG, throws: true, ..Row::promise(Of::Module("stream/promises"), "pipeline", Effects::IO, TyTag::Undefined) },
    Row { later: EVERY_ARG, ..Row::io(Of::Module("stream"), "pipeline") },
    Row { later: 0b110, ..Row::io(Of::Module("stream"), "finished") },
    // `readline`.
    Row {
        returns: Returns::Fresh,
        tag: READLINE,
        acquires: Some((LINE_READER, On::Result)),
        effects: Effects::IO.with(Effects::ACQUIRES),
        ..Row::PURE
    }
    .at(Of::Module("readline"), "createInterface"),
    Row { effects: Effects::IO, releases: Some((LINE_READER, On::Receiver)), ..Row::PURE }.at(Of::Method(READLINE), "close"),
    Row { later: 0b10, source: TaintSet::TEXT, ..Row::io(Of::Method(READLINE), "question") },
    // `timers/promises`: a promise that settles later.
    Row::promise(Of::Module("timers/promises"), "setTimeout", Effects::IO.with(Effects::SCHEDULES), TyTag::Unknown),
    Row::promise(Of::Module("timers/promises"), "setImmediate", Effects::IO.with(Effects::SCHEDULES), TyTag::Unknown),
    // `os`.
    Row { tag: TyTag::String, ..Row::io(Of::Module("os"), "tmpdir") },
    Row { tag: TyTag::String, ..Row::io(Of::Module("os"), "homedir") },
    Row { tag: TyTag::String, ..Row::io(Of::Module("os"), "hostname") },
    Row { tag: TyTag::String, ..Row::io(Of::Module("os"), "platform") },
    Row { tag: TyTag::Array, returns: Returns::Fresh, ..Row::io(Of::Module("os"), "cpus") },
    Row { tag: TyTag::Number, ..Row::io(Of::Module("os"), "freemem") },
    // `url`, `util`, `vm`, `zlib`.
    Row { tag: TyTag::String, throws: true, ..Row::pure(Of::Module("url"), "fileURLToPath") },
    Row { throws: true, ..Row::fresh(Of::Module("url"), "pathToFileURL", URL) },
    Row { tag: TyTag::Function, ..Row::fresh(Of::Module("util"), "promisify", TyTag::Function) },
    Row { tag: TyTag::String, ..Row::pure(Of::Module("util"), "inspect") },
    Row { tag: TyTag::String, ..Row::pure(Of::Module("util"), "format") },
    Row { tag: TyTag::Bool, ..Row::pure(Of::Module("util"), "isDeepStrictEqual") },
    Row { sink: Some((SinkKind::Code, 0)), throws: true, ..Row::io(Of::Module("vm"), "runInNewContext") },
    Row { sink: Some((SinkKind::Code, 0)), throws: true, ..Row::io(Of::Module("vm"), "runInThisContext") },
    Row { sink: Some((SinkKind::Code, 0)), throws: true, ..Row::io(Of::Module("vm"), "runInContext") },
    Row { sink: Some((SinkKind::Code, 0)), throws: true, returns: Returns::Fresh, ..Row::pure(Of::Module("vm"), "Script") },
    Row { effects: BLOCKING, throws: true, returns: Returns::Fresh, ..Row::PURE }.at(Of::Module("zlib"), "gzipSync"),
    Row { effects: BLOCKING, throws: true, returns: Returns::Fresh, ..Row::PURE }.at(Of::Module("zlib"), "gunzipSync"),
    // `assert`: each throws when what it checks does not hold.
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "default"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "ok"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "equal"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "strictEqual"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "notStrictEqual"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "deepEqual"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "deepStrictEqual"),
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "match"),
    Row { effects: Effects::ASSERTS, throws: true, now: 1, ..Row::PURE }.at(Of::Module("assert"), "throws"),
    Row {
        effects: Effects::ASSERTS,
        throws: true,
        now: 1,
        ..Row::promise(Of::Module("assert"), "rejects", Effects::ASSERTS, TyTag::Undefined)
    },
    Row { effects: Effects::ASSERTS, throws: true, ..Row::PURE }.at(Of::Module("assert"), "fail"),
];
