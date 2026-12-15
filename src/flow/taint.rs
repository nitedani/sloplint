//! Engine 2, taint: text from a request, a URL, a file, storage or a secret, followed through each
//! function and across calls into the sinks that parse it, with the position it lands in (a URL's
//! host or its query, a `<script>` body or an attribute) and the escapers on its way.
//!
//! Sources are platform values and the parameters of request handlers by their position in the
//! handler's signature; no parameter is tainted for its name. A callee nothing knows returns clean
//! text (I2). Each function gets a summary, computed callers-after-callees to a fixed point: which
//! parameters reach its return value, with which escapers, and which reach a sink. A call
//! instantiates the summary, so a request field handed to a helper that fetches it is reported
//! where the caller passes it.
//!
//! The interpreter's `Domain` hides what an imported built-in returns (`readFileSync`, `fetch`,
//! `exec` resolve to nothing in the call graph), and sources and escapers are exactly such calls,
//! so this engine walks the lowered body with its own transfer for every op.

mod text_use;

use super::context::{self, Html, Part, Url};
use super::interp::Cx;
use super::observation::{Origin, origin};
use super::regex::{Growth, Regex};
use crate::finding::{Span, TraceStep};
use crate::model::{
    AllocKind, BinOp, Callee, CalleeRef, Claim, Const, FileKind, FlowBody, FlowFinding, FlowKind, FunctionId, Key, Local, Op, Piece,
    Program, Slot, TaintSet, Term, Test, Trace, TyTag, UnOp,
};
use crate::program::places::{Body, Place, Root, Selector};
use rayon::prelude::*;
use std::collections::BTreeSet;
use std::sync::OnceLock;

// Source kinds: the grammar of the text.
const URL: u8 = TaintSet::URL.0;
const REQUEST: u8 = TaintSet::REQUEST.0;
const PATH: u8 = TaintSet::PATH.0;
const TEXT: u8 = TaintSet::TEXT.0;
const STORAGE: u8 = TaintSet::STORAGE.0;
const SECRET: u8 = TaintSet::SECRET.0;
/// Text someone outside the program chose.
const EXTERNAL: u8 = URL | REQUEST | PATH | TEXT | STORAGE;

/// Escapers, by what they made safe: a bit holds on every path into the value.
mod clean {
    pub const LT: u16 = 1;
    pub const AMP: u16 = 1 << 1;
    pub const QUOT: u16 = 1 << 2;
    pub const APOS: u16 = 1 << 3;
    /// `encodeURIComponent`.
    pub const URI: u16 = 1 << 4;
    /// `path.basename`.
    pub const BASENAME: u16 = 1 << 5;
    /// Tested to start with a directory: `resolved.startsWith(root)`.
    pub const CONTAINED: u16 = 1 << 6;
    /// Regex metacharacters escaped.
    pub const REGEX: u16 = 1 << 7;
    /// Glob characters escaped.
    pub const GLOB: u16 = 1 << 8;
    /// Tested against a fixed set or an anchored pattern.
    pub const CHECKED: u16 = 1 << 9;
    /// Tested `!== '__proto__'`.
    pub const NO_PROTO: u16 = 1 << 10;
    /// Tested `!== 'constructor'`.
    pub const NO_CTOR: u16 = 1 << 11;
    /// Tested `!== 'prototype'`.
    pub const NO_PROTOTYPE: u16 = 1 << 12;
    /// All three prototype-chain keys (`__proto__`, `constructor`, `prototype`) are excluded.
    pub const PROTO_SAFE: u16 = NO_PROTO | NO_CTOR | NO_PROTOTYPE;
    pub const ALL: u16 = u16::MAX;
}

/// What a value may be on some path.
mod may {
    /// The output of `JSON.stringify`: `<` is still in it.
    pub const JSON: u32 = 1;
    /// A string built by a template or `+` with a hole that is not a constant.
    pub const BUILT: u32 = 1 << 1;
    /// A built URL whose host a non-constant hole can change.
    pub const AUTH_HOLE: u32 = 1 << 2;
    /// A `fetch` promise, and the response it settles to, whose `ok` and `status` are unread.
    pub const FETCHING: u32 = 1 << 3;
    pub const RESPONSE: u32 = 1 << 4;
    /// The fetched URL has a hole fed by a parameter or a request field.
    pub const FED: u32 = 1 << 5;
    /// A key of another object's own keys, not compared with `__proto__`.
    pub const KEY: u32 = 1 << 6;
    /// `Object.keys(x)` or `Object.entries(x)` of a foreign object, or one of its entries.
    pub const KEYS: u32 = 1 << 7;
    pub const ENTRY: u32 = 1 << 8;
    pub const RANDOM: u32 = 1 << 9;
    /// A hash or HMAC object whose digest is a secret.
    pub const HASHER: u32 = 1 << 10;
    /// `'none'` as a JWT algorithm.
    pub const NONE_ALG: u32 = 1 << 11;
    /// Built text that starts with a SQL statement.
    pub const SQL: u32 = 1 << 12;
    /// Built text with `?`, `$1` or `:name` placeholders.
    pub const PLACEHOLDER: u32 = 1 << 13;
    /// An options object with `shell` set.
    pub const SHELL: u32 = 1 << 14;
    /// An object with an `__html` field.
    pub const HTML: u32 = 1 << 15;
    /// An object reached through a key of another object's keys: `Object.prototype` when the key is `__proto__`.
    pub const DEEP: u32 = 1 << 16;
    /// The result of a program function: markup a helper built.
    pub const MADE: u32 = 1 << 17;
    /// A keyed collection whose `forEach` passes `(value, key)` strings (`URLSearchParams`, `FormData`, `Headers`).
    pub const KEYED: u32 = 1 << 18;
    /// What a field read, a method or a call result keeps.
    pub const PASS: u32 = JSON | BUILT | AUTH_HOLE | RANDOM | SQL | PLACEHOLDER | MADE;
}

/// What a value is on every path.
mod must {
    pub const CONST: u16 = 1;
    pub const NUMBER: u16 = 1 << 1;
    /// Starts with `/`.
    pub const ROOTED: u16 = 1 << 2;
    /// Ends with a path separator.
    pub const SEP_END: u16 = 1 << 3;
    /// A path the platform's path functions made: `path.resolve`, `process.cwd()`, `__dirname`.
    pub const PATHY: u16 = 1 << 4;
    /// A URL the platform already parsed: `request.url`, `location.href`; `new URL` takes it.
    pub const WELLFORMED: u16 = 1 << 5;
    /// A string, not a function.
    pub const STR: u16 = 1 << 6;
    /// An object this function allocated: writing keys into it changes no caller's object.
    pub const FRESH: u16 = 1 << 7;
    /// `Object.create(null)` or `Map` / `WeakMap`: no `Object.prototype` chain.
    pub const NULL_PROTO: u16 = 1 << 8;
}

/// A platform object or function a value holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Ident {
    #[default]
    None,
    Window,
    Document,
    Location,
    Process,
    WebStorage,
    /// `parent`, `top`, `opener`: another window.
    OtherWindow,
    Json,
    Math,
    UrlClass,
    ObjectClass,
    Buffer,
    Module(Module),
    /// `path.sep`.
    Sep,
    Api(Api),
}

/// Node's built-in modules this engine reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Module {
    ChildProcess,
    Fs,
    FsPromises,
    Path,
    Crypto,
    Http,
    Util,
    Url,
}

fn module(specifier: &str) -> Option<Module> {
    Some(match specifier.strip_prefix("node:").unwrap_or(specifier) {
        "child_process" => Module::ChildProcess,
        "fs" => Module::Fs,
        "fs/promises" => Module::FsPromises,
        "path" | "path/posix" | "path/win32" => Module::Path,
        "crypto" => Module::Crypto,
        "http" | "https" | "http2" => Module::Http,
        "util" => Module::Util,
        "url" => Module::Url,
        _ => return None,
    })
}

/// A platform function this engine knows the taint behavior of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Api {
    /// Runs its first argument through a shell.
    Shell,
    /// Does so only with `{ shell: true }`.
    ShellOption,
    Eval,
    NewFunction,
    /// `setTimeout`, `setInterval`: a string first argument is code.
    Timer,
    Import,
    Fetch,
    NewRequest,
    NewUrl,
    Socket,
    /// Reads a file: a path sink, and its result is file text.
    FsRead,
    /// Lists a directory: its result is names from the disk.
    FsList,
    FsPath,
    Glob,
    MatchesGlob,
    Basename,
    PathMake,
    Cwd,
    RegExp,
    /// Throws on malformed input: `decodeURIComponent`, `atob`.
    Decode,
    Encode,
    Promisify,
    Stringify,
    Parse,
    Numeric,
    /// `String(x)`: the same text.
    Text,
    Prompt,
    Hasher,
    Cipher,
    Kdf,
    Random,
    CanParse,
    StorageGet,
    Write,
    /// `Object.keys`, and `Object.entries` (`entries`): another object's own keys.
    Keys {
        entries: bool,
    },
    /// `Object.create(proto)`.
    ObjectCreate,
    /// `Object.assign(target, ...sources)`.
    ObjectAssign,
    /// `new Map()` / `new WeakMap()`.
    MapNew,
    /// `new URLSearchParams(init)`.
    SearchParams,
    /// `new FormData(form)`.
    FormDataNew,
}

fn import_api(module: Module, name: &str) -> Option<Api> {
    Some(match (module, name) {
        (Module::ChildProcess, "exec" | "execSync") => Api::Shell,
        (Module::ChildProcess, "spawn" | "spawnSync" | "execFile" | "execFileSync") => Api::ShellOption,
        (Module::Fs | Module::FsPromises, "readFile" | "readFileSync") => Api::FsRead,
        (Module::Fs | Module::FsPromises, "readdir" | "readdirSync") => Api::FsList,
        (Module::Fs | Module::FsPromises, "glob" | "globSync") => Api::Glob,
        (
            Module::Fs | Module::FsPromises,
            "createReadStream" | "createWriteStream" | "writeFile" | "writeFileSync" | "appendFile" | "appendFileSync" | "unlink"
            | "unlinkSync" | "rm" | "rmSync" | "rmdir" | "rmdirSync" | "open" | "openSync" | "copyFile" | "copyFileSync" | "rename"
            | "renameSync" | "mkdir" | "mkdirSync" | "stat" | "statSync" | "lstat" | "lstatSync" | "access" | "accessSync" | "existsSync"
            | "realpath" | "realpathSync" | "opendir" | "opendirSync",
        ) => Api::FsPath,
        (Module::Path, "basename") => Api::Basename,
        (Module::Path, "resolve" | "join" | "normalize" | "dirname") => Api::PathMake,
        (Module::Path, "matchesGlob") => Api::MatchesGlob,
        (Module::Url, "fileURLToPath") => Api::PathMake,
        (Module::Crypto, "createHmac") => Api::Hasher,
        (Module::Crypto, "createCipheriv" | "createDecipheriv" | "createCipher" | "createDecipher") => Api::Cipher,
        (Module::Crypto, "pbkdf2" | "pbkdf2Sync" | "scrypt" | "scryptSync") => Api::Kdf,
        (Module::Http, "request" | "get") => Api::Fetch,
        (Module::Util, "promisify") => Api::Promisify,
        _ => return None,
    })
}

fn global_api(name: &str) -> Option<Api> {
    Some(match name {
        "fetch" => Api::Fetch,
        "eval" => Api::Eval,
        "Function" => Api::NewFunction,
        "setTimeout" | "setInterval" => Api::Timer,
        "import" => Api::Import,
        "decodeURIComponent" | "decodeURI" | "atob" => Api::Decode,
        "encodeURIComponent" | "encodeURI" => Api::Encode,
        "Number" | "parseInt" | "parseFloat" | "Boolean" => Api::Numeric,
        "String" => Api::Text,
        "prompt" => Api::Prompt,
        "RegExp" => Api::RegExp,
        _ => return None,
    })
}

fn constructor_api(name: &str) -> Option<Api> {
    Some(match name {
        "URL" => Api::NewUrl,
        "Request" => Api::NewRequest,
        "RegExp" => Api::RegExp,
        "Function" => Api::NewFunction,
        "WebSocket" | "EventSource" => Api::Socket,
        "Map" | "WeakMap" => Api::MapNew,
        "URLSearchParams" => Api::SearchParams,
        "FormData" => Api::FormDataNew,
        _ => return None,
    })
}

/// A method of a platform object the value names.
fn namespace_api(ident: Ident, name: &str) -> Option<Api> {
    match (ident, name) {
        (Ident::Module(m), name) => import_api(m, name),
        (Ident::Window, name) => global_api(name),
        (Ident::Json, "stringify") => Some(Api::Stringify),
        (Ident::Json, "parse") => Some(Api::Parse),
        (Ident::Math, "random") => Some(Api::Random),
        (Ident::UrlClass, "canParse") => Some(Api::CanParse),
        (Ident::Process, "cwd") => Some(Api::Cwd),
        (Ident::WebStorage, "getItem") => Some(Api::StorageGet),
        (Ident::Document, "write" | "writeln") => Some(Api::Write),
        (Ident::ObjectClass, "keys" | "getOwnPropertyNames") => Some(Api::Keys { entries: false }),
        (Ident::ObjectClass, "entries") => Some(Api::Keys { entries: true }),
        (Ident::ObjectClass, "create") => Some(Api::ObjectCreate),
        (Ident::ObjectClass, "assign") => Some(Api::ObjectAssign),
        _ => None,
    }
}

/// A value's taint and what is known of its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Val {
    /// Source kinds the text may carry.
    kinds: u8,
    /// Bit `i`: parameter `i` may flow into it.
    params: u8,
    /// Source kinds and parameters that may decide a URL's host when the value is used as a URL.
    auth: u8,
    auth_params: u8,
    /// Source kinds (`EXTERNAL`) of an unguarded dynamic key traversed to reach this object.
    deep_kinds: u8,
    /// Parameter bits of an unguarded dynamic key traversed to reach this object.
    deep_params: u8,
    clean: u16,
    may: u32,
    must: u16,
    ident: Ident,
    /// Where its taint or flag was made: an op index plus one, `PARAM + i` for parameter `i`, 0 for none.
    src: u32,
}

const PARAM: u32 = u32::MAX - 64;

impl Val {
    /// What nothing is known of: no finding reads it (I2).
    const SILENT: Val = Val {
        kinds: 0,
        params: 0,
        auth: 0,
        auth_params: 0,
        deep_kinds: 0,
        deep_params: 0,
        clean: clean::ALL,
        may: 0,
        must: 0,
        ident: Ident::None,
        src: 0,
    };

    fn join(self, b: Val) -> Val {
        Val {
            kinds: self.kinds | b.kinds,
            params: self.params | b.params,
            auth: self.auth | b.auth,
            auth_params: self.auth_params | b.auth_params,
            deep_kinds: self.deep_kinds | b.deep_kinds,
            deep_params: self.deep_params | b.deep_params,
            clean: self.clean & b.clean,
            may: self.may | b.may,
            must: self.must & b.must,
            ident: if self.ident == b.ident { self.ident } else { Ident::None },
            src: match (self.src, b.src) {
                (0, s) | (s, 0) => s,
                (a, b) => a.min(b),
            },
        }
    }

    /// The value carried into a derived one: a field, a method's result, a decoded string.
    fn carried(self) -> Val {
        Val {
            deep_kinds: 0,
            deep_params: 0,
            may: self.may & may::PASS,
            must: self.must & (must::CONST | must::STR),
            ident: Ident::None,
            ..self
        }
    }

    fn source(kinds: u8, at: u32) -> Val {
        Val { kinds, auth: kinds, clean: 0, src: at + 1, ..Val::SILENT }
    }

    fn tainted(self) -> bool {
        self.kinds & EXTERNAL != 0
    }

    fn constant(self) -> bool {
        self.must & (must::CONST | must::NUMBER) != 0
    }

    /// Known to be a string: built as one, or input whose type the sender picks.
    fn text(self) -> bool {
        self.must & must::STR != 0 || self.may & may::JSON != 0 || self.kinds & (URL | REQUEST | STORAGE) != 0
    }
}

/// Where a parameter or a source ends up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sink {
    Shell,
    /// `eval`, `new Function`, a string timer, `import()`.
    Code,
    /// A string timer or `new Function` reached through a parameter.
    CodeString,
    Html,
    Sql {
        unescaped: bool,
        bound: bool,
    },
    FsPath,
    Fetch,
    /// A URL is built or requested from it.
    UrlUse,
    Pattern,
    Glob,
    /// A dynamic key written into the object of parameter `base`.
    Key {
        base: u8,
    },
    /// A dynamic path segment traversed on an object (`base` when a parameter) and then written into.
    PathKey {
        base: Option<u8>,
    },
    /// A platform function that throws on malformed text, outside any `try`.
    Throws {
        new_url: bool,
    },
    /// A hole of built HTML.
    Markup(Html),
    /// The subject of a regex that backtracks polynomially: regex literal `regex` of file `file`.
    Backtracks {
        file: usize,
        regex: u32,
    },
}

/// A parameter that reaches a sink inside the function or a callee.
#[derive(Clone, Debug, PartialEq)]
struct Hit {
    param: u8,
    sink: Sink,
    /// It reaches a URL's host.
    auth: bool,
    /// Escapers applied between the parameter and the sink.
    clean: u16,
    /// From the parameter's first use to the sink.
    steps: Vec<(FunctionId, Span, &'static str)>,
}

/// What calling a function does to taint.
#[derive(Clone, Debug, Default, PartialEq)]
struct Summary {
    /// The returned value; `params` and `auth_params` name the parameters that flow into it.
    ret: Option<Val>,
    hits: Vec<Hit>,
}

const MAX_HITS: usize = 8;
/// Calls a hit may cross on its way up.
const MAX_DEPTH: usize = 3;
const ROUNDS: usize = 6;
const VISITS_PER_BLOCK: usize = 24;

#[derive(Clone, Debug)]
struct Found {
    kind: FlowKind,
    function: FunctionId,
    span: Span,
    message: String,
    trace: Trace,
}

/// Request handlers and message listeners: the functions whose parameters are sources by their
/// position in a platform signature.
struct Roots {
    /// Per function, bit `i`: parameter `i` is an incoming request.
    request: Vec<u8>,
}

/// Per file, per regex literal: the input on which a failing match backtracks polynomially, worked
/// out on the first use of the regex on text from outside or on a parameter.
struct Backtracking(Vec<Vec<OnceLock<Option<String>>>>);

impl Backtracking {
    fn new(program: &Program) -> Self {
        Backtracking(program.files.iter().map(|f| f.regexes.iter().map(|_| OnceLock::new()).collect()).collect())
    }

    /// The attack string, for a regex whose backtracking grows polynomially; an exponential one is
    /// `catastrophic-regex`'s on any input.
    fn attack<'b>(&'b self, program: &Program, file: usize, regex: u32) -> Option<&'b str> {
        let literal = &program.files[file].regexes[regex as usize];
        let attack = self.0[file][regex as usize].get_or_init(|| {
            let attack = Regex::parse(&literal.pattern, &literal.flags)?.attack()?;
            matches!(attack.growth, Growth::Polynomial(_)).then(|| attack.input())
        });
        attack.as_deref()
    }
}

/// Methods that register a route handler when the first argument is a path.
const ROUTES: &[&str] = &["get", "post", "put", "patch", "delete", "all", "use", "options", "head", "route", "on"];
/// The names a module exports a fetch-style request handler under.
const HTTP_METHODS: &[&str] = &["GET", "POST", "PUT", "PATCH", "DELETE", "HEAD", "OPTIONS"];

/// Everything Engine 2 proves about a program.
pub fn analyze(program: &Program) -> Vec<FlowFinding> {
    let count = program.calls.functions.len();
    let roots = Roots::find(program);
    let backtracking = Backtracking::new(program);
    let callers = callers(program);
    let mut table = vec![Summary::default(); count];
    let mut found: Vec<Vec<Found>> = vec![Vec::new(); count];
    let mut dirty: Vec<FunctionId> = (0..count).collect();
    for _ in 0..ROUNDS {
        if dirty.is_empty() {
            break;
        }
        let done: Vec<(FunctionId, Summary, Vec<Found>)> =
            dirty.par_iter().filter_map(|&id| walk(program, &table, &roots, &backtracking, id).map(|(s, f)| (id, s, f))).collect();
        let mut next = BTreeSet::new();
        for (id, summary, findings) in done {
            if summary != table[id] {
                table[id] = summary;
                next.extend(callers[id].iter().copied());
            }
            found[id] = findings;
        }
        dirty = next.into_iter().collect();
    }
    let mut seen = BTreeSet::new();
    let source = |f: &Found| program.files[program.calls.functions[f.function].0].kind == FileKind::Source;
    let found = found.into_iter().flatten().filter(|f| source(f) && seen.insert((f.kind, f.function, f.span.start)));
    found.map(|f| FlowFinding { kind: f.kind, function: f.function, span: f.span, message: f.message, trace: f.trace }).collect()
}

/// Per function, the functions that call it, through the call graph or a closure they call.
fn callers(program: &Program) -> Vec<Vec<FunctionId>> {
    let mut callers = vec![Vec::new(); program.calls.functions.len()];
    for (id, targets) in program.calls.targets.iter().enumerate() {
        for target in targets.iter().flatten() {
            callers[*target].push(id);
        }
        let (file, index) = program.calls.functions[id];
        let first = program.calls.functions.partition_point(|(f, _)| *f < file);
        if let Some(Some(body)) = program.files[file].flows.get(index) {
            let facts = &program.files[file];
            let func = &facts.functions[index];
            for op in &body.ops {
                match op {
                    Op::Closure { function, .. } => callers[first + function].push(id),
                    Op::Call { callee, args, .. } => {
                        let name = match callee {
                            CalleeRef::Member { key } => Some(facts.atoms[*key as usize].as_str()),
                            CalleeRef::Site(site) => Some(func.calls[*site as usize].name.as_str()),
                            _ => None,
                        };
                        if matches!(name, Some("reduce" | "reduceRight" | "forEach"))
                            && let Some(arg) = args.first().filter(|a| !a.spread)
                            && let Some(Origin::Closure(cb)) = origin(program, Body::Function(id), arg.value)
                        {
                            callers[cb].push(id);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    for list in &mut callers {
        list.sort_unstable();
        list.dedup();
    }
    callers
}

impl Roots {
    fn find(program: &Program) -> Roots {
        let mut request = vec![0u8; program.calls.functions.len()];
        for (id, &(file, index)) in program.calls.functions.iter().enumerate() {
            let facts = &program.files[file];
            let function = &facts.functions[index];
            if function.top_level && function.exported_as.iter().any(|name| HTTP_METHODS.contains(&name.as_str())) {
                request[id] |= 1;
            }
            // Module-level code is not lowered: a handler registered there is read from the call around it.
            if function.inline
                && function.parent.is_none()
                && program.snapshot.text(&facts.path).is_some_and(|text| registers_handler(&text[..function.span.start as usize]))
            {
                request[id] |= 1;
            }
            let registers = |name: &str| name == "createServer" || ROUTES.contains(&name);
            if !function.calls.iter().any(|c| registers(&c.name)) {
                continue;
            }
            let Some(cx) = Cx::new(program, &program.summaries, id) else { continue };
            let first = program.calls.functions.partition_point(|(f, _)| *f < file);
            for op in &cx.body.ops {
                let Op::Call { args, this, callee, .. } = op else { continue };
                let name = match callee {
                    CalleeRef::Site(site) => cx.function.calls[*site as usize].name.as_str(),
                    CalleeRef::Member { key } => cx.atom(*key),
                    _ => continue,
                };
                let first_text = args.first().and_then(|a| const_text(&cx, a.value));
                let handles = match name {
                    "createServer" => true,
                    "on" => first_text == Some("request"),
                    name => this.is_some() && ROUTES.contains(&name) && first_text.is_some_and(|t| t.starts_with('/')),
                };
                if !handles {
                    continue;
                }
                for arg in args {
                    if let Some(Op::Closure { function, .. }) = cx.defs[arg.value as usize].map(|d| &cx.body.ops[d as usize]) {
                        request[first + function] |= 1;
                    }
                }
            }
        }
        Roots { request }
    }
}

/// Whether the source before a callback ends inside a call that registers it as a request handler:
/// `app.get('/path', ` or `http.createServer(`.
fn registers_handler(before: &str) -> bool {
    let start = (before.len().saturating_sub(400)..before.len()).find(|i| before.is_char_boundary(*i)).unwrap_or(before.len());
    let tail = before[start..].trim_end();
    if tail.ends_with("createServer(") {
        return true;
    }
    let Some(open) = tail.rfind('(') else { return false };
    let (callee, args) = (&tail[..open], &tail[open + 1..]);
    let method = callee.rsplit('.').next().unwrap_or("");
    let quoted = args.trim_start().strip_prefix(['\'', '"', '`']);
    callee.contains('.')
        && ROUTES.contains(&method)
        && !args.contains(')')
        && args.ends_with(',')
        && quoted.is_some_and(|rest| rest.starts_with('/') || (method == "on" && rest.starts_with("request")))
}

/// The string a local holds when one `Const` op defines it.
fn const_text<'p>(cx: &Cx<'p>, local: Local) -> Option<&'p str> {
    match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::Const { value: Const::String(atom), .. }) => Some(cx.atom(*atom)),
        Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => const_text(cx, *from),
        _ => None,
    }
}

/// The regex literal a local holds.
fn regex_of<'p>(cx: &Cx<'p>, local: Local) -> Option<&'p str> {
    match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::Alloc { kind: AllocKind::Regex(index), .. }) => Some(cx.facts.regexes[*index as usize].pattern.as_str()),
        Some(Op::Copy { from, .. }) => regex_of(cx, *from),
        _ => None,
    }
}

/// The index in the file's `regexes` of the literal a local holds, written in the function or held
/// by a module-level `const`.
fn literal_of(cx: &Cx, local: Local) -> Option<u32> {
    match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::Alloc { kind: AllocKind::Regex(index), .. }) => Some(*index),
        Some(Op::Copy { from, .. }) => literal_of(cx, *from),
        Some(Op::LoadOuter { slot: Slot::Module(name), .. }) => {
            cx.facts.regexes.iter().position(|r| r.module.as_deref() == Some(cx.atom(*name))).map(|i| i as u32)
        }
        _ => None,
    }
}

/// What a call reaches.
#[derive(Clone, Copy)]
enum Target<'p> {
    Function(FunctionId),
    Api(Api),
    Method(&'p str),
    Unknown,
}

/// One function's walk: the fixed point over its blocks, then one pass that reports.
struct Walk<'p, 'c> {
    cx: &'c Cx<'p>,
    table: &'c [Summary],
    backtracking: &'c Backtracking,
    entry: Vec<Val>,
    hits: Vec<Hit>,
    found: Vec<Found>,
    /// The locals a URL-consuming call or a file-system call takes, for the checks that guard them.
    url_args: BTreeSet<Local>,
    fs_args: BTreeSet<Local>,
    /// `startsWith`, `endsWith`, `includes` and regex tests on a URL string with a host literal.
    host_checks: Vec<(u32, Local, String)>,
    /// `startsWith(dir)` with a directory that has no trailing separator.
    prefix_checks: Vec<(u32, Local, Local)>,
    /// Body reads of a fetched response with no status check before them: the response and its value.
    body_reads: Vec<(u32, Local, Val, &'p str)>,
    ret: Option<Val>,
    reporting: bool,
}

fn walk(program: &Program, table: &[Summary], roots: &Roots, backtracking: &Backtracking, id: FunctionId) -> Option<(Summary, Vec<Found>)> {
    let cx = Cx::new(program, &program.summaries, id)?;
    if cx.body.opaque || cx.body.blocks.is_empty() {
        return None;
    }
    let params = u32::from(cx.body.params);
    let entry = (0..cx.body.locals.len() as u32)
        .map(|local| match local {
            l if l < params && l < 8 => {
                let bit = 1u8 << l;
                let kinds = if roots.request[id] & bit != 0 { REQUEST } else { 0 };
                let must = if cx.body.locals[l as usize].tag == TyTag::Map { must::NULL_PROTO } else { 0 };
                Val { kinds, params: bit, auth: kinds, auth_params: bit, clean: 0, must, src: PARAM + l, ..Val::SILENT }
            }
            _ => Val::SILENT,
        })
        .collect();
    let mut walk = Walk {
        cx: &cx,
        table,
        backtracking,
        entry,
        hits: Vec::new(),
        found: Vec::new(),
        url_args: BTreeSet::new(),
        fs_args: BTreeSet::new(),
        host_checks: Vec::new(),
        prefix_checks: Vec::new(),
        body_reads: Vec::new(),
        ret: None,
        reporting: false,
    };
    let inputs = walk.fixpoint()?;
    walk.reporting = true;
    walk.url_args.clear();
    walk.fs_args.clear();
    walk.host_checks.clear();
    walk.prefix_checks.clear();
    walk.body_reads.clear();
    for (block, _) in &cx.body.order {
        let Some(mut state) = inputs[*block as usize].clone() else { continue };
        for (at, op) in cx.body.block_ops(*block) {
            walk.step(at, op, &mut state, *block);
        }
        if let Term::Return(Some(value)) = cx.body.blocks[*block as usize].term {
            let returned = state[value as usize];
            walk.ret = Some(walk.ret.map_or(returned, |r| r.join(returned)));
        }
    }
    walk.guards();
    let Walk { hits, found, ret, .. } = walk;
    Some((Summary { ret, hits }, found))
}

impl<'p> Walk<'p, '_> {
    fn fixpoint(&mut self) -> Option<Vec<Option<Vec<Val>>>> {
        let body = self.cx.body;
        let mut position = vec![usize::MAX; body.blocks.len()];
        for (i, (block, _)) in body.order.iter().enumerate() {
            position[*block as usize] = i;
        }
        let mut inputs: Vec<Option<Vec<Val>>> = vec![None; body.blocks.len()];
        inputs[0] = Some(self.entry.clone());
        let mut work = BTreeSet::from([0usize]);
        let mut budget = body.blocks.len() * VISITS_PER_BLOCK + 64;
        while let Some(pos) = work.pop_first() {
            if budget == 0 {
                return None;
            }
            budget -= 1;
            let (block, _) = body.order[pos];
            let Some(mut state) = inputs[block as usize].clone() else { continue };
            let mut out: Vec<(u32, Vec<Val>)> = Vec::new();
            let unwind = body.blocks[block as usize].unwind;
            for (at, op) in body.block_ops(block) {
                if let (Some(handler), Op::Call { .. } | Op::Await { .. }) = (unwind, op) {
                    out.push((handler, state.clone()));
                }
                self.step(at, op, &mut state, block);
            }
            match &body.blocks[block as usize].term {
                Term::Goto(to) => out.push((*to, state)),
                Term::Branch { on, test, then, otherwise } => {
                    let mut yes = state.clone();
                    self.narrow(*on, test, true, &mut yes);
                    self.narrow(*on, test, false, &mut state);
                    out.push((*then, yes));
                    out.push((*otherwise, state));
                }
                Term::Throw(_) => out.extend(unwind.map(|h| (h, state))),
                Term::Return(_) | Term::Unreachable => {}
            }
            for (to, state) in out {
                let index = to as usize;
                let changed = match &mut inputs[index] {
                    slot @ None => {
                        *slot = Some(state);
                        true
                    }
                    Some(current) => {
                        let mut changed = false;
                        for (a, b) in current.iter_mut().zip(&state) {
                            let joined = a.join(*b);
                            changed |= joined != *a;
                            *a = joined;
                        }
                        changed
                    }
                };
                if changed && position[index] != usize::MAX {
                    work.insert(position[index]);
                }
            }
        }
        Some(inputs)
    }

    fn atom(&self, atom: u32) -> &'p str {
        self.cx.atom(atom)
    }

    fn span(&self, at: u32) -> Span {
        self.cx.body.spans[at as usize]
    }

    /// The span a value's `src` names.
    fn src_span(&self, src: u32) -> Option<Span> {
        match src {
            0 => None,
            s if s >= PARAM => self.cx.body.locals.get((s - PARAM) as usize).map(|l| l.span),
            s => self.cx.body.spans.get(s as usize - 1).copied(),
        }
    }

    /// Records a finding at `at`, with the value's source as the first step of its trace.
    fn report(&mut self, kind: FlowKind, at: u32, v: Val, message: String, input: Option<&str>, sink_note: &'static str) {
        if !self.reporting {
            return;
        }
        let path = &self.cx.facts.path;
        let mut steps = Vec::new();
        if let Some(span) = self.src_span(v.src) {
            steps.push(TraceStep { path: path.clone(), span, note: source_note(v).to_string() });
        }
        steps.push(TraceStep { path: path.clone(), span: self.span(at), note: sink_note.to_string() });
        let trace = Trace::new(steps, input.map(str::to_string));
        self.found.push(Found { kind, function: self.cx.id, span: self.span(at), message, trace });
    }

    /// The sink `sink` receives `v` at `at`: report what it proves, and record which parameters reach it.
    fn sink(&mut self, at: u32, sink: Sink, v: Val) {
        if let Some((kind, message, input)) = verdict(sink, v) {
            self.report(kind, at, v, message, input, sink_note(sink));
        }
        if let Some((message, input)) = self.backtracks(sink, v) {
            self.report(FlowKind::CatastrophicRegex, at, v, message, Some(&input), sink_note(sink));
        }
        if self.reporting {
            let auth = v.auth_params;
            let steps = vec![(self.cx.id, self.span(at), sink_note(sink))];
            for param in (0..8u8).filter(|p| v.params & (1 << p) != 0) {
                let hit = Hit { param, sink, auth: auth & (1 << param) != 0, clean: v.clean, steps: steps.clone() };
                self.add_hit(hit);
            }
        }
    }

    /// What a polynomially backtracking regex run on `v` proves: only unchecked text from a request,
    /// a URL, a file or a response is an attack; a parameter's is reported where a caller passes such text.
    fn backtracks(&self, sink: Sink, v: Val) -> Option<(String, String)> {
        let Sink::Backtracks { file, regex } = sink else { return None };
        if v.kinds & (REQUEST | URL | TEXT) == 0 || v.clean & clean::CHECKED != 0 || v.constant() {
            return None;
        }
        let program = self.cx.program;
        let input = self.backtracking.attack(program, file, regex)?;
        let literal = &program.files[file].regexes[regex as usize];
        let message = format!(
            "`/{}/{}` backtracks polynomially on {}: a failing match on `{input}` takes over a million steps",
            literal.pattern,
            literal.flags,
            kind_name(v.kinds)
        );
        Some((message, input.to_string()))
    }

    fn add_hit(&mut self, hit: Hit) {
        let duplicate = self.hits.iter().any(|h| h.param == hit.param && h.sink == hit.sink && h.auth == hit.auth);
        if !duplicate && self.hits.len() < MAX_HITS {
            self.hits.push(hit);
        }
    }

    fn step(&mut self, at: u32, op: &Op, state: &mut [Val], block: u32) {
        match op {
            Op::Const { to, value } => state[*to as usize] = self.constant(value),
            Op::Alloc { to, .. } => state[*to as usize] = Val { must: must::CONST | must::FRESH, ..Val::SILENT },
            Op::Closure { to, .. } => state[*to as usize] = Val { must: must::CONST, ..Val::SILENT },
            Op::Catch { to } | Op::Yield { to, .. } => state[*to as usize] = Val::SILENT,
            Op::Copy { to, from } => state[*to as usize] = state[*from as usize],
            Op::Assert { to, from, claim } => {
                let mut v = state[*from as usize];
                if let Claim::As(crate::model::TyTag::Number) = claim {
                    v.must |= must::NUMBER;
                }
                state[*to as usize] = v;
            }
            Op::LoadOuter { to, slot } => state[*to as usize] = self.load_outer(at, slot),
            Op::StoreOuter { slot: Slot::Global(name), from } => {
                if self.atom(*name) == "location" {
                    self.url_args.insert(*from);
                }
            }
            Op::StoreOuter { .. } => {}
            Op::Load { to, base, key } => {
                let v = self.load(at, state, *base, key);
                state[*to as usize] = v;
            }
            Op::Store { base, key, from } => self.store(at, state, *base, key, *from),
            Op::Delete { to, .. } => state[*to as usize] = Val { must: must::CONST, ..Val::SILENT },
            Op::Unary { to, op, a } => {
                let v = state[*a as usize];
                state[*to as usize] = match op {
                    UnOp::TypeOf | UnOp::Not | UnOp::Void => Val { must: must::CONST, ..Val::SILENT },
                    _ => Val { must: must::NUMBER, may: v.may & may::RANDOM, ..Val::SILENT },
                };
            }
            Op::Binary { to, op, a, b } => {
                let v = self.binary(at, state, *op, *a, *b);
                state[*to as usize] = v;
            }
            Op::Concat { to, parts } => {
                let v = self.concat(at, *to, state, parts);
                state[*to as usize] = v;
            }
            Op::Spread { to, from, .. } => {
                let (into, from) = (state[*to as usize], state[*from as usize].carried());
                state[*to as usize] = Val { must: into.must & must::FRESH, ..into.join(from) };
            }
            Op::Iterate { to, of, keys } => {
                let of = state[*of as usize];
                let foreign = of.params != 0 || of.tainted();
                state[*to as usize] = if *keys {
                    Val { may: if foreign { may::KEY } else { 0 }, ..of.carried() }
                } else if of.may & may::KEYS != 0 {
                    let entry = if of.may & may::ENTRY != 0 { may::ENTRY } else { may::KEY };
                    Val { may: (of.may & may::PASS) | entry, ..of.carried() }
                } else {
                    of.carried()
                };
            }
            Op::Await { to, of } => {
                let mut v = state[*of as usize];
                if v.may & may::FETCHING != 0 {
                    v.may = (v.may & !may::FETCHING) | may::RESPONSE;
                }
                state[*to as usize] = v;
            }
            Op::Call { .. } => self.call(at, op, state, block),
        }
        // A response handed on or returned is the receiver's to check.
        if !matches!(op, Op::Call { .. } | Op::Load { .. } | Op::Copy { .. } | Op::Await { .. } | Op::Assert { .. }) {
            for used in op.uses() {
                state[used as usize].may &= !may::RESPONSE;
            }
        }
    }

    fn constant(&self, value: &Const) -> Val {
        let base = Val { must: must::CONST, ..Val::SILENT };
        match value {
            Const::String(atom) => {
                let text = self.atom(*atom);
                let mut v = Val { must: must::CONST | must::STR, ..base };
                if text.starts_with('/') {
                    v.must |= must::ROOTED;
                }
                if text.ends_with(['/', '\\']) {
                    v.must |= must::SEP_END;
                }
                if text.eq_ignore_ascii_case("none") {
                    v.may |= may::NONE_ALG;
                }
                v
            }
            Const::Number(_) | Const::BigInt(_) => Val { must: must::CONST | must::NUMBER, ..base },
            _ => base,
        }
    }

    fn load_outer(&self, at: u32, slot: &Slot) -> Val {
        let ident = match slot {
            Slot::Global(name) => match self.atom(*name) {
                "window" | "self" | "globalThis" => Ident::Window,
                "document" => Ident::Document,
                "location" => return Val { ident: Ident::Location, ..Val::source(URL, at) },
                "process" => Ident::Process,
                "localStorage" | "sessionStorage" => Ident::WebStorage,
                "parent" | "top" | "opener" => Ident::OtherWindow,
                "JSON" => Ident::Json,
                "Math" => Ident::Math,
                "URL" => Ident::UrlClass,
                "Object" => Ident::ObjectClass,
                "Buffer" => Ident::Buffer,
                "__dirname" => return Val { must: must::PATHY, ..Val::SILENT },
                name => match global_api(name) {
                    Some(api) => Ident::Api(api),
                    None => Ident::None,
                },
            },
            Slot::Import { import, name } => {
                let Some(m) = module(&self.cx.facts.imports[*import].specifier) else { return Val::SILENT };
                match self.atom(*name) {
                    "*" | "default" => Ident::Module(m),
                    "sep" if m == Module::Path => Ident::Sep,
                    name => match import_api(m, name) {
                        Some(api) => Ident::Api(api),
                        None => Ident::None,
                    },
                }
            }
            Slot::Module(_) | Slot::Captured { .. } => Ident::None,
        };
        Val { ident, ..Val::SILENT }
    }

    fn load(&mut self, at: u32, state: &mut [Val], base: Local, key: &Key) -> Val {
        let b = state[base as usize];
        let name = match key {
            Key::Static(atom) => Some(self.atom(*atom)),
            _ => None,
        };
        if b.may & may::RESPONSE != 0 && matches!(name, Some("ok" | "status")) {
            state[base as usize].may &= !may::RESPONSE;
        }
        if name == Some("length") {
            return Val { must: must::NUMBER, ..Val::SILENT };
        }
        match (b.ident, name) {
            (Ident::Window | Ident::Document, Some("location" | "URL" | "documentURI" | "referrer" | "baseURI")) => {
                return Val { ident: Ident::Location, ..Val::source(URL, at) };
            }
            (Ident::Window, Some("localStorage" | "sessionStorage")) => return Val { ident: Ident::WebStorage, ..Val::SILENT },
            (Ident::Window, Some("parent" | "top" | "opener")) => return Val { ident: Ident::OtherWindow, ..Val::SILENT },
            (Ident::Window, Some("document")) => return Val { ident: Ident::Document, ..Val::SILENT },
            (Ident::Document, Some("cookie")) => return Val::source(STORAGE, at),
            (Ident::Location, Some("href" | "origin")) => return Val { must: must::WELLFORMED, ..b.carried() },
            (Ident::Process, Some("argv")) => return Val::source(PATH, at),
            (Ident::Module(Module::Fs), Some("promises")) => return Val { ident: Ident::Module(Module::FsPromises), ..Val::SILENT },
            (Ident::Module(Module::Path), Some("sep")) => return Val { ident: Ident::Sep, ..Val::SILENT },
            (Ident::Module(Module::Path), Some("posix" | "win32")) => return b,
            (Ident::Module(m), Some(name)) => {
                return Val { ident: import_api(m, name).map_or(Ident::None, Ident::Api), ..Val::SILENT };
            }
            (Ident::None, Some("dirname" | "filename")) if self.is_import_meta(base) => return Val { must: must::PATHY, ..Val::SILENT },
            _ => {}
        }
        let mut v = b.carried();
        if matches!(name, Some("searchParams" | "headers")) {
            v.may |= may::KEYED;
        }
        if b.kinds & REQUEST != 0 && matches!(name, Some("url" | "href" | "originalUrl")) {
            v.must |= must::WELLFORMED;
        }
        if b.may & may::ENTRY != 0 && matches!(key, Key::Index(0)) {
            v.may |= may::KEY;
        }
        if b.must & must::NULL_PROTO == 0 {
            v.deep_kinds = b.deep_kinds;
            v.deep_params = b.deep_params;
            if b.may & may::DEEP != 0 && (b.params != 0 || b.tainted()) {
                v.may |= may::DEEP;
            }
            // A key of the object it indexes reads that object's own values; a foreign or tainted key may traverse `Object.prototype`.
            if let Key::Dynamic(k_local) = key {
                let k = state[*k_local as usize];
                let safe_key = k.constant()
                    || k.must & must::NUMBER != 0
                    || matches!(self.cx.body.locals[*k_local as usize].tag, TyTag::Number | TyTag::Bool | TyTag::Symbol)
                    || proto_guarded(k);
                if !safe_key {
                    let through_key = k.may & may::KEY != 0 && k.params & b.params == 0 && k.kinds & b.kinds & EXTERNAL == 0;
                    if through_key && (b.params != 0 || b.tainted()) {
                        v.may |= may::DEEP;
                        if v.src == 0 || v.src >= PARAM {
                            v.src = k.src;
                        }
                    }
                    let same_object_key = k.may & may::KEY != 0 && (k.params & b.params != 0 || k.kinds & b.kinds & EXTERNAL != 0);
                    if !same_object_key {
                        let key_taint = k.kinds & EXTERNAL;
                        if key_taint != 0 {
                            v.deep_kinds |= key_taint;
                            if v.src == 0 || v.src >= PARAM {
                                v.src = k.src;
                            }
                        }
                        let key_params = k.params & !b.params;
                        if key_params != 0 {
                            v.deep_params |= key_params;
                            if v.src == 0 {
                                v.src = k.src;
                            }
                        }
                    }
                }
            }
        }
        v
    }

    /// A variable whose name says its markup was escaped or sanitized: `safeHtml`, `escaped`.
    fn says_clean(&self, local: Local) -> bool {
        let Some(name) = self.cx.body.locals[local as usize].name else { return false };
        let name = self.atom(name).to_ascii_lowercase();
        ["sanitiz", "escape", "purif", "encode", "safe", "trusted"].iter().any(|word| name.contains(word))
    }

    fn is_import_meta(&self, local: Local) -> bool {
        matches!(
            self.cx.defs[local as usize].map(|d| &self.cx.body.ops[d as usize]),
            Some(Op::LoadOuter { slot: Slot::Global(name), .. }) if self.atom(*name) == "import.meta"
        )
    }

    fn store(&mut self, at: u32, state: &mut [Val], base: Local, key: &Key, from: Local) {
        let (b, v) = (state[base as usize], state[from as usize]);
        let name = match key {
            Key::Static(atom) => Some(self.atom(*atom)),
            _ => None,
        };
        let says_clean = self.says_clean(from);
        match name {
            Some("innerHTML" | "outerHTML") if !says_clean => self.sink(at, Sink::Html, v),
            Some("dangerouslySetInnerHTML") if v.may & may::HTML != 0 => self.sink(at, Sink::Html, v),
            Some("href" | "src" | "action" | "formAction") if script_url(const_text(self.cx, from)) => {
                let message = "a `javascript:` URL runs its text as code when followed".to_string();
                self.report(FlowKind::EvalOrScriptUrl, at, v, message, None, "the script URL is set here");
            }
            Some("href") if b.ident == Ident::Location => {
                self.url_args.insert(from);
            }
            Some("algorithms") if v.may & may::NONE_ALG != 0 => {
                self.weak(at, v, "`'none'` among the accepted JWT algorithms accepts unsigned tokens")
            }
            Some("algorithm") if v.may & may::NONE_ALG != 0 && v.must & must::CONST != 0 => {
                self.weak(at, v, "the JWT algorithm `'none'` signs nothing");
            }
            _ => {}
        }
        if b.may & may::DEEP != 0 {
            let message = "a write into an object reached through an unchecked key of another object: with the key `__proto__` that object is `Object.prototype`".to_string();
            self.report(FlowKind::PrototypePollutionKey, at, b, message, Some("__proto__"), "written here");
        } else if let Key::Dynamic(_) = key {
            self.write_deep(at, b);
        }
        if let Key::Dynamic(_) = key
            && self.reporting
            && b.params != 0
            && b.may & may::DEEP == 0
            && b.must & must::FRESH == 0
        {
            let base = b.params.trailing_zeros() as u8;
            let steps = vec![(self.cx.id, self.span(at), "a key is written into the object here")];
            self.add_hit(Hit { param: base, sink: Sink::Key { base }, auth: false, clean: 0, steps });
        }
        // A fresh container takes on what is stored in it.
        let b = &mut state[base as usize];
        let state_fresh = b.must & must::FRESH;
        if b.params == 0 && b.kinds == 0 {
            let mut flags = v.may & (may::PASS | may::NONE_ALG);
            if name == Some("__html") && !says_clean {
                flags |= may::HTML;
            }
            if name == Some("shell")
                && !matches!(
                    self.cx.defs[from as usize].map(|d| &self.cx.body.ops[d as usize]),
                    Some(Op::Const { value: Const::Bool(false), .. })
                )
            {
                flags |= may::SHELL;
            }
            let carried = Val { may: flags, ..v.carried() };
            *b = Val { must: b.must & !must::CONST, ident: b.ident, ..b.join(carried) };
            b.must |= state_fresh;
            if name == Some("__html") {
                b.clean = v.clean;
            }
        }
    }

    fn binary(&mut self, at: u32, state: &[Val], op: BinOp, a: Local, b: Local) -> Val {
        let (x, y) = (state[a as usize], state[b as usize]);
        match op {
            BinOp::Add if [(x, y), (y, x)].iter().any(|(n, other)| n.must & must::NUMBER != 0 && n.constant() && !other.text()) => {
                // `rect.w + 6`: a number literal added to a value not known to be text is arithmetic.
                Val { must: must::NUMBER, may: (x.may | y.may) & may::RANDOM, ..Val::SILENT }
            }
            BinOp::Add => {
                let mut v = x.carried().join(y.carried());
                v.must = (x.must & y.must & (must::CONST | must::NUMBER)) | (x.must & (must::PATHY | must::ROOTED));
                if y.ident == Ident::Sep || y.must & must::SEP_END != 0 {
                    v.must |= must::SEP_END;
                }
                if !(x.constant() && y.constant()) {
                    v.may |= may::BUILT;
                }
                v
            }
            BinOp::Eq | BinOp::NotEq | BinOp::StrictEq | BinOp::StrictNotEq => {
                self.compare(at, x, y);
                Val { must: must::CONST, ..Val::SILENT }
            }
            _ => Val { must: must::NUMBER, may: (x.may | y.may) & may::RANDOM, ..Val::SILENT },
        }
    }

    /// `===` on a secret against a value that is not a constant leaks the secret through timing.
    fn compare(&mut self, at: u32, x: Val, y: Val) {
        let (secret, other) = if x.kinds & SECRET != 0 { (x, y) } else { (y, x) };
        if secret.kinds & SECRET != 0 && !other.constant() {
            let message =
                "a secret digest is compared with `===`, which returns at the first differing byte: the time it takes leaks the secret"
                    .to_string();
            self.report(FlowKind::TimingUnsafeSecretCompare, at, secret, message, None, "compared here");
        }
    }

    fn concat(&mut self, at: u32, to: Local, state: &[Val], pieces: &[Piece]) -> Val {
        let mut v = Val { must: must::CONST | must::STR, ..Val::SILENT };
        let holes: Vec<Val> = pieces.iter().filter_map(|p| if let Piece::Hole(h) = p { Some(state[*h as usize]) } else { None }).collect();
        let parts: Vec<Part> = pieces.iter().map(|p| if let Piece::Text(t) = p { Part::Text(self.atom(*t)) } else { Part::Hole }).collect();
        for hole in &holes {
            let hole = hole.carried();
            v = Val { must: v.must & hole.must, ..v.join(hole) };
            if !hole.constant() {
                v.may |= may::BUILT;
            }
        }
        v.must |= must::STR;
        v.auth = 0;
        v.auth_params = 0;
        let literal_start = matches!(parts.first(), Some(Part::Text(_)));
        for (hole, position) in holes.iter().zip(context::url(&parts)) {
            let chosen = hole.params != 0 || hole.kinds & REQUEST != 0;
            if literal_start && matches!(position, Url::Path | Url::Query) && chosen && !hole.constant() {
                v.may |= may::FED;
            }
            match position {
                Url::Whole => {
                    v.auth |= hole.auth;
                    v.auth_params |= hole.auth_params;
                }
                Url::Host | Url::AfterHost => {
                    v.auth |= hole.kinds;
                    v.auth_params |= hole.params;
                }
                _ => {}
            }
            if position == Url::AfterHost && !hole.constant() && hole.must & must::ROOTED == 0 {
                v.may |= may::AUTH_HOLE;
                v.src = at + 1;
            }
        }
        let text: String = parts.iter().map(|p| if let Part::Text(t) = p { *t } else { " " }).collect();
        match parts.first() {
            Some(Part::Text(t)) if t.starts_with('/') && !t.starts_with("//") => v.must |= must::ROOTED,
            Some(Part::Hole) if holes[0].must & must::ROOTED != 0 => v.must |= must::ROOTED,
            _ => {}
        }
        match parts.last() {
            Some(Part::Text(t)) if t.ends_with(['/', '\\']) => v.must |= must::SEP_END,
            Some(Part::Hole) if holes.last().is_some_and(|h| h.must & must::SEP_END != 0 || h.ident == Ident::Sep) => {
                v.must |= must::SEP_END
            }
            _ => {}
        }
        let first_word = text.split_whitespace().next().unwrap_or("").to_ascii_lowercase();
        if v.may & may::BUILT != 0 && STATEMENTS.contains(&first_word.as_str()) {
            v.may |= may::SQL;
        }
        if has_placeholder(&text) {
            v.may |= may::PLACEHOLDER;
        }
        let contexts = context::html(&parts).or_else(|| {
            if !self.reporting || !holes.iter().any(|h| h.may & may::JSON != 0) {
                return None;
            }
            context::attributes(&parts).filter(|_| !text_use::only_text(self.cx, to))
        });
        for (hole, html) in holes.iter().zip(contexts.into_iter().flatten()) {
            if html != Html::Data && html != Html::Tag && html != Html::Raw {
                self.sink(at, Sink::Markup(html), *hole);
            }
        }
        v
    }

    fn target(&self, op: &Op, state: &[Val]) -> Target<'p> {
        let Op::Call { callee, this, new, .. } = op else { return Target::Unknown };
        let cx = self.cx;
        let receiver = this.map(|t| state[t as usize].ident);
        let method = |name: &'p str| match receiver.and_then(|ident| namespace_api(ident, name)) {
            Some(api) => Target::Api(api),
            None => Target::Method(name),
        };
        match callee {
            CalleeRef::Site(site) => {
                if let Some(id) = cx.program.calls.targets[cx.id].get(*site as usize).copied().flatten() {
                    return Target::Function(id);
                }
                let call = &cx.function.calls[*site as usize];
                match (&call.callee, this) {
                    (Callee::Import { import, name }, _) => {
                        let api = module(&cx.facts.imports[*import].specifier).and_then(|m| import_api(m, name));
                        match api {
                            Some(api) => Target::Api(api),
                            None if call.name == "fetch" && this.is_none() => Target::Api(Api::Fetch),
                            None if this.is_some() => method(call.name.as_str()),
                            None => Target::Unknown,
                        }
                    }
                    (_, Some(_)) => method(call.name.as_str()),
                    (Callee::Unknown, None) if call.name == "addEventListener" => Target::Method(call.name.as_str()),
                    (Callee::Unknown, None) => global_api(&call.name).map_or(Target::Unknown, Target::Api),
                    _ => Target::Unknown,
                }
            }
            CalleeRef::Member { key } => method(cx.atom(*key)),
            CalleeRef::Global(name) if *new => constructor_api(cx.atom(*name)).map_or(Target::Unknown, Target::Api),
            CalleeRef::Global(name) => global_api(cx.atom(*name)).map_or(Target::Unknown, Target::Api),
            CalleeRef::Value(value) => match cx.defs[*value as usize].map(|d| &cx.body.ops[d as usize]) {
                Some(Op::Closure { function, .. }) => {
                    let first = cx.program.calls.functions.partition_point(|(f, _)| *f < cx.file);
                    Target::Function(first + function)
                }
                _ => match state[*value as usize].ident {
                    Ident::Api(api) if *new => match api {
                        Api::RegExp | Api::NewFunction => Target::Api(api),
                        _ => Target::Unknown,
                    },
                    Ident::Api(api) => Target::Api(api),
                    Ident::UrlClass if *new => Target::Api(Api::NewUrl),
                    _ => Target::Unknown,
                },
            },
        }
    }

    fn call(&mut self, at: u32, op: &Op, state: &mut [Val], block: u32) {
        let Op::Call { to, this, args, .. } = op else { return };
        let caught = self.cx.body.blocks[block as usize].unwind.is_some();
        let result = match self.target(op, state) {
            Target::Function(id) => self.instantiate(at, id, args, state, caught),
            Target::Api(api) => self.api(at, api, args, state, caught),
            Target::Method(name) => self.method(at, name, *this, args, state),
            Target::Unknown => Val::SILENT,
        };
        // What a callee is handed, it may check or keep.
        for a in args {
            state[a.value as usize].may &= !may::RESPONSE;
        }
        state[*to as usize] = result;
    }

    /// A call of a program function: its summary, instantiated with the arguments.
    fn instantiate(&mut self, at: u32, id: FunctionId, args: &[crate::model::Arg], state: &[Val], caught: bool) -> Val {
        let passed: Vec<Option<Val>> = args.iter().map(|a| (!a.spread).then(|| state[a.value as usize])).collect();
        self.instantiate_vals(at, id, &passed, caught)
    }

    fn write_deep(&mut self, at: u32, b: Val) {
        if b.deep_kinds & EXTERNAL != 0 {
            let message = format!(
                "a write into an object reached through an unchecked property path from {}: with `__proto__` or `constructor`/`prototype` segments that object is `Object.prototype`",
                kind_name(b.deep_kinds)
            );
            let v = Val { kinds: b.deep_kinds, src: b.src, ..b };
            self.report(FlowKind::PrototypePollutionKey, at, v, message, Some("__proto__"), "written here");
        }
        if self.reporting && b.deep_params != 0 {
            let base = (b.params != 0 && b.must & must::FRESH == 0).then(|| b.params.trailing_zeros() as u8);
            let steps = vec![(self.cx.id, self.span(at), "the traversed path is written here")];
            for param in (0..8u8).filter(|p| b.deep_params & (1 << p) != 0) {
                self.add_hit(Hit { param, sink: Sink::PathKey { base }, auth: false, clean: 0, steps: steps.clone() });
            }
        }
    }

    fn instantiate_vals(&mut self, at: u32, id: FunctionId, args: &[Option<Val>], caught: bool) -> Val {
        let summary = &self.table[id];
        let passed = |i: u8| args.get(i as usize).copied().flatten();
        for hit in summary.hits.clone() {
            let Some(v) = passed(hit.param) else { continue };
            let mut v = Val { clean: v.clean | hit.clean, ..v };
            if !hit.auth {
                v.auth = 0;
                v.auth_params = 0;
                v.may &= !may::AUTH_HOLE;
            }
            let sink = match hit.sink {
                Sink::Key { .. } => {
                    if v.may & may::DEEP != 0 {
                        let message = "an object reached through an unchecked key of another object is passed to a call that writes keys into it: with the key `__proto__` that object is `Object.prototype`".to_string();
                        self.report_through(FlowKind::PrototypePollutionKey, at, v, message, Some("__proto__"), &hit);
                    } else if v.deep_kinds & EXTERNAL != 0 {
                        let message = format!(
                            "an object reached through an unchecked property path from {} is passed to a call that writes keys into it: with `__proto__` or `constructor`/`prototype` segments that object is `Object.prototype`",
                            kind_name(v.deep_kinds)
                        );
                        let reported = Val { kinds: v.deep_kinds, src: v.src, ..v };
                        self.report_through(FlowKind::PrototypePollutionKey, at, reported, message, Some("__proto__"), &hit);
                    }
                    if self.reporting && v.deep_params != 0 && hit.steps.len() < MAX_DEPTH {
                        let base = (v.params != 0 && v.must & must::FRESH == 0).then(|| v.params.trailing_zeros() as u8);
                        let mut steps = vec![(self.cx.id, self.span(at), "passed to the call here")];
                        steps.extend(hit.steps.iter().copied());
                        for param in (0..8u8).filter(|p| v.deep_params & (1 << p) != 0) {
                            self.add_hit(Hit { param, sink: Sink::PathKey { base }, auth: false, clean: 0, steps: steps.clone() });
                        }
                    }
                    if self.reporting && v.params != 0 && v.may & may::DEEP == 0 && hit.steps.len() < MAX_DEPTH {
                        let mut steps = vec![(self.cx.id, self.span(at), "passed to the call here")];
                        steps.extend(hit.steps.iter().copied());
                        let base = v.params.trailing_zeros() as u8;
                        self.add_hit(Hit { param: base, sink: Sink::Key { base }, auth: false, clean: 0, steps });
                    }
                    continue;
                }
                Sink::PathKey { base } => {
                    let base_val = base.and_then(passed);
                    if base_val.is_some_and(|b| b.must & must::NULL_PROTO != 0) {
                        continue;
                    }
                    if v.constant() || v.must & must::NUMBER != 0 || proto_guarded(v) {
                        continue;
                    }
                    if v.tainted() {
                        let message = format!(
                            "a property path from {} reaches a multi-segment writer without guarding `__proto__`, `constructor` and `prototype` (or `Object.hasOwn`): a crafted path writes to `Object.prototype`",
                            kind_name(v.kinds)
                        );
                        self.report_through(FlowKind::PrototypePollutionKey, at, v, message, Some("__proto__"), &hit);
                    }
                    if self.reporting && v.params != 0 && hit.steps.len() < MAX_DEPTH {
                        let mut steps = vec![(self.cx.id, self.span(at), "passed to the call here")];
                        steps.extend(hit.steps.iter().copied());
                        let next_base =
                            base_val.and_then(|b| (b.params != 0 && b.must & must::FRESH == 0).then(|| b.params.trailing_zeros() as u8));
                        for param in (0..8u8).filter(|p| v.params & (1 << p) != 0) {
                            self.add_hit(Hit {
                                param,
                                sink: Sink::PathKey { base: next_base },
                                auth: false,
                                clean: v.clean & clean::PROTO_SAFE,
                                steps: steps.clone(),
                            });
                        }
                    }
                    continue;
                }
                Sink::Throws { .. } if caught => continue,
                Sink::Html => continue,
                sink => sink,
            };
            if let Some((kind, message, input)) = verdict(sink, v) {
                self.report_through(kind, at, v, message, input, &hit);
            }
            if let Some((message, input)) = self.backtracks(sink, v) {
                self.report_through(FlowKind::CatastrophicRegex, at, v, message, Some(&input), &hit);
            }
            if self.reporting && v.params != 0 && hit.steps.len() < MAX_DEPTH {
                let mut steps = vec![(self.cx.id, self.span(at), "passed to the call here")];
                steps.extend(hit.steps.iter().copied());
                for param in (0..8u8).filter(|p| v.params & (1 << p) != 0) {
                    let auth = hit.auth && v.auth_params & (1 << param) != 0;
                    self.add_hit(Hit { param, sink: hit.sink, auth, clean: v.clean, steps: steps.clone() });
                }
            }
        }
        let Some(ret) = summary.ret else { return Val::SILENT };
        let mut v = Val { params: 0, auth_params: 0, deep_params: 0, ..ret };
        if ret.params == 0 {
            v.params = 0;
        }
        let mut flowing: Option<Val> = None;
        for param in (0..8u8).filter(|p| ret.params & (1 << p) != 0) {
            if let Some(a) = passed(param) {
                flowing = Some(flowing.map_or(a, |f| f.join(a)));
            }
        }
        let base_null_proto = flowing.is_some_and(|a| a.must & must::NULL_PROTO != 0) && ret.must & must::FRESH == 0;
        if let Some(a) = flowing {
            v.kinds |= a.kinds;
            v.params = a.params;
            v.clean = ret.clean | a.clean;
            v.may |= a.may & may::PASS;
            v.must &= a.must;
            if base_null_proto {
                v.must |= must::NULL_PROTO;
            }
            if v.src == 0 || v.src >= PARAM {
                v.src = a.src;
            }
        } else if v.src >= PARAM {
            v.src = 0;
        }
        if base_null_proto {
            v.deep_kinds = 0;
            v.deep_params = 0;
            v.may &= !may::DEEP;
        } else {
            for param in (0..8u8).filter(|p| ret.deep_params & (1 << p) != 0) {
                if let Some(a) = passed(param)
                    && !a.constant()
                    && a.must & must::NUMBER == 0
                    && !proto_guarded(a)
                {
                    v.deep_kinds |= a.kinds & EXTERNAL;
                    v.deep_params |= a.params;
                    if a.may & may::KEY != 0 {
                        v.may |= may::DEEP;
                    }
                    if a.kinds & EXTERNAL != 0 && (v.src == 0 || v.src >= PARAM) {
                        v.src = a.src;
                    }
                }
            }
        }
        for param in (0..8u8).filter(|p| ret.auth_params & (1 << p) != 0) {
            if let Some(a) = passed(param) {
                v.auth |= a.auth;
                v.auth_params |= a.auth_params;
            }
        }
        if ret.src != 0 && ret.src < PARAM {
            v.src = at + 1;
        }
        v.ident = Ident::None;
        v.may |= may::MADE;
        v
    }

    /// A finding at a call whose callee carries the value on to a sink.
    fn report_through(&mut self, kind: FlowKind, at: u32, v: Val, message: String, input: Option<&str>, hit: &Hit) {
        if !self.reporting {
            return;
        }
        let program = self.cx.program;
        let path = &self.cx.facts.path;
        let mut steps = Vec::new();
        if let Some(span) = self.src_span(v.src) {
            steps.push(TraceStep { path: path.clone(), span, note: source_note(v).to_string() });
        }
        steps.push(TraceStep { path: path.clone(), span: self.span(at), note: "passed to the call here".to_string() });
        for (function, span, note) in &hit.steps {
            steps.push(TraceStep { path: program.function_path(*function).clone(), span: *span, note: note.to_string() });
        }
        let trace = Trace::new(steps, input.map(str::to_string));
        self.found.push(Found { kind, function: self.cx.id, span: self.span(at), message, trace });
    }

    fn api(&mut self, at: u32, api: Api, args: &[crate::model::Arg], state: &mut [Val], caught: bool) -> Val {
        let local = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| a.value);
        let val = |state: &[Val], i: usize| local(i).map_or(Val::SILENT, |a| state[a as usize]);
        let first = val(state, 0);
        match api {
            Api::Shell => {
                self.sink(at, Sink::Shell, first);
                Val::SILENT
            }
            Api::ShellOption => {
                if (1..args.len()).any(|i| val(state, i).may & may::SHELL != 0) {
                    self.sink(at, Sink::Shell, first);
                }
                Val::SILENT
            }
            Api::Eval | Api::Import => {
                self.sink(at, Sink::Code, first);
                Val::SILENT
            }
            Api::NewFunction | Api::Timer => {
                let count = if api == Api::Timer { 1 } else { args.len() };
                for i in 0..count {
                    let function = local(i)
                        .and_then(|l| self.cx.defs[l as usize])
                        .is_some_and(|d| matches!(self.cx.body.ops[d as usize], Op::Closure { .. }));
                    if !function {
                        let v = val(state, i);
                        self.sink(at, Sink::Code, v);
                        self.sink(at, Sink::CodeString, v);
                    }
                }
                Val::SILENT
            }
            Api::Fetch | Api::Socket => {
                if let Some(l) = local(0) {
                    self.url_args.insert(l);
                }
                self.sink(at, Sink::Fetch, first);
                self.sink(at, Sink::UrlUse, first);
                match api {
                    Api::Fetch => Val { may: may::FETCHING | (first.may & may::FED), src: at + 1, ..Val::SILENT },
                    _ => Val::SILENT,
                }
            }
            Api::NewRequest => {
                // Constructing a `Request` does not perform a network request; check URL authority
                // injection here and propagate taint so a later `fetch(req)` still catches SSRF.
                if let Some(l) = local(0) {
                    self.url_args.insert(l);
                }
                self.sink(at, Sink::UrlUse, first);
                first.carried()
            }
            Api::NewUrl => {
                if let Some(l) = local(0) {
                    self.url_args.insert(l);
                }
                if args.len() == 1 && !caught {
                    self.sink(at, Sink::Throws { new_url: true }, first);
                }
                Val { must: first.must & must::WELLFORMED, ..first.carried() }
            }
            Api::FsRead | Api::FsList | Api::FsPath => {
                if let Some(l) = local(0) {
                    self.fs_args.insert(l);
                }
                self.sink(at, Sink::FsPath, first);
                match api {
                    Api::FsRead => Val::source(TEXT, at),
                    Api::FsList => Val::source(PATH, at),
                    _ => Val::SILENT,
                }
            }
            Api::Glob => {
                self.sink(at, Sink::Glob, first);
                Val::SILENT
            }
            Api::MatchesGlob => {
                let pattern = val(state, 1);
                self.sink(at, Sink::Glob, pattern);
                Val { must: must::CONST, ..Val::SILENT }
            }
            Api::RegExp => {
                self.sink(at, Sink::Pattern, first);
                Val::SILENT
            }
            Api::Decode => {
                if !caught {
                    self.sink(at, Sink::Throws { new_url: false }, first);
                }
                Val { clean: first.clean & !clean::URI, ..first.carried() }
            }
            Api::Encode => Val { clean: first.clean | clean::URI, ..first.carried() },
            Api::Basename => Val { clean: first.clean | clean::BASENAME, ..first.carried() },
            Api::PathMake => {
                let mut v = Val::SILENT;
                for i in 0..args.len() {
                    v = v.join(val(state, i).carried());
                }
                Val { must: must::PATHY | must::STR, may: v.may & !may::BUILT, ..v }
            }
            Api::Cwd => Val { must: must::PATHY | must::STR, ..Val::SILENT },
            Api::Promisify => Val { ident: first.ident, ..Val::SILENT },
            Api::Stringify => {
                Val { may: (first.may & may::PASS) | may::JSON, must: (first.must & must::CONST) | must::STR, ..first.carried() }
            }
            Api::Parse => Val { may: first.may & !may::JSON, ..first.carried() },
            Api::Numeric => Val { must: must::NUMBER, may: first.may & may::RANDOM, ..Val::SILENT },
            Api::Text => Val { must: (first.must & must::CONST) | must::STR, ..first.carried() },
            Api::Prompt => Val::source(TEXT, at),
            Api::StorageGet => Val::source(STORAGE, at),
            Api::Write => {
                self.sink(at, Sink::Html, first);
                Val::SILENT
            }
            Api::Hasher => Val { may: may::HASHER, ..Val::SILENT },
            Api::Random => Val { may: may::RANDOM, must: must::NUMBER, src: at + 1, ..Val::SILENT },
            Api::CanParse => Val { must: must::CONST, ..Val::SILENT },
            Api::Keys { entries } => {
                let foreign = first.params != 0 || first.tainted();
                let flags = match (foreign, entries) {
                    (false, _) => 0,
                    (true, false) => may::KEYS,
                    (true, true) => may::KEYS | may::ENTRY,
                };
                Val { may: (first.may & may::PASS) | flags, ..first.carried() }
            }
            Api::ObjectCreate => {
                let null_proto = local(0).is_some_and(|l| is_null_const(self.cx, l));
                let must = if null_proto { must::FRESH | must::NULL_PROTO } else { must::FRESH };
                Val { must, ..Val::SILENT }
            }
            Api::ObjectAssign => {
                if args.len() >= 2 {
                    if first.may & may::DEEP != 0 {
                        let message = "a write into an object reached through an unchecked key of another object: with the key `__proto__` that object is `Object.prototype`".to_string();
                        self.report(FlowKind::PrototypePollutionKey, at, first, message, Some("__proto__"), "written here");
                    } else {
                        self.write_deep(at, first);
                    }
                }
                first
            }
            Api::MapNew => Val { must: must::FRESH | must::NULL_PROTO, ..Val::SILENT },
            Api::SearchParams | Api::FormDataNew => {
                let carried = first.carried();
                Val { may: carried.may | may::KEYED, ..carried }
            }
            Api::Kdf => {
                let salt = val(state, 1);
                if salt.may & may::RANDOM != 0 {
                    self.weak(at, salt, "a salt from `Math.random()` is predictable");
                }
                Val::source(SECRET, at)
            }
            Api::Cipher => {
                if const_text(self.cx, local(0).unwrap_or(u32::MAX)).is_some_and(|name| name.to_ascii_lowercase().contains("ecb")) {
                    self.weak(
                        at,
                        first,
                        "an ECB cipher encrypts equal blocks to equal blocks: the ciphertext shows the plaintext's patterns",
                    );
                }
                let (key, iv) = (val(state, 1), val(state, 2));
                if args.len() > 2 && iv.must & must::CONST != 0 {
                    self.weak(at, iv, "a constant IV makes equal plaintexts encrypt equally");
                }
                if (key.may | iv.may) & may::RANDOM != 0 {
                    self.weak(at, key, "a key or IV from `Math.random()` is predictable");
                }
                Val::SILENT
            }
        }
    }

    fn method(&mut self, at: u32, name: &'p str, this: Option<Local>, args: &[crate::model::Arg], state: &mut [Val]) -> Val {
        // A global function called bare: `addEventListener(…)` is `window`'s.
        let Some(this) = this else {
            if name == "addEventListener" {
                self.listener(at, args);
            }
            return Val::SILENT;
        };
        let r = state[this as usize];
        let local = |i: usize| args.get(i).filter(|a| !a.spread).map(|a| a.value);
        let val = |state: &[Val], i: usize| local(i).map_or(Val::SILENT, |a| state[a as usize]);
        let first = val(state, 0);
        let (regex, subject) = match name {
            "test" | "exec" => (Some(this), local(0)),
            "match" | "matchAll" | "replace" | "replaceAll" | "split" | "search" => (local(0), Some(this)),
            _ => (None, None),
        };
        if let (Some(regex), Some(subject)) = (regex.and_then(|r| literal_of(self.cx, r)), subject)
            && self.backtracking.attack(self.cx.program, self.cx.file, regex).is_some()
        {
            self.sink(at, Sink::Backtracks { file: self.cx.file, regex }, state[subject as usize]);
        }
        match name {
            "json" | "text" | "arrayBuffer" | "blob" | "formData" | "bytes" if r.may & may::RESPONSE != 0 => {
                if r.may & may::FED != 0 && self.reporting {
                    self.body_reads.push((at, this, r, name));
                }
                state[this as usize].may &= !may::RESPONSE;
                return Val::source(TEXT, at);
            }
            "formData" if r.kinds & REQUEST != 0 => {
                let carried = r.carried();
                return Val { may: carried.may | may::KEYED, ..carried };
            }
            "json" | "text" | "arrayBuffer" | "blob" | "bytes" if r.kinds & REQUEST != 0 => return r.carried(),
            "split" => {
                return if r.kinds != 0 || r.params != 0 || r.may & may::PASS != 0 {
                    Val { clean: r.clean & !clean::PROTO_SAFE, ..r.carried() }
                } else {
                    Val::SILENT
                };
            }
            "reduce" | "reduceRight" => {
                if let Some(cb_id) = local(0).and_then(|l| closure_of(self.cx, l)) {
                    let elem = iter_elem(r);
                    let acc = local(1).map_or(elem, |l| state[l as usize]);
                    let idx = Val { must: must::NUMBER, ..Val::SILENT };
                    return self.instantiate_vals(at, cb_id, &[Some(acc), Some(elem), Some(idx), Some(r)], false);
                }
            }
            "forEach" => {
                if let Some(cb_id) = local(0).and_then(|l| closure_of(self.cx, l)) {
                    let elem = iter_elem(r);
                    let second = if r.may & may::KEYED != 0 { r.carried() } else { Val { must: must::NUMBER, ..Val::SILENT } };
                    self.instantiate_vals(at, cb_id, &[Some(elem), Some(second), Some(r)], false);
                    return Val::SILENT;
                }
            }
            "replace" | "assign" if r.ident == Ident::Location => {
                if let Some(l) = local(0) {
                    self.url_args.insert(l);
                }
                return Val::SILENT;
            }
            "from" | "alloc" if r.ident == Ident::Buffer => {
                let constant = name == "alloc" || first.must & must::CONST != 0;
                return Val { must: if constant { must::CONST } else { 0 }, may: first.may & may::RANDOM, ..first.carried() };
            }
            "replace" | "replaceAll" => {
                let escaped = escapes(self.cx, local(0), local(1));
                let replacement = val(state, 1);
                let v = r.carried().join(Val { clean: clean::ALL, ..replacement.carried() });
                return Val { clean: v.clean | escaped, must: r.must & (must::CONST | must::STR | must::ROOTED), ..v };
            }
            "concat" => {
                let mut v = r.carried();
                for i in 0..args.len() {
                    v = v.join(val(state, i).carried());
                }
                return v;
            }
            "startsWith" | "endsWith" | "includes" => {
                if let Some(text) = local(0).and_then(|l| const_text(self.cx, l)) {
                    if host_literal(name, text) {
                        self.host_checks.push((at, this, format!("{name}('{text}')")));
                    }
                } else if name == "startsWith"
                    && let Some(dir) = local(0)
                {
                    let d = state[dir as usize];
                    if d.must & must::PATHY != 0 && d.must & must::SEP_END == 0 {
                        self.prefix_checks.push((at, this, dir));
                    }
                }
                return Val { must: must::CONST, ..Val::SILENT };
            }
            "test" | "exec" if r.ident == Ident::None && regex_of(self.cx, this).is_some() => {
                let pattern = regex_of(self.cx, this).unwrap_or_default();
                if let Some(subject) = local(0)
                    && host_regex(pattern)
                {
                    self.host_checks.push((at, subject, format!("/{pattern}/")));
                }
                return Val { must: must::CONST, ..Val::SILENT };
            }
            "update" if r.may & may::HASHER != 0 => return Val { may: may::HASHER, ..Val::SILENT },
            "digest" if r.may & may::HASHER != 0 => return Val::source(SECRET, at),
            "sign" if this_is_subtle(self.cx, this) => return Val::source(SECRET, at),
            "sendFile" | "download" => {
                if let Some(l) = local(0) {
                    self.fs_args.insert(l);
                }
                self.sink(at, Sink::FsPath, first);
                return Val::SILENT;
            }
            "redirect" | "open" if args.len() <= 2 => {
                let target = if name == "redirect" && args.len() == 2 { local(1) } else { local(0) };
                if let Some(l) = target {
                    self.url_args.insert(l);
                }
                return Val::SILENT;
            }
            "insertAdjacentHTML" => {
                let html = val(state, 1);
                self.sink(at, Sink::Html, html);
                return Val::SILENT;
            }
            "postMessage" if r.ident == Ident::OtherWindow => {
                let star = local(1).and_then(|l| const_text(self.cx, l)) == Some("*");
                if star && !first.constant() {
                    let message =
                        "`postMessage` to another window with target origin `'*'`: any page that framed or opened this one reads the data"
                            .to_string();
                    self.report(FlowKind::UnvalidatedPostmessageOrigin, at, first, message, None, "posted here");
                }
                return Val::SILENT;
            }
            "addEventListener" if matches!(r.ident, Ident::Window) => {
                self.listener(at, args);
                return Val::SILENT;
            }
            "setHeader" | "set" | "append" | "header" => {
                let header = local(0).and_then(|l| const_text(self.cx, l)).map(str::to_ascii_lowercase);
                if matches!(header.as_deref(), Some("set-cookie" | "authorization")) && val(state, 1).may & may::RANDOM != 0 {
                    let v = val(state, 1);
                    self.weak(at, v, "a session token or credential from `Math.random()` is predictable");
                }
            }
            "cookie" if val(state, 1).may & may::RANDOM != 0 => {
                let v = val(state, 1);
                self.weak(at, v, "a cookie value from `Math.random()` is predictable");
            }
            "query" | "execute" | "exec" | "unsafe" | "raw" | "$queryRawUnsafe" | "$executeRawUnsafe" => {
                let unescaped = matches!(name, "unsafe" | "raw" | "$queryRawUnsafe" | "$executeRawUnsafe");
                self.sink(at, Sink::Sql { unescaped, bound: args.len() > 1 }, first);
            }
            "readText" => return Val::source(TEXT, at),
            _ => {}
        }
        if r.kinds != 0 || r.params != 0 || r.may & may::PASS != 0 { r.carried() } else { Val::SILENT }
    }

    /// `window.addEventListener('message', handler)` whose handler reads `data` and never `origin` or `source`.
    fn listener(&mut self, at: u32, args: &[crate::model::Arg]) {
        let (Some(kind), Some(handler)) = (args.first(), args.get(1)) else { return };
        if const_text(self.cx, kind.value) != Some("message") {
            return;
        }
        let Some(Op::Closure { function, .. }) = self.cx.defs[handler.value as usize].map(|d| &self.cx.body.ops[d as usize]) else {
            return;
        };
        let Some(Some(body)) = self.cx.facts.flows.get(*function) else { return };
        if body.params == 0 {
            return;
        }
        let read =
            |key: &str| body.ops.iter().any(|op| matches!(op, Op::Load { base: 0, key: Key::Static(atom), .. } if self.atom(*atom) == key));
        if read("data") && !read("origin") && !read("source") {
            let message =
                "this `message` listener reads `event.data` without checking `event.origin`: any page can post to this window".to_string();
            self.report(FlowKind::UnvalidatedPostmessageOrigin, at, Val::SILENT, message, None, "the listener is added here");
        }
    }

    fn weak(&mut self, at: u32, v: Val, message: &str) {
        self.report(FlowKind::WeakCrypto, at, v, message.to_string(), None, "configured here");
    }

    /// Narrows on a branch: a guard clears what it proves on the edge where it holds.
    fn narrow(&self, on: Local, test: &Test, holds: bool, state: &mut [Val]) {
        let cx = self.cx;
        let call_op = match test {
            Test::Call(at) => Some(*at),
            Test::Truthy => def_call(cx, on),
            Test::Eq { other, .. } if !holds => {
                // `key === '__proto__'` failed: track each prototype-chain key independently.
                let (key, constant) = if const_text(cx, *other).is_some() { (on, *other) } else { (*other, on) };
                let bit = const_text(cx, constant).map_or(0, proto_key_bit);
                if bit != 0 {
                    state[key as usize].clean |= bit;
                    if proto_guarded(state[key as usize]) {
                        state[key as usize].may &= !may::KEY;
                    }
                }
                None
            }
            _ => None,
        };
        let Some(at) = call_op else { return };
        let Op::Call { this, args, .. } = &cx.body.ops[at as usize] else { return };
        let name = match &cx.body.ops[at as usize] {
            Op::Call { callee: CalleeRef::Site(site), .. } => cx.function.calls[*site as usize].name.as_str(),
            Op::Call { callee: CalleeRef::Member { key }, .. } => cx.atom(*key),
            _ => return,
        };
        let first = args.first().map(|a| a.value);
        if !holds {
            match (name, *this, first) {
                ("includes" | "has", Some(recv), Some(x)) => {
                    let bits = blocked_proto_bits(cx.program, Body::Function(cx.id), recv);
                    if bits != 0 {
                        state[x as usize].clean |= bits;
                        if proto_guarded(state[x as usize]) {
                            state[x as usize].may &= !may::KEY;
                        }
                    }
                }
                ("test", Some(re), Some(x)) => {
                    if let Some(pattern) = regex_of(cx, re) {
                        let bits = proto_regex_bits(pattern);
                        if bits != 0 {
                            state[x as usize].clean |= bits;
                            if proto_guarded(state[x as usize]) {
                                state[x as usize].may &= !may::KEY;
                            }
                        }
                    }
                }
                _ => {}
            }
            return;
        }
        let is_has_own = matches!(name, "hasOwn" | "hasOwnProperty")
            || (name == "call" && this.is_some_and(|t| is_has_own_fn(cx.program, Body::Function(cx.id), t)));
        if is_has_own {
            for a in args {
                state[a.value as usize].may &= !may::KEY;
                state[a.value as usize].clean |= clean::PROTO_SAFE;
            }
            return;
        }
        match (name, *this, first) {
            ("canParse", _, Some(x)) => state[x as usize].must |= must::WELLFORMED,
            ("startsWith", Some(x), _) => state[x as usize].clean |= clean::CONTAINED,
            ("test", Some(re), Some(x)) if regex_of(cx, re).is_some_and(anchored) => {
                state[x as usize].clean |= clean::CHECKED | clean::PROTO_SAFE;
                state[x as usize].kinds = 0;
                state[x as usize].auth = 0;
                state[x as usize].may &= !may::KEY;
            }
            ("includes" | "has", Some(_), Some(x)) => {
                state[x as usize].kinds = 0;
                state[x as usize].auth = 0;
                state[x as usize].may &= !may::KEY;
                state[x as usize].clean |= clean::PROTO_SAFE;
            }
            _ => {}
        }
    }

    /// The checks that need the whole body: a host test or a prefix test is reported only when the
    /// value it tests is the one a request or a file-system call takes.
    fn guards(&mut self) {
        if !self.reporting {
            return;
        }
        let checks = std::mem::take(&mut self.host_checks);
        for (at, subject, check) in checks {
            if self.url_args.contains(&subject) || self.url_args.iter().any(|a| self.copies(*a, subject)) {
                let message = format!(
                    "`{check}` lets other hosts through as this check's host: `evil-example.com` or `example.com.evil.net` pass it"
                );
                self.report(
                    FlowKind::IncompleteUrlHostCheck,
                    at,
                    Val::SILENT,
                    message,
                    Some("https://example.com.evil.net/"),
                    "the host is checked here",
                );
            }
        }
        // A status read after the body read still decides what the body means.
        let reads = std::mem::take(&mut self.body_reads);
        for (at, response, r, name) in reads {
            let checked = self.cx.body.ops.iter().any(|op| {
                matches!(op, Op::Load { base, key: Key::Static(atom), .. }
                    if matches!(self.atom(*atom), "ok" | "status") && (*base == response || self.copies(*base, response) || self.copies(response, *base)))
            });
            if !checked {
                let message = format!(
                    "`{name}()` reads the body of a `fetch` whose URL path takes a parameter, and nothing reads `ok` or `status`: an error page for an unknown value is read as data"
                );
                self.report(FlowKind::UncheckedFetchStatus, at, r, message, None, "the body is read here");
            }
        }
        let prefixes = std::mem::take(&mut self.prefix_checks);
        for (at, subject, dir) in prefixes {
            let measured = self
                .cx
                .body
                .ops
                .iter()
                .any(|op| matches!(op, Op::Load { base, key: Key::Static(atom), .. } if *base == dir && self.atom(*atom) == "length"));
            let feeds_fs = self.fs_args.contains(&subject) || self.fs_args.iter().any(|a| self.copies(*a, subject));
            if !measured && (feeds_fs || self.rejects(at)) {
                let message =
                    "`startsWith(dir)` with no separator after `dir`: `/srv/data-other` passes a check for `/srv/data`".to_string();
                self.report(
                    FlowKind::PrefixContainmentWithoutBoundary,
                    at,
                    Val::SILENT,
                    message,
                    Some("/srv/data-other"),
                    "the prefix is tested here",
                );
            }
        }
    }

    /// Whether `local` holds a copy of `of`.
    fn copies(&self, local: Local, of: Local) -> bool {
        let mut current = local;
        for _ in 0..8 {
            match self.cx.defs[current as usize].map(|d| &self.cx.body.ops[d as usize]) {
                Some(Op::Copy { from, .. } | Op::Assert { from, .. }) if *from == of => return true,
                Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => current = *from,
                _ => return false,
            }
        }
        false
    }

    /// Whether the result of the call at `at` decides a branch with an edge that throws or returns.
    fn rejects(&self, at: u32) -> bool {
        let body = self.cx.body;
        let Op::Call { to, .. } = body.ops[at as usize] else { return false };
        let exits = |block: u32| {
            let b = &body.blocks[block as usize];
            b.ops.len() <= 4 && matches!(b.term, Term::Throw(_) | Term::Return(_))
        };
        body.blocks.iter().any(|b| match b.term {
            Term::Branch { on, ref test, then, otherwise } => {
                let decides = (on == to && *test == Test::Truthy) || *test == Test::Call(at);
                decides && (exits(then) || exits(otherwise))
            }
            _ => false,
        })
    }
}

/// The statement words a SQL query starts with.
const STATEMENTS: &[&str] = &["select", "insert", "update", "delete", "with", "create", "alter", "drop", "truncate", "merge"];

/// `?`, `$1` or `:name`: a place a bound value goes.
fn has_placeholder(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.iter().enumerate().any(|(i, b)| {
        let next = bytes.get(i + 1).copied().unwrap_or(b' ');
        match b {
            b'?' => true,
            b'$' => next.is_ascii_digit(),
            b':' => next.is_ascii_alphabetic() && i.checked_sub(1).is_none_or(|p| bytes[p] != b':'),
            _ => false,
        }
    })
}

fn script_url(text: Option<&str>) -> bool {
    text.is_some_and(|t| t.trim_start().get(..11).is_some_and(|s| s.eq_ignore_ascii_case("javascript:")))
}

/// A literal a URL is tested against as if it named a host, without the boundary that would
/// make the test exact.
fn host_literal(method: &str, text: &str) -> bool {
    let host = |h: &str| {
        h.contains('.')
            && !h.starts_with('.')
            && h.split('.').all(|label| !label.is_empty() && label.chars().all(|c| c.is_ascii_alphanumeric() || c == '-'))
            && h.rsplit('.').next().is_some_and(|tld| tld.chars().all(|c| c.is_ascii_alphabetic()) && tld.len() >= 2)
    };
    let after_scheme = text.split_once("://").map(|(_, rest)| rest);
    match method {
        "startsWith" => after_scheme.is_some_and(host),
        "endsWith" => host(text),
        _ => after_scheme.map_or_else(|| host(text), host),
    }
}

/// A regex that tests for a host without anchoring it: `/example\.com/`.
fn host_regex(pattern: &str) -> bool {
    !pattern.starts_with('^')
        && pattern.contains("\\.")
        && pattern.chars().filter(|c| c.is_ascii_alphabetic()).count() >= 4
        && !pattern.contains(['(', '['])
}

/// Anchored at both ends with no `.` wildcard: what it accepts is fixed.
fn anchored(pattern: &str) -> bool {
    pattern.starts_with('^') && pattern.ends_with('$') && !pattern.replace("\\.", "").contains('.')
}

fn this_is_subtle(cx: &Cx, local: Local) -> bool {
    matches!(cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]), Some(Op::Load { key: Key::Static(atom), .. }) if cx.atom(*atom) == "subtle")
}

/// What a `replace(pattern, replacement)` call escapes: the characters its pattern matches that its
/// replacement does not put back.
fn escapes(cx: &Cx, pattern: Option<Local>, replacement: Option<Local>) -> u16 {
    let Some(replacement) = replacement.and_then(|r| const_text(cx, r)) else { return 0 };
    let Some(pattern) = pattern.and_then(|p| regex_of(cx, p).map(str::to_string).or_else(|| const_text(cx, p).map(regex_escape))) else {
        return 0;
    };
    let matched = |c: char| {
        let escaped = format!("\\{c}");
        let unicode = format!("\\u{:04x}", c as u32);
        pattern.contains(c) && !pattern.contains(&format!("^{c}"))
            || pattern.contains(&escaped)
            || pattern.to_ascii_lowercase().contains(&unicode)
    };
    let mut bits = 0;
    // `&` escapes to an entity, which starts with `&` itself.
    let entity = replacement.len() > 2 && replacement.starts_with('&') && replacement.ends_with(';');
    for (c, bit) in [('<', clean::LT), ('&', clean::AMP), ('"', clean::QUOT), ('\'', clean::APOS)] {
        if matched(c) && (!replacement.contains(c) || c == '&' && entity) {
            bits |= bit;
        }
    }
    let metas = ['.', '*', '+', '?', '(', ')', '[', '|'];
    if metas.iter().filter(|c| matched(**c)).count() >= 5 && replacement.contains('\\') {
        bits |= clean::REGEX;
    }
    if ['*', '?', '['].iter().all(|c| matched(*c)) && replacement.contains('\\') {
        bits |= clean::GLOB;
    }
    bits
}

/// A string pattern as the regex it matches literally.
fn regex_escape(text: &str) -> String {
    text.chars().flat_map(|c| if ".*+?^${}()|[]\\".contains(c) { vec!['\\', c] } else { vec![c] }).collect()
}

/// What a sink receiving `v` proves, if anything.
fn verdict(sink: Sink, v: Val) -> Option<(FlowKind, String, Option<&'static str>)> {
    let named = kind_name(v.kinds);
    Some(match sink {
        Sink::Shell if v.may & may::BUILT != 0 && !v.constant() || v.tainted() => (
            FlowKind::CommandInjection,
            "this command line, built from values, runs through a shell: a value holding `;` or `$(…)` runs commands of its own".to_string(),
            Some("; id"),
        ),
        Sink::Code if v.tainted() => {
            (FlowKind::EvalOrScriptUrl, format!("{named} runs as code here"), Some("alert(document.domain)"))
        }
        Sink::CodeString if v.must & must::STR != 0 && !v.tainted() => (
            FlowKind::ImpliedEval,
            "a string reaches a parameter the callee runs as code (`setTimeout(string)` or `new Function`)".to_string(),
            None,
        ),
        Sink::Html if (v.tainted() || v.params != 0 && v.may & may::MADE == 0) && v.clean & clean::LT == 0 && !v.constant() => (
            FlowKind::UnsafeHtmlSink,
            "markup built from a value its caller or the network controls is written into the page with no escaper on its way".to_string(),
            Some("<img src=x onerror=alert(1)>"),
        ),
        Sink::Sql { unescaped, bound } if v.may & may::BUILT != 0 && (unescaped || v.may & may::SQL != 0) && !(bound && v.may & may::PLACEHOLDER != 0) => (
            FlowKind::RawSql,
            "SQL built from values reaches a call that runs it as written".to_string(),
            Some("' OR 1=1 --"),
        ),
        Sink::FsPath if v.kinds & (REQUEST | URL) != 0 && v.clean & (clean::BASENAME | clean::CONTAINED) == 0 => (
            FlowKind::PathTraversalFsSink,
            format!("a file path built from {named} reaches the file system with no `basename` or containment check"),
            Some("../../etc/passwd"),
        ),
        Sink::Fetch if v.auth & REQUEST != 0 => (
            FlowKind::RequestForgery,
            "the host of this server-side request comes from the incoming request: the caller picks which server this one calls".to_string(),
            Some("http://169.254.169.254/"),
        ),
        Sink::UrlUse if v.may & may::AUTH_HOLE != 0 => (
            FlowKind::UrlAuthorityInjection,
            "a value appended right after a URL's host can change the host: it is not proved to start with `/`".to_string(),
            Some("@evil.example/"),
        ),
        Sink::Pattern if v.kinds & (REQUEST | URL | TEXT) != 0 && v.clean & (clean::REGEX | clean::CHECKED) == 0 => (
            FlowKind::UnsafeDynamicRegexp,
            format!("{named} becomes a regex pattern with no escaper: its text runs as pattern syntax"),
            Some("(a+)+$"),
        ),
        Sink::Glob if v.kinds & PATH != 0 && v.clean & clean::GLOB == 0 => (
            FlowKind::GlobPatternInjection,
            "a file name read from the disk or the command line is used as a glob pattern: its `*` and `[` match files nobody named".to_string(),
            Some("*"),
        ),
        Sink::Throws { new_url } if v.kinds & EXTERNAL != 0 && v.clean & clean::URI == 0 && !(new_url && v.must & must::WELLFORMED != 0) => (
            FlowKind::PartialFunctionOnExternalText,
            format!(
                "{named} reaches {} outside any `try`: malformed input throws here",
                if new_url { "`new URL()` with no base" } else { "a decoder that throws on malformed input" }
            ),
            Some(if new_url { "not a url" } else { "%" }),
        ),
        Sink::Markup(Html::Script) if (v.may & may::JSON != 0 || v.tainted()) && v.clean & clean::LT == 0 => (
            FlowKind::UnescapedTemplateContext,
            "a value inside `<script>` with `<` left in it: a `</script>` in the value ends the script and the rest runs as HTML".to_string(),
            Some("</script><img src=x onerror=alert(1)>"),
        ),
        Sink::Markup(Html::Quoted { quote, .. })
            if v.may & may::JSON != 0 && v.clean & quote_bit(quote) == 0 || v.tainted() && v.clean & quote_bit(quote) == 0 =>
        {
            (
                FlowKind::UnescapedTemplateContext,
                "a value inside a quoted attribute with its quote character left in it ends the attribute early".to_string(),
                Some("\" onmouseover=\"alert(1)"),
            )
        }
        Sink::Markup(Html::Unquoted { .. }) if v.may & may::JSON != 0 || v.tainted() => (
            FlowKind::UnescapedTemplateContext,
            "a value in an attribute with no quotes, where `JSON.stringify` is no escaper: its `\\\"` does not end an attribute, and a space starts a new one".to_string(),
            Some("x onmouseover=alert(1)"),
        ),
        _ => return None,
    })
}

fn quote_bit(quote: u8) -> u16 {
    if quote == b'"' { clean::QUOT } else { clean::APOS }
}

fn kind_name(kinds: u8) -> &'static str {
    match kinds {
        k if k & REQUEST != 0 => "text from the incoming request",
        k if k & URL != 0 => "text from the page's URL",
        k if k & PATH != 0 => "a path from the command line or the disk",
        k if k & STORAGE != 0 => "text from storage or a cookie",
        k if k & TEXT != 0 => "text read from a file or a response",
        _ => "a value",
    }
}

fn source_note(v: Val) -> &'static str {
    match v.kinds {
        k if k & REQUEST != 0 => "the request comes in here",
        k if k & URL != 0 => "the URL is read here",
        k if k & PATH != 0 => "the path is read here",
        k if k & SECRET != 0 => "the secret is computed here",
        k if k & EXTERNAL != 0 => "the text is read here",
        _ if v.may & may::RANDOM != 0 => "`Math.random()` is called here",
        _ if v.may & (may::FETCHING | may::RESPONSE) != 0 => "fetched here",
        _ if v.may & may::JSON != 0 => "stringified here",
        _ if v.may & may::AUTH_HOLE != 0 => "the URL is built here",
        _ => "the value comes from here",
    }
}

fn sink_note(sink: Sink) -> &'static str {
    match sink {
        Sink::Shell => "run through a shell here",
        Sink::Code | Sink::CodeString => "run as code here",
        Sink::Html => "written into the page here",
        Sink::Sql { .. } => "run as SQL here",
        Sink::FsPath => "opened here",
        Sink::Fetch => "requested here",
        Sink::UrlUse => "used as a URL here",
        Sink::Pattern | Sink::Glob => "compiled as a pattern here",
        Sink::Backtracks { .. } => "matched against the regex here",
        Sink::Key { .. } => "the key is written here",
        Sink::PathKey { .. } => "the traversed path is written here",
        Sink::Throws { .. } => "parsed here",
        Sink::Markup(_) => "placed in the markup here",
    }
}

fn proto_key_bit(text: &str) -> u16 {
    match text {
        "__proto__" => clean::NO_PROTO,
        "constructor" => clean::NO_CTOR,
        "prototype" => clean::NO_PROTOTYPE,
        _ => 0,
    }
}

fn proto_guarded(v: Val) -> bool {
    v.clean & clean::PROTO_SAFE == clean::PROTO_SAFE
}

fn proto_regex_bits(pattern: &str) -> u16 {
    let mut bits = 0u16;
    if pattern.contains("__proto__") {
        bits |= clean::NO_PROTO;
    }
    if pattern.contains("constructor") {
        bits |= clean::NO_CTOR;
    }
    if pattern.contains("prototype") {
        bits |= clean::NO_PROTOTYPE;
    }
    bits
}

fn iter_elem(r: Val) -> Val {
    if r.may & may::KEYS != 0 {
        let entry = if r.may & may::ENTRY != 0 { may::ENTRY } else { may::KEY };
        Val { may: (r.may & may::PASS) | entry, ..r.carried() }
    } else {
        r.carried()
    }
}

fn is_null_const(cx: &Cx, mut local: Local) -> bool {
    for _ in 0..8 {
        match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Const { value: Const::Null, .. }) => return true,
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            _ => return false,
        }
    }
    false
}

fn def_call(cx: &Cx, mut local: Local) -> Option<u32> {
    for _ in 0..8 {
        match cx.defs[local as usize].map(|d| (d, &cx.body.ops[d as usize])) {
            Some((d, Op::Call { .. })) => return Some(d),
            Some((_, Op::Copy { from, .. } | Op::Assert { from, .. })) => local = *from,
            _ => return None,
        }
    }
    None
}

fn closure_of(cx: &Cx, mut local: Local) -> Option<FunctionId> {
    for _ in 0..8 {
        match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Closure { function, .. }) => return Some(cx.program.functions_of(cx.file).start + function),
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            Some(Op::LoadOuter { .. }) => {
                return match origin(cx.program, Body::Function(cx.id), local) {
                    Some(Origin::Closure(id)) => Some(id),
                    _ => None,
                };
            }
            _ => return None,
        }
    }
    None
}

fn unique_def(body: &FlowBody, local: Local) -> Option<&Op> {
    let mut defs = body.ops.iter().filter(|op| op.defines() == Some(local));
    let def = defs.next()?;
    defs.next().is_none().then_some(def)
}

fn copies_in(body: &FlowBody, mut local: Local, of: Local) -> bool {
    for _ in 0..8 {
        match unique_def(body, local) {
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) if *from == of => return true,
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            _ => return false,
        }
    }
    false
}

fn const_text_in<'a>(body: &FlowBody, atoms: &'a [String], mut local: Local) -> Option<&'a str> {
    for _ in 0..8 {
        match unique_def(body, local) {
            Some(Op::Const { value: Const::String(atom), .. }) => return atoms.get(*atom as usize).map(String::as_str),
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            _ => return None,
        }
    }
    None
}

fn resolve_outer_binding(program: &Program, file: usize, slot: &Slot) -> Option<(Body, Local)> {
    match Place::binding(program, file, slot, None)? {
        Place(Root::Closure(id, _), Selector::Captured(cell)) => Some((Body::Function(id), cell)),
        Place(Root::Module(target), Selector::Field(name)) => {
            let owner = Body::Module(target);
            let module = &program.files[target];
            let init = owner.flow(program)?;
            let mut writes = init.ops.iter().filter_map(|op| match op {
                Op::StoreOuter { slot: Slot::Module(atom), from } if module.atoms[*atom as usize] == *name => Some(*from),
                _ => None,
            });
            let first = writes.next()?;
            writes.next().is_none().then_some((owner, first))
        }
        _ => None,
    }
}

fn is_has_own_fn(program: &Program, mut owner: Body, mut local: Local) -> bool {
    let mut seen = BTreeSet::new();
    while seen.insert((owner, local)) {
        let Some(body) = owner.flow(program) else { return false };
        let file = owner.file(program);
        let facts = &program.files[file];
        let Some(op) = unique_def(body, local) else { return false };
        match op {
            Op::Copy { from, .. } | Op::Assert { from, .. } => local = *from,
            Op::Load { key: Key::Static(atom), .. } => {
                return matches!(facts.atoms[*atom as usize].as_str(), "hasOwn" | "hasOwnProperty");
            }
            Op::LoadOuter { slot, .. } => {
                let Some((next_owner, next_local)) = resolve_outer_binding(program, file, slot) else { return false };
                owner = next_owner;
                local = next_local;
            }
            _ => return false,
        }
    }
    false
}

/// Which of `__proto__`, `constructor`, `prototype` a constant Set or Array holds.
fn blocked_proto_bits(program: &Program, mut owner: Body, mut local: Local) -> u16 {
    let mut seen = BTreeSet::new();
    while seen.insert((owner, local)) {
        let Some(body) = owner.flow(program) else { return 0 };
        let file = owner.file(program);
        let facts = &program.files[file];
        let Some(op) = unique_def(body, local) else { return 0 };
        match op {
            Op::Copy { from, .. } | Op::Assert { from, .. } => local = *from,
            Op::LoadOuter { slot, .. } => {
                let Some((next_owner, next_local)) = resolve_outer_binding(program, file, slot) else { return 0 };
                owner = next_owner;
                local = next_local;
            }
            Op::Call { callee, args, .. } => {
                let is_set_or_freeze = match callee {
                    CalleeRef::Global(atom) => facts.atoms[*atom as usize] == "Set",
                    CalleeRef::Member { key } => facts.atoms[*key as usize] == "freeze",
                    CalleeRef::Site(site) => {
                        if let Body::Function(id) = owner {
                            matches!(program.function(id).calls[*site as usize].name.as_str(), "Set" | "freeze")
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
                if is_set_or_freeze && let Some(arg) = args.first().filter(|a| !a.spread) {
                    local = arg.value;
                } else {
                    return 0;
                }
            }
            Op::Alloc { kind: AllocKind::Array, .. } => {
                let mut bits = 0u16;
                for op in &body.ops {
                    if let Op::Store { base, from, .. } = op
                        && (*base == local || copies_in(body, *base, local))
                        && let Some(text) = const_text_in(body, &facts.atoms, *from)
                    {
                        bits |= proto_key_bit(text);
                    }
                }
                return bits;
            }
            _ => return 0,
        }
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_escaper_is_read_from_its_replace_calls() {
        let program = crate::flow::interp::tests::program(
            "export function esc(s: string) {\n  return s.replace(/</g, '\\\\u003c').replace(/&/g, '&amp;')\n}\n",
        );
        assert!(analyze(&program).is_empty());
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some("esc")).unwrap();
        let cx = Cx::new(&program, &program.summaries, id).unwrap();
        let roots = Roots::find(&program);
        let table = vec![Summary::default(); program.calls.functions.len()];
        let (summary, _) = walk(&program, &table, &roots, &Backtracking::new(&program), cx.id).unwrap();
        let ret = summary.ret.unwrap();
        assert_eq!(ret.params, 1);
        assert_eq!(ret.clean & (clean::LT | clean::AMP), clean::LT | clean::AMP);
    }

    #[test]
    fn host_literals_without_their_boundary() {
        assert!(host_literal("startsWith", "https://example.com"));
        assert!(!host_literal("startsWith", "https://example.com/"));
        assert!(host_literal("endsWith", "example.com"));
        assert!(!host_literal("endsWith", ".example.com"));
        assert!(host_literal("includes", "example.com"));
        assert!(!host_literal("includes", ".json"));
        assert!(!host_literal("includes", "a b"));
    }
}
