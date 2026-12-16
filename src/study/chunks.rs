//! Exhaustive UTF-8 chunk-boundary partition analysis.

#[path = "utf8.rs"]
pub mod utf8;

use crate::finding::{MODULE_ANCHOR, Span};
use crate::flow::interp::{Cx, Target, resolve};
use crate::model::{
    BinOp, CalleeRef, Const, FileId, FileKind, FunctionId, Key, Local, Op, Program, Resolution, Slot, Term, normalize_utf8_label,
};
use crate::program::places::{Body, Place, Root, Selector, Site};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};
use utf8::{JSON_LINE_FIXTURE, PartitionAnalysis, TEXT_STREAM_FIXTURE, analyze_fixture};

const MAX_HELPER_FRAMES: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum DecodeKind {
    BufferToString,
    FreshTextDecoder,
    StatelessTextDecoder,
    StringDecoder,
}

struct ChunkReaderSite {
    path: String,
    line: u32,
    column: u32,
    function_name: String,
    decode_snippet: String,
    decode_kind: DecodeKind,
    has_line_split: bool,
    expects_json: bool,
    source_digest: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Api {
    Text,
    String,
    Buffer,
    Stream,
    Json,
    Namespace,
}

fn builtin(module: &str, name: &str) -> Option<Api> {
    match (module, name) {
        ("" | "util", "TextDecoder") => Some(Api::Text),
        ("string_decoder", "StringDecoder") => Some(Api::String),
        ("" | "buffer", "Buffer") => Some(Api::Buffer),
        ("" | "stream" | "stream/web", "Writable" | "Duplex" | "Transform" | "WritableStream" | "TransformStream") => Some(Api::Stream),
        ("", "JSON") => Some(Api::Json),
        ("", "globalThis") | ("util" | "string_decoder" | "buffer" | "stream" | "stream/web", "*" | "default") => Some(Api::Namespace),
        _ => None,
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Fact<'p> {
    #[default]
    Unknown,
    Undefined,
    Literal(&'p str),
    Flag(bool),
    Builtin(Api, &'p str),
    Closure(FunctionId),
    Object(Body, Local),
    Decoder(Api, Instance),
    Buffer,
    BufferPrototype,
    BufferToString,
    Bytes {
        boundary: Span,
        buffer: bool,
    },
    Text(usize),
}

impl Fact<'_> {
    fn utf8(self) -> bool {
        matches!(self, Self::Literal(label) if normalize_utf8_label(label).is_some())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Mode {
    Flush,
    Discard,
    Carry,
    Finalized,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Instance {
    allocation: Site,
    caller: Option<Site>,
}

impl Instance {
    fn fresh(self, program: &Program, at: Site, boundary: Span) -> bool {
        let origin = self.caller.unwrap_or(self.allocation);
        origin.body == at.body && boundary.contains(origin.body.flow(program).unwrap().spans[origin.op as usize])
    }
}

struct Decode {
    site: Site,
    boundary: Span,
    kind: DecodeKind,
    mode: Mode,
    observed: bool,
    lines: bool,
    json: bool,
}

struct Trace<'p> {
    program: &'p Program,
    stack: Vec<Body>,
    bindings: BTreeMap<Place, Fact<'p>>,
    fields: BTreeMap<(Body, Local, &'p str), Fact<'p>>,
    pending: BTreeMap<Instance, Vec<usize>>,
    replaced: BTreeSet<Instance>,
    decodes: Vec<Decode>,
}

impl<'p> Trace<'p> {
    fn outer(&self, file: FileId, slot: &Slot) -> Fact<'p> {
        let facts = &self.program.files[file];
        let api = match *slot {
            Slot::Global(name) => Some(("", &facts.atoms[name as usize])),
            Slot::Import { import, name } if self.program.resolutions[file][import] == Resolution::Builtin => {
                Some((facts.imports[import].specifier.trim_start_matches("node:"), &facts.atoms[name as usize]))
            }
            _ => None,
        };
        if let Some((module, name)) = api {
            return builtin(module, name).map_or(Fact::Unknown, |api| Fact::Builtin(api, module));
        }
        Place::binding(self.program, file, slot, None).and_then(|place| self.bindings.get(&place).copied()).unwrap_or_default()
    }

    fn field(&self, base: Fact<'p>, key: &str) -> Fact<'p> {
        match (base, key) {
            (Fact::Builtin(Api::Namespace, module), _) => builtin(module, key).map_or(Fact::Unknown, |api| Fact::Builtin(api, module)),
            (Fact::Builtin(Api::Buffer, _), "prototype") => Fact::BufferPrototype,
            (Fact::BufferPrototype, "toString") => Fact::BufferToString,
            (Fact::Object(owner, local), _) => self.fields.get(&(owner, local, key)).copied().unwrap_or_default(),
            (Fact::Bytes { .. }, "value" | "data" | "buffer") => base,
            _ => Fact::Unknown,
        }
    }

    fn option(&self, options: Fact, key: &str) -> Option<bool> {
        match options {
            Fact::Undefined => Some(false),
            Fact::Object(owner, object) => match self.fields.get(&(owner, object, key)) {
                Some(Fact::Flag(value)) => Some(*value),
                None | Some(Fact::Undefined) => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    fn observe(&mut self, value: Fact) {
        if let Fact::Text(index) = value {
            self.decodes[index].observed = true;
        }
    }

    fn callback(&mut self, callback: Fact<'p>, param: usize, buffer: bool) {
        if let Fact::Closure(id) = callback {
            let mut args = vec![Fact::Unknown; param + 1];
            args[param] = Fact::Bytes { boundary: self.program.function(id).span, buffer };
            self.visit(Body::Function(id), &args, None);
        }
    }

    fn visit(&mut self, owner: Body, inputs: &[Fact<'p>], caller: Option<Site>) -> Fact<'p> {
        let Some(body) = owner.flow(self.program) else { return Fact::Unknown };
        let file = owner.file(self.program);
        let facts = &self.program.files[file];
        if body.opaque || facts.kind != FileKind::Source || self.stack.len() >= MAX_HELPER_FRAMES || self.stack.contains(&owner) {
            return Fact::Unknown;
        }
        self.stack.push(owner);
        let cx = match owner {
            Body::Module(_) => None,
            Body::Function(id) => Cx::new(self.program, &self.program.summaries, id),
        };
        let mut locals = vec![Fact::Unknown; body.locals.len()];
        for (slot, &arg) in locals.iter_mut().take(body.params.into()).zip(inputs) {
            *slot = arg;
        }
        locals[body.this() as usize] = Fact::Object(owner, body.this());
        let mut result = Fact::Unknown;
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                let site = Site::new(owner, at);
                let value = |local: Local| locals[local as usize];
                let next = match *op {
                    Op::Const { value: Const::Undefined, .. } => Fact::Undefined,
                    Op::Const { value: Const::String(key), .. } => Fact::Literal(&facts.atoms[key as usize]),
                    Op::Const { value: Const::Bool(flag), .. } => Fact::Flag(flag),
                    Op::Alloc { to, .. } => Fact::Object(owner, to),
                    Op::Closure { function, .. } => Fact::Closure(self.program.functions_of(file).start + function),
                    Op::LoadOuter { ref slot, .. } => self.outer(file, slot),
                    Op::StoreOuter { ref slot, from } => {
                        if let Some(place) = Place::binding(self.program, file, slot, None) {
                            self.bindings.insert(place, value(from));
                        }
                        continue;
                    }
                    Op::Store { base, key: Key::Static(key), from } => {
                        let key = facts.atoms[key as usize].as_str();
                        match value(base) {
                            Fact::Object(owner, object) => {
                                self.fields.insert((owner, object, key), value(from));
                            }
                            Fact::Decoder(_, instance) if matches!(key, "decode" | "write" | "end") => {
                                self.replaced.insert(instance);
                            }
                            _ => {}
                        }
                        continue;
                    }
                    Op::Load { base, key: Key::Static(key), .. } => self.field(value(base), &facts.atoms[key as usize]),
                    Op::Copy { from, .. } | Op::Assert { from, .. } | Op::Await { of: from, .. } => value(from),
                    Op::Iterate { of, keys: false, .. } => match value(of) {
                        text @ Fact::Text(_) => text,
                        _ => Fact::Bytes { boundary: body.spans[at as usize], buffer: false },
                    },
                    Op::Binary { op: BinOp::Add, .. } | Op::Concat { .. } => {
                        let mut text = Fact::Unknown;
                        for input in op.uses().into_iter().map(value) {
                            if matches!(input, Fact::Text(_)) {
                                self.observe(input);
                                text = input;
                            }
                        }
                        text
                    }
                    Op::Yield { of: Some(local), .. } => {
                        self.observe(value(local));
                        Fact::Unknown
                    }
                    Op::Call { .. } => self.call(cx.as_ref(), site, caller, &mut locals),
                    _ => Fact::Unknown,
                };
                if let Some(to) = op.defines() {
                    // A conditional's temporary can receive the decoded string from either arm.
                    if body.locals[to as usize].name.is_none()
                        && matches!(locals[to as usize], Fact::Text(_))
                        && !matches!(next, Fact::Text(_))
                    {
                        continue;
                    }
                    locals[to as usize] = next;
                    if body.locals[to as usize].captured
                        && let Body::Function(id) = owner
                    {
                        self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(to)), next);
                    }
                }
            }
            if let Term::Return(Some(local)) = body.blocks[block as usize].term {
                result = locals[local as usize];
                if caller.is_none() && !inputs.is_empty() {
                    self.observe(result);
                }
            }
        }
        self.stack.pop();
        result
    }

    fn call(&mut self, cx: Option<&Cx<'p>>, site: Site, caller: Option<Site>, locals: &mut [Fact<'p>]) -> Fact<'p> {
        let body = site.body.flow(self.program).unwrap();
        let file = site.body.file(self.program);
        let facts = &self.program.files[file];
        let at = site.op as usize;
        let Op::Call { callee, this, args, new, .. } = &body.ops[at] else { unreachable!() };
        let receiver = this.map(|r| locals[r as usize]).unwrap_or_default();
        let arg = |i: usize| args.get(i).map_or(Fact::Undefined, |a| locals[a.value as usize]);
        let first = arg(0);
        let callee_value = match *callee {
            CalleeRef::Global(key) => self.outer(file, &Slot::Global(key)),
            CalleeRef::Value(local) => locals[local as usize],
            _ => Fact::Unknown,
        };
        let name = match *callee {
            CalleeRef::Site(index) => cx.map(|cx| cx.function.calls[index as usize].name.as_str()),
            CalleeRef::Member { key } => Some(facts.atoms[key as usize].as_str()),
            _ => None,
        };
        if *new {
            return match callee_value {
                Fact::Builtin(api @ (Api::Text | Api::String), _)
                    if (first == Fact::Undefined || first.utf8()) && self.option(arg(1), "fatal") == Some(false) =>
                {
                    Fact::Decoder(api, Instance { allocation: site, caller })
                }
                Fact::Builtin(Api::Stream, module) => {
                    for key in ["write", "_write", "transform", "_transform"] {
                        self.callback(self.field(first, key), 0, module == "stream");
                    }
                    Fact::Unknown
                }
                _ => Fact::Unknown,
            };
        }

        if args.iter().any(|a| matches!(locals[a.value as usize], Fact::Bytes { .. } | Fact::Decoder(..) | Fact::Text(_)))
            && !args.iter().any(|a| a.spread)
        {
            let target = match cx.map(|cx| resolve(cx, site.op)) {
                Some(Target::Function { id, .. }) if id < self.program.calls.functions.len() => Some(id),
                _ => match callee_value {
                    Fact::Closure(id) => Some(id),
                    _ => None,
                },
            };
            if let Some(id) = target {
                let inputs: Vec<_> = args.iter().map(|a| locals[a.value as usize]).collect();
                return self.visit(Body::Function(id), &inputs, caller.or(Some(site)));
            }
        }

        let anchor = caller.unwrap_or(site);
        let Some(method) = name.filter(|_| this.is_some()) else {
            for a in args {
                self.observe(locals[a.value as usize]);
            }
            return Fact::Unknown;
        };
        match (receiver, method) {
            (Fact::Decoder(Api::Text, decoder), "decode") => {
                let Some(stream) = self.option(arg(1), "stream") else { return Fact::Unknown };
                return self.decoder_call(anchor, decoder, Api::Text, first, stream);
            }
            (Fact::Decoder(Api::String, decoder), "write" | "end") => {
                return self.decoder_call(anchor, decoder, Api::String, first, method == "write");
            }
            (Fact::Bytes { boundary, buffer }, "toString") if first.utf8() || (buffer && args.is_empty()) => {
                return self.decode(anchor, boundary, DecodeKind::BufferToString, Mode::Flush);
            }
            (Fact::BufferToString, "call") if args.len() == 1 || arg(1).utf8() => {
                if let Fact::Bytes { boundary, .. } = first {
                    return self.decode(anchor, boundary, DecodeKind::BufferToString, Mode::Flush);
                }
            }
            (Fact::Builtin(Api::Buffer, _), "from") => {
                if let Fact::Bytes { boundary, .. } = first {
                    return Fact::Bytes { boundary, buffer: true };
                }
            }
            (Fact::Builtin(Api::Buffer, _), "alloc" | "allocUnsafe") => return Fact::Buffer,
            (Fact::Bytes { .. }, "slice" | "subarray") => return receiver,
            (Fact::Builtin(Api::Json, _), "parse") => {
                if let Fact::Text(index) = first {
                    self.observe(first);
                    self.decodes[index].json = true;
                }
            }
            (Fact::Text(index), "split" | "indexOf") => {
                if matches!(first, Fact::Literal(s) if s.contains(['\n', '\r'])) {
                    self.observe(receiver);
                    self.decodes[index].lines = true;
                }
                return receiver;
            }
            (Fact::Text(_), "trim" | "trimEnd" | "replace" | "pop" | "shift") => return receiver,
            (_, "on" | "once" | "addListener" | "addEventListener") if first == Fact::Literal("data") => {
                self.callback(arg(1), 0, method != "addEventListener");
            }
            (Fact::Bytes { .. }, "then") => self.callback(first, 0, false),
            (_, "read" | "readSync") => {
                let loop_span = body
                    .blocks
                    .iter()
                    .filter(|b| matches!(b.term, Term::Goto(to) if body.order.contains(&(to, true))))
                    .map(|b| b.span)
                    .filter(|s| s.contains(body.spans[at]))
                    .min_by_key(|s| s.end - s.start);
                let has_persistent_state = body.ops.iter().any(|op| matches!(op, Op::Store { .. } | Op::StoreOuter { .. }));
                if loop_span.is_none() && !has_persistent_state {
                    return Fact::Unknown;
                }
                let boundary = loop_span.or_else(|| cx.map(|c| c.function.span)).unwrap_or(body.spans[at]);
                let buffer = usize::from(matches!(arg(1), Fact::Buffer));
                if let Some(last) = args.last() {
                    self.callback(locals[last.value as usize], 2, true);
                }
                if let Some(a) = args.get(buffer)
                    && (args.len() >= 2 || first == Fact::Buffer)
                {
                    locals[a.value as usize] = Fact::Bytes { boundary, buffer: matches!(locals[a.value as usize], Fact::Buffer) };
                }
                return Fact::Bytes { boundary, buffer: false };
            }
            _ => {
                for a in args {
                    self.observe(locals[a.value as usize]);
                }
            }
        }
        Fact::Unknown
    }

    fn decoder_call(&mut self, site: Site, decoder: Instance, api: Api, first: Fact, stream: bool) -> Fact<'p> {
        if self.replaced.contains(&decoder) {
            return Fact::Unknown;
        }
        if !stream {
            self.flush(decoder, site);
        }
        let Fact::Bytes { boundary, .. } = first else { return Fact::Unknown };
        let fresh = decoder.fresh(self.program, site, boundary);
        let kind = match api {
            Api::String => DecodeKind::StringDecoder,
            _ if fresh => DecodeKind::FreshTextDecoder,
            _ => DecodeKind::StatelessTextDecoder,
        };
        let mode = if stream {
            self.pending.entry(decoder).or_default().push(self.decodes.len());
            if fresh { Mode::Discard } else { Mode::Carry }
        } else {
            Mode::Flush
        };
        self.decode(site, boundary, kind, mode)
    }

    fn decode(&mut self, site: Site, boundary: Span, kind: DecodeKind, mode: Mode) -> Fact<'p> {
        let index = self.decodes.len();
        self.decodes.push(Decode { site, boundary, kind, mode, observed: false, lines: false, json: false });
        Fact::Text(index)
    }

    fn flush(&mut self, decoder: Instance, site: Site) {
        let Some(pending) = self.pending.remove(&decoder) else { return };
        let span = site.body.flow(self.program).unwrap().spans[site.op as usize];
        for index in pending {
            let d = &mut self.decodes[index];
            if d.site.body == site.body {
                d.mode = if d.boundary.contains(span) { Mode::Flush } else { Mode::Finalized };
            }
        }
    }
}

fn extract_program(program: &Program) -> Vec<(ChunkReaderSite, Mode)> {
    let mut trace = Trace {
        program,
        stack: Vec::new(),
        bindings: BTreeMap::new(),
        fields: BTreeMap::new(),
        pending: BTreeMap::new(),
        replaced: BTreeSet::new(),
        decodes: Vec::new(),
    };
    // Module bindings must be available even when a helper's file sorts after its caller.
    for file in 0..program.files.len() {
        trace.visit(Body::Module(file), &[], None);
    }
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        for id in program.functions_of(file) {
            let f = program.function(id);
            let owner = Body::Function(id);
            let Some(flow) = owner.flow(program) else { continue };
            let stream_method = matches!(f.name.as_deref(), Some("write" | "_write" | "transform" | "_transform"))
                && facts.types.iter().any(|ty| {
                    Some(&ty.name) == f.class.as_ref()
                        && ty.extends.iter().any(|base| {
                            let name = base.import.as_ref().map_or(base.name.as_str(), |(_, name)| name.as_str());
                            builtin("stream", name) == Some(Api::Stream)
                        })
                });
            if stream_method {
                trace.callback(Fact::Closure(id), 0, true);
            } else if flow.ops.iter().any(|op| matches!(op, Op::Iterate { keys: false, .. } | Op::Call { new: true, .. }))
                || f.calls
                    .iter()
                    .any(|call| matches!(call.name.as_str(), "on" | "once" | "addListener" | "addEventListener" | "read" | "readSync"))
            {
                trace.visit(owner, &[], None);
            }
        }
    }

    let mut sites = BTreeMap::new();
    let mut digests = BTreeMap::new();
    for d in trace.decodes {
        if !d.observed || matches!(d.mode, Mode::Carry | Mode::Finalized) {
            continue;
        }
        let file = d.site.body.file(program);
        let path = &program.files[file].path;
        let Some(text) = program.snapshot.text(path) else { continue };
        let span = d.site.body.flow(program).unwrap().spans[d.site.op as usize];
        let function = match d.site.body {
            Body::Function(id) => program.function(id).anchor.as_str(),
            Body::Module(_) => MODULE_ANCHOR,
        };
        let digest = digests.entry(file).or_insert_with(|| format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes())));
        let site = ChunkReaderSite {
            path: path.to_string(),
            line: span.line,
            column: span.column,
            function_name: function.to_string(),
            decode_snippet: compact_snippet(&text[span.start as usize..span.end as usize]),
            decode_kind: d.kind,
            has_line_split: d.lines,
            expects_json: d.json,
            source_digest: digest.clone(),
        };
        sites.insert((file, span.start), (site, d.mode));
    }
    sites.into_values().collect()
}

// A fresh streaming decoder drops its unfinished prefix when the chunk's scope ends.
fn analyze(fixture: &str, json: bool, mode: Mode) -> PartitionAnalysis {
    let mut analysis = analyze_fixture(fixture, json);
    if mode == Mode::Discard {
        let bytes = fixture.as_bytes();
        let decode = |mask: u64| {
            let mut start = 0;
            let mut out = String::new();
            for end in 1..=bytes.len() {
                if end == bytes.len() || mask & (1 << (end - 1)) != 0 {
                    utf8::Utf8StreamDecoder::new().push(&bytes[start..end], &mut out);
                    start = end;
                }
            }
            out
        };
        // On valid UTF-8 the same cuts corrupt the same scalars, but produce fewer replacements.
        let outputs: BTreeSet<_> = (0..analysis.total).map(decode).collect();
        analysis.distinct_outputs = outputs.len();
        for cut in 1..bytes.len() {
            analysis.single_cuts.get_mut(&cut.to_string()).unwrap().decoded = decode(1 << (cut - 1));
        }
    }
    analysis
}

pub fn run(head: &Program, _base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = BTreeMap::new();
    let mut cases = Vec::new();
    for (site, mode) in extract_program(head) {
        let fixture = if site.expects_json { JSON_LINE_FIXTURE } else { TEXT_STREAM_FIXTURE };
        let (analysis, interactive) = cache.entry((mode, fixture)).or_insert_with(|| {
            let analysis = analyze(fixture, site.expects_json, mode);
            let interactive = build_interactive(&site, &analysis, analysis.bad_cuts[0]);
            (analysis, interactive)
        });
        cases.push(build_case(&site, analysis, interactive.clone(), mode));
    }
    cases
}

fn build_case(site: &ChunkReaderSite, analysis: &PartitionAnalysis, interactive: Value, mode: Mode) -> StudyCase {
    let bad_cuts_str = format_cuts(&analysis.bad_cuts);
    let default_cut = analysis.bad_cuts[0];
    let default_cut_key = default_cut.to_string();
    let split_witness = analysis.single_cuts.get(&default_cut_key);

    let headline = if site.expects_json {
        format!(
            "Your JSON parsed cleanly {} times and silently changed the string in {} of them",
            analysis.parsed_valid_json, analysis.changed
        )
    } else {
        format!(
            "{} of {} chunk splits of \"{}\" silently replace characters with U+FFFD",
            analysis.changed, analysis.total, TEXT_STREAM_FIXTURE
        )
    };

    let summary_metrics = if site.expects_json {
        vec![
            ("Partitions".to_string(), analysis.total.to_string()),
            ("Parsed valid JSON".to_string(), analysis.parsed_valid_json.to_string()),
            ("Identical".to_string(), analysis.identical.to_string()),
            ("Silently changed".to_string(), analysis.changed.to_string()),
        ]
    } else {
        vec![
            ("Partitions".to_string(), analysis.total.to_string()),
            ("Identical".to_string(), analysis.identical.to_string()),
            ("Silently changed".to_string(), analysis.changed.to_string()),
            ("Corrupting single cuts".to_string(), bad_cuts_str.clone()),
        ]
    };

    let mut assumptions = vec![
        "Valid UTF-8 bytes delivered across arbitrary chunk boundaries (1..N bytes per chunk).".to_string(),
        if mode == Mode::Discard {
            "Each chunk gets a fresh streaming decoder, discarding any incomplete trailing multibyte bytes.".to_string()
        } else {
            "Each chunk decode flushes incomplete trailing multibyte bytes as U+FFFD without preserving carry state.".to_string()
        },
    ];
    if site.expects_json {
        assumptions.push("Line splitting and JSON.parse observe the string produced by per-chunk decoding.".to_string());
    }

    let one_read_display = format_visible(&analysis.single_read);
    let split_display = split_witness.map(|s| format_visible(&s.decoded)).unwrap_or_else(|| one_read_display.clone());

    let mut observations = vec![
        format!("Single-cut boundaries that corrupt the output alone: after bytes {bad_cuts_str}."),
        format!("One read yields {one_read_display}; splitting after byte {default_cut} yields {split_display}."),
    ];
    if site.expects_json {
        observations.push(format!(
            "All {} partitions still parse as valid JSON because replacement characters stay inside the string literal.",
            analysis.parsed_valid_json
        ));
    }
    observations.push(format!(
        "A persistent streaming UTF-8 decoder carries at most {} pending bytes across cuts and preserves all {} of {} partitions.",
        analysis.max_pending_bytes, analysis.persistent_preserved, analysis.total
    ));

    let alternatives = build_alternatives(site, analysis, default_cut, &one_read_display, &split_display);

    let scope = if site.expects_json {
        "chunked UTF-8 decode · line-buffered JSON reader · 9-byte fixture"
    } else if site.has_line_split {
        "chunked UTF-8 decode · line-buffered text reader · 6-byte fixture"
    } else {
        "chunked UTF-8 decode · byte stream writer · 6-byte fixture"
    };

    let input = if site.expects_json {
        format!("{} ({} bytes)", format_visible(JSON_LINE_FIXTURE), analysis.bytes.len())
    } else {
        format!("{} ({} bytes)", format_visible(TEXT_STREAM_FIXTURE), analysis.bytes.len())
    };

    StudyCase {
        study: "chunks".to_string(),
        id: format!("chunks:{}:{:05}:{:04}", site.path, site.line, site.column),
        title: format!("Per-chunk UTF-8 decode in {} ({}:{})", site.function_name, site.path, site.line),
        headline,
        status: if analysis.changed > 0 { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope },
        scope: scope.to_string(),
        assumptions,
        source_digests: vec![(site.path.clone(), site.source_digest.clone())],
        sites: vec![StudySite {
            path: site.path.clone(),
            line: site.line,
            column: site.column,
            label: decode_kind_label(site.decode_kind).to_string(),
            excerpt: site.decode_snippet.clone(),
        }],
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "exhaustive over all {} partitions of the {}-byte fixture ({} distinct outputs)",
            analysis.total,
            analysis.bytes.len(),
            analysis.distinct_outputs
        ),
        unknown_reason: None,
    }
}

fn build_alternatives(
    site: &ChunkReaderSite,
    analysis: &PartitionAnalysis,
    default_cut: usize,
    one_read_display: &str,
    split_display: &str,
) -> Vec<StudyAlternative> {
    let mut one_read_outcome = vec![format!("Decoded: {one_read_display}")];
    if site.expects_json {
        one_read_outcome.push("JSON.parse succeeds with original string".to_string());
    }

    let mut split_outcome = vec![format!("Decoded: {split_display}")];
    if site.expects_json {
        split_outcome.push("JSON.parse succeeds with silently altered string value".to_string());
    } else {
        split_outcome.push("Multibyte scalar replaced with U+FFFD characters".to_string());
    }

    vec![
        StudyAlternative {
            id: "one-read".to_string(),
            label: "One read".to_string(),
            summary: "All bytes arrive in a single chunk with no split boundaries.".to_string(),
            outcome: one_read_outcome,
            code: Some(site.decode_snippet.clone()),
            highlight: Some("0 cuts".to_string()),
            breaks: false,
        },
        StudyAlternative {
            id: format!("split-after-{default_cut}"),
            label: format!("Split after byte {default_cut}"),
            summary: format!("A chunk boundary splits a multibyte UTF-8 scalar after byte {default_cut}."),
            outcome: split_outcome,
            code: Some(site.decode_snippet.clone()),
            highlight: Some(format!("after byte {default_cut}")),
            breaks: true,
        },
        StudyAlternative {
            id: "persistent-decoder".to_string(),
            label: "Persistent StringDecoder / TextDecoder({ stream: true })".to_string(),
            summary: format!(
                "Carries up to {} incomplete UTF-8 bytes across chunk boundaries and flushes once at EOF.",
                analysis.max_pending_bytes
            ),
            outcome: vec![
                format!(
                    "All {} of {} partitions match single-read output ({} changed)",
                    analysis.persistent_preserved,
                    analysis.total,
                    analysis.total - analysis.persistent_preserved
                ),
                format!("Decoded: {one_read_display}"),
            ],
            code: Some(persistent_fix_example(site.decode_kind).to_string()),
            highlight: Some(format!("at most {} pending bytes", analysis.max_pending_bytes)),
            breaks: false,
        },
    ]
}

fn build_interactive(site: &ChunkReaderSite, analysis: &PartitionAnalysis, default_cut: usize) -> Value {
    let mut splits = Map::new();
    for (cut, outcome) in &analysis.single_cuts {
        splits.insert(
            cut.clone(),
            json!({
                "decoded": outcome.decoded,
                "json_valid": outcome.json_valid,
                "changed": outcome.changed,
            }),
        );
    }

    json!({
        "kind": "chunks",
        "bytes": analysis.bytes,
        "bad_cuts": analysis.bad_cuts,
        "default_cuts": [default_cut],
        "single_read": analysis.single_read,
        "expect_json": site.expects_json,
        "splits": splits,
    })
}

fn decode_kind_label(kind: DecodeKind) -> &'static str {
    match kind {
        DecodeKind::StringDecoder => "per-chunk StringDecoder",
        DecodeKind::BufferToString => "per-chunk Buffer.toString('utf8')",
        DecodeKind::FreshTextDecoder => "fresh TextDecoder per chunk",
        DecodeKind::StatelessTextDecoder => "TextDecoder.decode(chunk) without { stream: true }",
    }
}

fn persistent_fix_example(kind: DecodeKind) -> &'static str {
    match kind {
        DecodeKind::StringDecoder | DecodeKind::BufferToString => {
            "const decoder = new StringDecoder('utf8')\n// per chunk:\nout += decoder.write(chunk)\n// at EOF:\nout += decoder.end()"
        }
        DecodeKind::FreshTextDecoder | DecodeKind::StatelessTextDecoder => {
            "const decoder = new TextDecoder('utf-8')\n// per chunk:\nout += decoder.decode(chunk, { stream: true })\n// at EOF:\nout += decoder.decode()"
        }
    }
}

fn format_cuts(cuts: &[usize]) -> String {
    cuts.iter().map(usize::to_string).collect::<Vec<_>>().join(", ")
}

fn format_visible(text: &str) -> String {
    text.replace('\n', "\\n")
}

fn compact_snippet(raw: &str) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= 120 {
        collapsed
    } else {
        let mut s: String = collapsed.chars().take(117).collect();
        s.push_str("...");
        s
    }
}
