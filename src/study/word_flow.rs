//! Follow words and their encoding layers through linked bodies. Each study asks for its own sinks.

use super::StudySite;
use super::form_redecode::{Decoder, FormCodecPairIr, SecondDecodeMode};
use super::hydration::{
    BranchOrder, ClientWalkerIr, EmittedMarkerIr, HydrationProgramIr, LenCmpOp, MarkerPattern, MarkerPred, ServerEmitterGroupIr,
};
use super::metric_quoting::{Branch, Emitter, Encoder};
use super::negotiation::{
    ExactGuardScope, ExactOverrideGuard, FallbackPolicy, LinkedParserIr, NegotiationModel, NegotiationProgramIr, NegotiationSelectorIr,
    SelectionStrategy, SortOrder, ZeroFilterStage,
};
use super::pointer::{
    CallerEvidence, EmptyTokenMode, EscapeDecodeMode, PointerResolverIr, PrefixHandling, TerminalContract, TraversalMode,
};
use super::redaction::{
    CopyStrategy, FormatterKind, FormatterSinkIr, OpaqueBlocker, OpaqueBlockerKind, RedactionPairIr, RedactorModel, VisitedCacheKind,
};
use super::replace_template::{PreTransform, ReplaceTemplateCaseIr, ReplacementKind, ValueDomain};
use super::route_match::{
    self, CaptureRestore, LocationSourceId, MalformedHandler, MatcherSpec, PathOp, PathnameReaderIr, ReaderRole, RouteMatchProgramIr,
    SegmentOp, TrailingSlashMode,
};
use super::sourcemaps::{
    AdvertisedOffsetIr, CmpOp, CoordExpr, EvalSinkKind, ExplicitSourceMapIr, LookupApiKind, PrefixPieceIr, SourcemapProgramIr,
    StackRewriterIr, WrapperEvaluatorIr,
};
use crate::flow::{
    interp::Cx,
    observe::{self, ResolvedTarget},
};
use crate::model::{
    AllocKind, BinOp, BlockId, CalleeRef, Cmp, Const, FileId, FileKind, FlowBody, FunctionId, Key, Local, Op, Piece, Program, Slot, Term,
    Test, TyTag, UnOp,
};
use crate::program::places::{Body, Place, Root, Selector, Site};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Demand {
    Form,
    Replacement,
    Metric,
    Pointer,
    Redaction,
    Sourcemap,
    Route,
    Hydration,
    Negotiation,
}

impl Demand {
    fn accepts(self, facts: &crate::model::FileFacts) -> bool {
        const NON_PROD: &[&str] = &[
            "fixtures",
            "__fixtures__",
            "snapshots",
            "__snapshots__",
            "codegen",
            "generated",
            "__generated__",
            "mocks",
            "__mocks__",
            "__tests__",
        ];
        facts.kind == FileKind::Source
            && (matches!(self, Self::Form | Self::Replacement | Self::Metric)
                || !facts.path.as_str().split('/').any(|s| NON_PROD.contains(&s)))
    }

    fn modified(self, base: &str, key: &str) -> bool {
        let api = if base == "globalThis" { key } else { base };
        match self {
            Self::Route => matches!(api, "String" | "RegExp" | "decodeURIComponent" | "decodeURI"),
            Self::Hydration => matches!(api, "String" | "JSON" | "Number"),
            Self::Negotiation => matches!(api, "String" | "Set" | "Array"),
            Self::Pointer => matches!(api, "String" | "Object" | "RegExp"),
            Self::Redaction => matches!(api, "Object" | "Reflect" | "console"),
            Self::Sourcemap => matches!(api, "Function" | "Object" | "Math"),
            Self::Form => matches!(api, "encodeURIComponent" | "decodeURIComponent" | "decodeURI" | "URLSearchParams" | "FormData"),
            Self::Metric | Self::Replacement => matches!(api, "String" | "RegExp" | "JSON"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Buffer {
    Array(Site),
    Field(FileId, String, String),
}

#[derive(Clone, Debug, PartialEq)]
enum Value {
    Unknown,
    Literal(String),
    Flag(bool),
    Number,
    Global(String),
    Regex(String, String),
    Function(FunctionId),
    Object(Site),
    Input(FunctionId, Local),
    String,
    Headers,
    Context(FileId, String),
    Buffer(Buffer),
    Joined(Buffer),
    Text(Site, Vec<Value>),
    Quoted(Encoder),
    Encoded(Box<Value>),
    Form(Site),
    Entries(Site),
    Pair(Site),
    Values(Site),
    Field(Site),
    PercentHex(Site),
    Contains(Box<Value>, String),
    Serialized(Site, Option<ValueDomain>),
    Transformed(Box<Value>, Vec<PreTransform>),
    Split(Box<Value>, String),
    Eager(Box<Value>),
    Substitution(usize),
    Integer(i64),
    Null,
    Stripped(u8),
    Segments(Site),
    Token(Site, bool),
    Child(Site),
    Method(String, String),
    Keys(Site, bool),
    Key(Site, bool),
    Clean(Site),
    Instance(FileId, String),
    Coordinate(Box<CoordExpr>),
    Host(EvalSinkKind),
    Prototype(EvalSinkKind),
    Namespace(FileId, usize),
    Unresolved(String),
    Location(LocationSourceId),
    Path(Box<PathWord>),
    Capture(usize),
    Dom(Dom),
    Predicate(Box<MarkerPred>),
    Ranges(Box<Ranges>),
    Entry(RangeSource),
    MediaField(RangeSource),
    ExactSet(ExactGuardScope, bool),
}

impl Value {
    fn literal(&self) -> Option<&str> {
        if let Self::Literal(s) = self { Some(s) } else { None }
    }

    fn concat(site: Site, parts: impl IntoIterator<Item = Value>) -> Self {
        let mut words = Vec::new();
        for part in parts {
            let pieces = match part {
                Self::Text(_, pieces) => pieces,
                other => vec![other],
            };
            for piece in pieces {
                match (words.last_mut(), piece) {
                    (_, Self::Literal(s)) if s.is_empty() => {}
                    (Some(Self::Literal(last)), Self::Literal(s)) => last.push_str(&s),
                    (_, other) => words.push(other),
                }
            }
        }
        match words.len() {
            0 => Self::Literal(String::new()),
            1 => words.pop().unwrap(),
            _ => Self::Text(site, words),
        }
    }

    fn transformed(self, transform: PreTransform) -> Self {
        match self {
            Self::Transformed(raw, mut steps) => {
                steps.push(transform);
                Self::Transformed(raw, steps)
            }
            _ => Self::Transformed(Box::new(self), vec![transform]),
        }
    }
}

struct Read {
    source: Site,
    decode: Option<Site>,
    mode: SecondDecodeMode,
    decoder: Decoder,
    catches: bool,
    blocked: bool,
}

#[derive(Default)]
struct Observations {
    writes: BTreeMap<Site, bool>,
    form_data: BTreeSet<Site>,
    reads: BTreeMap<Site, Read>,
    substitutions: Vec<ReplaceTemplateCaseIr>,
    buffers: BTreeMap<Buffer, Vec<Value>>,
    aliases: BTreeMap<Buffer, Buffer>,
    invalid: BTreeSet<Buffer>,
    headers: BTreeMap<Site, (Value, bool)>,
    hazards: BTreeSet<FileId>,
    pointers: BTreeMap<Site, Pointer>,
    logs: Logs,
    maps: SourcemapProgramIr,
    calibration: BTreeMap<FileId, (Site, i64)>,
    routes: Routes,
    markers: Markers,
    media: Media,
}

struct Trace<'p> {
    program: &'p Program,
    demand: Demand,
    stack: Vec<Body>,
    bindings: BTreeMap<Place, Value>,
    fields: BTreeMap<(Site, String), Value>,
    seen: BTreeSet<Body>,
    out: Observations,
    calls: Vec<Site>,
    dependencies: BTreeSet<FileId>,
}

fn span(program: &Program, site: Site) -> crate::finding::Span {
    site.body.flow(program).unwrap().spans[site.op as usize]
}

fn evidence(program: &Program, site: Site, label: &str) -> StudySite {
    let path = &program.files[site.body.file(program)].path;
    let s = span(program, site);
    let excerpt = program
        .snapshot
        .text(path)
        .and_then(|text| text.get(s.start as usize..s.end as usize))
        .unwrap_or_default()
        .lines()
        .next()
        .unwrap_or_default()
        .trim()
        .chars()
        .take(120)
        .collect();
    StudySite { path: path.to_string(), line: s.line, column: s.column, label: label.into(), excerpt }
}

fn digest(program: &Program, file: FileId) -> (String, String) {
    let path = &program.files[file].path;
    let text = program.snapshot.text(path).map_or("", |t| t.as_ref());
    (path.to_string(), format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes())))
}

fn label(program: &Program, owner: Body) -> &str {
    match owner {
        Body::Module(_) => crate::finding::MODULE_ANCHOR,
        Body::Function(id) => program.function(id).label(),
    }
}

fn input(program: &Program, id: FunctionId, local: Local) -> Value {
    let Some(p) = program.function(id).params.get(local as usize) else { return Value::Unknown };
    match p.type_text.as_deref() {
        Some("Headers") if !program.files[program.calls.functions[id].0].types.iter().any(|decl| decl.name == "Headers") => Value::Headers,
        Some("number" | "boolean" | "bigint") => Value::Number,
        _ => Value::Input(id, local),
    }
}

fn trace(program: &Program, demand: Demand) -> Observations {
    let mut trace = Trace {
        program,
        demand,
        stack: vec![],
        bindings: BTreeMap::new(),
        fields: BTreeMap::new(),
        seen: BTreeSet::new(),
        out: Observations::default(),
        calls: vec![],
        dependencies: BTreeSet::new(),
    };
    let mut roots = BTreeSet::new();
    let mut callers = BTreeMap::<FunctionId, Vec<FunctionId>>::new();
    for (id, &(file, _)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[file];
        if !demand.accepts(facts) {
            continue;
        }
        let function = program.function(id);
        let relevant = match demand {
            Demand::Route => {
                member(program, Body::Function(id), &["pathname"])
                    || function.calls.iter().any(|c| matches!(c.name.as_str(), "match" | "exec" | "test"))
            }
            Demand::Hydration => {
                member(program, Body::Function(id), &["nodeType", "nextSibling"])
                    || function.calls.iter().any(|c| matches!(c.name.as_str(), "push" | "write" | "append"))
                    || Body::Function(id).flow(program).is_some_and(|b| b.ops.iter().any(|op| matches!(op, Op::Concat { .. })))
            }
            Demand::Negotiation => {
                function.calls.iter().any(|c| matches!(c.name.as_str(), "find" | "sort"))
                    || Body::Function(id)
                        .flow(program)
                        .is_some_and(|b| b.ops.iter().filter(|o| matches!(o, Op::Iterate { .. })).count() >= 2)
            }
            Demand::Pointer => function.calls.iter().any(|c| c.name == "split"),
            Demand::Redaction => {
                function.calls.iter().any(|c| {
                    matches!(
                        c.name.as_str(),
                        "log" | "info" | "warn" | "error" | "debug" | "dir" | "inspect" | "stringify" | "ownKeys" | "getOwnPropertySymbols"
                    ) || matches!(&c.callee, crate::model::Callee::Import { name, .. } if name == "inspect")
                }) || function.class.is_some() && function.name.as_deref() == Some("constructor")
            }
            Demand::Sourcemap => {
                function.calls.iter().any(|c| {
                    matches!(
                        c.name.as_str(),
                        "originalPositionFor"
                            | "findEntry"
                            | "eval"
                            | "runInThisContext"
                            | "runInNewContext"
                            | "runInContext"
                            | "compileFunction"
                    ) || matches!(&c.callee, crate::model::Callee::Import { name, .. } if name == "originalPositionFor")
                }) || Body::Function(id).flow(program).is_some_and(|body| {
                    body.ops.iter().any(|op| match op {
                        Op::Call { new: true, callee: CalleeRef::Global(a), .. } => facts.atoms[*a as usize] == "Function",
                        Op::Call { new: true, callee: CalleeRef::Value(_), .. } => true,
                        _ => false,
                    })
                }) || segment_lookup(program, id).is_some()
            }
            Demand::Form => {
                Body::Function(id).flow(program).is_some_and(|body| {
                    body.ops.iter().any(|op| match op {
                        Op::Call { new: true, callee: CalleeRef::Global(a), .. } => {
                            matches!(facts.atoms[*a as usize].as_str(), "URLSearchParams" | "FormData")
                        }
                        Op::Call { new: true, callee: CalleeRef::Value(_), .. } => true,
                        _ => false,
                    })
                }) || function.params.iter().any(|p| matches!(p.type_text.as_deref(), Some("URLSearchParams" | "FormData" | "Request")))
            }
            Demand::Replacement => function.calls.iter().any(|c| matches!(c.name.as_str(), "replace" | "replaceAll")),
            Demand::Metric => function.calls.iter().any(|c| matches!(c.name.as_str(), "set" | "append" | "push" | "setHeader")),
        };
        if relevant {
            roots.insert(id);
        }
        if matches!(demand, Demand::Sourcemap | Demand::Redaction | Demand::Route | Demand::Negotiation | Demand::Hydration)
            && let Some(parent) = function.parent
        {
            callers.entry(id).or_default().push(program.functions_of(file).start + parent);
        }
        for target in program.calls.targets[id].iter().flatten() {
            callers.entry(*target).or_default().push(id);
        }
    }
    if roots.is_empty() && matches!(demand, Demand::Route | Demand::Hydration | Demand::Negotiation) {
        return trace.out;
    }
    // A caller can supply a literal host, a form field, or an already escaped description.
    let mut pending: Vec<_> = roots.iter().copied().collect();
    while let Some(id) = pending.pop() {
        if let Some(users) = callers.get(&id) {
            pending.extend(users.iter().copied().filter(|u| roots.insert(*u)));
        }
    }
    for (file, facts) in program.files.iter().enumerate() {
        if demand.accepts(facts) && !trace.seen.contains(&Body::Module(file)) {
            trace.visit(Body::Module(file), &[]);
        }
    }
    for &id in roots.iter().filter(|id| !callers.contains_key(id)).chain(&roots) {
        let owner = Body::Function(id);
        if !trace.seen.contains(&owner) {
            trace.visit(owner, &[]);
        }
    }
    trace.out
}

impl Trace<'_> {
    fn outer(&mut self, file: FileId, slot: &Slot) -> Value {
        if let Slot::Import { import, name } = *slot
            && matches!(self.demand, Demand::Hydration | Demand::Route | Demand::Negotiation)
        {
            if self.program.files[file].atoms[name as usize] == "*" {
                return Value::Namespace(file, import);
            }
            return self.imported_value(file, import, name);
        }
        if let Slot::Global(key) = slot {
            return Value::Global(self.program.files[file].atoms[*key as usize].clone());
        }
        if let Some(place) = Place::binding(self.program, file, slot, None)
            && let Some(v) = self.bindings.get(&place)
        {
            return v.clone();
        }
        if let Slot::Captured { function, local } = *slot {
            return input(self.program, self.program.functions_of(file).start + function, local);
        }
        Value::Unknown
    }

    fn imported_value(&mut self, file: FileId, import: usize, name: u32) -> Value {
        let p = self.program;
        let unresolved = || Value::Unresolved(p.files[file].atoms[name as usize].clone());
        let Some(place) = Place::binding(p, file, &Slot::Import { import, name }, None) else { return unresolved() };
        if let Root::Module(decl) = place.0 {
            self.dependencies.extend(p.imports.target(file, import));
            self.dependencies.insert(decl);
            if self.demand == Demand::Hydration
                && let Selector::Field(binding) = &place.1
            {
                self.out.markers.origins.insert((decl, binding.to_string()));
            }
            if !self.seen.contains(&Body::Module(decl)) {
                self.visit(Body::Module(decl), &[]);
            }
        }
        self.bindings.get(&place).cloned().unwrap_or_else(unresolved)
    }

    fn load(&mut self, site: Site, base: &Value, key: &str) -> Value {
        let file = site.body.file(self.program);
        if let Value::Namespace(file, import) = base {
            let Some(atom) = self.program.files[*file].atoms.iter().position(|a| a == key) else { return Value::Unknown };
            return self.imported_value(*file, *import, atom as u32);
        }
        match self.demand {
            Demand::Route => {
                if let Some(v) = self.path_load(site, base, key) {
                    return v;
                }
            }
            Demand::Hydration => {
                if let Some(v) = dom_load(base, key) {
                    return v;
                }
            }
            Demand::Negotiation => {
                if let Some(v) = self.out.media.load(base, key) {
                    return v;
                }
            }
            _ => {}
        }
        match (base, key) {
            (Value::Literal(s), "length") if self.demand == Demand::Sourcemap => Value::Integer(s.encode_utf16().count() as i64),
            (Value::Split(base, sep), "length")
                if self.demand == Demand::Sourcemap
                    && let Some(s) = base.literal() =>
            {
                Value::Integer(s.split(sep).count() as i64)
            }
            (Value::Prototype(kind), "constructor") => Value::Host(*kind),
            (Value::Global(name), "hasOwnProperty" | "propertyIsEnumerable") => Value::Method(name.clone(), key.into()),
            (Value::Segments(s), "0" | "1") => Value::Token(*s, true),
            (Value::Instance(file, class), k) => {
                self.out.logs.members.get(&(*file, class.clone(), k.into())).cloned().unwrap_or(Value::Unknown)
            }
            (Value::Object(s), k) => self.fields.get(&(*s, k.into())).cloned().unwrap_or(Value::Unknown),
            (Value::Context(file, context), k) => Value::Buffer(Buffer::Field(*file, context.clone(), k.into())),
            (Value::Global(name), k) if name == "globalThis" => Value::Global(k.into()),
            (Value::Global(name), "prototype") => Value::Global(name.clone()),
            (Value::Pair(s), "1") | (Value::Values(s), _) => Value::Field(*s),
            (Value::Entries(s), _) => Value::Pair(*s),
            (Value::Input(..), "line" | "column") if self.demand == Demand::Sourcemap => {
                Value::Coordinate(Box::new(CoordExpr::Field(key.into())))
            }
            (Value::Input(..), "headers") => Value::Headers,
            (Value::Input(..), _) => {
                let s = span(self.program, site);
                match self.program.files[file].oracle_types.get(&(s.start, s.end)).map(|t| t.tag) {
                    Some(TyTag::Number | TyTag::Bool | TyTag::BigInt) => Value::Number,
                    Some(TyTag::String) => Value::String,
                    _ => base.clone(),
                }
            }
            _ => Value::Unknown,
        }
    }

    fn visit(&mut self, owner: Body, args: &[Value]) -> Value {
        let p = self.program;
        let file = owner.file(p);
        let facts = &p.files[file];
        let Some(body) = owner.flow(p) else { return Value::Unknown };
        if body.opaque || !self.demand.accepts(facts) || self.stack.contains(&owner) || self.stack.len() >= 16 {
            return Value::Unknown;
        }
        if self.stack.is_empty() {
            self.dependencies.clear();
            self.out.routes.ambiguous = false;
            self.out.markers.pending.clear();
            self.out.markers.origins.clear();
        }
        self.stack.push(owner);
        if matches!(self.demand, Demand::Route | Demand::Hydration | Demand::Negotiation) {
            self.dependencies.insert(file);
        }
        if self.demand == Demand::Redaction {
            self.out.logs.walks.push(Walk::default());
        }
        self.seen.insert(owner);
        let cx = match owner {
            Body::Function(id) => Cx::new(p, &p.summaries, id),
            _ => None,
        };
        let atom = |a: u32| facts.atoms[a as usize].as_str();
        let mut locals = vec![Value::Unknown; body.locals.len()];
        if let Body::Function(id) = owner {
            if self.demand == Demand::Redaction
                && let Some(class) = enclosing_class(p, id)
            {
                locals[body.this() as usize] = Value::Instance(file, class.into());
            }
            for i in 0..Local::from(body.params) {
                let mut v = args.get(i as usize).cloned().unwrap_or_else(|| {
                    if self.demand == Demand::Sourcemap {
                        if let Some(number) =
                            p.function(id).params.get(i as usize).and_then(|param| param.default.as_ref()).and_then(|d| d.parse().ok())
                        {
                            return Value::Integer(number);
                        }
                        return Value::Input(id, i);
                    }
                    input(p, id, i)
                });
                if let Value::Path(path) = &mut v
                    && path.pattern.is_none()
                {
                    path.pattern = args.iter().filter_map(Value::literal).find(|s| s.starts_with('/') && s.len() > 1).map(str::to_owned);
                }
                if body.locals[i as usize].captured {
                    self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(i)), v.clone());
                }
                locals[i as usize] = v;
            }
        }
        let mut result = Value::Unknown;
        let mut branches = BTreeMap::new();
        let sampling = self.demand == Demand::Negotiation && self.out.media.sampling;
        let mut active = BTreeSet::new();
        if sampling {
            active.insert(0);
        }
        for &(block, _) in &body.order {
            if sampling && !active.contains(&block) {
                continue;
            }
            for (at, op) in body.block_ops(block) {
                let site = Site::new(owner, at);
                let value = |i: Local| locals[i as usize].clone();
                let key = |k: &Key| match *k {
                    Key::Static(a) => atom(a).into(),
                    Key::Index(i) => i.to_string(),
                    Key::Dynamic(i) => value(i).literal().unwrap_or_default().into(),
                };
                if self.demand == Demand::Redaction {
                    self.out.logs.observe(p, site, op, &locals);
                }
                let next = match *op {
                    Op::Const { value: Const::Number(n), .. }
                        if n.fract() == 0.
                            && matches!(
                                self.demand,
                                Demand::Pointer
                                    | Demand::Redaction
                                    | Demand::Sourcemap
                                    | Demand::Hydration
                                    | Demand::Negotiation
                                    | Demand::Route
                            ) =>
                    {
                        Value::Integer(n as i64)
                    }
                    Op::Binary { op, a, b, .. } if sampling => self.out.media.binary(op, &value(a), &value(b)),
                    Op::Unary { op: UnOp::Not, a, .. } if sampling => match value(a) {
                        Value::Flag(b) => Value::Flag(!b),
                        _ => Value::Unknown,
                    },
                    Op::Binary { op, a, b, .. } if self.demand == Demand::Hydration && !matches!(op, BinOp::Add | BinOp::Sub) => {
                        dom_test(op, &value(a), &value(b))
                    }
                    Op::Unary { op: UnOp::Not, a, .. } if self.demand == Demand::Hydration => negate(value(a)),
                    Op::Iterate { of, .. } if self.demand == Demand::Negotiation => self.out.media.iterate(site, value(of)),
                    Op::Const { value: Const::Null, .. } => Value::Null,
                    Op::Load { base, key: Key::Dynamic(k), .. } if self.demand == Demand::Pointer => {
                        self.child(site, &value(base), &value(k))
                    }
                    Op::Iterate { of, keys, .. } if self.demand == Demand::Redaction => self.out.logs.iterate(site, value(of), keys),
                    Op::Iterate { of, .. } if let Value::Segments(s) = value(of) => Value::Token(s, false),
                    Op::Binary { op: bin @ (BinOp::Add | BinOp::Sub), a, b, .. } if self.demand == Demand::Sourcemap => {
                        arithmetic(site, bin, value(a), value(b))
                    }
                    Op::Unary { op: crate::model::UnOp::Plus, a, .. } if self.demand == Demand::Sourcemap => value(a),
                    Op::Const { value: Const::String(a), .. } => Value::Literal(atom(a).into()),
                    Op::Const { value: Const::Bool(flag), .. } => Value::Flag(flag),
                    Op::Const { value: Const::Number(_), .. } => Value::Number,
                    Op::Alloc { kind: AllocKind::Regex(index), .. } => {
                        let re = &facts.regexes[index as usize];
                        Value::Regex(re.pattern.clone(), re.flags.clone())
                    }
                    Op::Alloc { kind: AllocKind::Array, .. } => Value::Buffer(Buffer::Array(site)),
                    Op::Alloc { .. } => Value::Object(site),
                    Op::Closure { function, .. } => Value::Function(p.functions_of(file).start + function),
                    Op::Copy { from, .. } | Op::Assert { from, .. } | Op::Spread { from, .. } | Op::Await { of: from, .. } => value(from),
                    Op::LoadOuter { ref slot, .. } => self.outer(file, slot),
                    Op::StoreOuter { ref slot, from } => {
                        if let Some(place) = Place::binding(p, file, slot, None) {
                            self.bindings.insert(place, value(from));
                        }
                        continue;
                    }
                    Op::Load { base, key: ref field, .. } => self.load(site, &value(base), &key(field)),
                    Op::Store { base, key: ref field, from } => {
                        match value(base) {
                            Value::Instance(file, class) => {
                                self.out.logs.members.insert((file, class, key(field)), value(from));
                            }
                            Value::Object(s) => {
                                self.fields.insert((s, key(field)), value(from));
                            }
                            Value::Buffer(b) => self.out.buffers.entry(b).or_default().push(value(from)),
                            Value::Global(name) if self.demand.modified(&name, &key(field)) => {
                                self.out.hazards.insert(file);
                            }
                            _ => {}
                        }
                        continue;
                    }
                    Op::Iterate { of, keys: false, .. } => match value(of) {
                        Value::Form(s) | Value::Entries(s) => {
                            self.read(s, site);
                            Value::Pair(s)
                        }
                        Value::Values(s) => Value::Field(s),
                        _ => Value::Unknown,
                    },
                    Op::Concat { ref parts, .. } => Value::concat(
                        site,
                        parts.iter().map(|part| match *part {
                            Piece::Text(a) => Value::Literal(atom(a).into()),
                            Piece::Hole(i) => value(i),
                        }),
                    ),
                    Op::Binary { op: BinOp::Add, a, b, .. } => Value::concat(site, [value(a), value(b)]),
                    Op::Call { .. } => {
                        self.calls.push(site);
                        let v = self.call(cx.as_ref(), site, &locals);
                        self.calls.pop();
                        v
                    }
                    _ => Value::Unknown,
                };
                let Some(to) = op.defines() else { continue };
                let local = &body.locals[to as usize];
                if local.captured
                    && let Body::Function(id) = owner
                {
                    self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(to)), next.clone());
                }
                let next = if self.demand == Demand::Sourcemap && local.name.is_none() && !matches!(locals[to as usize], Value::Unknown) {
                    conditional(cx.as_ref(), site, &locals, to, next)
                } else {
                    next
                };
                let next = if self.demand == Demand::Hydration && local.name.is_none() {
                    merge_marker(body, block, &branches, &locals[to as usize], next)
                } else {
                    next
                };
                let old = &mut locals[to as usize];
                if sampling {
                    if let Value::MediaField(RangeSource::Iteration(i)) = next {
                        self.out.media.read = Some(i);
                    }
                    *old = next;
                    continue;
                }
                if self.demand == Demand::Route
                    && (matches!(old, Value::Location(_) | Value::Path(_) | Value::Capture(_))
                        && !matches!(next, Value::Path(_) | Value::Capture(_)))
                {
                    continue;
                }
                if self.demand == Demand::Negotiation && matches!(old, Value::Function(_)) && !matches!(next, Value::Function(_)) {
                    continue;
                }
                if matches!(old, Value::Clean(_) | Value::Token(..) | Value::Child(_) | Value::Key(..))
                    && local.name.is_none()
                    && !matches!(next, Value::Clean(_) | Value::Token(..) | Value::Child(_) | Value::Key(..))
                {
                    continue;
                }
                // A fallback for a missing field still leaves the supplied field on the other edge.
                let fallback = matches!(old, Value::Field(_) | Value::Input(..)) && matches!(next, Value::Literal(_));
                if local.name.is_some() || !(has_description(old) || fallback) {
                    *old = next;
                }
            }
            let term = &body.blocks[block as usize].term;
            if sampling {
                if let Term::Branch { on, test, then, otherwise } = term {
                    let check = branch_value(body, &locals, *on, test, |op, a, b| self.out.media.binary(op, a, b));
                    if let Some(holds) = self.out.media.truth(&check) {
                        active.insert(if holds { *then } else { *otherwise });
                    } else {
                        self.stack.pop();
                        return Value::Unknown;
                    }
                } else {
                    active.extend(body.successors(block));
                }
            }
            if self.demand == Demand::Hydration
                && let Term::Branch { on, test, .. } = term
            {
                branches.insert(block, branch_value(body, &locals, *on, test, dom_test));
            }
            if let Term::Branch { on, ref test, then, otherwise } = body.blocks[block as usize].term {
                if self.demand == Demand::Pointer {
                    self.pointer_test(&locals[on as usize], test, file, &body.blocks[otherwise as usize].term);
                }
                if self.demand == Demand::Redaction {
                    self.out.logs.test(&locals[on as usize], test, &locals, &body.blocks[then as usize].term);
                }
            }
            if let Term::Return(Some(local)) = body.blocks[block as usize].term {
                let returned = &locals[local as usize];
                if self.demand == Demand::Redaction
                    && self.out.logs.walk().policy
                    && matches!(returned, Value::Literal(_) | Value::Null | Value::Input(..))
                {
                    self.out.logs.walk().masked = true;
                }
                if self.demand == Demand::Route
                    && let Value::Path(previous) = &result
                    && !matches!(returned, Value::Path(next) if next.steps.len() > previous.steps.len())
                {
                    continue;
                }
                if !has_description(&result) && !matches!(result, Value::Field(_) | Value::Clean(_) | Value::Child(_)) {
                    result = returned.clone();
                }
            }
        }
        if self.demand == Demand::Hydration
            && let Some(cx) = cx.as_ref()
        {
            self.walker(cx, &branches, &locals);
            self.marker_template(&result);
        }
        if self.demand == Demand::Route {
            result = self.path_return(owner, args, result, &locals);
        }
        if self.demand == Demand::Redaction {
            result = self.out.logs.finish(result);
        }
        if self.demand == Demand::Sourcemap
            && let Body::Function(id) = owner
            && let Value::Integer(n) = result
            && facts.references.module_calls.get(p.calls.functions[id].1).is_some_and(|count| *count > 0)
            && let Some(i) = body.ops.iter().position(|op| matches!(op, Op::Call { new: true, .. }))
        {
            self.out.calibration.insert(file, (Site::new(owner, i as u32), n));
        }
        self.stack.pop();
        result
    }

    fn call(&mut self, cx: Option<&Cx>, site: Site, locals: &[Value]) -> Value {
        let p = self.program;
        let file = site.body.file(p);
        let facts = &p.files[file];
        let body = site.body.flow(p).unwrap();
        let Op::Call { callee, this, args, new, .. } = &body.ops[site.op as usize] else { unreachable!() };
        let recv = this.map(|i| locals[i as usize].clone()).unwrap_or(Value::Unknown);
        let inputs: Vec<_> = args.iter().map(|arg| locals[arg.value as usize].clone()).collect();
        let first = inputs.first().unwrap_or(&Value::Unknown);
        let second = inputs.get(1).unwrap_or(&Value::Unknown);
        let callee_value = match *callee {
            CalleeRef::Value(i) => &locals[i as usize],
            _ => &Value::Unknown,
        };
        let target = cx.map(|c| observe::target(c, site.op));
        let function = match target {
            Some(ResolvedTarget::Function(id)) => Some(id),
            _ => match callee_value {
                Value::Function(id) => Some(*id),
                _ => None,
            },
        };
        if self.demand == Demand::Sourcemap
            && let Some(id) = function
            && let Some(kind) = segment_lookup(p, id)
        {
            self.mapping(site, kind, &inputs);
            return Value::Unknown;
        }
        if let Some(id) = function
            && !args.iter().any(|a| a.spread)
        {
            if self.stack.contains(&Body::Function(id)) {
                if self.demand == Demand::Redaction {
                    self.out.logs.walk().recursive = true;
                }
                if self.demand == Demand::Pointer {
                    self.block_pointer("recursive reference resolution");
                }
                return Value::Unknown;
            }
            if *new && self.demand == Demand::Redaction && matches!(first, Value::Clean(_)) && self.out.logs.blockers.contains_key(&file) {
                return first.clone();
            }
            if self.demand == Demand::Negotiation
                && !self.out.media.sampling
                && let [a, b] = inputs.as_slice()
                && let (Value::MediaField(RangeSource::Iteration(i)), Value::Entry(_)) =
                    if matches!(a, Value::MediaField(_)) { (a, b) } else { (b, a) }
                && body.order.iter().filter(|(_, head)| *head).count() >= 2
                && body.blocks.iter().filter(|b| matches!(b.term, Term::Branch { test: Test::Compare(..), .. })).count() >= 2
            {
                self.out.media.read = Some(*i);
                self.selector(site, MediaPredicate::Pair(id, matches!(a, Value::MediaField(_))));
            }
            let returned = self.visit(Body::Function(id), &inputs);
            if matches!(callee_value, Value::Function(_)) && matches!(returned, Value::Serialized(..)) {
                return Value::Eager(Box::new(returned));
            }
            return returned;
        }
        let global = match target {
            Some(ResolvedTarget::Global { name, .. }) => Some(name),
            _ => match (callee, callee_value) {
                (CalleeRef::Global(a), _) => Some(facts.atoms[*a as usize].as_str()),
                (_, Value::Global(name)) => Some(name.as_str()),
                _ => None,
            },
        };
        let method = match target {
            Some(ResolvedTarget::Method { name, .. }) => Some(name),
            None => match *callee {
                CalleeRef::Member { key } => Some(facts.atoms[key as usize].as_str()),
                _ => None,
            },
            _ => None,
        };
        let global = if matches!(&recv, Value::Global(n) if n == "globalThis") { method } else { global };
        let call = Invocation { site, recv: &recv, inputs: &inputs, method, global, target, callee: callee_value, new: *new };
        match self.demand {
            Demand::Pointer => {
                if let Some(v) = self.pointer_call(&call) {
                    return v;
                }
            }
            Demand::Route => return self.route_call(&call),
            Demand::Hydration => return self.marker_call(&call),
            Demand::Negotiation => return self.media_call(&call),
            Demand::Redaction => return self.log_call(&call),
            Demand::Sourcemap => return self.map_call(&call),
            _ => {}
        }
        match global {
            Some("FormData") if *new => {
                self.out.form_data.insert(site);
                return Value::Form(site);
            }
            Some("URLSearchParams") if *new => {
                if self.nested(first, &mut BTreeSet::new()) {
                    self.out.writes.insert(site, true);
                }
                return Value::Form(site);
            }
            Some("Headers") if *new => return Value::Headers,
            Some("String") => {
                if let Value::Form(s) = first {
                    self.out.writes.entry(*s).or_default();
                }
                return first.clone();
            }
            Some("encodeURIComponent") => return Value::Encoded(Box::new(first.clone())),
            Some("decodeURIComponent") => return self.decode(cx, site, locals, first, Decoder::Component),
            Some("decodeURI") => return self.decode(cx, site, locals, first, Decoder::Uri),
            Some("RegExp") if let Some(pattern) = first.literal() => {
                return Value::Regex(pattern.into(), second.literal().unwrap_or("").into());
            }
            _ => {}
        }
        let recv = if let Value::Input(id, local) = recv
            && let Some(ty @ ("FormData" | "URLSearchParams" | "Request")) = p.function(id).params[local as usize].type_text.as_deref()
            && !p.files[p.calls.functions[id].0].types.iter().any(|decl| decl.name == ty)
        {
            if ty == "Request" {
                if method == Some("formData") {
                    self.out.form_data.insert(site);
                    return Value::Form(site);
                }
                recv
            } else {
                if ty == "FormData" {
                    self.out.form_data.insert(site);
                }
                Value::Form(site)
            }
        } else {
            recv
        };
        match (&recv, method) {
            (Value::Global(n), Some("stringify")) if n == "JSON" => {
                let domain = if inputs.len() != 1 {
                    None
                } else if excludes_dollar(cx, site, locals, first) {
                    Some(ValueDomain::DollarFree)
                } else {
                    domain(p, first)
                };
                return Value::Serialized(site, domain);
            }
            (Value::Global(n), Some("entries")) if n == "Object" => return first.clone(),
            (Value::Form(s), Some("append" | "set")) => {
                let nested = self.nested(second, &mut BTreeSet::new());
                *self.out.writes.entry(*s).or_default() |= nested;
                return Value::Unknown;
            }
            (Value::Form(s), Some("toString")) => {
                self.out.writes.entry(*s).or_default();
                return Value::Unknown;
            }
            (Value::Form(s), Some("get" | "entries" | "getAll" | "values" | "forEach")) => {
                self.read(*s, site);
                return match method {
                    Some("get") => Value::Field(*s),
                    Some("entries") => Value::Entries(*s),
                    Some("forEach") => {
                        if let Value::Function(id) = first {
                            self.visit(Body::Function(*id), &[Value::Field(*s), Value::Unknown]);
                        }
                        Value::Unknown
                    }
                    _ => Value::Values(*s),
                };
            }
            (Value::Entries(s) | Value::Values(s), Some("reduce" | "forEach" | "map")) => {
                let item = if matches!(recv, Value::Entries(_)) { Value::Pair(*s) } else { Value::Field(*s) };
                let mut args = vec![];
                if method == Some("reduce") {
                    args.push(second.clone());
                }
                args.push(item);
                if let Value::Function(id) = first {
                    return self.visit(Body::Function(*id), &args);
                }
            }
            (_, Some("map" | "flatMap")) if self.demand == Demand::Form => {
                if let Value::Function(id) = first {
                    return self.visit(Body::Function(*id), &[recv]);
                }
            }
            (Value::Regex(pattern, flags), Some("test"))
                if let Value::Field(s) = first
                    && is_percent_hex_regex(pattern, flags.contains('i')) =>
            {
                return Value::PercentHex(*s);
            }
            (_, Some("includes")) if let Some(s) = first.literal() => return Value::Contains(Box::new(recv), s.into()),
            (_, Some("replace" | "replaceAll")) if inputs.len() == 2 => {
                if matches!(second, Value::Input(..)) && excludes_dollar(cx, site, locals, second) {
                    return Value::Unknown;
                }
                return self.replace(site, recv, first, second, method == Some("replaceAll"));
            }
            (_, Some("split")) if let Some(delimiter) = first.literal() => return Value::Split(Box::new(recv), delimiter.into()),
            (Value::Split(base, needle), Some("join")) if let Some(replacement) = first.literal() => {
                return base
                    .as_ref()
                    .clone()
                    .transformed(PreTransform::SplitJoin { needle: needle.clone(), replacement: replacement.into() });
            }
            (Value::Input(..), Some("get")) if let Some(key) = first.literal() => return Value::Context(file, key.into()),
            (Value::Input(..), Some("set")) if let (Some(key), Value::Object(object)) = (first.literal(), second) => {
                for ((s, field), v) in &self.fields {
                    if s == object
                        && let Value::Buffer(b) = v
                    {
                        self.out.aliases.insert(b.clone(), Buffer::Field(file, key.into(), field.clone()));
                    }
                }
                return Value::Unknown;
            }
            (Value::Headers, Some("append" | "set" | "setHeader")) if let Some(name) = first.literal() => {
                let timing = name.eq_ignore_ascii_case("server-timing");
                if timing || has_description(second) || matches!(second, Value::Joined(_)) {
                    self.out.headers.insert(site, (second.clone(), timing && enabled(cx, site, locals)));
                }
                return Value::Unknown;
            }
            (Value::Buffer(b), Some("push")) => {
                if !enabled(cx, site, locals) {
                    self.out.invalid.insert(b.clone());
                }
                self.out.buffers.entry(b.clone()).or_default().extend(inputs);
                return Value::Unknown;
            }
            (_, Some("push")) => return Value::Unknown,
            (Value::Buffer(b), Some("join")) if matches!(first.literal(), Some("," | ", ")) => return Value::Joined(b.clone()),
            (_, Some("toFixed")) => return Value::Number,
            _ => {}
        }
        for arg in &inputs {
            match arg {
                Value::Field(s) => self.read(*s, site).blocked = true,
                Value::Buffer(b) => {
                    self.out.invalid.insert(b.clone());
                }
                _ => {}
            }
        }
        Value::Unknown
    }

    fn nested(&self, v: &Value, seen: &mut BTreeSet<Site>) -> bool {
        match v {
            Value::Encoded(_) => true,
            Value::Object(s) if seen.insert(*s) => self.fields.iter().any(|((obj, _), v)| obj == s && self.nested(v, seen)),
            Value::Buffer(b @ Buffer::Array(s)) if seen.insert(*s) => {
                self.out.buffers.get(b).is_some_and(|items| items.iter().any(|v| self.nested(v, seen)))
            }
            Value::Text(_, parts) => parts.iter().any(|v| self.nested(v, seen)),
            _ => false,
        }
    }

    fn read(&mut self, form: Site, source: Site) -> &mut Read {
        self.out.reads.entry(form).or_insert(Read {
            source,
            decode: None,
            mode: SecondDecodeMode::None,
            decoder: Decoder::Component,
            catches: false,
            blocked: false,
        })
    }

    fn decode(&mut self, cx: Option<&Cx>, site: Site, locals: &[Value], value: &Value, decoder: Decoder) -> Value {
        use SecondDecodeMode::*;
        if let Value::Encoded(inner) = value {
            if let Value::Field(form) = **inner {
                let read = self.read(form, site);
                if read.mode == None {
                    read.mode = EncodeThenDecode;
                    read.decode = Some(site);
                }
            }
            return *inner.clone();
        }
        let Value::Field(form) = *value else { return Value::Unknown };
        let read = self.read(form, site);
        let mut mode = Unconditional;
        if let Some(cx) = cx {
            for guard in observe::guards(cx, site.op) {
                let tested = match *guard.test {
                    Test::Call(at) => cx.body.ops[at as usize].defines().unwrap(),
                    _ => guard.on,
                };
                match &locals[tested as usize] {
                    Value::PercentHex(s) if *s == form && guard.holds => mode = ConditionalPercentHex,
                    Value::Contains(on, text) if on.as_ref() == value && text == "%" && guard.holds => {}
                    Value::Contains(..) | Value::PercentHex(_) => read.blocked = true,
                    Value::Unknown if matches!(guard.test, Test::Call(_)) && locals[guard.on as usize] == *value => read.blocked = true,
                    _ => {}
                }
            }
            read.catches = cx.body.blocks.iter().any(|b| b.ops.contains(&site.op) && b.unwind.is_some());
        }
        if read.mode != Unconditional {
            read.mode = mode;
            read.decoder = decoder;
            read.decode = Some(site);
        }
        value.clone()
    }
}

/// Checks whether a JS regex pattern + `i` flag matches exactly an unanchored `%` followed by
/// two ASCII hex digits (`/%[0-9A-Fa-f]{2}/` and all equivalent hex-class spellings).
fn is_percent_hex_regex(pattern: &str, case_insensitive: bool) -> bool {
    let mut p = pattern;
    // Strip optional outer grouping `(...)` or `(?:...)`.
    if let Some(inner) = p.strip_prefix("(?:").and_then(|s| s.strip_suffix(')')) {
        p = inner;
    } else if let Some(inner) = p.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        p = inner;
    }
    let Some(rest) = p.strip_prefix('%') else { return false };
    let Some(after_open) = rest.strip_prefix('[') else { return false };
    let Some(close_idx) = after_open.find(']') else { return false };
    let class_body = &after_open[..close_idx];
    if !is_exact_hex_char_class(class_body, case_insensitive) {
        return false;
    }
    let tail = &after_open[close_idx + 1..];
    if tail == "{2}" {
        return true;
    }
    if let Some(second) = tail.strip_prefix('[')
        && let Some(second_close) = second.find(']')
        && second[second_close + 1..].is_empty()
    {
        return is_exact_hex_char_class(&second[..second_close], case_insensitive);
    }
    false
}

fn is_exact_hex_char_class(class_body: &str, case_insensitive: bool) -> bool {
    if class_body.starts_with('^') || class_body.is_empty() {
        return false;
    }
    let mut matched = [false; 128];
    let bytes = class_body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            if i + 1 >= bytes.len() {
                return false;
            }
            match bytes[i + 1] {
                b'd' => {
                    for d in b'0'..=b'9' {
                        matched[d as usize] = true;
                    }
                    i += 2;
                }
                _ => return false,
            }
            continue;
        }
        if i + 2 < bytes.len() && bytes[i + 1] == b'-' && bytes[i] <= bytes[i + 2] && bytes[i + 2] < 128 {
            for b in bytes[i]..=bytes[i + 2] {
                matched[b as usize] = true;
                if case_insensitive {
                    matched[b.to_ascii_lowercase() as usize] = true;
                    matched[b.to_ascii_uppercase() as usize] = true;
                }
            }
            i += 3;
            continue;
        }
        if bytes[i] >= 128 {
            return false;
        }
        matched[bytes[i] as usize] = true;
        if case_insensitive {
            matched[bytes[i].to_ascii_lowercase() as usize] = true;
            matched[bytes[i].to_ascii_uppercase() as usize] = true;
        }
        i += 1;
    }

    (0u8..128).all(|b| matched[b as usize] == b.is_ascii_hexdigit())
}

fn domain(p: &Program, v: &Value) -> Option<ValueDomain> {
    use ValueDomain::*;
    match v {
        Value::Input(id, local) => {
            let ty = p.function(*id).params.get(*local as usize).and_then(|param| param.type_text.as_deref());
            (ty.is_none_or(|t| t.split('|').any(|part| matches!(part, "string" | "any")))).then_some(PathString)
        }
        Value::Field(_) | Value::String => Some(PathString),
        Value::Number | Value::Flag(_) | Value::Encoded(_) => Some(DollarFree),
        Value::Literal(s) if !s.contains('$') => Some(DollarFree),
        Value::Text(_, parts) if parts.iter().all(|v| domain(p, v).is_some()) => {
            Some(if parts.iter().all(|v| domain(p, v) == Some(DollarFree)) { DollarFree } else { PathString })
        }
        _ => None,
    }
}

fn excludes_dollar(cx: Option<&Cx>, site: Site, locals: &[Value], value: &Value) -> bool {
    cx.is_some_and(|cx| {
        observe::guards(cx, site.op)
            .into_iter()
            .any(|g| !g.holds && matches!(&locals[g.on as usize], Value::Contains(word, needle) if needle == "$" && word.as_ref() == value))
    })
}

fn enabled(cx: Option<&Cx>, site: Site, locals: &[Value]) -> bool {
    cx.is_none_or(|cx| {
        observe::guards(cx, site.op).into_iter().all(|g| match (&locals[g.on as usize], g.test) {
            (Value::Flag(b), Test::Truthy) => *b == g.holds,
            (_, Test::Call(_)) => false,
            _ => true,
        })
    })
}

pub(super) fn forms(program: &Program) -> Vec<FormCodecPairIr> {
    let obs = trace(program, Demand::Form);
    let mut pairs = vec![];
    for (form, read) in obs.reads {
        let file = form.body.file(program);
        let mut selected = None;
        let mut reasons = vec![];
        if obs.writes.get(&form) == Some(&true) {
            reasons.push("The parsed field was explicitly encoded before storage.".into());
        }
        let local = obs.writes.keys().any(|w| w.body.file(program) == file && w.body != form.body);
        for (&writer, &nested) in &obs.writes {
            let other = writer.body.file(program);
            if obs.form_data.contains(&form) || writer.body == form.body {
                continue;
            }
            if other != file
                && (local
                    || !(program.imports.imports(file, other)
                        || program.imports.imports(other, file)
                        || (0..program.files.len()).any(|i| program.imports.imports(i, file) && program.imports.imports(i, other))))
            {
                continue;
            }
            selected.get_or_insert(writer);
            if nested || obs.hazards.contains(&other) {
                reasons.push("The form encoder may add another encoding layer.".into());
            }
        }
        let implicit = obs.form_data.contains(&form);
        if selected.is_none() && !implicit {
            if read.mode == SecondDecodeMode::None && !read.blocked {
                continue;
            }
            reasons.push("No paired form encoder establishes a single encoding layer.".into());
        }
        if read.blocked || obs.hazards.contains(&file) {
            reasons.push("A guard or conversion may restrict the decoded string.".into());
        }
        let decoder = label(program, form.body);
        let mut name = decoder.to_owned();
        let mut sites = vec![];
        let mut digests = BTreeMap::from([digest(program, file)]);
        if let Some(decode) = read.decode {
            sites.push(evidence(program, decode, "Decode the parsed value"));
            digests.extend([digest(program, decode.body.file(program))]);
        }
        sites.push(evidence(program, read.source, "Read the parsed form value"));
        if let Some(writer) = selected {
            name = format!("{}/{decoder}", label(program, writer.body));
            sites.push(evidence(program, writer, "Serialize the form"));
            digests.extend([digest(program, writer.body.file(program))]);
        }
        pairs.push(FormCodecPairIr {
            path: program.files[file].path.to_string(),
            name,
            source_digests: digests.into_iter().collect(),
            mode: read.mode,
            decoder: read.decoder,
            form_data: implicit,
            catches_uri_error: read.catches,
            sites,
            unknown_reasons: reasons,
        });
    }
    pairs
}

fn pattern(search: &Value, all: bool) -> Option<(String, bool)> {
    match search {
        Value::Literal(s) => Some((s.clone(), all)),
        Value::Regex(s, flags) if flags.chars().all(|c| matches!(c, 'g' | 'u')) && (!all || flags.contains('g')) => {
            let mut chars = s.chars();
            let mut token = String::new();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    let escaped = chars.next()?;
                    if escaped.is_ascii_alphanumeric() {
                        return None;
                    }
                    token.push(escaped);
                } else if "[]()*+?.|^${}".contains(c) {
                    return None;
                } else {
                    token.push(c);
                }
            }
            Some((token, flags.contains('g')))
        }
        _ => None,
    }
}

fn escaping(search: &Value, all: bool, replacement: &str) -> Option<Encoder> {
    use Encoder::*;
    let suffix = replacement.strip_prefix('\\')?;
    let (pattern, global, capture) = match search {
        Value::Regex(s, flags) if flags.chars().all(|f| f == 'g') && (!all || flags.contains('g')) => {
            let group = s.strip_prefix('(').and_then(|p| p.strip_suffix(')'));
            (group.unwrap_or(s), flags.contains('g'), group.is_some())
        }
        Value::Literal(s) if all => (if s == "\\" { r"\\" } else { s.as_str() }, true, false),
        _ => return Option::None,
    };
    let matched = suffix == "$&" || (capture && suffix == "$1");
    match pattern {
        r#"["\\]"# | r#"[\\"]"# | r#"[\"\\]"# | r#"[\\\"]"# if matched => {
            Some(if global { GlobalQuoteAndBackslash } else { NonGlobalQuoteAndBackslash })
        }
        "\"" | "\\\"" | "[\"]" if global && (matched || suffix == "\"") => Some(QuoteOnly),
        r"\\" | r"[\\]" if global && (matched || suffix == "\\") => Some(BackslashOnly),
        _ => Option::None,
    }
}

impl Trace<'_> {
    fn replace(&mut self, site: Site, recv: Value, search: &Value, replacement: &Value, all: bool) -> Value {
        let p = self.program;
        let pattern = pattern(search, all);
        if let Value::Substitution(i) = recv {
            let prior = &mut self.out.substitutions[i];
            if pattern.as_ref().is_none_or(|(needle, _)| needle == &prior.token || needle.chars().all(|c| "$&'a1/\"\\".contains(c))) {
                prior.unknown_reasons.push("A later substitution may change the emitted text.".into());
            }
        }
        let callback = matches!(replacement, Value::Function(_));
        let arg = match replacement {
            Value::Function(id) => self.visit(Body::Function(*id), &[Value::Unknown]),
            other => other.clone(),
        };
        if let Value::Literal(replacement) = arg {
            if !callback && let Some(escape) = escaping(search, all, &replacement) {
                return match recv {
                    Value::Quoted(Encoder::BackslashOnly) if escape == Encoder::QuoteOnly => {
                        Value::Quoted(Encoder::GlobalQuoteAndBackslash)
                    }
                    _ if domain(p, &recv) == Some(ValueDomain::PathString) => Value::Quoted(escape),
                    _ => Value::Unknown,
                };
            }
            if let Some((needle, global)) = pattern {
                return recv.transformed(PreTransform::Replace { needle, replacement, global, replacement_is_callback: callback });
            }
            return Value::Unknown;
        }
        if self.demand != Demand::Replacement {
            return Value::Unknown;
        }
        let (raw, pre_transforms) = match arg {
            Value::Transformed(raw, steps) => (*raw, steps),
            _ => (arg, vec![]),
        };
        let eager = matches!(raw, Value::Eager(_));
        let raw = if let Value::Eager(inner) = raw { *inner } else { raw };
        let (serialize, input_domain) = match raw {
            Value::Serialized(source, d) => (Some(source), d),
            _ if domain(p, &raw) == Some(ValueDomain::PathString) => (None, Some(ValueDomain::PathString)),
            _ => return Value::Unknown,
        };
        let mut reasons = vec![];
        if !matches!(recv, Value::Literal(_) | Value::Substitution(_) | Value::Transformed(..))
            && domain(p, &recv) != Some(ValueDomain::PathString)
        {
            reasons.push("The receiver is not a known string.".into());
        }
        if self.out.hazards.contains(&site.body.file(p)) {
            reasons.push("The standard string methods may have changed.".into());
        }
        if input_domain.is_none() {
            reasons.push("The replacement value has no proved string domain.".into());
        }
        let (token, global) = pattern.unwrap_or_else(|| {
            reasons.push("The pattern is outside literal substitution semantics.".into());
            ("<pattern>".into(), all)
        });
        let file = site.body.file(p);
        let kind = if callback {
            ReplacementKind::SafeCallback
        } else if !pre_transforms.is_empty() {
            ReplacementKind::TransformedString
        } else if eager {
            ReplacementKind::EagerFactoryCall
        } else {
            ReplacementKind::RawString
        };
        let (path, source_digest) = digest(p, file);
        let i = self.out.substitutions.len();
        self.out.substitutions.push(ReplaceTemplateCaseIr {
            path,
            source_digest,
            consumer_digest: None,
            serialize_digest: serialize.map(|s| digest(p, s.body.file(p))),
            token,
            host: recv.literal().unwrap_or_default().into(),
            global,
            kind,
            pre_transforms,
            domain: input_domain.unwrap_or(ValueDomain::PathString),
            serialized: serialize.is_some(),
            replace_site: evidence(p, site, "String replacement"),
            consumer_site: None,
            serialize_site: serialize.map(|s| evidence(p, s, "Serialize the input")),
            unknown_reasons: reasons,
        });
        Value::Substitution(i)
    }
}

pub(super) fn replacements(program: &Program) -> Vec<ReplaceTemplateCaseIr> {
    let mut obs = trace(program, Demand::Replacement);
    if obs.substitutions.is_empty() {
        return vec![];
    }
    let mut hosts = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        let Some(body) = &facts.initializer else { continue };
        if facts.kind != FileKind::Source {
            continue;
        }
        for (i, op) in body.ops.iter().enumerate() {
            let Op::LoadOuter { to, slot: Slot::Module(k) | Slot::Global(k) } = *op else { continue };
            let token = &facts.atoms[k as usize];
            let next = body.ops.get(i + 1);
            let host = if matches!(next, Some(Op::Copy { from, .. }) if *from == to) {
                i + 1
            } else if matches!(next, Some(Op::StoreOuter { from, .. }) if *from == to) {
                i
            } else {
                continue;
            };
            hosts.entry(token).or_insert(Site::new(Body::Module(file), host as u32));
        }
    }
    for case in &mut obs.substitutions {
        if case.host.is_empty() {
            if let Some(&site) = hosts.get(&case.token) {
                let s = span(program, site);
                let file = site.body.file(program);
                let path = &program.files[file].path;
                case.host = program.snapshot.text(path).and_then(|t| t.get(s.start as usize..s.end as usize)).unwrap_or_default().into();
                case.consumer_digest = Some(digest(program, file));
                case.consumer_site = Some(evidence(program, site, "Consume the placeholder"));
            } else {
                case.host = case.token.clone();
            }
        }
    }
    obs.substitutions
}

fn has_description(v: &Value) -> bool {
    matches!(v, Value::Text(_, parts) if parts.iter().any(|part| part.literal().is_some_and(|s| s.contains(";desc="))))
}

fn branch(p: &Program, v: &Value) -> Option<(Branch, Site)> {
    let Value::Text(site, parts) = v else { return None };
    let [prefix @ .., desc, Value::Literal(end)] = parts.as_slice() else { return None };
    if end != "\"" {
        return None;
    }
    let mut text = String::new();
    for piece in prefix {
        match piece {
            Value::Literal(s) => text.push_str(s),
            Value::Input(..) if text.is_empty() => text.push('m'),
            Value::Number | Value::Input(..) if text.ends_with(";dur=") => text.push_str("1.0"),
            _ => return None,
        }
    }
    let prefix = text.strip_suffix(";desc=\"")?.to_owned();
    let (name, duration) = match prefix.split_once(";dur=") {
        Some((name, dur)) if dur.parse::<f64>().ok()?.is_finite() => (name, true),
        _ => (prefix.as_str(), false),
    };
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_|~\x60".contains(&b)) {
        return None;
    }
    let encoder = match desc {
        Value::Quoted(encoder) => *encoder,
        _ if domain(p, desc) == Some(ValueDomain::PathString) => Encoder::None,
        _ => Encoder::Opaque,
    };
    let omit_empty = if let Body::Function(id) = site.body
        && let Some(cx) = Cx::new(p, &p.summaries, id)
    {
        observe::guards(&cx, site.op).iter().any(|g| g.holds && matches!(g.test, Test::Truthy) && g.on < Local::from(cx.body.params))
    } else {
        false
    };
    Some((Branch { encoder, with_duration: duration, omit_empty, prefix }, *site))
}

pub(super) fn metrics(program: &Program) -> Vec<Emitter> {
    let obs = trace(program, Demand::Metric);
    let mut emitters = vec![];
    let mut ordinals = BTreeMap::<FileId, usize>::new();
    for (sink, (value, enabled)) in obs.headers {
        let file = sink.body.file(program);
        let mut sources = vec![];
        let mut valid = enabled && !obs.hazards.contains(&file);
        if let Value::Joined(ref b) = value {
            for buffer in std::iter::once(b).chain(obs.aliases.get(b)) {
                valid &= !obs.invalid.contains(buffer);
                if let Some(items) = obs.buffers.get(buffer) {
                    sources.extend(items);
                }
            }
        } else {
            sources.push(&value);
        }
        let mut branches = vec![];
        for source in sources {
            if let Some(candidate) = branch(program, source) {
                branches.push(candidate);
            } else {
                valid = false;
            }
        }
        branches.sort_by_key(|(b, _)| b.with_duration);
        if !valid || branches.windows(2).any(|w| w[0].0.with_duration == w[1].0.with_duration) {
            branches.clear();
        }
        let mut sites: Vec<_> = branches.iter().map(|(_, site)| evidence(program, *site, "Serialize the metric description")).collect();
        sites.push(evidence(program, sink, "Write the HTTP header"));
        let path = &program.files[file].path;
        let source_digests = branches
            .iter()
            .map(|(_, site)| site.body.file(program))
            .chain([file])
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|id| digest(program, id))
            .collect();
        let ordinal = ordinals.entry(file).or_default();
        emitters.push(Emitter {
            id: format!("metric-quoting:{path}:{ordinal}"),
            source_digests,
            sites,
            branches: branches.into_iter().map(|(b, _)| b).collect(),
        });
        *ordinal += 1;
    }
    emitters
}

struct Invocation<'a> {
    site: Site,
    recv: &'a Value,
    inputs: &'a [Value],
    method: Option<&'a str>,
    global: Option<&'a str>,
    target: Option<ResolvedTarget<'a>>,
    callee: &'a Value,
    new: bool,
}

impl Invocation<'_> {
    fn arg(&self, index: usize) -> &Value {
        self.inputs.get(index).unwrap_or(&Value::Unknown)
    }
    fn namespace(&self) -> Option<&str> {
        if let Value::Global(name) = self.recv { Some(name) } else { None }
    }
    fn imported(&self) -> Option<(&str, &str)> {
        if let Some(ResolvedTarget::Imported { module, name, .. }) = self.target { Some((module, name)) } else { None }
    }
}

struct Pointer {
    owner: FunctionId,
    prefix: PrefixHandling,
    decode: EscapeDecodeMode,
    decode_site: Option<Site>,
    traversal: Option<Site>,
    fixed: bool,
    filters: bool,
    own: bool,
    falsy: bool,
    boolean: bool,
    rejects_boolean: bool,
    blocker: Option<&'static str>,
}

fn pointer_word(word: &Value) -> (&Value, EscapeDecodeMode) {
    use EscapeDecodeMode::*;
    let Value::Transformed(raw, steps) = word else { return (word, Missing) };
    let mut slash = None;
    let mut tilde = None;
    let mut all = true;
    for (i, step) in steps.iter().enumerate() {
        let (from, to, global) = match step {
            PreTransform::Replace { needle, replacement, global, .. } => (needle, replacement, *global),
            PreTransform::SplitJoin { needle, replacement } => (needle, replacement, true),
        };
        match (from.as_str(), to.as_str()) {
            ("~1", "/") => slash = Some(i),
            ("~0", "~") => tilde = Some(i),
            _ => continue,
        }
        all &= global;
    }
    (
        raw,
        match (slash, tilde) {
            (Some(s), Some(t)) if t < s => ReversedOrder,
            (Some(_), Some(_)) if !all => NonGlobal,
            (Some(_), Some(_)) => Rfc6901,
            (Some(_), None) => OnlySlash,
            (None, Some(_)) => OnlyTilde,
            _ => Missing,
        },
    )
}

fn has_literal(p: &Program, owner: Body, words: &[&str]) -> bool {
    let facts = &p.files[owner.file(p)];
    owner.flow(p).is_some_and(|body| {
        body.ops
            .iter()
            .any(|op| matches!(op, Op::Const { value: Const::String(a), .. } if words.contains(&facts.atoms[*a as usize].as_str())))
    })
}

impl Trace<'_> {
    fn block_pointer(&mut self, reason: &'static str) {
        for ptr in self.out.pointers.values_mut() {
            if self.stack.contains(&Body::Function(ptr.owner)) {
                ptr.blocker = Some(reason);
            }
        }
    }

    fn pointer_call(&mut self, c: &Invocation) -> Option<Value> {
        let site = c.site;
        let arg = c.arg(0);
        let (raw, mode) = pointer_word(c.recv);
        match (c.method, arg) {
            (Some("replace"), Value::Regex(pattern, _)) if c.arg(1).literal() == Some("") => match pattern.as_str() {
                "^#" => return Some(Value::Stripped(1)),
                r"^#\/" => return Some(Value::Stripped(2)),
                _ => {}
            },
            (Some("slice" | "substring" | "substr"), Value::Integer(n @ (1 | 2))) => {
                if let Value::Segments(_) = raw {
                    return Some(raw.clone());
                }
                let count = if let Value::Stripped(k) = raw { *k } else { 0 };
                return Some(Value::Stripped(count.saturating_add(*n as u8)));
            }
            (Some("split"), Value::Literal(s)) if s == "/" => {
                let owner = self.stack.iter().rev().copied().find(|&b| has_literal(self.program, b, &["#", "#/"])).unwrap_or(site.body);
                let Body::Function(id) = owner else { return None };
                let prefix = match raw {
                    Value::Stripped(2) => PrefixHandling::StripHashSlash,
                    Value::Stripped(_) => PrefixHandling::StripHash,
                    _ => PrefixHandling::StripHashOptional,
                };
                let before = mode != EscapeDecodeMode::Missing;
                self.out.pointers.insert(
                    site,
                    Pointer {
                        owner: id,
                        prefix,
                        decode: if before { EscapeDecodeMode::DecodeBeforeSplit } else { mode },
                        decode_site: before.then_some(site),
                        traversal: None,
                        fixed: false,
                        filters: false,
                        own: false,
                        falsy: false,
                        boolean: false,
                        rejects_boolean: false,
                        blocker: None,
                    },
                );
                return Some(Value::Segments(site));
            }
            (Some("filter"), _) if let Value::Segments(s) = raw => {
                let ptr = self.out.pointers.get_mut(s)?;
                if matches!(arg, Value::Global(name) if name == "Boolean") || matches!(arg, Value::Function(_)) {
                    ptr.filters = true;
                } else {
                    ptr.blocker = Some("opaque token filter");
                }
                return Some(raw.clone());
            }
            (Some("map" | "reduce" | "forEach"), Value::Function(id)) if let Value::Segments(s) = raw => {
                let token = Value::Token(*s, false);
                let args = if c.method == Some("reduce") { vec![c.arg(1).clone(), token] } else { vec![token] };
                let result = self.visit(Body::Function(*id), &args);
                if c.method == Some("map") {
                    let ptr = self.out.pointers.get_mut(s)?;
                    ptr.decode = pointer_word(&result).1;
                    ptr.decode_site = Some(site);
                    return Some(raw.clone());
                }
                return Some(result);
            }
            (Some("hasOwn"), _) if let Value::Token(s, _) = pointer_word(c.arg(1)).0 => {
                let ptr = self.out.pointers.get_mut(s)?;
                if c.namespace() == Some("Object") {
                    ptr.own = true;
                } else {
                    ptr.blocker = Some("unresolved own-property check");
                }
            }
            (Some("call"), _) if matches!(c.recv, Value::Method(base, key) if base == "Object" && key == "hasOwnProperty") => {
                if let Value::Token(s, _) = pointer_word(c.arg(1)).0 {
                    self.out.pointers.get_mut(s)?.own = true;
                }
            }
            (Some("replace" | "replaceAll"), _) if let Value::Token(s, _) = raw => {
                let ptr = self.out.pointers.get_mut(s)?;
                ptr.decode_site = Some(site);
                if matches!(arg, Value::Regex(p, f) if matches!(p.as_str(), "~[01]" | "~(0|1)" | "~([01])") && f.contains('g'))
                    && matches!(c.arg(1), Value::Function(_))
                {
                    ptr.decode = EscapeDecodeMode::Rfc6901;
                    return Some(raw.clone());
                }
            }
            _ => {}
        }
        if matches!(c.global, Some("decodeURI" | "decodeURIComponent" | "Number" | "parseInt"))
            && matches!(arg, Value::Token(..) | Value::Transformed(..))
        {
            self.block_pointer("URI decoding or numeric array indexing outside local pointer scope");
            return Some(arg.clone());
        }
        if c.method.is_none()
            && c.global.is_none()
            && let Value::Token(s, _) = pointer_word(arg).0
        {
            self.out.pointers.get_mut(s)?.blocker = Some("opaque segment decoder");
            return Some(arg.clone());
        }
        None
    }

    fn child(&mut self, site: Site, base: &Value, key: &Value) -> Value {
        let (raw, decode) = pointer_word(key);
        let Value::Token(split, fixed) = raw else { return Value::Unknown };
        if matches!(base, Value::Segments(_)) {
            return Value::Unknown;
        }
        let ptr = self.out.pointers.get_mut(split).unwrap();
        ptr.fixed = *fixed;
        ptr.traversal = Some(site);
        if decode != EscapeDecodeMode::Missing {
            ptr.decode = decode;
        }
        Value::Child(*split)
    }

    fn pointer_test(&mut self, v: &Value, test: &Test, file: FileId, negative: &Term) {
        if let Value::Child(s) = v {
            let ptr = self.out.pointers.get_mut(s).unwrap();
            match test {
                Test::Truthy if matches!(negative, Term::Throw(_) | Term::Return(_)) => ptr.falsy = true,
                Test::TypeOf(a) if self.program.files[file].atoms[*a as usize] == "boolean" => ptr.boolean = true,
                Test::TypeOf(a)
                    if self.program.files[file].atoms[*a as usize] == "object" && matches!(negative, Term::Throw(_)) && !ptr.boolean =>
                {
                    ptr.rejects_boolean = true
                }
                _ => {}
            }
        }
        if let (Value::Token(s, false), Test::Truthy, Term::Goto(_)) = (v, test, negative) {
            self.out.pointers.get_mut(s).unwrap().filters = true;
        }
    }
}

fn member(p: &Program, owner: Body, keys: &[&str]) -> bool {
    let facts = &p.files[owner.file(p)];
    owner.flow(p).is_some_and(|body| {
        body.ops.iter().any(|op| matches!(op, Op::Load { key: Key::Static(a), .. } if keys.contains(&facts.atoms[*a as usize].as_str())))
    })
}

fn pointer_doc(p: &Program, id: FunctionId) -> Option<String> {
    // Only the declaration's attached documentation can opt into the empty-key extension.
    let f = &p.files[p.calls.functions[id].0];
    let text = p.snapshot.text(&f.path)?;
    let before = text.get(..p.function(id).span.start as usize)?.trim_end();
    let before = before.strip_suffix("export").unwrap_or(before).trim_end();
    let (_, doc) = before.strip_suffix("*/")?.rsplit_once("/*")?;
    (!doc.contains("*/")).then(|| doc.to_ascii_lowercase())
}

pub(super) fn pointer(program: &Program) -> Vec<PointerResolverIr> {
    let obs = trace(program, Demand::Pointer);
    if obs.pointers.is_empty() {
        return vec![];
    }
    let mut callers = BTreeMap::new();
    for (id, targets) in program.calls.targets.iter().enumerate() {
        let owner = Body::Function(id);
        if !targets.is_empty() && member(program, owner, &["$ref"]) {
            for target in targets.iter().flatten() {
                callers.insert(*target, id);
            }
        }
    }
    let mut result = vec![];
    for (split, ptr) in obs.pointers {
        let Some(step) = ptr.traversal else { continue };
        let owner = Body::Function(ptr.owner);
        let file = owner.file(program);
        let f = program.function(ptr.owner);
        let doc = pointer_doc(program, ptr.owner).unwrap_or_default();
        let rfc = doc.contains("rfc 6901") || doc.contains("rfc6901");
        let defs = has_literal(program, owner, &["$defs", "definitions"]);
        let schema = defs || ptr.boolean || callers.contains_key(&ptr.owner);
        if !schema && ptr.decode == EscapeDecodeMode::Missing && ptr.blocker.is_none() && !rfc && !doc.contains("json pointer") {
            continue;
        }
        if !has_literal(program, owner, &["#", "#/"]) && matches!(ptr.prefix, PrefixHandling::StripHashOptional) && !rfc && !schema {
            continue;
        }
        let caller = callers.get(&ptr.owner).and_then(|&id| {
            let body = Body::Function(id);
            let at = body.flow(program)?.ops.iter().position(
                |op| matches!(op, Op::Call { callee: CalleeRef::Site(i), .. } if program.calls.targets[id][*i as usize] == Some(ptr.owner)),
            )?;
            let calls = &program.function(id).calls;
            Some(CallerEvidence {
                path: program.files[body.file(program)].path.to_string(),
                fn_name: label(program, body).into(),
                reads_dollar_ref: true,
                converts_result: program.calls.targets[id].contains(&Some(id)),
                caches_by_ref: calls.iter().any(|c| c.name == "set") && calls.iter().any(|c| matches!(c.name.as_str(), "has" | "get")),
                site: evidence(program, Site::new(body, at as u32), "Resolve the referenced schema"),
            })
        });
        let traversal = if ptr.fixed {
            TraversalMode::FixedDefLookup { rejects_falsy_leaf: ptr.falsy, restricts_to_defs_key: defs }
        } else {
            TraversalMode::FullLoop { accepts_falsy_leaf: !ptr.falsy, checks_own_property: ptr.own }
        };
        let terminal = if schema || ptr.rejects_boolean {
            TerminalContract::JsonSchema { validates_schema_terminal: ptr.boolean, rejects_boolean_terminal: ptr.rejects_boolean }
        } else {
            TerminalContract::AnyJsonValue
        };
        let mut unknown_reasons = Vec::new();
        if let Some(reason) = ptr.blocker {
            unknown_reasons.push(reason.into());
        }
        if member(program, owner, &["$dynamicAnchor", "$dynamicRef"])
            || callers.get(&ptr.owner).is_some_and(|&id| member(program, Body::Function(id), &["$dynamicAnchor", "$dynamicRef"]))
            || owner.flow(program).is_some_and(|body| {
                body.ops.iter().any(
                    |op| matches!(op, Op::Call { callee: CalleeRef::Global(a), .. } if program.files[file].atoms[*a as usize] == "URL"),
                )
            })
            || obs.hazards.contains(&file)
        {
            unknown_reasons.push("Remote, dynamic or modified pointer semantics".into());
        }
        let (path, source_digest) = digest(program, file);
        result.push(PointerResolverIr {
            path,
            source_digest,
            fn_name: f.label().into(),
            site: evidence(program, split, "Split the local JSON Pointer"),
            decode_site: ptr.decode_site.map(|s| evidence(program, s, ptr.decode.label())),
            traversal_site: Some(evidence(program, step, traversal.label())),
            terminal_site: None,
            caller,
            prefix: ptr.prefix,
            empty_tokens: if ptr.filters { EmptyTokenMode::FilterEmpty } else { EmptyTokenMode::PreserveEmpty },
            decode: ptr.decode,
            traversal,
            terminal,
            explicit_empty_key_contract: ["empty key", "empty token", "empty-string key", "empty segment"].iter().any(|s| doc.contains(s))
                || rfc && ["strict", "full", "empty"].iter().any(|s| doc.contains(s)),
            unknown_reasons,
        });
    }
    result
}

fn enclosing_class(p: &Program, mut id: FunctionId) -> Option<&str> {
    loop {
        let f = p.function(id);
        if let Some(name) = &f.class {
            return Some(name);
        }
        id = p.functions_of(p.calls.functions[id].0).start + f.parent?;
    }
}

#[derive(Default, Clone)]
struct Walk {
    strings: Option<(Site, &'static str)>,
    symbols: Option<Site>,
    copy: Option<(Site, &'static str)>,
    fresh: bool,
    descriptors: bool,
    recursive: bool,
    policy: bool,
    masked: bool,
    omit: bool,
    strip: bool,
    enumerable: bool,
    insensitive: bool,
    dotted: bool,
    weak: bool,
    context: bool,
}

impl Walk {
    fn absorb(&mut self, other: Self) {
        self.strings = self.strings.or(other.strings);
        self.symbols = self.symbols.or(other.symbols);
        self.copy = self.copy.or(other.copy);
        self.fresh |= other.fresh;
        self.descriptors |= other.descriptors;
        self.recursive |= other.recursive;
        self.policy |= other.policy;
        self.masked |= other.masked;
        self.omit |= other.omit;
        self.strip |= other.strip;
        self.enumerable |= other.enumerable;
        self.insensitive |= other.insensitive;
        self.dotted |= other.dotted;
        self.weak |= other.weak;
        self.context |= other.context;
    }

    fn model(&self, op: &str) -> RedactorModel {
        let (copy_strategy, clone_op) = if let Some((_, kind)) = self.copy {
            (
                CopyStrategy::PreservesSymbols {
                    identity_when_unchanged: false,
                    plain_preserves_enum_symbols: true,
                    non_plain_preserves_enum_symbols: true,
                    non_plain_preserves_non_enum_symbols: self.descriptors,
                },
                kind,
            )
        } else if self.fresh {
            (CopyStrategy::FreshStringOnly { identity_when_unchanged: false }, "fresh string-only object clone")
        } else {
            (CopyStrategy::InPlaceMutation, "in-place mutation")
        };
        let traversal_op = if self.strip {
            format!("{op} + delete own symbols")
        } else if self.symbols.is_none() {
            format!("{op} (string keys only)")
        } else if op == "Reflect.ownKeys" {
            op.into()
        } else {
            format!("{op} + Object.getOwnPropertySymbols")
        };
        RedactorModel {
            walks_string_keys: true,
            walks_enum_symbols: self.symbols.is_some() && !self.strip,
            filters_enum_symbols: self.enumerable,
            strips_symbols: self.strip,
            copy_strategy,
            omits_matched: self.omit && !self.masked,
            case_insensitive: self.insensitive,
            supports_dotted_paths: self.dotted,
            visited_cache: if self.context {
                VisitedCacheKind::ContextKeyed
            } else if self.weak {
                VisitedCacheKind::IdentityOnly
            } else {
                VisitedCacheKind::None
            },
            traversal_op,
            clone_op: clone_op.into(),
        }
    }
}

#[derive(Default)]
struct Logs {
    walks: Vec<Walk>,
    members: BTreeMap<(FileId, String, String), Value>,
    redactors: BTreeMap<Site, Walk>,
    sinks: BTreeMap<(Site, Site), FormatterSinkIr>,
    blockers: BTreeMap<FileId, OpaqueBlocker>,
}

fn log_site(p: &Program, site: Site, label: &str) -> StudySite {
    // Log arguments may contain the very values the redactor is supposed to hide.
    let s = span(p, site);
    StudySite {
        path: p.files[site.body.file(p)].path.to_string(),
        line: s.line,
        column: s.column,
        label: label.into(),
        excerpt: label.into(),
    }
}

impl Logs {
    fn walk(&mut self) -> &mut Walk {
        self.walks.last_mut().unwrap()
    }

    fn observe(&mut self, p: &Program, site: Site, op: &Op, locals: &[Value]) {
        let w = self.walk();
        match *op {
            Op::Binary { op: BinOp::Eq | BinOp::StrictEq | BinOp::NotEq | BinOp::StrictNotEq, a, b, .. }
                if matches!(locals[a as usize], Value::Key(..)) || matches!(locals[b as usize], Value::Key(..)) =>
            {
                w.policy = true
            }
            Op::Spread { shallow: true, .. } => w.copy = Some((site, "{ ...obj }")),
            Op::Delete { key: Key::Dynamic(k), .. } => match locals[k as usize] {
                Value::Key(_, true) => w.strip = true,
                Value::Key(_, false) => w.omit = true,
                _ => {}
            },
            Op::Store { base, key: Key::Dynamic(k), from } if matches!(locals[k as usize], Value::Key(..)) => {
                w.fresh |= matches!(locals[base as usize], Value::Object(_));
                w.masked |= matches!(locals[from as usize], Value::Literal(_) | Value::Input(..) | Value::Null);
            }
            Op::Copy { from, .. } if matches!(locals[from as usize], Value::Literal(_) | Value::Null) && w.policy => w.masked = true,
            Op::Const { value: Const::String(a), .. } => {
                let literal = &p.files[site.body.file(p)].atoms[a as usize];
                if literal == "nodejs.util.inspect.custom" {
                    self.block(
                        p,
                        site,
                        OpaqueBlockerKind::CustomInspectHook,
                        "Custom util.inspect.custom hook can replace the rendered value",
                    );
                }
            }
            _ => {}
        }
    }

    fn block(&mut self, p: &Program, site: Site, kind: OpaqueBlockerKind, detail: &str) {
        self.blockers.insert(site.body.file(p), OpaqueBlocker { kind, site: log_site(p, site, detail), detail: detail.into() });
    }

    fn test(&mut self, on: &Value, test: &Test, locals: &[Value], then: &Term) {
        if let Test::Eq { other, .. } = test
            && (matches!(on, Value::Key(..)) || matches!(locals[*other as usize], Value::Key(..)))
        {
            self.walk().policy = true;
            if matches!(then, Term::Goto(_)) {
                self.walk().omit = true;
            }
        }
    }

    fn iterate(&mut self, site: Site, of: Value, keys: bool) -> Value {
        if keys {
            self.walk().strings = Some((site, "for..in"));
            return Value::Key(site, false);
        }
        match of {
            Value::Keys(source, symbols) => {
                if symbols {
                    self.walk().symbols = Some(source);
                }
                Value::Key(source, symbols)
            }
            Value::Clean(_) => of,
            _ => Value::Unknown,
        }
    }

    fn finish(&mut self, result: Value) -> Value {
        let walk = self.walks.pop().unwrap();
        if let Some((site, _)) = walk.strings
            && walk.policy
            && (walk.masked || walk.omit)
            && walk.recursive
        {
            let mut model = walk;
            for ancestor in self.walks.iter().rev() {
                model.weak |= ancestor.weak;
                model.dotted |= ancestor.dotted;
                model.context |= ancestor.context;
            }
            self.redactors.insert(site, model);
            return Value::Clean(site);
        }
        if let Some(parent) = self.walks.last_mut() {
            parent.absorb(walk);
        }
        result
    }
}

impl Trace<'_> {
    fn log_call(&mut self, c: &Invocation) -> Value {
        let p = self.program;
        let arg = c.arg(0);
        let site = c.site;
        if let (Value::Instance(file, class), Some(key)) = (c.recv, c.method)
            && let Some(Value::Function(id)) = self.out.logs.members.get(&(*file, class.clone(), key.into()))
        {
            return self.visit(Body::Function(*id), c.inputs);
        }
        if c.new {
            if c.global == Some("WeakMap") {
                self.out.logs.walk().weak = true;
            }
            if c.global == Some("Proxy") {
                self.out.logs.block(p, site, OpaqueBlockerKind::OpaqueProxy, "Proxy traps can change formatter traversal");
            }
            if matches!(arg, Value::Clean(_)) {
                return arg.clone();
            }
        }
        let ns = c.namespace();
        let kind = match (ns, c.method) {
            _ if matches!(c.imported(), Some(("util" | "node:util", "inspect"))) => Some(FormatterKind::UtilInspect),
            (Some("console"), Some("log" | "info" | "warn" | "error" | "debug" | "dir")) => Some(FormatterKind::ConsoleLog),
            (Some("JSON"), Some("stringify")) => Some(FormatterKind::JsonStringify),
            (Some("Reflect"), Some("ownKeys")) | (Some("Object"), Some("getOwnPropertySymbols")) if matches!(arg, Value::Clean(_)) => {
                Some(FormatterKind::SymbolKeys)
            }
            _ => None,
        };
        if let Some(kind) = kind {
            if kind == FormatterKind::JsonStringify && !matches!(arg, Value::Clean(_)) {
                self.out.logs.walk().context = true;
            }
            for value in c.inputs {
                let Value::Clean(redactor) = value else { continue };
                let mut depth = (kind != FormatterKind::JsonStringify).then_some(2);
                let mut show_hidden = false;
                if let Value::Object(options) = c.arg(1) {
                    show_hidden = self.fields.get(&(*options, "showHidden".into())) == Some(&Value::Flag(true));
                    match self.fields.get(&(*options, "depth".into())) {
                        Some(Value::Integer(n)) if *n >= 0 => depth = Some(*n as usize),
                        Some(Value::Null) => depth = None,
                        Some(Value::Global(n)) if n == "Infinity" => depth = None,
                        Some(_) => self.out.logs.block(p, site, OpaqueBlockerKind::UnresolvedInspectDepth, "Unresolved inspect depth"),
                        _ => {}
                    }
                }
                self.out
                    .logs
                    .sinks
                    .insert((*redactor, site), FormatterSinkIr { kind, show_hidden, depth, site: log_site(p, site, kind.label()) });
            }
            return Value::Unknown;
        }
        let walk = self.out.logs.walk();
        match (ns, c.method) {
            (Some("Object"), Some("keys" | "entries" | "getOwnPropertyNames")) | (Some("Reflect"), Some("ownKeys")) => {
                let op = match c.method {
                    Some("ownKeys") => "Reflect.ownKeys",
                    Some("entries") => "Object.entries",
                    Some("getOwnPropertyNames") => "Object.getOwnPropertyNames",
                    _ => "Object.keys",
                };
                walk.strings = Some((site, op));
                if ns == Some("Reflect") {
                    walk.symbols = Some(site);
                }
                return Value::Keys(site, false);
            }
            (Some("Object"), Some("getOwnPropertySymbols")) => return Value::Keys(site, true),
            (Some("Object"), Some("assign")) => walk.copy = Some((site, "Object.assign")),
            (Some("Object"), Some("getOwnPropertyDescriptors")) => {
                walk.descriptors = true;
                walk.copy = Some((site, "Object.getOwnPropertyDescriptors"));
            }
            (_, Some("has" | "includes" | "test")) if matches!(arg, Value::Key(..)) => walk.policy = true,
            (_, Some("toLowerCase" | "toLocaleLowerCase")) => {
                walk.insensitive = true;
                return c.recv.clone();
            }
            (_, Some("split")) if arg.literal() == Some(".") => walk.dotted = true,
            (_, Some("propertyIsEnumerable")) => walk.enumerable = true,
            (_, Some("call")) if matches!(c.recv, Value::Method(_, key) if key == "propertyIsEnumerable") => walk.enumerable = true,
            (_, Some("map" | "forEach" | "flatMap" | "filter" | "some")) if let Value::Function(id) = arg => {
                let item = self.out.logs.iterate(site, c.recv.clone(), false);
                let result = self.visit(Body::Function(*id), &[item]);
                if c.method == Some("filter") {
                    return c.recv.clone();
                }
                return result;
            }
            _ => {}
        }
        Value::Unknown
    }
}

pub(super) fn redaction(p: &Program) -> Vec<RedactionPairIr> {
    let obs = trace(p, Demand::Redaction);
    let logs = obs.logs;
    let mut pairs = Vec::new();
    for (&(source, sink), formatter) in &logs.sinks {
        if obs.hazards.contains(&source.body.file(p)) || obs.hazards.contains(&sink.body.file(p)) {
            continue;
        }
        let walk = &logs.redactors[&source];
        let (_, op) = walk.strings.unwrap();
        let sibling = logs.sinks.iter().find(|((r, s), f)| *r == source && s.body == sink.body && f.kind != formatter.kind);
        if formatter.kind == FormatterKind::JsonStringify && sibling.is_some() {
            continue;
        }
        let json = sibling.filter(|(_, f)| f.kind == FormatterKind::JsonStringify).map(|(_, f)| f.site.clone());
        let (redactor_path, redactor_digest) = digest(p, source.body.file(p));
        let (sink_path, sink_digest) = digest(p, sink.body.file(p));
        let redactor_name = label(p, source.body).to_string();
        let consumer_name = label(p, sink.body).to_string();
        let id_key = format!("{redactor_path}::{redactor_name}->{sink_path}::{consumer_name}");
        let traversal_site = log_site(p, source, op);
        pairs.push(RedactionPairIr {
            id_key,
            redactor_path,
            redactor_digest,
            redactor_name,
            sink_path,
            sink_digest,
            consumer_name,
            model: walk.model(op),
            primary_sink: formatter.clone(),
            has_json_sibling: json.is_some(),
            json_sibling_site: json,
            redactor_decl_site: traversal_site.clone(),
            traversal_site,
            symbol_traversal_site: walk.symbols.map(|s| log_site(p, s, "Visit symbol keys")),
            clone_site: walk.copy.map(|(s, label)| log_site(p, s, label)),
            policy_site: None,
            opaque_blocker: logs.blockers.get(&sink.body.file(p)).or_else(|| logs.blockers.get(&source.body.file(p))).cloned(),
        });
    }
    pairs
}

fn inline_map(text: &str) -> Option<ExplicitSourceMapIr> {
    use base64::{Engine as _, engine::general_purpose::STANDARD};
    let (_, url) = text.split_once("sourceMappingURL=data:application/json;")?;
    let encoded = url.split_once("base64,")?.1.split_whitespace().next()?;
    let json: serde_json::Value = serde_json::from_slice(&STANDARD.decode(encoded).ok()?).ok()?;
    if json["version"].as_u64()? != 3 {
        return None;
    }
    let mappings = json["mappings"].as_str()?.to_owned();
    let mut sources: Vec<_> = json["sources"].as_array().into_iter().flatten().filter_map(|s| s.as_str().map(str::to_owned)).collect();
    if sources.is_empty() {
        sources.push("source.ts".into());
    }
    Some(ExplicitSourceMapIr::Vlq { sources, mappings })
}

fn coordinate(v: &Value) -> CoordExpr {
    match v {
        Value::Input(id, i) => CoordExpr::Input(*id, *i),
        Value::Coordinate(expr) => *expr.clone(),
        Value::Integer(n) => CoordExpr::Const(*n),
        _ => CoordExpr::Opaque("unmodeled coordinate expression".into()),
    }
}

fn arithmetic(site: Site, op: BinOp, a: Value, b: Value) -> Value {
    if let (Value::Integer(x), Value::Integer(y)) = (&a, &b) {
        return Value::Integer(if op == BinOp::Add { x.saturating_add(*y) } else { x.saturating_sub(*y) });
    }
    if op == BinOp::Add
        && (matches!(a, Value::Literal(_) | Value::Text(..))
            || matches!(b, Value::Literal(_) | Value::Text(..))
            || matches!((&a, &b), (Value::Input(..), Value::Input(..))))
    {
        return Value::concat(site, [a, b]);
    }
    let (a, b) = (Box::new(coordinate(&a)), Box::new(coordinate(&b)));
    Value::Coordinate(Box::new(if op == BinOp::Add { CoordExpr::Add(a, b) } else { CoordExpr::Sub(a, b) }))
}

fn conditional(cx: Option<&Cx>, site: Site, locals: &[Value], to: Local, next: Value) -> Value {
    use crate::model::Cmp;
    let Some(cx) = cx else { return next };
    for guard in observe::guards(cx, site.op).into_iter().rev() {
        let (op, other) = match guard.test {
            Test::Eq { other, .. } => (CmpOp::Eq, *other),
            Test::Compare(cmp, other) => (
                match cmp {
                    Cmp::Lt => CmpOp::Lt,
                    Cmp::Le => CmpOp::Le,
                    Cmp::Gt => CmpOp::Gt,
                    Cmp::Ge => CmpOp::Ge,
                },
                *other,
            ),
            _ => continue,
        };
        let expr = |v: &Value| Box::new(coordinate(v));
        let old = &locals[to as usize];
        let (yes, no) = if guard.holds { (&next, old) } else { (old, &next) };
        return Value::Coordinate(Box::new(CoordExpr::Cond {
            lhs: expr(&locals[guard.on as usize]),
            op,
            rhs: expr(&locals[other as usize]),
            then_branch: expr(yes),
            else_branch: expr(no),
        }));
    }
    next
}

fn bind_coordinates(expr: &mut CoordExpr, slots: &mut Vec<CoordExpr>) {
    use CoordExpr::*;
    match expr {
        Input(..) | Field(_) => {
            let slot = expr.clone();
            if !slots.contains(&slot) {
                slots.push(slot.clone());
            }
            *expr = match slots.iter().position(|s| *s == slot) {
                Some(0) => StackLine,
                Some(1) => StackCol,
                _ => Opaque("additional dynamic coordinate input".into()),
            };
        }
        Add(a, b) | Sub(a, b) | Min(a, b) | Max(a, b) => {
            bind_coordinates(a, slots);
            bind_coordinates(b, slots);
        }
        Cond { lhs, rhs, then_branch, else_branch, .. } => {
            for part in [lhs, rhs, then_branch, else_branch] {
                bind_coordinates(part, slots);
            }
        }
        _ => {}
    }
}

fn segment_lookup(p: &Program, id: FunctionId) -> Option<LookupApiKind> {
    let body = Body::Function(id).flow(p)?;
    if body.params < 3 || !body.ops.iter().any(|op| matches!(op, Op::Iterate { .. })) {
        return None;
    }
    let glb = body.blocks.iter().any(|b| matches!(b.term, Term::Branch { test: Test::Compare(crate::model::Cmp::Le, 2), .. }));
    if !glb || !body.ops.iter().any(|op| matches!(op, Op::Load { key: Key::Dynamic(_), .. })) {
        return None;
    }
    let line_one_based = body.ops.iter().any(|op| matches!(op, Op::Binary { a: 1, op: BinOp::Sub, .. }));
    Some(LookupApiKind::CustomSegmentLookup { line_one_based, col_one_based: false })
}

impl Trace<'_> {
    fn map_call(&mut self, c: &Invocation) -> Value {
        let first = c.arg(0);
        let site = c.site;
        if matches!(c.global, Some("Number" | "parseInt" | "parseFloat")) {
            return first.clone();
        }
        if let Some(("node:vm" | "vm", name)) = c.imported() {
            let kind = match name {
                "Script" | "runInThisContext" | "runInNewContext" | "runInContext" => EvalSinkKind::VmScript,
                "compileFunction" => EvalSinkKind::VmCompileFunction,
                _ => return Value::Unknown,
            };
            self.wrapper(site, kind, first);
        }
        if matches!(c.imported(), Some((_, "originalPositionFor")))
            || c.method == Some("originalPositionFor")
            || c.global == Some("originalPositionFor")
        {
            self.mapping(site, LookupApiKind::OriginalPositionFor, c.inputs);
        } else if c.method == Some("findEntry") {
            self.mapping(site, LookupApiKind::FindEntry, c.inputs);
        }
        match (c.namespace(), c.method) {
            (Some("Object"), Some("getPrototypeOf")) if let Value::Function(id) = first => {
                return Value::Prototype(if self.program.function(*id).is_async {
                    EvalSinkKind::AsyncFunction
                } else {
                    EvalSinkKind::Function
                });
            }
            (Some("Math"), Some(which @ ("max" | "min"))) => {
                let a = Box::new(coordinate(first));
                let b = Box::new(coordinate(c.arg(1)));
                return Value::Coordinate(Box::new(if which == "max" { CoordExpr::Max(a, b) } else { CoordExpr::Min(a, b) }));
            }
            (_, Some("map" | "forEach" | "replace" | "replaceAll")) if let Some(Value::Function(id)) = c.inputs.last() => {
                return self.visit(Body::Function(*id), &[]);
            }
            (_, Some("split")) if let Some(sep) = first.literal() => return Value::Split(Box::new(c.recv.clone()), sep.into()),
            (_, Some("toString")) if c.recv.literal().is_some() => return c.recv.clone(),
            (_, Some("indexOf"))
                if let (Some(s), Some(needle)) = (c.recv.literal(), first.literal())
                    && let Some(i) = s.find(needle) =>
            {
                return Value::Integer(i as i64);
            }
            (_, Some("slice"))
                if let (Some(s), Value::Integer(0), Value::Integer(end)) = (c.recv.literal(), first, c.arg(1))
                    && let Some(prefix) = s.get(..*end as usize) =>
            {
                return Value::Literal(prefix.into());
            }
            _ => {}
        }
        let kind = match (c.global, c.callee) {
            (Some("Function"), _) => EvalSinkKind::Function,
            (Some("eval"), _) => EvalSinkKind::DirectEval,
            (_, Value::Host(kind)) => *kind,
            _ => return Value::Unknown,
        };
        let Some(code) = c.inputs.last() else { return Value::Unknown };
        if let Value::Literal(text) = code {
            return Value::Literal(format!("{}{text}", "\n".repeat(kind.host_extra_lines())));
        }
        self.wrapper(site, kind, code);
        Value::Unknown
    }

    fn wrapper(&mut self, site: Site, kind: EvalSinkKind, code: &Value) {
        let p = self.program;
        let file = site.body.file(p);
        let parts = match code {
            Value::Text(_, parts) => parts.as_slice(),
            Value::Input(..) => std::slice::from_ref(code),
            _ => return,
        };
        let Some(source) = parts.iter().rposition(|v| matches!(v, Value::Input(..))) else { return };
        let (path, source_digest) = digest(p, file);
        let name = label(p, site.body).to_string();
        let eval_site = evidence(p, site, kind.label());
        let prefix_pieces = parts[..source]
            .iter()
            .map(|piece| match piece {
                Value::Literal(value) => PrefixPieceIr::Literal { value: value.clone(), site: evidence(p, site, "Wrapper prefix") },
                _ => PrefixPieceIr::Dynamic { reason: "dynamic wrapper prefix".into(), site: eval_site.clone() },
            })
            .collect();
        let calibration = self.out.calibration.get(&file);
        let calibration_site = calibration.map(|(at, _)| evidence(p, *at, "Measure the wrapper line offset"));
        let advertised_line_offset = calibration.map(|(at, value)| AdvertisedOffsetIr::Const {
            value: *value,
            from_calibration: true,
            site: evidence(p, *at, "Calibrated line offset"),
        });
        let unmodeled = if let Body::Function(id) = site.body
            && let Some(class) = p.function(id).class.as_deref()
        {
            p.files[file].class_states.iter().any(|state| state.anchor == class && !state.fields.is_empty()) && calibration.is_none()
        } else {
            false
        };
        self.out.maps.evaluators.push(WrapperEvaluatorIr {
            key: format!("{path}::{name}:{}", site.op),
            path,
            source_digest,
            name,
            sink_kind: kind,
            prefix_pieces,
            has_explicit_prefix: source > 0,
            advertised_line_offset,
            advertised_col_offset: None,
            explicit_maps: parts.iter().filter_map(Value::literal).filter_map(inline_map).collect(),
            eval_site,
            calibration_site,
            opaque_reason: (unmodeled || self.out.hazards.contains(&file)).then(|| "unmodeled wrapper or class field calibration".into()),
        });
    }

    fn explicit_map(&self, value: &Value) -> Option<ExplicitSourceMapIr> {
        let Value::Object(s) = value else { return None };
        let field = |key: &str| self.fields.get(&(*s, key.into()));
        if field("version") != Some(&Value::Integer(3)) {
            return None;
        }
        let mappings = field("mappings")?.literal()?.to_string();
        let mut sources = Vec::new();
        if let Some(Value::Buffer(b)) = field("sources")
            && let Some(items) = self.out.buffers.get(b)
        {
            sources.extend(items.iter().filter_map(|v| v.literal().map(str::to_string)));
        }
        if sources.is_empty() {
            sources.push("source.ts".into());
        }
        Some(ExplicitSourceMapIr::Vlq { sources, mappings })
    }

    fn mapping(&mut self, site: Site, kind: LookupApiKind, inputs: &[Value]) {
        let p = self.program;
        let file = site.body.file(p);
        let (line, col) = match (kind, inputs) {
            (LookupApiKind::OriginalPositionFor, [.., Value::Object(s)]) => {
                let Some(line) = self.fields.get(&(*s, "line".into())) else { return };
                let Some(col) = self.fields.get(&(*s, "column".into())) else { return };
                (line, col)
            }
            (LookupApiKind::FindEntry, [line, col, ..]) | (LookupApiKind::CustomSegmentLookup { .. }, [_, line, col, ..]) => (line, col),
            _ => return,
        };
        let (mut line_expr, mut col_expr) = (coordinate(line), coordinate(col));
        let mut slots = vec![];
        bind_coordinates(&mut line_expr, &mut slots);
        bind_coordinates(&mut col_expr, &mut slots);
        let (path, source_digest) = digest(p, file);
        let name = label(p, site.body).to_string();
        let linked_evaluator_paths = p.imports.of(file).map(|(_, target, _)| p.files[target].path.to_string()).collect();
        self.out.maps.rewriters.push(StackRewriterIr {
            key: format!("{path}::{name}:{}", site.op),
            path,
            source_digest,
            name,
            lookup_kind: kind,
            line_expr,
            col_expr,
            linked_evaluator_paths,
            explicit_maps: inputs.iter().filter_map(|v| self.explicit_map(v)).collect(),
            rewriter_site: evidence(p, site, "Map generated coordinates"),
            lookup_site: evidence(p, site, kind.label()),
            offset_site: None,
            opaque_reason: (slots.len() != 2).then(|| "unmodeled stack coordinate inputs".into()),
        });
    }
}

pub(super) fn sourcemaps(p: &Program) -> SourcemapProgramIr {
    let mut maps = trace(p, Demand::Sourcemap).maps;
    // A linked helper can be reached from several roots with the same contract.
    let mut evaluators = BTreeSet::new();
    maps.evaluators.retain(|ev| {
        evaluators.insert((
            ev.path.clone(),
            ev.eval_site.line,
            ev.eval_site.column,
            ev.prefix_pieces
                .iter()
                .map(|piece| match piece {
                    PrefixPieceIr::Literal { value, .. } => Some(value.clone()),
                    _ => None,
                })
                .collect::<Vec<_>>(),
        ))
    });
    let mut rewrites = BTreeSet::new();
    maps.rewriters.retain(|rw| {
        rewrites.insert((
            rw.path.clone(),
            rw.lookup_site.line,
            rw.lookup_site.column,
            rw.line_expr.clone(),
            rw.col_expr.clone(),
            rw.explicit_maps.clone(),
        ))
    });
    maps
}

fn package(p: &Program, file: FileId) -> String {
    p.workspace.package_of(&p.files[file].path).map_or_else(String::new, |pkg| pkg.dir.clone())
}

fn branch_value(body: &FlowBody, locals: &[Value], on: Local, test: &Test, binary: impl Fn(BinOp, &Value, &Value) -> Value) -> Value {
    let value = &locals[on as usize];
    let (op, other) = match *test {
        Test::Truthy => return value.clone(),
        Test::Call(at) => return body.ops[at as usize].defines().map_or(Value::Unknown, |i| locals[i as usize].clone()),
        Test::Eq { other, .. } => (BinOp::Eq, other),
        Test::Compare(cmp, other) => (
            match cmp {
                Cmp::Lt => BinOp::Lt,
                Cmp::Le => BinOp::Le,
                Cmp::Gt => BinOp::Gt,
                Cmp::Ge => BinOp::Ge,
            },
            other,
        ),
        _ => return Value::Unknown,
    };
    binary(op, value, &locals[other as usize])
}

#[derive(Clone, Debug, PartialEq)]
enum Dom {
    NodeType,
    Comment,
    Data,
    Length,
    Character(usize),
    Suffix(usize),
    Numeric(usize, bool),
    Sibling,
}

fn dom_load(base: &Value, key: &str) -> Option<Value> {
    use Dom::*;
    Some(Value::Dom(match (base, key) {
        (_, "nodeType") => NodeType,
        (_, "data" | "nodeValue" | "textContent") => Data,
        (_, "nextSibling") => Sibling,
        (Value::Dom(Data), "length") => Length,
        (Value::Dom(Data), n) => Character(n.parse().ok()?),
        _ => return None,
    }))
}

fn predicate(pred: MarkerPred) -> Value {
    Value::Predicate(Box::new(pred))
}

fn invert(p: MarkerPred) -> MarkerPred {
    match p {
        MarkerPred::Not(v) => *v,
        MarkerPred::Bool(v) => MarkerPred::Bool(!v),
        p => MarkerPred::Not(Box::new(p)),
    }
}

fn negate(v: Value) -> Value {
    match v {
        Value::Predicate(p) => predicate(invert(*p)),
        Value::Flag(b) => Value::Flag(!b),
        _ => Value::Unknown,
    }
}

fn parse_simple_marker_regex(pat: &str) -> Option<MarkerPred> {
    let body = pat.strip_prefix('^')?;
    // Match `^<escaped-prefix>-?\d+$` or `^<escaped-prefix>[+-]?\d+$`
    if let Some(pref_raw) = body.strip_suffix(r"-?\d+$").or_else(|| body.strip_suffix(r"[+-]?\d+$")) {
        let prefix = unescape_simple_regex_literal(pref_raw)?;
        return Some(MarkerPred::RegexPrefixNumeric { prefix, allow_negative: true });
    }
    if let Some(pref_raw) = body.strip_suffix(r"\d+$") {
        let prefix = unescape_simple_regex_literal(pref_raw)?;
        return Some(MarkerPred::RegexPrefixNumeric { prefix, allow_negative: false });
    }
    // Match `^<escaped-prefix>` (prefix check)
    if let Some(exact_raw) = body.strip_suffix('$') {
        let exact = unescape_simple_regex_literal(exact_raw)?;
        return Some(MarkerPred::Eq(exact));
    }
    let prefix = unescape_simple_regex_literal(body)?;
    Some(MarkerPred::StartsWith(prefix))
}

fn unescape_simple_regex_literal(raw: &str) -> Option<String> {
    let mut out = String::new();
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            let next = chars.next()?;
            if matches!(next, '[' | ']' | '?' | '!' | '.' | '+' | '*' | '(' | ')' | '{' | '}' | '^' | '$' | '|' | '/' | '\\' | '-') {
                out.push(next);
            } else {
                return None;
            }
        } else if matches!(c, '[' | ']' | '?' | '+' | '*' | '(' | ')' | '{' | '}' | '^' | '$' | '|' | '.') {
            return None;
        } else {
            out.push(c);
        }
    }
    (!out.is_empty()).then_some(out)
}

fn dom_test(op: BinOp, a: &Value, b: &Value) -> Value {
    use BinOp::*;
    let (subject, other) = if matches!(b, Value::Dom(_)) { (b, a) } else { (a, b) };
    let pred = match (subject, other) {
        (Value::Dom(Dom::NodeType), Value::Integer(8)) if matches!(op, Eq | StrictEq) => return Value::Dom(Dom::Comment),
        (Value::Dom(Dom::Length), Value::Integer(n)) if *n >= 0 => {
            let op = match op {
                Eq | StrictEq => LenCmpOp::Eq,
                NotEq | StrictNotEq => LenCmpOp::Neq,
                Lt => LenCmpOp::Lt,
                Le => LenCmpOp::Le,
                Gt => LenCmpOp::Gt,
                Ge => LenCmpOp::Ge,
                _ => return Value::Unknown,
            };
            return predicate(MarkerPred::LengthCmp { op, value: *n as usize });
        }
        (Value::Dom(Dom::Data), Value::Literal(s)) => MarkerPred::Eq(s.clone()),
        (Value::Dom(Dom::Character(i)), Value::Literal(s)) if s.chars().count() == 1 => {
            MarkerPred::CharAtEq { index: *i, ch: s.chars().next().unwrap() }
        }
        (Value::Dom(Dom::Data), Value::Unresolved(name)) => MarkerPred::Opaque(format!("unresolved delimiter {name}")),
        _ => return Value::Unknown,
    };
    match op {
        Eq | StrictEq => predicate(pred),
        NotEq | StrictNotEq => predicate(invert(pred)),
        _ => Value::Unknown,
    }
}

fn merge_marker(body: &FlowBody, block: BlockId, branches: &BTreeMap<BlockId, Value>, old: &Value, next: Value) -> Value {
    let (Value::Predicate(left), Value::Predicate(right)) = (old, &next) else { return next };
    for (&id, condition) in branches.iter().rev() {
        let Term::Branch { then, otherwise, .. } = body.blocks[id as usize].term else { continue };
        if condition != old {
            continue;
        }
        if then == block {
            return predicate(MarkerPred::And(left.clone(), right.clone()));
        }
        if otherwise == block {
            return predicate(MarkerPred::Or(left.clone(), right.clone()));
        }
    }
    next
}

// Work backwards from a depth update across the short-circuit branches of one iteration.
fn marker_guard(body: &FlowBody, branches: &BTreeMap<BlockId, Value>, target: BlockId) -> Option<MarkerPred> {
    use MarkerPred::*;
    let mut reaches = BTreeMap::new();
    for &(id, head) in body.order.iter().rev() {
        let edge = |dest: &BlockId| reaches.get(dest).cloned().unwrap_or(Bool(false));
        let guard = if id == target {
            Bool(true)
        } else if head {
            Bool(false)
        } else {
            match &body.blocks[id as usize].term {
                Term::Goto(to) => edge(to),
                Term::Branch { then, otherwise, .. } => {
                    let (yes, no) = (edge(then), edge(otherwise));
                    if yes == no {
                        yes
                    } else if let Some(Value::Predicate(p)) = branches.get(&id) {
                        match (yes, no) {
                            (Bool(true), Bool(false)) => *p.clone(),
                            (Bool(false), Bool(true)) => invert(*p.clone()),
                            (Bool(true), n) => Or(p.clone(), Box::new(n)),
                            (y, Bool(false)) => And(p.clone(), Box::new(y)),
                            (Bool(false), n) => And(Box::new(invert(*p.clone())), Box::new(n)),
                            (y, Bool(true)) => Or(Box::new(invert(*p.clone())), Box::new(y)),
                            _ => Opaque("conditional marker predicate".into()),
                        }
                    } else if matches!(branches.get(&id), Some(Value::Dom(Dom::Comment))) && yes != Bool(false) {
                        return Some(yes);
                    } else if yes == Bool(false) {
                        no
                    } else {
                        yes
                    }
                }
                _ => Bool(false),
            }
        };
        reaches.insert(id, guard);
    }
    None
}

type Comment = Result<(MarkerPattern, bool), String>;

#[derive(Default)]
struct Markers {
    pending: Vec<(Value, Site, Comment)>,
    origins: BTreeSet<(FileId, String)>,
    groups: BTreeMap<(String, String), ServerEmitterGroupIr>,
    walkers: BTreeMap<Site, ClientWalkerIr>,
}

fn comment(v: &Value) -> Option<Comment> {
    if let Some(s) = v.literal() {
        let data = s.strip_prefix("<!--")?.strip_suffix("-->")?;
        return Some(Ok((MarkerPattern::Exact(data.into()), false)));
    }
    let Value::Text(_, parts) = v else { return None };
    let [Value::Literal(start), payload @ .., Value::Literal(end)] = parts.as_slice() else { return None };
    let prefix = start.strip_prefix("<!--")?.to_owned();
    if end != "-->" {
        return None;
    }
    Some(match payload {
        [Value::Integer(_) | Value::Number] => Ok((MarkerPattern::PrefixNumeric { prefix }, false)),
        [Value::Serialized(..)] => Ok((MarkerPattern::PrefixPayload { prefix }, false)),
        [Value::Input(..) | Value::String] => Ok((MarkerPattern::PrefixPayload { prefix }, true)),
        [Value::Unresolved(name), ..] => Err(format!("unresolved marker delimiter {name}")),
        _ => Err("unknown escaping of dynamic comment payload".into()),
    })
}

impl Trace<'_> {
    fn marker_call(&mut self, c: &Invocation) -> Value {
        let arg = c.arg(0);
        match (c.recv, c.method, arg) {
            (Value::Regex(pattern, flags), Some("test"), Value::Dom(Dom::Data)) if flags.is_empty() => {
                return predicate(
                    parse_simple_marker_regex(pattern).unwrap_or_else(|| MarkerPred::Opaque("unsupported marker regex".into())),
                );
            }
            (Value::Dom(Dom::Data), Some("startsWith"), Value::Literal(s)) => return predicate(MarkerPred::StartsWith(s.clone())),
            (Value::Dom(Dom::Data), Some("endsWith"), Value::Literal(s)) => return predicate(MarkerPred::EndsWith(s.clone())),
            (Value::Dom(Dom::Data), Some("charAt" | "at"), Value::Integer(i)) if *i >= 0 => return Value::Dom(Dom::Character(*i as usize)),
            (Value::Dom(Dom::Data), Some("slice" | "substring" | "substr"), Value::Integer(i)) if *i >= 0 => {
                return Value::Dom(Dom::Suffix(*i as usize));
            }
            (Value::Dom(Dom::Data), Some("startsWith" | "endsWith"), _) => {
                return predicate(MarkerPred::Opaque("unresolved delimiter".into()));
            }
            (Value::Global(n), Some("stringify"), _) if n == "JSON" => return Value::Serialized(c.site, None),
            (_, Some("push" | "append" | "write"), _) => {
                for v in c.inputs {
                    if !self.marker_template(v)
                        && let Some(marker) = comment(v)
                    {
                        self.emit_marker(c, marker);
                    }
                }
            }
            _ => {}
        }
        match (c.global.or_else(|| (c.namespace() == Some("Number")).then_some(c.method).flatten()), arg) {
            (Some("Number" | "parseInt" | "parseFloat"), Value::Dom(Dom::Suffix(i))) => {
                Value::Dom(Dom::Numeric(*i, c.global == Some("parseInt")))
            }
            (Some("Number" | "parseInt" | "parseFloat"), _) => Value::Number,
            (Some("isNaN" | "isFinite" | "isInteger"), Value::Dom(Dom::Numeric(offset, parse_int))) => {
                let pred =
                    MarkerPred::SliceNumeric { offset: *offset, parse_int: *parse_int, signed_int_only: c.method == Some("isInteger") };
                predicate(if c.global.or(c.method) == Some("isNaN") { invert(pred) } else { pred })
            }
            _ => Value::Unknown,
        }
    }

    fn marker_template(&mut self, value: &Value) -> bool {
        let Value::Text(site, parts) = value else { return false };
        let [before @ .., Value::Literal(last)] = parts.as_slice() else { return false };
        let Some(close) = last.strip_prefix("<!--").and_then(|s| s.strip_suffix("-->")) else { return false };
        let Some(end) = before.iter().position(|v| v.literal().is_some_and(|s| s.ends_with("-->"))) else { return false };
        if end + 1 >= before.len() {
            return false;
        }
        let Some(open) = comment(&Value::concat(*site, before[..=end].iter().cloned())) else { return false };
        self.marker_pair(*site, open, *site, close);
        true
    }

    fn emit_marker(&mut self, c: &Invocation, marker: Comment) {
        let p = self.program;
        let pending = &mut self.out.markers.pending;
        let previous = pending.iter().rposition(|(recv, ..)| recv == c.recv);
        let (Some(index), Ok((MarkerPattern::Exact(close), _))) = (previous, &marker) else {
            pending.push((c.recv.clone(), c.site, marker));
            return;
        };
        let (_, at, open) = pending.remove(index);
        if at.body == c.site.body && at.op < c.site.op {
            let body = at.body.flow(p).unwrap();
            let between = &body.ops[at.op as usize + 1..c.site.op as usize];
            if !between.iter().any(|op| matches!(op, Op::Call { .. })) {
                return;
            }
        }
        self.marker_pair(at, open, c.site, close);
    }

    fn marker_pair(&mut self, at: Site, open: Comment, end: Site, close: &str) {
        let p = self.program;
        let file = at.body.file(p);
        let package = package(p, file);
        let group = self.out.markers.groups.entry((package.clone(), close.to_owned())).or_insert_with(|| ServerEmitterGroupIr {
            package,
            close_marker: Some(close.to_owned()),
            close_site: Some(evidence(p, end, "Emit the closing marker")),
            openings: vec![],
            source_digests: vec![],
            unknown_reasons: vec![],
            const_origins: vec![],
        });
        for origin in &self.out.markers.origins {
            if !group.const_origins.contains(origin) {
                group.const_origins.push(origin.clone());
            }
        }
        for &id in &self.dependencies {
            let d = digest(p, id);
            if !group.source_digests.contains(&d) {
                group.source_digests.push(d);
            }
        }
        let site = evidence(p, at, "Emit the opening marker");
        match open {
            Err(reason) => group.unknown_reasons.push((reason, site)),
            Ok((pattern, ambiguous_param_kind)) => {
                let entry = EmittedMarkerIr {
                    pattern,
                    ambiguous_param_kind,
                    site,
                    emitter_fn: label(p, at.body).into(),
                    source_digest: digest(p, file).1,
                };
                if let Some(old) = group.openings.iter_mut().find(|o| o.pattern == entry.pattern) {
                    if old.ambiguous_param_kind && !entry.ambiguous_param_kind {
                        *old = entry;
                    }
                } else {
                    group.openings.push(entry);
                }
            }
        }
    }

    fn walker(&mut self, cx: &Cx, branches: &BTreeMap<BlockId, Value>, locals: &[Value]) {
        let body = cx.body;
        if !body.order.iter().any(|&(_, head)| head)
            || !locals.contains(&Value::Dom(Dom::Sibling))
            || !branches.values().any(|v| matches!(v, Value::Dom(Dom::Comment)))
        {
            return;
        }
        let owner = Body::Function(cx.id);
        let mut steps = BTreeMap::new();
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                let Op::Binary { to, op: op @ (BinOp::Add | BinOp::Sub), a, b } = *op else { continue };
                if locals[b as usize] != Value::Integer(1)
                    || !body.block_ops(block).any(|(_, op)| matches!(op, Op::Copy { to: dest, from } if *dest == a && *from == to))
                {
                    continue;
                }
                let Some(pred) = marker_guard(body, branches, block) else { continue };
                steps.insert((a, op == BinOp::Add), (Site::new(owner, at), pred));
            }
        }
        for (&(depth, inc), (open, open_pred)) in &steps {
            if !inc {
                continue;
            }
            let Some((close, close_pred)) = steps.get(&(depth, false)) else { continue };
            let zero = |i: Local| locals[i as usize] == Value::Integer(0);
            let initialized = body.ops.iter().any(|op| matches!(*op, Op::Copy { to, from } if to == depth && zero(from)));
            let stops = body.blocks.iter().any(|block| {
                let Term::Branch { on, test: Test::Eq { other, .. }, then, .. } = block.term else { return false };
                let tests_depth = (on == depth && zero(other)) || (other == depth && zero(on));
                tests_depth && matches!(body.blocks[then as usize].term, Term::Return(_) | Term::Goto(_))
            });
            if !initialized || !stops {
                continue;
            }
            let p = self.program;
            let (path, source_digest) = digest(p, cx.file);
            let mut unknown_reasons = vec![];
            let walker_site = evidence(p, *close, "Stop at the outer closing marker");
            if cx.function.calls.iter().any(|c| matches!(c.name.as_str(), "insertBefore" | "replaceChild" | "appendChild"))
                || self.out.hazards.contains(&cx.file)
            {
                unknown_reasons.push(("sibling order or marker operations may change".into(), walker_site.clone()));
            }
            self.out.markers.walkers.insert(
                *close,
                ClientWalkerIr {
                    package: package(p, cx.file),
                    path,
                    source_digest,
                    fn_name: cx.function.label().into(),
                    walker_site,
                    close_branch_site: Some(evidence(p, *close, "Decrease nesting depth")),
                    open_branch_site: Some(evidence(p, *open, "Increase nesting depth")),
                    open_pred: open_pred.clone(),
                    close_pred: close_pred.clone(),
                    branch_order: if span(p, *close).start < span(p, *open).start {
                        BranchOrder::CloseFirst
                    } else {
                        BranchOrder::OpenFirst
                    },
                    removes_siblings: cx.function.calls.iter().any(|c| matches!(c.name.as_str(), "remove" | "removeChild")),
                    unknown_reasons,
                    const_origins: self.out.markers.origins.iter().cloned().collect(),
                    extra_digests: self.dependencies.iter().map(|&f| digest(p, f)).collect(),
                },
            );
        }
    }
}

pub(super) fn hydration(p: &Program) -> HydrationProgramIr {
    let markers = trace(p, Demand::Hydration).markers;
    HydrationProgramIr { server_groups: markers.groups.into_values().collect(), client_walkers: markers.walkers.into_values().collect() }
}

#[derive(Clone, Debug, PartialEq)]
struct PathWord {
    source: LocationSourceId,
    steps: Vec<PathOp>,
    sites: Vec<Site>,
    malformed: MalformedHandler,
    pattern: Option<String>,
}

impl PathWord {
    fn new(source: LocationSourceId, site: Site) -> Self {
        Self { source, steps: vec![], sites: vec![site], malformed: MalformedHandler::None, pattern: None }
    }

    fn apply(&self, site: Site, step: PathOp) -> Value {
        let mut path = self.clone();
        if matches!(step, PathOp::WholeDecodeUri | PathOp::WholeDecodeUriComponent) {
            path.malformed = MalformedHandler::Throws;
        }
        path.steps.push(step);
        path.sites.push(site);
        Value::Path(Box::new(path))
    }
}

fn segment_step(step: PathOp) -> Option<SegmentOp> {
    Some(match step {
        PathOp::WholeDecodeUriComponent => SegmentOp::DecodeUriComponent,
        PathOp::WholeDecodeUri => SegmentOp::DecodeUri,
        PathOp::WholeProtectSlash { replacement } => SegmentOp::ProtectSlash { replacement },
        PathOp::WholeRestoreSlash { target, case_insensitive } => SegmentOp::RestoreSlash { target, case_insensitive },
        PathOp::WholeToLowerCase => SegmentOp::ToLowerCase,
        PathOp::WholeToUpperCase => SegmentOp::ToUpperCase,
        _ => return None,
    })
}

fn slash_step(c: &Invocation) -> Option<PathOp> {
    let replacement = c.arg(1).literal()?;
    let (needle, insensitive) = match c.arg(0) {
        Value::Regex(s, _) if matches!(s.as_str(), r"\/+$" | r"\/*$" | "/+$") && replacement.is_empty() => {
            return Some(PathOp::TrimTrailingSlashes);
        }
        Value::Regex(s, flags) if flags.contains('g') => (s.as_str(), flags.contains('i')),
        Value::Literal(s) if c.method == Some("replaceAll") => (s.as_str(), false),
        _ => return None,
    };
    match (needle, replacement) {
        ("/" | r"\/", _) => Some(PathOp::WholeProtectSlash { replacement: replacement.into() }),
        ("%2F" | "%2f", "/") => Some(PathOp::WholeRestoreSlash { target: needle.into(), case_insensitive: insensitive }),
        _ => None,
    }
}

#[derive(Default)]
struct Routes {
    readers: Vec<PathnameReaderIr>,
    pipelines: BTreeMap<usize, Vec<Body>>,
    external: Vec<ExternalRead>,
    ambiguous: bool,
}

struct ExternalRead {
    site: Site,
    module: String,
    operation: String,
    path: PathWord,
    object: bool,
}

impl Trace<'_> {
    fn path_load(&self, site: Site, base: &Value, key: &str) -> Option<Value> {
        let p = self.program;
        let source = match (base, key) {
            (Value::Global(n), "location") if matches!(n.as_str(), "window" | "document" | "globalThis") => {
                return Some(Value::Location(LocationSourceId::WindowLocation));
            }
            (Value::Global(n), "pathname") if n == "location" => LocationSourceId::WindowLocation,
            (Value::Location(source), "pathname") => source.clone(),
            (Value::Input(id, local), "pathname") => LocationSourceId::UnresolvedLocal {
                file: p.files[p.calls.functions[*id].0].path.to_string(),
                name: format!("{}[{local}]", p.function(*id).label()),
            },
            (Value::Capture(_), _) if key != "0" => return Some(base.clone()),
            (Value::Buffer(b), k) => return self.out.buffers.get(b)?.get(k.parse::<usize>().ok()?).cloned(),
            _ => return None,
        };
        Some(Value::Path(Box::new(PathWord::new(source, site))))
    }

    fn path_return(&self, owner: Body, args: &[Value], result: Value, locals: &[Value]) -> Value {
        let p = self.program;
        if args.is_empty()
            && let Value::Object(s) = result
            && let Some(field) = self.fields.get(&(s, "pathname".into()))
            && matches!(field, Value::Literal(_) | Value::Input(..) | Value::String)
        {
            return Value::Location(LocationSourceId::LocalFn {
                file: p.files[owner.file(p)].path.to_string(),
                name: label(p, owner).into(),
            });
        }
        if let Value::Path(mut path) = result {
            let body = owner.flow(p).unwrap();
            for &(handler, _) in &body.handlers {
                if let Term::Return(ret) = body.blocks[handler as usize].term {
                    path.malformed = if ret.is_some_and(|i| args.contains(&locals[i as usize])) {
                        MalformedHandler::FallbackIdentity
                    } else {
                        MalformedHandler::Custom { reason: "non-identity fallback for malformed escapes".into() }
                    };
                }
            }
            return Value::Path(path);
        }
        result
    }

    fn route_call(&mut self, c: &Invocation) -> Value {
        let arg = c.arg(0);
        let site = c.site;
        if let Some((module, name)) = c.imported() {
            if c.inputs.is_empty() {
                return Value::Location(LocationSourceId::ExternalFn { specifier: module.into(), name: name.into() });
            }
            if let [Value::Path(path)] = c.inputs {
                return path.apply(site, PathOp::Opaque { name: name.into(), reason: "unresolved pathname transform".into() });
            }
            for input in c.inputs {
                let field = if let Value::Object(s) = input { self.fields.get(&(*s, "pathname".into())) } else { Some(input) };
                if let Some(Value::Path(path)) = field {
                    self.out.routes.external.push(ExternalRead {
                        site: *self.calls.first().unwrap(),
                        module: module.into(),
                        operation: name.into(),
                        path: *path.clone(),
                        object: matches!(input, Value::Object(_)),
                    });
                }
            }
        }
        match c.global {
            Some("RegExp") => {
                let suffix = match arg {
                    Value::Text(_, parts) => parts.last().and_then(Value::literal),
                    _ => arg.literal(),
                };
                return Value::Regex(suffix.unwrap_or_default().into(), c.arg(1).literal().unwrap_or_default().into());
            }
            Some(decoder @ ("decodeURIComponent" | "decodeURI")) => {
                if let Value::Path(path) = arg {
                    return path.apply(site, if decoder == "decodeURI" { PathOp::WholeDecodeUri } else { PathOp::WholeDecodeUriComponent });
                }
                if let Value::Capture(i) = arg {
                    self.out.routes.readers[*i].matcher.capture_restore = CaptureRestore::DecodeUriComponent;
                }
            }
            _ => {}
        }
        match (c.recv, c.method, arg) {
            (Value::Path(path), Some("match"), Value::Regex(source, flags))
            | (Value::Regex(source, flags), Some("exec" | "test"), Value::Path(path)) => return self.path_match(site, path, source, flags),
            (Value::Path(_), Some("split"), Value::Literal(s)) if s == "/" => return Value::Split(Box::new(c.recv.clone()), s.clone()),
            (Value::Split(base, sep), Some("map"), callback) if let Value::Path(path) = base.as_ref() => {
                let piece = Value::Path(Box::new(PathWord::new(path.source.clone(), site)));
                let mapped = match callback {
                    Value::Function(id) => self.visit(Body::Function(*id), &[piece]),
                    Value::Global(s) if s == "decodeURIComponent" => Value::Path(Box::new(PathWord {
                        steps: vec![PathOp::WholeDecodeUriComponent],
                        malformed: MalformedHandler::Throws,
                        ..PathWord::new(path.source.clone(), site)
                    })),
                    _ => Value::Unknown,
                };
                let Value::Path(piece) = mapped else { return Value::Unknown };
                let Some(segment_ops) = piece.steps.into_iter().map(segment_step).collect::<Option<Vec<_>>>() else {
                    return Value::Unknown;
                };
                let Value::Path(mut next) = path.apply(site, PathOp::SplitMapJoin { segment_ops }) else { unreachable!() };
                next.malformed = piece.malformed;
                return Value::Split(Box::new(Value::Path(next)), sep.clone());
            }
            (Value::Split(base, sep), Some("join"), Value::Literal(s)) if s == sep => return *base.clone(),
            (Value::Path(path), Some(method), _) => {
                let step = match method {
                    "replace" | "replaceAll" => slash_step(c),
                    "toLowerCase" => Some(PathOp::WholeToLowerCase),
                    "toUpperCase" => Some(PathOp::WholeToUpperCase),
                    "slice" | "substring" => return c.recv.clone(),
                    _ => return Value::Unknown,
                };
                return path.apply(
                    site,
                    step.unwrap_or_else(|| PathOp::Opaque { name: method.into(), reason: "unsupported pathname replacement".into() }),
                );
            }
            (Value::Capture(i), Some("replace" | "replaceAll"), _) => {
                if let Some(PathOp::WholeRestoreSlash { target, case_insensitive }) = slash_step(c) {
                    self.out.routes.readers[*i].matcher.capture_restore = if case_insensitive {
                        CaptureRestore::ReplaceAnyCasePercent2F
                    } else if target == "%2F" {
                        CaptureRestore::ReplaceUpperPercent2F
                    } else {
                        CaptureRestore::ReplaceLowerPercent2f
                    };
                }
            }
            (Value::Capture(_), Some("slice"), _) => return c.recv.clone(),
            (_, Some("reduce" | "forEach" | "map"), Value::Function(id)) => return self.visit(Body::Function(*id), &[]),
            (_, Some("sort"), Value::Function(id)) => {
                if let Some(body) = Body::Function(*id).flow(self.program) {
                    self.out.routes.ambiguous |= body.blocks.iter().all(|block| !matches!(block.term, Term::Branch { .. }))
                        && body.ops.iter().any(|op| matches!(op, Op::Binary { op: BinOp::Sub, .. }));
                }
            }
            _ => {}
        }
        Value::Unknown
    }

    fn path_match(&mut self, site: Site, path: &PathWord, source: &str, flags: &str) -> Value {
        let p = self.program;
        let reader = self.calls[0];
        let file = reader.body.file(p);
        let matcher = MatcherSpec {
            file: p.files[site.body.file(p)].path.to_string(),
            fn_name: label(p, site.body).into(),
            case_sensitive: !flags.contains('i'),
            end: source.ends_with('$'),
            trailing_slash: if source.ends_with("/*$") {
                TrailingSlashMode::Any
            } else if source.ends_with("/?$") {
                TrailingSlashMode::AtMostOne
            } else {
                TrailingSlashMode::Exact
            },
            capture_restore: CaptureRestore::Identity,
            unsupported_case_rule: None,
            site: evidence(p, site, "Match the pathname"),
        };
        let idx = self.out.routes.readers.len();
        self.out.routes.pipelines.insert(idx, path.sites.iter().skip(1).map(|s| s.body).collect());
        let mut extra_sites: Vec<_> = path.sites.iter().map(|&s| evidence(p, s, "Read or transform the pathname")).collect();
        extra_sites.push(matcher.site.clone());
        self.out.routes.readers.push(PathnameReaderIr {
            package: package(p, file),
            file: p.files[file].path.to_string(),
            fn_name: label(p, reader.body).into(),
            role: if self.stack.iter().any(|b| b.flow(p).is_some_and(|body| body.order.iter().any(|(_, head)| *head))) {
                ReaderRole::RouteSelection
            } else {
                ReaderRole::DirectHook
            },
            location_source: path.source.clone(),
            matcher,
            ops: path.steps.clone(),
            malformed: path.malformed.clone(),
            literal_pattern: path.pattern.clone(),
            nested_override: None,
            ambiguous_branch_ranking: self.out.routes.ambiguous.then(|| "comparison without a tie breaker".into()),
            unknown_reasons: self
                .dependencies
                .intersection(&self.out.hazards)
                .next()
                .map(|_| "modified URI or string semantics".into())
                .into_iter()
                .collect(),
            reader_site: evidence(p, reader, "Read the current pathname"),
            extra_sites,
            source_digests: self.dependencies.iter().map(|&id| digest(p, id)).collect(),
        });
        Value::Capture(idx)
    }
}

// A library slice can expose its route pipeline and consume the same public interface externally.
fn public_readers(p: &Program, routes: &Routes) -> Vec<PathnameReaderIr> {
    let mut result = vec![];
    for tree in routes.external.iter().filter(|r| r.object) {
        for hook in routes.external.iter().filter(|r| !r.object && r.module == tree.module && r.path.source == tree.path.source) {
            let mut matching = routes.readers.iter().enumerate().filter(|(_, r)| {
                r.fn_name == tree.operation
                    && r.matcher.fn_name == hook.operation
                    && matches!(r.location_source, LocationSourceId::UnresolvedLocal { .. })
            });
            let Some((idx, template)) = matching.next() else { continue };
            if matching.next().is_some() {
                continue;
            }
            let mut route = template.clone();
            let mut direct = template.clone();
            for (r, read, role) in [(&mut route, tree, ReaderRole::RouteSelection), (&mut direct, hook, ReaderRole::DirectHook)] {
                let file = read.site.body.file(p);
                r.role = role;
                r.location_source = read.path.source.clone();
                r.reader_site = evidence(p, read.site, "Read the current pathname");
                r.file = p.files[file].path.to_string();
                r.fn_name = label(p, read.site.body).into();
                r.source_digests.push(digest(p, file));
            }
            direct.ops = hook.path.steps.clone();
            direct.malformed = hook.path.malformed.clone();
            if let [PathOp::Opaque { name, .. }] = hook.path.steps.as_slice() {
                for (file, facts) in p.files.iter().enumerate() {
                    if ![&tree.operation, &hook.operation].iter().all(|n| facts.exports.iter().any(|e| &e.name == *n)) {
                        continue;
                    }
                    for export in facts.exports.iter().filter(|e| &e.name == name) {
                        if let crate::model::ExportSource::Reexport { import, name } = &export.source
                            && let Some((id, symbol)) = p.linker().declared(file, *import, name)
                            && routes.pipelines[&idx].iter().any(|&b| b.file(p) == id && label(p, b) == symbol)
                        {
                            direct.ops.clone_from(&template.ops);
                            direct.malformed.clone_from(&template.malformed);
                            direct.source_digests.push(digest(p, file));
                        }
                    }
                }
            }
            result.extend([route, direct]);
        }
    }
    result
}

pub(super) fn route_match(p: &Program) -> RouteMatchProgramIr {
    let routes = trace(p, Demand::Route).routes;
    let mut readers = public_readers(p, &routes);
    readers.extend(routes.readers.into_iter().filter(|r| !matches!(r.location_source, LocationSourceId::UnresolvedLocal { .. })));
    route_match::pair_readers(readers)
}

#[derive(Clone, Debug, PartialEq)]
struct Ranges {
    parser: Option<Site>,
    filter: Option<Site>,
    ordering: SortOrder,
    exact: ExactGuardScope,
    folded: bool,
    drops_zero: bool,
}

impl Ranges {
    fn from(v: &Value) -> Option<Self> {
        match v {
            Value::Ranges(r) => Some(*r.clone()),
            Value::Input(..) => Some(Self {
                parser: None,
                filter: None,
                ordering: SortOrder::HeaderOrder,
                exact: ExactGuardScope::None,
                folded: false,
                drops_zero: false,
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum RangeSource {
    Iteration(usize),
    Left,
    Right,
}

#[derive(Default)]
struct Media {
    sampling: bool,
    samples: [(&'static str, i64); 2],
    entries: Vec<(Site, Ranges)>,
    read: Option<usize>,
    present: bool,
    guard: Option<(Site, ExactGuardScope, bool)>,
    selectors: BTreeMap<Site, NegotiationSelectorIr>,
}

impl Media {
    fn iterate(&mut self, site: Site, of: Value) -> Value {
        let Some(ranges) = Ranges::from(&of) else { return Value::Unknown };
        self.entries.push((site, ranges));
        Value::Entry(RangeSource::Iteration(self.entries.len() - 1))
    }

    fn load(&self, base: &Value, key: &str) -> Option<Value> {
        match base {
            Value::Entry(i) => Some(Value::MediaField(*i)),
            Value::Split(s, sep) if self.sampling => Some(Value::Literal(self.text(s)?.split(sep).nth(key.parse().ok()?)?.into())),
            _ => None,
        }
    }

    fn text<'v>(&self, v: &'v Value) -> Option<&'v str> {
        match v {
            Value::MediaField(i) => Some(self.samples[usize::from(*i == RangeSource::Right)].0),
            _ => v.literal(),
        }
    }

    fn number(&self, v: &Value) -> Option<i64> {
        match v {
            Value::MediaField(i) => Some(self.samples[usize::from(*i == RangeSource::Right)].1),
            Value::Integer(n) => Some(*n),
            _ => None,
        }
    }

    fn truth(&self, v: &Value) -> Option<bool> {
        match v {
            Value::Flag(b) => Some(*b),
            Value::Literal(s) => Some(!s.is_empty()),
            _ => Some(self.number(v)? != 0),
        }
    }

    fn binary(&self, op: BinOp, a: &Value, b: &Value) -> Value {
        use BinOp::*;
        let equal = if let (Some(a), Some(b)) = (self.number(a), self.number(b)) {
            match op {
                Sub => return Value::Integer(a.saturating_sub(b)),
                Add => return Value::Integer(a.saturating_add(b)),
                Lt => return Value::Flag(a < b),
                Le => return Value::Flag(a <= b),
                Gt => return Value::Flag(a > b),
                Ge => return Value::Flag(a >= b),
                _ => a == b,
            }
        } else if let (Some(a), Some(b)) = (self.text(a), self.text(b)) {
            a == b
        } else {
            return Value::Unknown;
        };
        match op {
            Eq | StrictEq => Value::Flag(equal),
            NotEq | StrictNotEq => Value::Flag(!equal),
            _ => Value::Unknown,
        }
    }

    fn call(&mut self, c: &Invocation) -> Value {
        if let (Value::ExactSet(scope, folded), Some("has")) = (c.recv, c.method) {
            self.guard = Some((c.site, *scope, *folded && c.arg(0).literal().is_some_and(|s| s == s.to_ascii_lowercase())));
            return Value::Flag(self.present);
        }
        let Some(text) = self.text(c.recv) else { return Value::Unknown };
        let needle = c.arg(0).literal();
        match (c.method, needle) {
            (Some("toLowerCase" | "toLocaleLowerCase"), _) => Value::Literal(text.to_ascii_lowercase()),
            (Some("toUpperCase" | "toLocaleUpperCase"), _) => Value::Literal(text.to_ascii_uppercase()),
            (Some("trim"), _) => Value::Literal(text.trim().into()),
            (Some("endsWith"), Some(s)) => Value::Flag(text.ends_with(s)),
            (Some("startsWith"), Some(s)) => Value::Flag(text.starts_with(s)),
            (Some("includes"), Some(s)) => Value::Flag(text.contains(s)),
            (Some("split"), Some(s)) => Value::Split(Box::new(Value::Literal(text.into())), s.into()),
            _ => Value::Unknown,
        }
    }
}

#[derive(Clone, Copy)]
enum MediaPredicate {
    Find(FunctionId),
    Pair(FunctionId, bool),
}

impl Trace<'_> {
    // Evaluate the linked predicate on concrete ranges, following only the branch the sample takes.
    fn sample(&mut self, id: FunctionId, args: &[Value], a: (&'static str, i64), b: (&'static str, i64)) -> Value {
        self.out.media.sampling = true;
        self.out.media.samples = [a, b];
        let value = self.visit(Body::Function(id), args);
        self.out.media.sampling = false;
        value
    }

    fn range_filter(&mut self, id: FunctionId, r: &mut Ranges, site: Site) {
        let mut accepts = |token, q| self.sample(id, &[Value::Entry(RangeSource::Left)], (token, q), ("", 0)) == Value::Flag(true);
        let exact = accepts("text/html", 1);
        let rejected = accepts("text/html", 0);
        let wildcard = accepts("text/*", 1);
        if exact && wildcard && !rejected {
            r.filter = Some(site);
            if r.parser.is_some_and(|s| s.body == site.body) {
                r.drops_zero = true;
            }
        } else if !wildcard && !accepts("text/*", 0) {
            r.exact = match (exact, rejected) {
                (true, true) if r.filter.is_none() => ExactGuardScope::AllExact,
                (true, _) => ExactGuardScope::PositiveOnly,
                (false, true) => ExactGuardScope::RejectedOnly,
                _ => ExactGuardScope::None,
            };
        }
    }

    fn ordering(&mut self, id: FunctionId) -> SortOrder {
        let mut compare = |a, b| {
            let value = self.sample(id, &[Value::Entry(RangeSource::Left), Value::Entry(RangeSource::Right)], a, b);
            self.out.media.number(&value)
        };
        let quality = compare(("text/html", 0), ("text/html", 1)).is_some_and(|n| n > 0);
        let specificity = compare(("text/*", 1), ("text/html", 1)).is_some_and(|n| n > 0);
        match (quality, specificity) {
            (true, true) if compare(("text/*", 1), ("text/html", 0)).is_some_and(|n| n < 0) => SortOrder::QualityDescSpecificityDesc,
            (_, true) => SortOrder::SpecificityDescQualityDesc,
            (true, false) => SortOrder::QualityDescOnly,
            _ => SortOrder::HeaderOrder,
        }
    }

    fn media_call(&mut self, c: &Invocation) -> Value {
        if self.out.media.sampling {
            return self.out.media.call(c);
        }
        if c.global == Some("Set")
            && let Value::Ranges(r) = c.arg(0)
            && r.exact != ExactGuardScope::None
        {
            return Value::ExactSet(r.exact, r.folded);
        }
        if c.method == Some("split") && c.arg(0).literal() == Some(",") {
            return Value::Split(Box::new(c.recv.clone()), ",".into());
        }
        let Value::Function(id) = c.arg(0) else { return Value::Unknown };
        if c.method == Some("map")
            && let Value::Split(_, sep) = c.recv
            && sep == ","
        {
            let p = self.program;
            let fields = |s: &str| p.calls.inner[*id].iter().any(|&i| has_literal(p, Body::Function(i), &[s]));
            if fields(";") && (fields("q=") || fields("q")) {
                return Value::Ranges(Box::new(Ranges {
                    parser: Some(c.site),
                    filter: None,
                    ordering: SortOrder::HeaderOrder,
                    exact: ExactGuardScope::None,
                    folded: false,
                    drops_zero: false,
                }));
            }
        }
        if c.method == Some("find") {
            self.out.media.read = None;
            if !self.out.media.entries.is_empty() {
                self.selector(c.site, MediaPredicate::Find(*id));
            }
            return Value::Unknown;
        }
        let Some(mut ranges) = Ranges::from(c.recv) else { return Value::Unknown };
        match c.method {
            Some("filter") => self.range_filter(*id, &mut ranges, c.site),
            Some("sort" | "toSorted") => ranges.ordering = self.ordering(*id),
            Some("map") if ranges.exact != ExactGuardScope::None => {
                ranges.folded =
                    self.sample(*id, &[Value::Entry(RangeSource::Left)], ("TEXT/HTML", 1), ("", 0)).literal() == Some("text/html");
            }
            _ => return Value::Unknown,
        }
        Value::Ranges(Box::new(ranges))
    }

    fn accepts_media(&mut self, predicate: MediaPredicate, token: &'static str, offer: &str, present: bool) -> Option<bool> {
        self.out.media.present = present;
        let offer = Value::Literal(offer.into());
        let (id, args) = match predicate {
            MediaPredicate::Find(id) => (id, vec![offer]),
            MediaPredicate::Pair(id, true) => (id, vec![Value::MediaField(RangeSource::Left), offer]),
            MediaPredicate::Pair(id, false) => (id, vec![offer, Value::MediaField(RangeSource::Left)]),
        };
        let v = self.sample(id, &args, (token, 1), ("", 0));
        self.out.media.truth(&v)
    }

    fn selector(&mut self, site: Site, predicate: MediaPredicate) {
        let p = self.program;
        self.out.media.guard = None;
        let mut accepts = |token, offer| self.accepts_media(predicate, token, offer, false) == Some(true);
        if !accepts("text/html", "text/html") || accepts("text/html", "application/json") {
            return;
        }
        let type_wildcard_matches = accepts("text/*", "text/html") && !accepts("text/*", "application/json");
        let any_wildcard_matches = accepts("*/*", "text/html");
        if !type_wildcard_matches && !any_wildcard_matches {
            return;
        }
        let case_insensitive_exact = accepts("TEXT/HTML", "text/html") && accepts("text/html", "TEXT/HTML");
        let case_insensitive_type_wildcard = accepts("TEXT/*", "text/html") && accepts("text/*", "Text/Plain");
        let mut exact_guard = ExactOverrideGuard::default();
        let mut guard_site = None;
        if self.out.media.guard.is_some() {
            exact_guard.blocks_any_wildcard =
                any_wildcard_matches && self.accepts_media(predicate, "*/*", "text/html", true) == Some(false);
            exact_guard.blocks_type_wildcard =
                type_wildcard_matches && self.accepts_media(predicate, "text/*", "Text/Html", true) == Some(false);
            if let Some((at, scope, folded)) = self.out.media.guard {
                exact_guard.scope = scope;
                exact_guard.case_insensitive = folded;
                guard_site = Some(evidence(p, at, "Check for explicit media ranges"));
            }
        }
        let Some(i) = self.out.media.read else { return };
        let (iteration, r) = &self.out.media.entries[i];
        let strategy = match predicate {
            MediaPredicate::Pair(..) => SelectionStrategy::OfferSpecificityFirst,
            MediaPredicate::Find(_) => SelectionStrategy::RangeFirst,
        };
        if strategy == SelectionStrategy::RangeFirst
            && r.filter.is_none()
            && r.ordering == SortOrder::HeaderOrder
            && r.parser.is_none()
            && guard_site.is_none()
        {
            return;
        }
        let zero_filter = if r.drops_zero {
            ZeroFilterStage::InParser
        } else if r.filter.is_some() && exact_guard.scope != ExactGuardScope::AllExact {
            ZeroFilterStage::BeforeSpecificity
        } else {
            ZeroFilterStage::AfterSpecificity
        };
        let owner = iteration.body;
        let selector_name = label(p, owner).to_owned();
        let (path, source_digest) = digest(p, owner.file(p));
        let parser = r.parser.map(|s| {
            let (path, source_digest) = digest(p, s.body.file(p));
            LinkedParserIr {
                path,
                source_digest,
                name: label(p, s.body).into(),
                site: evidence(p, s, "Parse media ranges"),
                retains_zero_quality: !r.drops_zero,
            }
        });
        let wrapper = self.calls.iter().copied().find(|s| s.body != owner && self.stack[0] == s.body && parser.is_some());
        let model = NegotiationModel {
            strategy,
            zero_filter,
            min_q_exclusive: 0,
            sort_order: r.ordering,
            exact_guard,
            case_insensitive_exact,
            case_insensitive_type_wildcard,
            type_wildcard_matches,
            any_wildcard_matches,
            fallback: FallbackPolicy::ConfiguredDefault,
        };
        let selector = NegotiationSelectorIr {
            source_digests: self.dependencies.iter().map(|&id| digest(p, id)).collect(),
            key: format!("{path}::{selector_name}"),
            path,
            source_digest,
            selector_name,
            model,
            selector_site: evidence(p, *iteration, "Select an offered representation"),
            filter_site: r.filter.map(|s| evidence(p, s, "Filter media ranges by quality")),
            match_site: Some(evidence(p, site, "Match an offered media type")),
            guard_site,
            wrapper_name: wrapper.map(|s| label(p, s.body).into()),
            wrapper_site: wrapper.map(|s| evidence(p, s, "Apply the parsed ranges")),
            parser,
            opaque_reason: self.dependencies.intersection(&self.out.hazards).next().map(|_| "modified media range operations".into()),
        };
        self.out.media.selectors.insert(*iteration, selector);
    }
}

pub(super) fn negotiation(p: &Program) -> NegotiationProgramIr {
    NegotiationProgramIr { selectors: trace(p, Demand::Negotiation).media.selectors.into_values().collect() }
}
