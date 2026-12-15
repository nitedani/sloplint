//! Follow words and their encoding layers through linked bodies. Each study asks for its own sinks.

use super::StudySite;
use super::form_redecode::{Decoder, FormCodecPairIr, SecondDecodeMode};
use super::metric_quoting::{Branch, Emitter, Encoder};
use super::replace_template::{PreTransform, ReplaceTemplateCaseIr, ReplacementKind, ValueDomain};
use crate::flow::{
    interp::Cx,
    observe::{self, ResolvedTarget},
};
use crate::model::{
    AllocKind, BinOp, CalleeRef, Const, FileId, FileKind, FunctionId, Key, Local, Op, Piece, Program, Slot, Term, Test, TyTag,
};
use crate::program::places::{Body, Place, Root, Selector, Site};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Demand {
    Form,
    Replacement,
    Metric,
}

impl Demand {
    fn modified(self, base: &str, key: &str) -> bool {
        let api = if base == "globalThis" { key } else { base };
        match self {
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
}

struct Trace<'p> {
    program: &'p Program,
    demand: Demand,
    stack: Vec<Body>,
    bindings: BTreeMap<Place, Value>,
    fields: BTreeMap<(Site, String), Value>,
    seen: BTreeSet<Body>,
    out: Observations,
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
    };
    let mut roots = BTreeSet::new();
    let mut callers = BTreeMap::<FunctionId, Vec<FunctionId>>::new();
    for (id, &(file, _)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let function = program.function(id);
        let relevant = match demand {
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
        for target in program.calls.targets[id].iter().flatten() {
            callers.entry(*target).or_default().push(id);
        }
    }
    // A caller can supply a literal host, a form field, or an already escaped description.
    let mut pending: Vec<_> = roots.iter().copied().collect();
    while let Some(id) = pending.pop() {
        if let Some(users) = callers.get(&id) {
            pending.extend(users.iter().copied().filter(|u| roots.insert(*u)));
        }
    }
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind == FileKind::Source {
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
    fn outer(&self, file: FileId, slot: &Slot) -> Value {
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

    fn load(&self, site: Site, base: &Value, key: &str) -> Value {
        let file = site.body.file(self.program);
        match (base, key) {
            (Value::Object(s), k) => self.fields.get(&(*s, k.into())).cloned().unwrap_or(Value::Unknown),
            (Value::Context(file, context), k) => Value::Buffer(Buffer::Field(*file, context.clone(), k.into())),
            (Value::Global(name), k) if name == "globalThis" => Value::Global(k.into()),
            (Value::Global(name), "prototype") => Value::Global(name.clone()),
            (Value::Pair(s), "1") | (Value::Values(s), _) => Value::Field(*s),
            (Value::Entries(s), _) => Value::Pair(*s),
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
        if body.opaque || facts.kind != FileKind::Source || self.stack.contains(&owner) || self.stack.len() >= 16 {
            return Value::Unknown;
        }
        self.stack.push(owner);
        self.seen.insert(owner);
        let cx = match owner {
            Body::Function(id) => Cx::new(p, &p.summaries, id),
            _ => None,
        };
        let atom = |a: u32| facts.atoms[a as usize].as_str();
        let mut locals = vec![Value::Unknown; body.locals.len()];
        if let Body::Function(id) = owner {
            for i in 0..Local::from(body.params) {
                let v = args.get(i as usize).cloned().unwrap_or_else(|| input(p, id, i));
                if body.locals[i as usize].captured {
                    self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(i)), v.clone());
                }
                locals[i as usize] = v;
            }
        }
        let mut result = Value::Unknown;
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                let site = Site::new(owner, at);
                let value = |i: Local| locals[i as usize].clone();
                let key = |k: &Key| match *k {
                    Key::Static(a) => atom(a).into(),
                    Key::Index(i) => i.to_string(),
                    Key::Dynamic(i) => value(i).literal().unwrap_or_default().into(),
                };
                let next = match *op {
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
                    Op::Call { .. } => self.call(cx.as_ref(), site, &locals),
                    _ => Value::Unknown,
                };
                let Some(to) = op.defines() else { continue };
                let local = &body.locals[to as usize];
                if local.captured
                    && let Body::Function(id) = owner
                {
                    self.bindings.insert(Place(Root::Closure(id, None), Selector::Captured(to)), next.clone());
                }
                let old = &mut locals[to as usize];
                // A fallback for a missing field still leaves the supplied field on the other edge.
                let fallback = matches!(old, Value::Field(_) | Value::Input(..)) && matches!(next, Value::Literal(_));
                if local.name.is_some() || !(has_description(old) || fallback) {
                    *old = next;
                }
            }
            if let Term::Return(Some(local)) = body.blocks[block as usize].term {
                let returned = &locals[local as usize];
                if !has_description(&result) && !matches!(result, Value::Field(_)) {
                    result = returned.clone();
                }
            }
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
        if let Some(id) = function
            && !args.iter().any(|a| a.spread)
        {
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
