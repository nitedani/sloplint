//! Pure-Rust Finite State-Machine Prototype-Isolation Prover (`reentrant-reviver-path-pollution`).
//!
//! Extracts deferred JSON/wire-protocol revivers, deferred resolution loops, and multi-segment
//! property-path setters directly from `Program`, `FlowBody`, and `Program.calls` (supporting
//! local helpers, cross-file imports, aliased barrel re-exports, and alternative queue
//! representations such as arrays, `Set`, object/class fields, and queue helpers).
//!
//! Verifies whether each reviver/resolver/setter pair preserves the own-property and
//! prototype-isolation invariant across:
//! - Distinct built-in prototype and constructor nodes: `Object.prototype`, `String.prototype`,
//!   `Array.prototype`, `Object`, `String`, `Array`.
//! - Faithful ECMA-262 `JSON.parse` own-property creation (`CreateDataProperty`) vs inherited
//!   prototype-chain lookup (`__proto__`, `constructor` -> `prototype`).
//! - All 775 non-reentrant top-level `JSON.parse` controls plus 1,550 reentrant cases over
//!   lengths `2..=4` of `{"0", "__proto__", "constructor", "prototype", "p"}`.
//! - Emits `StudyStatus::Witness` ONLY on proved invariant violations,
//!   `StudyStatus::ExhaustiveWithinScope` (`0` CLI findings) on hardened implementations, and
//!   `StudyStatus::Unknown` (`0` CLI findings) on soundness blockers.

use crate::finding::Span;
use crate::model::{
    AllocKind, BinOp, BlockId, Callee, CalleeRef, Cmp, Const, FileFacts, FileId, FileKind, FlowBody, FunctionId, Key, Local, Op, Program,
    Resolution, Slot, Term, Test, TyTag, UnOp,
};
use crate::program::places::{Body, Place, Root, Selector};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

pub const MIN_SUBPATH_LEN: usize = 2;
pub const MAX_SUBPATH_LEN: usize = 4;
pub const TOKENS: [&str; 5] = ["0", "__proto__", "constructor", "prototype", "p"];
pub const SUBPATHS_PER_ROOT: usize = 25 + 125 + 625; // 775
pub const TOTAL_REENTRANT_CASES: usize = SUBPATHS_PER_ROOT * 2; // 1,550

const MAX_HELPER_FRAMES: usize = 8;
const DANGEROUS_KEYS: [&str; 3] = ["__proto__", "constructor", "prototype"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviverPollutionSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct PathSetterModel {
    pub blocks_proto: bool,
    pub blocks_constructor: bool,
    pub blocks_prototype: bool,
    pub blocks_proto_final: bool,
    pub blocks_constructor_final: bool,
    pub blocks_prototype_final: bool,
    pub checks_own_hop: bool,
    pub checks_non_null_object: bool,
    pub checks_own_final: bool,
    pub checks_expected_placeholder: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReentrancyMode {
    SharedQueue,
    Isolated,
}

impl ReentrancyMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::SharedQueue => "shared-queue",
            Self::Isolated => "isolated",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviverPollutionIr {
    pub path: String,
    pub name: String,
    pub reviver_name: String,
    pub resolver_name: String,
    pub setter_name: String,
    pub source_digests: Vec<(String, String)>,
    pub root_prefix: Option<String>,
    pub slice_offset: usize,
    pub reentrancy_mode: ReentrancyMode,
    pub checks_placeholder_identity: bool,
    pub setter: PathSetterModel,
    pub sites: Vec<ReviverPollutionSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ReviverPollutionProgramIr {
    pub pairs: Vec<ReviverPollutionIr>,
}

// ---------------------------------------------------------------------------
// Program + FlowBody Extractor (Zero Parser::new, Zero Silent Caps)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ModuleEnv {
    string_sets: BTreeMap<Place, BTreeSet<String>>,
    strings: BTreeMap<Place, String>,
    closures: BTreeMap<Place, FunctionId>,
    null_proto: BTreeSet<Place>,
    maps: BTreeSet<Place>,
    key_pred_cache: RefCell<BTreeMap<(FunctionId, String), EvalOutcome>>,
    non_null_obj_cache: RefCell<BTreeMap<FunctionId, bool>>,
    own_prop_cache: RefCell<BTreeMap<FunctionId, bool>>,
    in_progress: RefCell<BTreeSet<FunctionId>>,
}

struct CallIndex {
    callers_of: Vec<Vec<(FunctionId, u32)>>,
    importers_of: BTreeMap<FileId, Vec<FileId>>,
    factory_to_resolvers: BTreeMap<FunctionId, BTreeSet<FunctionId>>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum PathField {
    Prop(String),
    TupleIndex(u32),
    SelfValue,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum QueueId {
    Place(Place),
    ObjectField { place: Place, field: String },
    ClassField { file: FileId, class: String, field: String },
    Param { func: FunctionId, param: usize, field: Option<String> },
}

#[derive(Debug, Clone)]
enum SetterAnalysis {
    MultiSegment { model: PathSetterModel, site: ReviverPollutionSite, file_id: FileId, name: String },
    SingleSegmentFlat { site: ReviverPollutionSite },
    MapTarget { site: ReviverPollutionSite },
    ExternalOrOpaque { name: String, site: ReviverPollutionSite },
    NotASetter,
}

#[derive(Debug, Clone)]
struct ReviverCandidate {
    file_id: FileId,
    fn_id: FunctionId,
    factory_id: Option<FunctionId>,
    factory_name: String,
    site: ReviverPollutionSite,
    root_prefix: Option<String>,
    reentrancy_mode: ReentrancyMode,
    queues: Vec<QueueId>,
    path_field: Option<PathField>,
    is_inline_only: bool,
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
struct ResolverCandidate {
    file_id: FileId,
    fn_id: FunctionId,
    name: String,
    site: ReviverPollutionSite,
    root_prefix: Option<String>,
    slice_offset: usize,
    checks_placeholder_identity: bool,
    setter: SetterAnalysis,
    target_null_proto_or_map: bool,
    queues: Vec<QueueId>,
    path_field_used: Option<PathField>,
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuiltinCall {
    JsonParse,
    ObjectHasOwn,
    HasOwnProperty,
    ObjectCreateNull,
    ObjectDefineProperty,
    ObjectIs,
    ObjectFreeze,
    NewSet,
    NewMap,
    ArrayFrom,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CalleeTarget {
    Function(FunctionId),
    Builtin(BuiltinCall),
    ExternalImport(String),
    Param(usize),
    Method { receiver: Local, name: String },
    Unknown,
}

struct BodyInfo<'p> {
    program: &'p Program,
    env: &'p ModuleEnv,
    file: FileId,
    facts: &'p FileFacts,
    fn_id: Option<FunctionId>,
    body: &'p FlowBody,
    def_count: Vec<u32>,
    single_def: Vec<Option<u32>>,
    strings: BTreeMap<Local, String>,
    numbers: BTreeMap<Local, f64>,
    bools: BTreeMap<Local, bool>,
    string_sets: BTreeMap<Local, BTreeSet<String>>,
    closures: BTreeMap<Local, FunctionId>,
    is_null_proto: BTreeSet<Local>,
    is_map: BTreeSet<Local>,
    outer_slot: BTreeMap<Local, Slot>,
    object_fields: BTreeMap<Local, BTreeMap<String, Local>>,
    global_name: BTreeMap<Local, &'p str>,
    has_own_prop_fn: BTreeSet<Local>,
}

impl<'p> BodyInfo<'p> {
    fn new(program: &'p Program, env: &'p ModuleEnv, owner: Body) -> Option<Self> {
        let body = owner.flow(program)?;
        if body.opaque {
            return None;
        }
        let file = owner.file(program);
        let facts = &program.files[file];
        let fn_id = match owner {
            Body::Function(id) => Some(id),
            Body::Module(_) => None,
        };
        let n = body.locals.len();
        let mut def_count = vec![0u32; n];
        let mut single_def = vec![None; n];
        for (at, op) in body.ops.iter().enumerate() {
            if let Some(to) = op.defines() {
                def_count[to as usize] += 1;
                single_def[to as usize] = Some(at as u32);
            }
        }
        for (slot, &count) in single_def.iter_mut().zip(&def_count) {
            if count != 1 {
                *slot = None;
            }
        }

        let mut info = Self {
            program,
            env,
            file,
            facts,
            fn_id,
            body,
            def_count,
            single_def,
            strings: BTreeMap::new(),
            numbers: BTreeMap::new(),
            bools: BTreeMap::new(),
            string_sets: BTreeMap::new(),
            closures: BTreeMap::new(),
            is_null_proto: BTreeSet::new(),
            is_map: BTreeSet::new(),
            outer_slot: BTreeMap::new(),
            object_fields: BTreeMap::new(),
            global_name: BTreeMap::new(),
            has_own_prop_fn: BTreeSet::new(),
        };

        for (idx, local) in body.locals.iter().enumerate() {
            if local.tag == TyTag::Map {
                info.is_map.insert(idx as Local);
            }
        }

        info.populate();
        Some(info)
    }

    fn atom(&self, atom: u32) -> &'p str {
        &self.facts.atoms[atom as usize]
    }

    fn populate(&mut self) {
        let mut obj_prototype: BTreeSet<Local> = BTreeSet::new();
        for &(block, _) in &self.body.order {
            for (at, op) in self.body.block_ops(block) {
                match *op {
                    Op::Const { to, ref value } => match *value {
                        Const::String(a) => {
                            self.strings.insert(to, self.atom(a).to_string());
                        }
                        Const::Number(v) => {
                            self.numbers.insert(to, v);
                        }
                        Const::Bool(b) => {
                            self.bools.insert(to, b);
                        }
                        _ => {}
                    },
                    Op::Closure { to, function } => {
                        let id = self.program.functions_of(self.file).start + function;
                        self.closures.insert(to, id);
                    }
                    Op::Copy { to, from } | Op::Assert { to, from, .. } => {
                        if let Some(s) = self.strings.get(&from).cloned() {
                            self.strings.insert(to, s);
                        }
                        if let Some(&v) = self.numbers.get(&from) {
                            self.numbers.insert(to, v);
                        }
                        if let Some(&b) = self.bools.get(&from) {
                            self.bools.insert(to, b);
                        }
                        if let Some(set) = self.string_sets.get(&from).cloned() {
                            self.string_sets.insert(to, set);
                        }
                        if let Some(&id) = self.closures.get(&from) {
                            self.closures.insert(to, id);
                        }
                        if self.is_null_proto.contains(&from) {
                            self.is_null_proto.insert(to);
                        }
                        if self.is_map.contains(&from) {
                            self.is_map.insert(to);
                        }
                        if let Some(slot) = self.outer_slot.get(&from).cloned() {
                            self.outer_slot.insert(to, slot);
                        }
                        if let Some(&g) = self.global_name.get(&from) {
                            self.global_name.insert(to, g);
                        }
                        if self.has_own_prop_fn.contains(&from) {
                            self.has_own_prop_fn.insert(to);
                        }
                    }
                    Op::LoadOuter { to, ref slot } => {
                        self.outer_slot.insert(to, slot.clone());
                        if let Slot::Global(a) = *slot {
                            self.global_name.insert(to, self.atom(a));
                        }
                        if let Some(place) = Place::binding(self.program, self.file, slot, None) {
                            if let Some(set) = self.env.string_sets.get(&place) {
                                self.string_sets.insert(to, set.clone());
                            }
                            if let Some(s) = self.env.strings.get(&place) {
                                self.strings.insert(to, s.clone());
                            }
                            if let Some(&id) = self.env.closures.get(&place) {
                                self.closures.insert(to, id);
                            }
                            if self.env.null_proto.contains(&place) {
                                self.is_null_proto.insert(to);
                            }
                            if self.env.maps.contains(&place) {
                                self.is_map.insert(to);
                            }
                        }
                    }
                    Op::Store { base, ref key, from } => match *key {
                        Key::Static(a) => {
                            let k = self.atom(a).to_string();
                            self.object_fields.entry(base).or_default().insert(k.clone(), from);
                            if self.bools.get(&from).copied() == Some(true) || self.numbers.get(&from).copied().is_some_and(|n| n != 0.0) {
                                self.string_sets.entry(base).or_default().insert(k);
                            }
                        }
                        Key::Index(_) => {
                            if let Some(s) = self.strings.get(&from).cloned() {
                                self.string_sets.entry(base).or_default().insert(s);
                            }
                        }
                        Key::Dynamic(_) => {}
                    },
                    Op::Load { to, base, key: Key::Static(a) } => {
                        let key = self.atom(a);
                        if self.global_name.get(&base) == Some(&"Object") && key == "prototype" {
                            obj_prototype.insert(to);
                        } else if key == "hasOwnProperty"
                            && (obj_prototype.contains(&base)
                                || matches!(
                                    self.single_def[base as usize].map(|d| &self.body.ops[d as usize]),
                                    Some(Op::Alloc { kind: AllocKind::Object, .. })
                                ))
                        {
                            self.has_own_prop_fn.insert(to);
                        } else if let Some(&val) = self.object_fields.get(&base).and_then(|m| m.get(key))
                            && let Some(&id) = self.closures.get(&val)
                        {
                            self.closures.insert(to, id);
                        }
                    }
                    Op::Call { to, ref args, .. } => match self.resolve_callee(at) {
                        CalleeTarget::Builtin(BuiltinCall::ObjectCreateNull) => {
                            self.is_null_proto.insert(to);
                        }
                        CalleeTarget::Builtin(BuiltinCall::NewMap) => {
                            self.is_map.insert(to);
                        }
                        CalleeTarget::Builtin(BuiltinCall::NewSet) => {
                            if let Some(arg0) = args.first()
                                && let Some(set) = self.string_sets.get(&arg0.value).cloned()
                            {
                                self.string_sets.insert(to, set);
                            }
                        }
                        CalleeTarget::Builtin(BuiltinCall::ObjectFreeze) => {
                            if let Some(arg0) = args.first()
                                && let Some(set) = self.string_sets.get(&arg0.value).cloned()
                            {
                                self.string_sets.insert(to, set);
                            }
                        }
                        CalleeTarget::Method { receiver, ref name } if name == "add" => {
                            if let Some(arg0) = args.first()
                                && let Some(s) = self.strings.get(&arg0.value).cloned()
                            {
                                self.string_sets.entry(receiver).or_default().insert(s);
                            }
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
    }

    /// Resolves single-def copy/assert chains without collapsing mutable multi-def variables.
    fn alias(&self, mut local: Local) -> Local {
        let mut seen = BTreeSet::new();
        while seen.insert(local) {
            let Some(def) = self.single_def[local as usize] else { break };
            match self.body.ops[def as usize] {
                Op::Copy { from, .. } | Op::Assert { from, .. } => {
                    if self.def_count[from as usize] > 1 && self.body.locals[local as usize].name.is_some() {
                        break;
                    }
                    local = from;
                }
                _ => break,
            }
        }
        local
    }

    fn resolve_callee(&self, op_idx: u32) -> CalleeTarget {
        let Op::Call { callee, this, args, new, .. } = &self.body.ops[op_idx as usize] else {
            return CalleeTarget::Unknown;
        };

        let method_name = match *callee {
            CalleeRef::Member { key } => Some(self.atom(key)),
            CalleeRef::Site(site) => {
                self.fn_id.and_then(|fid| self.program.function(fid).calls.get(site as usize)).map(|c| c.name.as_str())
            }
            _ => None,
        };

        if *new {
            let ctor_name = match *callee {
                CalleeRef::Global(k) => Some(self.atom(k)),
                CalleeRef::Value(v) => self.global_name.get(&self.alias(v)).copied(),
                CalleeRef::Site(site) => self.fn_id.and_then(|fid| {
                    let call = &self.program.function(fid).calls[site as usize];
                    (call.callee == Callee::Unknown).then_some(call.name.as_str())
                }),
                CalleeRef::Member { .. } => None,
            };
            if ctor_name == Some("Set") {
                return CalleeTarget::Builtin(BuiltinCall::NewSet);
            }
            if ctor_name == Some("Map") {
                return CalleeTarget::Builtin(BuiltinCall::NewMap);
            }
        }

        if let Some(recv) = *this
            && let Some(mname) = method_name
        {
            let r = self.alias(recv);
            if self.global_name.get(&r) == Some(&"JSON") && mname == "parse" {
                return CalleeTarget::Builtin(BuiltinCall::JsonParse);
            }
            if self.global_name.get(&r) == Some(&"Object") {
                match mname {
                    "hasOwn" => return CalleeTarget::Builtin(BuiltinCall::ObjectHasOwn),
                    "defineProperty" => return CalleeTarget::Builtin(BuiltinCall::ObjectDefineProperty),
                    "is" => return CalleeTarget::Builtin(BuiltinCall::ObjectIs),
                    "freeze" => return CalleeTarget::Builtin(BuiltinCall::ObjectFreeze),
                    "create" if args.first().is_some_and(|a| self.is_null_const(a.value)) => {
                        return CalleeTarget::Builtin(BuiltinCall::ObjectCreateNull);
                    }
                    _ => {}
                }
            }
            if self.global_name.get(&r) == Some(&"Array") && mname == "from" {
                return CalleeTarget::Builtin(BuiltinCall::ArrayFrom);
            }
            if mname == "call" && self.has_own_prop_fn.contains(&r) {
                return CalleeTarget::Builtin(BuiltinCall::HasOwnProperty);
            }
            if mname == "hasOwnProperty" {
                return CalleeTarget::Builtin(BuiltinCall::HasOwnProperty);
            }
        }

        match *callee {
            CalleeRef::Site(site) => {
                if let Some(fid) = self.fn_id {
                    if let Some(target) = self.program.calls.targets[fid].get(site as usize).copied().flatten() {
                        return CalleeTarget::Function(target);
                    }
                    if let Some(call) = self.program.function(fid).calls.get(site as usize) {
                        if let Callee::Import { import, name } = &call.callee {
                            if let Some((decl_file, decl_name)) = self.program.linker().declared(self.file, *import, name) {
                                let local_name = Body::Module(decl_file)
                                    .flow(self.program)
                                    .and_then(|b| b.export_bindings.get(decl_name))
                                    .map_or(decl_name, |&a| self.program.files[decl_file].atoms[a as usize].as_str());
                                let place = Place(Root::Module(decl_file), Selector::Field(local_name.into()));
                                if let Some(&target) = self.env.closures.get(&place) {
                                    return CalleeTarget::Function(target);
                                }
                            }
                            if matches!(
                                self.program.resolutions[self.file][*import],
                                Resolution::External(_) | Resolution::Unresolved | Resolution::File(_)
                            ) {
                                return CalleeTarget::ExternalImport(call.name.clone());
                            }
                        }
                        if let Some(recv) = *this {
                            return CalleeTarget::Method { receiver: recv, name: call.name.clone() };
                        }
                    }
                }
                CalleeTarget::Unknown
            }
            CalleeRef::Member { key } => {
                if let Some(recv) = *this {
                    CalleeTarget::Method { receiver: recv, name: self.atom(key).to_string() }
                } else {
                    CalleeTarget::Unknown
                }
            }
            CalleeRef::Value(v) => {
                let a = self.alias(v);
                if (a as usize) < self.body.params as usize {
                    return CalleeTarget::Param(a as usize);
                }
                if let Some(&id) = self.closures.get(&a) {
                    return CalleeTarget::Function(id);
                }
                if let Some(slot) = self.outer_slot.get(&a) {
                    if let Some(place) = Place::binding(self.program, self.file, slot, None)
                        && let Some(&id) = self.env.closures.get(&place)
                    {
                        return CalleeTarget::Function(id);
                    }
                    if let Slot::Captured { function, local } = *slot {
                        let parent_id = self.program.functions_of(self.file).start + function;
                        if let Some(pbody) = Body::Function(parent_id).flow(self.program) {
                            for op in &pbody.ops {
                                if let Op::Closure { to, function: inner } = *op
                                    && to == local
                                {
                                    return CalleeTarget::Function(self.program.functions_of(self.file).start + inner);
                                }
                            }
                        }
                    }
                }
                CalleeTarget::Unknown
            }
            CalleeRef::Global(_) => CalleeTarget::Unknown,
        }
    }

    fn is_null_const(&self, local: Local) -> bool {
        let a = self.alias(local);
        matches!(self.single_def[a as usize].map(|d| &self.body.ops[d as usize]), Some(Op::Const { value: Const::Null, .. }))
    }

    fn is_undefined_const(&self, local: Local) -> bool {
        let a = self.alias(local);
        matches!(self.single_def[a as usize].map(|d| &self.body.ops[d as usize]), Some(Op::Const { value: Const::Undefined, .. }))
    }

    fn site(&self, span: Span, label: impl Into<String>) -> ReviverPollutionSite {
        let path = self.facts.path.as_str();
        let raw = self.program.snapshot.text(&self.facts.path).and_then(|t| t.get(span.start as usize..span.end as usize)).unwrap_or("");
        ReviverPollutionSite {
            path: path.to_string(),
            line: span.line,
            column: span.column,
            label: label.into(),
            excerpt: compact_snippet(raw, 120),
        }
    }

    fn queue_id(&self, local: Local) -> Option<QueueId> {
        let a = self.alias(local);
        if let Some(slot) = self.outer_slot.get(&a)
            && let Some(place) = Place::binding(self.program, self.file, slot, None)
        {
            return Some(QueueId::Place(place));
        }
        if let Some(def) = self.single_def[a as usize] {
            match &self.body.ops[def as usize] {
                Op::Load { base, key: Key::Static(field), .. } => {
                    let field_name = self.atom(*field).to_string();
                    let b = self.alias(*base);
                    if b == self.body.this()
                        && let Some(class) = self.enclosing_class()
                    {
                        return Some(QueueId::ClassField { file: self.file, class, field: field_name });
                    }
                    if let Some(slot) = self.outer_slot.get(&b)
                        && let Some(place) = Place::binding(self.program, self.file, slot, None)
                    {
                        return Some(QueueId::ObjectField { place, field: field_name });
                    }
                    if let Some(fid) = self.fn_id
                        && (b as usize) < self.body.params as usize
                    {
                        return Some(QueueId::Param { func: fid, param: b as usize, field: Some(field_name) });
                    }
                    if let Some(fid) = self.fn_id
                        && self.body.locals[b as usize].captured
                    {
                        return Some(QueueId::ObjectField {
                            place: Place(Root::Closure(fid, None), Selector::Captured(b)),
                            field: field_name,
                        });
                    }
                }
                Op::Call { this: Some(recv), callee, .. } => {
                    let m = match *callee {
                        CalleeRef::Member { key } => Some(self.atom(key)),
                        CalleeRef::Site(s) => {
                            self.fn_id.and_then(|f| self.program.function(f).calls.get(s as usize)).map(|c| c.name.as_str())
                        }
                        _ => None,
                    };
                    if matches!(m, Some("values" | "slice" | "concat")) {
                        return self.queue_id(*recv);
                    }
                }
                Op::Call { args, .. } if matches!(self.resolve_callee(def), CalleeTarget::Builtin(BuiltinCall::ArrayFrom)) => {
                    if let Some(arg0) = args.first() {
                        return self.queue_id(arg0.value);
                    }
                }
                Op::Spread { from, shallow: false, .. } => {
                    return self.queue_id(*from);
                }
                _ => {}
            }
        }
        if let Some(fid) = self.fn_id {
            if (a as usize) < self.body.params as usize {
                return Some(QueueId::Param { func: fid, param: a as usize, field: None });
            }
            if self.body.locals[a as usize].captured {
                return Some(QueueId::Place(Place(Root::Closure(fid, None), Selector::Captured(a))));
            }
        }
        None
    }

    fn enclosing_class(&self) -> Option<String> {
        let fid = self.fn_id?;
        let (file, mut idx) = self.program.calls.functions[fid];
        let funcs = &self.program.files[file].functions;
        loop {
            if let Some(c) = &funcs[idx].class {
                return Some(c.clone());
            }
            idx = funcs[idx].parent?;
        }
    }
}

fn build_module_env(program: &Program) -> ModuleEnv {
    let empty = ModuleEnv::default();
    let mut env = ModuleEnv::default();
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(info) = BodyInfo::new(program, &empty, Body::Module(file)) else { continue };
        for &(block, _) in &info.body.order {
            for (_, op) in info.body.block_ops(block) {
                if let Op::StoreOuter { ref slot, from } = *op
                    && let Some(place) = Place::binding(program, file, slot, None)
                {
                    let a = info.alias(from);
                    if let Some(s) = info.string_sets.get(&a) {
                        env.string_sets.insert(place.clone(), s.clone());
                    }
                    if let Some(s) = info.strings.get(&a) {
                        env.strings.insert(place.clone(), s.clone());
                    }
                    if let Some(&id) = info.closures.get(&a) {
                        env.closures.insert(place.clone(), id);
                    }
                    if info.is_null_proto.contains(&a) {
                        env.null_proto.insert(place.clone());
                    }
                    if info.is_map.contains(&a) {
                        env.maps.insert(place);
                    }
                }
            }
        }
    }
    env
}

fn build_call_index(program: &Program, env: &ModuleEnv) -> CallIndex {
    let n_fns = program.calls.functions.len();
    let mut callers_of: Vec<Vec<(FunctionId, u32)>> = vec![Vec::new(); n_fns];
    let mut importers_of: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    let mut factory_to_resolvers: BTreeMap<FunctionId, BTreeSet<FunctionId>> = BTreeMap::new();

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        for (_, target, _) in program.imports.of(file) {
            importers_of.entry(target).or_default().push(file);
        }
        for fid in program.functions_of(file) {
            let Some(info) = BodyInfo::new(program, env, Body::Function(fid)) else { continue };
            let mut local_origin_call: BTreeMap<Local, FunctionId> = BTreeMap::new();
            for &(block, _) in &info.body.order {
                for (at, op) in info.body.block_ops(block) {
                    match *op {
                        Op::Copy { to, from } | Op::Assert { to, from, .. } => {
                            if let Some(&orig) = local_origin_call.get(&from) {
                                local_origin_call.insert(to, orig);
                            }
                        }
                        Op::Load { to, base, .. } => {
                            if let Some(&orig) = local_origin_call.get(&base) {
                                local_origin_call.insert(to, orig);
                            }
                        }
                        Op::Call { to, ref args, .. } => {
                            if let CalleeTarget::Function(target) = info.resolve_callee(at)
                                && target < n_fns
                            {
                                callers_of[target].push((fid, at));
                                local_origin_call.insert(to, target);
                                for arg in args {
                                    if let Some(&factory) = local_origin_call.get(&arg.value)
                                        && factory != target
                                    {
                                        factory_to_resolvers.entry(factory).or_default().insert(target);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    CallIndex { callers_of, importers_of, factory_to_resolvers }
}

// ---------------------------------------------------------------------------
// CFG Must-Hold Guard Analysis & Key-Predicate Evaluator
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum GuardFact {
    NotKey { local: Local, key: &'static str },
    EqLocal { a: Local, b: Local, negated: bool },
    NonNull(Local),
    TypeOfObject(Local),
    HasOwn { base: Local, key: Local },
    SlotGuarded(Slot),
}

impl GuardFact {
    fn mentions(&self, local: Local) -> bool {
        match *self {
            Self::NotKey { local: l, .. } | Self::NonNull(l) | Self::TypeOfObject(l) => l == local,
            Self::EqLocal { a, b, .. } => a == local || b == local,
            Self::HasOwn { base, key } => base == local || key == local,
            Self::SlotGuarded(_) => false,
        }
    }

    fn eq_pair(a: Local, b: Local, negated: bool) -> Self {
        if a <= b { Self::EqLocal { a, b, negated } } else { Self::EqLocal { a: b, b: a, negated } }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalOutcome {
    Returns(bool),
    Throws,
    Unknown,
}

/// Evaluates a 1-arg key predicate or assertion helper on a concrete key literal (`"__proto__"`,
/// `"constructor"`, `"prototype"`), following nested helpers via `Program.calls`.
fn eval_key_predicate(program: &Program, env: &ModuleEnv, fn_id: FunctionId, key: &str, depth: usize) -> EvalOutcome {
    if depth >= MAX_HELPER_FRAMES {
        return EvalOutcome::Unknown;
    }
    if let Some(&cached) = env.key_pred_cache.borrow().get(&(fn_id, key.to_string())) {
        return cached;
    }
    if !env.in_progress.borrow_mut().insert(fn_id) {
        return EvalOutcome::Unknown;
    }
    let result = eval_key_predicate_uncached(program, env, fn_id, key, depth);
    env.in_progress.borrow_mut().remove(&fn_id);
    env.key_pred_cache.borrow_mut().insert((fn_id, key.to_string()), result);
    result
}

fn eval_key_predicate_uncached(program: &Program, env: &ModuleEnv, fn_id: FunctionId, key: &str, depth: usize) -> EvalOutcome {
    if depth >= MAX_HELPER_FRAMES {
        return EvalOutcome::Unknown;
    }
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else {
        return EvalOutcome::Unknown;
    };
    if info.body.params == 0 || info.body.blocks.is_empty() {
        return EvalOutcome::Unknown;
    }

    #[derive(Clone)]
    enum Val {
        Str(String),
        Bool(bool),
        Unknown,
    }

    let mut vals: Vec<Val> = vec![Val::Unknown; info.body.locals.len()];
    vals[0] = Val::Str(key.to_string());

    let mut block: BlockId = 0;
    let mut steps = 0usize;
    while steps < 128 {
        steps += 1;
        for (at, op) in info.body.block_ops(block) {
            match *op {
                Op::Const { to, ref value } => {
                    vals[to as usize] = match *value {
                        Const::String(a) => Val::Str(info.atom(a).to_string()),
                        Const::Bool(b) => Val::Bool(b),
                        _ => Val::Unknown,
                    };
                }
                Op::Copy { to, from } | Op::Assert { to, from, .. } => {
                    vals[to as usize] = vals[from as usize].clone();
                }
                Op::Unary { to, op: UnOp::Not, a } => {
                    vals[to as usize] = match vals[a as usize] {
                        Val::Bool(b) => Val::Bool(!b),
                        _ => Val::Unknown,
                    };
                }
                Op::Binary { to, op: bop, a, b } => {
                    let res = match (&vals[a as usize], &vals[b as usize], bop) {
                        (Val::Str(x), Val::Str(y), BinOp::StrictEq | BinOp::Eq) => Some(x == y),
                        (Val::Str(x), Val::Str(y), BinOp::StrictNotEq | BinOp::NotEq) => Some(x != y),
                        (Val::Bool(x), Val::Bool(y), BinOp::StrictEq | BinOp::Eq) => Some(x == y),
                        (Val::Bool(x), Val::Bool(y), BinOp::StrictNotEq | BinOp::NotEq) => Some(x != y),
                        _ => None,
                    };
                    vals[to as usize] = res.map_or(Val::Unknown, Val::Bool);
                }
                Op::Call { to, ref args, .. } => {
                    vals[to as usize] = match info.resolve_callee(at) {
                        CalleeTarget::Method { receiver, ref name } => match (name.as_str(), args.first()) {
                            ("has" | "includes", Some(arg0)) => {
                                match (info.string_sets.get(&info.alias(receiver)), &vals[arg0.value as usize]) {
                                    (Some(set), Val::Str(s)) => Val::Bool(set.contains(s)),
                                    _ => Val::Unknown,
                                }
                            }
                            ("startsWith", Some(arg0)) => match (&vals[receiver as usize], &vals[arg0.value as usize]) {
                                (Val::Str(s), Val::Str(prefix)) => Val::Bool(s.starts_with(prefix.as_str())),
                                _ => Val::Unknown,
                            },
                            _ => Val::Unknown,
                        },
                        CalleeTarget::Function(target) if args.len() == 1 => match &vals[args[0].value as usize] {
                            Val::Str(s) => match eval_key_predicate(program, env, target, s, depth + 1) {
                                EvalOutcome::Returns(b) => Val::Bool(b),
                                EvalOutcome::Throws => return EvalOutcome::Throws,
                                EvalOutcome::Unknown => Val::Unknown,
                            },
                            _ => Val::Unknown,
                        },
                        _ => Val::Unknown,
                    };
                }
                _ => {
                    if let Some(to) = op.defines() {
                        vals[to as usize] = Val::Unknown;
                    }
                }
            }
        }
        match info.body.blocks[block as usize].term {
            Term::Goto(next) => block = next,
            Term::Return(Some(r)) => {
                return match vals[r as usize] {
                    Val::Bool(b) => EvalOutcome::Returns(b),
                    _ => EvalOutcome::Unknown,
                };
            }
            Term::Return(None) => return EvalOutcome::Unknown,
            Term::Throw(_) => return EvalOutcome::Throws,
            Term::Unreachable => return EvalOutcome::Unknown,
            Term::Branch { on, ref test, then, otherwise } => {
                let cond = match *test {
                    Test::Truthy => match vals[on as usize] {
                        Val::Bool(b) => Some(b),
                        _ => None,
                    },
                    Test::Eq { other, .. } => match (&vals[on as usize], &vals[other as usize]) {
                        (Val::Str(x), Val::Str(y)) => Some(x == y),
                        (Val::Bool(x), Val::Bool(y)) => Some(x == y),
                        _ => None,
                    },
                    Test::In { key: k } => match (info.string_sets.get(&info.alias(on)), &vals[k as usize]) {
                        (Some(set), Val::Str(s)) => Some(set.contains(s)),
                        _ => None,
                    },
                    Test::Call(call_op) => {
                        if let Op::Call { to, .. } = info.body.ops[call_op as usize]
                            && let Val::Bool(b) = vals[to as usize]
                        {
                            Some(b)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                match cond {
                    Some(true) => block = then,
                    Some(false) => block = otherwise,
                    None => return EvalOutcome::Unknown,
                }
            }
        }
    }
    EvalOutcome::Unknown
}

fn helper_checks_non_null_object(program: &Program, env: &ModuleEnv, fn_id: FunctionId, depth: usize) -> bool {
    if depth >= MAX_HELPER_FRAMES {
        return false;
    }
    if let Some(&cached) = env.non_null_obj_cache.borrow().get(&fn_id) {
        return cached;
    }
    if !env.in_progress.borrow_mut().insert(fn_id) {
        return false;
    }
    let result = helper_checks_non_null_object_uncached(program, env, fn_id, depth);
    env.in_progress.borrow_mut().remove(&fn_id);
    env.non_null_obj_cache.borrow_mut().insert(fn_id, result);
    result
}

fn helper_checks_non_null_object_uncached(program: &Program, env: &ModuleEnv, fn_id: FunctionId, depth: usize) -> bool {
    if depth >= MAX_HELPER_FRAMES {
        return false;
    }
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else { return false };
    if info.body.params == 0 {
        return false;
    }
    let p0: Local = 0;
    let guards = compute_block_guards(&info, depth + 1);
    let mut saw_true_return = false;
    for &(block, _) in &info.body.order {
        if let Term::Return(Some(ret)) = info.body.blocks[block as usize].term {
            let end_facts = facts_at_block_end(&info, &guards[block as usize], block, depth + 1);
            let returns_false = info.bools.get(&info.alias(ret)).copied() == Some(false);
            if returns_false {
                continue;
            }
            let ret_ok = if info.bools.get(&info.alias(ret)).copied() == Some(true) {
                end_facts.contains(&GuardFact::NonNull(p0)) && end_facts.contains(&GuardFact::TypeOfObject(p0))
            } else {
                let mut tmp = end_facts.clone();
                extract_expr_facts(&info, ret, true, &mut tmp, depth + 1);
                tmp.contains(&GuardFact::NonNull(p0)) && tmp.contains(&GuardFact::TypeOfObject(p0))
            };
            if !ret_ok {
                return false;
            }
            saw_true_return = true;
        }
    }
    saw_true_return
}

fn helper_checks_own_prop(program: &Program, env: &ModuleEnv, fn_id: FunctionId, depth: usize) -> bool {
    if depth >= MAX_HELPER_FRAMES {
        return false;
    }
    if let Some(&cached) = env.own_prop_cache.borrow().get(&fn_id) {
        return cached;
    }
    if !env.in_progress.borrow_mut().insert(fn_id) {
        return false;
    }
    let result = helper_checks_own_prop_uncached(program, env, fn_id, depth);
    env.in_progress.borrow_mut().remove(&fn_id);
    env.own_prop_cache.borrow_mut().insert(fn_id, result);
    result
}

fn helper_checks_own_prop_uncached(program: &Program, env: &ModuleEnv, fn_id: FunctionId, depth: usize) -> bool {
    if depth >= MAX_HELPER_FRAMES {
        return false;
    }
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else { return false };
    if info.body.params < 2 {
        return false;
    }
    let (p0, p1): (Local, Local) = (0, 1);
    let mut saw_return = false;
    for &(block, _) in &info.body.order {
        if let Term::Return(Some(ret)) = info.body.blocks[block as usize].term {
            let mut tmp = BTreeSet::new();
            extract_expr_facts(&info, ret, true, &mut tmp, depth + 1);
            if !tmp.contains(&GuardFact::HasOwn { base: p0, key: p1 }) {
                return false;
            }
            saw_return = true;
        }
    }
    saw_return
}

fn extract_call_facts(info: &BodyInfo<'_>, call_op: u32, positive: bool, out: &mut BTreeSet<GuardFact>, depth: usize) {
    let Op::Call { args, this, .. } = &info.body.ops[call_op as usize] else { return };
    match info.resolve_callee(call_op) {
        CalleeTarget::Builtin(BuiltinCall::ObjectHasOwn) => {
            if positive && args.len() >= 2 {
                out.insert(GuardFact::HasOwn { base: info.alias(args[0].value), key: info.alias(args[1].value) });
            }
        }
        CalleeTarget::Builtin(BuiltinCall::HasOwnProperty) => {
            if positive {
                if args.len() >= 2 {
                    out.insert(GuardFact::HasOwn { base: info.alias(args[0].value), key: info.alias(args[1].value) });
                } else if let (Some(recv), Some(k)) = (*this, args.first()) {
                    out.insert(GuardFact::HasOwn { base: info.alias(recv), key: info.alias(k.value) });
                }
            }
        }
        CalleeTarget::Builtin(BuiltinCall::ObjectIs) => {
            if args.len() >= 2 {
                out.insert(GuardFact::eq_pair(info.alias(args[0].value), info.alias(args[1].value), !positive));
            }
        }
        CalleeTarget::Method { receiver, ref name } if matches!(name.as_str(), "has" | "includes") => {
            if let Some(arg0) = args.first()
                && let Some(set) = info.string_sets.get(&info.alias(receiver))
            {
                let seg = info.alias(arg0.value);
                if !positive {
                    for &dk in &DANGEROUS_KEYS {
                        if set.contains(dk) {
                            out.insert(GuardFact::NotKey { local: seg, key: dk });
                        }
                    }
                } else if !set.is_empty() {
                    for &dk in &DANGEROUS_KEYS {
                        if !set.contains(dk) {
                            out.insert(GuardFact::NotKey { local: seg, key: dk });
                        }
                    }
                }
            }
        }
        CalleeTarget::Function(target) if depth < MAX_HELPER_FRAMES => {
            if args.len() == 1 {
                let seg = info.alias(args[0].value);
                for &dk in &DANGEROUS_KEYS {
                    match eval_key_predicate(info.program, info.env, target, dk, depth + 1) {
                        EvalOutcome::Returns(true) if !positive => {
                            out.insert(GuardFact::NotKey { local: seg, key: dk });
                        }
                        EvalOutcome::Returns(false) if positive => {
                            out.insert(GuardFact::NotKey { local: seg, key: dk });
                        }
                        EvalOutcome::Throws => {
                            out.insert(GuardFact::NotKey { local: seg, key: dk });
                        }
                        _ => {}
                    }
                }
                if positive && helper_checks_non_null_object(info.program, info.env, target, depth + 1) {
                    out.insert(GuardFact::NonNull(seg));
                    out.insert(GuardFact::TypeOfObject(seg));
                }
            } else if args.len() == 2 && positive && helper_checks_own_prop(info.program, info.env, target, depth + 1) {
                out.insert(GuardFact::HasOwn { base: info.alias(args[0].value), key: info.alias(args[1].value) });
            }
        }
        _ => {}
    }
}

fn extract_expr_facts(info: &BodyInfo<'_>, local: Local, positive: bool, out: &mut BTreeSet<GuardFact>, depth: usize) {
    let a = info.alias(local);
    if !positive && let Some(slot) = info.outer_slot.get(&a) {
        out.insert(GuardFact::SlotGuarded(slot.clone()));
    }
    let Some(def) = info.single_def[a as usize] else { return };
    match info.body.ops[def as usize] {
        Op::Call { .. } => extract_call_facts(info, def, positive, out, depth),
        Op::Unary { op: UnOp::Not, a: inner, .. } => extract_expr_facts(info, inner, !positive, out, depth),
        Op::Binary { op: bop, a: lhs, b: rhs, .. } => {
            let (la, rb) = (info.alias(lhs), info.alias(rhs));
            match bop {
                BinOp::StrictEq | BinOp::Eq | BinOp::StrictNotEq | BinOp::NotEq => {
                    let is_eq = matches!(bop, BinOp::StrictEq | BinOp::Eq);
                    let holds_eq = is_eq == positive;
                    extract_eq_facts(info, la, rb, holds_eq, out);
                }
                BinOp::Gt | BinOp::Ge => {
                    if !positive
                        && info.numbers.get(&rb).is_some_and(|&n| n >= 0.0)
                        && let Some(slot) = info.outer_slot.get(&la)
                    {
                        out.insert(GuardFact::SlotGuarded(slot.clone()));
                    }
                }
                BinOp::Lt | BinOp::Le => {
                    if positive
                        && info.numbers.get(&rb).is_some_and(|&n| n <= 1.0)
                        && let Some(slot) = info.outer_slot.get(&la)
                    {
                        out.insert(GuardFact::SlotGuarded(slot.clone()));
                    }
                }
                BinOp::In => {
                    if !positive && let Some(set) = info.string_sets.get(&rb) {
                        for &dk in &DANGEROUS_KEYS {
                            if set.contains(dk) {
                                out.insert(GuardFact::NotKey { local: la, key: dk });
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn extract_eq_facts(info: &BodyInfo<'_>, a: Local, b: Local, equal: bool, out: &mut BTreeSet<GuardFact>) {
    out.insert(GuardFact::eq_pair(a, b, !equal));
    let check_pair = |var: Local, lit: Local, out: &mut BTreeSet<GuardFact>| {
        if let Some(s) = info.strings.get(&lit) {
            if !equal {
                for &dk in &DANGEROUS_KEYS {
                    if s == dk {
                        out.insert(GuardFact::NotKey { local: var, key: dk });
                    }
                }
            }
            if let Some(def) = info.single_def[var as usize]
                && let Op::Unary { op: UnOp::TypeOf, a: operand, .. } = info.body.ops[def as usize]
                && equal
                && s == "object"
            {
                out.insert(GuardFact::TypeOfObject(info.alias(operand)));
            }
        }
        if !equal && (info.is_null_const(lit) || info.is_undefined_const(lit)) {
            out.insert(GuardFact::NonNull(var));
        }
        if equal
            && (info.numbers.get(&lit) == Some(&0.0) || info.bools.get(&lit) == Some(&false))
            && let Some(slot) = info.outer_slot.get(&var)
        {
            out.insert(GuardFact::SlotGuarded(slot.clone()));
        }
        if !equal
            && info.bools.get(&lit) == Some(&true)
            && let Some(slot) = info.outer_slot.get(&var)
        {
            out.insert(GuardFact::SlotGuarded(slot.clone()));
        }
    };
    check_pair(a, b, out);
    check_pair(b, a, out);
}

fn apply_op_to_facts(info: &BodyInfo<'_>, at: u32, facts: &mut BTreeSet<GuardFact>, depth: usize) {
    let op = &info.body.ops[at as usize];
    if let Some(to) = op.defines()
        && info.def_count[to as usize] > 1
    {
        facts.retain(|f| !f.mentions(to));
    }
    if let Op::Call { args, .. } = op {
        match info.resolve_callee(at) {
            CalleeTarget::Function(target) if depth < MAX_HELPER_FRAMES => {
                if args.len() == 1 {
                    let arg0 = info.alias(args[0].value);
                    for &dk in &DANGEROUS_KEYS {
                        if eval_key_predicate(info.program, info.env, target, dk, depth + 1) == EvalOutcome::Throws {
                            facts.insert(GuardFact::NotKey { local: arg0, key: dk });
                        }
                    }
                    if is_assertion_helper(info.program, info.env, target) {
                        extract_expr_facts(info, args[0].value, true, facts, depth + 1);
                    }
                }
            }
            CalleeTarget::Unknown => {
                // Ambient assertion declarations (`declare function assert(cond): asserts cond`).
                if matches!(args.len(), 1 | 2) {
                    extract_expr_facts(info, args[0].value, true, facts, depth);
                }
            }
            _ => {}
        }
    }
}

fn is_assertion_helper(program: &Program, env: &ModuleEnv, fn_id: FunctionId) -> bool {
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else { return false };
    if info.body.params == 0 {
        return false;
    }
    let p0: Local = 0;
    info.body.blocks.iter().any(|b| {
        matches!(
            b.term,
            Term::Branch { on, test: Test::Truthy, then, otherwise }
                if info.alias(on) == p0
                    && matches!(info.body.blocks[otherwise as usize].term, Term::Throw(_))
                    && !matches!(info.body.blocks[then as usize].term, Term::Throw(_))
        )
    })
}

fn compute_block_guards(info: &BodyInfo<'_>, depth: usize) -> Vec<BTreeSet<GuardFact>> {
    let n = info.body.blocks.len();
    let mut in_facts: Vec<Option<BTreeSet<GuardFact>>> = vec![None; n];
    if n == 0 {
        return Vec::new();
    }
    in_facts[0] = Some(BTreeSet::new());

    for _ in 0..4 {
        let mut changed = false;
        for &(block, _) in &info.body.order {
            let Some(mut cur) = in_facts[block as usize].clone() else { continue };
            for (at, _) in info.body.block_ops(block) {
                apply_op_to_facts(info, at, &mut cur, depth);
            }
            match info.body.blocks[block as usize].term {
                Term::Goto(to) => {
                    changed |= merge_in_facts(&mut in_facts[to as usize], &cur);
                }
                Term::Branch { on, ref test, then, otherwise } => {
                    let mut then_facts = cur.clone();
                    let mut else_facts = cur;
                    let on_a = info.alias(on);
                    match *test {
                        Test::Null | Test::Nullish | Test::Undefined => {
                            else_facts.insert(GuardFact::NonNull(on_a));
                        }
                        Test::TypeOf(atom) if info.atom(atom) == "object" => {
                            then_facts.insert(GuardFact::TypeOfObject(on_a));
                        }
                        Test::Truthy => {
                            then_facts.insert(GuardFact::NonNull(on_a));
                            extract_expr_facts(info, on, true, &mut then_facts, depth);
                            extract_expr_facts(info, on, false, &mut else_facts, depth);
                        }
                        Test::Eq { other, .. } => {
                            let other_a = info.alias(other);
                            extract_eq_facts(info, on_a, other_a, true, &mut then_facts);
                            extract_eq_facts(info, on_a, other_a, false, &mut else_facts);
                        }
                        Test::Compare(cmp, other) => {
                            let other_a = info.alias(other);
                            if let Some(slot) = info.outer_slot.get(&on_a) {
                                if matches!(cmp, Cmp::Gt | Cmp::Ge) && info.numbers.get(&other_a).is_some_and(|&v| v >= 0.0) {
                                    else_facts.insert(GuardFact::SlotGuarded(slot.clone()));
                                } else if matches!(cmp, Cmp::Lt | Cmp::Le) && info.numbers.get(&other_a).is_some_and(|&v| v <= 1.0) {
                                    then_facts.insert(GuardFact::SlotGuarded(slot.clone()));
                                }
                            }
                        }
                        Test::In { key } => {
                            if let Some(set) = info.string_sets.get(&on_a) {
                                let k = info.alias(key);
                                for &dk in &DANGEROUS_KEYS {
                                    if set.contains(dk) {
                                        else_facts.insert(GuardFact::NotKey { local: k, key: dk });
                                    }
                                }
                            }
                        }
                        Test::Call(call_op) => {
                            extract_call_facts(info, call_op, true, &mut then_facts, depth);
                            extract_call_facts(info, call_op, false, &mut else_facts, depth);
                        }
                        _ => {}
                    }
                    changed |= merge_in_facts(&mut in_facts[then as usize], &then_facts);
                    changed |= merge_in_facts(&mut in_facts[otherwise as usize], &else_facts);
                }
                Term::Return(_) | Term::Throw(_) | Term::Unreachable => {}
            }
        }
        if !changed {
            break;
        }
    }

    in_facts.into_iter().map(Option::unwrap_or_default).collect()
}

fn merge_in_facts(slot: &mut Option<BTreeSet<GuardFact>>, incoming: &BTreeSet<GuardFact>) -> bool {
    match slot {
        None => {
            *slot = Some(incoming.clone());
            true
        }
        Some(existing) => {
            let before = existing.len();
            existing.retain(|f| incoming.contains(f));
            existing.len() != before
        }
    }
}

fn facts_before_op(
    info: &BodyInfo<'_>,
    block_in: &BTreeSet<GuardFact>,
    block: BlockId,
    target_op: u32,
    depth: usize,
) -> BTreeSet<GuardFact> {
    let mut cur = block_in.clone();
    for (at, _) in info.body.block_ops(block) {
        if at == target_op {
            break;
        }
        apply_op_to_facts(info, at, &mut cur, depth);
    }
    cur
}

fn facts_at_block_end(info: &BodyInfo<'_>, block_in: &BTreeSet<GuardFact>, block: BlockId, depth: usize) -> BTreeSet<GuardFact> {
    let mut cur = block_in.clone();
    for (at, _) in info.body.block_ops(block) {
        apply_op_to_facts(info, at, &mut cur, depth);
    }
    cur
}

// ---------------------------------------------------------------------------
// Step A — Multi-Segment Path Setter Extractor (`FlowBody` + `Program.calls`)
// ---------------------------------------------------------------------------

#[derive(Default, Clone, Copy)]
struct KeyGuardBits {
    proto: bool,
    constructor: bool,
    prototype: bool,
}

impl KeyGuardBits {
    fn from_facts(facts: &BTreeSet<GuardFact>, seg: Local) -> Self {
        Self {
            proto: facts.contains(&GuardFact::NotKey { local: seg, key: "__proto__" }),
            constructor: facts.contains(&GuardFact::NotKey { local: seg, key: "constructor" }),
            prototype: facts.contains(&GuardFact::NotKey { local: seg, key: "prototype" }),
        }
    }

    fn intersect(self, other: Self) -> Self {
        Self {
            proto: self.proto && other.proto,
            constructor: self.constructor && other.constructor,
            prototype: self.prototype && other.prototype,
        }
    }

    fn merge(self, other: Self) -> Self {
        Self {
            proto: self.proto || other.proto,
            constructor: self.constructor || other.constructor,
            prototype: self.prototype || other.prototype,
        }
    }
}

fn analyze_setter_fn(program: &Program, env: &ModuleEnv, fn_id: FunctionId, depth: usize) -> SetterAnalysis {
    if depth >= MAX_HELPER_FRAMES {
        return SetterAnalysis::NotASetter;
    }
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else {
        return SetterAnalysis::NotASetter;
    };
    let func = program.function(fn_id);
    let fn_name = func.name.as_deref().unwrap_or(func.anchor.as_str()).to_string();

    if info.body.params >= 2 {
        // Check direct multi-segment / flat / Map behavior for every (root_param, segs_param) pair.
        let p_count = info.body.params as usize;
        for root_p in 0..p_count {
            for segs_p in 0..p_count {
                if root_p == segs_p {
                    continue;
                }
                let expected_p = (0..p_count).find(|&p| p != root_p && p != segs_p && p >= 3).map(|p| p as Local);
                let result = analyze_setter_in_body(&info, root_p as Local, segs_p as Local, expected_p, &fn_name, func.span, depth);
                if !matches!(result, SetterAnalysis::NotASetter) {
                    return result;
                }
            }
        }

        // Follow delegating wrapper calls (e.g. `export function set(a, b, c) { return inner(a, b, c) }`).
        for &(block, _) in &info.body.order {
            for (at, op) in info.body.block_ops(block) {
                if let Op::Call { args, .. } = op
                    && args.len() >= 2
                    && let CalleeTarget::Function(target) = info.resolve_callee(at)
                    && target != fn_id
                {
                    let sub = analyze_setter_fn(program, env, target, depth + 1);
                    if !matches!(sub, SetterAnalysis::NotASetter) {
                        return sub;
                    }
                }
            }
        }
    }

    SetterAnalysis::NotASetter
}

/// Computes the set of blocks that lie inside a natural loop (can reach some loop head).
fn loop_blocks(body: &FlowBody) -> BTreeSet<BlockId> {
    let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); body.blocks.len()];
    for &(b, _) in &body.order {
        for succ in body.successors(b) {
            preds[succ as usize].push(b);
        }
    }
    let mut heads: BTreeSet<BlockId> = BTreeSet::new();
    for &(b, is_head) in &body.order {
        if is_head {
            heads.insert(b);
        }
    }
    // Find backedges `u -> h` where `h` is a loop head and `u` appears at or after `h` in RPO.
    let mut rpo_pos = vec![usize::MAX; body.blocks.len()];
    for (idx, &(b, _)) in body.order.iter().enumerate() {
        rpo_pos[b as usize] = idx;
    }
    let mut in_loop = BTreeSet::new();
    for &h in &heads {
        let mut stack = Vec::new();
        for &p in &preds[h as usize] {
            if rpo_pos[p as usize] != usize::MAX && rpo_pos[p as usize] >= rpo_pos[h as usize] {
                in_loop.insert(h);
                if in_loop.insert(p) {
                    stack.push(p);
                }
            }
        }
        while let Some(cur) = stack.pop() {
            if cur == h {
                continue;
            }
            for &p in &preds[cur as usize] {
                if rpo_pos[p as usize] >= rpo_pos[h as usize] && in_loop.insert(p) {
                    stack.push(p);
                }
            }
        }
    }
    in_loop
}

fn analyze_setter_in_body(
    info: &BodyInfo<'_>,
    root_local: Local,
    segs_local: Local,
    expected_local: Option<Local>,
    fn_name: &str,
    site_span: Span,
    depth: usize,
) -> SetterAnalysis {
    let body = info.body;
    let in_any_loop = loop_blocks(body);

    // 1. Collect derived segment-array locals (`segs`, `segs.slice(...)`, etc.) and cursor locals.
    let mut seg_arrays: BTreeSet<Local> = BTreeSet::from([segs_local, info.alias(segs_local)]);
    let mut seg_locals: BTreeSet<Local> = BTreeSet::new();
    let mut cur_locals: BTreeSet<Local> = BTreeSet::from([root_local, info.alias(root_local)]);

    for _ in 0..4 {
        let mut changed = false;
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                match *op {
                    Op::Copy { to, from } | Op::Assert { to, from, .. } => {
                        if seg_arrays.contains(&from) {
                            changed |= seg_arrays.insert(to);
                        }
                        if seg_locals.contains(&from) {
                            changed |= seg_locals.insert(to);
                        }
                        if cur_locals.contains(&from) {
                            changed |= cur_locals.insert(to);
                        }
                    }
                    Op::Call { to, this: Some(recv), .. } if seg_arrays.contains(&recv) => {
                        if let CalleeTarget::Method { ref name, .. } = info.resolve_callee(at) {
                            if matches!(name.as_str(), "slice" | "concat") {
                                changed |= seg_arrays.insert(to);
                            } else if matches!(name.as_str(), "at" | "pop" | "shift") {
                                changed |= seg_locals.insert(to);
                            }
                        }
                    }
                    Op::Load { to, base, .. } if seg_arrays.contains(&base) => {
                        if !matches!(op, Op::Load { key: Key::Static(_), .. }) {
                            changed |= seg_locals.insert(to);
                        }
                    }
                    Op::Iterate { to, of, keys: false } if seg_arrays.contains(&of) => {
                        changed |= seg_locals.insert(to);
                    }
                    Op::Load { to, base, key: Key::Dynamic(k) } if cur_locals.contains(&base) && seg_locals.contains(&k) => {
                        changed |= cur_locals.insert(to);
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Check Map.set target.
    for &(block, _) in &body.order {
        for (at, _) in body.block_ops(block) {
            if let CalleeTarget::Method { receiver, ref name } = info.resolve_callee(at)
                && name == "set"
                && cur_locals.contains(&receiver)
                && (info.is_map.contains(&receiver) || info.is_map.contains(&root_local))
            {
                return SetterAnalysis::MapTarget { site: info.site(body.spans[at as usize], "Map.set write") };
            }
        }
    }

    // 3. Identify traversal hops (`cur = cur[seg]` inside a loop or recursive self-call) and final
    //    writes (`cur[last] = val` or `Object.defineProperty(cur, last, ...)`).
    let mut hop_sites: Vec<(BlockId, u32, Local, Local)> = Vec::new();
    let mut write_sites: Vec<(BlockId, u32, Local, Local)> = Vec::new();

    for &(block, _) in &body.order {
        for (at, op) in body.block_ops(block) {
            match *op {
                Op::Load { to, base, key: Key::Dynamic(k) } if cur_locals.contains(&base) && seg_locals.contains(&k) => {
                    // Confirm this load advances a cursor inside a loop (or feeds a recursive self-call).
                    let advances_in_loop = in_any_loop.contains(&block) && is_cursor_step(body, block, at, to, &cur_locals);
                    let feeds_recursive = info.fn_id.is_some_and(|fid| feeds_recursive_call(info, block, to, fid));
                    if advances_in_loop || feeds_recursive {
                        hop_sites.push((block, at, info.alias(base), info.alias(k)));
                    }
                }
                Op::Store { base, key: Key::Dynamic(k), .. } if cur_locals.contains(&base) && seg_locals.contains(&k) => {
                    write_sites.push((block, at, info.alias(base), info.alias(k)));
                }
                Op::Call { ref args, .. }
                    if matches!(info.resolve_callee(at), CalleeTarget::Builtin(BuiltinCall::ObjectDefineProperty))
                        && args.len() >= 2
                        && cur_locals.contains(&args[0].value)
                        && seg_locals.contains(&args[1].value) =>
                {
                    write_sites.push((block, at, info.alias(args[0].value), info.alias(args[1].value)));
                }
                _ => {}
            }
        }
    }

    if !hop_sites.is_empty() && !write_sites.is_empty() {
        let block_guards = compute_block_guards(info, depth);
        let pre_loop_keys = collect_pre_loop_seg_guards(info, &seg_arrays, depth);

        let mut hop_keys: Option<KeyGuardBits> = None;
        let mut checks_own_hop = true;
        let mut checks_non_null_hop = true;

        for &(block, at, cur, seg) in &hop_sites {
            let facts = facts_before_op(info, &block_guards[block as usize], block, at, depth);
            let bits = KeyGuardBits::from_facts(&facts, seg);
            hop_keys = Some(hop_keys.map_or(bits, |acc| acc.intersect(bits)));
            checks_own_hop &= facts.contains(&GuardFact::HasOwn { base: cur, key: seg });
            checks_non_null_hop &= facts.contains(&GuardFact::NonNull(cur)) && facts.contains(&GuardFact::TypeOfObject(cur));
        }

        let mut final_keys: Option<KeyGuardBits> = None;
        let mut checks_own_final = true;
        let mut checks_non_null_final = true;
        let mut checks_expected_placeholder = expected_local.is_some();

        for &(block, at, cur, last) in &write_sites {
            let facts = facts_before_op(info, &block_guards[block as usize], block, at, depth);
            let bits = KeyGuardBits::from_facts(&facts, last);
            final_keys = Some(final_keys.map_or(bits, |acc| acc.intersect(bits)));
            checks_own_final &= facts.contains(&GuardFact::HasOwn { base: cur, key: last });
            checks_non_null_final &= facts.contains(&GuardFact::NonNull(cur)) && facts.contains(&GuardFact::TypeOfObject(cur));
            if let Some(exp) = expected_local {
                let exp_a = info.alias(exp);
                let checked = facts.iter().any(|f| {
                    matches!(f, GuardFact::EqLocal { a, b, negated: false }
                        if (*a == exp_a && is_slot_load(info, *b, cur, last)) || (*b == exp_a && is_slot_load(info, *a, cur, last)))
                });
                checks_expected_placeholder &= checked;
            }
        }

        let hk = hop_keys.unwrap_or_default().merge(pre_loop_keys);
        let fk = final_keys.unwrap_or_default().merge(pre_loop_keys);
        let model = PathSetterModel {
            blocks_proto: hk.proto,
            blocks_constructor: hk.constructor,
            blocks_prototype: hk.prototype,
            blocks_proto_final: fk.proto,
            blocks_constructor_final: fk.constructor,
            blocks_prototype_final: fk.prototype,
            checks_own_hop,
            checks_non_null_object: checks_non_null_hop || checks_non_null_final,
            checks_own_final,
            checks_expected_placeholder,
        };
        return SetterAnalysis::MultiSegment {
            model,
            site: info.site(site_span, format!("multi-segment path setter `{fn_name}`")),
            file_id: info.file,
            name: fn_name.to_string(),
        };
    }

    if hop_sites.is_empty() && !write_sites.is_empty() {
        return SetterAnalysis::SingleSegmentFlat { site: info.site(site_span, format!("single-segment flat write `{fn_name}`")) };
    }

    SetterAnalysis::NotASetter
}

fn is_cursor_step(body: &FlowBody, block: BlockId, load_at: u32, loaded: Local, cur_locals: &BTreeSet<Local>) -> bool {
    // Either the load writes directly into a multi-def cursor local, or copies into one in the loop.
    if body.locals[loaded as usize].name.is_some() && cur_locals.contains(&loaded) {
        return true;
    }
    let range = body.blocks[block as usize].ops.clone();
    for idx in (load_at + 1)..range.end {
        if let Op::Copy { to, from } | Op::Assert { to, from, .. } = body.ops[idx as usize]
            && from == loaded
            && cur_locals.contains(&to)
        {
            return true;
        }
    }
    // Also check immediate successor block (e.g. `const next = cur[seg]; if (!next) ...; cur = next`).
    for succ in body.successors(block) {
        for (_, op) in body.block_ops(succ) {
            if let Op::Copy { to, from } | Op::Assert { to, from, .. } = *op
                && from == loaded
                && cur_locals.contains(&to)
            {
                return true;
            }
        }
    }
    false
}

fn feeds_recursive_call(info: &BodyInfo<'_>, block: BlockId, loaded: Local, fn_id: FunctionId) -> bool {
    for (at, op) in info.body.block_ops(block) {
        if let Op::Call { args, .. } = op
            && info.resolve_callee(at) == CalleeTarget::Function(fn_id)
            && args.iter().any(|a| info.alias(a.value) == info.alias(loaded))
        {
            return true;
        }
    }
    false
}

fn is_slot_load(info: &BodyInfo<'_>, local: Local, cur: Local, key: Local) -> bool {
    let a = info.alias(local);
    let Some(def) = info.single_def[a as usize] else { return false };
    matches!(info.body.ops[def as usize], Op::Load { base, key: Key::Dynamic(k), .. } if info.alias(base) == cur && info.alias(k) == key)
}

/// Checks pre-loop array-wide guards like `if (segments.some(k => FORBIDDEN.has(k))) throw ...`
/// or `if (!segments.every(isSafeKey)) throw ...`.
fn collect_pre_loop_seg_guards(info: &BodyInfo<'_>, seg_arrays: &BTreeSet<Local>, depth: usize) -> KeyGuardBits {
    let mut bits = KeyGuardBits::default();
    if depth >= MAX_HELPER_FRAMES {
        return bits;
    }
    for &(block, _) in &info.body.order {
        let Term::Branch { ref test, then, otherwise, .. } = info.body.blocks[block as usize].term else { continue };
        let call_op = match *test {
            Test::Call(op) => Some(op),
            Test::Truthy => {
                if let Term::Branch { on, .. } = info.body.blocks[block as usize].term {
                    info.single_def[info.alias(on) as usize]
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(op_idx) = call_op else { continue };
        let Op::Call { args, .. } = &info.body.ops[op_idx as usize] else { continue };
        let CalleeTarget::Method { receiver, name } = info.resolve_callee(op_idx) else { continue };
        if !seg_arrays.contains(&receiver) || !matches!(name.as_str(), "some" | "every") {
            continue;
        }
        let Some(cb_arg) = args.first() else { continue };
        let Some(&cb_fn) = info.closures.get(&info.alias(cb_arg.value)) else { continue };
        let then_exits = matches!(info.body.blocks[then as usize].term, Term::Throw(_) | Term::Return(_));
        let else_exits = matches!(info.body.blocks[otherwise as usize].term, Term::Throw(_) | Term::Return(_));
        if name == "some" && then_exits {
            for &dk in &DANGEROUS_KEYS {
                if eval_key_predicate(info.program, info.env, cb_fn, dk, depth + 1) == EvalOutcome::Returns(true) {
                    record_key_bit(&mut bits, dk);
                }
            }
        } else if name == "every" && else_exits {
            for &dk in &DANGEROUS_KEYS {
                if eval_key_predicate(info.program, info.env, cb_fn, dk, depth + 1) == EvalOutcome::Returns(false) {
                    record_key_bit(&mut bits, dk);
                }
            }
        }
    }
    bits
}

fn record_key_bit(bits: &mut KeyGuardBits, key: &str) {
    match key {
        "__proto__" => bits.proto = true,
        "constructor" => bits.constructor = true,
        "prototype" => bits.prototype = true,
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Step B — Deferred-Reviver Collector Extractor (`FlowBody` + `Program.calls`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum RevRole {
    Unknown,
    Path,
    PathZero,
    Value,
    DerivedValue,
    ParserParam,
    Entry(PathField),
    Queue(QueueId),
}

#[derive(Default)]
struct RevTraceResult {
    has_string_disc: bool,
    root_prefix: Option<String>,
    nested_parse: Option<ReentrancyMode>,
    enqueues: Vec<(QueueId, PathField)>,
    called_helpers: BTreeSet<FunctionId>,
    returns_value: bool,
}

fn analyze_reviver_fn(program: &Program, env: &ModuleEnv, fn_id: FunctionId) -> Option<(ReviverCandidate, BTreeSet<FunctionId>)> {
    let info = BodyInfo::new(program, env, Body::Function(fn_id))?;
    if !matches!(info.body.params, 2 | 3) {
        return None;
    }

    let mut initial = vec![RevRole::Unknown; info.body.params as usize];
    initial[0] = RevRole::Path;
    initial[1] = RevRole::Value;
    if info.body.params == 3 {
        initial[2] = RevRole::ParserParam;
    }

    let mut out = RevTraceResult::default();
    let mut visited = BTreeSet::new();
    trace_reviver_body(program, env, fn_id, &initial, &mut visited, &mut out, 0);

    let nested_mode = out.nested_parse?;

    let func = program.function(fn_id);
    let (file, _) = program.calls.functions[fn_id];
    let parent_fn_id = func.parent.map(|p| program.functions_of(file).start + p);
    let factory_name = parent_fn_id
        .and_then(|pid| program.function(pid).name.clone())
        .or_else(|| func.name.clone())
        .or_else(|| func.class.clone())
        .unwrap_or_else(|| func.anchor.clone());

    if out.enqueues.is_empty() {
        // Inline reviver with no deferred queue: emit Unknown abstention only for 3-arg revivers
        // that discriminate `value`, invoke `parser`, and return a replacement.
        if info.body.params == 3 && out.has_string_disc && out.returns_value {
            let site = info.site(func.span, format!("inline reviver `{factory_name}`"));
            return Some((
                ReviverCandidate {
                    file_id: file,
                    fn_id,
                    factory_id: parent_fn_id.or(Some(fn_id)),
                    factory_name,
                    site,
                    root_prefix: out.root_prefix,
                    reentrancy_mode: nested_mode,
                    queues: Vec::new(),
                    path_field: None,
                    is_inline_only: true,
                    unknown_reasons: vec!["inline reviver has no deferred queue or deferred path-setter write".to_string()],
                },
                out.called_helpers,
            ));
        }
        return None;
    }

    let path_field = out.enqueues.first().map(|(_, pf)| pf.clone());
    let mut queues: Vec<QueueId> = out.enqueues.into_iter().map(|(q, _)| q).collect();
    queues.sort();
    queues.dedup();

    let site = info.site(func.span, format!("deferred reviver `{factory_name}`"));
    Some((
        ReviverCandidate {
            file_id: file,
            fn_id,
            factory_id: parent_fn_id.or(Some(fn_id)),
            factory_name,
            site,
            root_prefix: out.root_prefix,
            reentrancy_mode: nested_mode,
            queues,
            path_field,
            is_inline_only: false,
            unknown_reasons: Vec::new(),
        },
        out.called_helpers,
    ))
}

fn trace_reviver_body(
    program: &Program,
    env: &ModuleEnv,
    fn_id: FunctionId,
    inputs: &[RevRole],
    visited: &mut BTreeSet<FunctionId>,
    out: &mut RevTraceResult,
    depth: usize,
) {
    if depth >= MAX_HELPER_FRAMES || !visited.insert(fn_id) {
        return;
    }
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else { return };
    let body = info.body;
    let block_guards = compute_block_guards(&info, depth);

    // Collect outer slots mutated inside this function (for reentrancy depth/boolean guard check).
    let mut mutated_slots: BTreeSet<Slot> = BTreeSet::new();
    for op in &body.ops {
        if let Op::StoreOuter { slot, .. } = op {
            mutated_slots.insert(slot.clone());
        }
    }

    let mut roles = vec![RevRole::Unknown; body.locals.len()];
    for (i, role) in inputs.iter().enumerate().take(body.params as usize) {
        roles[i] = role.clone();
    }

    // Pre-seed Queue roles for outer/field locals loaded directly.
    for &(block, _) in &body.order {
        for (at, op) in body.block_ops(block) {
            match *op {
                Op::Copy { to, from } | Op::Assert { to, from, .. } | Op::Await { to, of: from } => {
                    if roles[from as usize] != RevRole::Unknown {
                        roles[to as usize] = roles[from as usize].clone();
                    }
                }
                Op::Load { to, base, ref key } => match (roles[base as usize].clone(), key) {
                    (RevRole::Path, Key::Index(0)) => {
                        roles[to as usize] = RevRole::PathZero;
                    }
                    (RevRole::Value, Key::Index(0)) => {
                        out.has_string_disc = true;
                        roles[to as usize] = RevRole::DerivedValue;
                    }
                    _ => {
                        if let Some(qid) = info.queue_id(to) {
                            roles[to as usize] = RevRole::Queue(qid);
                        }
                    }
                },
                Op::LoadOuter { to, .. } => {
                    if let Some(qid) = info.queue_id(to) {
                        roles[to as usize] = RevRole::Queue(qid);
                    }
                }
                Op::Store { base, ref key, from } => {
                    if matches!(roles[from as usize], RevRole::Path) {
                        match *key {
                            Key::Static(a) => {
                                roles[base as usize] = RevRole::Entry(PathField::Prop(info.atom(a).to_string()));
                            }
                            Key::Index(i) => {
                                roles[base as usize] = RevRole::Entry(PathField::TupleIndex(i));
                            }
                            Key::Dynamic(_) => {}
                        }
                    } else if let RevRole::Queue(qid) = roles[base as usize].clone()
                        && let Some(pf) = entry_path_field(&roles[from as usize])
                    {
                        out.enqueues.push((qid, pf));
                    }
                }
                Op::Binary { op: BinOp::StrictEq | BinOp::Eq, a, b, .. } => {
                    extract_path_zero_prefix(&info, &roles, a, b, &mut out.root_prefix);
                }
                Op::Binary { to, op: BinOp::Add, a, b } => {
                    if matches!(roles[a as usize], RevRole::Value | RevRole::DerivedValue)
                        || matches!(roles[b as usize], RevRole::Value | RevRole::DerivedValue)
                    {
                        roles[to as usize] = RevRole::DerivedValue;
                    }
                }
                Op::Concat { to, ref parts } => {
                    if parts.iter().any(|p| matches!(p, crate::model::Piece::Hole(h) if matches!(roles[*h as usize], RevRole::Value | RevRole::DerivedValue))) {
                        roles[to as usize] = RevRole::DerivedValue;
                    }
                }
                Op::Call { to, ref args, .. } => {
                    let target = info.resolve_callee(at);
                    match target {
                        CalleeTarget::Param(p) if matches!(roles.get(p), Some(RevRole::ParserParam)) => {
                            let arg0_derived =
                                args.first().is_some_and(|a| matches!(roles[a.value as usize], RevRole::Value | RevRole::DerivedValue));
                            if arg0_derived {
                                let facts = facts_before_op(&info, &block_guards[block as usize], block, at, depth);
                                let depth_guarded =
                                    facts.iter().any(|f| matches!(f, GuardFact::SlotGuarded(s) if mutated_slots.contains(s)));
                                let disabled = second_arg_disables_reviver(&info, args.get(1).map(|a| a.value));
                                let mode = if depth_guarded || disabled { ReentrancyMode::Isolated } else { ReentrancyMode::SharedQueue };
                                record_nested_parse(&mut out.nested_parse, mode);
                            }
                        }
                        CalleeTarget::Builtin(BuiltinCall::JsonParse) => {
                            if args.first().is_some_and(|a| matches!(roles[a.value as usize], RevRole::Value | RevRole::DerivedValue)) {
                                record_nested_parse(&mut out.nested_parse, ReentrancyMode::Isolated);
                            }
                        }
                        CalleeTarget::Method { receiver, ref name } => {
                            let rrole = roles[receiver as usize].clone();
                            match (rrole, name.as_str()) {
                                (
                                    RevRole::Value | RevRole::DerivedValue,
                                    "startsWith" | "endsWith" | "includes" | "indexOf" | "match" | "slice" | "substring" | "substr"
                                    | "replace" | "trim" | "split" | "at" | "charCodeAt",
                                ) => {
                                    out.has_string_disc = true;
                                    roles[to as usize] = RevRole::DerivedValue;
                                }
                                (RevRole::Queue(qid), "push" | "unshift" | "add") => {
                                    if let Some(arg0) = args.first()
                                        && let Some(pf) = entry_path_field(&roles[arg0.value as usize])
                                    {
                                        out.enqueues.push((qid, pf));
                                    }
                                }
                                (RevRole::Queue(qid), "set") => {
                                    if let Some(arg1) = args.get(1)
                                        && let Some(pf) = entry_path_field(&roles[arg1.value as usize])
                                    {
                                        out.enqueues.push((qid, pf));
                                    }
                                }
                                (_, "test" | "exec") => {
                                    if args
                                        .first()
                                        .is_some_and(|a| matches!(roles[a.value as usize], RevRole::Value | RevRole::DerivedValue))
                                    {
                                        out.has_string_disc = true;
                                    }
                                }
                                _ => {
                                    // Direct queue call on an unseeded local (e.g. `this.pending.push(entry)` or `deferreds.add(entry)`).
                                    if matches!(name.as_str(), "push" | "unshift" | "add")
                                        && let Some(arg0) = args.first()
                                        && let Some(pf) = entry_path_field(&roles[arg0.value as usize])
                                        && let Some(qid) = info.queue_id(receiver)
                                    {
                                        out.enqueues.push((qid, pf));
                                    }
                                }
                            }
                        }
                        CalleeTarget::Function(callee_id) => {
                            let mapped: Vec<RevRole> = args
                                .iter()
                                .map(|a| {
                                    let r = &roles[a.value as usize];
                                    if *r != RevRole::Unknown {
                                        r.clone()
                                    } else if let Some(qid) = info.queue_id(a.value) {
                                        RevRole::Queue(qid)
                                    } else {
                                        RevRole::Unknown
                                    }
                                })
                                .collect();
                            if mapped.iter().any(|r| !matches!(r, RevRole::Unknown)) {
                                out.called_helpers.insert(callee_id);
                                let before_parse = out.nested_parse;
                                trace_reviver_body(program, env, callee_id, &mapped, visited, out, depth + 1);
                                // If the caller itself had a depth guard before calling a helper that did a SharedQueue parse,
                                // mark it Isolated.
                                if before_parse.is_none() && out.nested_parse == Some(ReentrancyMode::SharedQueue) {
                                    let facts = facts_before_op(&info, &block_guards[block as usize], block, at, depth);
                                    if facts.iter().any(|f| matches!(f, GuardFact::SlotGuarded(s) if mutated_slots.contains(s))) {
                                        out.nested_parse = Some(ReentrancyMode::Isolated);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        match body.blocks[block as usize].term {
            Term::Branch { on, test: Test::Eq { other, .. }, .. } => {
                extract_path_zero_prefix(&info, &roles, on, other, &mut out.root_prefix);
            }
            Term::Branch { on, test: Test::TypeOf(atom), .. } => {
                if matches!(roles[on as usize], RevRole::Value) && info.atom(atom) == "string" {
                    out.has_string_disc = true;
                }
            }
            Term::Return(Some(r)) if !info.is_undefined_const(r) => {
                out.returns_value = true;
            }
            _ => {}
        }
    }
    visited.remove(&fn_id);
}

fn entry_path_field(role: &RevRole) -> Option<PathField> {
    match role {
        RevRole::Entry(pf) => Some(pf.clone()),
        RevRole::Path => Some(PathField::SelfValue),
        _ => None,
    }
}

fn record_nested_parse(slot: &mut Option<ReentrancyMode>, mode: ReentrancyMode) {
    match (*slot, mode) {
        (Some(ReentrancyMode::SharedQueue), _) => {}
        (_, ReentrancyMode::SharedQueue) => *slot = Some(ReentrancyMode::SharedQueue),
        (None, ReentrancyMode::Isolated) => *slot = Some(ReentrancyMode::Isolated),
        (Some(ReentrancyMode::Isolated), ReentrancyMode::Isolated) => {}
    }
}

fn extract_path_zero_prefix(info: &BodyInfo<'_>, roles: &[RevRole], a: Local, b: Local, out: &mut Option<String>) {
    if out.is_some() {
        return;
    }
    let (aa, ba) = (info.alias(a), info.alias(b));
    if matches!(roles[aa as usize], RevRole::PathZero)
        && let Some(s) = info.strings.get(&ba)
    {
        *out = Some(s.clone());
    } else if matches!(roles[ba as usize], RevRole::PathZero)
        && let Some(s) = info.strings.get(&aa)
    {
        *out = Some(s.clone());
    }
}

fn second_arg_disables_reviver(info: &BodyInfo<'_>, arg: Option<Local>) -> bool {
    let Some(arg) = arg else { return false };
    let a = info.alias(arg);
    if info.bools.get(&a) == Some(&false) || info.is_null_const(a) || info.is_undefined_const(a) {
        return true;
    }
    if let Some(fields) = info.object_fields.get(&a) {
        for (k, &v) in fields {
            if matches!(k.as_str(), "revive" | "reviver" | "revivers")
                && (info.bools.get(&info.alias(v)) == Some(&false) || info.is_null_const(v) || info.is_undefined_const(v))
            {
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Step C — Deferred Resolver Extractor & Cross-File Joining
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum ResRole {
    Unknown,
    Entry,
    RawPath(PathField),
    PathZero,
    SubPath { field: PathField, offset: usize },
    OpaquePath { field: PathField },
}

fn analyze_resolver_fn(program: &Program, env: &ModuleEnv, calls: &CallIndex, fn_id: FunctionId) -> Option<ResolverCandidate> {
    let info = BodyInfo::new(program, env, Body::Function(fn_id))?;
    let body = info.body;
    let func = program.function(fn_id);
    let fn_name = func.name.as_deref().unwrap_or(func.anchor.as_str()).to_string();
    let in_loop = loop_blocks(body);

    // Find deferred iteration sources: `for (const entry of q)`, `for (let i = 0; ...; q[i])`, `while (q.length) q.shift()`.
    let mut deferred_entries: Vec<(Local, Option<QueueId>, BlockId)> = Vec::new();
    for &(block, _) in &body.order {
        if !in_loop.contains(&block) {
            continue;
        }
        for (at, op) in body.block_ops(block) {
            match *op {
                Op::Iterate { to, of, keys: false } => {
                    deferred_entries.push((to, info.queue_id(of), block));
                }
                Op::Load { to, base, key: Key::Dynamic(_) } => {
                    // Indexed loop `const entry = deferreds[i]`
                    if let Some(qid) = info.queue_id(base) {
                        deferred_entries.push((to, Some(qid), block));
                    }
                }
                Op::Call { to, .. } => {
                    if let CalleeTarget::Method { receiver, ref name } = info.resolve_callee(at)
                        && matches!(name.as_str(), "shift" | "pop")
                    {
                        deferred_entries.push((to, info.queue_id(receiver), block));
                    }
                }
                _ => {}
            }
        }
    }

    // Also handle `deferreds.forEach(entry => { ... })`: when this function is the callback of
    // `.forEach` on a queue in its parent function, param 0 is `entry`!
    if deferred_entries.is_empty()
        && body.params >= 1
        && let Some(parent_idx) = func.parent
    {
        let parent_id = program.functions_of(info.file).start + parent_idx;
        if let Some(qid) = find_foreach_queue(program, env, parent_id, fn_id) {
            deferred_entries.push((0, Some(qid), 0));
        }
    }

    if deferred_entries.is_empty() {
        return None;
    }

    let block_guards = compute_block_guards(&info, 0);

    for (entry_local, queue_id, _) in deferred_entries {
        let mut roles = vec![ResRole::Unknown; body.locals.len()];
        roles[entry_local as usize] = ResRole::Entry;

        let mut root_prefix: Option<String> = None;
        let mut path_field_used: Option<PathField> = None;
        let mut slice_offset: usize = 0;
        let mut unknown_reasons: Vec<String> = Vec::new();
        let mut setter = SetterAnalysis::NotASetter;
        let mut setter_block_op: Option<(BlockId, u32)> = None;
        let mut target_local: Option<Local> = None;
        let mut subpath_local: Option<Local> = None;

        // Propagate `Entry -> RawPath -> SubPath` through the body.
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                match *op {
                    Op::Copy { to, from } | Op::Assert { to, from, .. } | Op::Await { to, of: from } => {
                        if roles[from as usize] != ResRole::Unknown {
                            roles[to as usize] = roles[from as usize].clone();
                        }
                    }
                    Op::Load { to, base, ref key } => match (&roles[base as usize], key) {
                        (ResRole::Entry, Key::Static(a)) => {
                            let pf = PathField::Prop(info.atom(*a).to_string());
                            roles[to as usize] = ResRole::RawPath(pf);
                        }
                        (ResRole::Entry, Key::Index(i)) => {
                            let pf = PathField::TupleIndex(*i);
                            roles[to as usize] = ResRole::RawPath(pf);
                        }
                        (ResRole::RawPath(_), Key::Index(0)) => {
                            roles[to as usize] = ResRole::PathZero;
                        }
                        _ => {}
                    },
                    Op::Binary { op: BinOp::StrictEq | BinOp::Eq, a, b, .. } => {
                        extract_resolver_path_zero(&info, &roles, a, b, &mut root_prefix);
                    }
                    Op::Call { to, ref args, .. } => {
                        if let CalleeTarget::Method { receiver, ref name } = info.resolve_callee(at)
                            && let ResRole::RawPath(pf) = roles[receiver as usize].clone()
                        {
                            if name == "slice" {
                                let off = match args.first() {
                                    None => Some(0usize),
                                    Some(arg0) => info
                                        .numbers
                                        .get(&info.alias(arg0.value))
                                        .filter(|&&n| n >= 0.0 && n.fract() == 0.0)
                                        .map(|&n| n as usize),
                                };
                                match off {
                                    Some(k) => {
                                        roles[to as usize] = ResRole::SubPath { field: pf, offset: k };
                                    }
                                    None => {
                                        roles[to as usize] = ResRole::OpaquePath { field: pf };
                                    }
                                }
                            } else if matches!(name.as_str(), "map" | "filter" | "flatMap" | "reverse" | "splice") {
                                roles[to as usize] = ResRole::OpaquePath { field: pf };
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Term::Branch { on, test: Test::Eq { other, .. }, .. } = body.blocks[block as usize].term {
                extract_resolver_path_zero(&info, &roles, on, other, &mut root_prefix);
            }
        }

        // Find setter call taking `(target, subPath, ...)` or inline setter loop on `(target, subPath)`.
        for &(block, _) in &body.order {
            for (at, op) in body.block_ops(block) {
                let Op::Call { args, .. } = op else { continue };
                let Some(sub_pos) = args.iter().position(|a| {
                    matches!(roles[a.value as usize], ResRole::SubPath { .. } | ResRole::RawPath(_) | ResRole::OpaquePath { .. })
                }) else {
                    continue;
                };
                if args.len() < 2 {
                    continue;
                }
                let sub_arg = args[sub_pos].value;
                let (pf, off, opaque) = match &roles[sub_arg as usize] {
                    ResRole::SubPath { field, offset } => (field.clone(), *offset, false),
                    ResRole::RawPath(field) => (field.clone(), 0, false),
                    ResRole::OpaquePath { field } => (field.clone(), 0, true),
                    _ => continue,
                };
                let target_arg = args
                    .iter()
                    .enumerate()
                    .find(|&(i, a)| i != sub_pos && info.alias(a.value) != info.alias(entry_local))
                    .map(|(_, a)| a.value);

                let candidate_setter = match info.resolve_callee(at) {
                    CalleeTarget::Function(target_fn) => analyze_setter_fn(program, env, target_fn, 0),
                    CalleeTarget::ExternalImport(name) if target_arg.is_some() => {
                        SetterAnalysis::ExternalOrOpaque { name, site: info.site(body.spans[at as usize], "external path setter call") }
                    }
                    CalleeTarget::Method { receiver, ref name } if name == "set" && info.is_map.contains(&receiver) => {
                        SetterAnalysis::MapTarget { site: info.site(body.spans[at as usize], "Map.set write") }
                    }
                    _ => SetterAnalysis::NotASetter,
                };

                if !matches!(candidate_setter, SetterAnalysis::NotASetter) {
                    setter = candidate_setter;
                    setter_block_op = Some((block, at));
                    target_local = target_arg;
                    subpath_local = Some(sub_arg);
                    path_field_used = Some(pf);
                    slice_offset = off;
                    if opaque {
                        unknown_reasons.push("resolver applies unrecognized dynamic transform to deferred path".to_string());
                    }
                    break;
                }
            }
            if !matches!(setter, SetterAnalysis::NotASetter) {
                break;
            }
        }

        // If no external/helper setter call matched, look for an inline multi-segment setter or
        // flat write inside this function using any derived `SubPath` / `RawPath`.
        if matches!(setter, SetterAnalysis::NotASetter) {
            let sub_locals: Vec<(Local, PathField, usize, bool)> = roles
                .iter()
                .enumerate()
                .filter_map(|(i, r)| match r {
                    ResRole::SubPath { field, offset } => Some((i as Local, field.clone(), *offset, false)),
                    ResRole::RawPath(field) => Some((i as Local, field.clone(), 0, false)),
                    ResRole::OpaquePath { field } => Some((i as Local, field.clone(), 0, true)),
                    _ => None,
                })
                .collect();

            'inline_search: for (sub_l, pf, off, opaque) in sub_locals {
                // Candidate target roots: parameters (other than queue/entry) and locally allocated objects.
                let mut target_candidates: Vec<Local> =
                    (0..body.params as u32).filter(|&p| p != entry_local && info.queue_id(p) != queue_id).collect();
                for op in &body.ops {
                    if let Op::Alloc { to, kind: AllocKind::Object | AllocKind::Array } = *op
                        && !matches!(roles[to as usize], ResRole::Entry | ResRole::RawPath(_) | ResRole::SubPath { .. })
                    {
                        target_candidates.push(to);
                    }
                }
                for cand_root in target_candidates {
                    let res = analyze_setter_in_body(&info, cand_root, sub_l, Some(entry_local), &fn_name, func.span, 0);
                    if !matches!(res, SetterAnalysis::NotASetter) {
                        setter = res;
                        target_local = Some(cand_root);
                        subpath_local = Some(sub_l);
                        path_field_used = Some(pf);
                        slice_offset = off;
                        if opaque {
                            unknown_reasons.push("resolver applies unrecognized dynamic transform to deferred path".to_string());
                        }
                        // Anchor the inline write site for placeholder identity check.
                        for &(b, _) in &body.order {
                            for (at, op) in body.block_ops(b) {
                                if matches!(op, Op::Store { key: Key::Dynamic(_), .. }) {
                                    setter_block_op = Some((b, at));
                                }
                            }
                        }
                        break 'inline_search;
                    }
                }
            }
        }

        if matches!(setter, SetterAnalysis::NotASetter) {
            continue;
        }

        let checks_placeholder_identity = match (setter_block_op, target_local, subpath_local) {
            (Some((sb, sop)), Some(t_local), Some(sp_local)) => {
                resolver_checks_placeholder(&info, &block_guards, sb, sop, t_local, sp_local, entry_local)
            }
            _ => false,
        };

        let target_null_proto_or_map = target_local.is_some_and(|tl| {
            let ta = info.alias(tl);
            info.is_null_proto.contains(&ta)
                || info.is_map.contains(&ta)
                || ((ta as usize) < body.params as usize && caller_passes_null_proto_or_map(program, env, calls, fn_id, ta as usize))
        });

        let mut queues = Vec::new();
        if let Some(qid) = queue_id {
            queues.push(qid);
        }

        let site = info.site(func.span, format!("deferred resolver `{fn_name}`"));
        return Some(ResolverCandidate {
            file_id: info.file,
            fn_id,
            name: fn_name,
            site,
            root_prefix,
            slice_offset,
            checks_placeholder_identity,
            setter,
            target_null_proto_or_map,
            queues,
            path_field_used,
            unknown_reasons,
        });
    }

    None
}

fn find_foreach_queue(program: &Program, env: &ModuleEnv, parent_id: FunctionId, cb_id: FunctionId) -> Option<QueueId> {
    let info = BodyInfo::new(program, env, Body::Function(parent_id))?;
    for &(block, _) in &info.body.order {
        for (at, op) in info.body.block_ops(block) {
            if let Op::Call { args, .. } = op
                && let CalleeTarget::Method { receiver, name } = info.resolve_callee(at)
                && name == "forEach"
                && args.first().and_then(|a| info.closures.get(&info.alias(a.value))) == Some(&cb_id)
            {
                return info.queue_id(receiver);
            }
        }
    }
    None
}

fn extract_resolver_path_zero(info: &BodyInfo<'_>, roles: &[ResRole], a: Local, b: Local, out: &mut Option<String>) {
    if out.is_some() {
        return;
    }
    let (aa, ba) = (info.alias(a), info.alias(b));
    if matches!(roles[aa as usize], ResRole::PathZero)
        && let Some(s) = info.strings.get(&ba)
    {
        *out = Some(s.clone());
    } else if matches!(roles[ba as usize], ResRole::PathZero)
        && let Some(s) = info.strings.get(&aa)
    {
        *out = Some(s.clone());
    }
}

/// Checks whether the resolver verifies own-property placeholder identity (`slot === entry` after
/// walking own properties along `subPath` from `target`) before reaching `(setter_block, setter_op)`.
fn resolver_checks_placeholder(
    info: &BodyInfo<'_>,
    block_guards: &[BTreeSet<GuardFact>],
    setter_block: BlockId,
    setter_op: u32,
    target_local: Local,
    subpath_local: Local,
    entry_local: Local,
) -> bool {
    let body = info.body;
    let facts_at_setter = facts_before_op(info, &block_guards[setter_block as usize], setter_block, setter_op, 0);
    let entry_a = info.alias(entry_local);

    // 1. Collect locals produced by an own-property walk starting from `target_local` over `subpath_local`.
    let mut seg_locals: BTreeSet<Local> = BTreeSet::new();
    let sp_a = info.alias(subpath_local);
    for &(b, _) in &body.order {
        for (_, op) in body.block_ops(b) {
            match *op {
                Op::Iterate { to, of, keys: false } if info.alias(of) == sp_a => {
                    seg_locals.insert(to);
                }
                Op::Load { to, base, key: Key::Dynamic(_) } if info.alias(base) == sp_a => {
                    seg_locals.insert(to);
                }
                Op::Copy { to, from } | Op::Assert { to, from, .. } if seg_locals.contains(&from) => {
                    seg_locals.insert(to);
                }
                _ => {}
            }
        }
    }

    let mut slot_locals: BTreeSet<Local> = BTreeSet::new();
    let mut candidate_slots: BTreeSet<Local> = BTreeSet::from([target_local, info.alias(target_local)]);
    for &(b, _) in &body.order {
        for (_, op) in body.block_ops(b) {
            if let Op::Copy { to, from } | Op::Assert { to, from, .. } = *op
                && candidate_slots.contains(&from)
            {
                candidate_slots.insert(to);
            }
        }
    }

    for &(b, _) in &body.order {
        for (at, op) in body.block_ops(b) {
            if let Op::Load { to, base, key: Key::Dynamic(k) } = *op
                && candidate_slots.contains(&base)
                && seg_locals.contains(&k)
            {
                let hop_facts = facts_before_op(info, &block_guards[b as usize], b, at, 0);
                let ba = info.alias(base);
                let ka = info.alias(k);
                if hop_facts.contains(&GuardFact::HasOwn { base: ba, key: ka }) {
                    slot_locals.insert(ba);
                    slot_locals.insert(to);
                    // Also capture any variable receiving `to` (`slot = slot[seg]`).
                    for (_, op2) in body.block_ops(b) {
                        if let Op::Copy { to: dst, from } | Op::Assert { to: dst, from, .. } = *op2
                            && from == to
                        {
                            slot_locals.insert(dst);
                        }
                    }
                }
            }
        }
    }

    // Check if any walked `slot` is proved equal to `entry` at `(setter_block, setter_op)`.
    for f in &facts_at_setter {
        if let GuardFact::EqLocal { a, b, negated: false } = *f
            && ((a == entry_a && slot_locals.contains(&b)) || (b == entry_a && slot_locals.contains(&a)))
        {
            return true;
        }
    }

    // 2. Also check helper function calls before the setter taking `(target, subPath, entry)` that
    //    walk own properties and verify `slot === entry`.
    for &(b, _) in &body.order {
        for (at, op) in body.block_ops(b) {
            if let Op::Call { args, .. } = op
                && args.len() >= 3
                && let CalleeTarget::Function(helper_id) = info.resolve_callee(at)
            {
                let has_t = args.iter().any(|a| info.alias(a.value) == info.alias(target_local));
                let has_sp = args.iter().any(|a| info.alias(a.value) == sp_a);
                let has_e = args.iter().any(|a| info.alias(a.value) == entry_a);
                if has_t && has_sp && has_e && helper_verifies_placeholder(info.program, info.env, helper_id) {
                    return true;
                }
            }
        }
    }

    false
}

fn helper_verifies_placeholder(program: &Program, env: &ModuleEnv, fn_id: FunctionId) -> bool {
    let Some(info) = BodyInfo::new(program, env, Body::Function(fn_id)) else { return false };
    if info.body.params < 3 {
        return false;
    }
    let guards = compute_block_guards(&info, 1);
    for &(b, _) in &info.body.order {
        if let Term::Return(ret) = info.body.blocks[b as usize].term {
            let end_op = info.body.blocks[b as usize].ops.end;
            if let Some(r) = ret
                && info.bools.get(&info.alias(r)) == Some(&false)
            {
                continue;
            }
            if resolver_checks_placeholder(&info, &guards, b, end_op, 0, 1, 2) {
                return true;
            }
        }
    }
    false
}

fn caller_passes_null_proto_or_map(
    program: &Program,
    env: &ModuleEnv,
    calls: &CallIndex,
    resolver_id: FunctionId,
    target_param: usize,
) -> bool {
    let Some(callers) = calls.callers_of.get(resolver_id) else { return false };
    for &(caller_id, op_idx) in callers {
        let Some(cinfo) = BodyInfo::new(program, env, Body::Function(caller_id)) else { continue };
        let Op::Call { args, .. } = &cinfo.body.ops[op_idx as usize] else { continue };
        if let Some(arg) = args.get(target_param) {
            let a = cinfo.alias(arg.value);
            if cinfo.is_null_proto.contains(&a) || cinfo.is_map.contains(&a) {
                return true;
            }
        }
    }
    false
}

fn find_matching_resolver<'a>(
    program: &Program,
    calls: &CallIndex,
    rev: &ReviverCandidate,
    resolvers: &'a [ResolverCandidate],
) -> Option<&'a ResolverCandidate> {
    let matches_field = |res: &ResolverCandidate| -> bool {
        match (&rev.path_field, &res.path_field_used) {
            (Some(PathField::Prop(a)), Some(PathField::Prop(b))) => a == b,
            (Some(PathField::TupleIndex(a)), Some(PathField::TupleIndex(b))) => a == b,
            _ => true,
        }
    };

    // 1. Exact shared queue identity (closure variable, module binding, object field, class field).
    if let Some(r) = resolvers.iter().find(|r| r.queues.iter().any(|q| rev.queues.contains(q)) && matches_field(r)) {
        return Some(r);
    }

    // 2. Direct call/return wiring via a caller (`const { reviver, deferreds } = create(); resolve(target, deferreds)`).
    if let Some(fid) = rev.factory_id
        && let Some(linked) = calls.factory_to_resolvers.get(&fid)
        && let Some(r) = resolvers.iter().find(|r| linked.contains(&r.fn_id) && matches_field(r))
    {
        return Some(r);
    }

    // 3. Same function or same file with compatible path field.
    if let Some(r) = resolvers.iter().find(|r| r.file_id == rev.file_id && r.name == rev.factory_name && matches_field(r)) {
        return Some(r);
    }
    if let Some(r) = resolvers.iter().find(|r| r.file_id == rev.file_id && matches_field(r)) {
        return Some(r);
    }

    // 4. Import-graph neighbor (files importing rev_file, imported by rev_file, or sharing an importer).
    let mut neighbor_files: BTreeSet<FileId> = BTreeSet::new();
    if let Some(imps) = calls.importers_of.get(&rev.file_id) {
        neighbor_files.extend(imps.iter().copied());
    }
    for (_, target, _) in program.imports.of(rev.file_id) {
        neighbor_files.insert(target);
    }
    if let Some(r) = resolvers.iter().find(|r| neighbor_files.contains(&r.file_id) && matches_field(r)) {
        return Some(r);
    }

    None
}

fn file_digest(program: &Program, cache: &mut BTreeMap<FileId, String>, file: FileId) -> String {
    cache
        .entry(file)
        .or_insert_with(|| {
            let text = program.snapshot.text(&program.files[file].path).map_or("", |v| v);
            format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes()))
        })
        .clone()
}

pub fn extract_program(program: &Program) -> ReviverPollutionProgramIr {
    let env = build_module_env(program);
    let calls = build_call_index(program, &env);

    let mut raw_revivers: Vec<ReviverCandidate> = Vec::new();
    let mut helpers_called_by_revivers: BTreeSet<FunctionId> = BTreeSet::new();
    let mut resolvers: Vec<ResolverCandidate> = Vec::new();

    use rayon::prelude::*;
    let env_snapshot = (env.string_sets.clone(), env.strings.clone(), env.closures.clone(), env.null_proto.clone(), env.maps.clone());
    let per_file: Vec<_> = (0..program.files.len())
        .into_par_iter()
        .filter(|&file| program.files[file].kind == FileKind::Source)
        .map_init(
            || ModuleEnv {
                string_sets: env_snapshot.0.clone(),
                strings: env_snapshot.1.clone(),
                closures: env_snapshot.2.clone(),
                null_proto: env_snapshot.3.clone(),
                maps: env_snapshot.4.clone(),
                ..ModuleEnv::default()
            },
            |worker_env, file| {
                let mut local_revivers = Vec::new();
                let mut local_helpers = BTreeSet::new();
                let mut local_resolvers = Vec::new();
                for fid in program.functions_of(file) {
                    if let Some((rev, helpers)) = analyze_reviver_fn(program, worker_env, fid) {
                        local_helpers.extend(helpers);
                        local_revivers.push(rev);
                    }
                    if let Some(res) = analyze_resolver_fn(program, worker_env, &calls, fid) {
                        local_resolvers.push(res);
                    }
                }
                (local_revivers, local_helpers, local_resolvers)
            },
        )
        .collect();
    for (local_revivers, local_helpers, local_resolvers) in per_file {
        helpers_called_by_revivers.extend(local_helpers);
        raw_revivers.extend(local_revivers);
        resolvers.extend(local_resolvers);
    }

    // Drop helper functions that were already analyzed as part of an outer reviver callback.
    let revivers: Vec<ReviverCandidate> = raw_revivers.into_iter().filter(|r| !helpers_called_by_revivers.contains(&r.fn_id)).collect();

    let mut digest_cache: BTreeMap<FileId, String> = BTreeMap::new();
    let mut pairs = Vec::new();

    for rev in &revivers {
        let rev_path = program.files[rev.file_id].path.as_str().to_string();
        let rev_digest = file_digest(program, &mut digest_cache, rev.file_id);

        if rev.is_inline_only {
            let mut reasons = rev.unknown_reasons.clone();
            if reasons.is_empty() {
                reasons.push("inline reviver has no deferred queue or deferred path-setter write".to_string());
            }
            pairs.push(ReviverPollutionIr {
                path: rev_path.clone(),
                name: rev.factory_name.clone(),
                reviver_name: rev.factory_name.clone(),
                resolver_name: String::new(),
                setter_name: String::new(),
                source_digests: vec![(rev_path, rev_digest)],
                root_prefix: rev.root_prefix.clone(),
                slice_offset: 0,
                reentrancy_mode: rev.reentrancy_mode,
                checks_placeholder_identity: false,
                setter: PathSetterModel::default(),
                sites: vec![rev.site.clone()],
                unknown_reasons: reasons,
            });
            continue;
        }

        let Some(res) = find_matching_resolver(program, &calls, rev, &resolvers) else {
            if !rev.queues.is_empty() {
                let mut reasons = rev.unknown_reasons.clone();
                reasons.push("no paired deferred resolution loop found in workspace".to_string());
                reasons.sort();
                reasons.dedup();
                pairs.push(ReviverPollutionIr {
                    path: rev_path.clone(),
                    name: rev.factory_name.clone(),
                    reviver_name: rev.factory_name.clone(),
                    resolver_name: String::new(),
                    setter_name: String::new(),
                    source_digests: vec![(rev_path, rev_digest)],
                    root_prefix: rev.root_prefix.clone(),
                    slice_offset: 0,
                    reentrancy_mode: rev.reentrancy_mode,
                    checks_placeholder_identity: false,
                    setter: PathSetterModel::default(),
                    sites: vec![rev.site.clone()],
                    unknown_reasons: reasons,
                });
            }
            continue;
        };

        let res_path = program.files[res.file_id].path.as_str().to_string();
        let res_digest = file_digest(program, &mut digest_cache, res.file_id);
        let mut digests = BTreeMap::new();
        digests.insert(rev_path.clone(), rev_digest);
        digests.insert(res_path, res_digest);

        let mut unknown_reasons = Vec::new();
        unknown_reasons.extend(rev.unknown_reasons.iter().cloned());
        unknown_reasons.extend(res.unknown_reasons.iter().cloned());

        if res.target_null_proto_or_map {
            unknown_reasons.push("target root is a null-prototype object (`Object.create(null)`) or `Map`".to_string());
        }

        let mut sites = vec![rev.site.clone()];
        if res.site.path != rev.site.path || res.site.line != rev.site.line {
            sites.push(res.site.clone());
        }

        let (setter_model, setter_name) = match &res.setter {
            SetterAnalysis::MultiSegment { model, site, file_id, name } => {
                let spath = program.files[*file_id].path.as_str().to_string();
                let sdigest = file_digest(program, &mut digest_cache, *file_id);
                digests.insert(spath, sdigest);
                if site.path != res.site.path || site.line != res.site.line {
                    sites.push(site.clone());
                }
                (*model, name.clone())
            }
            SetterAnalysis::SingleSegmentFlat { site } => {
                unknown_reasons
                    .push("resolver performs single-segment flat property write rather than multi-segment path traversal".to_string());
                if site.path != res.site.path || site.line != res.site.line {
                    sites.push(site.clone());
                }
                (PathSetterModel::default(), "flat-assign".to_string())
            }
            SetterAnalysis::MapTarget { site } => {
                unknown_reasons.push("target root is a `Map` rather than a plain JS object/array".to_string());
                if site.path != res.site.path || site.line != res.site.line {
                    sites.push(site.clone());
                }
                (PathSetterModel::default(), "Map.set".to_string())
            }
            SetterAnalysis::ExternalOrOpaque { name, site } => {
                unknown_reasons.push(format!("imported path setter `{name}` is external or unresolved in workspace"));
                if site.path != res.site.path || site.line != res.site.line {
                    sites.push(site.clone());
                }
                (PathSetterModel::default(), name.clone())
            }
            SetterAnalysis::NotASetter => {
                unknown_reasons.push("deferred resolver does not invoke a recognizable multi-segment path setter".to_string());
                (PathSetterModel::default(), String::new())
            }
        };

        unknown_reasons.sort();
        unknown_reasons.dedup();

        let root_prefix = rev.root_prefix.clone().or_else(|| res.root_prefix.clone());
        let checks_placeholder = res.checks_placeholder_identity || setter_model.checks_expected_placeholder;
        let pair_name = if rev.factory_name == res.name { rev.factory_name.clone() } else { format!("{}/{}", rev.factory_name, res.name) };

        pairs.push(ReviverPollutionIr {
            path: rev_path,
            name: pair_name,
            reviver_name: rev.factory_name.clone(),
            resolver_name: res.name.clone(),
            setter_name,
            source_digests: digests.into_iter().collect(),
            root_prefix,
            slice_offset: res.slice_offset,
            reentrancy_mode: rev.reentrancy_mode,
            checks_placeholder_identity: checks_placeholder,
            setter: setter_model,
            sites,
            unknown_reasons,
        });
    }

    pairs.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
    ReviverPollutionProgramIr { pairs }
}

fn compact_snippet(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        collapsed
    } else {
        let mut s: String = collapsed.chars().take(max_chars.saturating_sub(3)).collect();
        s.push_str("...");
        s
    }
}

// ---------------------------------------------------------------------------
// Finite JS Heap & Prototype Lookup Model
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProtoTarget {
    ObjectPrototype,
    StringPrototype,
    ArrayPrototype,
}

impl ProtoTarget {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ObjectPrototype => "Object.prototype",
            Self::StringPrototype => "String.prototype",
            Self::ArrayPrototype => "Array.prototype",
        }
    }

    const fn rank(self) -> u8 {
        match self {
            Self::ObjectPrototype => 0,
            Self::StringPrototype => 1,
            Self::ArrayPrototype => 2,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OuterRootKind {
    ObjectRoot,
    StringRoot,
}

impl OuterRootKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ObjectRoot => "object-root",
            Self::StringRoot => "string-root",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HeapKind {
    Object,
    Array,
    StringPrimitive,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Value {
    Node(NodeId),
    Placeholder,
    Revived,
    Null,
    Undefined,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NodeId {
    ObjectProto,
    StringProto,
    ArrayProto,
    ObjectCtor,
    StringCtor,
    ArrayCtor,
    Heap(usize),
}

struct HeapNode {
    kind: HeapKind,
    own: BTreeMap<String, Value>,
}

struct MiniHeap {
    nodes: Vec<HeapNode>,
}

impl MiniHeap {
    fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    fn alloc(&mut self, kind: HeapKind) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(HeapNode { kind, own: BTreeMap::new() });
        NodeId::Heap(id)
    }

    fn define_own(&mut self, node: NodeId, key: &str, val: Value) {
        if let NodeId::Heap(idx) = node {
            self.nodes[idx].own.insert(key.to_string(), val);
        }
    }

    fn is_typeof_object(&self, node: NodeId) -> bool {
        match node {
            NodeId::ObjectProto | NodeId::StringProto | NodeId::ArrayProto => true,
            NodeId::ObjectCtor | NodeId::StringCtor | NodeId::ArrayCtor => false,
            NodeId::Heap(idx) => matches!(self.nodes[idx].kind, HeapKind::Object | HeapKind::Array),
        }
    }

    fn has_own(&self, node: NodeId, key: &str) -> bool {
        match node {
            NodeId::ObjectProto | NodeId::StringProto | NodeId::ArrayProto => key == "constructor",
            NodeId::ObjectCtor | NodeId::StringCtor | NodeId::ArrayCtor => key == "prototype",
            NodeId::Heap(idx) => self.nodes[idx].own.contains_key(key),
        }
    }

    fn get_own(&self, node: NodeId, key: &str) -> Option<Value> {
        match node {
            NodeId::ObjectProto if key == "constructor" => Some(Value::Node(NodeId::ObjectCtor)),
            NodeId::StringProto if key == "constructor" => Some(Value::Node(NodeId::StringCtor)),
            NodeId::ArrayProto if key == "constructor" => Some(Value::Node(NodeId::ArrayCtor)),
            NodeId::ObjectCtor if key == "prototype" => Some(Value::Node(NodeId::ObjectProto)),
            NodeId::StringCtor if key == "prototype" => Some(Value::Node(NodeId::StringProto)),
            NodeId::ArrayCtor if key == "prototype" => Some(Value::Node(NodeId::ArrayProto)),
            NodeId::Heap(idx) => self.nodes[idx].own.get(key).copied(),
            _ => None,
        }
    }

    /// Faithful finite ECMAScript property lookup:
    /// 1. Own property of `node` if present.
    /// 2. Else if `checks_own_hop`, stop/reject (`None`).
    /// 3. Else inherited prototype chain lookup (`__proto__`, `constructor`, `prototype`).
    fn get_hop(&self, node: NodeId, key: &str, checks_own_hop: bool) -> Option<Value> {
        if let Some(own_val) = self.get_own(node, key) {
            return Some(own_val);
        }
        if checks_own_hop {
            return None;
        }
        match node {
            NodeId::Heap(idx) => match self.nodes[idx].kind {
                HeapKind::Object => match key {
                    "__proto__" => Some(Value::Node(NodeId::ObjectProto)),
                    "constructor" => Some(Value::Node(NodeId::ObjectCtor)),
                    _ => Some(Value::Undefined),
                },
                HeapKind::Array => match key {
                    "__proto__" => Some(Value::Node(NodeId::ArrayProto)),
                    "constructor" => Some(Value::Node(NodeId::ArrayCtor)),
                    _ => Some(Value::Undefined),
                },
                HeapKind::StringPrimitive => match key {
                    "__proto__" => Some(Value::Node(NodeId::StringProto)),
                    "constructor" => Some(Value::Node(NodeId::StringCtor)),
                    _ => Some(Value::Undefined),
                },
            },
            NodeId::ObjectProto => match key {
                "__proto__" => Some(Value::Null),
                "constructor" => Some(Value::Node(NodeId::ObjectCtor)),
                _ => Some(Value::Undefined),
            },
            NodeId::StringProto => match key {
                "__proto__" => Some(Value::Node(NodeId::ObjectProto)),
                "constructor" => Some(Value::Node(NodeId::StringCtor)),
                _ => Some(Value::Undefined),
            },
            NodeId::ArrayProto => match key {
                "__proto__" => Some(Value::Node(NodeId::ObjectProto)),
                "constructor" => Some(Value::Node(NodeId::ArrayCtor)),
                _ => Some(Value::Undefined),
            },
            NodeId::ObjectCtor | NodeId::StringCtor | NodeId::ArrayCtor => match key {
                "__proto__" => Some(Value::Node(NodeId::ObjectProto)),
                _ => Some(Value::Undefined),
            },
        }
    }

    fn proto_target(node: NodeId) -> Option<ProtoTarget> {
        match node {
            NodeId::ObjectProto => Some(ProtoTarget::ObjectPrototype),
            NodeId::StringProto => Some(ProtoTarget::StringPrototype),
            NodeId::ArrayProto => Some(ProtoTarget::ArrayPrototype),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Model & Proof Output Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ReviverModel {
    pub root_prefix: Option<String>,
    pub slice_offset: usize,
    pub reentrancy_mode: ReentrancyMode,
    pub checks_placeholder_identity: bool,
    pub setter: PathSetterModel,
}

impl ReviverModel {
    pub fn from_ir(ir: &ReviverPollutionIr) -> Self {
        Self {
            root_prefix: ir.root_prefix.clone(),
            slice_offset: ir.slice_offset,
            reentrancy_mode: ir.reentrancy_mode,
            checks_placeholder_identity: ir.checks_placeholder_identity,
            setter: ir.setter,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviverWitness {
    pub root_kind: OuterRootKind,
    pub entry_path: Vec<String>,
    pub sub_path: Vec<String>,
    pub target_proto: ProtoTarget,
    pub final_key: String,
    pub via_constructor: bool,
    pub trace: Vec<String>,
}

impl ReviverWitness {
    fn sort_key(&self) -> (u8, usize, bool, &[String]) {
        (self.target_proto.rank(), self.sub_path.len(), self.final_key != "p", self.sub_path.as_slice())
    }

    pub fn summary_line(&self) -> String {
        let joined = self.entry_path.iter().map(|s| format!("{s:?}")).collect::<Vec<_>>().join(", ");
        let via = if self.via_constructor { " via constructor.prototype" } else { "" };
        format!("nested path [{joined}] mutates {}.{}{via}", self.target_proto.label(), self.final_key)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviverPollutionProof {
    pub total_cases: usize,
    pub non_reentrant_checked: usize,
    pub non_reentrant_failures: usize,
    pub failing_cases: usize,
    pub object_proto_failures: usize,
    pub string_proto_failures: usize,
    pub array_proto_failures: usize,
    pub constructor_proto_failures: usize,
    pub shortest_witness: Option<ReviverWitness>,
    pub object_proto_witness: Option<ReviverWitness>,
    pub string_proto_witness: Option<ReviverWitness>,
    pub constructor_proto_witness: Option<ReviverWitness>,
}

// ---------------------------------------------------------------------------
// Exact Finite State-Machine Verifier
// ---------------------------------------------------------------------------

pub fn prove_ir(ir: &ReviverPollutionIr) -> Result<ReviverPollutionProof, String> {
    if let Some(reason) = ir.unknown_reasons.first() {
        return Err(reason.clone());
    }
    prove_model(&ReviverModel::from_ir(ir))
}

fn prove_ir_cached(
    ir: &ReviverPollutionIr,
    cache: &mut BTreeMap<ReviverModel, Result<ReviverPollutionProof, String>>,
) -> Result<ReviverPollutionProof, String> {
    if let Some(reason) = ir.unknown_reasons.first() {
        return Err(reason.clone());
    }
    let model = ReviverModel::from_ir(ir);
    cache.entry(model.clone()).or_insert_with(|| prove_model(&model)).clone()
}

/// Evaluates all bounded outer root states (`ObjectRoot` + `StringRoot`) × all 775 sub-path
/// sequences of lengths `2..=4` over `{"0", "__proto__", "constructor", "prototype", "p"}`
/// (`1,550` reentrant cases total), plus verifies all 775 non-reentrant top-level `JSON.parse`
/// cases preserve every built-in prototype.
pub fn prove_model(model: &ReviverModel) -> Result<ReviverPollutionProof, String> {
    if model.slice_offset > 1 {
        return Err(format!("unsupported path slice offset `{}`", model.slice_offset));
    }

    let root_key = model.root_prefix.as_deref().unwrap_or("root");
    let all_subpaths = enumerate_subpaths();

    let mut non_reentrant_failures = 0usize;
    for sub in &all_subpaths {
        if simulate_non_reentrant_json_parse(model, sub).is_some() {
            non_reentrant_failures += 1;
        }
    }

    let mut proof = ReviverPollutionProof {
        total_cases: 0,
        non_reentrant_checked: all_subpaths.len(),
        non_reentrant_failures,
        failing_cases: 0,
        object_proto_failures: 0,
        string_proto_failures: 0,
        array_proto_failures: 0,
        constructor_proto_failures: 0,
        shortest_witness: None,
        object_proto_witness: None,
        string_proto_witness: None,
        constructor_proto_witness: None,
    };

    for root_kind in [OuterRootKind::ObjectRoot, OuterRootKind::StringRoot] {
        for sub in &all_subpaths {
            proof.total_cases += 1;
            if let Some(target_proto) = simulate_reentrant_case(model, root_kind, sub) {
                proof.failing_cases += 1;
                match target_proto {
                    ProtoTarget::ObjectPrototype => proof.object_proto_failures += 1,
                    ProtoTarget::StringPrototype => proof.string_proto_failures += 1,
                    ProtoTarget::ArrayPrototype => proof.array_proto_failures += 1,
                }
                let via_constructor = sub[..sub.len() - 1].iter().any(|s| s == "constructor");
                if via_constructor {
                    proof.constructor_proto_failures += 1;
                }

                let mut entry_path = Vec::with_capacity(sub.len() + model.slice_offset);
                if model.slice_offset == 1 {
                    entry_path.push(root_key.to_string());
                }
                entry_path.extend(sub.iter().cloned());

                let candidate = ReviverWitness {
                    root_kind,
                    entry_path,
                    sub_path: sub.clone(),
                    target_proto,
                    final_key: sub.last().cloned().unwrap_or_default(),
                    via_constructor,
                    trace: Vec::new(),
                };

                update_best(&mut proof.shortest_witness, &candidate);
                match target_proto {
                    ProtoTarget::ObjectPrototype => update_best(&mut proof.object_proto_witness, &candidate),
                    ProtoTarget::StringPrototype => update_best(&mut proof.string_proto_witness, &candidate),
                    ProtoTarget::ArrayPrototype => {}
                }
                if via_constructor {
                    update_best(&mut proof.constructor_proto_witness, &candidate);
                }
            }
        }
    }

    if let Some(ref mut w) = proof.shortest_witness {
        w.trace = build_witness_trace(model, w);
    }
    if let Some(ref mut w) = proof.object_proto_witness {
        w.trace = build_witness_trace(model, w);
    }
    if let Some(ref mut w) = proof.string_proto_witness {
        w.trace = build_witness_trace(model, w);
    }
    if let Some(ref mut w) = proof.constructor_proto_witness {
        w.trace = build_witness_trace(model, w);
    }

    Ok(proof)
}

fn update_best(slot: &mut Option<ReviverWitness>, candidate: &ReviverWitness) {
    let better = slot.as_ref().is_none_or(|cur| candidate.sort_key() < cur.sort_key());
    if better {
        *slot = Some(candidate.clone());
    }
}

fn enumerate_subpaths() -> Vec<Vec<String>> {
    let mut out = Vec::with_capacity(SUBPATHS_PER_ROOT);
    let base = TOKENS.len();
    for len in MIN_SUBPATH_LEN..=MAX_SUBPATH_LEN {
        let count = base.pow(len as u32);
        for mut code in 0..count {
            let mut path = vec![String::new(); len];
            for slot in path.iter_mut().rev() {
                *slot = TOKENS[code % base].to_string();
                code /= base;
            }
            out.push(path);
        }
    }
    out
}

fn simulate_non_reentrant_json_parse(model: &ReviverModel, sub_path: &[String]) -> Option<ProtoTarget> {
    let mut heap = MiniHeap::new();
    let root = heap.alloc(if model.slice_offset == 1 { HeapKind::Array } else { HeapKind::Object });
    let mut cur = root;
    for seg in &sub_path[..sub_path.len() - 1] {
        let child = heap.alloc(HeapKind::Object);
        heap.define_own(cur, seg, Value::Node(child));
        cur = child;
    }
    heap.define_own(cur, sub_path.last().unwrap(), Value::Placeholder);

    if model.checks_placeholder_identity && !verify_own_placeholder(&heap, root, sub_path) {
        return None;
    }
    execute_setter(&heap, root, sub_path, &model.setter)
}

fn simulate_reentrant_case(model: &ReviverModel, root_kind: OuterRootKind, sub_path: &[String]) -> Option<ProtoTarget> {
    if model.reentrancy_mode == ReentrancyMode::Isolated {
        return None;
    }

    let mut heap = MiniHeap::new();
    let target_root = heap.alloc(if model.slice_offset == 1 { HeapKind::Array } else { HeapKind::Object });
    let leaf_val = match root_kind {
        OuterRootKind::ObjectRoot => Value::Node(heap.alloc(HeapKind::Object)),
        OuterRootKind::StringRoot => Value::Node(heap.alloc(HeapKind::StringPrimitive)),
    };
    heap.define_own(target_root, "0", leaf_val);

    if model.checks_placeholder_identity && !verify_own_placeholder(&heap, target_root, sub_path) {
        return None;
    }

    execute_setter(&heap, target_root, sub_path, &model.setter)
}

fn verify_own_placeholder(heap: &MiniHeap, root: NodeId, sub_path: &[String]) -> bool {
    let mut cur_val = Value::Node(root);
    for seg in sub_path {
        let Value::Node(node) = cur_val else { return false };
        if !heap.is_typeof_object(node) || !heap.has_own(node, seg) {
            return false;
        }
        let Some(next) = heap.get_own(node, seg) else { return false };
        cur_val = next;
    }
    cur_val == Value::Placeholder
}

fn execute_setter(heap: &MiniHeap, root: NodeId, sub_path: &[String], setter: &PathSetterModel) -> Option<ProtoTarget> {
    if sub_path.is_empty() {
        return None;
    }

    let mut cur_val = Value::Node(root);
    for seg in &sub_path[..sub_path.len() - 1] {
        let Value::Node(node) = cur_val else { return None };
        if setter.checks_non_null_object && !heap.is_typeof_object(node) {
            return None;
        }
        if is_key_blocked(seg, setter.blocks_proto, setter.blocks_constructor, setter.blocks_prototype) {
            return None;
        }
        let next = heap.get_hop(node, seg, setter.checks_own_hop)?;
        cur_val = next;
    }

    let Value::Node(final_node) = cur_val else { return None };
    let last = sub_path.last().unwrap();

    if setter.checks_non_null_object && !heap.is_typeof_object(final_node) {
        return None;
    }
    if is_key_blocked(last, setter.blocks_proto_final, setter.blocks_constructor_final, setter.blocks_prototype_final) {
        return None;
    }
    if setter.checks_own_final && !heap.has_own(final_node, last) {
        return None;
    }
    if setter.checks_expected_placeholder && heap.get_own(final_node, last) != Some(Value::Placeholder) {
        return None;
    }

    let _written = Value::Revived;
    MiniHeap::proto_target(final_node)
}

fn is_key_blocked(key: &str, proto: bool, ctor: bool, prototype: bool) -> bool {
    (proto && key == "__proto__") || (ctor && key == "constructor") || (prototype && key == "prototype")
}

fn build_witness_trace(model: &ReviverModel, w: &ReviverWitness) -> Vec<String> {
    let root_desc = match (model.slice_offset, w.root_kind) {
        (1, OuterRootKind::ObjectRoot) => format!("{{ {}: [{{}}] }}", model.root_prefix.as_deref().unwrap_or("root")),
        (1, OuterRootKind::StringRoot) => format!("{{ {}: [\"s\"] }}", model.root_prefix.as_deref().unwrap_or("root")),
        (_, OuterRootKind::ObjectRoot) => "{ \"0\": {} }".to_string(),
        (_, OuterRootKind::StringRoot) => "{ \"0\": \"s\" }".to_string(),
    };
    let mut trace = vec![
        format!("Outer parsed root {root_desc} invokes nested parser(...) with shared deferred queue (path resets to [])"),
        format!(
            "Nested reviver pushes deferred entry with spoofed path {:?} (placeholder lives in nested object, not outer root)",
            w.entry_path,
        ),
    ];
    if model.slice_offset == 1 {
        trace.push(format!("Deferred resolver slices entry.path.slice(1) -> subPath {:?}", w.sub_path));
    }
    trace.push(format!(
        "Path setter traverses {:?} on outer root without own-property/prototype isolation -> writes {}.{}",
        w.sub_path,
        w.target_proto.label(),
        w.final_key,
    ));
    trace
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

fn to_study_site(site: &ReviverPollutionSite) -> StudySite {
    StudySite { path: site.path.clone(), line: site.line, column: site.column, label: site.label.clone(), excerpt: site.excerpt.clone() }
}

fn build_case(
    ir: &ReviverPollutionIr,
    base_ir: Option<&ReviverPollutionIr>,
    id: String,
    cache: &mut BTreeMap<ReviverModel, Result<ReviverPollutionProof, String>>,
) -> StudyCase {
    let scope = format!(
        "2 outer root shapes ({{object, string}}) × {SUBPATHS_PER_ROOT} sub-paths (lengths {MIN_SUBPATH_LEN}..={MAX_SUBPATH_LEN} over {:?}) = {TOTAL_REENTRANT_CASES} reentrant cases + {SUBPATHS_PER_ROOT} non-reentrant top-level JSON controls",
        TOKENS,
    );
    let assumptions = vec![
        "standard ECMA-262 JSON.parse creates all parsed keys (including \"__proto__\", \"constructor\", \"prototype\") as own enumerable properties".to_string(),
        "ordinary JS property traversal falls back to inherited prototype-chain properties unless guarded by Object.hasOwn/hasOwnProperty and prototype-key checks".to_string(),
        "nested parser(...) invoked from the reviver starts at path [] and shares the outer deferred queue unless isolated".to_string(),
    ];
    let sites: Vec<StudySite> = ir.sites.iter().map(to_study_site).collect();
    let base_proof = base_ir.and_then(|bi| prove_ir_cached(bi, cache).ok());

    match prove_ir_cached(ir, cache) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "reentrancy_mode": ir.reentrancy_mode.label(),
                "slice_offset": ir.slice_offset,
                "checks_placeholder_identity": ir.checks_placeholder_identity,
                "unknown_reason": reason,
            });
            StudyCase {
                study: "reviver-pollution".to_string(),
                id,
                title: format!("{} ({})", ir.name, ir.path),
                headline: format!("`{}` could not be proved within scope: {reason}", ir.name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: ir.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("reentrancy_mode".to_string(), ir.reentrancy_mode.label().to_string()),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: format!("0 / {TOTAL_REENTRANT_CASES} cases evaluated (soundness blocker)"),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("total_cases".to_string(), proof.total_cases.to_string()),
                ("failing_cases".to_string(), proof.failing_cases.to_string()),
                ("object_proto_failures".to_string(), proof.object_proto_failures.to_string()),
                ("string_proto_failures".to_string(), proof.string_proto_failures.to_string()),
                ("constructor_proto_failures".to_string(), proof.constructor_proto_failures.to_string()),
                ("non_reentrant_failures".to_string(), proof.non_reentrant_failures.to_string()),
                ("reentrancy_mode".to_string(), ir.reentrancy_mode.label().to_string()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} failing cases (Object.prototype {} -> {}, String.prototype {} -> {}, constructor.prototype {} -> {})",
                    bp.failing_cases,
                    bp.total_cases,
                    proof.failing_cases,
                    proof.total_cases,
                    bp.object_proto_failures,
                    proof.object_proto_failures,
                    bp.string_proto_failures,
                    proof.string_proto_failures,
                    bp.constructor_proto_failures,
                    proof.constructor_proto_failures,
                );
                summary_metrics.push(("base_failing_cases".to_string(), format!("{} / {}", bp.failing_cases, bp.total_cases)));
                serde_json::json!({
                    "base_failing_cases": bp.failing_cases,
                    "head_failing_cases": proof.failing_cases,
                    "base_object_proto_failures": bp.object_proto_failures,
                    "head_object_proto_failures": proof.object_proto_failures,
                    "base_string_proto_failures": bp.string_proto_failures,
                    "head_string_proto_failures": proof.string_proto_failures,
                    "base_constructor_proto_failures": bp.constructor_proto_failures,
                    "head_constructor_proto_failures": proof.constructor_proto_failures,
                    "summary": text,
                })
            });

            if let Some(wit) = &proof.shortest_witness {
                let input = wit.summary_line();
                let headline = format!(
                    "`{}` violates prototype isolation via reentrant deferred-path write ({} / {} cases mutate built-in prototypes: {} Object.prototype, {} String.prototype, {} via constructor.prototype)",
                    ir.name,
                    proof.failing_cases,
                    proof.total_cases,
                    proof.object_proto_failures,
                    proof.string_proto_failures,
                    proof.constructor_proto_failures,
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Non-reentrant top-level JSON.parse control: {} / {} prototype mutations (own properties shadow inherited accessors); reentrant shared queue breaks isolation",
                    proof.non_reentrant_failures, proof.non_reentrant_checked,
                ));
                if ir.setter.blocks_proto && (!ir.setter.blocks_constructor || !ir.setter.blocks_prototype) && !ir.setter.checks_own_hop {
                    observations.push(
                        "Incomplete guard: setter blocks \"__proto__\" but still permits inherited \"constructor\" -> \"prototype\" traversal"
                            .to_string(),
                    );
                }
                observations.push(wit.trace.join(" -> "));

                let alternatives = vec![
                    StudyAlternative {
                        id: "isolate-nested-parse".to_string(),
                        label: "Isolate nested metadata parsing from outer deferred queue".to_string(),
                        summary: format!(
                            "0 / {} violations: parse nested metadata with plain JSON.parse or a reentrancy depth guard so nested payloads cannot push into the outer deferred list",
                            proof.total_cases,
                        ),
                        outcome: vec!["Nested payloads stay confined to local metadata parsing".to_string()],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                    StudyAlternative {
                        id: "placeholder-identity-and-own-setter".to_string(),
                        label:
                            "Verify placeholder identity (slot === entry) and enforce Object.hasOwn + prototype-key guards in path setter"
                                .to_string(),
                        summary: format!(
                            "0 / {} violations: walk own properties along subPath to confirm slot === entry before writing, and reject __proto__/constructor/prototype + non-own hops in `{}`",
                            proof.total_cases, ir.setter_name,
                        ),
                        outcome: vec![
                            "Every deferred write is restricted to verified own placeholder slots in the target tree".to_string(),
                        ],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "reentrancy_mode": ir.reentrancy_mode.label(),
                    "slice_offset": ir.slice_offset,
                    "root_prefix": ir.root_prefix,
                    "checks_placeholder_identity": ir.checks_placeholder_identity,
                    "setter_name": ir.setter_name,
                    "setter": {
                        "blocks_proto": ir.setter.blocks_proto,
                        "blocks_constructor": ir.setter.blocks_constructor,
                        "blocks_prototype": ir.setter.blocks_prototype,
                        "checks_own_hop": ir.setter.checks_own_hop,
                        "checks_non_null_object": ir.setter.checks_non_null_object,
                        "checks_own_final": ir.setter.checks_own_final,
                        "checks_expected_placeholder": ir.setter.checks_expected_placeholder,
                    },
                    "total_cases": proof.total_cases,
                    "non_reentrant_checked": proof.non_reentrant_checked,
                    "non_reentrant_failures": proof.non_reentrant_failures,
                    "failing_cases": proof.failing_cases,
                    "object_proto_failures": proof.object_proto_failures,
                    "string_proto_failures": proof.string_proto_failures,
                    "array_proto_failures": proof.array_proto_failures,
                    "constructor_proto_failures": proof.constructor_proto_failures,
                    "witness": witness_json(wit),
                    "object_proto_witness": proof.object_proto_witness.as_ref().map(witness_json),
                    "string_proto_witness": proof.string_proto_witness.as_ref().map(witness_json),
                    "constructor_proto_witness": proof.constructor_proto_witness.as_ref().map(witness_json),
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "reviver-pollution".to_string(),
                    id,
                    title: format!("{} ({})", ir.name, ir.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: ir.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} reentrant cases violate prototype isolation ({} Object.prototype, {} String.prototype, {} via constructor.prototype)",
                        proof.failing_cases,
                        proof.total_cases,
                        proof.object_proto_failures,
                        proof.string_proto_failures,
                        proof.constructor_proto_failures,
                    ),
                    unknown_reason: None,
                }
            } else {
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Prototype isolation holds across all {} reentrant cases and {} non-reentrant controls (reentrancy={}, placeholder_check={}, own_hop={})",
                    proof.total_cases,
                    proof.non_reentrant_checked,
                    ir.reentrancy_mode.label(),
                    ir.checks_placeholder_identity,
                    ir.setter.checks_own_hop,
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "reentrancy_mode": ir.reentrancy_mode.label(),
                    "slice_offset": ir.slice_offset,
                    "root_prefix": ir.root_prefix,
                    "checks_placeholder_identity": ir.checks_placeholder_identity,
                    "setter_name": ir.setter_name,
                    "total_cases": proof.total_cases,
                    "non_reentrant_checked": proof.non_reentrant_checked,
                    "non_reentrant_failures": 0usize,
                    "failing_cases": 0usize,
                    "object_proto_failures": 0usize,
                    "string_proto_failures": 0usize,
                    "array_proto_failures": 0usize,
                    "constructor_proto_failures": 0usize,
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "reviver-pollution".to_string(),
                    id,
                    title: format!("{} ({})", ir.name, ir.path),
                    headline: format!(
                        "`{}` preserves prototype isolation across all {} finite path cases (0 violations)",
                        ir.name, proof.total_cases,
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: ir.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {} reentrant cases violate prototype isolation", proof.total_cases),
                    unknown_reason: None,
                }
            }
        }
    }
}

fn witness_json(w: &ReviverWitness) -> serde_json::Value {
    serde_json::json!({
        "root_kind": w.root_kind.label(),
        "entry_path": w.entry_path,
        "sub_path": w.sub_path,
        "target_proto": w.target_proto.label(),
        "final_key": w.final_key,
        "via_constructor": w.via_constructor,
        "trace": w.trace,
    })
}

/// Runs the pure-Rust finite prototype-isolation prover over `program` (with optional `before`
/// program for `--diff` comparison), caching proof results per unique `ReviverModel` so every
/// distinct vulnerable site is reported without silent caps.
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = extract_program(program);
    let base_map: BTreeMap<(String, String), ReviverPollutionIr> = before
        .map(extract_program)
        .map(|ir| ir.pairs.into_iter().map(|p| ((p.path.clone(), p.name.clone()), p)).collect())
        .unwrap_or_default();

    let mut proof_cache: BTreeMap<ReviverModel, Result<ReviverPollutionProof, String>> = BTreeMap::new();
    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for pair in &head_ir.pairs {
        let base_id = format!("reviver-pollution:{}:{}", pair.path, pair.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = pair.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_pair = base_map.get(&(pair.path.clone(), pair.name.clone()));
        cases.push(build_case(pair, base_pair, id, &mut proof_cache));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vulnerable_model() -> ReviverModel {
        ReviverModel {
            root_prefix: Some("args".to_string()),
            slice_offset: 1,
            reentrancy_mode: ReentrancyMode::SharedQueue,
            checks_placeholder_identity: false,
            setter: PathSetterModel::default(),
        }
    }

    #[test]
    fn unguarded_shared_queue_proves_object_string_and_constructor_proto_violations() {
        let proof = prove_model(&vulnerable_model()).unwrap();
        assert_eq!(proof.total_cases, TOTAL_REENTRANT_CASES);
        assert_eq!(proof.non_reentrant_checked, SUBPATHS_PER_ROOT);
        assert_eq!(proof.non_reentrant_failures, 0);
        assert_eq!(proof.failing_cases, 105);
        assert_eq!(proof.object_proto_failures, 65);
        assert_eq!(proof.string_proto_failures, 10);
        assert_eq!(proof.array_proto_failures, 30);
        assert_eq!(proof.constructor_proto_failures, 70);

        let w = proof.shortest_witness.as_ref().unwrap();
        assert_eq!(w.target_proto, ProtoTarget::ObjectPrototype);
        assert_eq!(w.entry_path, vec!["args", "0", "__proto__", "p"]);
        let sw = proof.string_proto_witness.as_ref().unwrap();
        assert_eq!(sw.target_proto, ProtoTarget::StringPrototype);
        let cw = proof.constructor_proto_witness.as_ref().unwrap();
        assert!(cw.via_constructor);
    }

    #[test]
    fn proto_only_guard_is_bypassed_by_constructor_prototype() {
        let mut model = vulnerable_model();
        model.setter.blocks_proto = true;
        model.setter.blocks_proto_final = true;

        let proof = prove_model(&model).unwrap();
        assert_eq!(proof.non_reentrant_failures, 0);
        assert_eq!(proof.failing_cases, 16);
        assert_eq!(proof.object_proto_failures, 4);
        assert_eq!(proof.string_proto_failures, 4);
        assert_eq!(proof.array_proto_failures, 8);
        assert_eq!(proof.constructor_proto_failures, 16);

        let w = proof.shortest_witness.as_ref().unwrap();
        assert!(w.via_constructor);
        assert_eq!(w.target_proto, ProtoTarget::ObjectPrototype);
        assert_eq!(&w.sub_path[..3], &["0", "constructor", "prototype"]);
    }

    #[test]
    fn all_three_defense_layers_independently_prove_zero_violations() {
        let mut fix_a = vulnerable_model();
        fix_a.reentrancy_mode = ReentrancyMode::Isolated;
        assert_eq!(prove_model(&fix_a).unwrap().failing_cases, 0);

        let mut fix_b = vulnerable_model();
        fix_b.checks_placeholder_identity = true;
        assert_eq!(prove_model(&fix_b).unwrap().failing_cases, 0);

        let mut fix_c = vulnerable_model();
        fix_c.setter = PathSetterModel {
            blocks_proto: true,
            blocks_constructor: true,
            blocks_prototype: true,
            blocks_proto_final: true,
            blocks_constructor_final: true,
            blocks_prototype_final: true,
            checks_own_hop: true,
            checks_non_null_object: true,
            checks_own_final: true,
            checks_expected_placeholder: false,
        };
        assert_eq!(prove_model(&fix_c).unwrap().failing_cases, 0);
    }
}
