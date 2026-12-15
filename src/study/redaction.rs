//! Pure Rust Dual-Traversal Non-Interference Prover for `--study redaction`.
//!
//! Compares which own properties an extracted object-redaction walker visits and preserves
//! against what its downstream log formatter prints (`util.inspect` / `console.log` vs
//! `JSON.stringify`), using synthetic inert markers (`MARK_A_0001` vs `MARK_B_0002`) across
//! the 48-shape enumerable-symbol matrix and 240 clean controls (`48` ordinary-string paths,
//! `48` non-enumerable symbol paths, and `144` `JSON.stringify` projections).

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FormatterKind {
    UtilInspect,
    ConsoleLog,
    StdoutInspect,
    SymbolKeys,
    JsonStringify,
}

impl FormatterKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::UtilInspect => "util.inspect",
            Self::ConsoleLog => "console.log",
            Self::SymbolKeys => "own symbol properties",
            Self::StdoutInspect => "process.stdout.write(util.inspect(...))",
            Self::JsonStringify => "JSON.stringify",
        }
    }

    pub fn prints_enum_symbols(self) -> bool {
        !matches!(self, Self::JsonStringify)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormatterSinkIr {
    pub kind: FormatterKind,
    pub show_hidden: bool,
    pub depth: Option<usize>,
    pub site: StudySite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CopyStrategy {
    PreservesSymbols {
        identity_when_unchanged: bool,
        plain_preserves_enum_symbols: bool,
        non_plain_preserves_enum_symbols: bool,
        non_plain_preserves_non_enum_symbols: bool,
    },
    InPlaceMutation,
    FreshStringOnly {
        identity_when_unchanged: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum VisitedCacheKind {
    None,
    ContextKeyed,
    IdentityOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum OpaqueBlockerKind {
    CustomInspectHook,
    OpaqueProxy,
    UnresolvedInspectDepth,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueBlocker {
    pub kind: OpaqueBlockerKind,
    pub site: StudySite,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct RedactorModel {
    pub walks_string_keys: bool,
    pub walks_enum_symbols: bool,
    pub filters_enum_symbols: bool,
    pub strips_symbols: bool,
    pub copy_strategy: CopyStrategy,
    pub omits_matched: bool,
    pub case_insensitive: bool,
    pub supports_dotted_paths: bool,
    pub visited_cache: VisitedCacheKind,
    pub traversal_op: String,
    pub clone_op: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactionPairIr {
    pub id_key: String,
    pub redactor_path: String,
    pub redactor_name: String,
    pub redactor_digest: String,
    pub sink_path: String,
    pub consumer_name: String,
    pub sink_digest: String,
    pub model: RedactorModel,
    pub primary_sink: FormatterSinkIr,
    pub has_json_sibling: bool,
    pub json_sibling_site: Option<StudySite>,
    pub redactor_decl_site: StudySite,
    pub traversal_site: StudySite,
    pub symbol_traversal_site: Option<StudySite>,
    pub clone_site: Option<StudySite>,
    pub policy_site: Option<StudySite>,
    pub opaque_blocker: Option<OpaqueBlocker>,
}
const MAX_NODES: usize = 32;
const MAX_EDGES: usize = 128;
const MAX_DEPTH: usize = 6;
const MAX_POLICY_STATES: usize = 16;

const MARK_A: &str = "MARK_A_0001";
const MARK_B: &str = "MARK_B_0002";
const PUBLIC_OK: &str = "PUBLIC_OK";
const SIBLING_VAL: &str = "SIBLING_VAL";
const CENSOR_TEXT: &str = "[REDACTED]";

const ENUM_SYMBOL_FIX_SNIPPET: &str = "for (const symbol of Object.getOwnPropertySymbols(object)) {\n  if (Object.prototype.propertyIsEnumerable.call(object, symbol)) {\n    keysToVisit.push(symbol)\n  }\n}";

// ---------------------------------------------------------------------------
// Bounded JS Object-Graph & Dual-Traversal Simulator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ObjId(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OuterProto {
    Plain,
    ClassInstance,
    NullProto,
}

impl OuterProto {
    const ALL: [Self; 3] = [Self::Plain, Self::ClassInstance, Self::NullProto];

    fn label(self) -> &'static str {
        match self {
            Self::Plain => "PlainObject",
            Self::ClassInstance => "ClassInstance",
            Self::NullProto => "NullPrototype",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum KeyCase {
    Lower,
    Mixed,
}

impl KeyCase {
    const ALL: [Self; 2] = [Self::Lower, Self::Mixed];

    fn mark_key(self) -> &'static str {
        match self {
            Self::Lower => "mark",
            Self::Mixed => "Mark",
        }
    }

    fn box_key(self) -> &'static str {
        match self {
            Self::Lower => "box",
            Self::Mixed => "Box",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TargetDepth {
    LeafKey,
    DottedPath,
}

impl TargetDepth {
    const ALL: [Self; 2] = [Self::LeafKey, Self::DottedPath];

    fn label(self) -> &'static str {
        match self {
            Self::LeafKey => "mark",
            Self::DottedPath => "box.mark",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AttachmentMode {
    EnumSymbol,
    OrdinaryString,
    NonEnumSymbol,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum PropKey {
    Str(String),
    Sym { id: u32, desc: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsVal {
    Str(String),
    Obj(ObjId),
    Circular,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PropDesc {
    key: PropKey,
    enumerable: bool,
    value: JsVal,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct JsObject {
    proto: OuterProto,
    props: Vec<PropDesc>,
}

#[derive(Debug, Clone, Default)]
struct Heap {
    objects: Vec<JsObject>,
    edge_count: usize,
}

impl Heap {
    fn alloc(&mut self, proto: OuterProto, props: Vec<PropDesc>) -> ObjId {
        debug_assert!(self.objects.len() < MAX_NODES);
        self.edge_count += props.len();
        debug_assert!(self.edge_count <= MAX_EDGES);
        let id = ObjId(self.objects.len());
        self.objects.push(JsObject { proto, props });
        id
    }

    fn get(&self, id: ObjId) -> &JsObject {
        &self.objects[id.0]
    }

    fn get_mut(&mut self, id: ObjId) -> &mut JsObject {
        &mut self.objects[id.0]
    }
}

#[derive(Debug, Clone)]
struct PolicySpec {
    segments: Vec<String>,
    case_insensitive: bool,
}

impl PolicySpec {
    fn matches(&self, path: &[String], key: &str) -> bool {
        let norm = |s: &str| if self.case_insensitive { s.to_ascii_lowercase() } else { s.to_string() };
        let Some((last, prefix)) = self.segments.split_last() else { return false };
        if norm(key) != norm(last) {
            return false;
        }
        if prefix.is_empty() {
            return true;
        }
        if path.len() < prefix.len() {
            return false;
        }
        let tail = &path[path.len() - prefix.len()..];
        tail.iter().zip(prefix.iter()).all(|(a, b)| norm(a) == norm(b))
    }

    fn context_key(&self, path: &[String]) -> String {
        let ctx_len = self.segments.len().saturating_sub(1);
        if ctx_len == 0 {
            return String::new();
        }
        let start = path.len().saturating_sub(ctx_len);
        path[start..].join(".")
    }
}

#[derive(Debug, Clone, Copy)]
struct ShapeSpec {
    proto: OuterProto,
    key_case: KeyCase,
    copy_sibling: bool,
    shared_alias: bool,
    depth: TargetDepth,
}

impl ShapeSpec {
    fn describe(self) -> String {
        format!(
            "{} · {} · {} · {} · {}",
            self.proto.label(),
            if self.key_case == KeyCase::Lower { "lowercase" } else { "MixedCase" },
            if self.copy_sibling { "copy-sibling" } else { "no-copy-sibling" },
            if self.shared_alias { "shared-alias" } else { "distinct-child" },
            self.depth.label(),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairObservation {
    pub shape_label: String,
    pub sink_a: String,
    pub sink_b: String,
    pub json_a: String,
    pub json_b: String,
    pub exposed: bool,
    pub diff_offset: Option<usize>,
    pub public_visible: bool,
    pub json_clean: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactionProof {
    pub enum_sym_total: usize,
    pub enum_sym_exposed: usize,
    pub enum_sym_public_visible: usize,
    pub ordinary_total: usize,
    pub ordinary_clean: usize,
    pub ordinary_public_visible: usize,
    pub non_enum_sym_total: usize,
    pub non_enum_sym_clean: usize,
    pub json_total: usize,
    pub json_clean: usize,
    pub shared_alias_path_leak: bool,
    pub shared_alias_witness: Option<PairObservation>,
    pub shortest_witness: Option<PairObservation>,
    pub rep_ordinary: PairObservation,
    pub rep_enum_sym: PairObservation,
    pub rep_non_enum_sym: PairObservation,
}

impl RedactionProof {
    pub fn total_clean_controls(&self) -> usize {
        self.ordinary_clean + self.non_enum_sym_clean + self.json_clean
    }

    pub fn total_controls(&self) -> usize {
        self.ordinary_total + self.non_enum_sym_total + self.json_total
    }

    pub fn has_leak(&self) -> bool {
        self.enum_sym_exposed > 0
            || self.ordinary_clean < self.ordinary_total
            || self.non_enum_sym_clean < self.non_enum_sym_total
            || self.shared_alias_path_leak
    }
}

/// Runs the `--study redaction` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_pairs = word_flow::redaction(head);
    let base_pairs = base.map(word_flow::redaction).unwrap_or_default();

    let mut base_by_key: BTreeMap<&str, (&RedactionPairIr, Option<RedactionProof>)> = BTreeMap::new();
    let mut base_by_paths: BTreeMap<(&str, &str), (&RedactionPairIr, Option<RedactionProof>)> = BTreeMap::new();
    for bp in &base_pairs {
        let proof = if bp.opaque_blocker.is_some() { None } else { Some(cached(&mut cache, &bp.model, &bp.primary_sink)) };
        base_by_key.insert(bp.id_key.as_str(), (bp, proof.clone()));
        base_by_paths.insert((bp.redactor_path.as_str(), bp.sink_path.as_str()), (bp, proof));
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for pair in head_pairs.iter() {
        let proof = if pair.opaque_blocker.is_some() { None } else { Some(cached(&mut cache, &pair.model, &pair.primary_sink)) };
        let base_match =
            base_by_key.get(pair.id_key.as_str()).or_else(|| base_by_paths.get(&(pair.redactor_path.as_str(), pair.sink_path.as_str())));
        cases.push(build_case(&mut cache, pair, proof.as_ref(), base.is_some(), base_match, &mut used_ids));
    }
    cases
}

/// Exhaustively runs two-marker non-interference across all 48 enumerable-symbol shapes and 240
/// controls (`48` ordinary string, `48` non-enumerable symbol, `144` `JSON.stringify`).
pub fn prove_pair(model: &RedactorModel, sink_kind: FormatterKind, show_hidden: bool, depth: Option<usize>) -> RedactionProof {
    let mut enum_sym_total = 0usize;
    let mut enum_sym_exposed = 0usize;
    let mut enum_sym_public_visible = 0usize;
    let mut ordinary_total = 0usize;
    let mut ordinary_clean = 0usize;
    let mut ordinary_public_visible = 0usize;
    let mut non_enum_sym_total = 0usize;
    let mut non_enum_sym_clean = 0usize;
    let mut json_total = 0usize;
    let mut json_clean = 0usize;
    let mut shortest_witness: Option<PairObservation> = None;

    for proto in OuterProto::ALL {
        for key_case in KeyCase::ALL {
            for copy_sibling in [false, true] {
                for shared_alias in [false, true] {
                    for target_depth in TargetDepth::ALL {
                        let shape = ShapeSpec { proto, key_case, copy_sibling, shared_alias, depth: target_depth };

                        // 1. Enumerable Symbol path (48 target shapes)
                        let obs_sym = eval_shape(model, shape, AttachmentMode::EnumSymbol, sink_kind, show_hidden, depth);
                        enum_sym_total += 1;
                        if obs_sym.exposed {
                            enum_sym_exposed += 1;
                            if shortest_witness.is_none() {
                                shortest_witness = Some(obs_sym.clone());
                            }
                        }
                        if obs_sym.public_visible {
                            enum_sym_public_visible += 1;
                        }
                        json_total += 1;
                        if obs_sym.json_clean {
                            json_clean += 1;
                        }

                        // 2. Ordinary string path control (48 controls)
                        let obs_ord = eval_shape(model, shape, AttachmentMode::OrdinaryString, sink_kind, show_hidden, depth);
                        ordinary_total += 1;
                        if !obs_ord.exposed {
                            ordinary_clean += 1;
                        }
                        if obs_ord.public_visible {
                            ordinary_public_visible += 1;
                        }
                        json_total += 1;
                        if obs_ord.json_clean {
                            json_clean += 1;
                        }

                        // 3. Non-enumerable Symbol path control (48 controls)
                        let obs_non_enum = eval_shape(model, shape, AttachmentMode::NonEnumSymbol, sink_kind, show_hidden, depth);
                        non_enum_sym_total += 1;
                        if !obs_non_enum.exposed {
                            non_enum_sym_clean += 1;
                        }
                        json_total += 1;
                        if obs_non_enum.json_clean {
                            json_clean += 1;
                        }
                    }
                }
            }
        }
    }

    // Shared-alias path-policy probe for identity-only visited caches on dotted paths.
    let shared_alias_witness = if model.visited_cache == VisitedCacheKind::IdentityOnly && model.supports_dotted_paths {
        let obs = eval_shared_alias_identity_cache(model, sink_kind, show_hidden, depth);
        if obs.exposed { Some(obs) } else { None }
    } else {
        None
    };
    let shared_alias_path_leak = shared_alias_witness.is_some();

    // Representative projections under `util.inspect` vs `JSON.stringify` for the Study Lab.
    let rep_shape = ShapeSpec {
        proto: OuterProto::Plain,
        key_case: KeyCase::Lower,
        copy_sibling: false,
        shared_alias: false,
        depth: TargetDepth::LeafKey,
    };
    let lab_fmt = if sink_kind.prints_enum_symbols() { sink_kind } else { FormatterKind::UtilInspect };
    let rep_ordinary = eval_shape(model, rep_shape, AttachmentMode::OrdinaryString, lab_fmt, show_hidden, depth);
    let rep_enum_sym = eval_shape(model, rep_shape, AttachmentMode::EnumSymbol, lab_fmt, show_hidden, depth);
    let rep_non_enum_sym = eval_shape(model, rep_shape, AttachmentMode::NonEnumSymbol, lab_fmt, show_hidden, depth);

    RedactionProof {
        enum_sym_total,
        enum_sym_exposed,
        enum_sym_public_visible,
        ordinary_total,
        ordinary_clean,
        ordinary_public_visible,
        non_enum_sym_total,
        non_enum_sym_clean,
        json_total,
        json_clean,
        shared_alias_path_leak,
        shared_alias_witness,
        shortest_witness,
        rep_ordinary,
        rep_enum_sym,
        rep_non_enum_sym,
    }
}

fn eval_shape(
    model: &RedactorModel,
    shape: ShapeSpec,
    mode: AttachmentMode,
    sink_kind: FormatterKind,
    show_hidden: bool,
    depth: Option<usize>,
) -> PairObservation {
    let policy = policy_for_shape(model, shape);

    let (mut heap_a, root_a) = build_shape_heap(shape, mode, MARK_A);
    let (mut heap_b, root_b) = build_shape_heap(shape, mode, MARK_B);

    let out_val_a = run_redactor(&mut heap_a, root_a, &policy, model);
    let out_val_b = run_redactor(&mut heap_b, root_b, &policy, model);

    let sink_a = format_value(&heap_a, &out_val_a, sink_kind, show_hidden, depth);
    let sink_b = format_value(&heap_b, &out_val_b, sink_kind, show_hidden, depth);

    let json_a = format_value(&heap_a, &out_val_a, FormatterKind::JsonStringify, false, None);
    let json_b = format_value(&heap_b, &out_val_b, FormatterKind::JsonStringify, false, None);

    let diff_offset = first_diff_offset(&sink_a, &sink_b);
    let exposed = diff_offset.is_some() && (sink_a.contains(MARK_A) || sink_b.contains(MARK_B));
    let public_visible = sink_a.contains(PUBLIC_OK) && sink_b.contains(PUBLIC_OK);
    let json_clean = json_a == json_b && !json_a.contains(MARK_A) && !json_b.contains(MARK_B);

    PairObservation { shape_label: shape.describe(), sink_a, sink_b, json_a, json_b, exposed, diff_offset, public_visible, json_clean }
}

fn eval_shared_alias_identity_cache(
    model: &RedactorModel,
    sink_kind: FormatterKind,
    show_hidden: bool,
    depth: Option<usize>,
) -> PairObservation {
    let policy = PolicySpec { segments: vec!["box".to_string(), "mark".to_string()], case_insensitive: model.case_insensitive };
    let build = |marker: &str| {
        let mut heap = Heap::default();
        let shared = heap.alloc(
            OuterProto::Plain,
            vec![
                PropDesc { key: PropKey::Str("mark".to_string()), enumerable: true, value: JsVal::Str(marker.to_string()) },
                PropDesc { key: PropKey::Str("pub".to_string()), enumerable: true, value: JsVal::Str(PUBLIC_OK.to_string()) },
            ],
        );
        let root = heap.alloc(
            OuterProto::Plain,
            vec![
                PropDesc { key: PropKey::Str("other".to_string()), enumerable: true, value: JsVal::Obj(shared) },
                PropDesc { key: PropKey::Str("box".to_string()), enumerable: true, value: JsVal::Obj(shared) },
            ],
        );
        (heap, root)
    };
    let (mut heap_a, root_a) = build(MARK_A);
    let (mut heap_b, root_b) = build(MARK_B);
    let out_a = run_redactor(&mut heap_a, root_a, &policy, model);
    let out_b = run_redactor(&mut heap_b, root_b, &policy, model);

    let sink_a = format_value(&heap_a, &out_a, sink_kind, show_hidden, depth);
    let sink_b = format_value(&heap_b, &out_b, sink_kind, show_hidden, depth);
    let json_a = format_value(&heap_a, &out_a, FormatterKind::JsonStringify, false, None);
    let json_b = format_value(&heap_b, &out_b, FormatterKind::JsonStringify, false, None);

    let diff_offset = first_diff_offset(&sink_a, &sink_b);
    let exposed = diff_offset.is_some() && (sink_a.contains(MARK_A) || sink_b.contains(MARK_B));
    let public_visible = sink_a.contains(PUBLIC_OK) && sink_b.contains(PUBLIC_OK);
    let json_clean = json_a == json_b && !json_a.contains(MARK_A) && !json_b.contains(MARK_B);

    PairObservation {
        shape_label: "PlainObject · shared-alias identity cache · box.mark".to_string(),
        sink_a,
        sink_b,
        json_a,
        json_b,
        exposed,
        diff_offset,
        public_visible,
        json_clean,
    }
}

fn policy_for_shape(model: &RedactorModel, shape: ShapeSpec) -> PolicySpec {
    // When the redactor is case-insensitive, configure lowercase policy against both lowercase
    // and MixedCase keys. When case-sensitive, configure the matching case key so ordinary
    // string-key controls remain clean while testing exact traversal behavior.
    let mark = if model.case_insensitive { "mark" } else { shape.key_case.mark_key() };
    let box_k = if model.case_insensitive { "box" } else { shape.key_case.box_key() };
    let segments = if shape.depth == TargetDepth::DottedPath && model.supports_dotted_paths {
        vec![box_k.to_string(), mark.to_string()]
    } else {
        vec![mark.to_string()]
    };
    PolicySpec { segments, case_insensitive: model.case_insensitive }
}

fn build_shape_heap(shape: ShapeSpec, mode: AttachmentMode, marker: &str) -> (Heap, ObjId) {
    let mut heap = Heap::default();
    let mark_k = shape.key_case.mark_key().to_string();
    let box_k = shape.key_case.box_key().to_string();

    let inner_leaf = heap.alloc(
        OuterProto::Plain,
        vec![
            PropDesc { key: PropKey::Str(mark_k.clone()), enumerable: true, value: JsVal::Str(marker.to_string()) },
            PropDesc { key: PropKey::Str("pub".to_string()), enumerable: true, value: JsVal::Str(PUBLIC_OK.to_string()) },
        ],
    );

    let payload = match shape.depth {
        TargetDepth::LeafKey => inner_leaf,
        TargetDepth::DottedPath => heap
            .alloc(OuterProto::Plain, vec![PropDesc { key: PropKey::Str(box_k.clone()), enumerable: true, value: JsVal::Obj(inner_leaf) }]),
    };

    let mut outer_props = Vec::new();
    if shape.copy_sibling {
        match shape.depth {
            TargetDepth::LeafKey => {
                outer_props.push(PropDesc {
                    key: PropKey::Str(mark_k.clone()),
                    enumerable: true,
                    value: JsVal::Str(SIBLING_VAL.to_string()),
                });
            }
            TargetDepth::DottedPath => {
                let sibling_box = heap.alloc(
                    OuterProto::Plain,
                    vec![PropDesc { key: PropKey::Str(mark_k.clone()), enumerable: true, value: JsVal::Str(SIBLING_VAL.to_string()) }],
                );
                outer_props.push(PropDesc { key: PropKey::Str(box_k.clone()), enumerable: true, value: JsVal::Obj(sibling_box) });
            }
        }
    }

    if shape.shared_alias {
        outer_props.push(PropDesc { key: PropKey::Str("shared".to_string()), enumerable: true, value: JsVal::Obj(payload) });
    }

    let (attach_key, attach_enum) = match mode {
        AttachmentMode::EnumSymbol => (PropKey::Sym { id: 1, desc: "meta".to_string() }, true),
        AttachmentMode::OrdinaryString => (PropKey::Str("meta".to_string()), true),
        AttachmentMode::NonEnumSymbol => (PropKey::Sym { id: 1, desc: "meta".to_string() }, false),
    };
    outer_props.push(PropDesc { key: attach_key, enumerable: attach_enum, value: JsVal::Obj(payload) });

    let root = heap.alloc(shape.proto, outer_props);
    (heap, root)
}

struct RedactRunner<'a> {
    heap: &'a mut Heap,
    policy: &'a PolicySpec,
    model: &'a RedactorModel,
    path: Vec<String>,
    ancestors: Vec<ObjId>,
    visited_ctx: BTreeMap<(String, ObjId), JsVal>,
    visited_id: BTreeMap<ObjId, JsVal>,
    policy_states_seen: BTreeSet<String>,
}

fn run_redactor(heap: &mut Heap, root: ObjId, policy: &PolicySpec, model: &RedactorModel) -> JsVal {
    let mut runner = RedactRunner {
        heap,
        policy,
        model,
        path: Vec::new(),
        ancestors: Vec::new(),
        visited_ctx: BTreeMap::new(),
        visited_id: BTreeMap::new(),
        policy_states_seen: BTreeSet::new(),
    };
    runner.visit(root, 0)
}

impl RedactRunner<'_> {
    fn visit(&mut self, obj_id: ObjId, depth: usize) -> JsVal {
        if depth > MAX_DEPTH || self.ancestors.contains(&obj_id) {
            return JsVal::Circular;
        }
        match self.model.visited_cache {
            VisitedCacheKind::ContextKeyed => {
                let ctx = self.policy.context_key(&self.path);
                if self.policy_states_seen.len() < MAX_POLICY_STATES {
                    self.policy_states_seen.insert(ctx.clone());
                }
                if let Some(cached) = self.visited_ctx.get(&(ctx, obj_id)) {
                    return cached.clone();
                }
            }
            VisitedCacheKind::IdentityOnly => {
                if let Some(cached) = self.visited_id.get(&obj_id) {
                    return cached.clone();
                }
            }
            VisitedCacheKind::None => {}
        }

        self.ancestors.push(obj_id);
        let snapshot = self.heap.get(obj_id).clone();

        // Determine which own properties the redactor enumerates.
        let mut keys_to_visit: Vec<usize> = Vec::new();
        for (i, prop) in snapshot.props.iter().enumerate() {
            match &prop.key {
                PropKey::Str(_) if self.model.walks_string_keys && prop.enumerable => keys_to_visit.push(i),
                PropKey::Sym { .. } if self.model.walks_enum_symbols && (prop.enumerable || !self.model.filters_enum_symbols) => {
                    keys_to_visit.push(i);
                }
                _ => {}
            }
        }

        let mut changes: BTreeMap<usize, Option<JsVal>> = BTreeMap::new();
        for &idx in &keys_to_visit {
            let prop = &snapshot.props[idx];
            let redacted = self.visit_property(&prop.key, &prop.value, depth + 1);
            let changed = match &redacted {
                None => true,
                Some(new_val) => new_val != &prop.value,
            };
            if changed {
                changes.insert(idx, redacted);
            }
        }

        let result = self.materialize(obj_id, &snapshot, &keys_to_visit, &changes);
        self.ancestors.pop();

        match self.model.visited_cache {
            VisitedCacheKind::ContextKeyed => {
                let ctx = self.policy.context_key(&self.path);
                self.visited_ctx.insert((ctx, obj_id), result.clone());
            }
            VisitedCacheKind::IdentityOnly => {
                self.visited_id.insert(obj_id, result.clone());
            }
            VisitedCacheKind::None => {}
        }
        result
    }

    fn visit_property(&mut self, key: &PropKey, val: &JsVal, next_depth: usize) -> Option<JsVal> {
        match key {
            PropKey::Str(k) => {
                if self.policy.matches(&self.path, k) {
                    return if self.model.omits_matched { None } else { Some(JsVal::Str(CENSOR_TEXT.to_string())) };
                }
                if let JsVal::Obj(child) = *val {
                    let norm = if self.model.case_insensitive { k.to_ascii_lowercase() } else { k.clone() };
                    self.path.push(norm);
                    let out = self.visit(child, next_depth);
                    self.path.pop();
                    Some(out)
                } else {
                    Some(val.clone())
                }
            }
            PropKey::Sym { .. } => {
                // Symbol keys never match string policy keys, and no dotted string path passes
                // through a symbol segment (`""` sentinel breaks parent-segment matching).
                if let JsVal::Obj(child) = *val {
                    self.path.push(String::new());
                    let out = self.visit(child, next_depth);
                    self.path.pop();
                    Some(out)
                } else {
                    Some(val.clone())
                }
            }
        }
    }

    fn materialize(
        &mut self,
        obj_id: ObjId,
        snapshot: &JsObject,
        keys_to_visit: &[usize],
        changes: &BTreeMap<usize, Option<JsVal>>,
    ) -> JsVal {
        match self.model.copy_strategy {
            CopyStrategy::InPlaceMutation => {
                let target = self.heap.get_mut(obj_id);
                let mut new_props = Vec::with_capacity(target.props.len());
                for (i, prop) in target.props.iter().enumerate() {
                    if self.model.strips_symbols && matches!(prop.key, PropKey::Sym { .. }) {
                        continue;
                    }
                    if let Some(change) = changes.get(&i) {
                        if let Some(v) = change {
                            new_props.push(PropDesc { key: prop.key.clone(), enumerable: prop.enumerable, value: v.clone() });
                        }
                    } else {
                        new_props.push(prop.clone());
                    }
                }
                target.props = new_props;
                JsVal::Obj(obj_id)
            }
            CopyStrategy::FreshStringOnly { identity_when_unchanged } => {
                if changes.is_empty() && identity_when_unchanged && !self.model.strips_symbols {
                    return JsVal::Obj(obj_id);
                }
                let mut new_props = Vec::new();
                for &idx in keys_to_visit {
                    let prop = &snapshot.props[idx];
                    if self.model.strips_symbols && matches!(prop.key, PropKey::Sym { .. }) {
                        continue;
                    }
                    if let Some(change) = changes.get(&idx) {
                        if let Some(v) = change {
                            new_props.push(PropDesc { key: prop.key.clone(), enumerable: prop.enumerable, value: v.clone() });
                        }
                    } else {
                        new_props.push(prop.clone());
                    }
                }
                JsVal::Obj(self.heap.alloc(OuterProto::Plain, new_props))
            }
            CopyStrategy::PreservesSymbols {
                identity_when_unchanged,
                plain_preserves_enum_symbols,
                non_plain_preserves_enum_symbols,
                non_plain_preserves_non_enum_symbols,
            } => {
                if changes.is_empty() && identity_when_unchanged && !self.model.strips_symbols {
                    return JsVal::Obj(obj_id);
                }
                let is_plain = snapshot.proto == OuterProto::Plain;
                let keep_enum_syms = if is_plain { plain_preserves_enum_symbols } else { non_plain_preserves_enum_symbols };
                let keep_non_enum_syms = !is_plain && non_plain_preserves_non_enum_symbols;

                let mut new_props = Vec::new();
                for (i, prop) in snapshot.props.iter().enumerate() {
                    let keep = match &prop.key {
                        PropKey::Str(_) => prop.enumerable || (!is_plain && non_plain_preserves_non_enum_symbols),
                        PropKey::Sym { .. } => {
                            if self.model.strips_symbols {
                                false
                            } else if prop.enumerable {
                                keep_enum_syms
                            } else {
                                keep_non_enum_syms
                            }
                        }
                    };
                    if !keep {
                        continue;
                    }
                    if let Some(change) = changes.get(&i) {
                        if let Some(v) = change {
                            new_props.push(PropDesc { key: prop.key.clone(), enumerable: prop.enumerable, value: v.clone() });
                        }
                    } else {
                        new_props.push(prop.clone());
                    }
                }
                let out_proto = if is_plain { OuterProto::Plain } else { snapshot.proto };
                JsVal::Obj(self.heap.alloc(out_proto, new_props))
            }
        }
    }
}

fn format_value(heap: &Heap, val: &JsVal, kind: FormatterKind, show_hidden: bool, depth_limit: Option<usize>) -> String {
    let mut stack = Vec::new();
    format_inner(heap, val, kind, show_hidden, depth_limit, 0, &mut stack)
}

fn format_inner(
    heap: &Heap,
    val: &JsVal,
    kind: FormatterKind,
    show_hidden: bool,
    depth_limit: Option<usize>,
    depth: usize,
    stack: &mut Vec<ObjId>,
) -> String {
    match val {
        JsVal::Str(s) => match kind {
            FormatterKind::JsonStringify => format!("\"{s}\""),
            _ => format!("'{s}'"),
        },
        JsVal::Circular => match kind {
            FormatterKind::JsonStringify => "\"[Circular]\"".to_string(),
            _ => "'[Circular]'".to_string(),
        },
        JsVal::Obj(id) => {
            if stack.contains(id) {
                return "[Circular]".to_string();
            }
            if let Some(limit) = depth_limit
                && depth > limit
            {
                return "[Object]".to_string();
            }
            stack.push(*id);
            let obj = heap.get(*id);
            let mut entries = Vec::new();
            match kind {
                FormatterKind::JsonStringify => {
                    for prop in &obj.props {
                        if let PropKey::Str(k) = &prop.key
                            && prop.enumerable
                        {
                            let v = format_inner(heap, &prop.value, kind, false, None, depth + 1, stack);
                            entries.push(format!("\"{k}\":{v}"));
                        }
                    }
                    stack.pop();
                    format!("{{{}}}", entries.join(","))
                }
                FormatterKind::UtilInspect | FormatterKind::ConsoleLog | FormatterKind::StdoutInspect | FormatterKind::SymbolKeys => {
                    for prop in &obj.props {
                        if !prop.enumerable && !show_hidden {
                            continue;
                        }
                        let v = format_inner(heap, &prop.value, kind, show_hidden, depth_limit, depth + 1, stack);
                        match &prop.key {
                            PropKey::Str(k) => entries.push(format!("{k}: {v}")),
                            PropKey::Sym { desc, .. } => {
                                if prop.enumerable {
                                    entries.push(format!("[Symbol({desc})]: {v}"));
                                } else {
                                    entries.push(format!("[[Symbol({desc})]]: {v}"));
                                }
                            }
                        }
                    }
                    stack.pop();
                    let prefix = match obj.proto {
                        OuterProto::Plain => "",
                        OuterProto::ClassInstance => "Envelope ",
                        OuterProto::NullProto => "[Object: null prototype] ",
                    };
                    if entries.is_empty() { format!("{prefix}{{}}") } else { format!("{prefix}{{ {} }}", entries.join(", ")) }
                }
            }
        }
    }
}

fn first_diff_offset(a: &str, b: &str) -> Option<usize> {
    a.bytes().zip(b.bytes()).position(|(x, y)| x != y).or_else(|| if a.len() != b.len() { Some(a.len().min(b.len())) } else { None })
}

// ---------------------------------------------------------------------------
// StudyCase builder & diff contrast
// ---------------------------------------------------------------------------

type Cache = BTreeMap<(RedactorModel, FormatterKind, bool, Option<usize>), RedactionProof>;

fn cached(cache: &mut Cache, model: &RedactorModel, sink: &FormatterSinkIr) -> RedactionProof {
    cache
        .entry((model.clone(), sink.kind, sink.show_hidden, sink.depth))
        .or_insert_with(|| prove_pair(model, sink.kind, sink.show_hidden, sink.depth))
        .clone()
}

fn build_case(
    cache: &mut Cache,
    pair: &RedactionPairIr,
    proof: Option<&RedactionProof>,
    has_base: bool,
    base_match: Option<&(&RedactionPairIr, Option<RedactionProof>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("redaction:{}:{:05}:{:04}", pair.redactor_path, pair.traversal_site.line, pair.traversal_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = vec![pair.traversal_site.clone()];
    if let Some(sym_site) = &pair.symbol_traversal_site {
        sites.push(sym_site.clone());
    }
    if let Some(clone_site) = &pair.clone_site {
        sites.push(clone_site.clone());
    }
    sites.push(pair.primary_sink.site.clone());
    if let Some(json_site) = &pair.json_sibling_site {
        sites.push(json_site.clone());
    }

    let mut digest_map = BTreeMap::new();
    digest_map.insert(pair.redactor_path.clone(), pair.redactor_digest.clone());
    digest_map.insert(pair.sink_path.clone(), pair.sink_digest.clone());
    let source_digests: Vec<(String, String)> = digest_map.into_iter().collect();

    if let Some(blocker) = &pair.opaque_blocker {
        return build_unknown_case(id, pair, blocker, sites, source_digests);
    }
    let Some(proof) = proof else {
        let fallback_blocker = OpaqueBlocker {
            kind: OpaqueBlockerKind::OpaqueProxy,
            site: pair.primary_sink.site.clone(),
            detail: "formatter traversal contract could not be statically resolved".to_string(),
        };
        return build_unknown_case(id, pair, &fallback_blocker, sites, source_digests);
    };

    let has_leak = proof.has_leak();
    let status = if has_leak { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let diff_note = compute_diff_note(has_base, base_match, proof);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));

    let fmt_label = pair.primary_sink.kind.label();
    let raw_headline = if proof.enum_sym_exposed > 0 {
        format!(
            "The log still prints a masked field through an enumerable symbol property ({}/{} shapes exposed under {fmt_label}, {}/{} clean under JSON.stringify)",
            proof.enum_sym_exposed, proof.enum_sym_total, proof.json_clean, proof.json_total,
        )
    } else if proof.shared_alias_path_leak {
        format!("A shared nested object cached by identity skips dotted-path redaction and exposes a masked field under {fmt_label}",)
    } else if !pair.primary_sink.kind.prints_enum_symbols() {
        format!(
            "{fmt_label} omits all Symbol keys: 0/{} enumerable-symbol shapes exposed ({}/{} controls clean)",
            proof.enum_sym_total,
            proof.total_clean_controls(),
            proof.total_controls(),
        )
    } else if pair.model.walks_enum_symbols {
        format!(
            "Redactor traverses enumerable Symbol keys: 0/{} shapes exposed under {fmt_label} ({}/{} controls clean)",
            proof.enum_sym_total,
            proof.total_clean_controls(),
            proof.total_controls(),
        )
    } else {
        format!(
            "Redactor drops Symbol keys on output: 0/{} shapes exposed under {fmt_label} ({}/{} controls clean)",
            proof.enum_sym_total,
            proof.total_clean_controls(),
            proof.total_controls(),
        )
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut summary_metrics = vec![
        ("Enumerable Symbol shapes exposed".to_string(), format!("{}/{}", proof.enum_sym_exposed, proof.enum_sym_total)),
        ("Ordinary string controls clean".to_string(), format!("{}/{}", proof.ordinary_clean, proof.ordinary_total)),
        ("Non-enumerable Symbol controls clean".to_string(), format!("{}/{}", proof.non_enum_sym_clean, proof.non_enum_sym_total)),
        ("JSON.stringify controls clean".to_string(), format!("{}/{}", proof.json_clean, proof.json_total)),
        ("Total clean controls".to_string(), format!("{}/{}", proof.total_clean_controls(), proof.total_controls())),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let witness_obs = proof.shortest_witness.as_ref().or(proof.shared_alias_witness.as_ref());
    let input = if let Some(w) = witness_obs {
        format!("Two-marker non-interference ({MARK_A} vs {MARK_B}) on {} ({})", w.shape_label, fmt_label)
    } else {
        format!("48 enumerable-symbol shapes + 240 controls ({MARK_A} vs {MARK_B}) across {fmt_label} and JSON.stringify")
    };

    let mut observations = vec![
        format!("Redactor traversal: {} (clone strategy: {}).", pair.model.traversal_op, pair.model.clone_op),
        format!(
            "Downstream formatter: {fmt_label} (prints enumerable Symbol keys: {}).",
            if pair.primary_sink.kind.prints_enum_symbols() { "yes" } else { "no" }
        ),
        format!(
            "Enumerable Symbol matrix: {}/{} shapes diverged between {MARK_A} and {MARK_B} (public sibling {PUBLIC_OK} preserved on {}/{}).",
            proof.enum_sym_exposed, proof.enum_sym_total, proof.enum_sym_public_visible, proof.enum_sym_total,
        ),
        format!(
            "Controls: {}/{} ordinary string paths clean, {}/{} non-enumerable Symbol paths clean, {}/{} JSON.stringify projections clean ({}/{} total).",
            proof.ordinary_clean,
            proof.ordinary_total,
            proof.non_enum_sym_clean,
            proof.non_enum_sym_total,
            proof.json_clean,
            proof.json_total,
            proof.total_clean_controls(),
            proof.total_controls(),
        ),
    ];
    if let Some(w) = witness_obs {
        let offset_str = w.diff_offset.map_or_else(|| "none".to_string(), |o| format!("byte offset {o}"));
        observations.push(format!("Shortest witness ({}, first difference at {offset_str}):", w.shape_label));
        observations.push(format!("  {fmt_label} ({MARK_A}): {}", w.sink_a));
        observations.push(format!("  {fmt_label} ({MARK_B}): {}", w.sink_b));
        observations.push(format!("  JSON.stringify (both): {}", w.json_a));
    }
    if pair.has_json_sibling {
        observations.push(
            "Same consumer also formats with JSON.stringify, which ignores Symbol keys while the inspect path prints them.".to_string(),
        );
    }
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let alternatives = build_alternatives(cache, pair, proof);
    let interactive = build_interactive(pair, proof);

    StudyCase {
        study: "redaction".to_string(),
        id,
        title: format!("{} → {} ({fmt_label})", pair.redactor_name, pair.consumer_name),
        headline,
        status,
        scope: format!(
            "3 outer prototypes × 2 key cases × 2 copy-sibling states × 2 shared-alias states × 2 target depths = 48 enumerable-symbol shapes + 240 controls (max {MAX_NODES} nodes, {MAX_EDGES} edges, depth {MAX_DEPTH}, {MAX_POLICY_STATES} policy states)"
        ),
        assumptions: vec![
            "Two-marker non-interference uses synthetic inert markers (MARK_A_0001 / MARK_B_0002) and public sibling PUBLIC_OK; no repository secret literals are copied.".to_string(),
            "Node.js util.inspect / console.log enumerates own enumerable string and Symbol keys by default; JSON.stringify enumerates own enumerable string keys only.".to_string(),
            "No automatic rewrite is emitted because adding Object.getOwnPropertySymbols can invoke getters on symbol-keyed properties.".to_string(),
        ],
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "Exhaustive over all 48 enumerable-symbol shapes and 240 controls (288 two-marker replays; {}/{} exposed)",
            proof.enum_sym_exposed, proof.enum_sym_total,
        ),
        unknown_reason: None,
    }
}

fn build_unknown_case(
    id: String,
    pair: &RedactionPairIr,
    blocker: &OpaqueBlocker,
    mut sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    sites.push(blocker.site.clone());
    let fmt_label = pair.primary_sink.kind.label();
    StudyCase {
        study: "redaction".to_string(),
        id,
        title: format!("{} → {} ({fmt_label})", pair.redactor_name, pair.consumer_name),
        headline: format!("Traversal equivalence cannot be proved statically: {}", blocker.detail),
        status: StudyStatus::Unknown,
        scope: "Dual-traversal non-interference over enumerable data properties and known util.inspect / JSON.stringify contracts"
            .to_string(),
        assumptions: vec![
            "Custom Symbol.for('nodejs.util.inspect.custom') hooks, Proxy traps, and dynamically computed inspect depths bypass default property enumeration.".to_string(),
        ],
        source_digests,
        sites,
        summary_metrics: vec![
            ("Verdict".to_string(), "Unknown (opaque traversal)".to_string()),
            ("Formatter".to_string(), fmt_label.to_string()),
        ],
        input: format!("Blocked at {}:{}:{}", blocker.site.path, blocker.site.line, blocker.site.column),
        observations: vec![
            format!("Redactor traversal: {} (clone strategy: {}).", pair.model.traversal_op, pair.model.clone_op),
            format!("Blocking construct: {}.", blocker.detail),
        ],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked before matrix proof due to opaque inspection or Proxy semantics".to_string(),
        unknown_reason: Some(blocker.detail.clone()),
    }
}

fn build_alternatives(cache: &mut Cache, pair: &RedactionPairIr, proof: &RedactionProof) -> Vec<StudyAlternative> {
    let fmt_label = pair.primary_sink.kind.label();
    let mut alts = vec![StudyAlternative {
        id: "current".to_string(),
        label: format!("Current ({})", pair.model.traversal_op),
        summary: if proof.has_leak() {
            format!("Exposes {}/{} enumerable-symbol shapes under {fmt_label}.", proof.enum_sym_exposed, proof.enum_sym_total)
        } else {
            format!("0/{} enumerable-symbol shapes exposed under {fmt_label}.", proof.enum_sym_total)
        },
        outcome: vec![
            format!("{fmt_label} (enumerable Symbol): {}/{} exposed", proof.enum_sym_exposed, proof.enum_sym_total),
            format!("Ordinary string controls: {}/{} clean", proof.ordinary_clean, proof.ordinary_total),
            format!("JSON.stringify controls: {}/{} clean", proof.json_clean, proof.json_total),
        ],
        code: Some(pair.traversal_site.excerpt.clone()),
        highlight: proof
            .shortest_witness
            .as_ref()
            .map(|w| format!("Differs at byte {}: {} vs {}", w.diff_offset.unwrap_or(0), w.sink_a, w.sink_b)),
        breaks: proof.has_leak(),
    }];

    if proof.enum_sym_exposed > 0 {
        let repaired_model = RedactorModel { walks_enum_symbols: true, filters_enum_symbols: true, ..pair.model.clone() };
        let repaired = cached(cache, &repaired_model, &pair.primary_sink);
        alts.push(StudyAlternative {
            id: "walk-enum-symbols".to_string(),
            label: "Traverse enumerable Symbol keys".to_string(),
            summary: format!(
                "Visit enumerable own Symbol property values (without matching symbol keys as string names): {}/{} exposed under {fmt_label}.",
                repaired.enum_sym_exposed, repaired.enum_sym_total,
            ),
            outcome: vec![
                format!("{fmt_label} (enumerable Symbol): {}/{} exposed", repaired.enum_sym_exposed, repaired.enum_sym_total),
                format!("Public sibling preserved: {}/{}", repaired.enum_sym_public_visible, repaired.enum_sym_total),
                format!("Clean controls: {}/{}", repaired.total_clean_controls(), repaired.total_controls()),
            ],
            code: Some(ENUM_SYMBOL_FIX_SNIPPET.to_string()),
            highlight: Some("Advisory alternative: verify symbol property getters before reading values.".to_string()),
            breaks: repaired.has_leak(),
        });
    }

    alts.push(StudyAlternative {
        id: "json-control".to_string(),
        label: "JSON.stringify projection (control)".to_string(),
        summary: format!(
            "JSON.stringify ignores Symbol keys entirely ({}/{} clean), which is why JSON-only tests miss util.inspect leaks.",
            proof.json_clean, proof.json_total,
        ),
        outcome: vec![
            format!("JSON.stringify (ordinary): {}", proof.rep_ordinary.json_a),
            format!("JSON.stringify (enumerable Symbol): {}", proof.rep_enum_sym.json_a),
        ],
        code: None,
        highlight: None,
        breaks: false,
    });

    alts
}

fn build_interactive(pair: &RedactionPairIr, proof: &RedactionProof) -> Value {
    let fmt_label = pair.primary_sink.kind.label();
    let make_row = |id: &str, label: &str, obs: &PairObservation, summary: String| {
        json!({
            "id": id,
            "label": label,
            "inspect_a": obs.sink_a,
            "inspect_b": obs.sink_b,
            "json_a": obs.json_a,
            "json_b": obs.json_b,
            "inspect_exposed": obs.exposed,
            "json_exposed": !obs.json_clean,
            "diff_offset": obs.diff_offset,
            "summary": summary,
        })
    };

    let ord_summary = format!(
        "Ordinary string key: {}/{} clean under {fmt_label}, {}/{} clean under JSON.stringify.",
        proof.ordinary_clean, proof.ordinary_total, proof.ordinary_total, proof.ordinary_total,
    );
    let enum_summary = if proof.enum_sym_exposed > 0 {
        format!(
            "Enumerable Symbol key: {}/{} shapes expose {MARK_A} vs {MARK_B} under {fmt_label}, while JSON.stringify omits Symbol keys (0/{}).",
            proof.enum_sym_exposed, proof.enum_sym_total, proof.enum_sym_total,
        )
    } else if !pair.primary_sink.kind.prints_enum_symbols() {
        format!(
            "Enumerable Symbol key: {fmt_label} omits Symbol keys (0/{} exposed in this sink); util.inspect comparison shown for reference.",
            proof.enum_sym_total,
        )
    } else {
        format!(
            "Enumerable Symbol key: 0/{} exposed under {fmt_label} ({} + {}).",
            proof.enum_sym_total, pair.model.traversal_op, pair.model.clone_op,
        )
    };
    let non_enum_summary = format!(
        "Non-enumerable Symbol key: {}/{} clean under default {fmt_label} and JSON.stringify.",
        proof.non_enum_sym_clean, proof.non_enum_sym_total,
    );

    json!({
        "kind": "redaction",
        "redactor_name": pair.redactor_name,
        "formatter_name": fmt_label,
        "sink_prints_symbols": pair.primary_sink.kind.prints_enum_symbols(),
        "default_path": "enum_symbol",
        "paths": [
            make_row("ordinary", "Ordinary string key", &proof.rep_ordinary, ord_summary),
            make_row("enum_symbol", "Enumerable Symbol key", &proof.rep_enum_sym, enum_summary),
            make_row("non_enum_symbol", "Non-enumerable Symbol key", &proof.rep_non_enum_sym, non_enum_summary),
        ],
    })
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&RedactionPairIr, Option<RedactionProof>)>,
    head_proof: &RedactionProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, Some(base_proof))) = base_match else {
        return Some(if head_proof.has_leak() {
            format!("new leak in head: {}/{} enumerable-symbol shapes exposed", head_proof.enum_sym_exposed, head_proof.enum_sym_total)
        } else {
            "new clean redaction pair in head (0/48 exposed)".to_string()
        });
    };
    let b = base_proof.enum_sym_exposed;
    let h = head_proof.enum_sym_exposed;
    if b == 0 && h > 0 {
        Some(format!("regression: exposed enumerable-symbol shapes increased from 0/48 to {h}/48"))
    } else if b > 0 && h == 0 {
        Some(format!("resolved: exposed enumerable-symbol shapes dropped from {b}/48 to 0/48"))
    } else if b != h {
        Some(format!("changed: exposed enumerable-symbol shapes moved from {b}/48 to {h}/48"))
    } else {
        Some(format!("unchanged: {h}/48 enumerable-symbol shapes exposed in both base and head"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nest_broken_model() -> RedactorModel {
        RedactorModel {
            walks_string_keys: true,
            walks_enum_symbols: false,
            filters_enum_symbols: false,
            strips_symbols: false,
            copy_strategy: CopyStrategy::PreservesSymbols {
                identity_when_unchanged: true,
                plain_preserves_enum_symbols: true,
                non_plain_preserves_enum_symbols: true,
                non_plain_preserves_non_enum_symbols: true,
            },
            omits_matched: false,
            case_insensitive: true,
            supports_dotted_paths: true,
            visited_cache: VisitedCacheKind::ContextKeyed,
            traversal_op: "Object.keys (string keys only)".to_string(),
            clone_op: "{ ...obj } + Object.getOwnPropertyDescriptors + identity return when unchanged".to_string(),
        }
    }

    #[test]
    fn proves_exact_48_leaks_and_240_controls_on_string_only_redactor() {
        let proof = prove_pair(&nest_broken_model(), FormatterKind::UtilInspect, false, Some(2));
        assert_eq!(proof.enum_sym_total, 48);
        assert_eq!(proof.enum_sym_exposed, 48);
        assert_eq!(proof.enum_sym_public_visible, 48);
        assert_eq!(proof.ordinary_total, 48);
        assert_eq!(proof.ordinary_clean, 48);
        assert_eq!(proof.ordinary_public_visible, 48);
        assert_eq!(proof.non_enum_sym_total, 48);
        assert_eq!(proof.non_enum_sym_clean, 48);
        assert_eq!(proof.json_total, 144);
        assert_eq!(proof.json_clean, 144);
        assert_eq!(proof.total_clean_controls(), 240);
        assert!(proof.has_leak());
    }

    #[test]
    fn proves_zero_leaks_when_enumerable_symbols_are_traversed() {
        let mut fixed = nest_broken_model();
        fixed.walks_enum_symbols = true;
        fixed.filters_enum_symbols = true;
        let proof = prove_pair(&fixed, FormatterKind::UtilInspect, false, Some(2));
        assert_eq!(proof.enum_sym_exposed, 0);
        assert_eq!(proof.enum_sym_public_visible, 48);
        assert_eq!(proof.total_clean_controls(), 240);
        assert!(!proof.has_leak());
    }

    #[test]
    fn proves_zero_leaks_for_fresh_string_only_clone_and_json_only_sink() {
        let fresh =
            RedactorModel { copy_strategy: CopyStrategy::FreshStringOnly { identity_when_unchanged: false }, ..nest_broken_model() };
        let p_fresh = prove_pair(&fresh, FormatterKind::UtilInspect, false, Some(2));
        assert_eq!(p_fresh.enum_sym_exposed, 0);
        assert!(!p_fresh.has_leak());

        let p_json = prove_pair(&nest_broken_model(), FormatterKind::JsonStringify, false, None);
        assert_eq!(p_json.enum_sym_exposed, 0);
        assert_eq!(p_json.total_clean_controls(), 240);
        assert!(!p_json.has_leak());
    }

    #[test]
    fn detects_identity_only_visited_cache_shared_alias_leak() {
        let mut id_cache = nest_broken_model();
        id_cache.walks_enum_symbols = true;
        id_cache.filters_enum_symbols = true;
        id_cache.visited_cache = VisitedCacheKind::IdentityOnly;
        let proof = prove_pair(&id_cache, FormatterKind::UtilInspect, false, Some(2));
        assert_eq!(proof.enum_sym_exposed, 0);
        assert!(proof.shared_alias_path_leak);
        assert!(proof.has_leak());
    }
}
