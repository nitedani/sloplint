//! Pure-Rust Finite State-Machine Prototype-Isolation Prover (`reentrant-reviver-path-pollution`).
//!
//! Operates 100% on the parser-free `ReviverPollutionProgramIr` produced by
//! `src/front/study_reviver_pollution.rs`. Verifies whether a deferred JSON/wire-protocol reviver
//! paired with a deferred resolution loop and a multi-segment property-path setter preserves the
//! own-property and prototype-isolation invariant:
//! - Distinct built-in prototype and constructor nodes: `Object.prototype`, `String.prototype`,
//!   `Array.prototype`, `Object`, `String`, `Array`.
//! - Faithful ECMA-262 `JSON.parse` own-property creation (`CreateDataProperty`) vs inherited
//!   prototype-chain lookup (`__proto__`, `constructor` -> `prototype`).
//! - Proves that non-nested top-level `JSON.parse` alone preserves all built-in prototypes across
//!   all 775 finite path sequences of lengths `2..=4` over `{"0", "__proto__", "constructor",
//!   "prototype", "p"}`, whereas `SharedQueue` reentrancy without placeholder-identity checking or
//!   complete own-property / prototype-key guards reaches a state mutating `Object.prototype`,
//!   `String.prototype`, or `Array.prototype` (including catching incomplete `__proto__`-only
//!   guards bypassed via `constructor.prototype`).
//! - Emits `StudyStatus::Witness` ONLY on proved invariant violations,
//!   `StudyStatus::ExhaustiveWithinScope` (`0` CLI findings) on hardened implementations, and
//!   `StudyStatus::Unknown` (`0` CLI findings) on soundness blockers.

use crate::front::study_reviver_pollution::{self, PathSetterModel, ReentrancyMode, ReviverPollutionIr, ReviverPollutionSite};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MIN_SUBPATH_LEN: usize = 2;
pub const MAX_SUBPATH_LEN: usize = 4;
pub const TOKENS: [&str; 5] = ["0", "__proto__", "constructor", "prototype", "p"];
pub const SUBPATHS_PER_ROOT: usize = 25 + 125 + 625; // 775
pub const TOTAL_REENTRANT_CASES: usize = SUBPATHS_PER_ROOT * 2; // 1,550
const MAX_CASES: usize = 64;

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

#[derive(Debug, Clone, PartialEq, Eq)]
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

    // 1. Verify top-level non-reentrant `JSON.parse` preserves all built-in prototypes.
    let mut non_reentrant_failures = 0usize;
    for sub in &all_subpaths {
        if simulate_non_reentrant_json_parse(model, sub).is_some() {
            non_reentrant_failures += 1;
        }
    }

    // 2. Verify reentrant nested `parser(...)` across both outer root shapes.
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

/// Simulates a non-reentrant top-level `JSON.parse`: every segment in `sub_path` is created as an
/// own enumerable property (`CreateDataProperty`) on a freshly allocated plain object, with the
/// deferred placeholder stored at the leaf.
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

/// Simulates a reentrant nested `parser(...)` call on outer root `{ <root>: [{}] }` or `{ <root>: ["s"] }`
/// (or direct `{ "0": {} }` / `{ "0": "s" }` when `slice_offset == 0`).
fn simulate_reentrant_case(model: &ReviverModel, root_kind: OuterRootKind, sub_path: &[String]) -> Option<ProtoTarget> {
    // Isolated nested parsing never pushes spoofed nested paths into the outer deferred queue.
    if model.reentrancy_mode == ReentrancyMode::Isolated {
        return None;
    }

    // Build outer target root (the nested entry placeholder lives in the discarded nested parse
    // tree, NOT inside this outer target tree).
    let mut heap = MiniHeap::new();
    let target_root = heap.alloc(if model.slice_offset == 1 { HeapKind::Array } else { HeapKind::Object });
    let leaf_val = match root_kind {
        OuterRootKind::ObjectRoot => Value::Node(heap.alloc(HeapKind::Object)),
        OuterRootKind::StringRoot => Value::Node(heap.alloc(HeapKind::StringPrimitive)),
    };
    heap.define_own(target_root, "0", leaf_val);

    // Placeholder identity check walks own properties along `sub_path` and checks `=== entry`.
    // Because the spoofed entry was placed in the nested parsed object, it is never present in
    // `target_root`, so the check always rejects it.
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

    // Assigning to `Object.prototype` / `String.prototype` / `Array.prototype` directly on a
    // constructor (`Object["prototype"] = v`) fails silently/throws because `prototype` is
    // non-writable on built-in constructors; writing any property ON a built-in prototype node
    // mutates global prototype state!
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

fn build_case(ir: &ReviverPollutionIr, base_ir: Option<&ReviverPollutionIr>, id: String) -> StudyCase {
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
    let base_proof = base_ir.and_then(|bi| prove_ir(bi).ok());

    match prove_ir(ir) {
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
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_reviver_pollution::extract_program(program);
    let base_map: BTreeMap<(String, String), ReviverPollutionIr> = before
        .map(study_reviver_pollution::extract_program)
        .map(|ir| ir.pairs.into_iter().map(|p| ((p.path.clone(), p.name.clone()), p)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for pair in head_ir.pairs.iter().take(MAX_CASES) {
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
        cases.push(build_case(pair, base_pair, id));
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
        // Fix A: isolated nested parsing.
        let mut fix_a = vulnerable_model();
        fix_a.reentrancy_mode = ReentrancyMode::Isolated;
        assert_eq!(prove_model(&fix_a).unwrap().failing_cases, 0);

        // Fix B: placeholder identity verification.
        let mut fix_b = vulnerable_model();
        fix_b.checks_placeholder_identity = true;
        assert_eq!(prove_model(&fix_b).unwrap().failing_cases, 0);

        // Fix C: hardened setter (`Object.hasOwn` + full prototype-key guards + non-null object).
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
