//! Hidden Backing-Buffer Retention Prover (`--study buffers`).
//!
//! Models each live view edge `(store_id, capacity, offset, length, retaining_queues)` across
//! the canonical `128 x 65,536 B` multiplexed-chunk delivery scenario, computes exact reachable
//! backing bytes `sum(capacity of distinct reachable stores)` in `O(V + E)`, enumerates all
//! `2^k` ownership schedules (`k <= 12`) to identify Pareto-dominated partial copies, and
//! contrasts `--diff base..head` retention changes.

use super::heap_flow::{self, Call, Kind, Origin, Trace, Value as Slot};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, CalleeRef, Op, Program};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BufferType {
    NodeBuffer,
    TypedArray,
    ArrayBuffer,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ViewOp {
    Subarray,
    NodeBufferSlice,
    TypedArrayOverArrayBuffer,
    BufferFromArrayBuffer,
}

impl ViewOp {
    pub fn label(self) -> &'static str {
        match self {
            Self::Subarray => "TypedArray.subarray() zero-copy view",
            Self::NodeBufferSlice => "Buffer.prototype.slice() zero-copy view",
            Self::TypedArrayOverArrayBuffer => "new TypedArray(buf.buffer, ...) zero-copy view",
            Self::BufferFromArrayBuffer => "Buffer.from(buf.buffer, ...) zero-copy view",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CopyOp {
    TypedArrayCopyCtor,
    TypedArraySlice,
    BufferFromCopy,
    AllocAndCopy,
    StructuredClone,
    HelperCopy,
}

impl CopyOp {
    pub fn label(self) -> &'static str {
        match self {
            Self::TypedArrayCopyCtor => "new Uint8Array(view) owned copy",
            Self::TypedArraySlice => "Uint8Array.prototype.slice() owned copy",
            Self::BufferFromCopy => "Buffer.from(view) owned copy",
            Self::AllocAndCopy => "fresh buffer allocation + copy",
            Self::StructuredClone => "structuredClone(view) owned copy",
            Self::HelperCopy => "ownership helper copy",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EnqueueOwnership {
    ZeroCopyView(ViewOp),
    OwnedCopy(CopyOp),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum QueueTopology {
    /// Sibling queues (keyed Map / indexed array of queues or >=2 queues) share the same chunk store.
    MultiQueueDemux,
    /// Single persistent queue retaining slices from incoming chunks.
    SingleQueue,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferRetentionIr {
    pub id_key: String,
    pub path: String,
    pub function_name: String,
    pub queue_name: String,
    pub ownership: EnqueueOwnership,
    pub topology: QueueTopology,
    pub buffer_type: BufferType,
    pub view_site: Option<StudySite>,
    pub copy_site: Option<StudySite>,
    pub enqueue_site: StudySite,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Clone, Copy)]
struct Bytes {
    kind: BufferType,
    view: Option<(Origin, ViewOp)>,
    copy: Option<(Origin, CopyOp)>,
}

impl Bytes {
    fn plain(kind: BufferType) -> Self {
        Self { kind, view: None, copy: None }
    }
    fn view(kind: BufferType, at: Origin, op: ViewOp) -> Self {
        Self { kind, view: Some((at, op)), copy: None }
    }
    fn copied(mut self, kind: BufferType, at: Origin, op: CopyOp) -> Self {
        self.kind = kind;
        self.copy = Some((at, op));
        self
    }
    fn borrowed(&self) -> bool {
        self.view.is_some() && self.copy.is_none()
    }
}

fn binary_type(name: &str) -> Option<BufferType> {
    match name.split('<').next()? {
        "Buffer" => Some(BufferType::NodeBuffer),
        "ArrayBuffer" | "SharedArrayBuffer" => Some(BufferType::ArrayBuffer),
        k if heap_flow::typed_array(k) || matches!(k, "DataView" | "ArrayBufferView") => Some(BufferType::TypedArray),
        _ => None,
    }
}

fn whole_view(tr: &Trace, guard: Slot, view: Slot) -> bool {
    let (mut offset, mut length) = (false, false);
    for term in tr.terms(guard) {
        let Kind::Binary(BinOp::StrictEq | BinOp::Eq, a, b) = tr.values[term] else { continue };
        for (x, y) in [(a, b), (b, a)] {
            offset |= tr.field(x, view) == Some("byteOffset") && tr.integer(y) == Some(0);
            length |= tr.field(x, view) == Some("byteLength")
                && matches!(tr.values[y], Kind::Field(buf, "byteLength") if tr.field(buf, view) == Some("buffer"));
        }
    }
    offset && length
}

fn bytes_call(tr: &Trace, c: &Call, values: &[Option<Bytes>]) -> Option<Bytes> {
    use BufferType::*;
    let input = |v: Slot| values[v];
    let first = c.args.first().copied();
    if let ResolvedTarget::Global { name, constructor } = c.target {
        if name == "structuredClone" {
            let from = input(first?)?;
            return Some(from.copied(from.kind, c.at, CopyOp::StructuredClone));
        }
        let kind = binary_type(name)?;
        if !constructor || kind == ArrayBuffer {
            return Some(Bytes::plain(kind));
        }
        return Some(match first.and_then(input) {
            Some(data) if data.kind == ArrayBuffer => Bytes::view(kind, c.at, ViewOp::TypedArrayOverArrayBuffer),
            Some(data) => data.copied(kind, c.at, CopyOp::TypedArrayCopyCtor),
            None => Bytes::plain(kind),
        });
    }
    if !matches!(c.target, ResolvedTarget::Method { .. }) {
        return None;
    }
    if matches!(tr.values[c.receiver], Kind::Global("Buffer")) {
        return match c.name {
            "from" => Some(match input(first?) {
                Some(data) if data.kind == ArrayBuffer => Bytes::view(NodeBuffer, c.at, ViewOp::BufferFromArrayBuffer),
                Some(data) => data.copied(NodeBuffer, c.at, CopyOp::BufferFromCopy),
                None => Bytes::plain(NodeBuffer),
            }),
            "alloc" | "allocUnsafe" | "allocUnsafeSlow" => Some(Bytes::plain(NodeBuffer)),
            _ => None,
        };
    }
    match c.name {
        "subarray" => {
            let source = input(c.receiver);
            if source.is_none()
                && let Kind::Input(i) = tr.values[c.receiver]
                && tr.p.function(tr.origins[c.receiver].id).params.get(i as usize)?.type_text.is_some()
            {
                return None;
            }
            let kind = source.map_or(TypedArray, |data| data.kind);
            Some(Bytes::view(kind, c.at, ViewOp::Subarray))
        }
        "slice" => {
            let source = input(c.receiver)?;
            Some(if source.kind == NodeBuffer {
                Bytes::view(NodeBuffer, c.at, ViewOp::NodeBufferSlice)
            } else {
                source.copied(source.kind, c.at, CopyOp::TypedArraySlice)
            })
        }
        _ => None,
    }
}

fn ownership(tr: &Trace) -> Vec<Option<Bytes>> {
    let mut values = vec![None; tr.values.len()];
    for (v, k) in tr.values.iter().enumerate() {
        values[v] = match *k {
            Kind::Input(i) => {
                tr.p.function(tr.origins[v].id)
                    .params
                    .get(i as usize)
                    .and_then(|param| param.type_text.as_deref())
                    .and_then(binary_type)
                    .map(Bytes::plain)
            }
            Kind::Field(_, "buffer") => Some(Bytes::plain(BufferType::ArrayBuffer)),
            Kind::Call(i) => {
                let c = &tr.calls[i];
                if let [arg, ..] = c.args.as_slice()
                    && matches!(c.name, "copy" | "set")
                {
                    let (from, to) = if c.name == "copy" { (c.receiver, *arg) } else { (*arg, c.receiver) };
                    if let (Some(data), Some(dest)) = (values[from], values[to])
                        && data.borrowed()
                        && dest.view.is_none()
                    {
                        values[to] = Some(data.copied(dest.kind, c.at, CopyOp::AllocAndCopy));
                    }
                }
                bytes_call(tr, c, &values)
            }
            Kind::Choice(g, a, b) => {
                let first_guard = tr.first_guards.get(&v).copied().unwrap_or_default();
                let mut options = [(a, first_guard), (b, g)]
                    .into_iter()
                    .filter_map(|(slot, guard)| Some((slot, guard, values[slot]?)))
                    .collect::<Vec<_>>();
                options.sort_by_key(|(_, _, data)| !data.borrowed());
                match options.as_slice() {
                    [(view, guard, raw), (_, _, copy)] if raw.borrowed() && copy.copy.is_some() && whole_view(tr, *guard, *view) => {
                        Some(raw.copied(copy.kind, tr.origins[v], CopyOp::HelperCopy))
                    }
                    _ => options.first().map(|(_, _, data)| *data),
                }
            }
            _ => None,
        }
    }
    values
}

fn persistent(tr: &Trace, v: Slot) -> Option<(String, QueueTopology)> {
    use QueueTopology::*;
    match tr.values[v] {
        Kind::Field(base, key) => {
            let (path, topology) = persistent(tr, base)?;
            Some((format!("{path}.{key}"), topology))
        }
        Kind::Index(base, _) => Some((format!("{}[*]", persistent(tr, base)?.0), MultiQueueDemux)),
        Kind::Call(i) if tr.calls[i].name == "get" => {
            Some((format!("{}.get(*)", persistent(tr, tr.calls[i].receiver)?.0), MultiQueueDemux))
        }
        Kind::Choice(_, a, b) => persistent(tr, a).or_else(|| persistent(tr, b)),
        Kind::This | Kind::Outer(_) => Some((tr.path(v)?.join("."), SingleQueue)),
        Kind::Input(i) => {
            // Internal helpers get their queue lifetime from the actual argument at each call.
            let function = tr.p.function(tr.origins[v].id);
            if function.exported_as.is_empty() && function.class.is_none() {
                return None;
            }
            let ty = function.params.get(i as usize)?.type_text.as_deref()?;
            (ty.ends_with("[]") || ty.starts_with("Array<") || ty.starts_with("Map<")).then_some((tr.path(v)?.join("."), SingleQueue))
        }
        _ => None,
    }
}

fn retained(tr: &Trace, values: &[Option<Bytes>], v: Slot) -> Option<Bytes> {
    let mut pending = vec![v];
    let mut seen = BTreeSet::new();
    let mut copied = None;
    while let Some(v) = pending.pop() {
        if !seen.insert(v) {
            continue;
        }
        if let Some(data) = values[v] {
            if data.borrowed() {
                return Some(data);
            }
            if data.copy.is_some() {
                copied = Some(data)
            }
        } else if matches!(tr.values[v], Kind::Object(_)) {
            pending.extend(
                tr.writes.iter().filter_map(|w| {
                    matches!(tr.values[w.cell], Kind::Field(base, _) | Kind::Index(base, _) if base == v).then_some(w.value)
                }),
            );
        }
    }
    copied
}

fn extract_program(p: &Program) -> Vec<BufferRetentionIr> {
    let candidates = heap_flow::callers(p, |id, b| {
        let atoms = &p.files[p.calls.functions[id].0].atoms;
        b.ops.iter().any(|op| {
            let Op::Call { callee, .. } = op else { return false };
            let key = match *callee {
                CalleeRef::Site(i) => p.function(id).calls[i as usize].name.as_str(),
                CalleeRef::Global(a) | CalleeRef::Member { key: a } => &atoms[a as usize],
                _ => return false,
            };
            matches!(key, "subarray" | "slice" | "from" | "DataView") || heap_flow::typed_array(key)
        })
    });
    let mut results = BTreeMap::new();
    for id in candidates {
        let tr = Trace::new(p, id);
        if tr.incomplete {
            continue;
        }
        let values = ownership(&tr);
        let mut record = |at: Origin, queue: Slot, payload: Slot, keyed: bool| {
            let data = retained(&tr, &values, payload)?;
            let (queue_name, mut topology) = persistent(&tr, queue)?;
            if keyed {
                topology = QueueTopology::MultiQueueDemux
            }
            let ownership = if let Some((_, copy)) = data.copy {
                EnqueueOwnership::OwnedCopy(copy)
            } else {
                EnqueueOwnership::ZeroCopyView(data.view?.1)
            };
            let enqueue_site = at.site(p, &format!("enqueue into `{queue_name}`"));
            let view_site = data.view.map(|(at, op)| at.site(p, op.label()));
            let copy_site = data.copy.map(|(at, op)| at.site(p, op.label()));
            let sites: Vec<_> = std::iter::once(&enqueue_site).chain(&view_site).chain(&copy_site).cloned().collect();
            let function_name = heap_flow::name(p, at.id).to_owned();
            let path = enqueue_site.path.clone();
            let key = (path.clone(), at.span.start);
            let ir = BufferRetentionIr {
                id_key: format!("{path}::{function_name}::{queue_name}"),
                path,
                function_name,
                queue_name,
                ownership,
                topology,
                buffer_type: data.kind,
                view_site,
                copy_site,
                enqueue_site,
                source_digests: heap_flow::digests(p, &sites),
            };
            if data.borrowed() {
                results.insert(key, ir);
            } else {
                results.entry(key).or_insert(ir);
            }
            Some(())
        };
        for c in &tr.calls {
            if !matches!(c.target, ResolvedTarget::Method { .. }) {
                continue;
            }
            match (c.name, c.args.as_slice()) {
                ("set", [_, payload]) if values[c.receiver].is_none() => {
                    record(c.at, c.receiver, *payload, true);
                }
                ("push" | "unshift" | "append" | "add" | "enqueue", args) => {
                    for &arg in args {
                        record(c.at, c.receiver, arg, false);
                    }
                }
                _ => {}
            }
        }
        for w in &tr.writes {
            if let Kind::Index(queue, _) = tr.values[w.cell] {
                record(w.at, queue, w.value, true);
            }
        }
    }
    results.into_values().collect()
}

pub const CANONICAL_CHUNKS: u32 = 128;
pub const CANONICAL_CHUNK_CAPACITY: u64 = 65_536;
pub const FRAME_HEADER_BYTES: u32 = 5;
pub const SMALL_PAYLOAD_BYTES: u32 = 1;
pub const LARGE_PAYLOAD_DEMUX: u32 = 65_519;
pub const LARGE_PAYLOAD_SINGLE: u32 = 65_525;
pub const MAX_PARETO_QUEUES: usize = 12;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StoreId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreOrigin {
    Chunk { chunk_index: u32 },
    OwnedCopy { queue_id: u8, chunk_index: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackingStore {
    pub id: StoreId,
    pub capacity: u64,
    pub origin: StoreOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViewEdge {
    pub store_id: StoreId,
    pub capacity: u64,
    pub offset: u32,
    pub length: u32,
    pub retaining_queues: Vec<u8>,
    pub owned: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackingStoreGraph {
    pub stores: Vec<BackingStore>,
    pub views: Vec<ViewEdge>,
    pub num_queues: u8,
    pub copied_at_enqueue: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reachability {
    pub payload_bytes: u64,
    pub distinct_backing_stores: usize,
    pub original_chunks_pinned: usize,
    pub reachable_backing_bytes: u64,
    pub copied_bytes: u64,
    pub amplification_x: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduleEval {
    pub copy_mask: u16,
    pub id: String,
    pub label: String,
    pub reachability: Reachability,
    pub delta_vs_zero_copy: i64,
    pub pareto_dominated: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetentionProof {
    pub topology: QueueTopology,
    pub num_queues: u8,
    pub zero_copy: ScheduleEval,
    pub copy_one_only: Option<ScheduleEval>,
    pub copy_all: ScheduleEval,
    pub all_schedules: Vec<ScheduleEval>,
    pub cancel_zero_copy_bytes: u64,
    pub cancel_early_copy_bytes: u64,
    pub drain_owned_copy_bytes: u64,
    pub separate_frames_bytes: u64,
}

#[derive(Debug, Clone, Serialize)]
struct BufferScheduleView {
    id: String,
    label: String,
    description: String,
    payload_bytes: u64,
    reachable_bytes: u64,
    backing_stores: usize,
    original_chunks_pinned: usize,
    copied_bytes: u64,
    delta_bytes: i64,
    dominated: bool,
    breaks: bool,
    note: String,
}

#[derive(Debug, Clone, Serialize)]
struct BuffersInteractive {
    kind: &'static str,
    topology: &'static str,
    chunks: u32,
    chunk_capacity_bytes: u64,
    payload_bytes: u64,
    currently_owned: bool,
    separate_frames_bytes: u64,
    schedules: Vec<BufferScheduleView>,
    repair_code: String,
}

impl BackingStoreGraph {
    /// Builds the exact backing-store root graph for `CANONICAL_CHUNKS` multiplexed chunks under
    /// ownership bitmask `copy_mask` (bit `q` = queue `q` copies its slice at enqueue).
    /// When `cancelled` is true, all queues have been cleared before any consumer reads them.
    pub fn build_canonical(topology: QueueTopology, copy_mask: u16, cancelled: bool) -> Self {
        let num_queues: u8 = match topology {
            QueueTopology::MultiQueueDemux => 2,
            QueueTopology::SingleQueue => 1,
        };
        assert!(usize::from(num_queues) <= MAX_PARETO_QUEUES);

        let mut stores = Vec::with_capacity(CANONICAL_CHUNKS as usize * (1 + usize::from(num_queues)));
        let mut views = Vec::with_capacity(if cancelled { 0 } else { CANONICAL_CHUNKS as usize * usize::from(num_queues) });
        let mut copied_at_enqueue = 0u64;

        for c in 0..CANONICAL_CHUNKS {
            let chunk_store_id = StoreId(stores.len() as u32);
            stores.push(BackingStore {
                id: chunk_store_id,
                capacity: CANONICAL_CHUNK_CAPACITY,
                origin: StoreOrigin::Chunk { chunk_index: c },
            });

            // Queue 0 receives frame 0 (5-byte header + 1 B payload at offset 5).
            // Queue 1 (for MultiQueueDemux) receives frame 1 (5-byte header + 1 B payload at offset 11).
            // The final large frame (65,519 B or 65,525 B) has an active waiter and is drained immediately.
            for q in 0..num_queues {
                let offset = FRAME_HEADER_BYTES + u32::from(q) * (FRAME_HEADER_BYTES + SMALL_PAYLOAD_BYTES);
                let copies_this_queue = (copy_mask & (1u16 << q)) != 0;

                if copies_this_queue {
                    copied_at_enqueue += u64::from(SMALL_PAYLOAD_BYTES);
                    let owned_store_id = StoreId(stores.len() as u32);
                    stores.push(BackingStore {
                        id: owned_store_id,
                        capacity: u64::from(SMALL_PAYLOAD_BYTES),
                        origin: StoreOrigin::OwnedCopy { queue_id: q, chunk_index: c },
                    });
                    if !cancelled {
                        views.push(ViewEdge {
                            store_id: owned_store_id,
                            capacity: u64::from(SMALL_PAYLOAD_BYTES),
                            offset: 0,
                            length: SMALL_PAYLOAD_BYTES,
                            retaining_queues: vec![q],
                            owned: true,
                        });
                    }
                } else if !cancelled {
                    views.push(ViewEdge {
                        store_id: chunk_store_id,
                        capacity: CANONICAL_CHUNK_CAPACITY,
                        offset,
                        length: SMALL_PAYLOAD_BYTES,
                        retaining_queues: vec![q],
                        owned: false,
                    });
                }
            }
        }

        Self { stores, views, num_queues, copied_at_enqueue }
    }

    /// Builds the separate-frames control where every queued frame arrives in its own exact
    /// `header + payload` buffer (`6 B`) instead of sharing a `65,536 B` multiplexed chunk.
    pub fn build_separate_frames_control(topology: QueueTopology) -> Self {
        let num_queues: u8 = match topology {
            QueueTopology::MultiQueueDemux => 2,
            QueueTopology::SingleQueue => 1,
        };
        let frame_cap = u64::from(FRAME_HEADER_BYTES + SMALL_PAYLOAD_BYTES);
        let mut stores = Vec::with_capacity(CANONICAL_CHUNKS as usize * usize::from(num_queues));
        let mut views = Vec::with_capacity(CANONICAL_CHUNKS as usize * usize::from(num_queues));

        for c in 0..CANONICAL_CHUNKS {
            for q in 0..num_queues {
                let id = StoreId(stores.len() as u32);
                stores.push(BackingStore { id, capacity: frame_cap, origin: StoreOrigin::Chunk { chunk_index: c } });
                views.push(ViewEdge {
                    store_id: id,
                    capacity: frame_cap,
                    offset: FRAME_HEADER_BYTES,
                    length: SMALL_PAYLOAD_BYTES,
                    retaining_queues: vec![q],
                    owned: false,
                });
            }
        }

        Self { stores, views, num_queues, copied_at_enqueue: 0 }
    }

    /// Computes exact reachable backing bytes `sum(capacity of distinct reachable stores)` in `O(V + E)`.
    pub fn evaluate_reachable(&self) -> Reachability {
        let mut visited = vec![false; self.stores.len()];
        let mut payload_bytes = 0u64;
        let mut distinct_backing_stores = 0usize;
        let mut original_chunks_pinned = 0usize;
        let mut reachable_backing_bytes = 0u64;

        for view in &self.views {
            if view.retaining_queues.is_empty() {
                continue;
            }
            payload_bytes += u64::from(view.length);
            let idx = view.store_id.0 as usize;
            if idx < self.stores.len() && !visited[idx] {
                visited[idx] = true;
                distinct_backing_stores += 1;
                let store = &self.stores[idx];
                reachable_backing_bytes += store.capacity;
                if matches!(store.origin, StoreOrigin::Chunk { .. }) {
                    original_chunks_pinned += 1;
                }
            }
        }

        let amplification_x = reachable_backing_bytes.checked_div(payload_bytes).unwrap_or(0);
        Reachability {
            payload_bytes,
            distinct_backing_stores,
            original_chunks_pinned,
            reachable_backing_bytes,
            copied_bytes: self.copied_at_enqueue,
            amplification_x,
        }
    }
}

/// Enumerates all `2^k` ownership schedules in `O(2^k * (V + E))` and classifies Pareto dominance.
pub fn prove_topology(topology: QueueTopology) -> RetentionProof {
    let num_queues: u8 = match topology {
        QueueTopology::MultiQueueDemux => 2,
        QueueTopology::SingleQueue => 1,
    };
    let schedule_count = 1u16 << num_queues;
    let all_mask = schedule_count - 1;

    let mut raw: Vec<(u16, Reachability)> = Vec::with_capacity(usize::from(schedule_count));
    for mask in 0..schedule_count {
        let graph = BackingStoreGraph::build_canonical(topology, mask, false);
        raw.push((mask, graph.evaluate_reachable()));
    }

    let zero_copy_bytes = raw[0].1.reachable_backing_bytes;
    let mut all_schedules = Vec::with_capacity(raw.len());
    for (mask, reach) in &raw {
        let dominated = raw.iter().any(|(other_mask, other)| {
            other_mask != mask
                && other.reachable_backing_bytes <= reach.reachable_backing_bytes
                && other.copied_bytes <= reach.copied_bytes
                && (other.reachable_backing_bytes < reach.reachable_backing_bytes || other.copied_bytes < reach.copied_bytes)
        });
        let (id, label) = schedule_identity(topology, *mask, all_mask);
        let delta_vs_zero_copy = reach.reachable_backing_bytes as i64 - zero_copy_bytes as i64;
        all_schedules.push(ScheduleEval {
            copy_mask: *mask,
            id,
            label,
            reachability: reach.clone(),
            delta_vs_zero_copy,
            pareto_dominated: dominated,
        });
    }

    let zero_copy = all_schedules[0].clone();
    let copy_one_only = if num_queues >= 2 { Some(all_schedules[1].clone()) } else { None };
    let copy_all = all_schedules[usize::from(all_mask)].clone();

    let cancel_zero = BackingStoreGraph::build_canonical(topology, 0, true).evaluate_reachable();
    let cancel_copy_all = BackingStoreGraph::build_canonical(topology, all_mask, true).evaluate_reachable();
    let separate_frames = BackingStoreGraph::build_separate_frames_control(topology).evaluate_reachable();

    RetentionProof {
        topology,
        num_queues,
        zero_copy,
        copy_one_only,
        copy_all: copy_all.clone(),
        all_schedules,
        cancel_zero_copy_bytes: cancel_zero.copied_bytes,
        cancel_early_copy_bytes: cancel_copy_all.copied_bytes,
        drain_owned_copy_bytes: copy_all.reachability.payload_bytes,
        separate_frames_bytes: separate_frames.reachable_backing_bytes,
    }
}

fn schedule_identity(topology: QueueTopology, mask: u16, all_mask: u16) -> (String, String) {
    if mask == 0 {
        return ("current".to_string(), "Current (zero-copy enqueue)".to_string());
    }
    if mask == all_mask {
        return match topology {
            QueueTopology::MultiQueueDemux => ("copy-both".to_string(), "Copy both at enqueue".to_string()),
            QueueTopology::SingleQueue => ("copy-at-enqueue".to_string(), "Copy at enqueue".to_string()),
        };
    }
    if mask == 1 {
        return ("copy-queue-0".to_string(), "Copy queue 0 only".to_string());
    }
    if mask == 2 {
        return ("copy-queue-1".to_string(), "Copy queue 1 only".to_string());
    }
    (format!("copy-mask-{mask}"), format!("Copy mask {mask:#b}"))
}

/// Runs the `--study buffers` hidden backing-buffer retention prover against `head` (and optional `base`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_sites = extract_program(head);
    let base_sites = base.map(extract_program).unwrap_or_default();

    let demux_proof = prove_topology(QueueTopology::MultiQueueDemux);
    let single_proof = prove_topology(QueueTopology::SingleQueue);

    let mut base_by_id: BTreeMap<&str, &BufferRetentionIr> = BTreeMap::new();
    let mut base_by_path_queue: BTreeMap<(&str, &str), &BufferRetentionIr> = BTreeMap::new();
    for b in &base_sites {
        base_by_id.insert(b.id_key.as_str(), b);
        base_by_path_queue.insert((b.path.as_str(), b.queue_name.as_str()), b);
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for ir in &head_sites {
        let proof = match ir.topology {
            QueueTopology::MultiQueueDemux => &demux_proof,
            QueueTopology::SingleQueue => &single_proof,
        };
        let base_match =
            base_by_id.get(ir.id_key.as_str()).or_else(|| base_by_path_queue.get(&(ir.path.as_str(), ir.queue_name.as_str()))).copied();
        let base_proof = base_match.map(|b| match b.topology {
            QueueTopology::MultiQueueDemux => &demux_proof,
            QueueTopology::SingleQueue => &single_proof,
        });
        cases.push(build_case(ir, proof, base.is_some(), base_match, base_proof, &mut used_ids));
    }

    cases
}

struct DiffContrast {
    metric: String,
    observation: String,
}

fn build_diff_contrast(
    has_base: bool,
    ir: &BufferRetentionIr,
    head_proof: &RetentionProof,
    base_match: Option<&BufferRetentionIr>,
    base_proof: Option<&RetentionProof>,
) -> Option<DiffContrast> {
    if !has_base {
        return None;
    }
    let head_reachable = active_reachable_bytes(ir.ownership, head_proof);
    let Some(base_ir) = base_match else {
        if matches!(ir.ownership, EnqueueOwnership::ZeroCopyView(_)) {
            return Some(DiffContrast {
                metric: format!("new retention witness ({} reachable)", fmt_bytes(head_reachable)),
                observation: format!(
                    "New zero-copy queue in head pins {} across {} backing stores.",
                    fmt_bytes(head_reachable),
                    head_proof.zero_copy.reachability.distinct_backing_stores
                ),
            });
        }
        return None;
    };

    let base_reachable = active_reachable_bytes(base_ir.ownership, base_proof.unwrap_or(head_proof));
    if base_reachable > head_reachable {
        let saved = base_reachable - head_reachable;
        return Some(DiffContrast {
            metric: format!("fixed: {} -> {} (-{})", fmt_bytes(base_reachable), fmt_bytes(head_reachable), fmt_bytes(saved)),
            observation: format!(
                "Fixed vs base: reachable backing memory dropped from {} to {} (saving {}).",
                fmt_bytes(base_reachable),
                fmt_bytes(head_reachable),
                fmt_bytes(saved)
            ),
        });
    }
    if base_reachable < head_reachable {
        let added = head_reachable - base_reachable;
        return Some(DiffContrast {
            metric: format!("regression: {} -> {} (+{})", fmt_bytes(base_reachable), fmt_bytes(head_reachable), fmt_bytes(added)),
            observation: format!(
                "Regression vs base: reachable backing memory jumped from {} to {} (+{}).",
                fmt_bytes(base_reachable),
                fmt_bytes(head_reachable),
                fmt_bytes(added)
            ),
        });
    }

    Some(DiffContrast {
        metric: format!("unchanged ({})", fmt_bytes(head_reachable)),
        observation: format!("Unchanged vs base: reachable backing memory remains {}.", fmt_bytes(head_reachable)),
    })
}

fn active_reachable_bytes(ownership: EnqueueOwnership, proof: &RetentionProof) -> u64 {
    match ownership {
        EnqueueOwnership::ZeroCopyView(_) => proof.zero_copy.reachability.reachable_backing_bytes,
        EnqueueOwnership::OwnedCopy(_) => proof.copy_all.reachability.reachable_backing_bytes,
    }
}

fn build_case(
    ir: &BufferRetentionIr,
    proof: &RetentionProof,
    has_base: bool,
    base_match: Option<&BufferRetentionIr>,
    base_proof: Option<&RetentionProof>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("buffers:{}:{:05}:{:04}", ir.path, ir.enqueue_site.line, ir.enqueue_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let is_witness = matches!(ir.ownership, EnqueueOwnership::ZeroCopyView(_));
    let status = if is_witness { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff = build_diff_contrast(has_base, ir, proof, base_match, base_proof);

    let title = format!("Backing-buffer retention in {} ({}:{})", ir.function_name, ir.path, ir.enqueue_site.line);
    let headline = build_headline(ir, proof, diff.as_ref());

    let mut sites = vec![ir.enqueue_site.clone()];
    sites.extend(ir.view_site.clone());
    sites.extend(ir.copy_site.clone());

    let payload = proof.zero_copy.reachability.payload_bytes;
    let reachable_zero = proof.zero_copy.reachability.reachable_backing_bytes;
    let reachable_owned = proof.copy_all.reachability.reachable_backing_bytes;
    let stores_zero = proof.zero_copy.reachability.distinct_backing_stores;

    let mut summary_metrics = vec![
        (
            "Topology".to_string(),
            match ir.topology {
                QueueTopology::MultiQueueDemux => "multi-queue demux (queues 0 and 1)".to_string(),
                QueueTopology::SingleQueue => "single persistent queue (queue 0)".to_string(),
            },
        ),
        ("Queued payload".to_string(), fmt_bytes(payload)),
    ];

    if is_witness {
        summary_metrics.push(("Distinct backing stores".to_string(), stores_zero.to_string()));
        summary_metrics.push((
            "Reachable backing bytes".to_string(),
            format!("{} ({}x)", fmt_bytes(reachable_zero), fmt_num(proof.zero_copy.reachability.amplification_x)),
        ));
        if let Some(copy1) = &proof.copy_one_only {
            summary_metrics.push((
                "Copy queue 0 only".to_string(),
                format!(
                    "{} (+{}, dominated)",
                    fmt_bytes(copy1.reachability.reachable_backing_bytes),
                    fmt_bytes(copy1.delta_vs_zero_copy.unsigned_abs())
                ),
            ));
            summary_metrics.push((
                "Copy both at enqueue".to_string(),
                format!("{} (-{})", fmt_bytes(reachable_owned), fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())),
            ));
        } else {
            summary_metrics.push((
                "Copy at enqueue".to_string(),
                format!("{} (-{})", fmt_bytes(reachable_owned), fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())),
            ));
        }
        summary_metrics.push((
            "Cancel before reading".to_string(),
            format!("{} today vs {} copied early", fmt_bytes(proof.cancel_zero_copy_bytes), fmt_bytes(proof.cancel_early_copy_bytes)),
        ));
    } else {
        summary_metrics.push(("Original chunks pinned".to_string(), format!("0 / {CANONICAL_CHUNKS}")));
        summary_metrics.push(("Reachable backing bytes".to_string(), format!("{} (1x)", fmt_bytes(reachable_owned))));
        summary_metrics.push(("Copied at enqueue".to_string(), fmt_bytes(proof.copy_all.reachability.copied_bytes)));
        summary_metrics.push((
            "Cancel before reading".to_string(),
            format!("{} copied early (0 B live after cancel)", fmt_bytes(proof.cancel_early_copy_bytes)),
        ));
    }
    if let Some(d) = &diff {
        summary_metrics.push(("Diff vs base".to_string(), d.metric.clone()));
    }

    let scope = match ir.topology {
        QueueTopology::MultiQueueDemux => {
            format!(
                "{CANONICAL_CHUNKS} x {} multiplexed chunks · 3 frames/chunk (1 B -> q0, 1 B -> q1, {} B drained)",
                fmt_bytes(CANONICAL_CHUNK_CAPACITY),
                fmt_num(u64::from(LARGE_PAYLOAD_DEMUX))
            )
        }
        QueueTopology::SingleQueue => {
            format!(
                "{CANONICAL_CHUNKS} x {} chunks · 2 frames/chunk (1 B -> q0, {} B drained)",
                fmt_bytes(CANONICAL_CHUNK_CAPACITY),
                fmt_num(u64::from(LARGE_PAYLOAD_SINGLE))
            )
        }
    };

    let input = match ir.topology {
        QueueTopology::MultiQueueDemux => {
            format!(
                "{CANONICAL_CHUNKS} chunks x {} (frames: 5+1 B -> queue 0, 5+1 B -> queue 1, 5+{} B drained)",
                fmt_bytes(CANONICAL_CHUNK_CAPACITY),
                fmt_num(u64::from(LARGE_PAYLOAD_DEMUX))
            )
        }
        QueueTopology::SingleQueue => {
            format!(
                "{CANONICAL_CHUNKS} chunks x {} (frames: 5+1 B -> queue 0, 5+{} B drained)",
                fmt_bytes(CANONICAL_CHUNK_CAPACITY),
                fmt_num(u64::from(LARGE_PAYLOAD_SINGLE))
            )
        }
    };

    let assumptions = vec![
        format!("Each of {CANONICAL_CHUNKS} incoming chunks allocates an independent {} backing ArrayBuffer.", fmt_bytes(CANONICAL_CHUNK_CAPACITY)),
        "The large sibling frame has an active waiter and is drained immediately; queued small payloads remain live in the persistent queue(s).".to_string(),
        "Reachable memory counts the exact union of backing ArrayBuffer capacities reachable from the queue root(s); no claim is made about V8 RSS or GC timing.".to_string(),
    ];

    let observations = build_observations(ir, proof, diff.as_ref());
    let alternatives = build_alternatives(ir, proof);
    let interactive = build_interactive(ir, proof);

    let coverage = format!(
        "exact O(V + E) root-graph traversal over {CANONICAL_CHUNKS} chunks and all {} ownership schedules ({} Pareto-optimal)",
        proof.all_schedules.len(),
        proof.all_schedules.iter().filter(|s| !s.pareto_dominated).count()
    );

    StudyCase {
        study: "buffers".to_string(),
        id,
        title,
        headline,
        status,
        scope,
        assumptions,
        source_digests: ir.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage,
        unknown_reason: None,
    }
}

fn build_headline(ir: &BufferRetentionIr, proof: &RetentionProof, diff: Option<&DiffContrast>) -> String {
    let payload = proof.zero_copy.reachability.payload_bytes;
    let reachable_zero = proof.zero_copy.reachability.reachable_backing_bytes;
    let reachable_owned = proof.copy_all.reachability.reachable_backing_bytes;

    match ir.ownership {
        EnqueueOwnership::ZeroCopyView(_) => match ir.topology {
            QueueTopology::MultiQueueDemux => format!(
                "Two queues hold {} of payloads but keep {} reachable across {} backing stores, and copying just one queue makes it worse (+{}).",
                fmt_bytes(payload),
                fmt_bytes(reachable_zero),
                proof.zero_copy.reachability.distinct_backing_stores,
                fmt_bytes(proof.copy_one_only.as_ref().map_or(0, |s| s.delta_vs_zero_copy.unsigned_abs()))
            ),
            QueueTopology::SingleQueue => format!(
                "Queue holds {} of payloads via zero-copy views that keep {} reachable across {} backing stores ({}x amplification).",
                fmt_bytes(payload),
                fmt_bytes(reachable_zero),
                proof.zero_copy.reachability.distinct_backing_stores,
                fmt_num(proof.zero_copy.reachability.amplification_x)
            ),
        },
        EnqueueOwnership::OwnedCopy(op) => {
            if let Some(d) = diff
                && d.metric.starts_with("fixed:")
            {
                return format!(
                    "Fixed vs base: {} detaches queued slices at enqueue, keeping reachable backing memory at {} (0 / {} chunks pinned).",
                    op.label(),
                    fmt_bytes(reachable_owned),
                    CANONICAL_CHUNKS
                );
            }
            format!(
                "Owned copy ({}) detaches queued slices at enqueue: {} payload keeps exactly {} reachable (0 / {} chunks pinned).",
                op.label(),
                fmt_bytes(payload),
                fmt_bytes(reachable_owned),
                CANONICAL_CHUNKS
            )
        }
    }
}

fn build_observations(ir: &BufferRetentionIr, proof: &RetentionProof, diff: Option<&DiffContrast>) -> Vec<String> {
    let payload = proof.zero_copy.reachability.payload_bytes;
    let reachable_zero = proof.zero_copy.reachability.reachable_backing_bytes;
    let reachable_owned = proof.copy_all.reachability.reachable_backing_bytes;
    let mut obs = Vec::new();

    match ir.ownership {
        EnqueueOwnership::ZeroCopyView(op) => {
            obs.push(format!(
                "{} stored in `{}` pins {} across {} distinct {} backing stores for only {} of queued payload ({}x amplification).",
                op.label(),
                ir.queue_name,
                fmt_bytes(reachable_zero),
                proof.zero_copy.reachability.distinct_backing_stores,
                fmt_bytes(CANONICAL_CHUNK_CAPACITY),
                fmt_bytes(payload),
                fmt_num(proof.zero_copy.reachability.amplification_x)
            ));
            if let Some(copy1) = &proof.copy_one_only {
                obs.push(format!(
                    "Copying queue 0 alone reaches {} (+{}): sibling queue 1 still pins all {} original 64 KiB backing stores, making partial copying Pareto-dominated.",
                    fmt_bytes(copy1.reachability.reachable_backing_bytes),
                    fmt_bytes(copy1.delta_vs_zero_copy.unsigned_abs()),
                    copy1.reachability.original_chunks_pinned
                ));
                obs.push(format!(
                    "Copying both queues at enqueue shrinks reachable memory from {} to {} (saving {}).",
                    fmt_bytes(reachable_zero),
                    fmt_bytes(reachable_owned),
                    fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())
                ));
            } else {
                obs.push(format!(
                    "Copying at enqueue shrinks reachable memory from {} to {} (saving {}).",
                    fmt_bytes(reachable_zero),
                    fmt_bytes(reachable_owned),
                    fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())
                ));
            }
            obs.push(format!(
                "Drain via owned reads copies {} either way; cancelling before reading trades {} copied today vs {} copied early at enqueue.",
                fmt_bytes(proof.drain_owned_copy_bytes),
                fmt_bytes(proof.cancel_zero_copy_bytes),
                fmt_bytes(proof.cancel_early_copy_bytes)
            ));
            obs.push(format!(
                "Separate-frames control (each frame in its own 6 B buffer): reachable backing memory starts at {} instead of {}.",
                fmt_bytes(proof.separate_frames_bytes),
                fmt_bytes(reachable_zero)
            ));
        }
        EnqueueOwnership::OwnedCopy(op) => {
            obs.push(format!(
                "{} before storing in `{}` detaches every queued slice from its {} chunk buffer: {} payload keeps {} reachable (0 / {} original chunks pinned).",
                op.label(),
                ir.queue_name,
                fmt_bytes(CANONICAL_CHUNK_CAPACITY),
                fmt_bytes(payload),
                fmt_bytes(reachable_owned),
                CANONICAL_CHUNKS
            ));
            obs.push(format!(
                "Compared to zero-copy enqueue ({}), copying at enqueue saves {} in peak retained backing memory.",
                fmt_bytes(reachable_zero),
                fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())
            ));
            obs.push(format!(
                "Honest trade-off: if queued streams are cancelled before reading, {} were copied eagerly at enqueue (vs 0 B under zero-copy).",
                fmt_bytes(proof.cancel_early_copy_bytes)
            ));
        }
    }

    if let Some(d) = diff {
        obs.push(d.observation.clone());
    }
    obs
}

fn build_alternatives(ir: &BufferRetentionIr, proof: &RetentionProof) -> Vec<StudyAlternative> {
    let repair = repair_snippet(ir);
    let mut alts = Vec::new();

    // 1. Current (zero-copy)
    alts.push(StudyAlternative {
        id: "current".to_string(),
        label: "Current (zero-copy enqueue)".to_string(),
        summary: format!(
            "Queued views hold {} of payload while pinning {} across {} backing stores.",
            fmt_bytes(proof.zero_copy.reachability.payload_bytes),
            fmt_bytes(proof.zero_copy.reachability.reachable_backing_bytes),
            proof.zero_copy.reachability.distinct_backing_stores
        ),
        outcome: vec![
            format!("Payload: {}", fmt_bytes(proof.zero_copy.reachability.payload_bytes)),
            format!(
                "Reachable backing bytes: {} ({} distinct stores)",
                fmt_bytes(proof.zero_copy.reachability.reachable_backing_bytes),
                proof.zero_copy.reachability.distinct_backing_stores
            ),
            format!("Copied at enqueue: {}", fmt_bytes(proof.zero_copy.reachability.copied_bytes)),
        ],
        code: Some(ir.enqueue_site.excerpt.clone()),
        highlight: Some(format!("{}x amplification", fmt_num(proof.zero_copy.reachability.amplification_x))),
        breaks: true,
    });

    // 2. Copy queue 0 only (for multi-queue demux)
    if let Some(copy1) = &proof.copy_one_only {
        alts.push(StudyAlternative {
            id: "copy-queue-0".to_string(),
            label: "Copy queue 0 only".to_string(),
            summary: format!(
                "Copying only queue 0 reaches {} (+{}) because queue 1 still pins every 64 KiB chunk.",
                fmt_bytes(copy1.reachability.reachable_backing_bytes),
                fmt_bytes(copy1.delta_vs_zero_copy.unsigned_abs())
            ),
            outcome: vec![
                format!("Reachable backing bytes: {}", fmt_bytes(copy1.reachability.reachable_backing_bytes)),
                format!("Original 64 KiB chunks still pinned: {}", copy1.reachability.original_chunks_pinned),
                format!("Copied at enqueue: {} (0 B freed; Pareto-dominated)", fmt_bytes(copy1.reachability.copied_bytes)),
            ],
            code: None,
            highlight: Some(format!("+{} worse", fmt_bytes(copy1.delta_vs_zero_copy.unsigned_abs()))),
            breaks: true,
        });
    }

    // 3. Copy both / copy at enqueue
    alts.push(StudyAlternative {
        id: proof.copy_all.id.clone(),
        label: proof.copy_all.label.clone(),
        summary: format!(
            "Detaches queued views into exact-sized owned buffers, shrinking reachable memory to {} (-{}).",
            fmt_bytes(proof.copy_all.reachability.reachable_backing_bytes),
            fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())
        ),
        outcome: vec![
            format!("Reachable backing bytes: {} (1x)", fmt_bytes(proof.copy_all.reachability.reachable_backing_bytes)),
            format!("Original 64 KiB chunks pinned: 0 / {CANONICAL_CHUNKS}"),
            format!("Memory saved: {}", fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())),
        ],
        code: Some(repair),
        highlight: Some(format!("-{}", fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs()))),
        breaks: false,
    });

    // 4. Cancel before reading
    alts.push(StudyAlternative {
        id: "cancel".to_string(),
        label: match ir.topology {
            QueueTopology::MultiQueueDemux => "Cancel both before reading".to_string(),
            QueueTopology::SingleQueue => "Cancel before reading".to_string(),
        },
        summary: format!(
            "Honest trade-off: {} copied under zero-copy vs {} copied early if copying at enqueue.",
            fmt_bytes(proof.cancel_zero_copy_bytes),
            fmt_bytes(proof.cancel_early_copy_bytes)
        ),
        outcome: vec![
            "Live reachable bytes after cancel: 0 B".to_string(),
            format!("Copied before cancel (zero-copy): {}", fmt_bytes(proof.cancel_zero_copy_bytes)),
            format!("Copied before cancel (copy at enqueue): {}", fmt_bytes(proof.cancel_early_copy_bytes)),
        ],
        code: None,
        highlight: Some(format!("{} vs {}", fmt_bytes(proof.cancel_zero_copy_bytes), fmt_bytes(proof.cancel_early_copy_bytes))),
        breaks: false,
    });

    alts
}

fn build_interactive(ir: &BufferRetentionIr, proof: &RetentionProof) -> Value {
    let currently_owned = matches!(ir.ownership, EnqueueOwnership::OwnedCopy(_));
    let mut schedules = Vec::new();

    // Schedule 1: Current (zero-copy)
    schedules.push(BufferScheduleView {
        id: "current".to_string(),
        label: "Current".to_string(),
        description: if currently_owned {
            "Baseline zero-copy enqueue (before copying into an owned buffer).".to_string()
        } else {
            "Current zero-copy views stay pinned to 128 x 64 KiB backing ArrayBuffers.".to_string()
        },
        payload_bytes: proof.zero_copy.reachability.payload_bytes,
        reachable_bytes: proof.zero_copy.reachability.reachable_backing_bytes,
        backing_stores: proof.zero_copy.reachability.distinct_backing_stores,
        original_chunks_pinned: proof.zero_copy.reachability.original_chunks_pinned,
        copied_bytes: proof.zero_copy.reachability.copied_bytes,
        delta_bytes: 0,
        dominated: false,
        breaks: true,
        note: format!(
            "{}x amplification; queued views keep all {} x 64 KiB chunks live.",
            fmt_num(proof.zero_copy.reachability.amplification_x),
            proof.zero_copy.reachability.original_chunks_pinned
        ),
    });

    // Schedule 2: Copy queue 0 only (demux)
    if let Some(copy1) = &proof.copy_one_only {
        schedules.push(BufferScheduleView {
            id: "copy-queue-0".to_string(),
            label: "Copy queue 0 only".to_string(),
            description: "Copies queue 0 into 128 x 1 B owned buffers while sibling queue 1 still pins all 128 x 64 KiB chunks."
                .to_string(),
            payload_bytes: copy1.reachability.payload_bytes,
            reachable_bytes: copy1.reachability.reachable_backing_bytes,
            backing_stores: copy1.reachability.distinct_backing_stores,
            original_chunks_pinned: copy1.reachability.original_chunks_pinned,
            copied_bytes: copy1.reachability.copied_bytes,
            delta_bytes: copy1.delta_vs_zero_copy,
            dominated: true,
            breaks: true,
            note: format!(
                "Saves 0 B from original chunks and adds +{} (Pareto-dominated by zero-copy).",
                fmt_bytes(copy1.delta_vs_zero_copy.unsigned_abs())
            ),
        });
    }

    // Schedule 3: Copy both / copy at enqueue
    schedules.push(BufferScheduleView {
        id: proof.copy_all.id.clone(),
        label: proof.copy_all.label.clone(),
        description: "Copies every queued view into an owned buffer at enqueue so all 128 x 64 KiB chunks become unreachable immediately."
            .to_string(),
        payload_bytes: proof.copy_all.reachability.payload_bytes,
        reachable_bytes: proof.copy_all.reachability.reachable_backing_bytes,
        backing_stores: proof.copy_all.reachability.distinct_backing_stores,
        original_chunks_pinned: proof.copy_all.reachability.original_chunks_pinned,
        copied_bytes: proof.copy_all.reachability.copied_bytes,
        delta_bytes: proof.copy_all.delta_vs_zero_copy,
        dominated: false,
        breaks: false,
        note: format!(
            "Shrinks reachable memory by {} (exact 1x payload; 0 original chunks pinned).",
            fmt_bytes(proof.copy_all.delta_vs_zero_copy.unsigned_abs())
        ),
    });

    // Schedule 4: Cancel before reading
    schedules.push(BufferScheduleView {
        id: "cancel".to_string(),
        label: "Cancel before reading".to_string(),
        description: "Queued streams are cancelled before any consumer drains them.".to_string(),
        payload_bytes: 0,
        reachable_bytes: 0,
        backing_stores: 0,
        original_chunks_pinned: 0,
        copied_bytes: proof.cancel_early_copy_bytes,
        delta_bytes: -(proof.zero_copy.reachability.reachable_backing_bytes as i64),
        dominated: false,
        breaks: false,
        note: format!(
            "Honest trade-off: {} copied today vs {} copied early if copying at enqueue.",
            fmt_bytes(proof.cancel_zero_copy_bytes),
            fmt_bytes(proof.cancel_early_copy_bytes)
        ),
    });

    let payload = BuffersInteractive {
        kind: "buffers",
        topology: match ir.topology {
            QueueTopology::MultiQueueDemux => "multi_queue_demux",
            QueueTopology::SingleQueue => "single_queue",
        },
        chunks: CANONICAL_CHUNKS,
        chunk_capacity_bytes: CANONICAL_CHUNK_CAPACITY,
        payload_bytes: proof.zero_copy.reachability.payload_bytes,
        currently_owned,
        separate_frames_bytes: proof.separate_frames_bytes,
        schedules,
        repair_code: repair_snippet(ir),
    };
    json!(payload)
}

fn repair_snippet(ir: &BufferRetentionIr) -> String {
    match (ir.buffer_type, ir.ownership) {
        (BufferType::NodeBuffer, _) | (_, EnqueueOwnership::ZeroCopyView(ViewOp::NodeBufferSlice | ViewOp::BufferFromArrayBuffer)) => {
            format!("const owned = Buffer.from(payload)\n{}.push(owned)", ir.queue_name)
        }
        _ => format!("const owned = new Uint8Array(payload)\n{}.push(owned)", ir.queue_name),
    }
}

fn fmt_bytes(n: u64) -> String {
    format!("{} B", fmt_num(n))
}

fn fmt_num(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::with_capacity(digits.len() + digits.len() / 3);
    for (idx, ch) in digits.chars().rev().enumerate() {
        if idx > 0 && idx % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_demux_root_graph_proves_exact_telefunc_retention_and_pareto_dominance() {
        let proof = prove_topology(QueueTopology::MultiQueueDemux);

        // Current (zero-copy enqueue): 256 B payload pins 8,388,608 B across 128 backing stores (32,768x).
        assert_eq!(proof.zero_copy.reachability.payload_bytes, 256);
        assert_eq!(proof.zero_copy.reachability.distinct_backing_stores, 128);
        assert_eq!(proof.zero_copy.reachability.original_chunks_pinned, 128);
        assert_eq!(proof.zero_copy.reachability.reachable_backing_bytes, 8_388_608);
        assert_eq!(proof.zero_copy.reachability.amplification_x, 32_768);
        assert!(!proof.zero_copy.pareto_dominated);

        // Copy queue 0 alone: 8,388,736 B (+128 B) — strictly Pareto-dominated!
        let copy1 = proof.copy_one_only.as_ref().expect("demux has copy-1 schedule");
        assert_eq!(copy1.reachability.reachable_backing_bytes, 8_388_736);
        assert_eq!(copy1.reachability.original_chunks_pinned, 128);
        assert_eq!(copy1.reachability.copied_bytes, 128);
        assert_eq!(copy1.delta_vs_zero_copy, 128);
        assert!(copy1.pareto_dominated);

        // Copy both at enqueue: 256 B (-8,388,352 B), 0 original chunks pinned, Pareto-optimal.
        assert_eq!(proof.copy_all.reachability.reachable_backing_bytes, 256);
        assert_eq!(proof.copy_all.reachability.original_chunks_pinned, 0);
        assert_eq!(proof.copy_all.reachability.copied_bytes, 256);
        assert_eq!(proof.copy_all.delta_vs_zero_copy, -8_388_352);
        assert!(!proof.copy_all.pareto_dominated);

        // Cancel trade-off & separate-frames control.
        assert_eq!(proof.cancel_zero_copy_bytes, 0);
        assert_eq!(proof.cancel_early_copy_bytes, 256);
        assert_eq!(proof.drain_owned_copy_bytes, 256);
        assert_eq!(proof.separate_frames_bytes, 1_536);

        // Only 2 of 4 schedules are Pareto-nondominated: Current (0b00) and Copy both (0b11).
        let nondominated: Vec<u16> = proof.all_schedules.iter().filter(|s| !s.pareto_dominated).map(|s| s.copy_mask).collect();
        assert_eq!(nondominated, vec![0b00, 0b11]);
    }

    #[test]
    fn canonical_single_queue_proves_65536x_amplification() {
        let proof = prove_topology(QueueTopology::SingleQueue);
        assert_eq!(proof.zero_copy.reachability.payload_bytes, 128);
        assert_eq!(proof.zero_copy.reachability.distinct_backing_stores, 128);
        assert_eq!(proof.zero_copy.reachability.reachable_backing_bytes, 8_388_608);
        assert_eq!(proof.zero_copy.reachability.amplification_x, 65_536);
        assert!(proof.copy_one_only.is_none());
        assert_eq!(proof.copy_all.reachability.reachable_backing_bytes, 128);
        assert_eq!(proof.copy_all.delta_vs_zero_copy, -8_388_480);
        assert_eq!(proof.cancel_zero_copy_bytes, 0);
        assert_eq!(proof.cancel_early_copy_bytes, 128);
    }

    #[test]
    fn number_formatting_inserts_thousands_commas() {
        assert_eq!(fmt_bytes(0), "0 B");
        assert_eq!(fmt_bytes(256), "256 B");
        assert_eq!(fmt_bytes(1_536), "1,536 B");
        assert_eq!(fmt_bytes(8_388_608), "8,388,608 B");
        assert_eq!(fmt_bytes(8_388_736), "8,388,736 B");
        assert_eq!(fmt_bytes(8_388_352), "8,388,352 B");
    }
}
