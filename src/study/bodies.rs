//! HTTP Response-Body Ownership & Cancellation Prover (`--study bodies`).
//!
//! 100% pure Rust state-machine solver over the parser-free `BodyProgramIr` supplied by
//! `src/front/study_bodies.rs`. Starts at fulfilled `fetch(...)` `Response` values, tracks fresh
//! response identities (`R0..R3`) across redirect loops, helper returns, destructuring, non-OK
//! status throws, `Content-Length` / header pre-checks, and `ReadableStream` readers, and proves
//! every exit path where an unread body is abandoned without draining or cancelling (or where a
//! rejected cancellation masks the primary error).

use crate::front::study_bodies::{
    self, AliasKind, BodyFuncIr, BodyOp, BodyPred, BodyProgramIr, BodySpan, CallArg, FuncId, LoopKind, ParamShape,
};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const MAX_CASES: usize = 32;
const MAX_RESPONSES: usize = 4;
const MAX_CALL_FRAMES: usize = 8;
const MAX_TRACES: usize = 256;
const MAX_EVENTS_PER_TRACE: usize = 32;
const MAX_LOOP_ITERS: usize = 8;
const MAX_STEPS_PER_TRACE: usize = 10_000;

const CANCEL_HELPER_SNIPPET: &str = "try {\n  await response.body?.cancel()\n} catch {\n  // preserve the primary error or redirect hop\n}";

// ---------------------------------------------------------------------------
// Core ownership state-machine types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BodyState {
    Unread,
    ReaderLocked { disturbed: bool },
    Drained,
    CancelFulfilled,
    CancelRejected,
    AbsentBody,
}

impl BodyState {
    fn label(self) -> &'static str {
        match self {
            Self::Unread => "unread",
            Self::ReaderLocked { disturbed: false } => "reader_locked",
            Self::ReaderLocked { disturbed: true } => "reader_disturbed",
            Self::Drained => "drained",
            Self::CancelFulfilled => "cancel_fulfilled",
            Self::CancelRejected => "cancel_rejected",
            Self::AbsentBody => "absent_body",
        }
    }

    fn is_open_unconsumed(self) -> bool {
        matches!(self, Self::Unread | Self::ReaderLocked { .. })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExitClass {
    RedirectDiscarded,
    StatusRejected,
    HeaderLimitRejected,
    ChunkLimitRejected,
    EarlyReturnAbandoned,
}

impl ExitClass {
    fn id(self) -> &'static str {
        match self {
            Self::RedirectDiscarded => "redirect_discarded",
            Self::StatusRejected => "status_rejected",
            Self::HeaderLimitRejected => "header_limit_rejected",
            Self::ChunkLimitRejected => "chunk_limit_rejected",
            Self::EarlyReturnAbandoned => "early_return_abandoned",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::RedirectDiscarded => "Redirect discarded before continuing",
            Self::StatusRejected => "Final status rejected",
            Self::HeaderLimitRejected => "Final declared length rejected",
            Self::ChunkLimitRejected => "Chunk limit / reader lock released without cancel",
            Self::EarlyReturnAbandoned => "Early exit abandoned unread body",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ending {
    NonOkStatus,
    OversizeHeader,
    DrainedOk,
    OversizeChunk,
    NoBody,
}

impl Ending {
    fn id(self) -> &'static str {
        match self {
            Self::NonOkStatus => "non_ok_status",
            Self::OversizeHeader => "oversize_header",
            Self::DrainedOk => "drained_ok",
            Self::OversizeChunk => "oversize_chunk",
            Self::NoBody => "no_body",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::NonOkStatus => "Non-OK status",
            Self::OversizeHeader => "Content-Length > max",
            Self::DrainedOk => "200 OK drained",
            Self::OversizeChunk => "Oversize chunk",
            Self::NoBody => "Absent body (null)",
        }
    }

    fn is_direct_control(self) -> bool {
        matches!(self, Self::DrainedOk | Self::OversizeChunk | Self::NoBody)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CancelOutcome {
    Succeeds,
    Rejects,
}

impl CancelOutcome {
    fn id(self) -> &'static str {
        match self {
            Self::Succeeds => "cancel_succeeds",
            Self::Rejects => "cancel_rejects",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Succeeds => "Cancel fulfills",
            Self::Rejects => "Cancel rejects",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TraceConfig {
    redirects: usize,
    ending: Ending,
    cancel_outcome: CancelOutcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RespRecord {
    id: usize,
    is_redirect: bool,
    state: BodyState,
    created_at: BodySpan,
    cancel_attempted: bool,
    cancel_rejected: bool,
    lock_released_without_cancel: bool,
    transferred_to_caller: bool,
    opaque: bool,
    abandoned_at: Option<BodySpan>,
    abandoned_class: Option<ExitClass>,
    events: Vec<String>,
}

#[derive(Debug, Clone)]
struct TraceResult {
    config: TraceConfig,
    responses: Vec<RespRecord>,
    abandoned_count: usize,
    primary_error_masked: bool,
    opaque_block: Option<(BodySpan, String)>,
    obligations: Vec<(ExitClass, bool)>, // (class, unattempted)
}

#[derive(Debug, Clone, Default)]
struct ObligationStats {
    required: usize,
    unattempted: usize,
}

#[derive(Debug, Clone)]
struct PipelineFeatures {
    has_redirect_loop: bool,
    has_status_check: bool,
    has_header_size_check: bool,
    has_chunk_size_check: bool,
    has_body_null_check: bool,
    source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
struct PipelineProof {
    entry_name: String,
    entry_path: String,
    entry_line: u32,
    entry_column: u32,
    features: PipelineFeatures,
    traces: Vec<TraceResult>,
    traces_total: usize,
    traces_affected: usize,
    direct_controls_total: usize,
    direct_controls_clean: usize,
    by_class: BTreeMap<ExitClass, ObligationStats>,
    obligations_required: usize,
    obligations_unattempted: usize,
    primary_errors_masked: usize,
    first_opaque: Option<(BodySpan, String)>,
    status: StudyStatus,
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Runs the `--study bodies` ownership prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_bodies::extract_program(head);
    if head_ir.functions.is_empty() {
        return Vec::new();
    }

    let head_entries = find_pipeline_entries(&head_ir);
    if head_entries.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(study_bodies::extract_program);
    let mut base_by_key: BTreeMap<(String, String), PipelineProof> = BTreeMap::new();
    let mut base_by_path: BTreeMap<String, PipelineProof> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for bid in find_pipeline_entries(bir) {
            let bproof = prove_pipeline(bir, bid);
            base_by_key.insert((bproof.entry_path.clone(), bproof.entry_name.clone()), bproof.clone());
            base_by_path.entry(bproof.entry_path.clone()).or_insert(bproof);
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for entry_id in head_entries.into_iter().take(MAX_CASES) {
        let proof = prove_pipeline(&head_ir, entry_id);
        let base_match =
            base_by_key.get(&(proof.entry_path.clone(), proof.entry_name.clone())).or_else(|| base_by_path.get(&proof.entry_path));
        cases.push(build_case(&proof, base.is_some(), base_match, &mut used_ids));
    }
    cases
}

// ---------------------------------------------------------------------------
// Pipeline entry discovery & feature analysis
// ---------------------------------------------------------------------------

fn find_pipeline_entries(ir: &BodyProgramIr) -> Vec<FuncId> {
    let by_id: BTreeMap<FuncId, &BodyFuncIr> = ir.functions.iter().map(|f| (f.id, f)).collect();

    // A function is a response producer if it calls `fetch` directly or calls another producer
    // that returns a response.
    let mut is_producer: BTreeSet<FuncId> = ir.functions.iter().filter(|f| f.direct_fetch).map(|f| f.id).collect();
    let mut called_producers: BTreeSet<FuncId> = BTreeSet::new();

    for _ in 0..8 {
        let mut changed = false;
        for f in &ir.functions {
            let callees = collect_direct_callees(&f.ops);
            for callee in callees {
                if let Some(cf) = by_id.get(&callee)
                    && cf.returns_response
                    && is_producer.contains(&callee)
                {
                    called_producers.insert(callee);
                    if is_producer.insert(f.id) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Pipeline entries are producers whose returned Response is NOT consumed by another producer in
    // the program (so internal fetch helpers are analyzed through their callers, while standalone
    // helpers with no callers are analyzed directly).
    let mut entries: Vec<FuncId> = ir
        .functions
        .iter()
        .filter(|f| is_producer.contains(&f.id) && (!f.returns_response || !called_producers.contains(&f.id)))
        .map(|f| f.id)
        .collect();

    if entries.is_empty() {
        entries = ir.functions.iter().filter(|f| is_producer.contains(&f.id)).map(|f| f.id).collect();
    }
    entries.sort_by(|a, b| {
        let fa = by_id[a];
        let fb = by_id[b];
        fa.path.cmp(&fb.path).then_with(|| fa.line.cmp(&fb.line)).then_with(|| fa.name.cmp(&fb.name))
    });
    entries
}

fn collect_direct_callees(ops: &[BodyOp]) -> Vec<FuncId> {
    let mut out = Vec::new();
    for op in ops {
        match op {
            BodyOp::Call { callee, .. } => out.push(*callee),
            BodyOp::If { then_ops, else_ops, .. } => {
                out.extend(collect_direct_callees(then_ops));
                out.extend(collect_direct_callees(else_ops));
            }
            BodyOp::Loop { body, .. } => out.extend(collect_direct_callees(body)),
            BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
                out.extend(collect_direct_callees(try_ops));
                if let Some(c) = catch_ops {
                    out.extend(collect_direct_callees(c));
                }
                if let Some(f) = finally_ops {
                    out.extend(collect_direct_callees(f));
                }
            }
            _ => {}
        }
    }
    out
}

fn inspect_pipeline_features(by_id: &BTreeMap<FuncId, &BodyFuncIr>, entry_id: FuncId) -> PipelineFeatures {
    let mut visited = BTreeSet::new();
    let mut queue = vec![(entry_id, 0usize)];
    let mut features = PipelineFeatures {
        has_redirect_loop: false,
        has_status_check: false,
        has_header_size_check: false,
        has_chunk_size_check: false,
        has_body_null_check: false,
        source_digests: Vec::new(),
    };
    let mut digests: BTreeMap<String, String> = BTreeMap::new();

    while let Some((fid, depth)) = queue.pop() {
        if depth > MAX_CALL_FRAMES || !visited.insert(fid) {
            continue;
        }
        let Some(func) = by_id.get(&fid) else { continue };
        digests.insert(func.path.clone(), func.source_digest.clone());
        scan_ops_features(&func.ops, false, &mut features, &mut queue, depth);
    }

    features.source_digests = digests.into_iter().collect();
    features
}

fn scan_ops_features(ops: &[BodyOp], in_loop: bool, features: &mut PipelineFeatures, queue: &mut Vec<(FuncId, usize)>, depth: usize) {
    for op in ops {
        match op {
            BodyOp::Call { callee, .. } => queue.push((*callee, depth + 1)),
            BodyOp::ReaderRead { .. } => features.has_chunk_size_check = true,
            BodyOp::Loop { kind, cond, body, .. } => {
                if matches!(kind, LoopKind::RedirectFor | LoopKind::RedirectWhile) || matches!(cond, Some(BodyPred::ResponseRedirect(_))) {
                    features.has_redirect_loop = true;
                }
                if matches!(kind, LoopKind::ReaderLoop) {
                    features.has_chunk_size_check = true;
                }
                scan_ops_features(body, true, features, queue, depth);
            }
            BodyOp::If { pred, then_ops, else_ops, .. } => {
                match pred {
                    BodyPred::ResponseRedirect(_) if in_loop => features.has_redirect_loop = true,
                    BodyPred::ResponseNotOk(_) | BodyPred::ResponseOk(_) => features.has_status_check = true,
                    BodyPred::ContentLengthPresent(_) | BodyPred::ContentLengthExceeded(_) => {
                        features.has_header_size_check = true;
                    }
                    BodyPred::ChunkSizeExceeded => features.has_chunk_size_check = true,
                    BodyPred::BodyAbsent(_) | BodyPred::BodyPresent(_) => features.has_body_null_check = true,
                    _ => {}
                }
                scan_ops_features(then_ops, in_loop, features, queue, depth);
                scan_ops_features(else_ops, in_loop, features, queue, depth);
            }
            BodyOp::Try { try_ops, catch_ops, finally_ops, .. } => {
                scan_ops_features(try_ops, in_loop, features, queue, depth);
                if let Some(c) = catch_ops {
                    scan_ops_features(c, in_loop, features, queue, depth);
                }
                if let Some(f) = finally_ops {
                    scan_ops_features(f, in_loop, features, queue, depth);
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// Bounded ownership state-machine interpreter
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ValueRef {
    Resp(usize),
    Body(usize),
    Reader(usize),
    BoolFlag(bool),
}

impl ValueRef {
    fn resp_id(self) -> Option<usize> {
        match self {
            Self::Resp(id) | Self::Body(id) | Self::Reader(id) => Some(id),
            Self::BoolFlag(_) => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ErrorKind {
    NonOkStatus,
    HeaderSizeLimit,
    ChunkSizeLimit,
    OpaqueRedirect,
    Generic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ActiveError {
    Primary(ErrorKind),
    CancelRejection,
}

#[derive(Debug, Clone)]
enum Control {
    Normal,
    Continue(BodySpan),
    Break,
    Return(Vec<ValueRef>, BodySpan),
    Throw(ActiveError, BodySpan),
}

struct TraceVm<'a> {
    by_id: &'a BTreeMap<FuncId, &'a BodyFuncIr>,
    config: TraceConfig,
    frames: Vec<BTreeMap<String, ValueRef>>,
    responses: Vec<RespRecord>,
    redirects_remaining: usize,
    reader_reads: usize,
    chunk_done: bool,
    chunk_oversize: bool,
    steps: usize,
    events_emitted: usize,
    primary_error_masked: bool,
    opaque_block: Option<(BodySpan, String)>,
}

impl<'a> TraceVm<'a> {
    fn new(by_id: &'a BTreeMap<FuncId, &'a BodyFuncIr>, config: TraceConfig) -> Self {
        Self {
            by_id,
            config,
            frames: Vec::new(),
            responses: Vec::new(),
            redirects_remaining: config.redirects,
            reader_reads: 0,
            chunk_done: false,
            chunk_oversize: false,
            steps: 0,
            events_emitted: 0,
            primary_error_masked: false,
            opaque_block: None,
        }
    }

    fn run_entry(mut self, entry: &BodyFuncIr) -> TraceResult {
        self.frames.push(BTreeMap::new());
        let final_ctrl = self.exec_ops(&entry.ops, None);
        self.frames.pop();

        let fallback_span = BodySpan { path: entry.path.clone(), line: entry.line, column: entry.column, excerpt: entry.name.clone() };

        let mut transferred_resps: Vec<usize> = Vec::new();
        let mut exit_span = fallback_span;
        let mut exit_err: Option<ErrorKind> = None;

        match final_ctrl {
            Control::Return(vals, span) => {
                exit_span = span;
                if entry.returns_response {
                    for id in vals.into_iter().filter_map(ValueRef::resp_id) {
                        transferred_resps.push(id);
                    }
                }
            }
            Control::Throw(ActiveError::Primary(ek), span) => {
                exit_span = span;
                exit_err = Some(ek);
            }
            Control::Throw(ActiveError::CancelRejection, span) => {
                exit_span = span;
                self.primary_error_masked = true;
            }
            Control::Normal | Control::Break | Control::Continue(_) => {}
        }

        for id in transferred_resps {
            if let Some(rec) = self.responses.get_mut(id) {
                rec.transferred_to_caller = true;
                rec.events.push("returned to caller (ownership transferred)".to_string());
            }
        }

        // Check every response for unconsumed/uncancelled abandonment at exit.
        for rec in &mut self.responses {
            if rec.transferred_to_caller || rec.opaque {
                continue;
            }
            if rec.abandoned_at.is_none() && rec.state.is_open_unconsumed() {
                rec.abandoned_at = Some(exit_span.clone());
                rec.abandoned_class = Some(classify_abandonment(rec, exit_err, self.config.ending));
                rec.events.push(format!("abandoned unread ({})", rec.abandoned_class.unwrap().id()));
            }
        }

        // Compute per-response cancellation obligations for this trace.
        let mut obligations = Vec::new();
        let mut abandoned_count = 0usize;
        for rec in &self.responses {
            if rec.transferred_to_caller || rec.opaque || rec.state == BodyState::AbsentBody {
                continue;
            }
            let unattempted = !rec.cancel_attempted && rec.state != BodyState::Drained;
            if rec.abandoned_at.is_some() {
                abandoned_count += 1;
            }
            if rec.is_redirect {
                obligations.push((ExitClass::RedirectDiscarded, unattempted));
            } else if matches!(exit_err, Some(ErrorKind::NonOkStatus)) || self.config.ending == Ending::NonOkStatus {
                obligations.push((ExitClass::StatusRejected, unattempted));
            } else if matches!(exit_err, Some(ErrorKind::HeaderSizeLimit)) || self.config.ending == Ending::OversizeHeader {
                obligations.push((ExitClass::HeaderLimitRejected, unattempted));
            } else if unattempted {
                let cls = rec.abandoned_class.unwrap_or(if self.config.ending == Ending::OversizeChunk {
                    ExitClass::ChunkLimitRejected
                } else {
                    ExitClass::EarlyReturnAbandoned
                });
                obligations.push((cls, true));
            }
        }

        TraceResult {
            config: self.config,
            responses: self.responses,
            abandoned_count,
            primary_error_masked: self.primary_error_masked,
            opaque_block: self.opaque_block,
            obligations,
        }
    }

    fn exec_ops(&mut self, ops: &[BodyOp], err_hint: Option<ErrorKind>) -> Control {
        for op in ops {
            self.steps += 1;
            if self.steps > MAX_STEPS_PER_TRACE {
                return Control::Normal;
            }
            let ctrl = self.exec_op(op, err_hint);
            if !matches!(ctrl, Control::Normal) {
                return ctrl;
            }
        }
        Control::Normal
    }

    fn exec_op(&mut self, op: &BodyOp, err_hint: Option<ErrorKind>) -> Control {
        match op {
            BodyOp::Fetch { target, is_custom_fetch, custom_fetch_name, span, .. } => {
                if *is_custom_fetch && self.opaque_block.is_none() {
                    let name = custom_fetch_name.as_deref().unwrap_or("customFetch");
                    self.opaque_block =
                        Some((span.clone(), format!("custom fetch implementation `{name}` has an unmodeled response contract")));
                }
                if let Some(var) = target {
                    self.check_overwrite_abandon(var, span);
                }
                if self.responses.len() >= MAX_RESPONSES {
                    return Control::Normal;
                }
                let id = self.responses.len();
                let is_redirect = self.redirects_remaining > 0;
                if is_redirect {
                    self.redirects_remaining -= 1;
                }
                let state = if !is_redirect && self.config.ending == Ending::NoBody { BodyState::AbsentBody } else { BodyState::Unread };
                let label = if is_redirect { "3xx redirect" } else { self.config.ending.label() };
                let mut rec = RespRecord {
                    id,
                    is_redirect,
                    state,
                    created_at: span.clone(),
                    cancel_attempted: false,
                    cancel_rejected: false,
                    lock_released_without_cancel: false,
                    transferred_to_caller: false,
                    opaque: *is_custom_fetch,
                    abandoned_at: None,
                    abandoned_class: None,
                    events: vec![format!("R{id} fetched ({label})")],
                };
                if target.is_none() && state == BodyState::Unread && !*is_custom_fetch {
                    rec.abandoned_at = Some(span.clone());
                    rec.abandoned_class = Some(ExitClass::EarlyReturnAbandoned);
                    rec.events.push("return value discarded without owner".to_string());
                }
                self.responses.push(rec);
                if let Some(var) = target {
                    self.bind(var, ValueRef::Resp(id));
                }
                Control::Normal
            }
            BodyOp::Alias { target, source, kind, .. } => {
                if let Some(val) = self.lookup(source)
                    && let Some(id) = val.resp_id()
                {
                    let mapped = match kind {
                        AliasKind::Body => ValueRef::Body(id),
                        AliasKind::Response | AliasKind::HeaderLocation | AliasKind::HeaderContentLength => ValueRef::Resp(id),
                    };
                    self.bind(target, mapped);
                }
                Control::Normal
            }
            BodyOp::SetFlag { var, value } => {
                self.bind(var, ValueRef::BoolFlag(*value));
                Control::Normal
            }
            BodyOp::ConsumeBody { var, method, .. } => {
                if let Some(id) = self.lookup(var).and_then(ValueRef::resp_id)
                    && let Some(rec) = self.responses.get_mut(id)
                    && rec.state != BodyState::AbsentBody
                {
                    rec.state = BodyState::Drained;
                    if self.events_emitted < MAX_EVENTS_PER_TRACE {
                        self.events_emitted += 1;
                        rec.events.push(format!(".{method}() drained body"));
                    }
                }
                Control::Normal
            }
            BodyOp::Cancel { var, on_reader, swallows_rejection, span } => {
                let Some(id) = self.lookup(var).and_then(ValueRef::resp_id) else {
                    return Control::Normal;
                };
                let Some(rec) = self.responses.get_mut(id) else {
                    return Control::Normal;
                };
                if matches!(rec.state, BodyState::AbsentBody | BodyState::Drained | BodyState::CancelFulfilled) {
                    return Control::Normal;
                }
                rec.cancel_attempted = true;
                let reject_unread = self.config.cancel_outcome == CancelOutcome::Rejects && rec.state == BodyState::Unread;
                if reject_unread {
                    rec.state = BodyState::CancelRejected;
                    rec.cancel_rejected = true;
                    if self.events_emitted < MAX_EVENTS_PER_TRACE {
                        self.events_emitted += 1;
                        let suffix = if *swallows_rejection { " (caught)" } else { " (unhandled!)" };
                        rec.events.push(format!("body.cancel() rejected{suffix}"));
                    }
                    if !*swallows_rejection {
                        return Control::Throw(ActiveError::CancelRejection, span.clone());
                    }
                } else {
                    rec.state = BodyState::CancelFulfilled;
                    if self.events_emitted < MAX_EVENTS_PER_TRACE {
                        self.events_emitted += 1;
                        let who = if *on_reader { "reader.cancel()" } else { "body.cancel()" };
                        rec.events.push(format!("{who} fulfilled"));
                    }
                }
                Control::Normal
            }
            BodyOp::AcquireReader { reader_var, source_var, .. } => {
                if let Some(id) = self.lookup(source_var).and_then(ValueRef::resp_id)
                    && let Some(rec) = self.responses.get_mut(id)
                {
                    if rec.state == BodyState::Unread {
                        rec.state = BodyState::ReaderLocked { disturbed: false };
                    }
                    if self.events_emitted < MAX_EVENTS_PER_TRACE {
                        self.events_emitted += 1;
                        rec.events.push("body.getReader() locked".to_string());
                    }
                    if let Some(rv) = reader_var {
                        self.bind(rv, ValueRef::Reader(id));
                    }
                }
                Control::Normal
            }
            BodyOp::ReleaseReaderLock { reader_var, .. } => {
                if let Some(id) = self.lookup(reader_var).and_then(ValueRef::resp_id)
                    && let Some(rec) = self.responses.get_mut(id)
                    && matches!(rec.state, BodyState::ReaderLocked { .. })
                {
                    // Releasing the lock without draining to EOF or cancelling leaves the stream open.
                    rec.state = BodyState::Unread;
                    rec.lock_released_without_cancel = true;
                    if self.events_emitted < MAX_EVENTS_PER_TRACE {
                        self.events_emitted += 1;
                        rec.events.push("reader.releaseLock() without cancel (body still unread)".to_string());
                    }
                }
                Control::Normal
            }
            BodyOp::ReaderRead { reader_var, .. } => {
                if let Some(id) = self.lookup(reader_var).and_then(ValueRef::resp_id)
                    && let Some(rec) = self.responses.get_mut(id)
                {
                    self.reader_reads += 1;
                    match self.config.ending {
                        Ending::OversizeChunk if self.reader_reads == 1 => {
                            rec.state = BodyState::ReaderLocked { disturbed: true };
                            self.chunk_done = false;
                            self.chunk_oversize = true;
                            if self.events_emitted < MAX_EVENTS_PER_TRACE {
                                self.events_emitted += 1;
                                rec.events.push("reader.read() received oversize chunk".to_string());
                            }
                        }
                        _ if self.reader_reads == 1 => {
                            rec.state = BodyState::ReaderLocked { disturbed: true };
                            self.chunk_done = false;
                            self.chunk_oversize = false;
                            if self.events_emitted < MAX_EVENTS_PER_TRACE {
                                self.events_emitted += 1;
                                rec.events.push("reader.read() chunk 1".to_string());
                            }
                        }
                        _ => {
                            rec.state = BodyState::Drained;
                            self.chunk_done = true;
                            self.chunk_oversize = false;
                            if self.events_emitted < MAX_EVENTS_PER_TRACE {
                                self.events_emitted += 1;
                                rec.events.push("reader.read() EOF (drained)".to_string());
                            }
                        }
                    }
                }
                Control::Normal
            }
            BodyOp::OpaqueStreamOp { var, kind, span } => {
                if let Some(id) = self.lookup(var).and_then(ValueRef::resp_id)
                    && let Some(rec) = self.responses.get_mut(id)
                {
                    rec.opaque = true;
                    if self.opaque_block.is_none() {
                        self.opaque_block = Some((span.clone(), kind.describe()));
                    }
                    if self.events_emitted < MAX_EVENTS_PER_TRACE {
                        self.events_emitted += 1;
                        rec.events.push(format!("opaque: {}", kind.describe()));
                    }
                }
                Control::Normal
            }
            BodyOp::Call { callee, target_var, args, .. } => {
                if self.frames.len() >= MAX_CALL_FRAMES {
                    return Control::Normal;
                }
                let Some(callee_fn) = self.by_id.get(callee).copied() else {
                    return Control::Normal;
                };
                let mut child_frame = BTreeMap::new();
                for arg in args {
                    match arg {
                        CallArg::Positional { index, var } => {
                            if let Some(val) = self.lookup(var)
                                && let Some(ParamShape::Ident(param_name)) = callee_fn.params.get(*index)
                            {
                                child_frame.insert(param_name.clone(), val);
                            }
                        }
                        CallArg::ObjectProp { index, key, var } => {
                            if let Some(val) = self.lookup(var)
                                && let Some(ParamShape::ObjectDestructure(props)) = callee_fn.params.get(*index)
                            {
                                for (prop_key, local_name) in props {
                                    if prop_key == key {
                                        child_frame.insert(local_name.clone(), val);
                                    }
                                }
                            }
                        }
                    }
                }
                self.frames.push(child_frame);
                let res = self.exec_ops(&callee_fn.ops, err_hint);
                self.frames.pop();
                match res {
                    Control::Return(vals, _) => {
                        if let (Some(dst), Some(&v)) = (target_var, vals.first()) {
                            self.bind(dst, v);
                        }
                        Control::Normal
                    }
                    Control::Throw(err, s) => Control::Throw(err, s),
                    Control::Normal | Control::Break | Control::Continue(_) => Control::Normal,
                }
            }
            BodyOp::If { pred, then_ops, else_ops, .. } => {
                let (take_then, branch_hint) = self.eval_pred(pred, then_ops, else_ops, err_hint);
                if take_then { self.exec_ops(then_ops, branch_hint) } else { self.exec_ops(else_ops, err_hint) }
            }
            BodyOp::Loop { kind, cond, body, span } => self.exec_loop(*kind, cond.as_ref(), body, span, err_hint),
            BodyOp::Try { try_ops, catch_ops, finally_ops, swallows_error, .. } => {
                let mut res = self.exec_ops(try_ops, err_hint);
                if let Control::Throw(err, throw_span) = res.clone()
                    && let Some(c_ops) = catch_ops
                {
                    let catch_res = self.exec_ops(c_ops, err_hint);
                    res = match catch_res {
                        Control::Normal if *swallows_error => Control::Normal,
                        Control::Normal => Control::Normal,
                        Control::Throw(new_err, s) => {
                            let merged = match (err, new_err) {
                                (ActiveError::CancelRejection, _) => ActiveError::CancelRejection,
                                (ActiveError::Primary(pk), ActiveError::Primary(ErrorKind::Generic)) => ActiveError::Primary(pk),
                                (_, other) => other,
                            };
                            Control::Throw(merged, s)
                        }
                        other => other,
                    };
                    let _ = throw_span;
                }
                if let Some(f_ops) = finally_ops {
                    let had_primary = matches!(res, Control::Throw(ActiveError::Primary(_), _));
                    let fin_res = self.exec_ops(f_ops, err_hint);
                    match fin_res {
                        Control::Throw(ActiveError::CancelRejection, s) => {
                            if had_primary {
                                self.primary_error_masked = true;
                            }
                            return Control::Throw(ActiveError::CancelRejection, s);
                        }
                        Control::Throw(e, s) => return Control::Throw(e, s),
                        Control::Return(v, s) => return Control::Return(v, s),
                        Control::Normal | Control::Break | Control::Continue(_) => {}
                    }
                }
                res
            }
            BodyOp::Continue { span } => Control::Continue(span.clone()),
            BodyOp::Break { .. } => Control::Break,
            BodyOp::Return { vars, span } => {
                let vals = vars.iter().filter_map(|v| self.lookup(v)).collect();
                Control::Return(vals, span.clone())
            }
            BodyOp::Throw { span } => {
                let kind = err_hint.unwrap_or(ErrorKind::Generic);
                Control::Throw(ActiveError::Primary(kind), span.clone())
            }
        }
    }

    fn exec_loop(
        &mut self,
        kind: LoopKind,
        cond: Option<&BodyPred>,
        body: &[BodyOp],
        loop_span: &BodySpan,
        err_hint: Option<ErrorKind>,
    ) -> Control {
        let max_iters = match kind {
            LoopKind::General => 1,
            LoopKind::ReaderLoop => 4,
            LoopKind::RedirectFor | LoopKind::RedirectWhile => MAX_LOOP_ITERS,
        };
        for _ in 0..max_iters {
            if let Some(c) = cond {
                let (take, _) = self.eval_pred(c, body, &[], err_hint);
                if !take {
                    break;
                }
            }
            let before_count = self.responses.len();
            match self.exec_ops(body, err_hint) {
                Control::Normal => {
                    if matches!(kind, LoopKind::RedirectFor) {
                        self.abandon_iter_responses(before_count, loop_span);
                    }
                    if matches!(kind, LoopKind::ReaderLoop) && self.chunk_done {
                        break;
                    }
                }
                Control::Continue(cont_span) => {
                    self.abandon_iter_responses(before_count, &cont_span);
                }
                Control::Break => break,
                Control::Return(v, s) => return Control::Return(v, s),
                Control::Throw(e, s) => return Control::Throw(e, s),
            }
        }
        Control::Normal
    }

    fn abandon_iter_responses(&mut self, from_id: usize, span: &BodySpan) {
        for rec in self.responses.iter_mut().skip(from_id) {
            if rec.opaque || rec.abandoned_at.is_some() {
                continue;
            }
            if rec.state.is_open_unconsumed() {
                let cls = if rec.is_redirect { ExitClass::RedirectDiscarded } else { ExitClass::EarlyReturnAbandoned };
                rec.abandoned_at = Some(span.clone());
                rec.abandoned_class = Some(cls);
                rec.events.push(format!("abandoned at loop back-edge ({})", cls.id()));
            }
        }
    }

    fn check_overwrite_abandon(&mut self, var: &str, span: &BodySpan) {
        let Some(old_id) = self.lookup(var).and_then(ValueRef::resp_id) else { return };
        // Check if any OTHER binding in any frame still owns `old_id`.
        let still_held_elsewhere = self.frames.iter().enumerate().any(|(fi, frame)| {
            let is_top = fi + 1 == self.frames.len();
            frame.iter().any(|(k, v)| v.resp_id() == Some(old_id) && (!is_top || k != var))
        });
        if still_held_elsewhere {
            return;
        }
        if let Some(rec) = self.responses.get_mut(old_id)
            && !rec.opaque
            && rec.abandoned_at.is_none()
            && rec.state.is_open_unconsumed()
        {
            let cls = if rec.is_redirect { ExitClass::RedirectDiscarded } else { ExitClass::EarlyReturnAbandoned };
            rec.abandoned_at = Some(span.clone());
            rec.abandoned_class = Some(cls);
            rec.events.push(format!("overwritten without cancel ({})", cls.id()));
        }
    }

    fn eval_pred(
        &self,
        pred: &BodyPred,
        then_ops: &[BodyOp],
        else_ops: &[BodyOp],
        cur_hint: Option<ErrorKind>,
    ) -> (bool, Option<ErrorKind>) {
        match pred {
            BodyPred::ResponseRedirect(var) => {
                let is_redir =
                    self.lookup(var).and_then(ValueRef::resp_id).and_then(|id| self.responses.get(id)).is_some_and(|r| r.is_redirect);
                (is_redir, cur_hint)
            }
            BodyPred::ResponseOpaqueRedirect(_) => (false, Some(ErrorKind::OpaqueRedirect)),
            BodyPred::ResponseNotOk(var) => {
                let is_final =
                    self.lookup(var).and_then(ValueRef::resp_id).and_then(|id| self.responses.get(id)).is_some_and(|r| !r.is_redirect);
                (is_final && self.config.ending == Ending::NonOkStatus, Some(ErrorKind::NonOkStatus))
            }
            BodyPred::ResponseOk(var) => {
                let is_redir =
                    self.lookup(var).and_then(ValueRef::resp_id).and_then(|id| self.responses.get(id)).is_some_and(|r| r.is_redirect);
                (is_redir || self.config.ending != Ending::NonOkStatus, cur_hint)
            }
            BodyPred::ContentLengthPresent(var) => {
                let is_final =
                    self.lookup(var).and_then(ValueRef::resp_id).and_then(|id| self.responses.get(id)).is_some_and(|r| !r.is_redirect);
                let present = is_final && matches!(self.config.ending, Ending::OversizeHeader | Ending::DrainedOk | Ending::OversizeChunk);
                (present, cur_hint)
            }
            BodyPred::ContentLengthExceeded(var) => {
                let is_final =
                    self.lookup(var).and_then(ValueRef::resp_id).and_then(|id| self.responses.get(id)).is_some_and(|r| !r.is_redirect);
                (is_final && self.config.ending == Ending::OversizeHeader, Some(ErrorKind::HeaderSizeLimit))
            }
            BodyPred::BodyAbsent(var) => {
                let absent = self
                    .lookup(var)
                    .and_then(ValueRef::resp_id)
                    .and_then(|id| self.responses.get(id))
                    .is_some_and(|r| r.state == BodyState::AbsentBody);
                (absent, cur_hint)
            }
            BodyPred::BodyPresent(var) => {
                let present = self
                    .lookup(var)
                    .and_then(ValueRef::resp_id)
                    .and_then(|id| self.responses.get(id))
                    .is_some_and(|r| r.state != BodyState::AbsentBody);
                (present, cur_hint)
            }
            BodyPred::ChunkDone => (self.chunk_done, cur_hint),
            BodyPred::ChunkSizeExceeded => (self.chunk_oversize, Some(ErrorKind::ChunkSizeLimit)),
            BodyPred::FlagFalse(var) => (matches!(self.lookup(var), Some(ValueRef::BoolFlag(false))), cur_hint),
            BodyPred::FlagTrue(var) => (matches!(self.lookup(var), Some(ValueRef::BoolFlag(true))), cur_hint),
            BodyPred::Other => {
                // Take the non-throwing branch for unrelated runtime/config checks.
                let then_throws = matches!(then_ops.last(), Some(BodyOp::Throw { .. }));
                let else_throws = matches!(else_ops.last(), Some(BodyOp::Throw { .. }));
                if then_throws && !else_throws { (false, cur_hint) } else { (true, cur_hint) }
            }
        }
    }

    fn bind(&mut self, name: &str, val: ValueRef) {
        if let Some(frame) = self.frames.last_mut() {
            frame.insert(name.to_string(), val);
        }
    }

    fn lookup(&self, name: &str) -> Option<ValueRef> {
        self.frames.last().and_then(|f| f.get(name).copied())
    }
}

fn classify_abandonment(rec: &RespRecord, exit_err: Option<ErrorKind>, ending: Ending) -> ExitClass {
    if rec.is_redirect {
        return ExitClass::RedirectDiscarded;
    }
    match exit_err {
        Some(ErrorKind::NonOkStatus) => ExitClass::StatusRejected,
        Some(ErrorKind::HeaderSizeLimit) => ExitClass::HeaderLimitRejected,
        Some(ErrorKind::ChunkSizeLimit) => ExitClass::ChunkLimitRejected,
        _ if rec.lock_released_without_cancel => ExitClass::ChunkLimitRejected,
        _ => match ending {
            Ending::NonOkStatus => ExitClass::StatusRejected,
            Ending::OversizeHeader => ExitClass::HeaderLimitRejected,
            Ending::OversizeChunk => ExitClass::ChunkLimitRejected,
            Ending::DrainedOk | Ending::NoBody => ExitClass::EarlyReturnAbandoned,
        },
    }
}

// ---------------------------------------------------------------------------
// Pipeline prover (executes the bounded trace matrix)
// ---------------------------------------------------------------------------

fn prove_pipeline(ir: &BodyProgramIr, entry_id: FuncId) -> PipelineProof {
    let by_id: BTreeMap<FuncId, &BodyFuncIr> = ir.functions.iter().map(|f| (f.id, f)).collect();
    let entry = by_id[&entry_id];
    let features = inspect_pipeline_features(&by_id, entry_id);

    let redirect_counts: Vec<usize> = if features.has_redirect_loop { vec![0, 1, 2, 3] } else { vec![0] };
    let mut endings = Vec::new();
    if features.has_status_check {
        endings.push(Ending::NonOkStatus);
    }
    if features.has_header_size_check {
        endings.push(Ending::OversizeHeader);
    }
    endings.push(Ending::DrainedOk);
    if features.has_chunk_size_check {
        endings.push(Ending::OversizeChunk);
    }
    if features.has_body_null_check {
        endings.push(Ending::NoBody);
    }
    let outcomes = [CancelOutcome::Succeeds, CancelOutcome::Rejects];

    let mut traces = Vec::new();
    'outer: for &redirects in &redirect_counts {
        for &ending in &endings {
            for &cancel_outcome in &outcomes {
                if traces.len() >= MAX_TRACES {
                    break 'outer;
                }
                let cfg = TraceConfig { redirects, ending, cancel_outcome };
                let vm = TraceVm::new(&by_id, cfg);
                traces.push(vm.run_entry(entry));
            }
        }
    }

    let mut by_class: BTreeMap<ExitClass, ObligationStats> = BTreeMap::new();
    let mut traces_affected = 0usize;
    let mut direct_controls_total = 0usize;
    let mut direct_controls_clean = 0usize;
    let mut obligations_required = 0usize;
    let mut obligations_unattempted = 0usize;
    let mut primary_errors_masked = 0usize;
    let mut first_opaque: Option<(BodySpan, String)> = None;

    for tr in &traces {
        let affected = tr.abandoned_count > 0 || tr.primary_error_masked;
        if affected {
            traces_affected += 1;
        }
        if tr.primary_error_masked {
            primary_errors_masked += 1;
        }
        if tr.config.redirects == 0 && tr.config.ending.is_direct_control() {
            direct_controls_total += 1;
            if !affected && tr.opaque_block.is_none() {
                direct_controls_clean += 1;
            }
        }
        for &(cls, unattempted) in &tr.obligations {
            obligations_required += 1;
            let entry_stat = by_class.entry(cls).or_default();
            entry_stat.required += 1;
            if unattempted {
                obligations_unattempted += 1;
                entry_stat.unattempted += 1;
            }
        }
        if first_opaque.is_none()
            && let Some(ob) = &tr.opaque_block
        {
            first_opaque = Some(ob.clone());
        }
    }

    // An independent witness survives an incomplete search; otherwise any opaque path yields Unknown.
    let status = if obligations_unattempted > 0 || primary_errors_masked > 0 {
        StudyStatus::Witness
    } else if first_opaque.is_some() {
        StudyStatus::Unknown
    } else {
        StudyStatus::ExhaustiveWithinScope
    };

    PipelineProof {
        entry_name: entry.name.clone(),
        entry_path: entry.path.clone(),
        entry_line: entry.line,
        entry_column: entry.column,
        features,
        traces_total: traces.len(),
        traces,
        traces_affected,
        direct_controls_total,
        direct_controls_clean,
        by_class,
        obligations_required,
        obligations_unattempted,
        primary_errors_masked,
        first_opaque,
        status,
    }
}

// ---------------------------------------------------------------------------
// StudyCase construction & --diff contrast
// ---------------------------------------------------------------------------

fn build_case(proof: &PipelineProof, has_base: bool, base_match: Option<&PipelineProof>, used_ids: &mut BTreeSet<String>) -> StudyCase {
    let base_id = format!("bodies:{}:{:05}:{}", proof.entry_path, proof.entry_line, proof.entry_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let diff_note = compute_diff_note(has_base, base_match, proof);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));

    let raw_headline = match proof.status {
        StudyStatus::Witness if proof.obligations_unattempted > 0 => {
            if proof.by_class.get(&ExitClass::RedirectDiscarded).is_some_and(|s| s.unattempted > 0) {
                format!(
                    "The download can succeed while {}/{} unread response bodies are abandoned across {}/{} traces",
                    proof.obligations_unattempted, proof.obligations_required, proof.traces_affected, proof.traces_total
                )
            } else {
                format!(
                    "{}/{} unread response bodies are abandoned without draining or cancelling across {}/{} traces",
                    proof.obligations_unattempted, proof.obligations_required, proof.traces_affected, proof.traces_total
                )
            }
        }
        StudyStatus::Witness => {
            format!(
                "Uncaught body cancellation rejection masks the primary error or aborts redirects on {}/{} traces",
                proof.primary_errors_masked, proof.traces_total
            )
        }
        StudyStatus::ExhaustiveWithinScope => {
            format!(
                "All {}/{} response-body cancellation obligations are attempted across {}/{} traces (0 leaked, 0 masked primary errors)",
                proof.obligations_required - proof.obligations_unattempted,
                proof.obligations_required,
                proof.traces_total - proof.traces_affected,
                proof.traces_total
            )
        }
        StudyStatus::Unknown => {
            let reason = proof.first_opaque.as_ref().map_or("unmodeled response stream operation", |(_, r)| r.as_str());
            format!("Response-body ownership cannot be proved across all paths: {reason}")
        }
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut sites = vec![StudySite {
        path: proof.entry_path.clone(),
        line: proof.entry_line,
        column: proof.entry_column,
        label: format!("pipeline entry `{}`", proof.entry_name),
        excerpt: format!("{}()", proof.entry_name),
    }];
    let mut seen_sites: BTreeSet<(String, u32, u32, String)> = BTreeSet::new();
    for tr in &proof.traces {
        for r in &tr.responses {
            if let (Some(ab), Some(cls)) = (&r.abandoned_at, r.abandoned_class) {
                let key = (ab.path.clone(), ab.line, ab.column, cls.id().to_string());
                if seen_sites.insert(key) {
                    sites.push(StudySite {
                        path: ab.path.clone(),
                        line: ab.line,
                        column: ab.column,
                        label: format!("abandoned body ({})", cls.label()),
                        excerpt: ab.excerpt.clone(),
                    });
                }
            }
        }
    }
    if let Some((ob_span, ob_reason)) = &proof.first_opaque {
        let key = (ob_span.path.clone(), ob_span.line, ob_span.column, "opaque".to_string());
        if seen_sites.insert(key) {
            sites.push(StudySite {
                path: ob_span.path.clone(),
                line: ob_span.line,
                column: ob_span.column,
                label: ob_reason.clone(),
                excerpt: ob_span.excerpt.clone(),
            });
        }
    }

    let mut summary_metrics = vec![
        ("Unattempted cancellations".to_string(), format!("{}/{}", proof.obligations_unattempted, proof.obligations_required)),
        ("Affected traces".to_string(), format!("{}/{}", proof.traces_affected, proof.traces_total)),
        ("Direct controls clean".to_string(), format!("{}/{}", proof.direct_controls_clean, proof.direct_controls_total)),
    ];
    if proof.primary_errors_masked > 0 {
        summary_metrics.push(("Masked primary errors".to_string(), format!("{}/{}", proof.primary_errors_masked, proof.traces_total)));
    }
    for (cls, st) in &proof.by_class {
        summary_metrics.push((cls.label().to_string(), format!("{}/{}", st.unattempted, st.required)));
    }
    if let Some(note) = diff_note {
        summary_metrics.push(("Diff vs base".to_string(), note));
    }

    let mut observations = Vec::new();
    for (cls, st) in &proof.by_class {
        observations.push(format!("{}: {}/{} unattempted cancellation obligations.", cls.label(), st.unattempted, st.required));
    }
    if proof.primary_errors_masked > 0 {
        observations.push(format!(
            "When cancelling an unread body rejects, {}/{} traces let the cleanup rejection mask the primary error instead of catching it.",
            proof.primary_errors_masked, proof.traces_total
        ));
    }
    if proof.direct_controls_total > 0 {
        observations.push(format!(
            "Direct non-redirect controls clean: {}/{} (drained 200 OK, reader-finally oversize chunk, absent body).",
            proof.direct_controls_clean, proof.direct_controls_total
        ));
    }
    if let Some((_, ob)) = &proof.first_opaque {
        observations.push(format!("Opaque boundary encountered: {ob}."));
    }

    let shortest_witness = find_shortest_witness(&proof.traces);
    let input = shortest_witness.map_or_else(
        || format!("0 redirects · 200 OK drained · {} traces checked", proof.traces_total),
        |tr| format!("{} redirect(s) · {} · {}", tr.config.redirects, tr.config.ending.label(), tr.config.cancel_outcome.label()),
    );

    let alternatives = build_alternatives(proof, shortest_witness);
    let interactive = build_interactive_payload(proof);

    let redirect_bound = if proof.features.has_redirect_loop { "0..=3 redirects (up to 4 response identities)" } else { "0 redirects" };
    let scope = format!("{redirect_bound} · up to {MAX_CALL_FRAMES} call frames · {} traces", proof.traces_total);
    let coverage = format!(
        "bounded exhaustive across {} traces ({} obligations checked, max {} responses, max {} stream events/trace)",
        proof.traces_total, proof.obligations_required, MAX_RESPONSES, MAX_EVENTS_PER_TRACE
    );

    StudyCase {
        study: "bodies".to_string(),
        id,
        title: format!("Response-body ownership in {}", proof.entry_name),
        headline,
        status: proof.status,
        scope,
        assumptions: vec![
            "WHATWG Fetch / undici semantics: an unread non-null Response.body retains its underlying connection until drained or cancelled."
                .to_string(),
            "Cancel rejections are injected on unread bodies to verify primary-error preservation.".to_string(),
        ],
        source_digests: proof.features.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage,
        unknown_reason: if proof.status == StudyStatus::Unknown {
            proof.first_opaque.as_ref().map(|(s, r)| format!("{r} at {}:{}:{}", s.path, s.line, s.column))
        } else {
            None
        },
    }
}

fn find_shortest_witness(traces: &[TraceResult]) -> Option<&TraceResult> {
    traces
        .iter()
        .filter(|tr| tr.abandoned_count > 0 || tr.primary_error_masked)
        .min_by_key(|tr| (tr.config.redirects, tr.responses.len(), tr.config.ending, tr.config.cancel_outcome))
}

fn build_alternatives(proof: &PipelineProof, witness: Option<&TraceResult>) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();
    if let Some(w) = witness {
        let outcome = w
            .responses
            .iter()
            .map(|r| {
                let ab = r.abandoned_class.map(|c| format!(" [ABANDONED: {}]", c.id())).unwrap_or_default();
                format!("R{}: {} ({}){ab}", r.id, r.state.label(), r.events.join(" -> "))
            })
            .collect();
        alts.push(StudyAlternative {
            id: "witness-trace".to_string(),
            label: format!("Shortest witness ({} redirects, {})", w.config.redirects, w.config.ending.label()),
            summary: if w.abandoned_count > 0 {
                format!("{} unread body(ies) lost without cancellation", w.abandoned_count)
            } else {
                "Uncaught cancellation rejection masks primary error".to_string()
            },
            outcome,
            code: None,
            highlight: Some(format!("{} / {} traces affected", proof.traces_affected, proof.traces_total)),
            breaks: true,
        });
        alts.push(StudyAlternative {
            id: "safe-cancel-pattern".to_string(),
            label: "Cancel unread body before redirect/throw (preserve primary error)".to_string(),
            summary: "Cancels every discarded response body and swallows cleanup rejections so the primary error survives.".to_string(),
            outcome: vec![
                "0 unattempted cancellations across all modeled redirect, status, and header-limit exits".to_string(),
                "Note: awaiting body.cancel() can wait on the stream; consider a bounded cleanup contract when latency matters."
                    .to_string(),
            ],
            code: Some(CANCEL_HELPER_SNIPPET.to_string()),
            highlight: None,
            breaks: false,
        });
    } else if proof.status == StudyStatus::ExhaustiveWithinScope {
        alts.push(StudyAlternative {
            id: "all-paths-clean".to_string(),
            label: format!("All {} traces verified", proof.traces_total),
            summary: "Every present response body is drained or cancelled with primary-error preservation.".to_string(),
            outcome: vec![
                format!("0/{} unattempted cancellations", proof.obligations_required),
                format!("{}/{} direct controls clean", proof.direct_controls_clean, proof.direct_controls_total),
            ],
            code: None,
            highlight: None,
            breaks: false,
        });
    }
    alts
}

fn build_interactive_payload(proof: &PipelineProof) -> Value {
    let redirects: Vec<usize> = proof.traces.iter().map(|t| t.config.redirects).collect::<BTreeSet<_>>().into_iter().collect();
    let endings: Vec<Value> = proof
        .traces
        .iter()
        .map(|t| t.config.ending)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|e| json!({ "id": e.id(), "label": e.label() }))
        .collect();
    let outcomes: Vec<Value> =
        [CancelOutcome::Succeeds, CancelOutcome::Rejects].iter().map(|o| json!({ "id": o.id(), "label": o.label() })).collect();

    let obligations: Value = proof
        .by_class
        .iter()
        .map(|(cls, st)| {
            (
                cls.id().to_string(),
                json!({
                    "label": cls.label(),
                    "required": st.required,
                    "unattempted": st.unattempted,
                }),
            )
        })
        .collect::<serde_json::Map<String, Value>>()
        .into();

    let trace_rows: Vec<Value> = proof
        .traces
        .iter()
        .map(|tr| {
            let responses: Vec<Value> = tr
                .responses
                .iter()
                .map(|r| {
                    json!({
                        "id": format!("R{}", r.id),
                        "is_redirect": r.is_redirect,
                        "state": r.state.label(),
                        "cancel_attempted": r.cancel_attempted,
                        "cancel_rejected": r.cancel_rejected,
                        "abandoned": r.abandoned_at.is_some(),
                        "abandoned_class": r.abandoned_class.map(ExitClass::id),
                        "abandoned_site": r.abandoned_at.as_ref().map(|s| format!("{}:{}:{}", s.path, s.line, s.column)),
                        "events": r.events,
                    })
                })
                .collect();
            json!({
                "redirects": tr.config.redirects,
                "ending": tr.config.ending.id(),
                "ending_label": tr.config.ending.label(),
                "cancel_outcome": tr.config.cancel_outcome.id(),
                "abandoned_count": tr.abandoned_count,
                "primary_error_masked": tr.primary_error_masked,
                "opaque": tr.opaque_block.as_ref().map(|(_, r)| r.as_str()),
                "clean": tr.abandoned_count == 0 && !tr.primary_error_masked && tr.opaque_block.is_none(),
                "responses": responses,
            })
        })
        .collect();

    let default_trace = find_shortest_witness(&proof.traces).or_else(|| proof.traces.first());

    json!({
        "kind": "bodies",
        "entry_name": proof.entry_name,
        "traces_total": proof.traces_total,
        "traces_affected": proof.traces_affected,
        "direct_controls_total": proof.direct_controls_total,
        "direct_controls_clean": proof.direct_controls_clean,
        "obligations_required": proof.obligations_required,
        "obligations_unattempted": proof.obligations_unattempted,
        "primary_errors_masked": proof.primary_errors_masked,
        "obligations": obligations,
        "redirects": redirects,
        "endings": endings,
        "cancel_outcomes": outcomes,
        "default_redirects": default_trace.map_or(0, |t| t.config.redirects),
        "default_ending": default_trace.map_or("drained_ok", |t| t.config.ending.id()),
        "default_cancel_outcome": default_trace.map_or("cancel_succeeds", |t| t.config.cancel_outcome.id()),
        "traces": trace_rows,
    })
}

fn compute_diff_note(has_base: bool, base_match: Option<&PipelineProof>, head: &PipelineProof) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some(base) = base_match else {
        return Some("new response pipeline in head".to_string());
    };
    match (base.status, head.status) {
        (StudyStatus::Witness, StudyStatus::ExhaustiveWithinScope) => Some(format!(
            "resolved: base abandoned {}/{} bodies ({}/{} traces) -> head 0/{} ({}/{} traces)",
            base.obligations_unattempted,
            base.obligations_required,
            base.traces_affected,
            base.traces_total,
            head.obligations_required,
            head.traces_affected,
            head.traces_total,
        )),
        (StudyStatus::ExhaustiveWithinScope, StudyStatus::Witness) => Some(format!(
            "regression: base was clean (0/{}) -> head abandons {}/{} bodies ({}/{} traces)",
            base.obligations_required, head.obligations_unattempted, head.obligations_required, head.traces_affected, head.traces_total,
        )),
        (StudyStatus::Witness, StudyStatus::Witness) => Some(format!(
            "witness persists: base {}/{} ({}/{} traces) -> head {}/{} ({}/{} traces)",
            base.obligations_unattempted,
            base.obligations_required,
            base.traces_affected,
            base.traces_total,
            head.obligations_unattempted,
            head.obligations_required,
            head.traces_affected,
            head.traces_total,
        )),
        (StudyStatus::ExhaustiveWithinScope, StudyStatus::ExhaustiveWithinScope) => Some("clean in both base and head".to_string()),
        _ => Some(format!("status changed: {} -> {}", base.status.label(), head.status.label())),
    }
}
