//! Track ownership of each fulfilled fetch through helpers, abrupt exits and redirect back edges.

use super::order_flow::{self, Action, Call, Kind, Paths, Trace, Value as Id};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, Program, Term, Test};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const MAX_RESPONSES: usize = 4;
type BodySpan = StudySite;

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
    cancel_attempted: bool,
    cancel_rejected: bool,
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
struct PipelineProof {
    entry_name: String,
    entry_path: String,
    entry_line: u32,
    entry_column: u32,
    has_redirect_loop: bool,
    source_digests: Vec<(String, String)>,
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Release {
    Abandoned,
    Cancel { caught: bool },
    Opaque,
    Transferred,
    Drained,
    Absent,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Contract {
    redirect: Option<Release>,
    endings: BTreeMap<Ending, Release>,
}

struct Response<'a, 'p> {
    t: &'a Trace<'p>,
    fetch: Option<usize>,
    value: Id,
    depth: u8,
    readers: BTreeSet<Id>,
    lengths: BTreeSet<Id>,
    locations: BTreeSet<Id>,
    reads: BTreeSet<Id>,
}

impl<'a, 'p> Response<'a, 'p> {
    fn new(t: &'a Trace<'p>, fetch: usize, value: Id) -> Self {
        Self::build(t, Some(fetch), fetch + 1, value, 0)
    }

    fn from_param(t: &'a Trace<'p>, value: Id, depth: u8) -> Self {
        Self::build(t, None, 0, value, depth)
    }

    fn build(t: &'a Trace<'p>, fetch: Option<usize>, start: usize, value: Id, depth: u8) -> Self {
        let mut r = Self {
            t,
            fetch,
            value,
            depth,
            readers: BTreeSet::new(),
            lengths: BTreeSet::new(),
            locations: BTreeSet::new(),
            reads: BTreeSet::new(),
        };
        for (_, c) in t.calls(start..t.events.len()) {
            let Some(receiver) = c.receiver else { continue };
            match c.name {
                "getReader" if r.field(receiver, "body") => {
                    r.readers.insert(c.result);
                }
                "read" if r.readers.contains(&receiver) => {
                    r.reads.insert(c.result);
                }
                "get" if r.field(receiver, "headers") => {
                    if let Some(&v) = c.args.first()
                        && let Kind::Text(key) = t.values[t.resolve(v)]
                    {
                        if key.eq_ignore_ascii_case("content-length") {
                            r.lengths.insert(c.result);
                        }
                        if key.eq_ignore_ascii_case("location") {
                            r.locations.insert(c.result);
                        }
                    }
                }
                _ => {}
            }
        }
        r
    }

    fn is_response(&self, v: Id) -> bool {
        self.t.choices(self.t.fulfilled(v)).into_iter().any(|v| self.t.same(v, self.value))
    }

    fn transfers(&self, v: Id, until: usize) -> bool {
        let mut pending = vec![v];
        let mut seen = BTreeSet::new();
        while let Some(raw) = pending.pop() {
            let cur = self.t.resolve(raw);
            if !seen.insert(cur) {
                continue;
            }
            if self.is_response(cur) || self.field(cur, "body") || self.readers.contains(&cur) {
                return true;
            }
            let fulfilled = self.t.fulfilled(cur);
            if fulfilled != cur {
                pending.push(fulfilled);
            }
            match self.t.values[cur] {
                Kind::Choice(a, b) => pending.extend([a, b]),
                Kind::Array(_) => pending.extend(self.t.elements(cur)),
                Kind::Object | Kind::Unknown => {
                    for (_, field, source) in self.t.writes(0..until) {
                        if matches!(self.t.values[field], Kind::Field(base, _) if base == cur) {
                            pending.push(source);
                        }
                    }
                }
                Kind::Call(i) => {
                    if let Some(call) = self.t.events[i].call()
                        && matches!(call.name, "all" | "race" | "allSettled" | "any")
                        && call.receiver.is_some_and(|r| matches!(self.t.values[self.t.resolve(r)], Kind::Global("Promise")))
                    {
                        pending.extend(&call.args);
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn field(&self, v: Id, key: &str) -> bool {
        matches!(self.t.values[self.t.resolve(v)],Kind::Field(base,k) if k==key && self.is_response(base))
    }

    fn depends(&self, v: Id, inputs: &BTreeSet<Id>) -> bool {
        inputs.iter().any(|&source| self.t.depends_on(v, source, self.t.events.len()))
    }

    fn branch(&self, v: Id, ending: Ending, redirect: bool) -> Option<bool> {
        let t = self.t;
        let v = t.resolve(v);
        if self.is_response(v) {
            return Some(true);
        }
        if self.field(v, "ok") {
            return Some(!redirect && ending != Ending::NonOkStatus);
        }
        if self.field(v, "body") {
            return Some(redirect || ending != Ending::NoBody);
        }
        if self.locations.contains(&v) {
            return Some(redirect);
        }
        if self.lengths.contains(&v) {
            return Some(ending != Ending::NoBody);
        }
        match t.values[v] {
            Kind::Field(base, "done") if self.reads.contains(&base) => Some(ending != Ending::OversizeChunk),
            Kind::Not(a) => Some(!self.branch(a, ending, redirect)?),
            Kind::Call(i) if t.events[i].call()?.name == "isNaN" && self.depends(v, &self.lengths) => Some(false),
            Kind::Binary(op, a, b) => {
                if self.depends(v, &self.lengths) || self.depends(v, &self.reads) {
                    let exceeded =
                        if self.depends(v, &self.lengths) { ending == Ending::OversizeHeader } else { ending == Ending::OversizeChunk };
                    let left = self.depends(a, &self.lengths) || self.depends(a, &self.reads);
                    return Some((matches!(op, BinOp::Ge | BinOp::Gt) == left) == exceeded);
                }
                let status = if redirect {
                    302.
                } else if ending == Ending::NonOkStatus {
                    500.
                } else {
                    200.
                };
                let number = |x| if self.field(x, "status") { Some(status) } else { t.number(x) };
                let (a, b) = (number(a)?, number(b)?);
                Some(match op {
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    BinOp::Eq | BinOp::StrictEq => a == b,
                    BinOp::NotEq | BinOp::StrictNotEq => a != b,
                    _ => return None,
                })
            }
            _ => t.bool_value(v),
        }
    }

    fn effect(&self, i: usize, call: &Call) -> Option<Release> {
        let t = self.t;
        let receiver = call.receiver;
        let response = receiver.is_some_and(|v| self.is_response(v));
        let body = receiver.is_some_and(|v| self.field(v, "body"));
        let reader = receiver.is_some_and(|v| self.readers.contains(&v));
        if call.target.is_some() {
            return None;
        }
        match call.name {
            "text" | "json" | "arrayBuffer" | "blob" | "bytes" | "formData" if response => Some(Release::Drained),
            "then" if response => {
                let &cb_val = call.args.first()?;
                if self.depth >= 4 {
                    return Some(Release::Opaque);
                }
                let Some(cb_id) = t.closure(cb_val) else { return Some(Release::Opaque) };
                let mut sub = Trace::lifecycle(t.p);
                let param = sub.unknown();
                let _ = sub.run(cb_id, None, &[param]);
                let sub_paths = Paths::new(&sub, cb_id);
                let sub_r = Response::from_param(&sub, param, self.depth + 1);
                let (release, _) = sub_r.outcome_from(&sub_paths, vec![sub_paths.entry()], Ending::DrainedOk, false);
                Some(release)
            }
            "pipeTo" if body => Some(Release::Drained),
            "tee" | "pipeThrough" if body => Some(Release::Opaque),
            "clone" if response => Some(Release::Opaque),
            "cancel" if body || reader => {
                let e = &t.events[i];
                let flow = e.flow(t.p);
                let handler = flow.blocks[e.block() as usize].unwind;
                let caught = reader
                    || flow
                        .handlers
                        .iter()
                        .any(|&(block, _)| Some(block) == handler && !matches!(flow.blocks[block as usize].term, Term::Throw(_)))
                    || t.calls(i + 1..t.events.len())
                        .any(|(_, c)| c.name == "catch" && c.receiver == Some(call.result) && !c.args.is_empty());
                Some(Release::Cancel { caught })
            }
            _ if call.args.iter().any(|&v| self.is_response(v) || self.field(v, "body") || self.readers.contains(&t.resolve(v))) => {
                Some(Release::Opaque)
            }
            _ => None,
        }
    }

    fn outcome(&self, paths: &Paths, ending: Ending, redirect: bool) -> (Release, usize) {
        let fetch = self.fetch.unwrap_or(0);
        if !redirect && ending == Ending::NoBody {
            return (Release::Absent, fetch);
        }
        let start = paths.next(paths.at(fetch), None);
        self.outcome_from(paths, start, ending, redirect)
    }

    fn outcome_from(&self, paths: &Paths, start: Vec<order_flow::Cursor>, ending: Ending, redirect: bool) -> (Release, usize) {
        let t = self.t;
        let fetch_idx = self.fetch.unwrap_or(0);
        // A successful read may set a cleanup flag that the throwing path never writes.
        let initial: BTreeMap<_, _> = t.writes(0..fetch_idx).filter_map(|(_, cell, v)| Some((cell, t.bool_value(v)?))).collect();
        let mut todo: Vec<_> = start.into_iter().map(|cursor| (cursor, initial.clone())).collect();
        let mut seen = BTreeSet::new();
        let mut best = None;
        while let Some((cursor, mut flags)) = todo.pop() {
            if !seen.insert((cursor, flags.clone())) {
                continue;
            }
            let Some(i) = paths.event(cursor) else {
                let next = paths.next(cursor, None);
                if next.is_empty() {
                    best = Some(
                        best.map_or((Release::Abandoned, fetch_idx), |previous| std::cmp::min(previous, (Release::Abandoned, fetch_idx))),
                    );
                } else {
                    todo.extend(next.into_iter().map(|next| (next, flags.clone())));
                }
                continue;
            };
            let e = &t.events[i];
            let mut branch = None;
            let effect = match &e.action {
                Action::Write { cell, value } => {
                    if let Some(flag) = t.bool_value(*value) {
                        flags.insert(*cell, flag);
                    }
                    None
                }
                Action::Branch { value, .. } => {
                    let condition = flags.get(value).copied().or_else(|| self.branch(*value, ending, redirect));
                    let block = &e.flow(t.p).blocks[e.block() as usize];
                    branch = if matches!(block.term, Term::Branch { test: Test::Nullish | Test::Null | Test::Undefined, .. }) {
                        condition.map(|v| !v)
                    } else {
                        condition
                    };
                    if matches!(t.values[t.resolve(*value)],Kind::Field(base,"done") if self.reads.contains(&base)) && branch == Some(true)
                    {
                        Some(Release::Drained)
                    } else {
                        None
                    }
                }
                Action::Call(_) if self.fetch == Some(i) => Some(Release::Abandoned),
                Action::Call(call) => self.effect(i, call),
                Action::Exit(v) if e.depth() == 0 && v.is_some_and(|v| self.transfers(v, i)) => Some(Release::Transferred),
                _ => None,
            };
            let next = paths.next(cursor, branch);
            let release = if let Some(action) = effect {
                action
            } else if next.is_empty() {
                Release::Abandoned
            } else {
                todo.extend(next.into_iter().map(|cursor| (cursor, flags.clone())));
                continue;
            };
            best = Some(best.map_or((release, i), |previous| std::cmp::min(previous, (release, i))));
        }
        best.unwrap_or((Release::Opaque, fetch_idx))
    }

    fn contract(&self, paths: &Paths) -> (Contract, BTreeMap<Option<Ending>, StudySite>) {
        let t = self.t;
        let mut endings = BTreeSet::from([Ending::DrainedOk]);
        let mut redirect = false;
        let start = self.fetch.map_or(0, |f| f + 1);
        for e in &t.events[start..] {
            let Action::Branch { value, .. } = e.action else { continue };
            if self.field(value, "ok") {
                endings.insert(Ending::NonOkStatus);
            }
            if self.field(value, "body") {
                endings.insert(Ending::NoBody);
            }
            if let Kind::Binary(_, a, b) = t.values[t.resolve(value)] {
                if self.field(a, "status") || self.field(b, "status") {
                    if !self.locations.is_empty() {
                        redirect = true;
                    } else {
                        endings.insert(Ending::NonOkStatus);
                    }
                }
                if self.depends(value, &self.lengths) {
                    endings.insert(Ending::OversizeHeader);
                }
                if self.depends(value, &self.reads) {
                    endings.insert(Ending::OversizeChunk);
                }
            }
        }
        let mut sites = BTreeMap::new();
        let mut classify = |ending: Option<Ending>| {
            let (action, i) = self.outcome(paths, ending.unwrap_or(Ending::DrainedOk), ending.is_none());
            sites.insert(ending, t.events[i].site(t.p, "response ownership"));
            action
        };
        let redirect = redirect.then(|| classify(None));
        let endings = endings.into_iter().map(|end| (end, classify(Some(end)))).collect();
        (Contract { redirect, endings }, sites)
    }
}

fn pipelines(p: &Program) -> Vec<PipelineProof> {
    let mut cache = BTreeMap::new();
    let mut out = vec![];
    for (id, parents) in order_flow::callers(p, "fetch") {
        let mut t = Trace::lifecycle(p);
        let run = t.run(id, None, &[]);
        let paths = Paths::new(&t, id);
        for (i, c) in t.calls(run.events.clone()) {
            if !matches!(c.binding, ResolvedTarget::Global { name: "fetch", constructor: false }) {
                continue;
            }
            if c.args.get(1).is_some_and(|&opts| {
                t.property(opts, "method").is_some_and(|m| matches!(t.kind(m), Kind::Text(s) if s.eq_ignore_ascii_case("head")))
            }) {
                continue;
            }
            let r = Response::new(&t, i, c.result);
            if !parents.is_empty() && run.result.is_some_and(|v| r.transfers(v, t.events.len())) {
                continue;
            }
            if t.calls(0..i).any(|(_, caller)| {
                caller.end > i && caller.target.is_some() && !caller.returned.is_some_and(|v| r.transfers(v, caller.end))
            }) {
                continue;
            }
            let (contract, sites) = r.contract(&paths);
            let entry =
                order_flow::site(p, p.calls.functions[id].0, p.function(id).span, format!("pipeline entry `{}`", order_flow::name(p, id)));
            let mut proof = cache.entry(contract.clone()).or_insert_with(|| prove_pipeline(&contract, &entry)).clone();
            proof.entry_name = order_flow::name(p, id).into();
            proof.entry_path = entry.path.clone();
            proof.entry_line = entry.line;
            proof.entry_column = entry.column;
            let mut files = BTreeSet::new();
            let evidence: Vec<_> =
                t.events.iter().filter(|e| files.insert(p.calls.functions[e.id()].0)).map(|e| e.site(p, "pipeline")).collect();
            proof.source_digests = order_flow::digests(p, &evidence);
            for tr in &mut proof.traces {
                for rec in &mut tr.responses {
                    let key = (!rec.is_redirect).then_some(tr.config.ending);
                    if rec.abandoned_at.is_some() {
                        rec.abandoned_at = Some(sites[&key].clone())
                    }
                }
            }
            if let Some((site, _)) = &mut proof.first_opaque {
                *site = entry;
            }
            out.push(proof);
        }
    }
    out
}

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let previous = base.map(pipelines).unwrap_or_default();
    let mut ids = BTreeSet::new();
    pipelines(head)
        .into_iter()
        .map(|proof| {
            let old = previous
                .iter()
                .filter(|b| b.entry_path == proof.entry_path)
                .min_by_key(|b| (b.entry_name != proof.entry_name, b.entry_line.abs_diff(proof.entry_line)));
            build_case(&proof, base.is_some(), old, &mut ids)
        })
        .collect()
}

fn simulate(contract: &Contract, entry: &StudySite, config: TraceConfig) -> TraceResult {
    let mut tr =
        TraceResult { config, responses: vec![], abandoned_count: 0, primary_error_masked: false, opaque_block: None, obligations: vec![] };
    for id in 0..=config.redirects {
        let is_redirect = id < config.redirects;
        let release = if is_redirect { contract.redirect.unwrap() } else { contract.endings[&config.ending] };
        let class = if is_redirect {
            ExitClass::RedirectDiscarded
        } else {
            match config.ending {
                Ending::NonOkStatus => ExitClass::StatusRejected,
                Ending::OversizeHeader => ExitClass::HeaderLimitRejected,
                Ending::OversizeChunk => ExitClass::ChunkLimitRejected,
                _ => ExitClass::EarlyReturnAbandoned,
            }
        };
        let cancel_attempted = matches!(release, Release::Cancel { .. });
        let cancel_rejected = cancel_attempted && config.cancel_outcome == CancelOutcome::Rejects;
        let abandoned = release == Release::Abandoned;
        let state = match release {
            Release::Drained => BodyState::Drained,
            Release::Cancel { .. } if cancel_rejected => BodyState::CancelRejected,
            Release::Cancel { .. } => BodyState::CancelFulfilled,
            Release::Absent => BodyState::AbsentBody,
            Release::Opaque => {
                tr.opaque_block = Some((entry.clone(), "unresolved response ownership transfer".into()));
                BodyState::Unread
            }
            _ => BodyState::Unread,
        };
        let mut events = vec!["fetch fulfilled".into()];
        events.push(match release {
            Release::Transferred => "returned to caller".into(),
            Release::Opaque => "opaque ownership transfer".into(),
            Release::Abandoned => format!("abandoned unread ({})", class.id()),
            _ => state.label().into(),
        });
        if abandoned {
            tr.abandoned_count += 1
        }
        if abandoned
            || !matches!(release, Release::Absent | Release::Opaque | Release::Transferred)
                && matches!(class, ExitClass::RedirectDiscarded | ExitClass::StatusRejected | ExitClass::HeaderLimitRejected)
        {
            tr.obligations.push((class, abandoned));
        }
        tr.responses.push(RespRecord {
            id,
            is_redirect,
            state,
            cancel_attempted,
            cancel_rejected,
            abandoned_at: abandoned.then(|| entry.clone()),
            abandoned_class: abandoned.then_some(class),
            events,
        });
        if cancel_rejected && release == (Release::Cancel { caught: false }) && class != ExitClass::EarlyReturnAbandoned {
            tr.primary_error_masked = true;
            break;
        }
    }
    tr
}

fn prove_pipeline(contract: &Contract, entry: &StudySite) -> PipelineProof {
    let mut traces = vec![];
    let has_redirect_loop = contract.redirect.is_some();
    for redirects in 0..if has_redirect_loop { MAX_RESPONSES } else { 1 } {
        for &ending in contract.endings.keys() {
            for cancel_outcome in [CancelOutcome::Succeeds, CancelOutcome::Rejects] {
                traces.push(simulate(contract, entry, TraceConfig { redirects, ending, cancel_outcome }));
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
        entry_name: String::new(),
        entry_path: entry.path.clone(),
        entry_line: entry.line,
        entry_column: entry.column,
        has_redirect_loop,
        source_digests: vec![],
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

    let redirect_bound = if proof.has_redirect_loop { "0..=3 redirects (up to 4 response identities)" } else { "0 redirects" };
    let scope = format!("{redirect_bound} · {} traces", proof.traces_total);
    let coverage = format!(
        "bounded exhaustive across {} traces ({} obligations checked, max {} responses)",
        proof.traces_total, proof.obligations_required, MAX_RESPONSES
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
        source_digests: proof.source_digests.clone(),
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
