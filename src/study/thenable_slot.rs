//! Pure-Rust Bounded Thenable-Admission Safety Prover (`thenable-slot-release`).
//!
//! Explores the exact finite schedule domain:
//! - capacities `C = 1..=3`,
//! - queued job sequences of length `1..=4` over 6 job classes (synchronous value, synchronous
//!   throw, native fulfilling `Promise`, native rejecting `Promise`, structural fulfilling
//!   thenable `{ then }`, structural rejecting thenable `{ then }`),
//! - 2 settlement policies (oldest-first, newest-first),
//!
//! totaling `3 × 2 × (6 + 36 + 216 + 1,296) = 9,324` schedules (`3,108` per capacity).
//!
//! Reports:
//! - `StudyStatus::Witness` with the shortest over-admission witness (ordered by starts, capacity,
//!   and job class) whenever a job starts while `pending_unfinished >= capacity`,
//! - `StudyStatus::ExhaustiveWithinScope` when all `9,324` schedules satisfy `pending < capacity`
//!   at every job start,
//! - `StudyStatus::Unknown` on soundness blockers (silent in default CLI).

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MAX_CAPACITY: usize = 3;
pub const MAX_JOBS: usize = 4;
pub const NUM_JOB_CLASSES: usize = 6;
pub const SCHEDULES_PER_CAPACITY: usize = 3_108;
pub const TOTAL_SCHEDULES: usize = 9_324;
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SlotRetentionPolicy {
    /// Normalizes every returned value via `Promise.resolve(...)`, structural `.then` check,
    /// or `await` + `finally`, holding the slot for both native promises and structural thenables.
    NormalizeAll,
    /// Guards slot retention with `result instanceof Promise` and decrements the active counter
    /// in the fallback branch, releasing the slot early on any structural thenable (`{ then }`).
    InstanceOfPromiseOnly,
    /// Drops the thunk return value (e.g. `Promise.resolve(void next.thunk())`) or decrements the
    /// active counter before assimilating the returned promise/thenable.
    DropResultBeforeAssimilation,
}

impl SlotRetentionPolicy {
    pub const fn label(self) -> &'static str {
        match self {
            Self::NormalizeAll => "Promise.resolve / structural thenable assimilation",
            Self::InstanceOfPromiseOnly => "instanceof Promise guard with early else-branch release",
            Self::DropResultBeforeAssimilation => "dropped thunk return value / early release before assimilation",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThenableSlotDispatcherIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub retention_policy: SlotRetentionPolicy,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Finite Schedule Domain & Witness Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum JobClass {
    SyncValue = 0,
    SyncThrow = 1,
    FulfillingNativePromise = 2,
    RejectingNativePromise = 3,
    FulfillingThenable = 4,
    RejectingThenable = 5,
}

impl JobClass {
    pub const ALL: [Self; NUM_JOB_CLASSES] = [
        Self::SyncValue,
        Self::SyncThrow,
        Self::FulfillingNativePromise,
        Self::RejectingNativePromise,
        Self::FulfillingThenable,
        Self::RejectingThenable,
    ];

    pub const fn from_index(idx: usize) -> Self {
        Self::ALL[idx]
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::SyncValue => "SyncValue",
            Self::SyncThrow => "SyncThrow",
            Self::FulfillingNativePromise => "FulfillingNativePromise",
            Self::RejectingNativePromise => "RejectingNativePromise",
            Self::FulfillingThenable => "FulfillingThenable",
            Self::RejectingThenable => "RejectingThenable",
        }
    }

    pub const fn is_async_pending(self) -> bool {
        !matches!(self, Self::SyncValue | Self::SyncThrow)
    }

    pub const fn is_native_promise(self) -> bool {
        matches!(self, Self::FulfillingNativePromise | Self::RejectingNativePromise)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SettlementPolicy {
    OldestFirst = 0,
    NewestFirst = 1,
}

impl SettlementPolicy {
    pub const ALL: [Self; 2] = [Self::OldestFirst, Self::NewestFirst];

    pub const fn label(self) -> &'static str {
        match self {
            Self::OldestFirst => "oldest-first",
            Self::NewestFirst => "newest-first",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThenableSlotWitness {
    pub capacity: usize,
    pub starts: usize,
    pub jobs: Vec<JobClass>,
    pub policy: SettlementPolicy,
    pub pending_at_violation: usize,
    pub active_at_violation: usize,
    pub trace: Vec<String>,
}

impl ThenableSlotWitness {
    fn sort_key(&self) -> (usize, usize, usize, &[JobClass], SettlementPolicy) {
        (self.starts, self.capacity, self.jobs.len(), self.jobs.as_slice(), self.policy)
    }

    pub fn summary_line(&self) -> String {
        let jobs: Vec<&str> = self.jobs.iter().map(|j| j.label()).collect();
        format!(
            "C={}, jobs=[{}], settlement={} -> job #{} starts with {} pending >= capacity {} (counter active={})",
            self.capacity,
            jobs.join(", "),
            self.policy.label(),
            self.starts,
            self.pending_at_violation,
            self.capacity,
            self.active_at_violation,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThenableSlotProof {
    pub total_schedules: usize,
    pub over_admission_schedules: usize,
    pub per_capacity_total: [usize; MAX_CAPACITY],
    pub per_capacity_failures: [usize; MAX_CAPACITY],
    pub per_length_failures: [usize; MAX_JOBS],
    pub shortest_witness: Option<ThenableSlotWitness>,
}

// ---------------------------------------------------------------------------
// Exact Bounded Admission-Safety Explorer
// ---------------------------------------------------------------------------

type Cache = BTreeMap<SlotRetentionPolicy, ThenableSlotProof>;

fn cached(cache: &mut Cache, dispatcher: &ThenableSlotDispatcherIr) -> Result<ThenableSlotProof, String> {
    if let Some(reason) = dispatcher.unknown_reasons.first() {
        return Err(reason.clone());
    }
    Ok(cache.entry(dispatcher.retention_policy).or_insert_with(|| prove_policy(dispatcher.retention_policy)).clone())
}

/// Evaluates all `9,324` schedules (`C = 1..=3`, word lengths `1..=4`, 6 job classes,
/// 2 settlement policies) for `policy`.
pub fn prove_policy(policy: SlotRetentionPolicy) -> ThenableSlotProof {
    let mut proof = ThenableSlotProof {
        total_schedules: 0,
        over_admission_schedules: 0,
        per_capacity_total: [0; MAX_CAPACITY],
        per_capacity_failures: [0; MAX_CAPACITY],
        per_length_failures: [0; MAX_JOBS],
        shortest_witness: None,
    };

    let mut jobs = Vec::with_capacity(MAX_JOBS);
    let mut pending = Vec::with_capacity(MAX_JOBS);

    for size in 1..=MAX_JOBS {
        let word_count = NUM_JOB_CLASSES.pow(size as u32);
        for cap in 1..=MAX_CAPACITY {
            for mut code in 0..word_count {
                jobs.clear();
                jobs.resize(size, JobClass::SyncValue);
                for slot in jobs.iter_mut().rev() {
                    *slot = JobClass::from_index(code % NUM_JOB_CLASSES);
                    code /= NUM_JOB_CLASSES;
                }

                for settle in SettlementPolicy::ALL {
                    proof.total_schedules += 1;
                    proof.per_capacity_total[cap - 1] += 1;

                    if let Some((starts, pending_now, active_now)) = simulate_schedule(cap, &jobs, settle, policy, &mut pending) {
                        proof.over_admission_schedules += 1;
                        proof.per_capacity_failures[cap - 1] += 1;
                        proof.per_length_failures[size - 1] += 1;

                        let candidate_key = (starts, cap, size, jobs.as_slice(), settle);
                        let is_better = proof.shortest_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key());
                        if is_better {
                            proof.shortest_witness = Some(ThenableSlotWitness {
                                capacity: cap,
                                starts,
                                jobs: jobs.clone(),
                                policy: settle,
                                pending_at_violation: pending_now,
                                active_at_violation: active_now,
                                trace: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
    }

    if let Some(ref mut w) = proof.shortest_witness {
        w.trace = replay_witness_trace(w.capacity, &w.jobs, w.policy, policy);
    }

    proof
}

/// Returns `Some((starts, pending_unfinished, active_counter))` on the first over-admission start
/// where `pending_unfinished >= cap`, or `None` if capacity holds throughout the schedule.
fn simulate_schedule(
    cap: usize,
    jobs: &[JobClass],
    settle: SettlementPolicy,
    policy: SlotRetentionPolicy,
    pending: &mut Vec<bool>,
) -> Option<(usize, usize, usize)> {
    pending.clear();
    let mut active = 0usize;
    let mut pos = 0usize;

    while pos < jobs.len() {
        if active == cap {
            let idx = match settle {
                SettlementPolicy::OldestFirst => 0,
                SettlementPolicy::NewestFirst => pending.len() - 1,
            };
            if pending.remove(idx) {
                active -= 1;
            }
            continue;
        }

        let job = jobs[pos];
        pos += 1;

        if pending.len() >= cap {
            return Some((pos, pending.len(), active));
        }

        if job.is_async_pending() {
            let retains_slot = match policy {
                SlotRetentionPolicy::NormalizeAll => true,
                SlotRetentionPolicy::InstanceOfPromiseOnly => job.is_native_promise(),
                SlotRetentionPolicy::DropResultBeforeAssimilation => false,
            };
            if retains_slot {
                active += 1;
            }
            pending.push(retains_slot);
        }
    }

    None
}

fn replay_witness_trace(cap: usize, jobs: &[JobClass], settle: SettlementPolicy, policy: SlotRetentionPolicy) -> Vec<String> {
    let mut trace = vec![format!("Start semaphore with capacity={cap}, active=0, pending=0, settlement={}", settle.label())];
    let mut pending: Vec<(char, JobClass, bool)> = Vec::new();
    let mut active = 0usize;
    let mut pos = 0usize;

    while pos < jobs.len() {
        if active == cap {
            let idx = match settle {
                SettlementPolicy::OldestFirst => 0,
                SettlementPolicy::NewestFirst => pending.len() - 1,
            };
            let (label, class, kept) = pending.remove(idx);
            if kept {
                active -= 1;
            }
            trace.push(format!("Settle job {label} ({}) -> active={active}, pending={}", class.label(), pending.len()));
            continue;
        }

        let job = jobs[pos];
        let label = (b'A' + (pos as u8)) as char;
        pos += 1;

        if pending.len() >= cap {
            let unfinished: Vec<String> = pending.iter().map(|(l, c, _)| format!("{l}({})", c.label())).collect();
            trace.push(format!(
                "Over-admission: job {label} ({}) starts while {} job(s) [{}] are still pending >= capacity {cap} (semaphore active={active})",
                job.label(),
                pending.len(),
                unfinished.join(", "),
            ));
            break;
        }

        if job.is_async_pending() {
            let retains_slot = match policy {
                SlotRetentionPolicy::NormalizeAll => true,
                SlotRetentionPolicy::InstanceOfPromiseOnly => job.is_native_promise(),
                SlotRetentionPolicy::DropResultBeforeAssimilation => false,
            };
            if retains_slot {
                active += 1;
                pending.push((label, job, true));
                trace.push(format!("Start job {label} ({}) -> slot retained (active={active}, pending={})", job.label(), pending.len()));
            } else {
                pending.push((label, job, false));
                trace.push(format!(
                    "Start job {label} ({}) -> slot released early (active={active}, pending={})",
                    job.label(),
                    pending.len()
                ));
            }
        } else {
            trace.push(format!(
                "Start job {label} ({}) -> completes synchronously (active={active}, pending={})",
                job.label(),
                pending.len()
            ));
        }
    }

    trace
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

fn format_usize(n: usize) -> String {
    let s = n.to_string();
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, &b) in bytes.iter().enumerate() {
        if idx > 0 && (bytes.len() - idx).is_multiple_of(3) {
            out.push(',');
        }
        out.push(b as char);
    }
    out
}

fn build_case(
    cache: &mut Cache,
    dispatcher: &ThenableSlotDispatcherIr,
    base_dispatcher: Option<&ThenableSlotDispatcherIr>,
    id: String,
) -> StudyCase {
    let scope = format!(
        "capacities C = 1..={MAX_CAPACITY}, queued job sequences of length 1..={MAX_JOBS} over {NUM_JOB_CLASSES} job classes (sync value, sync throw, native fulfilling/rejecting Promise, structural fulfilling/rejecting thenable) × 2 settlement policies = {} schedules ({} per capacity)",
        format_usize(TOTAL_SCHEDULES),
        format_usize(SCHEDULES_PER_CAPACITY),
    );
    let assumptions = vec![
        "standard ECMAScript Promise, instanceof Promise, and Promise.resolve thenable assimilation semantics hold (unshadowed Promise, no custom Symbol.hasInstance)".to_string(),
        "admission API accepts PromiseLike<T> / structural thenable results and FIFO queue serves waiting entries in arrival order".to_string(),
        "each async job remains pending until external settlement; synchronous values and synchronous throws finish before the next dispatch".to_string(),
    ];
    let sites: Vec<StudySite> = dispatcher.sites.clone();

    let base_proof = base_dispatcher.and_then(|bd| cached(cache, bd).ok());

    match cached(cache, dispatcher) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "retention_policy": dispatcher.retention_policy.label(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "thenable-slot".to_string(),
                id,
                title: format!("{} ({})", dispatcher.name, dispatcher.path),
                headline: format!("`{}` could not be proved within scope: {reason}", dispatcher.name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: dispatcher.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("retention_policy".to_string(), dispatcher.retention_policy.label().to_string()),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: format!("0 / {} schedules evaluated (soundness blocker)", format_usize(TOTAL_SCHEDULES)),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("schedules".to_string(), format_usize(proof.total_schedules)),
                ("over_admissions".to_string(), format_usize(proof.over_admission_schedules)),
                (
                    "cap_1_failures".to_string(),
                    format!("{} / {}", format_usize(proof.per_capacity_failures[0]), format_usize(proof.per_capacity_total[0])),
                ),
                (
                    "cap_2_failures".to_string(),
                    format!("{} / {}", format_usize(proof.per_capacity_failures[1]), format_usize(proof.per_capacity_total[1])),
                ),
                (
                    "cap_3_failures".to_string(),
                    format!("{} / {}", format_usize(proof.per_capacity_failures[2]), format_usize(proof.per_capacity_total[2])),
                ),
                ("retention_policy".to_string(), dispatcher.retention_policy.label().to_string()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} over-admissions (C=1 {} -> {}, C=2 {} -> {}, C=3 {} -> {})",
                    format_usize(bp.over_admission_schedules),
                    format_usize(bp.total_schedules),
                    format_usize(proof.over_admission_schedules),
                    format_usize(proof.total_schedules),
                    format_usize(bp.per_capacity_failures[0]),
                    format_usize(proof.per_capacity_failures[0]),
                    format_usize(bp.per_capacity_failures[1]),
                    format_usize(proof.per_capacity_failures[1]),
                    format_usize(bp.per_capacity_failures[2]),
                    format_usize(proof.per_capacity_failures[2]),
                );
                summary_metrics.push((
                    "base_over_admissions".to_string(),
                    format!("{} / {}", format_usize(bp.over_admission_schedules), format_usize(bp.total_schedules)),
                ));
                serde_json::json!({
                    "base_over_admissions": bp.over_admission_schedules,
                    "head_over_admissions": proof.over_admission_schedules,
                    "base_per_capacity": bp.per_capacity_failures,
                    "head_per_capacity": proof.per_capacity_failures,
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line();
                let headline = format!(
                    "`{}` releases its concurrency slot early on pending thenables ({} / {} over-admission schedules: C=1 {}/{}, C=2 {}/{}, C=3 {}/{})",
                    dispatcher.name,
                    format_usize(proof.over_admission_schedules),
                    format_usize(proof.total_schedules),
                    format_usize(proof.per_capacity_failures[0]),
                    format_usize(proof.per_capacity_total[0]),
                    format_usize(proof.per_capacity_failures[1]),
                    format_usize(proof.per_capacity_total[1]),
                    format_usize(proof.per_capacity_failures[2]),
                    format_usize(proof.per_capacity_total[2]),
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!("Retention policy: {}", dispatcher.retention_policy.label()));
                observations.push(w.trace.join(" -> "));

                let job_labels: Vec<&str> = w.jobs.iter().map(|j| j.label()).collect();
                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", dispatcher.retention_policy.label()),
                        summary: format!(
                            "{} / {} schedules exceed capacity (C=1 {}, C=2 {}, C=3 {})",
                            format_usize(proof.over_admission_schedules),
                            format_usize(proof.total_schedules),
                            format_usize(proof.per_capacity_failures[0]),
                            format_usize(proof.per_capacity_failures[1]),
                            format_usize(proof.per_capacity_failures[2]),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "promise-resolve".to_string(),
                        label: "Normalize result with Promise.resolve(next.thunk())".to_string(),
                        summary: format!(
                            "0 / {} over-admissions (0 across C=1..=3): Promise.resolve assimilates structural thenables and holds the slot until fulfill or reject settles",
                            format_usize(proof.total_schedules),
                        ),
                        outcome: vec![format!(
                            "C={}, jobs=[{}] -> job #{} waits until job A's thenable settles (pending never exceeds {})",
                            w.capacity,
                            job_labels.join(", "),
                            w.starts,
                            w.capacity,
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "retention_policy": dispatcher.retention_policy.label(),
                    "total_schedules": proof.total_schedules,
                    "over_admission_schedules": proof.over_admission_schedules,
                    "per_capacity_total": proof.per_capacity_total,
                    "per_capacity_failures": proof.per_capacity_failures,
                    "per_length_failures": proof.per_length_failures,
                    "witness": {
                        "capacity": w.capacity,
                        "starts": w.starts,
                        "jobs": job_labels,
                        "policy": w.policy.label(),
                        "pending_at_violation": w.pending_at_violation,
                        "active_at_violation": w.active_at_violation,
                        "trace": w.trace,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "thenable-slot".to_string(),
                    id,
                    title: format!("{} ({})", dispatcher.name, dispatcher.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: dispatcher.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} schedules exceed capacity (C=1 {}/{}, C=2 {}/{}, C=3 {}/{})",
                        format_usize(proof.over_admission_schedules),
                        format_usize(proof.total_schedules),
                        format_usize(proof.per_capacity_failures[0]),
                        format_usize(proof.per_capacity_total[0]),
                        format_usize(proof.per_capacity_failures[1]),
                        format_usize(proof.per_capacity_total[1]),
                        format_usize(proof.per_capacity_failures[2]),
                        format_usize(proof.per_capacity_total[2]),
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
                    "Retention policy: {} — capacity bound holds across all {} schedules",
                    dispatcher.retention_policy.label(),
                    format_usize(proof.total_schedules),
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "retention_policy": dispatcher.retention_policy.label(),
                    "total_schedules": proof.total_schedules,
                    "over_admission_schedules": 0usize,
                    "per_capacity_total": proof.per_capacity_total,
                    "per_capacity_failures": [0usize, 0, 0],
                    "per_length_failures": [0usize, 0, 0, 0],
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "thenable-slot".to_string(),
                    id,
                    title: format!("{} ({})", dispatcher.name, dispatcher.path),
                    headline: format!(
                        "`{}` preserves concurrency capacity across all {} schedules (0 over-admissions across C=1..=3)",
                        dispatcher.name,
                        format_usize(proof.total_schedules),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: dispatcher.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {} schedules exceed capacity (0 across C=1..=3)", format_usize(proof.total_schedules),),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the bounded thenable-admission safety prover over `program` (with optional `before`
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = value_flow::dispatchers(program);
    let base_map: BTreeMap<(String, String), ThenableSlotDispatcherIr> = before
        .map(value_flow::dispatchers)
        .map(|ir| ir.into_iter().map(|d| ((d.path.clone(), d.name.clone()), d)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for dispatcher in &head_ir {
        let base_id = format!("thenable-slot:{}:{}", dispatcher.path, dispatcher.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = dispatcher.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_dispatcher = base_map.get(&(dispatcher.path.clone(), dispatcher.name.clone()));
        cases.push(build_case(&mut cache, dispatcher, base_dispatcher, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_match_microsoft_jsonrpc_parent_fix_and_drop_result_mutation() {
        // 1. Microsoft JSON-RPC parent (`result instanceof Promise` with early else-branch release).
        let parent = prove_policy(SlotRetentionPolicy::InstanceOfPromiseOnly);
        assert_eq!(parent.total_schedules, 9_324);
        assert_eq!(parent.per_capacity_total, [3_108, 3_108, 3_108]);
        assert_eq!(parent.over_admission_schedules, 4_440);
        assert_eq!(parent.per_capacity_failures, [2_088, 1_680, 672]);
        assert_eq!(parent.per_length_failures, [0, 24, 384, 4_032]);
        let pw = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.capacity, 1);
        assert_eq!(pw.starts, 2);
        assert_eq!(pw.jobs, vec![JobClass::FulfillingThenable, JobClass::SyncValue]);
        assert_eq!(pw.policy, SettlementPolicy::OldestFirst);
        assert_eq!(pw.pending_at_violation, 1);
        assert_eq!(pw.active_at_violation, 0);

        // 2. Fix (`Promise.resolve(result)` / structural thenable check).
        let fixed = prove_policy(SlotRetentionPolicy::NormalizeAll);
        assert_eq!(fixed.total_schedules, 9_324);
        assert_eq!(fixed.over_admission_schedules, 0);
        assert_eq!(fixed.per_capacity_failures, [0, 0, 0]);
        assert_eq!(fixed.per_length_failures, [0, 0, 0, 0]);
        assert!(fixed.shortest_witness.is_none());

        // 3. Broken `void` / drop-result mutation (`Promise.resolve(void next.thunk())`).
        let dropped = prove_policy(SlotRetentionPolicy::DropResultBeforeAssimilation);
        assert_eq!(dropped.total_schedules, 9_324);
        assert_eq!(dropped.over_admission_schedules, 5_808);
        assert_eq!(dropped.per_capacity_failures, [2_928, 2_112, 768]);
        let dw = dropped.shortest_witness.as_ref().unwrap();
        assert_eq!(dw.capacity, 1);
        assert_eq!(dw.starts, 2);
        assert_eq!(dw.jobs, vec![JobClass::FulfillingNativePromise, JobClass::SyncValue]);
    }
}
