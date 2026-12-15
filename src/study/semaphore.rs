//! Pure-Rust Bounded Permit-Fragmentation Deadlock Prover (`fragmented-permit-deadlock`).
//!
//! Operates 100% on the parser-free `SemaphoreProgramIr` produced by `src/front/study_semaphore.rs`.
//! Explores every finite release history over capacities `C = 1..=5`, `1..=4` distinct-partition
//! single-step jobs requesting `1..=C`, and all `2^(C-1)` ordered positive-batch release
//! compositions (`1,274` whole-release + `14,470` split-release = `15,744` histories, capped at
//! `20,000`), verifying permit conservation at every grant step and reporting:
//! - `StudyStatus::Witness` with the shortest reproducible deadlock trace when permits fragment
//!   across waiting partitions (`pending == 0`, no runnable job, `>= 1` unfinished waiter),
//! - `StudyStatus::ExhaustiveWithinScope` when all `15,744` histories restore full capacity `C`,
//! - `StudyStatus::Unknown` on extraction or soundness blockers (silent in default CLI).

use crate::front::study_semaphore::{self, GrantMode, PartialRetention, QueueOrder, RotationMode, SemaphorePoolIr, SemaphoreSite};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MAX_CAPACITY: usize = 5;
pub const MAX_PARTITIONS: usize = 4;
pub const MAX_HISTORIES: usize = 20_000;
const MAX_CASES: usize = 64;

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphoreWitness {
    pub capacity: usize,
    pub requests: Vec<usize>,
    pub releases: Vec<usize>,
    pub residual: Vec<usize>,
    pub trace: Vec<String>,
}

impl SemaphoreWitness {
    fn sort_key(&self) -> (usize, usize, usize, usize, &[usize], &[usize]) {
        (
            self.releases.len(),
            self.requests.iter().sum(),
            self.capacity,
            self.requests.len(),
            self.requests.as_slice(),
            self.releases.as_slice(),
        )
    }

    pub fn summary_line(&self) -> String {
        format!(
            "C={}, requests={:?}, releases={:?} -> deadlock (pending=0, residual={:?})",
            self.capacity, self.requests, self.releases, self.residual
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphoreProof {
    pub total_histories: usize,
    pub deadlock_histories: usize,
    pub whole_total: usize,
    pub whole_deadlocks: usize,
    pub split_total: usize,
    pub split_deadlocks: usize,
    pub shortest_witness: Option<SemaphoreWitness>,
}

impl SemaphoreProof {
    pub fn has_deadlock(&self) -> bool {
        self.deadlock_histories > 0
    }
}

// ---------------------------------------------------------------------------
// Exact Bounded Permit-Fragmentation Explorer
// ---------------------------------------------------------------------------

/// Runs the exact finite permit-fragmentation proof for one extracted semaphore policy.
pub fn prove_pool(pool: &SemaphorePoolIr) -> Result<SemaphoreProof, String> {
    if let Some(reason) = pool.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if let QueueOrder::Unresolved { reason } = &pool.queue_order {
        return Err(format!("unresolved queue ordering: {reason}"));
    }
    prove_policy(pool.grant_mode, pool.partial_retention, pool.rotation_mode)
}

/// Pure policy prover over capacities `1..=5`, `1..=4` partitions, and all `2^(C-1)` ordered
/// positive-batch release compositions (`15,744` histories total).
pub fn prove_policy(
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
) -> Result<SemaphoreProof, String> {
    let mut proof = SemaphoreProof {
        total_histories: 0,
        deadlock_histories: 0,
        whole_total: 0,
        whole_deadlocks: 0,
        split_total: 0,
        split_deadlocks: 0,
        shortest_witness: None,
    };

    let mut req = Vec::with_capacity(MAX_PARTITIONS);
    let mut pieces = Vec::with_capacity(MAX_CAPACITY);
    let mut left = Vec::with_capacity(MAX_PARTITIONS);

    for cap in 1..=MAX_CAPACITY {
        let num_masks = 1usize << (cap - 1);
        for n in 1..=MAX_PARTITIONS {
            let word_count = cap.pow(n as u32);
            for mut code in 0..word_count {
                req.clear();
                req.resize(n, 0);
                for slot in req.iter_mut().rev() {
                    *slot = (code % cap) + 1;
                    code /= cap;
                }
                let max_grants: usize = req.iter().sum();

                for mask in 0..num_masks {
                    proof.total_histories += 1;
                    if proof.total_histories > MAX_HISTORIES {
                        return Err(format!("history search exceeded bound of {MAX_HISTORIES} histories"));
                    }

                    pieces.clear();
                    let mut prev = 0usize;
                    for k in 1..=cap {
                        if k == cap || (mask & (1usize << (k - 1))) != 0 {
                            pieces.push(k - prev);
                            prev = k;
                        }
                    }

                    let deadlocked =
                        simulate_history(cap, &req, &pieces, max_grants, grant_mode, partial_retention, rotation_mode, &mut left)?;

                    if mask == 0 {
                        proof.whole_total += 1;
                        if deadlocked {
                            proof.whole_deadlocks += 1;
                        }
                    } else {
                        proof.split_total += 1;
                        if deadlocked {
                            proof.split_deadlocks += 1;
                        }
                    }

                    if deadlocked {
                        proof.deadlock_histories += 1;
                        let candidate_key = (pieces.len(), max_grants, cap, n, req.as_slice(), pieces.as_slice());
                        let is_better = proof.shortest_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key());
                        if is_better {
                            proof.shortest_witness = Some(SemaphoreWitness {
                                capacity: cap,
                                requests: req.clone(),
                                releases: pieces.clone(),
                                residual: left.clone(),
                                trace: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
    }

    if let Some(ref mut w) = proof.shortest_witness {
        w.trace = replay_witness_trace(w.capacity, &w.requests, &w.releases, grant_mode, partial_retention, rotation_mode);
    }

    Ok(proof)
}

#[allow(clippy::too_many_arguments)]
fn simulate_history(
    cap: usize,
    req: &[usize],
    pieces: &[usize],
    max_grants: usize,
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
    left: &mut Vec<usize>,
) -> Result<bool, String> {
    let n = req.len();
    left.clear();
    left.extend_from_slice(req);

    let mut next = 0usize;
    let mut partial: Option<usize> = None;
    let mut pending = 0usize;
    let mut supplied = 0usize;
    let mut grant_steps = 0usize;

    for &batch in pieces {
        supplied += batch;
        pending += batch;

        while pending > 0 && left.iter().any(|&x| x > 0) {
            grant_steps += 1;
            if grant_steps > max_grants {
                return Err("allocator exceeded maximum grant step bound".to_string());
            }

            let idx = match rotation_mode {
                RotationMode::FifoHead => left.iter().position(|&x| x > 0).ok_or_else(|| "no live waiter".to_string())?,
                RotationMode::RoundRobin => match partial.take() {
                    Some(i) if left[i] > 0 => i,
                    _ => {
                        let mut scanned = 0usize;
                        while left[next] == 0 {
                            next = (next + 1) % n;
                            scanned += 1;
                            if scanned > n {
                                return Err("iterator scan failed to find live partition".to_string());
                            }
                        }
                        let i = next;
                        next = (i + 1) % n;
                        i
                    }
                },
            };

            let grant = match grant_mode {
                GrantMode::BulkMin => pending.min(left[idx]),
                GrantMode::UnitByUnit => 1,
            };
            left[idx] -= grant;
            pending -= grant;

            if left[idx] == 0 {
                // Resumed job runs synchronously and returns its full request through scoped release.
                pending += req[idx];
            } else if partial_retention == PartialRetention::Sticky {
                partial = Some(idx);
            }

            // Permit conservation check at every grant step.
            let reserved: usize = left.iter().zip(req).map(|(&l, &r)| if l == 0 { 0 } else { r - l }).sum();
            if pending + reserved != supplied {
                return Err(format!("permit conservation violated: pending({pending}) + reserved({reserved}) != supplied({supplied})"));
            }
        }
    }

    let deadlocked = left.iter().any(|&x| x > 0);
    let expected_pending = if deadlocked { 0 } else { cap };
    if pending != expected_pending {
        return Err(format!("terminal permit balance mismatch: pending={pending}, expected={expected_pending} (deadlocked={deadlocked})"));
    }
    Ok(deadlocked)
}

fn replay_witness_trace(
    cap: usize,
    req: &[usize],
    pieces: &[usize],
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
) -> Vec<String> {
    let n = req.len();
    let mut left = req.to_vec();
    let mut next = 0usize;
    let mut partial: Option<usize> = None;
    let mut pending = 0usize;
    let mut trace = vec![format!("Start saturated (capacity={cap}, available=0) with {n} waiting partitions requesting {req:?}")];

    for (batch_idx, &batch) in pieces.iter().enumerate() {
        pending += batch;
        trace.push(format!("Release #{}: +{batch} permit(s) -> pending={pending}", batch_idx + 1));

        while pending > 0 && left.iter().any(|&x| x > 0) {
            let idx = match rotation_mode {
                RotationMode::FifoHead => left.iter().position(|&x| x > 0).unwrap(),
                RotationMode::RoundRobin => match partial.take() {
                    Some(i) if left[i] > 0 => i,
                    _ => {
                        while left[next] == 0 {
                            next = (next + 1) % n;
                        }
                        let i = next;
                        next = (i + 1) % n;
                        i
                    }
                },
            };

            let grant = match grant_mode {
                GrantMode::BulkMin => pending.min(left[idx]),
                GrantMode::UnitByUnit => 1,
            };
            left[idx] -= grant;
            pending -= grant;

            let label = (b'A' + (idx as u8)) as char;
            if left[idx] == 0 {
                pending += req[idx];
                trace.push(format!(
                    "Grant {grant} to partition {label} -> residual=0, resumes and releases {}, pending={pending}",
                    req[idx]
                ));
            } else {
                let held = req[idx] - left[idx];
                if partial_retention == PartialRetention::Sticky {
                    partial = Some(idx);
                    trace.push(format!(
                        "Grant {grant} to partition {label} (held={held}/{}, residual={}) -> retained as partial owner, pending={pending}",
                        req[idx], left[idx]
                    ));
                } else {
                    trace.push(format!(
                        "Grant {grant} to partition {label} (held={held}/{}, residual={}) -> partial owner not retained, pending={pending}",
                        req[idx], left[idx]
                    ));
                }
            }
        }
    }

    trace.push(format!(
        "Deadlock: pending=0, no runnable waiter, unfinished residuals={left:?} (every permit is held in partial reservations)"
    ));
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

fn to_study_site(site: &SemaphoreSite) -> StudySite {
    StudySite { path: site.path.clone(), line: site.line, column: site.column, label: site.label.clone(), excerpt: site.excerpt.clone() }
}

fn build_case(pool: &SemaphorePoolIr, base_pool: Option<&SemaphorePoolIr>, id: String) -> StudyCase {
    let scope = format!(
        "capacities C = 1..={MAX_CAPACITY}, 1..={MAX_PARTITIONS} distinct-partition single-step jobs requesting 1..=C, all 2^(C-1) ordered positive-batch release compositions (1,274 whole-release + 14,470 split-release = 15,744 histories, cap {MAX_HISTORIES})"
    );
    let assumptions = vec![
        "pool starts saturated (holder holds all C permits) with 1..=4 waiters queued in distinct partitions".to_string(),
        "backing partition container iterates deterministically in insertion order (ECMAScript Map / verified Map delegation)".to_string(),
        "a resumed waiter completes synchronously and releases its full request back into the allocator balance".to_string(),
        "no interruption, external wake source, dynamic capacity resizing, or fractional permit grant occurs".to_string(),
    ];
    let sites: Vec<StudySite> = pool.sites.iter().map(to_study_site).collect();

    let base_proof = base_pool.and_then(|bp| prove_pool(bp).ok());

    match prove_pool(pool) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "grant_mode": pool.grant_mode.label(),
                "partial_retention": pool.partial_retention.label(),
                "rotation_mode": pool.rotation_mode.label(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "semaphore".to_string(),
                id,
                title: format!("{} ({})", pool.pool_name, pool.path),
                headline: format!("`{}` could not be proved within scope: {reason}", pool.pool_name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: pool.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("policy".to_string(), format!("{}, {}", pool.grant_mode.label(), pool.partial_retention.label())),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: "0 / 15,744 histories evaluated (soundness blocker)".to_string(),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("histories".to_string(), format_usize(proof.total_histories)),
                ("deadlocks".to_string(), format_usize(proof.deadlock_histories)),
                (
                    "whole_release_deadlocks".to_string(),
                    format!("{} / {}", format_usize(proof.whole_deadlocks), format_usize(proof.whole_total)),
                ),
                (
                    "split_release_deadlocks".to_string(),
                    format!("{} / {}", format_usize(proof.split_deadlocks), format_usize(proof.split_total)),
                ),
                ("grant_mode".to_string(), pool.grant_mode.label().to_string()),
                ("partial_retention".to_string(), pool.partial_retention.label().to_string()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} deadlocks (whole {} -> {}, split {} -> {})",
                    format_usize(bp.deadlock_histories),
                    format_usize(bp.total_histories),
                    format_usize(proof.deadlock_histories),
                    format_usize(proof.total_histories),
                    format_usize(bp.whole_deadlocks),
                    format_usize(proof.whole_deadlocks),
                    format_usize(bp.split_deadlocks),
                    format_usize(proof.split_deadlocks),
                );
                summary_metrics.push((
                    "base_deadlocks".to_string(),
                    format!("{} / {}", format_usize(bp.deadlock_histories), format_usize(bp.total_histories)),
                ));
                serde_json::json!({
                    "base_deadlocks": bp.deadlock_histories,
                    "head_deadlocks": proof.deadlock_histories,
                    "base_whole_deadlocks": bp.whole_deadlocks,
                    "head_whole_deadlocks": proof.whole_deadlocks,
                    "base_split_deadlocks": bp.split_deadlocks,
                    "head_split_deadlocks": proof.split_deadlocks,
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line();
                let headline = format!(
                    "`{}` fragments permits across waiting partitions ({} / {} histories deadlock: {} / {} whole-release, {} / {} split-release)",
                    pool.pool_name,
                    format_usize(proof.deadlock_histories),
                    format_usize(proof.total_histories),
                    format_usize(proof.whole_deadlocks),
                    format_usize(proof.whole_total),
                    format_usize(proof.split_deadlocks),
                    format_usize(proof.split_total),
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Policy: {}, {}, {}",
                    pool.grant_mode.label(),
                    pool.partial_retention.label(),
                    pool.rotation_mode.label(),
                ));
                observations.push(w.trace.join(" -> "));

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({}, {})", pool.grant_mode.label(), pool.partial_retention.label()),
                        summary: format!(
                            "{} / {} release histories deadlock ({} whole, {} split)",
                            format_usize(proof.deadlock_histories),
                            format_usize(proof.total_histories),
                            format_usize(proof.whole_deadlocks),
                            format_usize(proof.split_deadlocks),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "bulk-sticky-partial".to_string(),
                        label: "Bulk Math.min(need, pending) grant with sticky partial owner".to_string(),
                        summary: format!(
                            "0 / {} deadlocks (0 whole, 0 split): grant Math.min(waiter.permits, pending), retain an unfinished waiter in a partial slot across split releases, and clear it on completion/cleanup",
                            format_usize(proof.total_histories),
                        ),
                        outcome: vec![format!(
                            "C={}, requests={:?}, releases={:?} -> all waiters complete and restore capacity {}",
                            w.capacity, w.requests, w.releases, w.capacity
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "grant_mode": pool.grant_mode.label(),
                    "partial_retention": pool.partial_retention.label(),
                    "rotation_mode": pool.rotation_mode.label(),
                    "total_histories": proof.total_histories,
                    "deadlock_histories": proof.deadlock_histories,
                    "whole_total": proof.whole_total,
                    "whole_deadlocks": proof.whole_deadlocks,
                    "split_total": proof.split_total,
                    "split_deadlocks": proof.split_deadlocks,
                    "witness": {
                        "capacity": w.capacity,
                        "requests": w.requests,
                        "releases": w.releases,
                        "residual": w.residual,
                        "trace": w.trace,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "semaphore".to_string(),
                    id,
                    title: format!("{} ({})", pool.pool_name, pool.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: pool.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} histories deadlock ({} / {} whole-release, {} / {} split-release)",
                        format_usize(proof.deadlock_histories),
                        format_usize(proof.total_histories),
                        format_usize(proof.whole_deadlocks),
                        format_usize(proof.whole_total),
                        format_usize(proof.split_deadlocks),
                        format_usize(proof.split_total),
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
                    "Policy: {}, {}, {} — permit conservation and full capacity restoration hold across all {} histories",
                    pool.grant_mode.label(),
                    pool.partial_retention.label(),
                    pool.rotation_mode.label(),
                    format_usize(proof.total_histories),
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "grant_mode": pool.grant_mode.label(),
                    "partial_retention": pool.partial_retention.label(),
                    "rotation_mode": pool.rotation_mode.label(),
                    "total_histories": proof.total_histories,
                    "deadlock_histories": 0usize,
                    "whole_total": proof.whole_total,
                    "whole_deadlocks": 0usize,
                    "split_total": proof.split_total,
                    "split_deadlocks": 0usize,
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "semaphore".to_string(),
                    id,
                    title: format!("{} ({})", pool.pool_name, pool.path),
                    headline: format!(
                        "`{}` is deadlock-free across all {} release histories (0 / {} whole-release, 0 / {} split-release)",
                        pool.pool_name,
                        format_usize(proof.total_histories),
                        format_usize(proof.whole_total),
                        format_usize(proof.split_total),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: pool.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} histories deadlock (0 / {} whole-release, 0 / {} split-release)",
                        format_usize(proof.total_histories),
                        format_usize(proof.whole_total),
                        format_usize(proof.split_total),
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the bounded permit-fragmentation deadlock prover over `program` (with optional `before`
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_semaphore::extract_program(program);
    let base_map: BTreeMap<(String, String), SemaphorePoolIr> = before
        .map(study_semaphore::extract_program)
        .map(|ir| ir.pools.into_iter().map(|p| ((p.path.clone(), p.pool_name.clone()), p)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for pool in head_ir.pools.iter().take(MAX_CASES) {
        let base_id = format!("semaphore:{}:{}", pool.path, pool.pool_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = pool.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_pool = base_map.get(&(pool.path.clone(), pool.pool_name.clone()));
        cases.push(build_case(pool, base_pool, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_match_effect_parent_fix_and_discarded_partial_owner() {
        // 1. Effect parent: unit-by-unit rotation with no sticky partial owner.
        let parent = prove_policy(GrantMode::UnitByUnit, PartialRetention::Discarded, RotationMode::RoundRobin).unwrap();
        assert_eq!(parent.total_histories, 15_744);
        assert_eq!(parent.whole_total, 1_274);
        assert_eq!(parent.split_total, 14_470);
        assert_eq!(parent.deadlock_histories, 10_824);
        assert_eq!(parent.whole_deadlocks, 863);
        assert_eq!(parent.split_deadlocks, 9_961);
        let pw = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.capacity, 2);
        assert_eq!(pw.requests, vec![2, 2]);
        assert_eq!(pw.releases, vec![2]);
        assert_eq!(pw.residual, vec![1, 1]);

        // 2. Effect fix: bulk Math.min(need, pending) + sticky partial owner across split releases.
        let fixed = prove_policy(GrantMode::BulkMin, PartialRetention::Sticky, RotationMode::RoundRobin).unwrap();
        assert_eq!(fixed.total_histories, 15_744);
        assert_eq!(fixed.whole_total, 1_274);
        assert_eq!(fixed.split_total, 14_470);
        assert_eq!(fixed.deadlock_histories, 0);
        assert_eq!(fixed.whole_deadlocks, 0);
        assert_eq!(fixed.split_deadlocks, 0);
        assert!(fixed.shortest_witness.is_none());

        // 3. Partial-fix mutation: bulk Math.min but discards partial owner between split releases.
        let partial_fix = prove_policy(GrantMode::BulkMin, PartialRetention::Discarded, RotationMode::RoundRobin).unwrap();
        assert_eq!(partial_fix.total_histories, 15_744);
        assert_eq!(partial_fix.whole_total, 1_274);
        assert_eq!(partial_fix.split_total, 14_470);
        assert_eq!(partial_fix.deadlock_histories, 8_788);
        assert_eq!(partial_fix.whole_deadlocks, 0);
        assert_eq!(partial_fix.split_deadlocks, 8_788);
        let fw = partial_fix.shortest_witness.as_ref().unwrap();
        assert_eq!(fw.capacity, 2);
        assert_eq!(fw.requests, vec![2, 2]);
        assert_eq!(fw.releases, vec![1, 1]);
        assert_eq!(fw.residual, vec![1, 1]);

        // 4. FIFO head without rotation: deadlock-free even under unit-by-unit grants.
        let fifo = prove_policy(GrantMode::UnitByUnit, PartialRetention::Sticky, RotationMode::FifoHead).unwrap();
        assert_eq!(fifo.deadlock_histories, 0);
    }
}
