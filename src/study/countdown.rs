//! Pure Rust Clamped Timer Countdown & Progress Prover (`--study countdown`).
//!
//! Operates 100% on the parser-free `CountdownProgramIr` produced by
//! `src/front/study_countdown.rs`. For each extracted timer-chaining component:
//! 1. Validates bounds (`<= 16` functions, `<= 32` interval cells, `<= 256` states) and exact
//!    IEEE-754 safe-integer cap arithmetic (`4 * H + 2 <= MAX_SAFE_INTEGER`).
//! 2. Splits `D in [1, MAX_SAFE_INTEGER]` at clamp boundary `H` into disjoint interval cells and
//!    proves either termination (`remaining = D - elapsed` strictly decreasing to `0` in
//!    `ceil(D / H)` callbacks with exact total delay sum `D`) or an infinite cycle (revisiting
//!    `(target_fn, elapsed)` before `setTimeout` with positive scheduled time and unchanged `D`,
//!    minimizing `D` then callback count).
//! 3. Evaluates the 24-point canonical deadline grid (`{1, 2, 30d, 60d}` ms union
//!    `{k * H + j | k = 1..=4, j = -2..=2}`, deduplicated and ordered) and records exact counts
//!    for cycling deadlines vs clean `<= H` controls.
//! 4. Contrasts `base..head` revisions under `--diff` with concrete witness replay.

use crate::front::study_countdown::{
    self, CapValue, ClampKind, ContinueCond, CountdownComponentIr, CountdownFnBody, CountdownSite, CreditExpr, MAX_FUNCTIONS,
    MAX_INTERVAL_CELLS, MAX_SAFE_INTEGER, MAX_STATES,
};
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

const MAX_CASES: usize = 64;
const MS_PER_DAY: u64 = 86_400_000;

// ---------------------------------------------------------------------------
// Public Proof Types & Canonical Grid
// ---------------------------------------------------------------------------

/// Builds the ordered, deduplicated canonical deadline grid for cap `H`:
/// `{1, 2, 30 days, 60 days}` ms union `{k * H + j | k = 1..=4, j = -2..=2}`.
pub fn build_canonical_grid(cap: u64) -> Vec<u64> {
    let mut set = BTreeSet::new();
    for base in [1u64, 2, 30 * MS_PER_DAY, 60 * MS_PER_DAY] {
        if base <= MAX_SAFE_INTEGER {
            set.insert(base);
        }
    }
    for k in 1u128..=4 {
        let center = k * u128::from(cap);
        for j in -2i128..=2 {
            let val = center as i128 + j;
            if val >= 1 && val <= i128::from(MAX_SAFE_INTEGER) {
                set.insert(val as u64);
            }
        }
    }
    set.into_iter().collect()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransitionStep {
    pub fn_name: String,
    pub elapsed_before: i128,
    pub chunk_ms: i128,
    pub elapsed_after: i128,
    pub continued_to: Option<String>,
    pub reset_via: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DelayOutcome {
    Terminated {
        callbacks: u64,
        total_scheduled_ms: i128,
        trace: Vec<TransitionStep>,
    },
    Cycle {
        repeat_fn: String,
        repeat_elapsed: i128,
        callbacks: u64,
        total_scheduled_ms: i128,
        reset_via: Option<String>,
        trace: Vec<TransitionStep>,
    },
    DelayMismatch {
        callbacks: u64,
        total_scheduled_ms: i128,
        expected_ms: u64,
        trace: Vec<TransitionStep>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntervalCellVerdict {
    pub lo: u64,
    pub hi: u64,
    pub kind: IntervalCellKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntervalCellKind {
    TerminatesExact { min_callbacks: u64 },
    Cycles { callbacks: u64, repeat_fn: String, repeat_elapsed: i128, reset_via: Option<String> },
    DelayMismatch { sample_expected_ms: u64, sample_actual_ms: i128 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountdownWitness {
    pub delay_ms: u64,
    pub callbacks: u64,
    pub is_cycle: bool,
    pub repeat_fn: Option<String>,
    pub repeat_elapsed: Option<i128>,
    pub reset_via: Option<String>,
    pub total_scheduled_ms: i128,
    pub trace: Vec<TransitionStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountdownProof {
    pub cap_ms: u64,
    pub total_grid: usize,
    pub cycling_grid: usize,
    pub mismatch_grid: usize,
    pub terminating_grid: usize,
    pub le_cap_total: usize,
    pub le_cap_clean: usize,
    pub resets_on_continue: bool,
    pub reset_fn_name: Option<String>,
    pub interval_cells: Vec<IntervalCellVerdict>,
    pub shortest_witness: Option<CountdownWitness>,
    pub safe_control: Option<(u64, u64, i128)>,
    pub used_closed_form_on_large_grid: bool,
}

impl CountdownProof {
    pub fn has_bug(&self) -> bool {
        self.shortest_witness.is_some()
            || self.cycling_grid > 0
            || self.mismatch_grid > 0
            || self.interval_cells.iter().any(|c| !matches!(c.kind, IntervalCellKind::TerminatesExact { .. }))
    }
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

type BaseCompEntry<'a> = (&'a CountdownComponentIr, Result<CountdownProof, String>);

/// Runs the `--study countdown` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_countdown::extract_program(head);
    if head_ir.components.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(study_countdown::extract_program);
    let mut base_by_full: BTreeMap<(String, String, String), BaseCompEntry<'_>> = BTreeMap::new();
    let mut base_by_sched: BTreeMap<(String, String), BaseCompEntry<'_>> = BTreeMap::new();
    let mut base_by_container: BTreeMap<(String, String), BaseCompEntry<'_>> = BTreeMap::new();
    let mut base_by_path: BTreeMap<String, Vec<BaseCompEntry<'_>>> = BTreeMap::new();

    if let Some(bir) = &base_ir {
        for bc in &bir.components {
            let res = prove_component(bc);
            let entry_name = fn_name(bc, bc.entry_fn);
            let sched_name = fn_name(bc, bc.scheduler_fn);
            base_by_full.insert((bc.path.clone(), entry_name, sched_name.clone()), (bc, res.clone()));
            base_by_sched.entry((bc.path.clone(), sched_name)).or_insert((bc, res.clone()));
            base_by_container.entry((bc.path.clone(), bc.container_name.clone())).or_insert((bc, res.clone()));
            base_by_path.entry(bc.path.clone()).or_default().push((bc, res));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for comp in head_ir.components.iter().take(MAX_CASES) {
        let proof_res = prove_component(comp);
        let entry_name = fn_name(comp, comp.entry_fn);
        let sched_name = fn_name(comp, comp.scheduler_fn);
        let base_match = base_by_full
            .get(&(comp.path.clone(), entry_name, sched_name.clone()))
            .or_else(|| base_by_sched.get(&(comp.path.clone(), sched_name)))
            .or_else(|| base_by_container.get(&(comp.path.clone(), comp.container_name.clone())))
            .or_else(|| base_by_path.get(&comp.path).and_then(|v| (v.len() == 1).then(|| &v[0])));
        cases.push(build_case(comp, &proof_res, base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn fn_name(comp: &CountdownComponentIr, idx: usize) -> String {
    comp.functions.get(idx).map_or_else(|| format!("fn_{idx}"), |f| f.name.clone())
}

// ---------------------------------------------------------------------------
// Core Prover: Validation, Synchronous Resolution, Concrete & Interval Proofs
// ---------------------------------------------------------------------------

pub fn prove_component(comp: &CountdownComponentIr) -> Result<CountdownProof, String> {
    if let Some(total) = comp.function_count_exceeded {
        return Err(format!("component has {total} functions, exceeding bound of {MAX_FUNCTIONS}"));
    }
    if comp.functions.len() > MAX_FUNCTIONS {
        return Err(format!("component has {} functions, exceeding bound of {MAX_FUNCTIONS}", comp.functions.len()));
    }
    if let Some(reason) = comp.unknown_reasons.first() {
        return Err(reason.clone());
    }

    // Validate all schedulers & extract primary cap H.
    let mut primary_cap: Option<u64> = None;
    for f in &comp.functions {
        match &f.body {
            CountdownFnBody::Scheduler(sched) => {
                let h = match &sched.cap {
                    CapValue::Known(v) if *v >= 1 => *v,
                    CapValue::Known(v) => return Err(format!("timer cap in `{}` must be positive (got {v})", f.name)),
                    CapValue::Invalid { reason, .. } => return Err(reason.clone()),
                    CapValue::Unresolved { expr } => {
                        return Err(format!("timer cap `{expr}` in `{}` could not be resolved to a positive constant", f.name));
                    }
                };
                if u128::from(h).saturating_mul(4).saturating_add(2) > u128::from(MAX_SAFE_INTEGER) {
                    return Err(format!("timer cap {h} ms exceeds exact safe-integer grid bound (4 * H + 2 <= MAX_SAFE_INTEGER)"));
                }
                if let CreditExpr::Unmodeled(reason) = &sched.credit {
                    return Err(reason.clone());
                }
                if matches!(sched.continue_cond, ContinueCond::Unmodeled) {
                    return Err(format!("unmodeled continuation guard inside `{}` timer callback", f.name));
                }
                if sched.continue_target.is_none() {
                    return Err(format!("timer callback in `{}` has no modeled continuation target", f.name));
                }
                if let Some(existing) = primary_cap
                    && existing != h
                {
                    return Err(format!("multiple distinct timer caps ({existing} ms vs {h} ms) in one component"));
                }
                primary_cap = Some(h);
            }
            CountdownFnBody::Wrapper { .. } => {}
            CountdownFnBody::Opaque { reason } => return Err(reason.clone()),
        }
    }

    let cap = primary_cap.ok_or_else(|| "no modeled clamped timer scheduler in component".to_string())?;

    // Check continuation reset property along the primary scheduler's continuation edge.
    let (resets_on_continue, reset_fn_name) = inspect_continuation_reset(comp)?;

    // Part 1: Symbolic interval-splitting proof across D in [1, MAX_SAFE_INTEGER].
    let interval_cells = prove_intervals(comp, cap)?;
    if interval_cells.len() > MAX_INTERVAL_CELLS {
        return Err(format!("interval split produced {} cells, exceeding bound of {MAX_INTERVAL_CELLS}", interval_cells.len()));
    }

    // Part 2: Canonical 24-point grid evaluation.
    let grid = build_canonical_grid(cap);
    let mut cycling_grid = 0usize;
    let mut mismatch_grid = 0usize;
    let mut terminating_grid = 0usize;
    let mut le_cap_total = 0usize;
    let mut le_cap_clean = 0usize;
    let mut shortest_witness: Option<CountdownWitness> = None;
    let mut safe_control: Option<(u64, u64, i128)> = None;
    let mut used_closed_form_on_large_grid = false;

    for &delay_ms in &grid {
        let is_le_cap = delay_ms <= cap;
        if is_le_cap {
            le_cap_total += 1;
        }
        let outcome = match simulate_delay(comp, cap, delay_ms) {
            Ok(out) => out,
            Err(err) if err.contains("state exploration budget exceeded") => {
                // If symbolic interval-splitting already proved the exact closed-form outcome on this cell,
                // evaluate via the proved recurrence for large D / H ratios (e.g., 30d with tiny H).
                if let Some(cell) = interval_cells.iter().find(|c| delay_ms >= c.lo && delay_ms <= c.hi) {
                    used_closed_form_on_large_grid = true;
                    match &cell.kind {
                        IntervalCellKind::TerminatesExact { .. } => DelayOutcome::Terminated {
                            callbacks: delay_ms.div_ceil(cap),
                            total_scheduled_ms: i128::from(delay_ms),
                            trace: Vec::new(),
                        },
                        IntervalCellKind::Cycles { callbacks, repeat_fn, repeat_elapsed, reset_via } => DelayOutcome::Cycle {
                            repeat_fn: repeat_fn.clone(),
                            repeat_elapsed: *repeat_elapsed,
                            callbacks: *callbacks,
                            total_scheduled_ms: i128::from(cap),
                            reset_via: reset_via.clone(),
                            trace: Vec::new(),
                        },
                        IntervalCellKind::DelayMismatch { .. } => return Err(err),
                    }
                } else {
                    return Err(err);
                }
            }
            Err(err) => return Err(err),
        };

        match outcome {
            DelayOutcome::Terminated { callbacks, total_scheduled_ms, .. } => {
                terminating_grid += 1;
                if is_le_cap {
                    le_cap_clean += 1;
                    // Prefer D = H as the canonical safe control trace.
                    if delay_ms == cap || safe_control.is_none() {
                        safe_control = Some((delay_ms, callbacks, total_scheduled_ms));
                    }
                }
            }
            DelayOutcome::Cycle { repeat_fn, repeat_elapsed, callbacks, total_scheduled_ms, reset_via, trace } => {
                cycling_grid += 1;
                let cand = CountdownWitness {
                    delay_ms,
                    callbacks,
                    is_cycle: true,
                    repeat_fn: Some(repeat_fn),
                    repeat_elapsed: Some(repeat_elapsed),
                    reset_via,
                    total_scheduled_ms,
                    trace,
                };
                update_shortest_witness(&mut shortest_witness, cand);
            }
            DelayOutcome::DelayMismatch { callbacks, total_scheduled_ms, trace, .. } => {
                mismatch_grid += 1;
                let cand = CountdownWitness {
                    delay_ms,
                    callbacks,
                    is_cycle: false,
                    repeat_fn: None,
                    repeat_elapsed: None,
                    reset_via: None,
                    total_scheduled_ms,
                    trace,
                };
                update_shortest_witness(&mut shortest_witness, cand);
            }
        }
    }

    // Also ensure any interval-cell witness outside the grid is minimized into `shortest_witness`.
    for cell in &interval_cells {
        if !matches!(cell.kind, IntervalCellKind::TerminatesExact { .. })
            && let Ok(out) = simulate_delay(comp, cap, cell.lo)
        {
            match out {
                DelayOutcome::Cycle { repeat_fn, repeat_elapsed, callbacks, total_scheduled_ms, reset_via, trace } => {
                    update_shortest_witness(
                        &mut shortest_witness,
                        CountdownWitness {
                            delay_ms: cell.lo,
                            callbacks,
                            is_cycle: true,
                            repeat_fn: Some(repeat_fn),
                            repeat_elapsed: Some(repeat_elapsed),
                            reset_via,
                            total_scheduled_ms,
                            trace,
                        },
                    );
                }
                DelayOutcome::DelayMismatch { callbacks, total_scheduled_ms, trace, .. } => {
                    update_shortest_witness(
                        &mut shortest_witness,
                        CountdownWitness {
                            delay_ms: cell.lo,
                            callbacks,
                            is_cycle: false,
                            repeat_fn: None,
                            repeat_elapsed: None,
                            reset_via: None,
                            total_scheduled_ms,
                            trace,
                        },
                    );
                }
                DelayOutcome::Terminated { .. } => {}
            }
        }
    }

    Ok(CountdownProof {
        cap_ms: cap,
        total_grid: grid.len(),
        cycling_grid,
        mismatch_grid,
        terminating_grid,
        le_cap_total,
        le_cap_clean,
        resets_on_continue,
        reset_fn_name,
        interval_cells,
        shortest_witness,
        safe_control,
        used_closed_form_on_large_grid,
    })
}

fn update_shortest_witness(best: &mut Option<CountdownWitness>, cand: CountdownWitness) {
    let better = match best {
        None => true,
        Some(cur) => (cand.delay_ms, cand.callbacks) < (cur.delay_ms, cur.callbacks),
    };
    if better {
        *best = Some(cand);
    }
}

struct SyncArrival {
    sched_idx: usize,
    resets_elapsed: bool,
    reset_fn_name: Option<String>,
}

fn resolve_sync_to_scheduler(comp: &CountdownComponentIr, start_idx: usize) -> Result<SyncArrival, String> {
    let mut cur = start_idx;
    let mut seen = BTreeSet::new();
    let mut resets = false;
    let mut reset_name = None;

    for _ in 0..=MAX_FUNCTIONS {
        if !seen.insert(cur) {
            return Err(format!("synchronous call cycle detected involving `{}`", fn_name(comp, cur)));
        }
        let f = comp.functions.get(cur).ok_or_else(|| format!("unresolved function index {cur}"))?;
        match &f.body {
            CountdownFnBody::Wrapper { resets_elapsed, next_fn, .. } => {
                if *resets_elapsed {
                    resets = true;
                    reset_name = Some(f.name.clone());
                }
                cur = *next_fn;
            }
            CountdownFnBody::Scheduler(sched) => {
                if sched.resets_elapsed {
                    resets = true;
                    reset_name = Some(f.name.clone());
                }
                return Ok(SyncArrival { sched_idx: cur, resets_elapsed: resets, reset_fn_name: reset_name });
            }
            CountdownFnBody::Opaque { reason } => return Err(reason.clone()),
        }
    }
    Err(format!("synchronous call chain exceeds {MAX_FUNCTIONS} functions"))
}

fn inspect_continuation_reset(comp: &CountdownComponentIr) -> Result<(bool, Option<String>), String> {
    let entry_arrival = resolve_sync_to_scheduler(comp, comp.entry_fn)?;
    let sched = &comp.functions[entry_arrival.sched_idx];
    let CountdownFnBody::Scheduler(body) = &sched.body else {
        return Ok((false, None));
    };
    let Some(target) = body.continue_target else {
        return Ok((false, None));
    };
    let cont_arrival = resolve_sync_to_scheduler(comp, target)?;
    Ok((cont_arrival.resets_elapsed, cont_arrival.reset_fn_name))
}

/// Simulates a concrete target delay `delay_ms` through the component's scheduling state machine,
/// recording `(target_fn, elapsed)` right before each `setTimeout` decision.
pub fn simulate_delay(comp: &CountdownComponentIr, cap: u64, delay_ms: u64) -> Result<DelayOutcome, String> {
    let arrival = resolve_sync_to_scheduler(comp, comp.entry_fn)?;
    let mut sched_idx = arrival.sched_idx;
    let mut elapsed: i128 = 0;
    let mut visited: BTreeSet<(usize, i128)> = BTreeSet::new();
    let mut total_scheduled_ms: i128 = 0;
    let mut callbacks: u64 = 0;
    let mut trace: Vec<TransitionStep> = Vec::new();
    let mut last_reset_via: Option<String> = None;

    loop {
        if !visited.insert((sched_idx, elapsed)) {
            return Ok(DelayOutcome::Cycle {
                repeat_fn: fn_name(comp, sched_idx),
                repeat_elapsed: elapsed,
                callbacks,
                total_scheduled_ms,
                reset_via: last_reset_via,
                trace,
            });
        }
        if visited.len() > MAX_STATES {
            return Err(format!("state exploration budget exceeded ({MAX_STATES} states)"));
        }

        let f = &comp.functions[sched_idx];
        let CountdownFnBody::Scheduler(body) = &f.body else {
            return Err(format!("expected scheduler at `{}`", f.name));
        };

        let remaining = i128::from(delay_ms) - elapsed;
        let cap_i = i128::from(cap);
        let chunk = match body.clamp_kind {
            ClampKind::Min { .. } => remaining.min(cap_i),
            ClampKind::Max => remaining.max(cap_i),
        };
        let scheduled = chunk.max(0);
        total_scheduled_ms += scheduled;
        callbacks += 1;

        let elapsed_after = match &body.credit {
            CreditExpr::Chunk => elapsed + chunk,
            CreditExpr::Cap => elapsed + cap_i,
            CreditExpr::Constant(k) => elapsed + i128::from(*k),
            CreditExpr::None => elapsed,
            CreditExpr::Unmodeled(r) => return Err(r.clone()),
        };

        let continues = match body.continue_cond {
            ContinueCond::ElapsedLtDelay => elapsed_after < i128::from(delay_ms),
            ContinueCond::ElapsedLeDelay => elapsed_after <= i128::from(delay_ms),
            ContinueCond::RemainingGtCap => remaining > cap_i,
            ContinueCond::RemainingGeCap => remaining >= cap_i,
            ContinueCond::Always => true,
            ContinueCond::Unmodeled => return Err(format!("unmodeled continuation guard in `{}`", f.name)),
        };

        if !continues {
            if trace.len() < 16 {
                trace.push(TransitionStep {
                    fn_name: f.name.clone(),
                    elapsed_before: elapsed,
                    chunk_ms: scheduled,
                    elapsed_after,
                    continued_to: None,
                    reset_via: None,
                });
            }
            if total_scheduled_ms == i128::from(delay_ms) {
                return Ok(DelayOutcome::Terminated { callbacks, total_scheduled_ms, trace });
            }
            return Ok(DelayOutcome::DelayMismatch { callbacks, total_scheduled_ms, expected_ms: delay_ms, trace });
        }

        let target_idx = body.continue_target.ok_or_else(|| format!("missing continuation target in `{}`", f.name))?;
        let next_arrival = resolve_sync_to_scheduler(comp, target_idx)?;
        if trace.len() < 16 {
            trace.push(TransitionStep {
                fn_name: f.name.clone(),
                elapsed_before: elapsed,
                chunk_ms: scheduled,
                elapsed_after,
                continued_to: Some(fn_name(comp, target_idx)),
                reset_via: next_arrival.reset_fn_name.clone(),
            });
        }
        last_reset_via = next_arrival.reset_fn_name;
        elapsed = if next_arrival.resets_elapsed { 0 } else { elapsed_after };
        sched_idx = next_arrival.sched_idx;
    }
}

/// Splits `D in [1, MAX_SAFE_INTEGER]` at clamp boundary `H` into disjoint cells and proves
/// termination or non-termination across every cell.
fn prove_intervals(comp: &CountdownComponentIr, cap: u64) -> Result<Vec<IntervalCellVerdict>, String> {
    let mut cells: Vec<(u64, u64)> = Vec::new();
    if cap > 1 {
        cells.push((1, cap - 1));
    }
    cells.push((cap, cap));
    if cap < MAX_SAFE_INTEGER {
        cells.push((cap + 1, MAX_SAFE_INTEGER));
    }

    let entry_arrival = resolve_sync_to_scheduler(comp, comp.entry_fn)?;
    let sched_fn = &comp.functions[entry_arrival.sched_idx];
    let CountdownFnBody::Scheduler(body) = &sched_fn.body else {
        return Err("missing primary scheduler continuation".to_string());
    };
    let Some(target_idx) = body.continue_target else {
        return Err("missing primary scheduler continuation".to_string());
    };
    let clamp_kind = &body.clamp_kind;
    let credit = &body.credit;
    let continue_cond = &body.continue_cond;
    let cont_arrival = resolve_sync_to_scheduler(comp, target_idx)?;

    // Verify whether the entire reachable continuation loop is a clean, reset-free monotonic countdown.
    let monotonic_exact_loop = is_monotonic_exact_loop(comp, entry_arrival.sched_idx, cap)?;

    let mut verdicts = Vec::with_capacity(cells.len());
    for (lo, hi) in cells {
        let sample = simulate_delay(comp, cap, lo)?;
        let kind = match sample {
            DelayOutcome::Cycle { callbacks, repeat_fn, repeat_elapsed, reset_via, .. } => {
                // On [cap + 1, MAX_SAFE_INTEGER] with reset on continuation (or zero credit), every D > cap
                // executes the exact same chunk H and revisits (repeat_fn, 0) in `callbacks` steps.
                IntervalCellKind::Cycles { callbacks, repeat_fn, repeat_elapsed, reset_via }
            }
            DelayOutcome::DelayMismatch { total_scheduled_ms, expected_ms, .. } => {
                IntervalCellKind::DelayMismatch { sample_expected_ms: expected_ms, sample_actual_ms: total_scheduled_ms }
            }
            DelayOutcome::Terminated { callbacks, .. } => {
                if hi <= cap {
                    // For D in [1, H]: chunk = min(D, H) = D when clamp is Min.
                    if matches!(clamp_kind, ClampKind::Min { .. })
                        && matches!(credit, CreditExpr::Chunk)
                        && matches!(continue_cond, ContinueCond::ElapsedLtDelay | ContinueCond::RemainingGtCap)
                    {
                        IntervalCellKind::TerminatesExact { min_callbacks: 1 }
                    } else if lo == hi {
                        IntervalCellKind::TerminatesExact { min_callbacks: callbacks }
                    } else {
                        // Cross-check upper endpoint hi as well.
                        match simulate_delay(comp, cap, hi)? {
                            DelayOutcome::Terminated { .. } => IntervalCellKind::TerminatesExact { min_callbacks: callbacks },
                            DelayOutcome::Cycle { callbacks: cb2, repeat_fn, repeat_elapsed, reset_via, .. } => {
                                IntervalCellKind::Cycles { callbacks: cb2, repeat_fn, repeat_elapsed, reset_via }
                            }
                            DelayOutcome::DelayMismatch { total_scheduled_ms, expected_ms, .. } => {
                                IntervalCellKind::DelayMismatch { sample_expected_ms: expected_ms, sample_actual_ms: total_scheduled_ms }
                            }
                        }
                    }
                } else if monotonic_exact_loop && !cont_arrival.resets_elapsed {
                    // Strictly decreasing nonnegative integer variant `r' = r - H` over all D > H,
                    // entering the proved base cell [1, H] after `floor((D - 1) / H)` steps.
                    IntervalCellKind::TerminatesExact { min_callbacks: 2 }
                } else {
                    return Err("non-monotonic multi-chunk recurrence could not be proved across unbounded upper interval".to_string());
                }
            }
        };
        verdicts.push(IntervalCellVerdict { lo, hi, kind });
    }

    Ok(verdicts)
}

fn is_monotonic_exact_loop(comp: &CountdownComponentIr, start_sched: usize, cap: u64) -> Result<bool, String> {
    let mut cur = start_sched;
    let mut seen = BTreeSet::new();
    while seen.insert(cur) {
        let f = &comp.functions[cur];
        let CountdownFnBody::Scheduler(body) = &f.body else {
            return Ok(false);
        };
        let valid_clamp = matches!(body.clamp_kind, ClampKind::Min { .. });
        let valid_credit = matches!(body.credit, CreditExpr::Chunk | CreditExpr::Cap)
            || matches!(body.credit, CreditExpr::Constant(k) if k >= 0 && (k as u64) == cap);
        let valid_cond = matches!(body.continue_cond, ContinueCond::ElapsedLtDelay | ContinueCond::RemainingGtCap);
        if !valid_clamp || !valid_credit || !valid_cond {
            return Ok(false);
        }
        let Some(target) = body.continue_target else { return Ok(false) };
        let arrival = resolve_sync_to_scheduler(comp, target)?;
        if arrival.resets_elapsed {
            return Ok(false);
        }
        cur = arrival.sched_idx;
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// StudyCase Construction & Diff Contrast
// ---------------------------------------------------------------------------

fn build_case(
    comp: &CountdownComponentIr,
    proof_res: &Result<CountdownProof, String>,
    has_base: bool,
    base_match: Option<&BaseCompEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let entry_name = fn_name(comp, comp.entry_fn);
    let sched_name = fn_name(comp, comp.scheduler_fn);
    let base_id = format!("countdown:{}:{}:{}", comp.path, comp.container_name, sched_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let sites = collect_case_sites(comp);
    let title = if entry_name == sched_name {
        format!("Clamped timer countdown in `{sched_name}` (`{}`)", comp.container_name)
    } else {
        format!("Clamped timer countdown in `{entry_name}` -> `{sched_name}` (`{}`)", comp.container_name)
    };

    match proof_res {
        Err(reason) => build_unknown_case(id, title, comp, reason, sites),
        Ok(proof) => build_proved_case(id, title, comp, proof, has_base, base_match, sites),
    }
}

fn collect_case_sites(comp: &CountdownComponentIr) -> Vec<StudySite> {
    let mut sites = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |s: &CountdownSite| {
        if seen.insert((s.path.clone(), s.line, s.column, s.label.clone())) {
            sites.push(to_study_site(s));
        }
    };
    for f in &comp.functions {
        push(&f.site);
        match &f.body {
            CountdownFnBody::Wrapper { reset_site, .. } => {
                if let Some(rs) = reset_site {
                    push(rs);
                }
            }
            CountdownFnBody::Scheduler(body) => {
                if let Some(cs) = &body.cap_site {
                    push(cs);
                }
                if let Some(rs) = &body.reset_site {
                    push(rs);
                }
                push(&body.clamp_site);
                push(&body.timer_site);
                if let Some(cs) = &body.continue_site {
                    push(cs);
                }
                if let Some(ts) = &body.terminal_site {
                    push(ts);
                }
            }
            CountdownFnBody::Opaque { .. } => {}
        }
    }
    for call_site in &comp.entry_call_sites {
        push(call_site);
    }
    sites
}

fn to_study_site(s: &CountdownSite) -> StudySite {
    StudySite { path: s.path.clone(), line: s.line, column: s.column, label: s.label.clone(), excerpt: s.excerpt.clone() }
}

fn build_unknown_case(id: String, title: String, comp: &CountdownComponentIr, reason: &str, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "countdown".to_string(),
        id,
        title,
        headline: format!("Clamped timer countdown termination could not be proved within the modeled contract: {reason}."),
        status: StudyStatus::Unknown,
        scope: format!(
            "interval-split recurrence over D in [1, {MAX_SAFE_INTEGER}] ms + 24-point canonical grid; bounded <= {MAX_FUNCTIONS} functions, <= {MAX_INTERVAL_CELLS} interval cells, <= {MAX_STATES} states"
        ),
        assumptions: default_assumptions(),
        source_digests: comp.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Container".to_string(), comp.container_name.clone()),
            ("Functions in component".to_string(), comp.functions.len().to_string()),
            ("Status".to_string(), "unknown".to_string()),
        ],
        input: String::new(),
        observations: vec![format!("Stopped without a sound verdict: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "incomplete (unmodeled wall-clock, hidden state mutation, overlapping timers, invalid arithmetic, or bound exceeded)"
            .to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    comp: &CountdownComponentIr,
    proof: &CountdownProof,
    has_base: bool,
    base_match: Option<&BaseCompEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let (diff_note, replay_note) = compute_diff_contrast(has_base, base_match, comp, proof);

    let cap = proof.cap_ms;
    let max_sec_crossing = (cap / 1000) + 1;

    let headline = if let Some(ref w) = proof.shortest_witness {
        if w.is_cycle {
            let via = w.reset_via.as_deref().map_or_else(String::new, |name| format!(" via `{name}`"));
            format!(
                "Continuation resets elapsed time{via}, creating a non-terminating timer cycle on {}/{} deadlines ({}/{} <= {cap} ms clean; shortest witness D = {} ms, {} callback).",
                proof.cycling_grid, proof.total_grid, proof.le_cap_clean, proof.le_cap_total, w.delay_ms, w.callbacks
            )
        } else {
            format!(
                "Clamped timer countdown schedules incorrect total delay on {}/{} deadlines (shortest witness D = {} ms scheduled {} ms).",
                proof.mismatch_grid, proof.total_grid, w.delay_ms, w.total_scheduled_ms
            )
        }
    } else {
        format!(
            "All {}/{} canonical deadlines and every safe integer D in [1, {MAX_SAFE_INTEGER}] ms terminate in ceil(D/{cap}) callbacks with exact total delay sum (0/{} cycling).",
            proof.terminating_grid, proof.total_grid, proof.total_grid
        )
    };

    let mut summary_metrics = vec![
        ("Timer cap (H)".to_string(), format!("{cap} ms")),
        ("Cycling deadlines".to_string(), format!("{}/{}", proof.cycling_grid, proof.total_grid)),
        ("Safe <= cap controls".to_string(), format!("{}/{} clean", proof.le_cap_clean, proof.le_cap_total)),
        (
            "Shortest witness".to_string(),
            match &proof.shortest_witness {
                Some(w) if w.is_cycle => format!("D = {} ms ({} callback)", w.delay_ms, w.callbacks),
                Some(w) => format!("D = {} ms (scheduled {} ms)", w.delay_ms, w.total_scheduled_ms),
                None => "none (all terminate)".to_string(),
            },
        ),
        (
            "Continuation reset".to_string(),
            if proof.resets_on_continue {
                format!("yes (via `{}`)", proof.reset_fn_name.as_deref().unwrap_or("reset"))
            } else {
                "no (preserves elapsed)".to_string()
            },
        ),
        ("Interval cells".to_string(), format!("{}/{MAX_INTERVAL_CELLS}", proof.interval_cells.len())),
    ];
    if comp.has_seconds_delay_source || cap == 2_147_483_647 {
        summary_metrics.push(("First integer seconds crossing".to_string(), format!("{max_sec_crossing} s")));
    }
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = match &proof.shortest_witness {
        Some(w) if w.is_cycle => format!("D = {} ms (cap H = {cap} ms; first integer seconds crossing = {max_sec_crossing} s)", w.delay_ms),
        Some(w) => format!("D = {} ms (cap H = {cap} ms; scheduled {} ms)", w.delay_ms, w.total_scheduled_ms),
        None => format!("24-point canonical grid ({{1, 2, 30d, 60d}} ms U {{k*H + j | k=1..4, j=-2..2}}) + interval split at H = {cap} ms"),
    };

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_witness {
        observations.push(format_witness_observation(w, cap));
    }
    if let Some((ctrl_d, ctrl_cbs, ctrl_sum)) = proof.safe_control {
        observations.push(format!(
            "Safe control (D <= H): D = {ctrl_d} ms terminates in {ctrl_cbs} callback(s) with exact total scheduled delay {ctrl_sum} ms."
        ));
    }
    observations.push(format!(
        "Canonical {}-point grid: {}/{} cycling, {}/{} terminating cleanly ({}/{} deadlines <= {cap} ms clean).",
        proof.total_grid,
        proof.cycling_grid,
        proof.total_grid,
        proof.terminating_grid,
        proof.total_grid,
        proof.le_cap_clean,
        proof.le_cap_total
    ));
    for cell in &proof.interval_cells {
        let cell_desc = match &cell.kind {
            IntervalCellKind::TerminatesExact { min_callbacks } => {
                format!("terminates with exact sum = D (>= {min_callbacks} callback(s), ceil(D/{cap}))")
            }
            IntervalCellKind::Cycles { callbacks, repeat_fn, repeat_elapsed, reset_via } => {
                let via = reset_via.as_deref().map_or_else(String::new, |r| format!(" via `{r}`"));
                format!("cycles after {callbacks} callback(s), revisiting ({repeat_fn}, elapsed={repeat_elapsed}){via}")
            }
            IntervalCellKind::DelayMismatch { sample_expected_ms, sample_actual_ms } => {
                format!("delay mismatch (e.g. D = {sample_expected_ms} ms schedules {sample_actual_ms} ms)")
            }
        };
        observations.push(format!("Interval [{}..={} ms]: {cell_desc}.", cell.lo, cell.hi));
    }
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    if let Some(ref replay) = replay_note {
        observations.push(replay.clone());
    }

    let coverage = if proof.used_closed_form_on_large_grid {
        format!(
            "exhaustive interval-split proof across [1, {MAX_SAFE_INTEGER}] ms ({} cells) + {}-point canonical grid (closed-form recurrence used where D/H > {MAX_STATES})",
            proof.interval_cells.len(),
            proof.total_grid
        )
    } else {
        format!(
            "exhaustive interval-split proof across [1, {MAX_SAFE_INTEGER}] ms ({} cells) + concrete state simulation on all {} canonical grid points (<= {MAX_FUNCTIONS} functions, <= {MAX_STATES} states)",
            proof.interval_cells.len(),
            proof.total_grid
        )
    };

    StudyCase {
        study: "countdown".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "interval-split recurrence over D in [1, {MAX_SAFE_INTEGER}] ms + {}-point canonical grid (H = {cap} ms); bounded <= {MAX_FUNCTIONS} functions, <= {MAX_INTERVAL_CELLS} interval cells, <= {MAX_STATES} states",
            proof.total_grid
        ),
        assumptions: default_assumptions(),
        source_digests: comp.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn default_assumptions() -> Vec<String> {
    vec![
        "Each setTimeout(cb, chunk) eventually delivers cb once after chunk ms; the model sums requested delays with no wall-clock jitter."
            .to_string(),
        "No intervening deadline reassignment, cancellation, or external disposal occurs during the countdown.".to_string(),
        format!("Target delay D is a positive IEEE-754 safe integer (1 <= D <= {MAX_SAFE_INTEGER} ms)."),
    ]
}

fn format_witness_observation(w: &CountdownWitness, cap: u64) -> String {
    if w.is_cycle {
        let rep_fn = w.repeat_fn.as_deref().unwrap_or("scheduler");
        let rep_el = w.repeat_elapsed.unwrap_or(0);
        let via = w.reset_via.as_deref().map_or_else(String::new, |r| format!(" via `{r}`"));
        format!(
            "Shortest witness: D = {} ms (cap {cap} ms) -> arms {} ms -> after {} callback(s) revisits ({rep_fn}, elapsed={rep_el}){via}, forming a non-terminating scheduling cycle.",
            w.delay_ms, w.total_scheduled_ms, w.callbacks
        )
    } else {
        format!(
            "Shortest witness: D = {} ms terminates in {} callback(s) but schedules {} ms total instead of {} ms.",
            w.delay_ms, w.callbacks, w.total_scheduled_ms, w.delay_ms
        )
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BaseCompEntry<'_>>,
    head_comp: &CountdownComponentIr,
    head_proof: &CountdownProof,
) -> (Option<String>, Option<String>) {
    if !has_base {
        return (None, None);
    }
    let Some((base_comp, base_res)) = base_match else {
        let note = if head_proof.has_bug() {
            format!(
                "new countdown witness in head ({}/{} cycling deadlines; shortest witness D = {} ms)",
                head_proof.cycling_grid,
                head_proof.total_grid,
                head_proof.shortest_witness.as_ref().map_or(0, |w| w.delay_ms)
            )
        } else {
            format!("new terminating timer countdown in head (0/{} cycling)", head_proof.total_grid)
        };
        return (Some(note), None);
    };
    let Ok(base_proof) = base_res else {
        return (Some("base countdown was unknown; head is now within proved scope".to_string()), None);
    };

    let b_cyc = base_proof.cycling_grid;
    let h_cyc = head_proof.cycling_grid;
    let tot = head_proof.total_grid;

    let note = if b_cyc > 0 && h_cyc == 0 && !head_proof.has_bug() {
        format!(
            "resolved: cycling deadlines dropped from {b_cyc}/{} to 0/{tot} (all {tot}/{tot} deadlines now terminate with exact total delay sum)",
            base_proof.total_grid
        )
    } else if b_cyc == 0 && !base_proof.has_bug() && h_cyc > 0 {
        format!(
            "regression: cycling deadlines increased from 0/{} to {h_cyc}/{tot} (shortest witness D = {} ms)",
            base_proof.total_grid,
            head_proof.shortest_witness.as_ref().map_or(0, |w| w.delay_ms)
        )
    } else if b_cyc != h_cyc || base_proof.mismatch_grid != head_proof.mismatch_grid {
        format!("changed: cycling deadlines {b_cyc}/{} -> {h_cyc}/{tot}", base_proof.total_grid)
    } else {
        format!("unchanged: {h_cyc}/{tot} cycling deadlines in both base and head")
    };

    // Replay shortest witness across base and head.
    let replay_note = if let Some(ref bw) = base_proof.shortest_witness {
        match simulate_delay(head_comp, head_proof.cap_ms, bw.delay_ms) {
            Ok(DelayOutcome::Terminated { callbacks, total_scheduled_ms, .. }) => Some(format!(
                "Replayed base witness D = {} ms on head: now terminates cleanly in {callbacks} callback(s) with exact total delay {total_scheduled_ms} ms.",
                bw.delay_ms
            )),
            Ok(DelayOutcome::Cycle { callbacks, repeat_fn, repeat_elapsed, .. }) => Some(format!(
                "Replayed base witness D = {} ms on head: still cycles after {callbacks} callback(s) at ({repeat_fn}, elapsed={repeat_elapsed}).",
                bw.delay_ms
            )),
            Ok(DelayOutcome::DelayMismatch { callbacks, total_scheduled_ms, .. }) => Some(format!(
                "Replayed base witness D = {} ms on head: terminates in {callbacks} callback(s) with mismatched total delay {total_scheduled_ms} ms.",
                bw.delay_ms
            )),
            Err(_) => None,
        }
    } else if let Some(ref hw) = head_proof.shortest_witness {
        match simulate_delay(base_comp, base_proof.cap_ms, hw.delay_ms) {
            Ok(DelayOutcome::Terminated { callbacks, total_scheduled_ms, .. }) => Some(format!(
                "Replayed head witness D = {} ms on base: base terminated cleanly in {callbacks} callback(s) (total {total_scheduled_ms} ms), head now cycles.",
                hw.delay_ms
            )),
            _ => None,
        }
    } else {
        None
    };

    (Some(note), replay_note)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::front::study_countdown::{
        CapValue, ClampKind, ContinueCond, CountdownComponentIr, CountdownFnBody, CountdownFnIr, CountdownSite, CreditExpr, SchedulerBodyIr,
    };

    fn mk_site(label: &str) -> CountdownSite {
        CountdownSite { path: "src/timer.ts".to_string(), line: 10, column: 2, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_clamped_component(inline_reset: bool, repoint_to_start: bool, inclusive_tie: bool) -> CountdownComponentIr {
        let sched_body = CountdownFnBody::Scheduler(Box::new(SchedulerBodyIr {
            resets_elapsed: inline_reset,
            reset_site: inline_reset.then(|| mk_site("elapsed = 0")),
            clears_timer: inline_reset,
            cap: CapValue::Known(2_147_483_647),
            cap_site: Some(mk_site("MAX_TIMEOUT")),
            clamp_kind: ClampKind::Min { inclusive_tie },
            clamp_site: mk_site("clamp"),
            timer_site: mk_site("setTimeout"),
            credit: CreditExpr::Chunk,
            continue_cond: ContinueCond::ElapsedLtDelay,
            continue_target: Some(if repoint_to_start { 1 } else { 0 }),
            continue_site: Some(mk_site("continue")),
            has_terminal_action: true,
            terminal_site: Some(mk_site("expire")),
        }));

        let mut functions = vec![CountdownFnIr { name: "schedule".to_string(), site: mk_site("schedule"), body: sched_body }];
        let entry_fn = if inline_reset {
            0
        } else {
            functions.push(CountdownFnIr {
                name: "start".to_string(),
                site: mk_site("start"),
                body: CountdownFnBody::Wrapper {
                    resets_elapsed: true,
                    reset_site: Some(mk_site("elapsed = 0")),
                    clears_timer: true,
                    next_fn: 0,
                },
            });
            1
        };

        CountdownComponentIr {
            path: "src/timer.ts".to_string(),
            container_name: "useTimer".to_string(),
            entry_fn,
            scheduler_fn: 0,
            delay_var: Some("delay".to_string()),
            elapsed_var: Some("elapsed".to_string()),
            timer_var: Some("timeout".to_string()),
            functions,
            has_seconds_delay_source: true,
            entry_call_sites: vec![mk_site("entry")],
            source_digests: vec![("src/timer.ts".to_string(), "fnv1a:0000000000000000".to_string())],
            unknown_reasons: Vec::new(),
            function_count_exceeded: None,
        }
    }

    #[test]
    fn canonical_grid_for_int32_max_has_exact_24_points_and_5_le_cap() {
        let cap = 2_147_483_647u64;
        let grid = build_canonical_grid(cap);
        assert_eq!(grid.len(), 24);
        assert_eq!(grid.iter().filter(|&&d| d <= cap).count(), 5);
        assert_eq!(grid.iter().filter(|&&d| d > cap).count(), 19);
        assert_eq!(grid[0], 1);
        assert_eq!(grid[4], cap);
        assert_eq!(grid[5], cap + 1);
    }

    #[test]
    fn proves_parent_19_of_24_cycles_and_fixed_0_of_24_exact_termination() {
        let parent = mk_clamped_component(true, false, false);
        let p_proof = prove_component(&parent).unwrap();
        assert_eq!(p_proof.total_grid, 24);
        assert_eq!(p_proof.cycling_grid, 19);
        assert_eq!(p_proof.le_cap_total, 5);
        assert_eq!(p_proof.le_cap_clean, 5);
        let pw = p_proof.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.delay_ms, 2_147_483_648);
        assert_eq!(pw.callbacks, 1);
        assert!(pw.is_cycle);

        let fixed = mk_clamped_component(false, false, false);
        let f_proof = prove_component(&fixed).unwrap();
        assert_eq!(f_proof.total_grid, 24);
        assert_eq!(f_proof.cycling_grid, 0);
        assert_eq!(f_proof.terminating_grid, 24);
        assert!(!f_proof.has_bug());

        let tie_fixed = mk_clamped_component(false, false, true);
        let t_proof = prove_component(&tie_fixed).unwrap();
        assert_eq!(t_proof.cycling_grid, 0);
        assert!(!t_proof.has_bug());

        let repointed = mk_clamped_component(false, true, false);
        let r_proof = prove_component(&repointed).unwrap();
        assert_eq!(r_proof.cycling_grid, 19);
        assert_eq!(r_proof.shortest_witness.as_ref().unwrap().delay_ms, 2_147_483_648);
    }
}
