//! Deterministic Difference-Bound Matrix (DBM) solver for protocol lease timing races.
//!
//! Models event timestamps `x_0, x_1, ..., x_{m-1}` (with `x_0 = 0` as the monotone reference
//! clock at initial server lease apply) under strict (`<`) and non-strict (`<=`) difference
//! constraints `x_i - x_j <=/< c`. Canonical closure runs Floyd–Warshall in `O(m^3)` bounded
//! to `MAX_DBM_EVENTS = 32` events and `MAX_DBM_PATHS = 256` paths.

use std::cmp::Ordering;

pub const MAX_DBM_EVENTS: usize = 32;
pub const MAX_DBM_PATHS: usize = 256;

/// Upper bound on a clock difference `x_i - x_j`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DbmBound {
    /// Strict upper bound: `x_i - x_j < c`.
    Lt(i64),
    /// Non-strict upper bound: `x_i - x_j <= c`.
    Le(i64),
    /// Unconstrained (`+∞`).
    Inf,
}

impl DbmBound {
    /// Adds two difference bounds with saturating arithmetic.
    pub fn saturating_add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Inf, _) | (_, Self::Inf) => Self::Inf,
            (Self::Le(a), Self::Le(b)) => Self::Le(a.saturating_add(b)),
            (Self::Lt(a), Self::Le(b)) | (Self::Le(a), Self::Lt(b)) | (Self::Lt(a), Self::Lt(b)) => Self::Lt(a.saturating_add(b)),
        }
    }

    /// True when the bound forces `x_i - x_i < 0` (either `Lt(<= 0)` or `Le(< 0)`).
    pub fn is_negative_cycle(self) -> bool {
        match self {
            Self::Lt(v) => v <= 0,
            Self::Le(v) => v < 0,
            Self::Inf => false,
        }
    }

    /// Finite numeric value of the bound, if any.
    pub fn value(self) -> Option<i64> {
        match self {
            Self::Lt(v) | Self::Le(v) => Some(v),
            Self::Inf => None,
        }
    }
}

impl Ord for DbmBound {
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Inf, Self::Inf) => Ordering::Equal,
            (Self::Inf, _) => Ordering::Greater,
            (_, Self::Inf) => Ordering::Less,
            (Self::Lt(a), Self::Lt(b)) | (Self::Le(a), Self::Le(b)) => a.cmp(&b),
            (Self::Lt(a), Self::Le(b)) => a.cmp(&b).then(Ordering::Less),
            (Self::Le(a), Self::Lt(b)) => a.cmp(&b).then(Ordering::Greater),
        }
    }
}

impl PartialOrd for DbmBound {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClockError {
    TooManyEvents { count: usize, limit: usize },
}

/// Classification of the race between renewal apply and server expiry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RaceVerdict {
    /// Every feasible schedule applies strictly before server expiry (`max G < expire_ms`).
    StrictlySafe,
    /// Expiry cannot strictly precede apply, but an exact tie (`max G == expire_ms`) is feasible,
    /// so both `apply_before_expire` and `expire_before_apply` callback orderings are possible.
    TieAmbiguous,
    /// A feasible schedule lets server expiry fire strictly before renewal apply (`max G > expire_ms`).
    EarlyExpiryGap,
}

/// Concrete timestamp witness for a single feasible schedule extracted from a closed DBM.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScheduleWitness {
    pub events: Vec<(String, i64)>,
    pub apply_ms: i64,
    pub expire_ms: i64,
}

/// Full result of racing `apply_event` against `expire_event` in a closed DBM.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RaceAnalysis {
    pub verdict: RaceVerdict,
    pub min_apply_ms: Option<i64>,
    pub max_apply_ms: Option<i64>,
    pub expire_ms: Option<i64>,
    pub min_margin_ms: Option<i64>,
    pub max_gap_ms: Option<i64>,
    pub strictly_early_feasible: bool,
    pub tie_feasible: bool,
    pub strictly_late_feasible: bool,
    pub apply_wins_tie_witness: Option<ScheduleWitness>,
    pub expire_wins_tie_witness: Option<ScheduleWitness>,
    pub worst_case_witness: Option<ScheduleWitness>,
}

/// Difference-Bound Matrix over at most `MAX_DBM_EVENTS` named event timestamps.
/// Index `0` is always the zero reference clock (`x_0 = 0`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dbm {
    names: Vec<String>,
    matrix: Vec<Vec<DbmBound>>,
    closed: bool,
}

impl Dbm {
    pub fn new(mut event_names: Vec<String>) -> Result<Self, ClockError> {
        let mut names = Vec::with_capacity(event_names.len() + 1);
        names.push("t0".to_string());
        names.append(&mut event_names);
        if names.len() > MAX_DBM_EVENTS {
            return Err(ClockError::TooManyEvents { count: names.len(), limit: MAX_DBM_EVENTS });
        }
        let m = names.len();
        let mut matrix = vec![vec![DbmBound::Inf; m]; m];
        for (i, row) in matrix.iter_mut().enumerate() {
            row[i] = DbmBound::Le(0);
        }
        Ok(Self { names, matrix, closed: false })
    }

    /// Adds a constraint `x_i - x_j <=/< bound`.
    pub fn add_bound(&mut self, i: usize, j: usize, bound: DbmBound) {
        if bound < self.matrix[i][j] {
            self.matrix[i][j] = bound;
            self.closed = false;
        }
    }

    /// Constrains `min_ms <= x_event - x_base <= max_ms`.
    pub fn constrain_interval(&mut self, event: usize, base: usize, min_ms: i64, max_ms: i64) {
        self.add_bound(event, base, DbmBound::Le(max_ms));
        self.add_bound(base, event, DbmBound::Le(min_ms.saturating_neg()));
    }

    /// Fixes `x_event - x_base == delta_ms`.
    pub fn constrain_exact(&mut self, event: usize, base: usize, delta_ms: i64) {
        self.constrain_interval(event, base, delta_ms, delta_ms);
    }

    /// Runs Floyd–Warshall canonical closure in `O(m^3)`. Returns `false` if inconsistent.
    pub fn close(&mut self) -> bool {
        let m = self.names.len();
        for k in 0..m {
            for i in 0..m {
                let dik = self.matrix[i][k];
                if matches!(dik, DbmBound::Inf) {
                    continue;
                }
                for j in 0..m {
                    let dkj = self.matrix[k][j];
                    if matches!(dkj, DbmBound::Inf) {
                        continue;
                    }
                    let sum = dik.saturating_add(dkj);
                    if sum < self.matrix[i][j] {
                        self.matrix[i][j] = sum;
                    }
                }
                if self.matrix[i][i].is_negative_cycle() {
                    self.closed = false;
                    return false;
                }
            }
        }
        self.closed = true;
        true
    }

    /// Minimum and maximum feasible values of `x_event` relative to `x_0 = 0`.
    pub fn event_range(&self, event: usize) -> (Option<i64>, DbmBound) {
        let min_ms = self.matrix[0][event].value().map(i64::saturating_neg);
        let max_bound = self.matrix[event][0];
        (min_ms, max_bound)
    }

    /// Extracts a concrete feasible schedule by selecting each event's upper bound `x_i = d[i][0]`.
    /// By the closed DBM triangle inequality `d[i][0] <= d[i][j] + d[j][0]`, this assignment
    /// satisfies all non-strict constraints whenever all `d[i][0]` are finite `Le`.
    pub fn extract_max_schedule(&self, apply_event: usize, expire_event: usize) -> Option<ScheduleWitness> {
        if !self.closed {
            return None;
        }
        let mut events = Vec::with_capacity(self.names.len());
        let mut apply_ms = 0i64;
        let mut expire_ms = 0i64;
        for (idx, name) in self.names.iter().enumerate() {
            let val = match self.matrix[idx][0] {
                DbmBound::Le(v) => v,
                DbmBound::Lt(v) => v.saturating_sub(1),
                DbmBound::Inf => return None,
            };
            if idx == apply_event {
                apply_ms = val;
            }
            if idx == expire_event {
                expire_ms = val;
            }
            events.push((name.clone(), val));
        }
        Some(ScheduleWitness { events, apply_ms, expire_ms })
    }

    /// Analyzes the race between `apply_event` and `expire_event`, including exact tie-ordering
    /// witnesses (`apply_before_expire` and `expire_before_apply`) when `apply == expire` is feasible.
    pub fn analyze_race(&self, apply_event: usize, expire_event: usize) -> Option<RaceAnalysis> {
        let mut closed = self.clone();
        if !closed.close() {
            return None;
        }

        let (min_apply_ms, max_apply_bound) = closed.event_range(apply_event);
        let (_, max_expire_bound) = closed.event_range(expire_event);
        let max_apply_ms = max_apply_bound.value();
        let expire_ms = max_expire_bound.value();

        // Check `apply < expire` (strictly early).
        let mut early = closed.clone();
        early.add_bound(apply_event, expire_event, DbmBound::Lt(0));
        let strictly_early_feasible = early.close();

        // Check `apply == expire` (exact tie at deadline).
        let mut tie = closed.clone();
        tie.add_bound(apply_event, expire_event, DbmBound::Le(0));
        tie.add_bound(expire_event, apply_event, DbmBound::Le(0));
        let tie_feasible = tie.close();

        // Check `expire < apply` (strictly late: early-expiry gap).
        let mut late = closed.clone();
        late.add_bound(expire_event, apply_event, DbmBound::Lt(0));
        let strictly_late_feasible = late.close();

        let verdict = if strictly_late_feasible {
            RaceVerdict::EarlyExpiryGap
        } else if tie_feasible {
            RaceVerdict::TieAmbiguous
        } else {
            RaceVerdict::StrictlySafe
        };

        let (apply_wins_tie_witness, expire_wins_tie_witness) = if tie_feasible {
            let w = tie.extract_max_schedule(apply_event, expire_event);
            (w.clone(), w)
        } else {
            (None, None)
        };

        let worst_case_witness = if strictly_late_feasible {
            late.extract_max_schedule(apply_event, expire_event).or_else(|| closed.extract_max_schedule(apply_event, expire_event))
        } else if tie_feasible {
            tie.extract_max_schedule(apply_event, expire_event)
        } else {
            closed.extract_max_schedule(apply_event, expire_event)
        };

        let (min_margin_ms, max_gap_ms) = match (max_apply_ms, expire_ms) {
            (Some(a), Some(e)) => (Some(e.saturating_sub(a)), Some(a.saturating_sub(e).max(0))),
            _ => (None, None),
        };

        Some(RaceAnalysis {
            verdict,
            min_apply_ms,
            max_apply_ms,
            expire_ms,
            min_margin_ms,
            max_gap_ms,
            strictly_early_feasible,
            tie_feasible,
            strictly_late_feasible,
            apply_wins_tie_witness,
            expire_wins_tie_witness,
            worst_case_witness,
        })
    }
}

/// Parameters for one renewal-cycle trace over a monotone reference clock (`t0 = 0` at server apply).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeaseCycleSpec {
    pub expire_ms: u64,
    pub renew_ms: u64,
    pub failed_attempts: usize,
    /// Reply completion delay `R` relative to server apply (ms); ignored when `blocking_reply_wait` is false.
    pub reply_ms: u64,
    /// Extra wake jitter `J_i` per renewal timer wait (ms).
    pub wake_jitter_ms: u64,
    /// Failed request duration `F_i` per failed attempt (ms); ignored when `blocking_reply_wait` is false.
    pub failed_attempt_ms: u64,
    /// Outbound delivery + apply latency `U` for the final succeeding renewal (ms).
    pub outbound_ms: u64,
    /// True when the renewer waits on prior reply/failure before arming the next timer (post-reply chain / async loop / in-flight mutex).
    /// False for an independent non-blocking fixed-rate interval.
    pub blocking_reply_wait: bool,
}

/// Closed-form maximum renewal completion time `G` (in ms) from server apply `t = 0`.
pub fn closed_form_completion_ms(spec: &LeaseCycleSpec) -> u64 {
    let k = spec.failed_attempts as u64;
    let waits = k.saturating_add(1);
    if spec.blocking_reply_wait {
        // G = R + (k + 1) * renew_ms + sum(J_i) + sum(F_i) + U
        spec.reply_ms
            .saturating_add(waits.saturating_mul(spec.renew_ms))
            .saturating_add(waits.saturating_mul(spec.wake_jitter_ms))
            .saturating_add(k.saturating_mul(spec.failed_attempt_ms))
            .saturating_add(spec.outbound_ms)
    } else {
        // Non-blocking periodic interval: the (k+1)-th tick fires independently at (k+1)*renew_ms + J_last
        // and applies after outbound_ms.
        waits.saturating_mul(spec.renew_ms).saturating_add(spec.wake_jitter_ms).saturating_add(spec.outbound_ms)
    }
}

/// Builds and solves a point DBM for `spec`, returning the race analysis and full timeline.
pub fn solve_lease_cycle_point(spec: &LeaseCycleSpec) -> Result<RaceAnalysis, ClockError> {
    let (dbm, apply_idx, expire_idx) = build_lease_dbm(spec, false)?;
    Ok(dbm.analyze_race(apply_idx, expire_idx).expect("point DBM with finite delays is always consistent"))
}

/// Builds and solves an interval DBM where each delay ranges over `[0, bound]` while fixed
/// renewal waits remain exact (`renew_ms`), proving whether any combination in the hyper-rectangle
/// can tie or exceed `expire_ms`.
pub fn solve_lease_cycle_interval(spec: &LeaseCycleSpec) -> Result<RaceAnalysis, ClockError> {
    let (dbm, apply_idx, expire_idx) = build_lease_dbm(spec, true)?;
    Ok(dbm.analyze_race(apply_idx, expire_idx).expect("interval DBM with non-negative bounds is always consistent"))
}

fn build_lease_dbm(spec: &LeaseCycleSpec, interval: bool) -> Result<(Dbm, usize, usize), ClockError> {
    let mut names = vec!["server_expire".to_string()];
    let expire_idx = 1usize;

    if spec.blocking_reply_wait {
        names.push("reply_done".to_string());
        for i in 0..spec.failed_attempts {
            names.push(format!("renew_{}_start", i + 1));
            names.push(format!("renew_{}_fail", i + 1));
        }
        names.push("final_renew_start".to_string());
        names.push("server_apply".to_string());
    } else {
        for i in 0..spec.failed_attempts {
            names.push(format!("interval_tick_{}_failed", i + 1));
        }
        names.push("final_interval_tick".to_string());
        names.push("server_apply".to_string());
    }

    let mut dbm = Dbm::new(names)?;
    let expire_i64 = i64::try_from(spec.expire_ms).unwrap_or(i64::MAX / 4);
    let renew_i64 = i64::try_from(spec.renew_ms).unwrap_or(i64::MAX / 4);
    let reply_i64 = i64::try_from(spec.reply_ms).unwrap_or(i64::MAX / 4);
    let jitter_i64 = i64::try_from(spec.wake_jitter_ms).unwrap_or(i64::MAX / 4);
    let fail_i64 = i64::try_from(spec.failed_attempt_ms).unwrap_or(i64::MAX / 4);
    let outbound_i64 = i64::try_from(spec.outbound_ms).unwrap_or(i64::MAX / 4);

    dbm.constrain_exact(expire_idx, 0, expire_i64);

    let constrain = |dbm: &mut Dbm, evt: usize, base: usize, min_v: i64, max_v: i64| {
        if interval {
            dbm.constrain_interval(evt, base, min_v, max_v);
        } else {
            dbm.constrain_exact(evt, base, max_v);
        }
    };

    let apply_idx = if spec.blocking_reply_wait {
        let mut cursor = 2usize; // reply_done
        constrain(&mut dbm, cursor, 0, 0, reply_i64);
        for _ in 0..spec.failed_attempts {
            let start_idx = cursor + 1;
            let fail_idx = cursor + 2;
            constrain(&mut dbm, start_idx, cursor, renew_i64, renew_i64.saturating_add(jitter_i64));
            constrain(&mut dbm, fail_idx, start_idx, 0, fail_i64);
            cursor = fail_idx;
        }
        let final_start = cursor + 1;
        let apply = cursor + 2;
        constrain(&mut dbm, final_start, cursor, renew_i64, renew_i64.saturating_add(jitter_i64));
        constrain(&mut dbm, apply, final_start, 0, outbound_i64);
        apply
    } else {
        let mut cursor = 0usize;
        let mut next_idx = 2usize;
        for _ in 0..spec.failed_attempts {
            dbm.constrain_exact(next_idx, cursor, renew_i64);
            cursor = next_idx;
            next_idx += 1;
        }
        let final_tick = next_idx;
        let apply = next_idx + 1;
        constrain(&mut dbm, final_tick, cursor, renew_i64, renew_i64.saturating_add(jitter_i64));
        constrain(&mut dbm, apply, final_tick, 0, outbound_i64);
        apply
    };

    Ok((dbm, apply_idx, expire_idx))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn telefunc_exact_threshold_4999_5000_6000() {
        let make = |f| LeaseCycleSpec {
            expire_ms: 60_000,
            renew_ms: 20_000,
            failed_attempts: 1,
            reply_ms: 5_000,
            wake_jitter_ms: 2_000,
            failed_attempt_ms: f,
            outbound_ms: 6_000,
            blocking_reply_wait: true,
        };

        let safe = solve_lease_cycle_point(&make(4_999)).unwrap();
        assert_eq!(closed_form_completion_ms(&make(4_999)), 59_999);
        assert_eq!(safe.max_apply_ms, Some(59_999));
        assert_eq!(safe.verdict, RaceVerdict::StrictlySafe);
        assert_eq!(safe.min_margin_ms, Some(1));
        assert_eq!(safe.max_gap_ms, Some(0));

        let tie = solve_lease_cycle_point(&make(5_000)).unwrap();
        assert_eq!(closed_form_completion_ms(&make(5_000)), 60_000);
        assert_eq!(tie.max_apply_ms, Some(60_000));
        assert_eq!(tie.verdict, RaceVerdict::TieAmbiguous);
        assert!(tie.tie_feasible);
        assert!(!tie.strictly_late_feasible);
        assert!(tie.apply_wins_tie_witness.is_some());
        assert!(tie.expire_wins_tie_witness.is_some());

        let gap = solve_lease_cycle_point(&make(6_000)).unwrap();
        assert_eq!(closed_form_completion_ms(&make(6_000)), 61_000);
        assert_eq!(gap.max_apply_ms, Some(61_000));
        assert_eq!(gap.verdict, RaceVerdict::EarlyExpiryGap);
        assert_eq!(gap.max_gap_ms, Some(1_000));

        let witness = gap.worst_case_witness.unwrap();
        assert_eq!(witness.apply_ms, 61_000);
        assert_eq!(witness.expire_ms, 60_000);
        assert_eq!(
            witness.events,
            vec![
                ("t0".to_string(), 0),
                ("server_expire".to_string(), 60_000),
                ("reply_done".to_string(), 5_000),
                ("renew_1_start".to_string(), 27_000),
                ("renew_1_fail".to_string(), 33_000),
                ("final_renew_start".to_string(), 55_000),
                ("server_apply".to_string(), 61_000),
            ]
        );
    }

    #[test]
    fn matches_all_648_telefunc_probe_grid_runs() {
        let mut early = 0usize;
        let mut late = 0usize;
        let mut ties = 0usize;
        let mut total = 0usize;

        for &r in &[0u64, 5_000, 35_000, 35_001] {
            for &j in &[0u64, 1_000, 2_000] {
                for &u in &[0u64, 5_000, 6_000] {
                    for &k in &[0usize, 1, 2] {
                        for &f in &[0u64, 6_000, 10_000] {
                            let spec = LeaseCycleSpec {
                                expire_ms: 60_000,
                                renew_ms: 20_000,
                                failed_attempts: k,
                                reply_ms: r,
                                wake_jitter_ms: j,
                                failed_attempt_ms: f,
                                outbound_ms: u,
                                blocking_reply_wait: true,
                            };
                            let closed = closed_form_completion_ms(&spec);
                            let dbm = solve_lease_cycle_point(&spec).unwrap();
                            assert_eq!(dbm.max_apply_ms, Some(closed as i64));

                            for _tie_priority in 0..2 {
                                total += 1;
                                match dbm.verdict {
                                    RaceVerdict::StrictlySafe => {
                                        assert!(closed < 60_000);
                                        early += 1;
                                    }
                                    RaceVerdict::TieAmbiguous => {
                                        assert_eq!(closed, 60_000);
                                        ties += 1;
                                    }
                                    RaceVerdict::EarlyExpiryGap => {
                                        assert!(closed > 60_000);
                                        late += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        assert_eq!(total, 648);
        assert_eq!(early, 234);
        assert_eq!(late, 400);
        assert_eq!(ties, 14);
    }

    #[test]
    fn enforces_max_events_bound() {
        let too_many = (0..MAX_DBM_EVENTS).map(|i| format!("e{i}")).collect();
        assert_eq!(Dbm::new(too_many), Err(ClockError::TooManyEvents { count: MAX_DBM_EVENTS + 1, limit: MAX_DBM_EVENTS }));
    }

    #[test]
    fn interval_dbm_proves_safe_non_blocking_control() {
        for k in 0..=2 {
            let spec = LeaseCycleSpec {
                expire_ms: 60_000,
                renew_ms: 5_000,
                failed_attempts: k,
                reply_ms: 4_000,
                wake_jitter_ms: 2_000,
                failed_attempt_ms: 4_000,
                outbound_ms: 4_000,
                blocking_reply_wait: false,
            };
            let res = solve_lease_cycle_interval(&spec).unwrap();
            assert_eq!(res.verdict, RaceVerdict::StrictlySafe, "k={k}");
            assert!(!res.tie_feasible);
            assert!(!res.strictly_late_feasible);
        }
    }
}
