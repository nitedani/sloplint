#![allow(dead_code)]
//! Time budget and accounting for the refactor planner.
//!
//! Analysis and every enabled rule always run to completion. The budget bounds how long the
//! planner spends generating, judging and refining fixes, and records what was checked.

use std::time::{Duration, Instant};

pub const DEFAULT_BUDGET: Duration = Duration::from_secs(20);
pub const RENDER_RESERVE: Duration = Duration::from_millis(250);

/// Wall-clock deadline for one run.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    started: Instant,
    deadline: Option<Instant>,
    limit_ms: Option<u64>,
}

impl Default for Budget {
    fn default() -> Self {
        Self::unlimited()
    }
}

impl Budget {
    /// No time limit: run every round and refinement to completion.
    pub fn unlimited() -> Self {
        Self { started: Instant::now(), deadline: None, limit_ms: None }
    }

    /// Bound the run to `limit` starting from `started` (the process start time).
    pub fn of(limit: Duration, started: Instant) -> Self {
        Self { started, deadline: started.checked_add(limit), limit_ms: Some(limit.as_millis().min(u64::MAX as u128) as u64) }
    }

    pub fn from_option(limit: Option<Duration>, started: Instant) -> Self {
        match limit {
            Some(d) => Self::of(d, started),
            None => Self { started, deadline: None, limit_ms: None },
        }
    }

    pub fn is_limited(&self) -> bool {
        self.deadline.is_some()
    }

    pub fn limit_ms(&self) -> Option<u64> {
        self.limit_ms
    }

    pub fn elapsed(&self) -> Duration {
        self.started.elapsed()
    }

    pub fn elapsed_ms(&self) -> u64 {
        self.started.elapsed().as_millis().min(u64::MAX as u128) as u64
    }

    pub fn left(&self) -> Option<Duration> {
        self.deadline.map(|d| d.saturating_duration_since(Instant::now()))
    }

    pub fn expired(&self) -> bool {
        self.deadline.is_some_and(|d| Instant::now() >= d)
    }

    /// Whether starting work estimated to take `cost` fits before the deadline.
    pub fn admits(&self, cost: Duration) -> bool {
        match self.deadline {
            None => true,
            Some(d) => Instant::now().checked_add(cost).is_some_and(|end| end <= d),
        }
    }
}

/// Dynamic time-budget controller for the merge-queue planner.
/// Tracks the exponential moving average of `Judge::judge` wall cost and reserves escrow
/// for closing endstate verification and output rendering.
#[derive(Clone, Copy, Debug)]
pub struct Escrow {
    budget: Budget,
    ema_judge: Duration,
    ema_full_judge: Duration,
    ema_wave: Duration,
    judge_runs: u32,
}

impl Escrow {
    pub fn new(budget: Budget) -> Self {
        Self { budget, ema_judge: Duration::ZERO, ema_full_judge: Duration::ZERO, ema_wave: Duration::ZERO, judge_runs: 0 }
    }

    pub fn budget(&self) -> Budget {
        self.budget
    }

    pub fn judge_runs(&self) -> u32 {
        self.judge_runs
    }

    pub fn ema_judge(&self) -> Duration {
        self.ema_judge
    }

    pub fn ema_full_judge(&self) -> Duration {
        self.ema_full_judge
    }

    /// Record one completed `Judge::judge` run's observed wall time.
    pub fn record_judge(&mut self, elapsed: Duration) {
        self.record_wave(elapsed, 1);
    }

    /// Record one completed judge run, tracking full-rebuild latency separately from fast-lane
    /// latency so late full judges are never dispatched with insufficient remaining budget.
    pub fn record_judge_kind(&mut self, elapsed: Duration, is_full: bool) {
        self.record_wave(elapsed, 1);
        if is_full {
            self.ema_full_judge = if self.ema_full_judge.is_zero() {
                elapsed
            } else {
                let next_ns = (self.ema_full_judge.as_nanos() * 3 + elapsed.as_nanos()) / 4;
                Duration::from_nanos(next_ns.min(u64::MAX as u128) as u64)
            };
        }
    }

    /// Record a wave of `runs` parallel `Judge::judge` calls that completed in `wall` time.
    /// `ema_wave` tracks parallel wave wall latency while `ema_judge` tracks single-trial cost
    /// for closing endstate escrow.
    pub fn record_wave(&mut self, wall: Duration, runs: u32) {
        let prev = self.judge_runs;
        self.judge_runs = self.judge_runs.saturating_add(runs);
        let per_trial = if runs <= 1 { wall } else { wall / runs.max(1) };
        if prev == 0 {
            self.ema_judge = per_trial;
            self.ema_wave = wall;
        } else {
            let blend = |old: Duration, cur: Duration| {
                let next_ns = (old.as_nanos() * 3 + cur.as_nanos()) / 4;
                Duration::from_nanos(next_ns.min(u64::MAX as u128) as u64)
            };
            self.ema_judge = blend(self.ema_judge, per_trial);
            if runs > 1 {
                self.ema_wave = blend(self.ema_wave, wall);
            }
        }
    }

    /// Whether a wave of `wave_size` parallel trials plus closing escrow fits before the deadline.
    pub fn admits_wave(&self, wave_size: usize, verified_count: usize, needs_compose: bool) -> bool {
        if !self.budget.is_limited() || self.judge_runs == 0 {
            return true;
        }
        let wave_cost = if wave_size <= 1 { self.ema_judge } else { self.ema_wave.max(self.ema_judge) };
        let needed = wave_cost.saturating_add(self.endstate_escrow(verified_count, needs_compose));
        self.budget.admits(needed)
    }

    /// Time reserved for final composed endstate verification (when >= 2 verified moves need
    /// a closing check) plus output rendering.
    pub fn endstate_escrow(&self, verified_count: usize, needs_compose: bool) -> Duration {
        if verified_count >= 2 && needs_compose { self.ema_judge.saturating_add(RENDER_RESERVE) } else { RENDER_RESERVE }
    }

    /// Whether starting another verification trial fits before the deadline after escrow.
    /// Always admits the first judge run so fixable repositories never emit 0 patches.
    pub fn admits_trial(&self, verified_count: usize, needs_compose: bool) -> bool {
        if !self.budget.is_limited() || self.judge_runs == 0 {
            return true;
        }
        let needed = self.ema_judge.saturating_add(self.endstate_escrow(verified_count, needs_compose));
        self.budget.admits(needed)
    }

    /// Whether spare-time refinement (`discover`, prerequisite proving, additional isolation) fits.
    pub fn admits_refinement(&self, verified_count: usize, needs_compose: bool) -> bool {
        if !self.budget.is_limited() {
            return true;
        }
        let needed = self.ema_judge.saturating_add(self.endstate_escrow(verified_count, needs_compose));
        self.budget.admits(needed)
    }
}

/// Complete accounting for how a run spent its time budget and what happened to every candidate.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Spent {
    pub limit_ms: Option<u64>,
    pub analysis_ms: u64,
    pub planning_ms: u64,
    pub complete: bool,
    pub rounds: u32,
    pub judge_runs: u32,
    pub found: u32,
    pub checked: u32,
    pub rejected: u32,
    pub not_reached: u32,
}

/// Parse a CLI or config budget such as `20s`, `60s`, `1m`, `500ms`, `20`, or `none`.
pub fn parse_budget(raw: &str) -> Result<Option<Duration>, String> {
    let s = raw.trim().to_ascii_lowercase();
    if matches!(s.as_str(), "none" | "unlimited" | "off" | "0" | "0s" | "0ms" | "0m") {
        return Ok(None);
    }
    let (num, unit_ms): (&str, u64) = if let Some(n) = s.strip_suffix("ms") {
        (n, 1)
    } else if let Some(n) = s.strip_suffix('s') {
        (n, 1_000)
    } else if let Some(n) = s.strip_suffix('m') {
        (n, 60_000)
    } else if let Some(n) = s.strip_suffix('h') {
        (n, 3_600_000)
    } else {
        (s.as_str(), 1_000)
    };
    let value: u64 =
        num.trim().parse().map_err(|_| format!("invalid budget `{raw}`: expected a duration like 20s, 1m, 500ms, or `none`"))?;
    if value == 0 {
        return Ok(None);
    }
    let ms = value.checked_mul(unit_ms).ok_or_else(|| format!("budget `{raw}` is too large"))?;
    Ok(Some(Duration::from_millis(ms)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_supported_budget_forms() {
        assert_eq!(parse_budget("20s").unwrap(), Some(Duration::from_secs(20)));
        assert_eq!(parse_budget("60s").unwrap(), Some(Duration::from_secs(60)));
        assert_eq!(parse_budget("1m").unwrap(), Some(Duration::from_secs(60)));
        assert_eq!(parse_budget("500ms").unwrap(), Some(Duration::from_millis(500)));
        assert_eq!(parse_budget("15").unwrap(), Some(Duration::from_secs(15)));
        assert_eq!(parse_budget("none").unwrap(), None);
        assert_eq!(parse_budget("unlimited").unwrap(), None);
        assert_eq!(parse_budget("0").unwrap(), None);
        assert!(parse_budget("abc").is_err());
        assert!(parse_budget("-5s").is_err());
    }

    #[test]
    fn unlimited_always_admits_and_never_expires() {
        let b = Budget::unlimited();
        assert!(!b.expired());
        assert!(b.admits(Duration::from_secs(3600)));
        assert_eq!(b.left(), None);
        assert_eq!(b.limit_ms(), None);
    }

    #[test]
    fn escrow_always_admits_first_judge_and_tracks_ema() {
        let expired = Budget::of(Duration::from_millis(1), Instant::now() - Duration::from_secs(1));
        assert!(expired.expired());
        let mut escrow = Escrow::new(expired);
        assert!(escrow.admits_trial(0, false));
        escrow.record_judge(Duration::from_millis(100));
        assert_eq!(escrow.judge_runs(), 1);
        assert_eq!(escrow.ema_judge(), Duration::from_millis(100));
        assert!(!escrow.admits_trial(1, true));
        assert_eq!(escrow.endstate_escrow(1, true), RENDER_RESERVE);
        assert_eq!(escrow.endstate_escrow(2, true), Duration::from_millis(100) + RENDER_RESERVE);
        escrow.record_judge(Duration::from_millis(200));
        assert_eq!(escrow.ema_judge(), Duration::from_millis(125));
    }
}
