#![allow(dead_code)]
//! Time budget and accounting for the refactor planner.
//!
//! Analysis and every enabled rule always run to completion. The budget bounds how long the
//! planner spends generating, judging and refining fixes, and records what was checked.

use std::time::{Duration, Instant};

pub const DEFAULT_BUDGET: Duration = Duration::from_secs(20);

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
        Self {
            started,
            deadline: started.checked_add(limit),
            limit_ms: Some(limit.as_millis().min(u64::MAX as u128) as u64),
        }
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
    let value: u64 = num.trim().parse().map_err(|_| {
        format!("invalid budget `{raw}`: expected a duration like 20s, 1m, 500ms, or `none`")
    })?;
    if value == 0 {
        return Ok(None);
    }
    let ms = value
        .checked_mul(unit_ms)
        .ok_or_else(|| format!("budget `{raw}` is too large"))?;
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
}
