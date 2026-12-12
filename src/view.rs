//! The order findings are shown in and how many the text shows: shape before local, and within a
//! lane and priority every rule's worst finding before any rule's second, so one rule cannot fill
//! the screen.

use crate::diff::Reported;
use crate::finding::{RuleId, Status};
use crate::output::Sort;
use crate::rules::{Lane, Priority};
use std::cmp::Reverse;
use std::collections::BTreeMap;

/// The text lists at most this many local findings of one rule and priority.
pub const RULE_CAP: usize = 5;

#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum LaneFilter {
    All,
    Shape,
    Local,
}

impl LaneFilter {
    pub fn admits(self, lane: Lane) -> bool {
        match self {
            LaneFilter::All => true,
            LaneFilter::Shape => lane == Lane::Shape,
            LaneFilter::Local => lane == Lane::Local,
        }
    }
}

pub fn lane(r: &Reported) -> Lane {
    r.finding.rule.rule().lane
}

/// Sorts findings into the order every format shows them in.
pub fn arrange(reported: &mut Vec<Reported>, sort: Sort) {
    match sort {
        Sort::Path => reported.sort_by(|a, b| {
            let (a, b) = (&a.finding, &b.finding);
            (&a.path, a.span, a.rule).cmp(&(&b.path, b.span, b.rule))
        }),
        Sort::Priority => {
            reported.sort_by(|a, b| worst_first(a).cmp(&worst_first(b)));
            let mut ranked: Vec<(usize, Reported)> = Vec::with_capacity(reported.len());
            for r in reported.drain(..) {
                let rank = match ranked.last() {
                    Some((rank, last)) if bucket(last) == bucket(&r) => rank + 1,
                    _ => 0,
                };
                ranked.push((rank, r));
            }
            ranked.sort_by(|(ra, a), (rb, b)| (lane(a), a.priority, ra, a.finding.rule).cmp(&(lane(b), b.priority, rb, b.finding.rule)));
            reported.extend(ranked.into_iter().map(|(_, r)| r));
        }
    }
}

fn bucket(r: &Reported) -> (Lane, Priority, RuleId) {
    (lane(r), r.priority, r.finding.rule)
}

/// Within a rule's bucket: new before worsened, then the largest measure.
fn worst_first(r: &Reported) -> impl Ord + '_ {
    let f = &r.finding;
    let worsened = r.status == Status::Worsened;
    (bucket(r), worsened, Reverse(f.measure), &f.path, f.span, f.content)
}

/// How many refactor targets and local findings `--top n` shows: the shape lane gets 60%, rounded
/// up, and either lane's unused share goes to the other.
pub fn split_top(n: usize, targets: usize, local: usize) -> (usize, usize) {
    let shape = targets.min(n.saturating_sub(local).max((3 * n).div_ceil(5)));
    (shape, local.min(n - shape))
}

/// The local findings the text lists.
pub struct Page {
    /// By index into the reported findings, in order.
    pub shown: Vec<usize>,
    /// Per priority and rule, the findings past `RULE_CAP`.
    pub capped: BTreeMap<(Priority, RuleId), usize>,
}

/// Pages `listed`, indexes in display order, keeping `RULE_CAP` per rule and priority when `cap` holds.
pub fn page(reported: &[Reported], listed: impl IntoIterator<Item = usize>, cap: bool) -> Page {
    let mut page = Page { shown: Vec::new(), capped: BTreeMap::new() };
    let mut seen: BTreeMap<(Priority, RuleId), usize> = BTreeMap::new();
    for i in listed {
        let r = &reported[i];
        let count = seen.entry((r.priority, r.finding.rule)).or_default();
        *count += 1;
        if cap && *count > RULE_CAP {
            *page.capped.entry((r.priority, r.finding.rule)).or_default() += 1;
        } else {
            page.shown.push(i);
        }
    }
    page
}
