//! The order findings are shown in: shape before local, and within a lane and priority the
//! highest impact first.

use crate::diff::Reported;
use crate::finding::Status;
use crate::impact;
use crate::output::Sort;
use crate::rules::Lane;
use std::cmp::Reverse;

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
pub fn arrange(reported: &mut [Reported], sort: Sort, model: &impact::Model) {
    match sort {
        Sort::Path => reported.sort_by(|a, b| {
            let (a, b) = (&a.finding, &b.finding);
            (&a.path, a.span, a.rule).cmp(&(&b.path, b.span, b.rule))
        }),
        Sort::Priority => reported.sort_by_cached_key(|r| {
            let f = &r.finding;
            let worsened = r.status == Status::Worsened;
            (lane(r), r.priority, Reverse(model.impact(r)), worsened, f.path.clone(), f.span, f.rule, f.content)
        }),
    }
}

/// How many refactor targets and local findings `--top n` shows: the shape lane gets 60%, rounded
/// up, and either lane's unused share goes to the other.
pub fn split_top(n: usize, targets: usize, local: usize) -> (usize, usize) {
    let shape = targets.min(n.saturating_sub(local).max((3 * n).div_ceil(5)));
    (shape, local.min(n - shape))
}
