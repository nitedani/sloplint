//! Canonical finding ordering: structural findings first, then highest impact first.

use crate::diff::Reported;
use crate::finding::Status;
use crate::impact;
use crate::output::Sort;
use crate::rules::Lane;
use std::cmp::Reverse;

/// Kept only as a compile bridge for non-owned integration tests until stream integration.
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LaneFilter {
    All,
}

pub fn lane(r: &Reported) -> Lane {
    r.finding.rule.rule().lane
}

/// Sorts findings into the single canonical order every format shows them in.
pub fn arrange(reported: &mut [Reported], _sort: Sort, model: &impact::Model) {
    reported.sort_by_cached_key(|r| {
        let f = &r.finding;
        let worsened = r.status == Status::Worsened;
        (lane(r), Reverse(model.score(r)), worsened, f.path.clone(), f.span, f.rule, f.content)
    });
}
