//! A rule's measure on a position, by rule id: whether a move clears a finding, leaves it or makes it worse.

use super::Board;
use crate::finding::Finding;

#[allow(dead_code, reason = "the v4 streams read it")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Cleared,
    Stays(u32),
    Worse(u32),
}

type Recheck = fn(&Board, &Finding) -> Verdict;

/// One entry per rule whose measure the Board can compute.
static RECHECKS: &[(&str, Recheck)] = &[];

/// `None` for a rule with no recheck: a move clears its finding only by deleting the finding's code.
#[allow(dead_code, reason = "the v4 streams read it")]
pub fn recheck(board: &Board, finding: &Finding) -> Option<Verdict> {
    RECHECKS.iter().find(|(rule, _)| *rule == finding.rule.name()).map(|(_, recheck)| recheck(board, finding))
}
