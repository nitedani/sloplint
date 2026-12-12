//! The blunder filter: a candidate is dropped when the position after it is worse on any check.

use super::{Board, Move, PlanCx};

#[allow(dead_code, reason = "the v4 streams read it")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Blunder {
    /// A runtime cycle appears or grows, in files.
    CycleGrows { before: u32, after: u32 },
    /// A rechecked rule reports worse, or newly.
    RuleWorsens { rule: &'static str },
    /// Code moved and nothing fell: the closure audit calls it relocated.
    OnlyMoves,
    /// A new export on a root's interface.
    Widens { name: String },
    /// A moved declaration runs code at load, or is a `let`, and another module reads it at load.
    LoadOrder { name: String },
    /// A rewrite needs an API the package's targets lack.
    Environment { api: &'static str },
    /// No part of a split is imported from outside its siblings.
    Satellite,
}

/// Why the move from `before` to `after` is a blunder, if it is one.
#[allow(dead_code, reason = "the v4 streams read it")]
pub fn check(_before: &Board, _after: &Board, _candidate: &Move, _cx: &PlanCx) -> Option<Blunder> {
    None
}
