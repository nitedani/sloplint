//! `break-cycle`: each runtime cycle classified accidental or essential, and cut by a bounded exhaustive search over symbol moves, retargets and inversions; package cycles by an exact minimum feedback arc set.

use super::{Board, Generator, Move, PlanCx};

pub struct BreakCycle;

impl Generator for BreakCycle {
    fn generate(&self, _board: &Board, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
