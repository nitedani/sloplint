//! `repair-async`: S7 semantic async & promise repair generator (+ N06 + N15).

use super::{Generator, Move, PlanCx};

pub struct RepairAsync;

impl Generator for RepairAsync {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
