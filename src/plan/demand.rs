//! `delete`, `inline` and `extract`: moves that follow from the Demand pass and the clone classes.

use super::{Board, Generator, Move, PlanCx};

pub struct Demand;

impl Generator for Demand {
    fn generate(&self, _board: &Board, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
