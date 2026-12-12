//! `synthesize-union`: the reachable states of each state machine, factored into independent groups, and a union type per constrained group.

use super::{Board, Generator, Move, PlanCx};

pub struct SynthesizeUnion;

impl Generator for SynthesizeUnion {
    fn generate(&self, _board: &Board, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
