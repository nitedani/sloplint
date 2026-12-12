//! `split-module`: single-entry regions of a module's declaration graph, merged and refined under a hard no-cycle check.

use super::{Board, Generator, Move, PlanCx};

pub struct SplitModule;

impl Generator for SplitModule {
    fn generate(&self, _board: &Board, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
