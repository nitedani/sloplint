//! `replace-chunk`: rewrites that keep evaluation order by construction, with their exact text.

use super::{Board, Generator, Move, PlanCx};

pub struct ReplaceChunk;

impl Generator for ReplaceChunk {
    fn generate(&self, _board: &Board, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
