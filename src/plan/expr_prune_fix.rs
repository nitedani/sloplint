//! `replace-chunk` & `prune-local`: S1 bounded local e-graph + S2 local pruning generator (+ N02/N07/N10/N12/N13/N16/N18).

use super::{Generator, Move, PlanCx};

pub struct RewriteExprAndPrune;

impl Generator for RewriteExprAndPrune {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
