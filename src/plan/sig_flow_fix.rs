//! `refactor-signature`, `protect-mutation`, `flatten-control-flow`: S4 + S6 + S10 generator (+ N04 + N17).

use super::{Generator, Move, PlanCx};

pub struct RefactorSigMutationFlow;

impl Generator for RefactorSigMutationFlow {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
