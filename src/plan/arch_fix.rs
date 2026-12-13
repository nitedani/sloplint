//! `clean-architecture`: S5 semantic architecture, anti-unification & portability generator (+ N01/N03/N08/N09).

use super::{Generator, Move, PlanCx};

pub struct CleanArchitecture;

impl Generator for CleanArchitecture {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
