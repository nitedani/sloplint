//! `tighten-types`: S3 oracle-proved type-tightening & callsite inference generator (+ N05).

use super::{Generator, Move, PlanCx};

pub struct TightenTypes;

impl Generator for TightenTypes {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
