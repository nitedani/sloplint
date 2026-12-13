//! `repair-safety` & `repair-resource`: S8 resource/React + S9 safety/null/security generator (+ N11 + N14).

use super::{Generator, Move, PlanCx};

pub struct RepairSafetyAndResource;

impl Generator for RepairSafetyAndResource {
    fn seeds(&self, _cx: &PlanCx) -> Vec<Move> {
        Vec::new()
    }
}
