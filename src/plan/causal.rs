//! The causal finding graph: each reported finding linked to the declarations it is about, by
//! typed relations read from facts, and the clusters those links form.

use super::{Board, Cluster, Link, PlanCx};

pub fn links(_board: &Board, _cx: &PlanCx) -> Vec<Link> {
    Vec::new()
}

/// Root declarations with three or more findings from two or more files through one causal relation.
pub fn clusters(_cx: &PlanCx, _links: &[Link]) -> Vec<Cluster> {
    Vec::new()
}
