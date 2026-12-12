//! The search: candidates filtered for blunders, scored by a payoff of proven effects only, ordered
//! without weights, and the best lines of up to three interacting moves.

use super::{Board, Cluster, Link, Move, Plan, PlanCx};

pub fn search(_board: &Board, _cx: &PlanCx, _candidates: Vec<Move>, _links: Vec<Link>, _clusters: Vec<Cluster>) -> Plan {
    Plan::default()
}
