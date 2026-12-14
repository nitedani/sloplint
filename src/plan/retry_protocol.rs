//! Planner solver (`ConsolidateRetryProtocol`) for `duplicate-retry-protocol`.
//!
//! Synthesizes a private parameterized `writeCycle` kernel driven by a discriminated site union
//! and verifies the multi-file edit on the Board through `Judge::judge` (TS 7.1 Oracle + full rules).

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::retry_protocol::synthesize_retry_protocol;
use crate::model::FileId;
use crate::rules::retry_protocol::{RULE, detect};
use std::collections::BTreeMap;

pub struct ConsolidateRetryProtocol;

impl Generator for ConsolidateRetryProtocol {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let mut by_site: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (aim, rep) in cx.reported.iter().enumerate() {
            if rep.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = cx.program.file(&rep.finding.path) else { continue };
            by_site.entry((file, rep.finding.span.start, rep.finding.span.end)).or_default().push(aim);
        }
        if by_site.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for group in detect(cx.program) {
            if cx.budget.expired() {
                break;
            }
            let primary = &group.members[0];
            let lp = &cx.program.files[primary.file].retry_protocol.loops[primary.loop_index];
            let key = (primary.file, lp.span.start, lp.span.end);
            let Some(aims) = by_site.remove(&key) else { continue };
            let Some(cand) = synthesize_retry_protocol(cx.program, &group) else { continue };
            if let Some(mv) = semantic_move(cx.program, MoveKind::CleanArchitecture, aims, cand) {
                moves.push(mv);
            }
        }
        moves
    }
}
