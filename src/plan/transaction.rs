//! Planner solver (`RepairTransactionId`) for `transaction-id-lost`.
//!
//! Synthesizes verified `param ?? this.<txField>` (or `this.<txField>`) fallbacks at
//! transaction-scoped session sinks and verifies them on the Board through `Judge::judge`.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::transaction::synthesize_fallback;
use crate::model::FileId;
use crate::rules::transaction::{RULE, detect};
use std::collections::BTreeMap;

pub struct RepairTransactionId;

impl Generator for RepairTransactionId {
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
        for loss in detect(cx.program) {
            if cx.budget.expired() {
                break;
            }
            let Some(site) = &loss.rewrite else { continue };
            let key = (loss.session_file, loss.sink_span.start, loss.sink_span.end);
            let Some(aims) = by_site.remove(&key) else { continue };
            let Some(cand) = synthesize_fallback(cx.program, loss.session_file, site, &loss.tx_field) else {
                continue;
            };
            if let Some(mv) = semantic_move(cx.program, MoveKind::RepairSafety, aims, cand) {
                moves.push(mv);
            }
        }
        moves
    }
}
