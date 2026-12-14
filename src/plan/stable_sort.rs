//! Program rule (`redundant-sort-pass`) and transitivity-checked planner solver
//! (`CollapseStableSorts`) for collapsing pure boolean-promotion `.sort()` chains into one O(n)
//! stable bin-scatter pass while keeping any non-transitive leading comparator intact.

use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::finding::{Finding, Witness};
use crate::front::rewrite::stable_sort::{find_opportunities, synthesize_stable_sort};
use crate::model::{FileId, Program};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "redundant-sort-pass",
    summary: "Three or more consecutive pure boolean `.sort()` passes on the same array can collapse into one linear O(n) stable bin-scatter pass",
    help: "replace the proven-safe boolean-promotion suffix with a single stable bin-scatter pass while keeping any leading non-transitive comparator intact",
    profile: None,
    priority: Priority::P3,
    category: Category::Correctness,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for opp in find_opportunities(program) {
        let path = &program.files[opp.file].path;
        let message = match (&opp.preserved_prefix_name, opp.preserved_prefix_count) {
            (Some(prefix), _) => format!(
                "{} consecutive pure boolean `.sort()` passes on `{}` can collapse into one linear stable bin-scatter pass while keeping `{prefix}` intact",
                opp.collapsed_passes, opp.target_expr
            ),
            (None, n) if n > 0 => format!(
                "{} consecutive pure boolean `.sort()` passes on `{}` can collapse into one linear stable bin-scatter pass while keeping {n} leading comparator{} intact",
                opp.collapsed_passes,
                opp.target_expr,
                if n == 1 { "" } else { "s" }
            ),
            _ => format!(
                "{} consecutive pure boolean `.sort()` passes on `{}` can collapse into one linear stable bin-scatter pass",
                opp.collapsed_passes, opp.target_expr
            ),
        };
        let subject = format!("{}::{}::{}", opp.target_expr, opp.collapsed_passes, opp.preserved_prefix_count);
        let mut finding = Finding::new(&RULE, path, opp.span, &opp.anchor, &subject, message);
        finding.measure = opp.collapsed_passes as u32;
        if let Some(wspan) = opp.witness_span {
            let note = match &opp.preserved_prefix_name {
                Some(prefix) => format!("leading comparator `{prefix}` is not proven transitive and stays intact"),
                None => "leading comparator is not proven transitive and stays intact".to_string(),
            };
            finding.witness.push(Witness { path: path.clone(), span: wspan, note });
        }
        out.push(finding);
    }
}

pub struct CollapseStableSorts;

impl Generator for CollapseStableSorts {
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
        for opp in find_opportunities(cx.program) {
            if cx.budget.expired() {
                break;
            }
            let key = (opp.file, opp.chain_span.0, opp.chain_span.1);
            let Some(aims) = by_site.remove(&key) else { continue };
            if let Some(cand) = synthesize_stable_sort(cx.program, &opp)
                && let Some(mv) = semantic_move(cx.program, MoveKind::FlattenControlFlow, aims, cand)
            {
                moves.push(mv);
            }
        }
        moves
    }
}
