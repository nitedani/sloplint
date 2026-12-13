//! `replace-chunk`: rewrites that keep evaluation order by construction, with their exact text.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step};
use crate::finding::Span;
use crate::front::local::redundant_array_pass;
use crate::model::FileId;
use std::collections::BTreeMap;

pub struct ReplaceChunk;

/// Rules whose findings are an array pass `redundant_array_pass::rewrites` can replace.
const ARRAY_PASSES: &[&str] = &["filter-first", "redundant-array-pass"];

/// A replaced chunk longer than this is shown by its place alone.
const SHOWN: usize = 60;

impl Generator for ReplaceChunk {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut by_file: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
        for (aim, reported) in cx.reported.iter().enumerate() {
            if let Some(file) = program.file(&reported.finding.path).filter(|_| ARRAY_PASSES.contains(&reported.finding.rule.name())) {
                by_file.entry(file).or_default().push(aim);
            }
        }
        let mut moves = Vec::new();
        for (file, aims) in by_file {
            let path = &program.files[file].path;
            let Some(text) = program.snapshot.text(path) else { continue };
            let spans: Vec<(u32, u32)> =
                aims.iter().map(|&aim| (cx.reported[aim].finding.span.start, cx.reported[aim].finding.span.end)).collect();
            let mut chunks: Vec<(Span, usize, String)> = aims
                .iter()
                .zip(redundant_array_pass::rewrites(&program.files[file], text, &spans))
                .filter_map(|(&aim, replaced)| Some((cx.reported[aim].finding.span, aim, replaced?)))
                .collect();
            // Of two findings on one chunk, or nested ones, the outer is rewritten: the text of an
            // inner edit would be stale once the outer applies.
            chunks.sort_by_key(|(span, aim, _)| (span.start, std::cmp::Reverse(span.end), *aim));
            let mut end = 0;
            for (span, aim, replaced) in chunks {
                if span.start < end {
                    continue;
                }
                end = span.end;
                let old = &text[span.start as usize..span.end as usize];
                let step = match old.len() <= SHOWN && !old.contains('\n') {
                    true => format!("replace `{old}` with `{replaced}` at {path}:{}", span.line),
                    false => format!("replace the expression at {path}:{} with the text below", span.line),
                };
                moves.push(Move {
                    kind: MoveKind::ReplaceChunk,
                    edits: vec![Edit::Rewrite { file, span, text: replaced.clone() }],
                    aims: vec![aim],
                    proof: Proof::OrderKept,
                    steps: vec![Step { text: step, at: Some((file, span)) }],
                    text: Some(replaced),
                });
            }
        }
        moves
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Edit, Generator, PlanCx};
    use super::ReplaceChunk;
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    /// The rule of each reported finding, and the text of each move: the file with its edit applied.
    fn rewritten(text: &str) -> (Vec<String>, Vec<String>) {
        let snapshot = Snapshot::from_texts(&[("package.json", r#"{ "name": "app", "private": true }"#), ("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let reported = crate::diff::full_scan(&analysis.program, analysis.findings, &policy);
        let targets = Targets { list: Vec::new(), of: vec![None; reported.len()], health: None };
        let cx = PlanCx {
            program: &analysis.program,
            policy: &policy,
            reported: &reported,
            targets: &targets,
            budget: crate::plan::Budget::unlimited(),
        };
        let moves = ReplaceChunk.seeds(&cx);
        let applied = moves
            .iter()
            .map(|m| match &m.edits[..] {
                [Edit::Rewrite { span, text: replaced, .. }] => {
                    format!("{}{replaced}{}", &text[..span.start as usize], &text[span.end as usize..])
                }
                edits => panic!("a rewrite is one edit: {edits:?}"),
            })
            .collect();
        (reported.iter().map(|r| r.finding.rule.name().to_string()).collect(), applied)
    }

    #[test]
    fn a_reading_callback_becomes_find_some_or_flat_map() {
        let text = "type T = { done: boolean; tags: string[] }\n\
            export const first = () => [{done:true}].filter((t) => t.done)[0]\n\
            export const none = (ts: T[], tag: string) => ts.filter((t) => t.tags.includes(tag)).length === 0\n\
            export const any = (ts: T[]) => Boolean(ts.filter((t) => !t.done).length)\n\
            export const tags = (ts: T[]) => ts.map((t) => t.tags).flat()\n";
        let (_, applied) = rewritten(text);
        let lines: Vec<&str> =
            applied.iter().flat_map(|a| a.lines().zip(text.lines()).filter(|(new, old)| new != old).map(|(new, _)| new)).collect();
        assert_eq!(
            lines,
            [
                "export const first = () => [{done:true}].find((t) => t.done)",
                "export const none = (ts: T[], tag: string) => !ts.some((t) => t.tags.includes(tag))",
                "export const any = (ts: T[]) => ts.some((t) => !t.done)",
                "export const tags = (ts: T[]) => ts.flatMap((t) => t.tags)",
            ]
        );
    }

    #[test]
    fn an_effectful_callback_keeps_its_filter() {
        let text = "export function first(ids: string[], seen: string[]) {\n  return ids.filter((id) => {\n    seen.push(id)\n    return id.length > 2\n  })[0]\n}\n";
        let (rules, applied) = rewritten(text);
        assert!(!rules.contains(&"filter-first".to_string()), "{rules:?}");
        assert_eq!(applied, Vec::<String>::new());
    }

    #[test]
    fn of_nested_passes_the_outer_is_rewritten() {
        let text =
            "export const live = (xs: { ys: number[] }[]) => xs.map((x) => (x.ys.filter((y) => y > 0).length > 0 ? [x] : [])).flat()\n";
        let (rules, applied) = rewritten(text);
        assert_eq!(rules.iter().filter(|r| *r == "redundant-array-pass").count(), 2);
        assert_eq!(
            applied,
            ["export const live = (xs: { ys: number[] }[]) => xs.flatMap((x) => (x.ys.filter((y) => y > 0).length > 0 ? [x] : []))\n"]
        );
    }
}
