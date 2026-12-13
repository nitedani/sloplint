//! `replace-chunk` & `prune-local`: S1 bounded local e-graph + S2 local pruning generator (+ N02/N07/N10/N12/N13/N16/N18).

use super::intent::IntentMap;
use super::{Generator, Move, MoveKind, PlanCx, Proof, Step, semantic_move};
use crate::front::rewrite::FileRewriteCx;
use crate::front::rewrite::expr_prune::{
    self, ExprFileContext, ExprFinding, FnSummaryInfo, RewriteCategory, fix_markdown_table_row, strip_ai_artifact_marker,
};
use crate::model::{FileId, Program, Throws, Trust};
use rayon::prelude::*;
use std::collections::BTreeMap;

pub struct RewriteExprAndPrune;

impl Generator for RewriteExprAndPrune {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let intent = IntentMap::build(program);
        let mut by_file: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
        let mut markdown_aims: Vec<usize> = Vec::new();
        for (aim, reported) in cx.reported.iter().enumerate() {
            let rule = reported.finding.rule.name();
            if expr_prune::category_of(rule).is_none() {
                continue;
            }
            if let Some(file) = program.file(&reported.finding.path) {
                by_file.entry(file).or_default().push(aim);
            } else if matches!(rule, "broken-markdown-table" | "ai-artifact-leak") {
                markdown_aims.push(aim);
            }
        }

        let by_file_vec: Vec<(FileId, Vec<usize>)> = by_file.into_iter().collect();
        let mut moves: Vec<Move> = by_file_vec
            .into_par_iter()
            .flat_map(|(file, aims)| {
                let mut local = Vec::new();
                let facts = &program.files[file];
                let Some(text) = program.snapshot.text(&facts.path) else { return local };
                let file_cx = FileRewriteCx { file, path: &facts.path, text, facts };
                let expr_ctx = build_file_context(program, &intent, file);
                let findings: Vec<ExprFinding<'_>> = aims
                    .iter()
                    .map(|&aim| {
                        let f = &cx.reported[aim].finding;
                        let witnesses = f.witness.iter().filter(|w| w.path == facts.path).map(|w| (w.span.start, w.span.end)).collect();
                        ExprFinding { aim, rule: f.rule.name(), start: f.span.start, end: f.span.end, message: &f.message, witnesses }
                    })
                    .collect();

                for synth in expr_prune::synthesize_file(&file_cx, &expr_ctx, &findings) {
                    let kind = match synth.category {
                        RewriteCategory::ReplaceExpr => MoveKind::ReplaceChunk,
                        RewriteCategory::PruneLocal => MoveKind::PruneLocal,
                    };
                    if let Some(mv) = semantic_move(program, kind, synth.aims, synth.candidate) {
                        local.push(mv);
                    }
                }
                local
            })
            .collect();

        // Markdown-only findings live in `program.docs` (not `program.files`), so surface exact fixed lines as advice.
        for aim in markdown_aims {
            let f = &cx.reported[aim].finding;
            let Some(doc_text) = program.snapshot.text(&f.path) else { continue };
            if let Some(mv) = synthesize_markdown_move(aim, f, doc_text) {
                moves.push(mv);
            }
        }

        moves
    }
}

fn build_file_context(program: &Program, intent: &IntentMap, file: FileId) -> ExprFileContext {
    let facts = &program.files[file];
    let mod_intent = intent.module(file);
    let package_name = program.workspace.package_of(&facts.path).and_then(|p| p.manifest["name"].as_str()).map(String::from);
    let assert_helper = intent.conventions.assert_helper.as_ref().and_then(|h| intent.convention_import(program, file, h));
    let posix_path_helper = intent.conventions.posix_path_helper.as_ref().and_then(|h| intent.convention_import(program, file, h));

    let mut functions = Vec::new();
    let mut pure_call_spans = Vec::new();
    let mut non_throwing_call_spans = Vec::new();

    for (fn_id, &(f_id, fn_idx)) in program.calls.functions.iter().enumerate() {
        if f_id != file {
            continue;
        }
        let func = &facts.functions[fn_idx];
        let fn_intent = intent.function(fn_id);
        functions.push(FnSummaryInfo {
            start: func.span.start,
            end: func.span.end,
            closed: fn_intent.closed,
            caller_count: fn_intent.caller_count,
            is_pure: fn_intent.is_pure,
            can_throw: fn_intent.can_throw,
            has_awaits: fn_intent.has_awaits,
        });
        if let Some(targets) = program.calls.targets.get(fn_id) {
            for (call_idx, target) in targets.iter().enumerate() {
                let Some(callee_id) = *target else { continue };
                let Some(summary) = program.summaries.get(callee_id) else { continue };
                if summary.trust != Trust::Exact {
                    continue;
                }
                let Some(call) = func.calls.get(call_idx) else { continue };
                let span = (call.span.start, call.span.end);
                if summary.throws == Throws::Never {
                    non_throwing_call_spans.push(span);
                    if summary.effects.is_pure() {
                        pure_call_spans.push(span);
                    }
                }
            }
        }
    }

    ExprFileContext {
        package_name,
        node_major: mod_intent.runtime.node_major,
        is_browser: mod_intent.runtime.is_browser,
        is_edge: mod_intent.runtime.is_edge,
        is_test: mod_intent.is_test,
        supports_es2023_immutable_array: mod_intent.runtime.supports_es2023_immutable_array,
        supports_promise_with_resolvers: mod_intent.runtime.supports_promise_with_resolvers,
        supports_structured_clone: mod_intent.runtime.supports_structured_clone,
        assert_helper,
        posix_path_helper,
        functions,
        pure_call_spans,
        non_throwing_call_spans,
    }
}

fn synthesize_markdown_move(aim: usize, finding: &crate::finding::Finding, doc_text: &str) -> Option<Move> {
    let lines: Vec<&str> = doc_text.lines().collect();
    let idx = finding.span.line.checked_sub(1)? as usize;
    let row = *lines.get(idx)?;
    let (strategy, step, fixed) = match finding.rule.name() {
        "broken-markdown-table" => {
            let mut header_idx = idx;
            while header_idx > 0 && lines[header_idx - 1].contains('|') {
                header_idx -= 1;
            }
            let fixed = fix_markdown_table_row(lines[header_idx], row)?;
            ("fix-markdown-table", format!("escape `|` and align Markdown table row at {}:{}", finding.path, finding.span.line), fixed)
        }
        "ai-artifact-leak" => {
            let fixed = strip_ai_artifact_marker(row)?;
            ("strip-ai-artifact-md", format!("strip AI citation marker at {}:{}", finding.path, finding.span.line), fixed)
        }
        _ => return None,
    };
    Some(Move {
        kind: MoveKind::ReplaceChunk,
        edits: Vec::new(),
        aims: vec![aim],
        proof: Proof::Semantic { strategy, cascading: false },
        steps: vec![Step { text: step, at: None }],
        text: Some(fixed),
    })
}

#[cfg(test)]
mod tests {
    use super::RewriteExprAndPrune;
    use crate::config::{Filters, Policy};
    use crate::front::rewrite::FileRewriteCx;
    use crate::front::rewrite::expr_prune::{
        self, ExprFileContext, MINED_CANDIDATES, S1_RULES, S2_RULES, egraph_simplify, fix_markdown_table_row,
    };
    use crate::plan::{Budget, Edit, Generator, MoveKind, PlanCx};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    fn run_seeds(files: &[(&str, &str)]) -> (crate::model::Program, Vec<crate::diff::Reported>, Vec<crate::plan::Move>) {
        let mut all: Vec<(&str, &str)> = vec![("package.json", r#"{ "name": "app", "private": true }"#)];
        all.extend_from_slice(files);
        let snapshot = Snapshot::from_texts(&all);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let reported = crate::diff::full_scan(&analysis.program, analysis.findings, &policy);
        let targets = Targets { list: Vec::new(), of: vec![None; reported.len()], health: None };
        let cx =
            PlanCx { program: &analysis.program, policy: &policy, reported: &reported, targets: &targets, budget: Budget::unlimited() };
        let moves = RewriteExprAndPrune.seeds(&cx);
        (analysis.program, reported, moves)
    }

    fn apply_move(src: &str, mv: &crate::plan::Move) -> String {
        let mut edits: Vec<(usize, usize, &str)> = mv
            .edits
            .iter()
            .filter_map(|e| match e {
                Edit::Rewrite { span, text, .. } => Some((span.start as usize, span.end as usize, text.as_str())),
                _ => None,
            })
            .collect();
        edits.sort_by_key(|&(s, e, _)| (s, e));
        let mut out = String::new();
        let mut cur = 0;
        for (s, e, t) in edits {
            assert!(s >= cur, "overlapping edits: {s} < {cur}");
            out.push_str(&src[cur..s]);
            out.push_str(t);
            cur = e;
        }
        out.push_str(&src[cur..]);
        out
    }

    #[test]
    fn catalogs_cover_all_s1_s2_and_mined_rules() {
        assert!(S1_RULES.len() >= 80, "expected >=80 S1 rules, got {}", S1_RULES.len());
        assert_eq!(S2_RULES.len(), 16, "expected 16 S2 rules");
        assert_eq!(MINED_CANDIDATES.len(), 7, "expected 7 mined candidates");
    }

    #[test]
    fn egraph_simplifies_composed_boolean_and_coalesce_expressions() {
        let src = "export function f(a: boolean, b: string | undefined, xs: number[]) {\n  const r1 = Boolean(!!(a === true));\n  const r2 = b !== undefined ? b : 'fallback';\n  const r3 = xs.indexOf(1) !== -1;\n  return [r1, r2, r3];\n}\n";
        let snapshot = Snapshot::from_texts(&[("package.json", r#"{"name":"app"}"#), ("src/a.ts", src)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let file = analysis.program.file(&crate::model::RepoPath::new("src/a.ts")).unwrap();
        let facts = &analysis.program.files[file];
        let cx = FileRewriteCx { file, path: &facts.path, text: src, facts };

        let e1 = "Boolean(!!(a === true))";
        let s1 = src.find(e1).unwrap() as u32;
        assert_eq!(egraph_simplify(&cx, s1, s1 + e1.len() as u32).as_deref(), Some("a"));

        let e2 = "b !== undefined ? b : 'fallback'";
        let s2 = src.find(e2).unwrap() as u32;
        assert_eq!(egraph_simplify(&cx, s2, s2 + e2.len() as u32).as_deref(), Some("b ?? 'fallback'"));

        let e3 = "xs.indexOf(1) !== -1";
        let s3 = src.find(e3).unwrap() as u32;
        assert_eq!(egraph_simplify(&cx, s3, s3 + e3.len() as u32).as_deref(), Some("xs.includes(1)"));
    }

    #[test]
    fn single_use_alias_and_hoist_regex_synthesize_clean_edits() {
        let src = "export function clean(s: string) {\n  const out = s.replace(/foo/i, 'bar');\n  return out;\n}\n";
        let (_, reported, moves) = run_seeds(&[("src/a.ts", src)]);
        let alias_mv = moves.iter().find(|m| reported[m.aims[0]].finding.rule.name() == "single-use-alias").expect("single-use-alias move");
        assert_eq!(alias_mv.kind, MoveKind::ReplaceChunk);
        let after_alias = apply_move(src, alias_mv);
        assert!(after_alias.contains("return s.replace(/foo/i, 'bar');"), "{after_alias}");
        assert!(!after_alias.contains("const out"), "{after_alias}");

        let regex_mv = moves.iter().find(|m| reported[m.aims[0]].finding.rule.name() == "hoist-regex").expect("hoist-regex move");
        let after_regex = apply_move(src, regex_mv);
        assert!(after_regex.starts_with("const FOO_RE = /foo/i;"), "{after_regex}");
        assert!(after_regex.contains("s.replace(FOO_RE, 'bar')"), "{after_regex}");
    }

    #[test]
    fn prune_local_deletes_unused_binding_and_drops_import_alias() {
        let lib = "export const helper = (x: number) => x + 1;\n";
        let src = "import { helper as h } from './lib';\nexport function run(n: number) {\n  const dead = 42;\n  return h(n);\n}\n";
        let (_, reported, moves) = run_seeds(&[("src/lib.ts", lib), ("src/a.ts", src)]);

        let unused_mv = moves.iter().find(|m| reported[m.aims[0]].finding.rule.name() == "unused-binding").expect("unused-binding move");
        assert_eq!(unused_mv.kind, MoveKind::PruneLocal);
        let after_unused = apply_move(src, unused_mv);
        assert!(!after_unused.contains("dead"), "{after_unused}");

        let alias_mv = moves.iter().find(|m| reported[m.aims[0]].finding.rule.name() == "import-alias").expect("import-alias move");
        assert_eq!(alias_mv.kind, MoveKind::PruneLocal);
        let after_alias = apply_move(src, alias_mv);
        assert!(after_alias.contains("import { helper } from './lib';"), "{after_alias}");
        assert!(after_alias.contains("return helper(n);"), "{after_alias}");
    }

    #[test]
    fn mined_candidates_synthesize_for_runtime_and_patterns() {
        let src = "\
export function mkDeferred<T>() { return Promise.withResolvers<T>(); }
export function filterMerged(a: number[], b: number[]) { return [...a, ...b].some((x) => x > 0); }
export function splitParts(filePath: string) { return filePath.split('/'); }
export function branchCse(flag: boolean, s: string) {
  if (flag) { return s.trim().toLowerCase() + 'a'; } else { return s.trim().toLowerCase() + 'b'; }
}
export function utcDate(y: number) { return new Date(Date.UTC(y, 0, 1)); }
export function afterAssert(x?: { v: number }) {
  assert(x);
  return x?.v;
}
export function devDiag(ok: boolean) {
  console.assert(ok, 'bad');
}
";
        let snapshot = Snapshot::from_texts(&[("package.json", r#"{"name":"app","engines":{"node":">=20.0.0"}}"#), ("src/a.ts", src)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let file = analysis.program.file(&crate::model::RepoPath::new("src/a.ts")).unwrap();
        let facts = &analysis.program.files[file];
        let cx = FileRewriteCx { file, path: &facts.path, text: src, facts };
        let ctx = ExprFileContext {
            is_browser: true,
            supports_promise_with_resolvers: false,
            supports_es2023_immutable_array: true,
            supports_structured_clone: true,
            posix_path_helper: Some(("toPosixPath".into(), "./path".into())),
            ..Default::default()
        };
        let cands = expr_prune::synthesize_mined_for_file(&cx, &ctx);
        let strategies: Vec<&str> = cands.iter().map(|c| c.strategy).collect();
        for expected in [
            "n02-node-engine-unsupported-api",
            "n07-spread-concat-then-filter",
            "n10-windows-posix-path",
            "n12-branch-cse",
            "n13-date-utc-two-digit-year-guard",
            "n16-opt-chain-after-assert",
            "n18-dev-only-guard",
        ] {
            assert!(strategies.contains(&expected), "missing {expected} in {strategies:?}");
        }
    }

    #[test]
    fn markdown_table_fixer_escapes_pipe_in_code_span_and_aligns_columns() {
        let fixed = fix_markdown_table_row("| Col A | Col B |", "| `a | b` |").unwrap();
        assert_eq!(fixed, "| `a \\| b` |  |");
    }
}
