//! `repair-safety` & `repair-resource`: S8 resource/React + S9 safety/null/security generator (+ N11 + N14).

use super::intent::{ErrorStyle, FunctionRole, IntentMap};
use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::FileRewriteCx;
use crate::front::rewrite::safety::{SafetyErrorStyle, SafetyFunctionIntent, SafetyModuleIntent, SafetyTarget, synthesize_file};
use crate::model::{FileId, Program};
use rayon::prelude::*;
use std::collections::BTreeMap;

/// S9:RepairSafety rules (41 registered rules + N11).
pub const SAFETY_RULES: &[&str] = &[
    "null-deref-on-feasible-path",
    "swallowed-error",
    "unchecked-fetch-status",
    "exhaustive-union",
    "dropped-error-cause",
    "unreasoned-disable",
    "mixed-plus-operands",
    "unescaped-template-context",
    "inconsistent-return",
    "prototype-pollution-key",
    "url-authority-injection",
    "array-callback-return",
    "falsy-cache-lookup",
    "mismatched-timer-cleanup",
    "set-cookie-header-overwrite",
    "assignment-in-condition",
    "broken-comparison-chain-or-range",
    "catch-falls-through",
    "command-injection",
    "loop-mutation-index-skip",
    "missing-getter-return",
    "string-case-or-char-mismatch",
    "unassigned-variable-read",
    "unsafe-html-sink",
    "unsafe-iframe-sandbox",
    "unsafe-optional-chaining",
    "unsafe-unary-minus",
    "use-after-close",
    "weak-crypto",
    "controlled-input-without-handler",
    "incomplete-url-host-check",
    "nullable-guard-gap-on-any",
    "partial-function-on-external-text",
    "prototype-chain-lookup",
    "switch-fallthrough",
    "timing-unsafe-secret-compare",
    "unchecked-index-deref",
    "unsafe-dynamic-regexp",
    "unsafe-template-value",
    "unvalidated-postmessage-origin",
    "log-and-rethrow",
    "toctou-across-await",
    "stale-check-after-await",
    "raw-sql",
    "url-credential-leak-in-log",
    "url-credential-redaction-in-logs",
];

/// S8:RepairResource & React lifecycle rules (19 registered rules + N14).
pub const RESOURCE_RULES: &[&str] = &[
    "leaked-listener",
    "effect-fetch-setstate",
    "finally-overrides-error",
    "uncleared-interval",
    "race-timer-leak",
    "unstable-dep-effect-loop",
    "unstable-memo-or-context-prop",
    "unstable-store-args",
    "unstable-nested-component",
    "derived-state-effect",
    "dropped-disposer",
    "uncleaned-resource",
    "resource-leak-on-error-path",
    "unreleased-reader",
    "missing-abort-propagation",
    "stale-state-in-deferred-callback",
    "stream-pipe-unhandled-error",
    "overlapping-cleanup",
    "reset-effect",
    "stream-highwatermark-backpressure-cap",
];

pub struct RepairSafetyAndResource;

impl Generator for RepairSafetyAndResource {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut by_file: BTreeMap<FileId, Vec<(usize, MoveKind)>> = BTreeMap::new();
        for (aim, reported) in cx.reported.iter().enumerate() {
            let rule = reported.finding.rule.name();
            let kind = if SAFETY_RULES.contains(&rule) {
                MoveKind::RepairSafety
            } else if RESOURCE_RULES.contains(&rule) {
                MoveKind::RepairResource
            } else {
                continue;
            };
            if let Some(file) = program.file(&reported.finding.path) {
                by_file.entry(file).or_default().push((aim, kind));
            }
        }
        if by_file.is_empty() {
            return Vec::new();
        }
        let intent = IntentMap::build(program);
        let by_file_vec: Vec<(FileId, Vec<(usize, MoveKind)>)> = by_file.into_iter().collect();
        by_file_vec
            .into_par_iter()
            .flat_map(|(file, items)| {
                let mut file_moves: Vec<Move> = Vec::new();
                let facts = &program.files[file];
                let Some(text) = program.snapshot.text(&facts.path) else { return file_moves };
                let module_intent = build_module_intent(program, &intent, file);
                let targets: Vec<SafetyTarget<'_>> =
                    items.iter().map(|&(aim, _)| build_target(program, &intent, file, &cx.reported[aim].finding)).collect();
                let file_cx = FileRewriteCx { file, path: &facts.path, text, facts };
                let batches = synthesize_file(&file_cx, &module_intent, &targets);
                for ((aim, kind), candidates) in items.into_iter().zip(batches) {
                    for cand in candidates {
                        if let Some(mv) = semantic_move(program, kind, vec![aim], cand) {
                            if let Some(existing) = file_moves.iter_mut().find(|e| e.edits == mv.edits) {
                                if !existing.aims.contains(&aim) {
                                    existing.aims.push(aim);
                                }
                            } else {
                                file_moves.push(mv);
                            }
                        }
                    }
                }
                file_moves
            })
            .collect()
    }
}

fn build_module_intent(program: &Program, intent: &IntentMap, file: FileId) -> SafetyModuleIntent {
    let mod_intent = intent.module(file);
    let assert_helper = intent.conventions.assert_helper.as_ref().and_then(|h| intent.convention_import(program, file, h));
    SafetyModuleIntent {
        supports_object_has_own: mod_intent.runtime.supports_object_has_own,
        supports_structured_clone: mod_intent.runtime.supports_structured_clone,
        is_edge: mod_intent.runtime.is_edge,
        is_browser: mod_intent.runtime.is_browser,
        assert_helper,
    }
}

fn build_target<'a>(program: &Program, intent: &IntentMap, file: FileId, finding: &'a crate::finding::Finding) -> SafetyTarget<'a> {
    let mut hints = Vec::with_capacity(finding.witness.len() + finding.trace.len());
    for w in &finding.witness {
        if w.path == finding.path {
            hints.push((w.span.start, w.span.end, w.note.as_str()));
        }
    }
    for t in &finding.trace {
        if t.path == finding.path {
            hints.push((t.span.start, t.span.end, t.note.as_str()));
        }
    }
    let function = build_function_intent(program, intent, file, finding.span);
    SafetyTarget {
        rule: finding.rule.name(),
        start: finding.span.start,
        end: finding.span.end,
        line: finding.span.line,
        message: finding.message.as_str(),
        hints,
        function,
    }
}

fn build_function_intent(program: &Program, intent: &IntentMap, file: FileId, span: crate::finding::Span) -> SafetyFunctionIntent {
    let Some((fn_id, fi)) = intent.function_at(program, file, span) else {
        return SafetyFunctionIntent::default();
    };
    let func = program.function(fn_id);
    let returns_void = func.returns.as_deref().is_some_and(|r| r == "void" || r == "Promise<void>");
    let returns_nullable =
        func.returns.as_deref().is_some_and(|r| r.contains("|undefined") || r.contains("|null") || r.contains("undefined|"));
    let mut throwing_call_spans = Vec::new();
    let targets = program.calls.targets.get(fn_id).map_or(&[][..], Vec::as_slice);
    for (idx, call) in func.calls.iter().enumerate() {
        let callee_throws =
            targets.get(idx).and_then(|t| *t).is_some_and(|callee| program.summaries.get(callee).is_some_and(|s| s.throws.may()));
        let known_throwing = matches!(
            call.name.as_str(),
            "parse" | "decodeURIComponent" | "decodeURI" | "atob" | "fetch" | "readFileSync" | "writeFileSync" | "execSync"
        );
        if callee_throws || known_throwing {
            throwing_call_spans.push((call.span.start, call.span.end));
        }
    }
    SafetyFunctionIntent {
        error_style: match fi.error_style {
            ErrorStyle::Unknown => SafetyErrorStyle::Unknown,
            ErrorStyle::Throws => SafetyErrorStyle::Throws,
            ErrorStyle::Asserts => SafetyErrorStyle::Asserts,
            ErrorStyle::ReturnsNullable => SafetyErrorStyle::ReturnsNullable,
            ErrorStyle::ReturnsResult => SafetyErrorStyle::ReturnsResult,
            ErrorStyle::Logs => SafetyErrorStyle::Logs,
        },
        is_async: fi.is_async,
        is_react_component: fi.role == FunctionRole::ReactComponent,
        is_react_hook: fi.role == FunctionRole::ReactHook,
        returns_void,
        returns_nullable,
        throwing_call_spans,
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Edit, Generator, Move, MoveKind, PlanCx};
    use super::{RESOURCE_RULES, RepairSafetyAndResource, SAFETY_RULES};
    use crate::config::{Filters, Policy};
    use crate::front::rewrite::FileRewriteCx;
    use crate::front::rewrite::safety::{SafetyModuleIntent, synthesize_stream_backpressure_cap, synthesize_url_credential_redaction};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    fn run_seeds(files: &[(&str, &str)]) -> (Vec<String>, Vec<(MoveKind, String, String)>) {
        let mut all = vec![("package.json", r#"{ "name": "app", "private": true }"#)];
        all.extend_from_slice(files);
        let snapshot = Snapshot::from_texts(&all);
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
        let moves = RepairSafetyAndResource.seeds(&cx);
        let applied: Vec<(MoveKind, String, String)> =
            moves.iter().map(|mv| (mv.kind, apply_move(&analysis.program, mv), mv.steps[0].text.clone())).collect();
        (reported.iter().map(|r| r.finding.rule.name().to_string()).collect(), applied)
    }

    fn apply_move(program: &crate::model::Program, mv: &Move) -> String {
        let first_file = match &mv.edits[0] {
            Edit::Rewrite { file, .. } => *file,
            other => panic!("expected Rewrite edit, got {other:?}"),
        };
        let src = program.snapshot.text(&program.files[first_file].path).unwrap();
        let mut ranges: Vec<(usize, usize, &str)> = mv
            .edits
            .iter()
            .map(|e| match e {
                Edit::Rewrite { file, span, text } => {
                    assert_eq!(*file, first_file);
                    (span.start as usize, span.end as usize, text.as_str())
                }
                other => panic!("expected Rewrite edit, got {other:?}"),
            })
            .collect();
        ranges.sort_by_key(|&(s, e, _)| (s, e));
        let mut out = String::new();
        let mut cur = 0;
        for (s, e, t) in ranges {
            assert!(s >= cur, "overlapping edits: {s} < {cur}");
            out.push_str(&src[cur..s]);
            out.push_str(t);
            cur = e;
        }
        out.push_str(&src[cur..]);
        out
    }

    #[test]
    fn covers_all_62_stream_s2_rules() {
        assert_eq!(SAFETY_RULES.len(), 46);
        assert_eq!(RESOURCE_RULES.len(), 20);
    }

    #[test]
    fn mismatched_timer_and_cookie_falsy_cache_auto_fix() {
        let src = r#"
export function stop() {
  const id = setTimeout(() => {}, 100)
  clearInterval(id)
}
export function addCookie(res: Response, tok: string) {
  res.headers.set('Set-Cookie', tok)
}
export function perEnv<S>(init: (e: object) => S) {
  const m = new WeakMap<object, S>()
  return (e: object) => {
    let s = m.get(e)
    if (!s) {
      s = init(e)
      m.set(e, s)
    }
    return s
  }
}
"#;
        let (rules, applied) = run_seeds(&[("src/a.ts", src)]);
        assert!(rules.contains(&"mismatched-timer-cleanup".to_string()), "{rules:?}");
        assert!(rules.contains(&"set-cookie-header-overwrite".to_string()), "{rules:?}");
        assert!(rules.contains(&"falsy-cache-lookup".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(_, text, _)| text.contains("clearTimeout(id)")), "{applied:?}");
        assert!(applied.iter().any(|(_, text, _)| text.contains("res.headers.append('Set-Cookie', tok)")), "{applied:?}");
        assert!(applied.iter().any(|(_, text, _)| text.contains("if (s === undefined)")), "{applied:?}");
    }

    #[test]
    fn null_deref_tournament_inserts_guard_exit_and_optional_chain() {
        let src = "export function first(user: { name?: { first: string } }) {\n  const name = user.name\n  if (name == null) {\n    console.warn('no name')\n  }\n  return name.first\n}\n";
        let (rules, applied) = run_seeds(&[("src/a.ts", src)]);
        assert!(rules.contains(&"null-deref-on-feasible-path".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(k, text, _)| *k == MoveKind::RepairSafety && text.contains("return undefined;")));
        assert!(applied.iter().any(|(k, text, _)| *k == MoveKind::RepairSafety && text.contains("name?.first")));
    }

    #[test]
    fn dropped_error_cause_attaches_cause_option() {
        let src = "export function load(parse: () => string): string {\n  try {\n    return parse()\n  } catch (err) {\n    throw new Error('Could not parse payload')\n  }\n}\n";
        let (rules, applied) = run_seeds(&[("src/a.ts", src)]);
        assert!(rules.contains(&"dropped-error-cause".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(_, text, _)| text.contains("new Error('Could not parse payload', { cause: err })")), "{applied:?}");
    }

    #[test]
    fn unreasoned_disable_is_removed() {
        let src = "// eslint-disable-next-line no-console\nexport function run(x: number): number {\n  return x + 1\n}\n";
        let (rules, applied) = run_seeds(&[("src/a.ts", src)]);
        assert!(rules.contains(&"unreasoned-disable".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(_, text, _)| !text.contains("eslint-disable")), "{applied:?}");
    }

    #[test]
    fn prototype_pollution_and_command_injection_are_hardened() {
        let proto = "export function merge(target: Record<string, unknown>, src: Record<string, unknown>) {\n  for (const k in src) {\n    target[k] = src[k]\n  }\n}\n";
        let (rules, applied) = run_seeds(&[("src/p.ts", proto)]);
        assert!(rules.contains(&"prototype-pollution-key".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(_, text, _)| text.contains("k === '__proto__'")), "{applied:?}");

        let cmd = "import { exec } from 'node:child_process'\nexport function logRef(ref: string) {\n  exec(`git log ${ref}`)\n}\n";
        let (rules2, applied2) = run_seeds(&[("src/c.ts", cmd)]);
        assert!(rules2.contains(&"command-injection".to_string()), "{rules2:?}");
        assert!(applied2.iter().any(|(_, text, _)| text.contains("execFile('git', ['log', String(ref)])")), "{applied2:?}");
    }

    #[test]
    fn finally_overrides_error_and_race_timer_leak_repair_cleanly() {
        let fin = "export function load(read: () => string) {\n  try {\n    return read()\n  } finally {\n    return null\n  }\n}\n";
        let (rules, applied) = run_seeds(&[("src/f.ts", fin)]);
        assert!(rules.contains(&"finally-overrides-error".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(k, text, _)| *k == MoveKind::RepairResource && !text.contains("finally")), "{applied:?}");

        let race = "export async function withTimeout(work: Promise<string>, ms: number) {\n  return await Promise.race([work, new Promise<string>((_, reject) => setTimeout(reject, ms))])\n}\n";
        let (rules2, applied2) = run_seeds(&[("src/r.ts", race)]);
        assert!(rules2.contains(&"race-timer-leak".to_string()), "{rules2:?}");
        assert!(applied2.iter().any(|(k, text, _)| *k == MoveKind::RepairResource && text.contains("clearTimeout(")), "{applied2:?}");
    }

    #[test]
    fn leaked_listener_uses_in_scope_signal_or_effect_cleanup() {
        let with_sig =
            "export function watch(target: EventTarget, signal: AbortSignal) {\n  target.addEventListener('click', () => {})\n}\n";
        let (rules, applied) = run_seeds(&[("src/s.ts", with_sig)]);
        assert!(rules.contains(&"leaked-listener".to_string()), "{rules:?}");
        assert!(applied.iter().any(|(_, text, _)| text.contains("{ signal }")), "{applied:?}");
    }

    #[test]
    fn n11_and_n14_proactive_synthesis_work_on_real_patterns() {
        let n11_src = "export function connect(redisUrl: string) {\n  console.error(`Failed connecting to ${redisUrl}`)\n  throw new Error('Cannot connect to redis://admin:s3cret@127.0.0.1:6379')\n}\n";
        let snap1 = Snapshot::from_texts(&[("src/redis.ts", n11_src)]);
        let pol1 = Policy::load(&snap1, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let an1 = crate::program::analyze(&snap1, &pol1).unwrap();
        let fcx1 = FileRewriteCx { file: 0, path: &an1.program.files[0].path, text: n11_src, facts: &an1.program.files[0] };
        let n11_cands = synthesize_url_credential_redaction(&fcx1, &SafetyModuleIntent::default());
        assert!(n11_cands.len() >= 2, "{n11_cands:?}");
        assert!(n11_cands.iter().any(|c| c.edits.iter().any(|e| e.text.contains("***@"))));

        let n14_src = "let pending = ''\nexport function enqueue(chunk: string) {\n  pending += chunk\n}\n";
        let snap2 = Snapshot::from_texts(&[("src/stream.ts", n14_src)]);
        let pol2 = Policy::load(&snap2, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let an2 = crate::program::analyze(&snap2, &pol2).unwrap();
        let fcx2 = FileRewriteCx { file: 0, path: &an2.program.files[0].path, text: n14_src, facts: &an2.program.files[0] };
        let n14_cands = synthesize_stream_backpressure_cap(&fcx2, &SafetyModuleIntent::default());
        assert_eq!(n14_cands.len(), 1, "{n14_cands:?}");
        assert!(n14_cands[0].edits.iter().any(|e| e.text.contains("HIGH_WATER_MARK")));
    }
}
