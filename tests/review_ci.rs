//! End-to-end integration tests for `ci-typecheck-blind-spot` (CI Typecheck Observability Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const SHARED_TS: &str = "export interface ReconcilePayload {\n  active?: true\n  id: number\n}\n";

const WIRE_SPEC_TS: &str = "\
import type { ReconcilePayload } from './shared'

export function checkWire(): ReconcilePayload {
  const one: ReconcilePayload = {
    active: true,
    id: 1,
  }
  return one
}
";

const PKG_TSCONFIG: &str = r#"{
  "compilerOptions": {
    "strict": true,
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler",
    "noEmit": true
  },
  "exclude": ["**/*.spec.ts"]
}
"#;

const PKG_TSCONFIG_SPEC: &str = r#"{
  "extends": "./tsconfig.json",
  "files": ["wire.spec.ts"]
}
"#;

fn run_ci_json(dir: &std::path::Path, extra: &[&str]) -> Value {
    let diff = extra.windows(2).find_map(|w| (w[0] == "--diff").then_some(w[1]));
    run_proof_study(dir, "ci", diff)
}

#[test]
fn telefunc_pattern_proves_blind_spec_and_synthesizes_minimal_cover() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"mono","private":true,"scripts":{"test:types":"test-types"}}"#);
    write(td.path(), "packages/pkg/tsconfig.json", PKG_TSCONFIG);
    write(td.path(), "packages/pkg/tsconfig.spec.json", PKG_TSCONFIG_SPEC);
    write(td.path(), "packages/pkg/shared.ts", SHARED_TS);
    write(td.path(), "packages/pkg/wire.spec.ts", WIRE_SPEC_TS);

    let report = run_ci_json(td.path(), &[]);
    assert_eq!(report["study"], "ci");
    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 CI case: {report}");

    let case = &cases[0];
    assert_eq!(case["study"], "ci");
    assert_eq!(case["status"], "witness", "case: {case}");
    assert!(case["unknown_reason"].is_null());

    // Verify metrics and exact TS2322 mutant diagnostic on line 5 (`active: true` -> `false`).
    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("CI programs", "1")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Blind files", "1")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Cover added", "1")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Mutant diagnostic", "TS2322")), "metrics: {metrics:?}");

    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "ci");
    assert_eq!(interactive["current_command"], "test-types");
    assert_eq!(interactive["cover_command"], "test-types && tsc --noEmit -p packages/pkg/tsconfig.spec.json");

    let files = interactive["files"].as_array().unwrap();
    let wire = files.iter().find(|f| f["path"] == "packages/pkg/wire.spec.ts").expect("wire.spec.ts entry");
    assert_eq!(wire["covered_by_ci"], false);
    assert_eq!(wire["covered_by_cover"], true);
    assert_eq!(wire["mutant"]["line"], 5);
    assert!(wire["mutant"]["diagnostic"].as_str().unwrap().contains("TS2322"));

    let cover = interactive["cover"].as_array().unwrap();
    assert_eq!(cover.len(), 1);
    assert_eq!(cover[0]["tsconfig"], "packages/pkg/tsconfig.spec.json");
    assert_eq!(cover[0]["command"], "tsc --noEmit -p packages/pkg/tsconfig.spec.json");

    // Verify default CLI emits `ci-typecheck-blind-spot` across text/JSON/SARIF/HTML/compact HTML.
    assert_default_cli_proof_rule_roundtrip(td.path(), "ci-typecheck-blind-spot", None);
}

#[test]
fn fixed_command_closes_blind_spot_with_zero_witnesses() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "package.json",
        r#"{"name":"mono","private":true,"scripts":{"test:types":"test-types && tsc --noEmit -p packages/pkg/tsconfig.spec.json"}}"#,
    );
    write(td.path(), "packages/pkg/tsconfig.json", PKG_TSCONFIG);
    write(td.path(), "packages/pkg/tsconfig.spec.json", PKG_TSCONFIG_SPEC);
    write(td.path(), "packages/pkg/shared.ts", SHARED_TS);
    write(td.path(), "packages/pkg/wire.spec.ts", WIRE_SPEC_TS);

    let report = run_ci_json(td.path(), &[]);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope", "case: {case}");
    assert_eq!(case["interactive"]["cover"].as_array().unwrap().len(), 0);
    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("CI programs", "2")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Blind files", "0")), "metrics: {metrics:?}");
    assert!(metrics.contains(&("Cover added", "0")), "metrics: {metrics:?}");
    let (_, cli_findings) = default_cli_proof_findings(td.path(), "ci-typecheck-blind-spot", None);
    assert!(cli_findings.is_empty(), "expected 0 findings on fixed CI config: {cli_findings:?}");
}

#[test]
fn import_override_pulls_excluded_spec_into_ci_program() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"mono","private":true,"scripts":{"test:types":"test-types"}}"#);
    write(td.path(), "packages/pkg/tsconfig.json", PKG_TSCONFIG);
    write(td.path(), "packages/pkg/tsconfig.spec.json", PKG_TSCONFIG_SPEC);
    write(td.path(), "packages/pkg/shared.ts", SHARED_TS);
    write(td.path(), "packages/pkg/wire.spec.ts", WIRE_SPEC_TS);
    // An included source imports the excluded spec: TypeScript follows imports and includes it.
    write(td.path(), "packages/pkg/entry.ts", "import { checkWire } from './wire.spec'\nexport const run = checkWire\n");

    let report = run_ci_json(td.path(), &[]);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope", "case: {case}");
    assert_eq!(case["interactive"]["cover"].as_array().unwrap().len(), 0);
}

#[test]
fn nocheck_and_swallowed_exit_code_are_caught_as_blind() {
    for (name, run_line) in [("nocheck", "tsc --noEmit --noCheck -p tsconfig.json"), ("or-true", "tsc --noEmit -p tsconfig.json || true")] {
        let td = TempDir::new().unwrap();
        write(
            td.path(),
            ".github/workflows/ci.yml",
            &format!("name: CI\non: [push]\njobs:\n  typecheck:\n    runs-on: ubuntu-latest\n    steps:\n      - run: {run_line}\n"),
        );
        write(
            td.path(),
            "tsconfig.json",
            r#"{"compilerOptions":{"strict":true,"target":"ES2022","module":"ESNext","moduleResolution":"Bundler","noEmit":true}}"#,
        );
        write(td.path(), "shared.ts", SHARED_TS);
        write(td.path(), "wire.spec.ts", WIRE_SPEC_TS);

        let report = run_ci_json(td.path(), &[]);
        let case = &report["cases"][0];
        assert_eq!(case["status"], "witness", "{name} case: {case}");
        assert_eq!(case["interactive"]["cover"][0]["command"], "tsc --noEmit -p tsconfig.json", "{name} cover: {case}");
    }
}

#[test]
fn dynamic_shell_command_emits_unknown_with_explicit_reason() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        ".github/workflows/ci.yml",
        "name: CI\non: [push]\njobs:\n  typecheck:\n    runs-on: ubuntu-latest\n    steps:\n      - name: Typecheck\n        run: eval \"$TYPECHECK_CMD\"\n",
    );
    write(td.path(), "tsconfig.json", PKG_TSCONFIG);
    write(td.path(), "shared.ts", SHARED_TS);

    let report = run_ci_json(td.path(), &[]);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "unknown", "case: {case}");
    let reason = case["unknown_reason"].as_str().expect("explicit unknown_reason");
    assert!(reason.contains("eval"), "unexpected unknown_reason: {reason}");
}

#[test]
fn diff_mode_highlights_coverage_regression_from_base_to_head() {
    let td = repo(&[
        (
            "package.json",
            r#"{"name":"mono","private":true,"scripts":{"test:types":"test-types && tsc --noEmit -p packages/pkg/tsconfig.spec.json"}}"#,
        ),
        ("packages/pkg/tsconfig.json", PKG_TSCONFIG),
        ("packages/pkg/tsconfig.spec.json", PKG_TSCONFIG_SPEC),
        ("packages/pkg/shared.ts", SHARED_TS),
        ("packages/pkg/wire.spec.ts", WIRE_SPEC_TS),
    ]);
    // Drop the spec tsconfig from CI in HEAD.
    write(td.path(), "package.json", r#"{"name":"mono","private":true,"scripts":{"test:types":"test-types"}}"#);
    commit(td.path(), "drop spec typecheck");

    let report = run_ci_json(td.path(), &["--diff", "main..HEAD"]);
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());
    let case = &report["cases"][0];
    assert_eq!(case["status"], "witness", "case: {case}");
    let metrics: Vec<(&str, &str)> =
        case["summary_metrics"].as_array().unwrap().iter().map(|m| (m[0].as_str().unwrap(), m[1].as_str().unwrap())).collect();
    assert!(metrics.contains(&("Regressions", "1")), "metrics: {metrics:?}");
    let wire = case["interactive"]["files"].as_array().unwrap().iter().find(|f| f["path"] == "packages/pkg/wire.spec.ts").unwrap();
    assert_eq!(wire["regression"], true);
}

#[test]
fn set_cover_picks_minimum_cardinality_sibling_tsconfig() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"mono","private":true,"scripts":{"test:types":"test-types"}}"#);
    write(td.path(), "tsconfig.json", PKG_TSCONFIG);
    write(td.path(), "tsconfig.a.json", r#"{"extends":"./tsconfig.json","files":["a.spec.ts"]}"#);
    write(td.path(), "tsconfig.b.json", r#"{"extends":"./tsconfig.json","files":["b.spec.ts"]}"#);
    write(td.path(), "tsconfig.spec.json", r#"{"extends":"./tsconfig.json","files":["a.spec.ts","b.spec.ts"]}"#);
    write(td.path(), "shared.ts", SHARED_TS);
    write(td.path(), "a.spec.ts", WIRE_SPEC_TS);
    write(td.path(), "b.spec.ts", WIRE_SPEC_TS);

    let report = run_ci_json(td.path(), &[]);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "witness", "case: {case}");
    let cover = case["interactive"]["cover"].as_array().unwrap();
    assert_eq!(cover.len(), 1, "expected cardinality-1 cover, got: {cover:?}");
    assert_eq!(cover[0]["tsconfig"], "tsconfig.spec.json");
}
