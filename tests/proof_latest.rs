//! End-to-end integration tests for `superseded-stream-write`
//! (Default-ON Superseded Stream Write Ownership Prover).

mod support;

use serde_json::Value;
use std::process::Command;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const USE_OBJECT_PARENT: &str = r#"declare function useId(): string;
declare function useState<T>(init: T): [T, (v: T) => void];
declare function useRef<T>(init: T): { current: T };
declare function useCallback<T extends Function>(fn: T, deps: unknown[]): T;
declare function useSWR<T>(
  key: unknown,
  fetcher: null,
  options: { fallbackData: T },
): { data: T | undefined; mutate: (v: T) => void };
declare function parsePartialJson(text: string): Promise<{ value: unknown }>;
declare function isDeepEqualData(a: unknown, b: unknown): boolean;
declare function isAbortError(err: unknown): boolean;

type ObjectState<T> = { object: T | undefined };

export function useObject<T, INPUT>({
  api,
  id,
  initialValue,
  onFinish,
  onError,
}: {
  api: string;
  id?: string;
  initialValue?: T;
  onFinish?: (res: { object: T | undefined }) => Promise<void> | void;
  onError?: (err: Error) => void;
}) {
  const hookId = useId();
  const completionId = id ?? hookId;

  const { data, mutate } = useSWR<ObjectState<T>>(
    [completionId, 'object'],
    null,
    { fallbackData: { object: initialValue } },
  );

  const [error, setError] = useState<Error | undefined>(undefined);
  const [isLoading, setIsLoading] = useState(false);
  const abortControllerRef = useRef<AbortController | null>(null);

  const stop = useCallback(() => {
    try {
      abortControllerRef.current?.abort();
    } catch {
    } finally {
      setIsLoading(false);
      abortControllerRef.current = null;
    }
  }, []);

  const clearObject = () => {
    setError(undefined);
    setIsLoading(false);
    mutate({ object: undefined });
  };

  const submit = async (input: INPUT) => {
    const abortController = new AbortController();

    try {
      clearObject();
      setIsLoading(true);
      abortControllerRef.current = abortController;

      const response = await fetch(api, {
        method: 'POST',
        signal: abortController.signal,
        body: JSON.stringify(input),
      });

      if (!response.ok || response.body == null) {
        throw new Error('Failed to fetch');
      }

      let accumulatedText = '';
      let latestObject: T | undefined = undefined;

      await response.body.pipeThrough(new TextDecoderStream()).pipeTo(
        new WritableStream<string>({
          async write(chunk) {
            accumulatedText += chunk;
            const { value } = await parsePartialJson(accumulatedText);
            const currentObject = value as T;

            if (!isDeepEqualData(latestObject, currentObject)) {
              latestObject = currentObject;

              mutate({ object: currentObject });
            }
          },

          async close() {
            if (abortControllerRef.current === abortController) {
              setIsLoading(false);
            }

            if (onFinish != null) {
              await onFinish({ object: latestObject });
            }

            if (abortControllerRef.current === abortController) {
              abortControllerRef.current = null;
            }
          },
        }),
      );
    } catch (err) {
      if (isAbortError(err)) {
        return;
      }
      if (onError && err instanceof Error) {
        onError(err);
      }
      if (abortControllerRef.current === abortController) {
        setIsLoading(false);
        abortControllerRef.current = null;
        setError(err instanceof Error ? err : new Error(String(err)));
      }
    }
  };

  return { submit, object: data?.object, error, isLoading, stop };
}
"#;

fn with_write_guard(guard_cond: &str) -> String {
    USE_OBJECT_PARENT.replace(
        "              mutate({ object: currentObject });",
        &format!("              if ({guard_cond}) {{\n                mutate({{ object: currentObject }});\n              }}"),
    )
}

fn rename_all_identifiers(src: &str) -> String {
    src.replace("useObject", "useLiveStream")
        .replace("abortControllerRef", "activeHandleSlot")
        .replace("abortController", "reqHandle")
        .replace("currentObject", "parsedChunk")
        .replace("latestObject", "prevChunk")
        .replace("accumulatedText", "rawBuffer")
        .replace("clearObject", "resetDraft")
        .replace("mutate", "publishState")
        .replace("setIsLoading", "setPending")
        .replace("submit", "dispatchRequest")
}

fn metric<'a>(case: &'a Value, name: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .expect("summary_metrics array")
        .iter()
        .find(|pair| pair[0].as_str() == Some(name))
        .and_then(|pair| pair[1].as_str())
        .unwrap_or_else(|| panic!("missing metric `{name}` in {case}"))
}

#[test]
fn default_cli_proves_vercel_ai_sdk_shape_parent_and_is_silent_on_fix() {
    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"stream-demo","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/use-object.ts", USE_OBJECT_PARENT);

    // Default CLI with ZERO extra flags (`--format json --fail-on none`) automatically reports `superseded-stream-write`.
    let (exit_none, report_none) = json(td_parent.path(), &["--fail-on", "none"]);
    assert_eq!(exit_none, 0);
    let matches: Vec<&Value> =
        report_none["findings"].as_array().unwrap().iter().filter(|f| f["rule"].as_str() == Some("superseded-stream-write")).collect();
    assert_eq!(matches.len(), 1, "expected 1 superseded-stream-write finding: {report_none}");
    let finding = matches[0];
    assert_eq!(finding["path"], "src/use-object.ts");
    assert_eq!(finding["priority"], "P1");
    let msg = finding["message"].as_str().unwrap();
    assert!(msg.contains("13702/14012"), "expected 13702/14012 in message: {msg}");
    assert!(msg.contains("Start A, Start B, A publishes"), "expected witness in message: {msg}");
    assert_eq!(finding["traceInput"].as_str(), Some("Start A, Start B, A publishes"));

    // Default P1 exit code is 1, and all output formats + 1-vs-4 thread determinism match.
    let (exit_default, default_matches) = default_cli_proof_findings(td_parent.path(), "superseded-stream-write", None);
    assert_eq!(exit_default, 1);
    assert_eq!(default_matches.len(), 1);
    assert_default_cli_proof_rule_roundtrip(td_parent.path(), "superseded-stream-write", None);

    // Fixed code emits 0 `superseded-stream-write` findings via default CLI.
    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"stream-demo","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/use-object.ts", &with_write_guard("abortControllerRef.current === abortController"));
    let (_, fix_matches) = default_cli_proof_findings(td_fix.path(), "superseded-stream-write", None);
    assert!(fix_matches.is_empty(), "expected 0 findings on fix: {fix_matches:?}");
}

#[test]
fn library_prover_exact_counts_mutations_reversed_and_diff_contrast() {
    // 1. Parent: exact 13,702 / 14,012 (13,262 live owner + 440 after clear, 7,055 wrong final).
    let td =
        repo(&[("package.json", r#"{"name":"stream-demo","private":true,"type":"module"}"#), ("src/use-object.ts", USE_OBJECT_PARENT)]);
    let parent_study = run_proof_study(td.path(), "latest", None);
    let cases = parent_study["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "{parent_study}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Stale streaming writes"), "13702/14012");
    assert_eq!(metric(c, "Live-owner / post-clear fails"), "13262 / 440");
    assert_eq!(metric(c, "Wrong final states"), "7055");
    assert_eq!(c["input"], "Start A, Start B, A publishes");

    // 2. Fix: exact 0 / 14,012 (`exhaustive_within_scope`) + diff contrast vs parent.
    write(td.path(), "src/use-object.ts", &with_write_guard("abortControllerRef.current === abortController"));
    commit(td.path(), "guard stream write with controller identity");
    let fix_study = run_proof_study(td.path(), "latest", Some("main..HEAD"));
    let fix_cases = fix_study["cases"].as_array().unwrap();
    assert_eq!(fix_cases.len(), 1, "{fix_study}");
    let fc = &fix_cases[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Stale streaming writes"), "0/14012");
    assert_eq!(metric(fc, "Wrong final states"), "0");
    assert!(metric(fc, "Diff contrast").contains("resolved: 13702/14012 -> 0/14012"), "{fc}");

    // 3. Reversed equality `abortController === abortControllerRef.current` -> clean 0/14,012.
    let td_rev = TempDir::new().unwrap();
    write(td_rev.path(), "package.json", r#"{"name":"stream-rev","private":true,"type":"module"}"#);
    write(td_rev.path(), "src/use-object.ts", &with_write_guard("abortController === abortControllerRef.current"));
    let rev_study = run_proof_study(td_rev.path(), "latest", None);
    assert_eq!(rev_study["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&rev_study["cases"][0], "Stale streaming writes"), "0/14012");
    let (_, rev_cli) = default_cli_proof_findings(td_rev.path(), "superseded-stream-write", None);
    assert!(rev_cli.is_empty(), "{rev_cli:?}");

    // 4. Partial fix mutation: non-null check (`abortControllerRef.current !== null`) -> exact 13,290/14,012, 5,150 wrong final.
    let td_non_null = TempDir::new().unwrap();
    write(td_non_null.path(), "package.json", r#"{"name":"stream-nn","private":true,"type":"module"}"#);
    write(td_non_null.path(), "src/use-object.ts", &with_write_guard("abortControllerRef.current !== null"));
    let nn_study = run_proof_study(td_non_null.path(), "latest", None);
    let nnc = &nn_study["cases"][0];
    assert_eq!(nnc["status"], "witness");
    assert_eq!(metric(nnc, "Stale streaming writes"), "13290/14012");
    assert_eq!(metric(nnc, "Wrong final states"), "5150");
    let (_, nn_cli) = default_cli_proof_findings(td_non_null.path(), "superseded-stream-write", None);
    assert_eq!(nn_cli.len(), 1, "{nn_cli:?}");

    // 5. Partial fix mutation: null-or-identity (`abortControllerRef.current === null || abortControllerRef.current === abortController`
    //    and `!abortControllerRef.current || abortControllerRef.current === abortController`) -> exact 3,104/14,012, 2,977 wrong final.
    for expr in [
        "abortControllerRef.current === null || abortControllerRef.current === abortController",
        "!abortControllerRef.current || abortControllerRef.current === abortController",
        "abortControllerRef.current == null || abortController === abortControllerRef.current",
    ] {
        let td_or_idle = TempDir::new().unwrap();
        write(td_or_idle.path(), "package.json", r#"{"name":"stream-idle","private":true,"type":"module"}"#);
        write(td_or_idle.path(), "src/use-object.ts", &with_write_guard(expr));
        let idle_study = run_proof_study(td_or_idle.path(), "latest", None);
        let ic = &idle_study["cases"][0];
        assert_eq!(ic["status"], "witness", "expr={expr}: {ic}");
        assert_eq!(metric(ic, "Stale streaming writes"), "3104/14012", "expr={expr}");
        assert_eq!(metric(ic, "Live-owner / post-clear fails"), "0 / 3104", "expr={expr}");
        assert_eq!(metric(ic, "Wrong final states"), "2977", "expr={expr}");
        let obs = ic["observations"][0].as_str().unwrap();
        assert!(obs.contains("Start A -> Start B -> write B1 -> close B -> write A1"), "expr={expr}: {obs}");
        let (_, idle_cli) = default_cli_proof_findings(td_or_idle.path(), "superseded-stream-write", None);
        assert_eq!(idle_cli.len(), 1, "expr={expr}: {idle_cli:?}");
    }
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_verdicts() {
    let variants = [
        ("parent", rename_all_identifiers(USE_OBJECT_PARENT), "witness", "13702/14012"),
        (
            "fix",
            rename_all_identifiers(&with_write_guard("abortControllerRef.current === abortController")),
            "exhaustive_within_scope",
            "0/14012",
        ),
        (
            "reversed",
            rename_all_identifiers(&with_write_guard("abortController === abortControllerRef.current")),
            "exhaustive_within_scope",
            "0/14012",
        ),
        ("non-null", rename_all_identifiers(&with_write_guard("abortControllerRef.current !== null")), "witness", "13290/14012"),
        (
            "or-idle",
            rename_all_identifiers(&with_write_guard(
                "abortControllerRef.current === null || abortControllerRef.current === abortController",
            )),
            "witness",
            "3104/14012",
        ),
    ];

    for (label, code, expected_status, expected_ratio) in variants {
        let td = TempDir::new().unwrap();
        write(td.path(), "package.json", r#"{"name":"renamed-demo","private":true,"type":"module"}"#);
        write(td.path(), "src/custom/live-feed.ts", &code);

        let study = run_proof_study(td.path(), "latest", None);
        let cases = study["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 1, "{label}: {study}");
        assert_eq!(cases[0]["status"], expected_status, "{label}: {study}");
        assert_eq!(metric(&cases[0], "Stale streaming writes"), expected_ratio, "{label}: {study}");

        let (_, cli_findings) = default_cli_proof_findings(td.path(), "superseded-stream-write", None);
        if expected_status == "witness" {
            assert_eq!(cli_findings.len(), 1, "{label}: {cli_findings:?}");
        } else {
            assert!(cli_findings.is_empty(), "{label}: {cli_findings:?}");
        }
    }
}

#[test]
fn generalized_for_await_and_early_return_guard_work_without_swr() {
    let for_await_bug = r#"export function createPoller() {
  let activeToken: symbol | null = null;
  let currentPayload: string | undefined = undefined;

  async function run(streamFactory: () => AsyncIterable<string>) {
    const token = Symbol('req');
    activeToken = token;
    currentPayload = undefined;
    try {
      for await (const chunk of streamFactory()) {
        currentPayload = chunk;
      }
    } finally {
      if (activeToken === token) {
        activeToken = null;
      }
    }
  }

  return { run, get: () => currentPayload };
}
"#;

    let td_bug = TempDir::new().unwrap();
    write(td_bug.path(), "package.json", r#"{"name":"for-await-bug","private":true,"type":"module"}"#);
    write(td_bug.path(), "src/poller.ts", for_await_bug);
    let (_, bug_cli) = default_cli_proof_findings(td_bug.path(), "superseded-stream-write", None);
    assert_eq!(bug_cli.len(), 1, "{bug_cli:?}");

    let for_await_fix = for_await_bug
        .replace("        currentPayload = chunk;", "        if (activeToken !== token) return;\n        currentPayload = chunk;");
    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"for-await-fix","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/poller.ts", &for_await_fix);
    let fix_study = run_proof_study(td_fix.path(), "latest", None);
    assert_eq!(fix_study["cases"][0]["status"], "exhaustive_within_scope", "{fix_study}");
    let (_, fix_cli) = default_cli_proof_findings(td_fix.path(), "superseded-stream-write", None);
    assert!(fix_cli.is_empty(), "{fix_cli:?}");
}

#[test]
fn soundness_blockers_and_negative_controls_emit_zero_cli_findings() {
    // 1. Merging / append reducer (functional updater `setItems(prev => [...prev, chunk])`).
    let merging_reducer = r#"declare function useState<T>(init: T): [T, (v: T | ((prev: T) => T)) => void];
declare function useRef<T>(init: T): { current: T };

export function useLogStream() {
  const [items, setItems] = useState<string[]>([]);
  const ctrlRef = useRef<AbortController | null>(null);

  const start = async (streamFactory: () => AsyncIterable<string>) => {
    const ctrl = new AbortController();
    ctrlRef.current = ctrl;
    try {
      for await (const chunk of streamFactory()) {
        setItems((prev) => [...prev, chunk]);
      }
    } finally {
      if (ctrlRef.current === ctrl) {
        ctrlRef.current = null;
      }
    }
  };

  return { items, start };
}
"#;

    // 2. Independent per-request keys (`cache.set(requestKey, chunk)`).
    let independent_keys = r#"export function createKeyedLoader() {
  const cache = new Map<string, string>();
  let activeCtrl: AbortController | null = null;

  async function load(requestKey: string, streamFactory: () => AsyncIterable<string>) {
    const ctrl = new AbortController();
    activeCtrl = ctrl;
    try {
      for await (const chunk of streamFactory()) {
        cache.set(requestKey, chunk);
      }
    } finally {
      if (activeCtrl === ctrl) {
        activeCtrl = null;
      }
    }
  }

  return { load, cache };
}
"#;

    // 3. Unresolved suspension (`await`) between ownership guard and write.
    let suspended_guard = USE_OBJECT_PARENT.replace(
        "            accumulatedText += chunk;\n            const { value } = await parsePartialJson(accumulatedText);\n            const currentObject = value as T;\n\n            if (!isDeepEqualData(latestObject, currentObject)) {\n              latestObject = currentObject;\n\n              mutate({ object: currentObject });\n            }",
        "            if (abortControllerRef.current !== abortController) return;\n            accumulatedText += chunk;\n            const { value } = await parsePartialJson(accumulatedText);\n            const currentObject = value as T;\n            mutate({ object: currentObject });",
    );

    // 4. Callback resubmission (`submit` recursively invoked inside stream sink).
    let resubmission = USE_OBJECT_PARENT.replace(
        "              mutate({ object: currentObject });",
        "              mutate({ object: currentObject });\n              void submit(input);",
    );

    // 5. Single-flight mutex guard (`if (abortControllerRef.current !== null) return;`).
    let single_flight = USE_OBJECT_PARENT.replace(
        "  const submit = async (input: INPUT) => {\n    const abortController = new AbortController();",
        "  const submit = async (input: INPUT) => {\n    if (abortControllerRef.current !== null) return;\n    const abortController = new AbortController();",
    );

    // 6. Unrelated code.
    let unrelated = "export function add(a: number, b: number) { return a + b; }\n";

    for (name, src, expect_unknown_case) in [
        ("merging-reducer", merging_reducer, true),
        ("independent-keys", independent_keys, true),
        ("suspended-guard", suspended_guard.as_str(), true),
        ("resubmission", resubmission.as_str(), true),
        ("single-flight", single_flight.as_str(), false),
        ("unrelated", unrelated, false),
    ] {
        let td = TempDir::new().unwrap();
        write(td.path(), "package.json", r#"{"name":"control","private":true,"type":"module"}"#);
        write(td.path(), "src/control.ts", src);

        let (_, findings) = default_cli_proof_findings(td.path(), "superseded-stream-write", None);
        assert!(findings.is_empty(), "control `{name}` must emit 0 CLI findings: {findings:?}");

        let study = run_proof_study(td.path(), "latest", None);
        let cases = study["cases"].as_array().unwrap();
        if expect_unknown_case {
            assert_eq!(cases.len(), 1, "control `{name}` expected 1 unknown case: {study}");
            assert_eq!(cases[0]["status"], "unknown", "control `{name}` must be unknown: {study}");
        } else {
            assert!(cases.is_empty(), "control `{name}` expected 0 cases: {study}");
        }
    }
}

#[test]
fn deterministic_across_1_and_4_rayon_threads() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"det-latest","private":true,"type":"module"}"#);
    write(td.path(), "src/use-object.ts", USE_OBJECT_PARENT);
    write(td.path(), "src/renamed.ts", &rename_all_identifiers(USE_OBJECT_PARENT));

    let run_with_threads = |threads: &str| -> Value {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .current_dir(td.path())
            .env("RAYON_NUM_THREADS", threads)
            .args(["--format", "json", "--fail-on", "none"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let mut val: Value = serde_json::from_slice(&out.stdout).unwrap();
        if let Some(budget) = val.pointer_mut("/plan/budget") {
            budget["analysis_ms"] = serde_json::json!(0);
            budget["planning_ms"] = serde_json::json!(0);
        }
        val
    };

    let t1 = run_with_threads("1");
    let t4 = run_with_threads("4");
    assert_eq!(t1, t4, "1-thread vs 4-thread JSON output must be identical");
}
