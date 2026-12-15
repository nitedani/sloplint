mod support;

use serde_json::{Value, json};
use std::process::Command;
use support::{commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const RULE: &str = "missed-initial-abort";
const PATH: &str = "lib/helpers/composeSignals.js";
const PARENT: &str = r#"
const composeSignals = (signals, timeout) => {
  signals = signals ? signals.filter(Boolean) : [];
  if (!timeout && !signals.length) return;
  const controller = new AbortController();
  let done = false;
  const cancel = function(event) {
    if (!done) {
      done = true;
      release();
      controller.abort(this.reason);
    }
  };
  let timer = timeout && setTimeout(cancel, timeout);
  const release = () => {
    timer && clearTimeout(timer);
    signals.forEach(s => s.unsubscribe ? s.unsubscribe(cancel) : s.removeEventListener('abort', cancel));
    signals = null;
  };
  signals.forEach(s => s.addEventListener('abort', cancel, {once: true}));
  const { signal } = controller;
  signal.unsubscribe = () => queueMicrotask(release);
  return signal;
};
export default composeSignals;
"#;

const SIMPLE: &str = r#"
export function combine(inputs) {
  const sink = new AbortController();
  const send = () => sink.abort();
  for (const item of inputs) {
    item.addEventListener("abort", send);
  }
  return sink.signal;
}
"#;

fn fixed(test: &str) -> String {
    PARENT
        .replace(
            "s => s.addEventListener",
            &format!("s => {{ if (done) return; if ({test}) {{ cancel.call(s); return; }} s.addEventListener"),
        )
        .replace("{once: true}));", "{once: true}); });")
}

fn single(doc: &Value) -> &Value {
    let [case] = &doc["cases"].as_array().unwrap()[..] else { panic!("{doc}") };
    case
}

fn check(source: &str, failures: usize) -> Value {
    let td = TempDir::new().unwrap();
    write(td.path(), "src/wire.js", source);
    let doc = run_proof_study(td.path(), "missed-abort", None);
    let case = single(&doc);
    assert_eq!(case["status"], if failures == 0 { "exhaustive_within_scope" } else { "witness" }, "{case}");
    let proof = &case["interactive"];
    assert_eq!(proof["total_histories"], 13);
    assert_eq!(proof["failing_histories"], failures);
    let (_, findings) = default_cli_proof_findings(td.path(), RULE, None);
    assert_eq!(findings.len(), usize::from(failures > 0));
    proof.clone()
}

#[test]
fn parent_and_fix_contrast_the_first_abort_at_return() {
    let td = repo(&[(PATH, PARENT)]);
    let doc = run_proof_study(td.path(), "missed-abort", None);
    let proof = &single(&doc)["interactive"];
    assert_eq!(proof["total_histories"], 13);
    assert_eq!(proof["failing_histories"], 6);
    assert_eq!(proof["witness"], json!({"initially_aborted":[true], "future_events":[], "expected_owner":0, "actual_owner":null}));
    let (exit, findings) = default_cli_proof_findings(td.path(), RULE, None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["path"], PATH);
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["span"]["line"], 20);

    write(td.path(), PATH, &fixed("s.aborted"));
    commit(td.path(), "forward prior aborts");
    let diff = Some("main..HEAD");
    let doc = run_proof_study(td.path(), "missed-abort", diff);
    let case = single(&doc);
    assert_eq!(case["status"], "exhaustive_within_scope", "{case}");
    assert_eq!(case["interactive"]["initial_check"], "ChecksAbortedAndStops");
    assert_eq!(case["interactive"]["diff_contrast"], json!({"base_failing":6,"head_failing":0}));
    assert!(default_cli_proof_findings(td.path(), RULE, diff).1.is_empty());
    assert!(default_cli_proof_findings(td.path(), RULE, None).1.is_empty());
    write(td.path(), PATH, PARENT);
    commit(td.path(), "regress forwarding");
    assert_eq!(default_cli_proof_findings(td.path(), RULE, Some("HEAD~1..HEAD")).1.len(), 1);
}

#[test]
fn boolean_inversion_and_renaming() {
    check(&fixed("s.aborted === true"), 0);
    check(&fixed("s.aborted").replace("if (s.aborted) { cancel.call(s); return; }", ""), 6);
    let inverted = check(&fixed("!s.aborted"), 13);
    assert_eq!(inverted["witness"], json!({"initially_aborted":[false],"future_events":[],"expected_owner":null,"actual_owner":0}));
    check(
        &PARENT.replace("composeSignals", "join").replace("cancel", "stop").replace("controller", "output").replace("signals", "items"),
        6,
    );
}

#[test]
fn for_of_and_native_subscription_arm() {
    check(SIMPLE, 6);
    check(
        &SIMPLE.replace(
            "const send = () => sink.abort();",
            "let sent = false; function send() { if (sent) return; sent = true; sink.abort(); }",
        ),
        6,
    );
    let guarded = SIMPLE.replace("item.addEventListener", "if (item.aborted) { send.call(item); break; } item.addEventListener");
    check(&guarded, 0);
    check(&guarded.replace("break;", "return sink.signal;"), 0);
    assert_eq!(check(&guarded.replace("break;", ""), 0)["initial_check"], "ChecksAbortedWithoutStopping");
    check(&SIMPLE.replace("item.addEventListener", "item.subscribe ? item.subscribe(send) : item.addEventListener"), 6);
}

#[test]
fn only_native_reachable_composition_is_proved() {
    let closed = SIMPLE.replace("export ", "");
    check(&format!("{closed} export function relay(input) {{ return combine([input]); }}"), 6);
    check(&format!("{closed} export function relay(input, run) {{ if (input.aborted) return; run(); return combine([input]); }}"), 6);
    check(&format!("{closed} export function make() {{ const c = new AbortController(); c.abort(); return combine([c.signal]); }}"), 6);
    for source in [
        SIMPLE.replace("new AbortController", "new CustomController"),
        format!("class AbortController {{}} {SIMPLE}"),
        format!("{closed} export const make = () => combine([new AbortController().signal]);"),
        format!("{closed} export function make() {{ const c = new AbortController(); return combine([c.signal]); }}"),
        format!("{closed} export function relay(input) {{ if (input.aborted) return; return combine([input]); }}"),
        format!("{closed} export const run = () => combine([new ReplayingSignal()]);"),
        SIMPLE.replace("item.addEventListener(\"abort\", send)", "item.subscribe(send)"),
        format!("{closed} export function relay(input) {{ if (!input.aborted) {{ return combine([input]); }} }}"),
        SIMPLE.replace("return sink.signal;", "return () => sink.abort();"),
        SIMPLE.replace("sink.abort()", "other.abort()"),
        SIMPLE.replace("sink.abort()", "sink.abort(transform())"),
        format!("import Wrap from './wrapper'; {}", SIMPLE.replace("sink.abort()", "sink.abort(new Wrap('failed'))")),
        PARENT.replace("release();", "opaque();"),
        SIMPLE.replace("return sink.signal;", "if (inputs.some(x => x.aborted)) send(); return sink.signal;"),
        SIMPLE.replace("item.addEventListener", "if (other.aborted) { send(); break; } item.addEventListener"),
        SIMPLE.replace("function combine(inputs)", "function combine(inputs: ReplaySignal[])"),
    ] {
        let td = TempDir::new().unwrap();
        write(td.path(), "src/control.ts", &source);
        let doc = run_proof_study(td.path(), "missed-abort", None);
        assert_eq!(single(&doc)["status"], "unknown", "{source}");
        assert!(default_cli_proof_findings(td.path(), RULE, None).1.is_empty(), "{source}");
    }
}

#[test]
fn default_findings_are_deterministic() {
    let td = TempDir::new().unwrap();
    write(td.path(), PATH, PARENT);
    write(td.path(), "src/other.js", SIMPLE);
    let findings = |threads: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .current_dir(td.path())
            .env("RAYON_NUM_THREADS", threads)
            .args(["--format", "json"])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == RULE).cloned().collect::<Vec<_>>()
    };
    let one = findings("1");
    assert_eq!(one.len(), 2);
    assert_eq!(one, findings("4"));
}
