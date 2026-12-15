//! Helpers every integration test file shares: run the binary, read its JSON, build git repositories.
#![allow(dead_code, reason = "each test file uses some of the helpers")]

use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::TempDir;

pub fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

pub fn slopzero(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir).args(args).output().unwrap()
}

pub fn code(out: &Output) -> i32 {
    out.status.code().unwrap()
}

pub fn json(dir: &Path, args: &[&str]) -> (i32, serde_json::Value) {
    let out = slopzero(dir, &[args, &["--format", "json"]].concat());
    let value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)));
    (code(&out), value)
}

pub fn rules(report: &serde_json::Value) -> Vec<String> {
    report["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap().to_string()).collect()
}

pub fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git").current_dir(dir).args(args).output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// A repo whose `main` holds `files`, with a `feature` branch checked out.
pub fn repo(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    git(td.path(), &["init", "-q", "-b", "main"]);
    git(td.path(), &["config", "user.name", "t"]);
    git(td.path(), &["config", "user.email", "t@example.com"]);
    for (path, text) in files {
        write(td.path(), path, text);
    }
    commit(td.path(), "base");
    git(td.path(), &["checkout", "-q", "-b", "feature"]);
    td
}

pub fn commit(dir: &Path, message: &str) {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "--allow-empty", "-m", message]);
}

/// Runs one offline proof engine directly via the `slopzero` library API, mirroring how
/// `slopzero` loads snapshots (worktree or `--diff` revisions), and returns the serialized
/// `{ version, study, repo, head, base, cases }` JSON document.
pub fn run_proof_study(dir: &Path, engine: &str, diff: Option<&str>) -> serde_json::Value {
    let location = slopzero::snapshot::locate(dir).unwrap();
    let root = &location.root;
    let (head_snapshot, base_snapshot) = match diff {
        None => {
            let mut head = slopzero::snapshot::Snapshot::from_worktree(&location).unwrap();
            if location.in_git {
                head.history = slopzero::history::load(root, "HEAD", None);
            }
            (head, None)
        }
        Some(spec) => {
            let (base, head_rev) = slopzero::snapshot::revisions(root, spec).unwrap();
            let mut head = match &head_rev {
                Some(rev) => slopzero::snapshot::Snapshot::from_tree(root, rev).unwrap(),
                None => slopzero::snapshot::Snapshot::from_worktree(&location).unwrap(),
            };
            head.history = slopzero::history::load(root, head_rev.as_deref().unwrap_or("HEAD"), Some(&base));
            let mut base_snapshot = slopzero::snapshot::Snapshot::from_tree(root, &base).unwrap();
            base_snapshot.history = slopzero::history::load(root, &base, None);
            (head, Some(base_snapshot))
        }
    };
    let filters = slopzero::config::Filters { strict: false, only: &[], ignore: &[], allow: None };
    let policy = slopzero::config::Policy::load(base_snapshot.as_ref().unwrap_or(&head_snapshot), &filters).unwrap();
    let base = base_snapshot.as_ref().map(|s| slopzero::program::analyze(s, &policy).unwrap());
    let (head_program, _) = match &base {
        Some(base) => {
            let changed = head_snapshot
                .texts()
                .filter(|(path, text)| base.program.snapshot.text(path) != Some(text))
                .map(|(path, _)| path.clone())
                .collect();
            slopzero::program::rebuild(&base.program, &head_snapshot, &policy, &changed).unwrap()
        }
        None => slopzero::program::build(&head_snapshot, &policy).unwrap(),
    };
    let base_ref = base.as_ref().map(|b| &b.program);
    let mut cases = match engine {
        "consumers" => slopzero::study::consumer::run(&head_program, base_ref),
        "chunks" => slopzero::study::chunks::run(&head_program, base_ref),
        "restart" => slopzero::study::restart::run(&head_program, base_ref),
        "ci" => slopzero::study::ci::run(&head_program, base_ref),
        "parity" => slopzero::study::parity::run(&head_program, base_ref),
        "wake" => slopzero::study::wake::run(&head_program, base_ref),
        "memo" => slopzero::study::memo::run(&head_program, base_ref),
        "metric-quoting" => slopzero::study::metric_quoting::run(&head_program, base_ref),
        "fields" => slopzero::study::fields::run(&head_program, base_ref),
        "replay" => slopzero::study::replay::run(&head_program, base_ref),
        "buffers" => slopzero::study::buffers::run(&head_program, base_ref),
        "bindings" => slopzero::study::bindings::run(&head_program, base_ref),
        "leases" => slopzero::study::leases::run(&head_program, base_ref),
        "bodies" => slopzero::study::bodies::run(&head_program, base_ref),
        "redaction" => slopzero::study::redaction::run(&head_program, base_ref),
        "schema" => slopzero::study::schema::run(&head_program, base_ref),
        "scopes" => slopzero::study::scopes::run(&head_program, base_ref),
        "line-break" => slopzero::study::line_break::run(&head_program, base_ref),
        "limits" => slopzero::study::limits::run(&head_program, base_ref),
        "publication" => slopzero::study::publication::run(&head_program, base_ref),
        "negotiation" => slopzero::study::negotiation::run(&head_program, base_ref),
        "drain" => slopzero::study::drain::run(&head_program, base_ref),
        "hydration" => slopzero::study::hydration::run(&head_program, base_ref),
        "upsert" => slopzero::study::upsert::run(&head_program, base_ref),
        "sourcemaps" => slopzero::study::sourcemaps::run(&head_program, base_ref),
        "route-match" => slopzero::study::route_match::run(&head_program, base_ref),
        "removal" => slopzero::study::removal::run(&head_program, base_ref),
        "countdown" => slopzero::study::countdown::run(&head_program, base_ref),
        "invalidation" => slopzero::study::invalidation::run(&head_program, base_ref),
        "export-order" => slopzero::study::export_order::run(&head_program, base_ref),
        "once" => slopzero::study::once::run(&head_program, base_ref),
        "subscribe-gap" => slopzero::study::subscribe_gap::run(&head_program, base_ref),
        "latest" => slopzero::study::latest::run(&head_program, base_ref),
        "histogram" => slopzero::study::histogram::run(&head_program, base_ref),
        "half-open" => slopzero::study::half_open::run(&head_program, base_ref),
        "elapsed" => slopzero::study::elapsed::run(&head_program, base_ref),
        "pointer" => slopzero::study::pointer::run(&head_program, base_ref),
        "same-value" => slopzero::study::same_value::run(&head_program, base_ref),
        "semaphore" => slopzero::study::semaphore::run(&head_program, base_ref),
        "replace-template" => slopzero::study::replace_template::run(&head_program, base_ref),
        "equality-match" => slopzero::study::equality_match::run(&head_program, base_ref),
        "response-completion" => slopzero::study::response_completion::run(&head_program, base_ref),
        "thenable-slot" => slopzero::study::thenable_slot::run(&head_program, base_ref),
        "logical-clock" => slopzero::study::logical_clock::run(&head_program, base_ref),
        "retry-input" => slopzero::study::retry_input::run(&head_program, base_ref),
        "captured-constant" => slopzero::study::captured_constant::run(&head_program, base_ref),
        "cyclic-next-hop" => slopzero::study::cyclic_next_hop::run(&head_program, base_ref),
        "form-redecode" => slopzero::study::form_redecode::run(&head_program, base_ref),
        "cursor-skip" => slopzero::study::cursor_skip::run(&head_program, base_ref),
        "missed-abort" => slopzero::study::missed_abort::run(&head_program, base_ref),
        "namespace-default" => slopzero::study::namespace_default::run(&head_program, base_ref),
        "spent-throttle" => slopzero::study::spent_throttle::run(&head_program, base_ref),
        "trie-pruning" => slopzero::study::trie_pruning::run(&head_program, base_ref),
        "reviver-pollution" => slopzero::study::reviver_pollution::run(&head_program, base_ref),
        other => panic!("unknown proof engine `{other}`"),
    };
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    let repo = root.file_name().map_or_else(|| ".".to_string(), |name| name.to_string_lossy().into_owned());
    let head_rev = head_snapshot.rev.clone();
    let base_rev = base_snapshot.as_ref().and_then(|s| s.rev.clone());
    serde_json::json!({
        "version": 1,
        "study": engine,
        "repo": repo,
        "head": head_rev,
        "base": base_rev,
        "cases": cases,
    })
}

/// Runs the real `slopzero` binary with zero `--study` flag (`--format json`, plus optional `--diff`)
/// and returns `(exit_code, findings matching rule_id)`.
pub fn default_cli_proof_findings(dir: &Path, rule_id: &str, diff: Option<&str>) -> (i32, Vec<serde_json::Value>) {
    let args: Vec<&str> = match diff {
        Some(spec) => vec!["--diff", spec],
        None => vec![],
    };
    let (exit, report) = json(dir, &args);
    let matches =
        report["findings"].as_array().expect("findings array").iter().filter(|f| f["rule"].as_str() == Some(rule_id)).cloned().collect();
    (exit, matches)
}

/// Verifies that the default `slopzero` CLI (with zero `--study` flag) emits `rule_id` across
/// text, JSON, SARIF, HTML, and compact HTML, and produces identical findings with 1 vs 4 threads.
pub fn assert_default_cli_proof_rule_roundtrip(dir: &Path, rule_id: &str, diff: Option<&str>) {
    use base64::{Engine as _, engine::general_purpose::STANDARD};
    use flate2::read::GzDecoder;

    let base_args: Vec<&str> = match diff {
        Some(spec) => vec!["--diff", spec, "--fail-on", "none"],
        None => vec!["--fail-on", "none"],
    };
    let run_fmt = |extra: &[&str]| {
        let mut args = base_args.clone();
        args.extend_from_slice(extra);
        let out = slopzero(dir, &args);
        assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };

    let text = run_fmt(&["--format", "text"]);
    assert!(text.contains(rule_id), "missing `{rule_id}` in default text report:\n{text}");

    let json_text = run_fmt(&["--format", "json"]);
    let json_val: serde_json::Value = serde_json::from_str(&json_text).unwrap();
    let matching: Vec<_> = json_val["findings"].as_array().unwrap().iter().filter(|f| f["rule"].as_str() == Some(rule_id)).collect();
    assert!(!matching.is_empty(), "expected default CLI to emit `{rule_id}`: {json_val}");

    let sarif_text = run_fmt(&["--format", "sarif"]);
    let sarif_val: serde_json::Value = serde_json::from_str(&sarif_text).unwrap();
    assert!(
        sarif_val["runs"][0]["results"].as_array().unwrap().iter().any(|r| r["ruleId"].as_str() == Some(rule_id)),
        "missing `{rule_id}` in SARIF output: {sarif_val}"
    );

    let html = run_fmt(&["--format", "html"]);
    let embedded = html
        .split_once(r#"<script type="application/json" id="slopzero-data">"#)
        .expect("missing #slopzero-data")
        .1
        .split_once("</script>")
        .unwrap()
        .0;
    let html_val: serde_json::Value = serde_json::from_str(embedded).unwrap();
    assert_eq!(html_val["findings"], json_val["findings"]);

    let compact = run_fmt(&["--format", "html", "--compact"]);
    let gz = compact
        .split_once(r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#)
        .expect("missing #slopzero-data-gz")
        .1
        .split_once("</script>")
        .unwrap()
        .0;
    let decoded: serde_json::Value =
        serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).expect("valid base64").as_slice())).unwrap();
    assert_eq!(decoded["findings"], json_val["findings"]);

    let run_threads = |n: &str| -> serde_json::Value {
        let mut args = base_args.clone();
        args.extend_from_slice(&["--format", "json"]);
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir).env("RAYON_NUM_THREADS", n).args(&args).output().unwrap();
        assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        val["findings"].clone()
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}
