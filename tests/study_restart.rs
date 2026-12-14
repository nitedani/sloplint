//! End-to-end integration tests for `--study restart` (Crash Simulator byte-prefix recovery).

mod support;

use serde_json::Value;
use support::{code, commit, json, repo, slopzero, write};
use tempfile::TempDir;

const OPENAGENT_DIRECT_REGISTRY: &str = r#"
export interface FsAdapter {
  readFile(path: string, enc: string): Promise<string>;
  writeFile(path: string, data: string, enc: string): Promise<void>;
  rename?(src: string, dst: string): Promise<void>;
}

export interface Registry {
  projects: string[];
}

export async function readRegistry(fs: FsAdapter, filePath: string): Promise<Registry> {
  try {
    const raw = await fs.readFile(filePath, 'utf8');
    return JSON.parse(raw);
  } catch {
    return { projects: [] };
  }
}

export async function writeRegistry(fs: FsAdapter, filePath: string, data: Registry): Promise<void> {
  await fs.writeFile(filePath, JSON.stringify(data, null, 2), 'utf8');
}

export async function addProject(fs: FsAdapter, filePath: string, project: string): Promise<void> {
  const reg = await readRegistry(fs, filePath);
  reg.projects.push(project);
  await writeRegistry(fs, filePath, reg);
}
"#;

const OPENAGENT_CONDITIONAL_FALLBACK_REGISTRY: &str = r#"
export interface FsAdapter {
  readFile(path: string, enc: string): Promise<string>;
  writeFile(path: string, data: string, enc: string): Promise<void>;
  rename?(src: string, dst: string): Promise<void>;
}

export interface Registry {
  projects: string[];
}

export async function readRegistry(fs: FsAdapter, filePath: string): Promise<Registry> {
  try {
    const raw = await fs.readFile(filePath, 'utf8');
    return JSON.parse(raw);
  } catch {
    return { projects: [] };
  }
}

export async function writeRegistry(fs: FsAdapter, filePath: string, data: Registry): Promise<void> {
  const payload = JSON.stringify(data, null, 2);
  if (fs.rename) {
    const tmpPath = `${filePath}.${process.pid}.tmp`;
    await fs.writeFile(tmpPath, payload, 'utf8');
    await fs.rename(tmpPath, filePath);
  } else {
    await fs.writeFile(filePath, payload, 'utf8');
  }
}

export async function addProject(fs: FsAdapter, filePath: string, project: string): Promise<void> {
  const reg = await readRegistry(fs, filePath);
  reg.projects.push(project);
  await writeRegistry(fs, filePath, reg);
}
"#;

const SAFE_ATOMIC_REGISTRY: &str = r#"
export interface FsAdapter {
  readFile(path: string, enc: string): Promise<string>;
  writeFile(path: string, data: string, enc: string): Promise<void>;
  rename(src: string, dst: string): Promise<void>;
}

export interface Registry {
  projects: string[];
}

export async function readRegistry(fs: FsAdapter, filePath: string): Promise<Registry> {
  try {
    const raw = await fs.readFile(filePath, 'utf8');
    return JSON.parse(raw);
  } catch {
    return { projects: [] };
  }
}

export async function writeRegistry(fs: FsAdapter, filePath: string, data: Registry): Promise<void> {
  const tmpPath = `${filePath}.${process.pid}.tmp`;
  await fs.writeFile(tmpPath, JSON.stringify(data, null, 2), 'utf8');
  await fs.rename(tmpPath, filePath);
}

export async function addProject(fs: FsAdapter, filePath: string, project: string): Promise<void> {
  const reg = await readRegistry(fs, filePath);
  reg.projects.push(project);
  await writeRegistry(fs, filePath, reg);
}
"#;

const BROKEN_RENAME_REGISTRY: &str = r#"
export interface FsAdapter {
  readFile(path: string, enc: string): Promise<string>;
  writeFile(path: string, data: string, enc: string): Promise<void>;
  rename(src: string, dst: string): Promise<void>;
}

export interface Registry {
  projects: string[];
}

export async function readRegistry(fs: FsAdapter, filePath: string): Promise<Registry> {
  try {
    const raw = await fs.readFile(filePath, 'utf8');
    return JSON.parse(raw);
  } catch {
    return { projects: [] };
  }
}

export async function writeRegistry(fs: FsAdapter, filePath: string, data: Registry): Promise<void> {
  const tmpPath = `${filePath}.tmp`;
  await fs.writeFile(tmpPath, JSON.stringify(data, null, 2), 'utf8');
  await fs.rename(tmpPath, `${filePath}.bak`);
}

export async function addProject(fs: FsAdapter, filePath: string, project: string): Promise<void> {
  const reg = await readRegistry(fs, filePath);
  reg.projects.push(project);
  await writeRegistry(fs, filePath, reg);
}
"#;

const BROKEN_RENAME_LITERAL_REGISTRY: &str = r#"
import fs from 'node:fs/promises';

export async function readRegistry(filePath: string) {
  try {
    return JSON.parse(await fs.readFile(filePath, 'utf8'));
  } catch {
    return [];
  }
}

export async function writeRegistry(filePath: string, data: string[]) {
  const tmpPath = `${filePath}.tmp`;
  await fs.writeFile(tmpPath, JSON.stringify(data), 'utf8');
  await fs.rename(tmpPath, '/tmp/unrelated-store.json');
}
"#;

const STRICT_ENOENT_REGISTRY: &str = r#"
import fs from 'node:fs/promises';

export async function readRegistry(filePath: string) {
  try {
    return JSON.parse(await fs.readFile(filePath, 'utf8'));
  } catch (err: any) {
    if (err?.code === 'ENOENT') {
      return { projects: [] };
    }
    throw err;
  }
}

export async function writeRegistry(filePath: string, data: { projects: string[] }) {
  await fs.writeFile(filePath, JSON.stringify(data, null, 2), 'utf8');
}
"#;

fn find_mode<'a>(interactive: &'a Value, label: &str) -> &'a Value {
    interactive["modes"]
        .as_array()
        .expect("modes array")
        .iter()
        .find(|m| m["label"].as_str() == Some(label))
        .unwrap_or_else(|| panic!("missing mode {label:?} in {interactive}"))
}

#[test]
fn openagent_direct_write_silent_catch_proves_permanent_data_loss() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"registry-demo","private":true,"type":"module"}"#);
    write(td.path(), "src/registry.ts", OPENAGENT_DIRECT_REGISTRY);

    let (exit_code, report) = json(td.path(), &["--study", "restart"]);
    assert_eq!(exit_code, 0);
    assert_eq!(report["study"], "restart");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 restart case: {report}");

    let case = &cases[0];
    assert_eq!(case["study"], "restart");
    assert_eq!(case["status"], "witness");
    let n = r#"{"projects":["/a","/b"]}"#.len();

    let metrics = case["summary_metrics"].as_array().unwrap();
    assert!(metrics.iter().any(|m| m[0] == "Direct-write bad prefixes" && m[1] == format!("{n} / {n}")), "{metrics:?}");
    assert!(metrics.iter().any(|m| m[0] == "Temp-rename bad prefixes" && m[1] == format!("0 / {}", n + 2)), "{metrics:?}");

    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "restart");

    let direct = find_mode(interactive, "Direct write");
    assert_eq!(direct["default"], true);
    let direct_cuts = direct["cuts"].as_array().unwrap();
    assert!(direct_cuts.len() >= 4, "expected representative cuts: {direct_cuts:?}");
    // Byte 0 (empty truncate) and byte 1 (opening brace `{`) reopen empty and lose "/a".
    assert_eq!(direct_cuts[0]["bytes"], 0);
    assert_eq!(direct_cuts[0]["disk"], "");
    assert_eq!(direct_cuts[0]["reopen"], "[]");
    assert_eq!(direct_cuts[0]["after_next_save"], r#"["/c"]"#);
    assert_eq!(direct_cuts[0]["lost"], serde_json::json!(["/a"]));
    assert_eq!(direct_cuts[1]["bytes"], 1);
    assert_eq!(direct_cuts[1]["disk"], "{");
    assert_eq!(direct_cuts[1]["lost"], serde_json::json!(["/a"]));
    // All partial cuts lose "/a"; final complete write preserves everything.
    for cut in &direct_cuts[..direct_cuts.len() - 1] {
        assert_eq!(cut["lost"], serde_json::json!(["/a"]), "expected /a lost at cut {cut}");
    }
    let last_direct = direct_cuts.last().unwrap();
    assert_eq!(last_direct["bytes"], n);
    assert_eq!(last_direct["lost"], serde_json::json!([]));

    // Atomic temp + rename control mode preserves "/a" at every cut.
    let atomic = find_mode(interactive, "Atomic temp + rename");
    assert_eq!(atomic["default"], false);
    let atomic_cuts = atomic["cuts"].as_array().unwrap();
    for cut in atomic_cuts {
        assert_eq!(cut["lost"], serde_json::json!([]), "atomic cut must lose 0 records: {cut}");
    }
    assert_eq!(atomic_cuts[0]["reopen"], r#"["/a"]"#);
    assert_eq!(atomic_cuts[0]["after_next_save"], r#"["/a","/c"]"#);
    assert!(atomic_cuts[0]["temp_disk"].is_string());
    let last_atomic = atomic_cuts.last().unwrap();
    assert_eq!(last_atomic["reopen"], r#"["/a","/b"]"#);
    assert!(last_atomic.get("temp_disk").is_none());
}

#[test]
fn openagent_conditional_rename_fallback_detects_direct_branch() {
    let td = repo(&[
        ("package.json", r#"{"name":"registry-fallback","private":true,"type":"module"}"#),
        ("src/registry.ts", OPENAGENT_DIRECT_REGISTRY),
    ]);
    write(td.path(), "src/registry.ts", OPENAGENT_CONDITIONAL_FALLBACK_REGISTRY);
    commit(td.path(), "add conditional atomic rename with direct fallback");

    // Full scan flags the direct-write fallback branch.
    let (code_full, full_report) = json(td.path(), &["--study", "restart"]);
    assert_eq!(code_full, 0);
    let cases = full_report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected fallback case: {full_report}");
    let case = &cases[0];
    assert_eq!(case["status"], "witness");
    let obs = case["observations"].as_array().unwrap();
    assert!(obs.iter().any(|o| o.as_str().is_some_and(|s| s.contains("without rename"))), "expected fallback observation: {obs:?}");
    let interactive = &case["interactive"];
    assert_eq!(interactive["kind"], "restart");
    let direct = find_mode(interactive, "Direct write");
    assert_eq!(direct["default"], true);
    let atomic = find_mode(interactive, "Atomic temp + rename");
    assert_eq!(atomic["default"], false);
    assert!(atomic["cuts"].as_array().unwrap().iter().all(|c| c["lost"] == serde_json::json!([])));

    // Diff mode contrasts base direct write against head conditional fallback.
    let (code_diff, diff_report) = json(td.path(), &["--diff", "main..HEAD", "--study", "restart"]);
    assert_eq!(code_diff, 0);
    let diff_cases = diff_report["cases"].as_array().unwrap();
    assert_eq!(diff_cases.len(), 1, "expected diff fallback case: {diff_report}");
    let diff_metrics = diff_cases[0]["summary_metrics"].as_array().unwrap();
    assert!(diff_metrics.iter().any(|m| m[0] == "Base strategy" && m[1] == "direct write"), "{diff_metrics:?}");
    assert!(
        diff_metrics.iter().any(|m| m[0] == "Head strategy" && m[1] == "atomic temp + rename with direct fallback"),
        "{diff_metrics:?}"
    );
}

#[test]
fn safe_atomic_rename_only_produces_zero_cases_in_full_scan_and_passes_diff() {
    let td = repo(&[
        ("package.json", r#"{"name":"registry-safe","private":true,"type":"module"}"#),
        ("src/registry.ts", OPENAGENT_DIRECT_REGISTRY),
    ]);
    write(td.path(), "src/registry.ts", SAFE_ATOMIC_REGISTRY);
    commit(td.path(), "require atomic temp + rename");

    // Full scan negative control: 0 vulnerability cases.
    let (code_full, full_report) = json(td.path(), &["--study", "restart"]);
    assert_eq!(code_full, 0);
    assert_eq!(full_report["cases"], serde_json::json!([]), "safe atomic writer must produce 0 cases: {full_report}");

    // Diff mode proves transition from direct write to safe atomic temp + rename.
    let (code_diff, diff_report) = json(td.path(), &["--diff", "main..HEAD", "--study", "restart"]);
    assert_eq!(code_diff, 0);
    let diff_cases = diff_report["cases"].as_array().unwrap();
    assert_eq!(diff_cases.len(), 1, "expected diff preservation proof: {diff_report}");
    let case = &diff_cases[0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    let atomic = find_mode(&case["interactive"], "Atomic temp + rename");
    assert_eq!(atomic["default"], true);
    assert!(atomic["cuts"].as_array().unwrap().iter().all(|c| c["lost"] == serde_json::json!([])));
    let _direct = find_mode(&case["interactive"], "Direct write");
}

#[test]
fn broken_rename_destination_fails_atomic_preservation_check() {
    for (name, source) in [("suffix-mismatch", BROKEN_RENAME_REGISTRY), ("literal-mismatch", BROKEN_RENAME_LITERAL_REGISTRY)] {
        let td = TempDir::new().unwrap();
        write(td.path(), "package.json", r#"{"name":"broken-rename","private":true,"type":"module"}"#);
        write(td.path(), "src/registry.ts", source);

        let (exit_code, report) = json(td.path(), &["--study", "restart"]);
        assert_eq!(exit_code, 0, "{name}");
        let cases = report["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 1, "{name}: expected broken rename to be flagged: {report}");
        let case = &cases[0];
        assert_eq!(case["status"], "witness", "{name}");
        let broken_mode = find_mode(&case["interactive"], "Broken rename");
        assert_eq!(broken_mode["default"], true, "{name}");
        let last_cut = broken_mode["cuts"].as_array().unwrap().last().unwrap();
        assert_eq!(last_cut["lost"], serde_json::json!(["/b"]), "{name}: expected /b lost after broken rename: {last_cut}");
        let _atomic = find_mode(&case["interactive"], "Atomic temp + rename");
    }
}

#[test]
fn html_report_embeds_valid_restart_study_interactive_spec() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"html-restart","private":true,"type":"module"}"#);
    write(td.path(), "src/registry.ts", OPENAGENT_DIRECT_REGISTRY);

    let out = slopzero(td.path(), &["--study", "restart", "--format", "html"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let html = String::from_utf8(out.stdout).unwrap();
    let embedded = html
        .split_once(r#"<script type="application/json" id="slopzero-data">"#)
        .expect("embedded JSON script")
        .1
        .split_once("</script>")
        .expect("closing script tag")
        .0;
    let parsed: Value = serde_json::from_str(embedded).expect("valid embedded StudyReport JSON");
    assert_eq!(parsed["version"], 1);
    assert_eq!(parsed["study"], "restart");
    let cases = parsed["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    let interactive = &cases[0]["interactive"];
    assert_eq!(interactive["kind"], "restart");
    let _direct = find_mode(interactive, "Direct write");
    let _atomic = find_mode(interactive, "Atomic temp + rename");
}

const UNRELATED_READ_WRITE: &str = r#"
import fs from 'node:fs/promises';

export async function transformConfig() {
  let cfg: { items: string[] } = { items: [] };
  try {
    cfg = JSON.parse(await fs.readFile('/etc/app/input.json', 'utf8'));
  } catch {
    cfg = { items: [] };
  }
  await fs.writeFile('/var/cache/output.json', JSON.stringify(cfg), 'utf8');
}
"#;

#[test]
fn strict_enoent_catch_and_test_files_produce_zero_false_alarms() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"neg-controls","private":true,"type":"module"}"#);
    write(td.path(), "src/strict.ts", STRICT_ENOENT_REGISTRY);
    write(td.path(), "src/unrelated.ts", UNRELATED_READ_WRITE);
    write(td.path(), "src/registry.test.ts", OPENAGENT_DIRECT_REGISTRY);

    let (exit_code, report) = json(td.path(), &["--study", "restart"]);
    assert_eq!(exit_code, 0);
    assert_eq!(report["cases"], serde_json::json!([]), "expected 0 false alarms: {report}");
}
