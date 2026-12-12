//! Diff mode's verdict on a head finding whose key the base lacks: new, unless the base finding it
//! continues sits in the code this one corresponds to.

mod support;

use serde_json::Value;
use support::{commit, git, json, repo};

/// A component `name` with one `useState` cell per name in `cells`; a form also has a change
/// handler and an input per cell.
fn component(name: &str, cells: &[&str], form: bool) -> String {
    let mut body = String::new();
    for c in cells {
        body += &format!("  const [{c}, set_{c}] = useState('')\n");
        if form {
            body += &format!("  const change_{c} = (event: {{ target: {{ value: string }} }}) => set_{c}(event.target.value.trim())\n");
        }
    }
    let shown: String = match form {
        true => cells.iter().map(|c| format!("<input value={{{c}}} onChange={{change_{c}}} />")).collect(),
        false => cells.iter().map(|c| format!("{{{c}}}")).collect(),
    };
    format!("import {{ useState }} from 'react'\n\nexport function {name}() {{\n{body}  return <p>{shown}</p>\n}}\n")
}

const ALPHA: [&str; 11] = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k"];
const BETA: [&str; 11] = ["name", "mail", "phone", "street", "city", "zip", "country", "note", "role", "team", "badge"];

fn statuses(report: &Value, rule: &str) -> Vec<(String, String)> {
    let findings = report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule);
    findings.map(|f| (f["path"].as_str().unwrap().to_string(), f["status"].as_str().unwrap().to_string())).collect()
}

#[test]
fn a_component_that_replaces_another_is_new_and_a_renamed_one_is_inherited() {
    let td = repo(&[("src/alpha.tsx", &component("Alpha", &ALPHA, false))]);
    let dir = td.path();
    git(dir, &["rm", "-q", "src/alpha.tsx"]);
    support::write(dir, "src/beta.tsx", &component("Beta", &BETA, true));
    commit(dir, "replace Alpha with Beta");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(statuses(&report, "state-explosion"), [("src/beta.tsx".to_string(), "new".to_string())], "{report}");

    git(dir, &["reset", "-q", "--hard", "main"]);
    support::write(dir, "src/alpha.tsx", &component("Beta", &BETA, true));
    commit(dir, "replace Alpha with Beta in its file");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(statuses(&report, "state-explosion"), [("src/alpha.tsx".to_string(), "new".to_string())], "{report}");

    git(dir, &["reset", "-q", "--hard", "main"]);
    let edited = component("Alpha", &ALPHA, false).replace("Alpha", "Gamma").replace("  return", "  console.info(a)\n  return");
    support::write(dir, "src/alpha.tsx", &edited);
    commit(dir, "rename and edit Alpha");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(statuses(&report, "state-explosion"), [], "{report}");
    assert!(report["inherited"].as_u64().unwrap() >= 1, "{report}");
}

#[test]
fn a_finding_about_a_renamed_file_is_inherited() {
    let store = "export const read = (key: string) => localStorage.getItem(key)\n";
    let td = repo(&[("src/legacy.ts", store)]);
    let dir = td.path();
    let full = json(dir, &[]).1;
    assert_eq!(statuses(&full, "compat-shim"), [("src/legacy.ts".to_string(), "new".to_string())], "{full}");
    git(dir, &["mv", "src/legacy.ts", "src/legacy-store.ts"]);
    commit(dir, "rename");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(statuses(&report, "compat-shim"), [], "{report}");
}

#[test]
fn slop_in_a_function_hoisted_out_of_its_parent_is_inherited() {
    let inner = "function read(path: string) {\n    try {\n      return path.trim()\n    } finally {\n      return ''\n    }\n  }";
    let nested = format!("export function load(path: string) {{\n  {inner}\n  return read(path)\n}}\n");
    let hoisted = format!("export function load(path: string) {{\n  return read(path)\n}}\n\n{}\n", inner.replace("\n  ", "\n"));
    let td = repo(&[("src/load.ts", &nested)]);
    let dir = td.path();
    support::write(dir, "src/load.ts", &hoisted);
    commit(dir, "hoist read");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    assert_eq!(statuses(&report, "finally-overrides-error"), [], "{report}");
    assert!(report["inherited"].as_u64().unwrap() >= 1, "{report}");
}

fn messages(report: &Value, rule: &str) -> Vec<(String, String)> {
    let findings = report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule);
    findings.map(|f| (f["path"].as_str().unwrap().to_string(), f["message"].as_str().unwrap().to_string())).collect()
}

#[test]
fn a_renamed_file_keeps_its_delta_findings() {
    let base = "export function route(x: number, mode = 'fast'): number {\n  if (x > 1) {\n    return 1\n  }\n  return 0\n}\n";
    let nested = "  if (x > 2) {\n    if (x > 3) {\n      if (x > 4) {\n        return 3\n      }\n    }\n  }\n  if (x < 0) {\n    if (x < -1) {\n      return -1\n    }\n  }\n  if (mode === 'slow') {\n    return 5\n  }\n";
    let head = base.replace("'fast'", "'slow'").replace("  return 0\n", &format!("{nested}  return 0\n"));
    let td = repo(&[("src/route.ts", base)]);
    let dir = td.path();
    git(dir, &["mv", "src/route.ts", "src/router.ts"]);
    support::write(dir, "src/router.ts", &head);
    commit(dir, "rename route.ts and grow route");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    let path = "src/router.ts".to_string();
    assert_eq!(
        messages(&report, "complexity-regression"),
        [(path.clone(), "cognitive complexity rose from 1 to 11".to_string())],
        "{report}"
    );
    let changed = "the default of `mode` in `route` changed from `'fast'` to `'slow'`".to_string();
    assert_eq!(messages(&report, "default-changed"), [(path, changed)], "{report}");
}

#[test]
fn a_parameter_inserted_mid_list_shifts_no_comparison() {
    let base = "export type Body = { text: string }\n\nexport function send(host: string, body: Body, retries = 3, timeout?: number) {\n  return [host, body, retries, timeout]\n}\n";
    let head = base
        .replace(
            "host: string, body: Body, retries = 3, timeout?: number",
            "host: string, port: number, body: any, retries = 5, timeout: number",
        )
        .replace("[host,", "[host, port,");
    let td = repo(&[("src/send.ts", base)]);
    let dir = td.path();
    support::write(dir, "src/send.ts", &head);
    commit(dir, "add a port");
    let (_, report) = json(dir, &["--diff", "main..HEAD"]);
    let only = |rule: &str| messages(&report, rule).into_iter().map(|(_, message)| message).collect::<Vec<_>>();
    assert_eq!(only("default-changed"), ["the default of `retries` in `send` changed from `3` to `5`"], "{report}");
    assert_eq!(only("optionality-regression"), ["`timeout` of `send` was optional and is required now"], "{report}");
    assert_eq!(only("type-widening-regression"), ["`body` of `send` widened from `Body` to `any`"], "{report}");
}
