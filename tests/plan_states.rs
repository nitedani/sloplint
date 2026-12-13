mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::tempdir;

fn findings(files: &[(&str, &str)]) -> Vec<Value> {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let (code, report) = json(dir.path(), &["--only", "impossible-states", "--fail-on", "none"]);
    assert_eq!(code, 0);
    report["findings"].as_array().unwrap().clone()
}

fn messages(files: &[(&str, &str)]) -> Vec<String> {
    findings(files).iter().map(|f| f["message"].as_str().unwrap().to_string()).collect()
}

const COMPONENT: &str = include_str!("corpus/impossible-states/tp/component.tsx");
const CLASS: &str = include_str!("corpus/impossible-states/tp/class.ts");
const MODULE: &str = include_str!("corpus/impossible-states/tp/module.ts");
const CLOSURE: &str = include_str!("corpus/impossible-states/tp/closure.ts");
const REENTRANT: &str = include_str!("corpus/impossible-states/fp/reentrant-call.ts");
const ESCAPED: &str = include_str!("corpus/impossible-states/fp/escaped-setter.tsx");
const EXPORTED_FIELDS: &str = include_str!("corpus/impossible-states/fp/exported-fields.ts");

#[test]
fn a_component_reports_its_counts_slots_and_never_combinations() {
    let list = findings(&[("Report.tsx", COMPONENT)]);
    assert_eq!(list.len(), 1);
    assert_eq!(
        list[0]["message"],
        "component `Report`: `loading`, `error` and `data` reach 5 of their 8 combinations; never `loading` while `data` is set; `loading` while `error` is set"
    );
    assert_eq!(list[0]["measure"], 3);
    let notes: Vec<&str> = list[0]["witness"].as_array().unwrap().iter().map(|w| w["note"].as_str().unwrap()).collect();
    assert_eq!(notes, ["`loading`: boolean", "`error`: string or nothing", "`data`: string or nothing"]);
}

#[test]
fn a_class_module_and_closure_report_theirs() {
    assert_eq!(
        messages(&[("upload.ts", CLASS)]),
        [
            "class `Upload`: `#failure`, `#receipt` and `#sending` reach 5 of their 8 combinations; never `#receipt` is set while `#sending`; `#failure` is set while `#sending`"
        ]
    );
    assert_eq!(
        messages(&[("connection.ts", MODULE)]),
        [
            "module `connection`: `connecting`, `socket` and `lastError` reach 5 of their 8 combinations; never `connecting` while `lastError` is set; `connecting` while `socket` is set"
        ]
    );
    assert_eq!(
        messages(&[("deferred.ts", CLOSURE)]),
        [
            "function `deferred`: `settle` and `fail` reach 2 of their 4 combinations; never `settle` is unset while `fail` is set; `settle` is set while `fail` is unset"
        ]
    );
}

#[test]
fn a_callee_can_see_between_two_writes() {
    // `#emit` runs listeners that may read the object while `#busy` is set and `#result` still holds the last run's.
    assert!(messages(&[("job.ts", REENTRANT)]).is_empty());
    let silent = REENTRANT.replace("      this.#emit()\n", "");
    assert_eq!(messages(&[("job.ts", &silent)]).len(), 1);
}

#[test]
fn a_setter_passed_as_a_value_opens_its_slot() {
    assert!(messages(&[("Report.tsx", ESCAPED)]).is_empty());
    let kept = ESCAPED.replace("onError={setError}", "onError={() => {}}");
    assert_eq!(messages(&[("Report.tsx", &kept)]).len(), 1);
}

#[test]
fn public_fields_of_a_class_others_may_import_are_open() {
    assert!(messages(&[("loader.ts", EXPORTED_FIELDS)]).is_empty());
    let library = r#"{ "name": "loader", "version": "1.0.0", "main": "src/index.ts" }"#;
    let private = EXPORTED_FIELDS
        .replace("export class", "class")
        .replace("busy", "#busy")
        .replace("failure", "#failure")
        .replace("result", "#result")
        + "export const loader = new Loader()\n";
    assert_eq!(messages(&[("package.json", library), ("src/index.ts", &private)]).len(), 1);
    let public = EXPORTED_FIELDS.replace("export class", "class") + "export const loader = new Loader()\n";
    assert!(messages(&[("package.json", library), ("src/index.ts", &public)]).is_empty());
}

const APP: &str = r#"{ "name": "app", "private": true, "type": "module", "main": "src/main.ts" }"#;
const MAIN: &str = "import { send } from './sending'\n\nconst sending = await send(['a'], 'hi')\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
const SENDING: &str = "interface Sending {
  sent?: string
  start?: { prompt: string; title: string }
  unsent?: string
}

export async function send(sessions: string[], text: string): Promise<Sending> {
  for (const session of sessions) {
    try {
      await fetch(session)
      return { sent: session }
    } catch (error) {
      return { unsent: String(error) }
    }
  }
  return { start: { prompt: text, title: 'Design' } }
}
";

#[test]
fn an_object_type_reports_the_combinations_its_sites_build() {
    assert_eq!(
        messages(&[("package.json", APP), ("src/main.ts", MAIN), ("src/sending.ts", SENDING)]),
        [
            "type `Sending`: `sent`, `start` and `unsent` reach 3 of their 8 combinations; never `start` is set while `unsent` is set; `sent` is unset while `start` is unset and `unsent` is unset; `sent` is set while `unsent` is set; `sent` is set while `start` is set"
        ]
    );
}

#[test]
fn a_private_apps_additional_constructor_joins_but_a_librarys_public_type_stays_open() {
    let main = "import { send, type Sending } from './sending'\n\nconst both: Sending = { sent: 'a', unsent: 'b' }\n\
        const sending = Math.random() > 0.5 ? await send(['a'], 'hi') : both\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
    let sending = SENDING.replace("interface Sending", "export interface Sending");
    let joined = report(&[("package.json", APP), ("src/main.ts", main), ("src/sending.ts", &sending)]);
    let message = joined["findings"][0]["message"].as_str().unwrap();
    assert!(message.contains("reach 4 of their 8"), "{message}");
    assert!(!message.contains("`sent` is set while `unsent` is set"), "{message}");
    let union = joined["moves"][0]["text"].as_str().unwrap();
    assert!(union.contains("sent: string; unsent") || union.contains("sent?: string; unsent: string"), "{union}");
    for (unknown, declaration) in [("JSON.parse('external')", ""), ("receive()", "declare function receive(): Sending")] {
        let main = main.replace("{ sent: 'a', unsent: 'b' }", unknown);
        let main = format!("{main}\n{declaration}\n");
        assert!(messages(&[("package.json", APP), ("src/main.ts", &main), ("src/sending.ts", &sending)]).is_empty());
    }
    // A library hands what its entry returns to its users, who may build any combination.
    let library = APP.replace(r#""private": true"#, r#""version": "1.0.0""#);
    let entry = MAIN.replace("\n\nconst", "\n\nexport { send }\nconst");
    assert!(messages(&[("package.json", &library), ("src/main.ts", &entry), ("src/sending.ts", SENDING)]).is_empty());
    assert_eq!(messages(&[("package.json", &library), ("src/main.ts", MAIN), ("src/sending.ts", SENDING)]).len(), 1);
}

/// The JSON report of `files` under `impossible-states` alone.
fn report(files: &[(&str, &str)]) -> Value {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let (code, report) = json(dir.path(), &["--only", "impossible-states", "--fail-on", "none"]);
    assert_eq!(code, 0);
    report
}

const REPLY: &str = "export interface Reply {\n  ok: boolean\n  data?: string\n  error?: string\n}\n";
const USES_REPLIES: &str = "import { load } from './a'\nimport { fail } from './b'\nimport { empty } from './c'\nimport { retry } from './d'\n\n\
    const replies = [load(), fail(), empty, retry()]\nexport const said = replies.map((r) => (r.ok ? r.data : r.error))\n";

/// `Reply` declared in `types.ts` and built in four other files.
fn replies() -> Vec<(&'static str, String)> {
    vec![
        ("package.json", APP.to_string()),
        ("src/main.ts", USES_REPLIES.to_string()),
        ("src/types.ts", REPLY.to_string()),
        (
            "src/a.ts",
            "import type { Reply } from './types'\n\nexport function load(): Reply {\n  return { ok: true, data: 'x' }\n}\n".to_string(),
        ),
        (
            "src/b.ts",
            "import type { Reply } from './types'\n\nexport function fail(): Reply {\n  return { ok: false, error: 'boom' }\n}\n"
                .to_string(),
        ),
        ("src/c.ts", "import type { Reply } from './types'\n\nexport const empty: Reply = { ok: true }\n".to_string()),
        ("src/d.ts", "import type { Reply } from './types'\n\nexport function retry(): Reply {\n  return { ok: false }\n}\n".to_string()),
    ]
}

fn borrowed<'a>(files: &'a [(&'static str, String)]) -> Vec<(&'static str, &'a str)> {
    files.iter().map(|(p, t)| (*p, t.as_str())).collect()
}

#[test]
fn an_object_type_built_across_files_gets_the_union_of_every_file() {
    let report = report(&borrowed(&replies()));
    let messages: Vec<&str> = report["findings"].as_array().unwrap().iter().map(|f| f["message"].as_str().unwrap()).collect();
    assert_eq!(
        messages,
        [
            "type `Reply`: `ok`, `data` and `error` reach 4 of their 8 combinations; never not `ok` while `data` is set; `ok` while `error` is set"
        ]
    );
    let unions: Vec<&Value> = report["moves"].as_array().unwrap().iter().filter(|m| m["kind"] == "synthesize-union").collect();
    assert_eq!(unions.len(), 1);
    assert_eq!(unions[0]["text"], "type Reply =\n  | { ok: false; error?: string }\n  | { ok: true; data?: string }");
    let steps: Vec<&str> = unions[0]["steps"].as_array().unwrap().iter().map(|s| s["text"].as_str().unwrap()).collect();
    assert!(steps.iter().any(|s| s.starts_with("proved: closed type, built in 4 file(s),")), "{steps:?}");
}

#[test]
fn a_fifth_file_that_writes_a_field_after_construction_opens_it() {
    let tweak = "import { load } from './a'\n\nexport function tweak() {\n  const reply = load()\n  reply.error = 'x'\n  return reply\n}\n";
    let with = |tweak: &str| {
        let mut files = replies();
        files.push(("src/e.ts", tweak.to_string()));
        files[1].1 =
            USES_REPLIES.replace("const replies", "import { tweak } from './e'\n\nconst replies").replace("retry()]", "retry(), tweak()]");
        messages(&borrowed(&files))
    };
    // With `error` open, `ok` and `data` reach 3 of their 4 combinations: one short of a finding.
    assert!(with(tweak).is_empty());
    assert_eq!(with(&tweak.replace("  reply.error = 'x'\n", "")).len(), 1);
}

#[test]
fn a_fifth_file_that_casts_to_the_type_leaves_it_open() {
    let mut files = replies();
    files.push((
        "src/e.ts",
        "import type { Reply } from './types'\n\nexport const both = { ok: true, error: 'both' } as Reply\n".to_string(),
    ));
    files[1].1 = USES_REPLIES.replace("const replies", "import { both } from './e'\n\nconst replies").replace("retry()]", "retry(), both]");
    assert!(messages(&borrowed(&files)).is_empty());
}

const STORE: &str = "let loading = false
let error: string | null = null
let data: string | null = null

export function start() {
  loading = true
  error = null
  data = null
}

export function fail(reason: string) {
  loading = false
  error = reason
  data = null
}

export function done(value: string) {
  loading = false
  error = null
  data = value
}

export const view = () => ({ loading, error, data })
";

#[test]
fn module_state_set_from_many_files_is_still_one_machine() {
    let caller = |name: &'static str, body: &str| {
        (name, format!("import {{ start, fail, done }} from './store'\n\nexport function {}() {{\n{body}\n}}\n", &name[4..5]))
    };
    let mut files = vec![
        ("package.json", APP.to_string()),
        ("src/main.ts", "import { a } from './a'\nimport { b } from './b'\nimport { c } from './c'\nimport { d } from './d'\nimport { view } from './store'\n\nexport const ran = [a(), b(), c(), d(), view()]\n".to_string()),
        ("src/store.ts", STORE.to_string()),
    ];
    let callers = [
        caller("src/a.ts", "  start()\n  done('a')"),
        caller("src/b.ts", "  start()\n  fail('b')"),
        caller("src/c.ts", "  start()\n  return fetch('c').then(() => done('c')).catch(fail)"),
        caller("src/d.ts", "  fail('d')\n  done('d')\n  start()"),
    ];
    files.extend(callers);
    let report = report(&borrowed(&files));
    let messages: Vec<&str> = report["findings"].as_array().unwrap().iter().map(|f| f["message"].as_str().unwrap()).collect();
    assert_eq!(
        messages,
        [
            "module `store`: `loading`, `error` and `data` reach 4 of their 8 combinations; never `error` is set while `data` is set; `loading` while `data` is set; `loading` while `error` is set"
        ]
    );
    let unions: Vec<&Value> = report["moves"].as_array().unwrap().iter().filter(|m| m["kind"] == "synthesize-union").collect();
    assert_eq!(
        unions[0]["text"],
        "type StoreState =\n  | { loading: boolean }\n  | { loading: false; data: string }\n  | { loading: false; error: string }"
    );
}
