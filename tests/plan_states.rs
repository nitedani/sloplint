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
            "type `Sending`: `sent`, `start` and `unsent` reach 4 of their 8 combinations; never `start` is set while `unsent` is set; `sent` is set while `unsent` is set; `sent` is set while `start` is set"
        ]
    );
}

#[test]
fn an_object_type_code_elsewhere_builds_is_open() {
    let main = "import { send, type Sending } from './sending'\n\nconst both: Sending = { sent: 'a', unsent: 'b' }\n\
        const sending = Math.random() > 0.5 ? await send(['a'], 'hi') : both\nexport const said = sending.sent ?? sending.unsent ?? sending.start?.title\n";
    let sending = SENDING.replace("interface Sending", "export interface Sending");
    assert!(messages(&[("package.json", APP), ("src/main.ts", main), ("src/sending.ts", &sending)]).is_empty());
    // A library hands what its entry returns to its users, who may build any combination.
    let library = APP.replace(r#""private": true"#, r#""version": "1.0.0""#);
    let entry = MAIN.replace("\n\nconst", "\n\nexport { send }\nconst");
    assert!(messages(&[("package.json", &library), ("src/main.ts", &entry), ("src/sending.ts", SENDING)]).is_empty());
    assert_eq!(messages(&[("package.json", &library), ("src/main.ts", MAIN), ("src/sending.ts", SENDING)]).len(), 1);
}
