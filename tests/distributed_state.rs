mod support;

use serde_json::Value;
use std::collections::BTreeSet;
use std::path::Path;
use support::{json, write};
use tempfile::{TempDir, tempdir};

fn app() -> TempDir {
    let dir = tempdir().unwrap();
    write(dir.path(), "package.json", r#"{"name":"app","private":true,"type":"module","main":"main.ts"}"#);
    dir
}

fn report(dir: &Path) -> Value {
    let (exit, result) = json(dir, &["--only", "impossible-states", "--fail-on", "none"]);
    assert_eq!(exit, 0, "{result}");
    result
}

fn finding<'a>(result: &'a Value, owner: &str) -> &'a Value {
    result["findings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["message"].as_str().unwrap().contains(owner))
        .unwrap_or_else(|| panic!("missing {owner} in {}", result["findings"]))
}

fn files(finding: &Value) -> BTreeSet<&str> {
    finding["witness"].as_array().unwrap().iter().map(|w| w["path"].as_str().unwrap()).collect()
}

fn rewrite(result: &Value) -> &str {
    result["moves"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|m| m["edits"].as_array().unwrap())
        .find(|e| e["kind"] == "rewrite")
        .unwrap_or_else(|| panic!("no type rewrite in {result}"))["text"]
        .as_str()
        .unwrap()
}

fn readers(dir: &Path, count: usize) -> String {
    let mut main = String::new();
    write(dir, "state.ts", "export interface Task { done?: string; failed?: string; queued?: string }");
    for key in ["done", "failed", "queued"] {
        write(dir, &format!("{key}.ts"), &format!("import type {{ Task }} from './state'; export const {key}: Task = {{ {key}: 'x' }};"));
        main.push_str(&format!("import {{ {key} }} from './{key}';\nvoid {key};\n"));
    }
    for i in 0..count {
        write(
            dir,
            &format!("read{i}.ts"),
            &format!("import type {{Task}} from './state'; export function read{i}(x: Readonly<Task>) {{return x.done}}"),
        );
        main.push_str(&format!("import {{read{i}}} from './read{i}'; read{i}(done);\n"));
    }
    main
}

#[test]
fn twenty_four_readers_preserve_the_three_constructors_and_only_a_real_writer_changes_the_proof() {
    let dir = app();
    let root = dir.path();
    let main = readers(root, 24);
    write(root, "main.ts", &main);
    let r = report(root);
    let task = finding(&r, "type `Task`");
    assert!(task["message"].as_str().unwrap().contains("3 of their 8"), "{task}");
    assert_eq!(files(task).len(), 29);
    let union = rewrite(&r);
    assert_eq!(union.matches("?: never").count(), 6);
    assert!(union.contains("done: string; failed?: never; queued?: never"));
    write(root, "main.ts", &format!("{main}const other = {{done: 'a'}}; other.done='b'"));
    assert_eq!(rewrite(&report(root)), union);
    write(root, "extra.ts", "import type {Task} from './state'; export const extra: Task = { done:'yes', failed:'no' };");
    write(root, "main.ts", &format!("{main}import {{extra}} from './extra'; void extra;"));
    let four = report(root);
    assert!(finding(&four, "Task")["message"].as_str().unwrap().contains("4 of their 8"));
    assert_ne!(rewrite(&four), union);
    write(root, "main.ts", &format!("{main}const alias = queued; alias.done = 'x';"));
    assert!(report(root)["moves"].as_array().unwrap().is_empty());
}

#[test]
fn a_generation_of_consumers_follows_a_generic_provider_through_a_class_and_a_js_callback() {
    let dir = app();
    let root = dir.path();
    let mut main = readers(root, 40);
    write(
        root,
        "provider.ts",
        "import type { Task as Job } from './state'; export class Provider { current: Job; constructor(value: Job) { this.current = value } }",
    );
    write(root, "barrel.ts", "export {Provider as Source} from './provider';");
    write(root, "visit.js", "export const visit = (x, callback) => callback(x);");
    main.push_str("import { Source } from './barrel'; import { visit } from './visit.js'; const source = new Source(done); visit(source.current, x => x.done);");
    write(root, "main.ts", &main);
    let r = report(root);
    let task = finding(&r, "Task");
    assert_eq!(rewrite(&r).matches("?: never").count(), 6);
    let at = files(task);
    assert!(at.contains("provider.ts") && at.contains("visit.js"), "{at:?}");
    write(root, "main.ts", &main.replace("x => x.done", "x => {x.done='changed'}"));
    assert!(report(root)["moves"].as_array().unwrap().is_empty());
}

#[test]
fn even_parity_has_four_triples_without_a_single_missing_pair() {
    let dir = app();
    write(
        dir.path(),
        "main.ts",
        "interface Bits { a: boolean; b: boolean; c: boolean }
        const zero: Bits = {a:false,b:false,c:false};
        const ab: Bits = {a:true,b:true,c:false};
        const ac: Bits = {a:true,b:false,c:true};
        const bc: Bits = {a:false,b:true,c:true}; console.log(zero,ab,ac,bc);",
    );
    let r = report(dir.path());
    let f = finding(&r, "Bits");
    assert!(f["message"].as_str().unwrap().contains("4 of their 8"));
    assert_eq!(rewrite(&r).matches("  | ").count(), 4);
}

#[test]
fn two_constructors_with_twenty_four_correlated_flags() {
    let dir = app();
    let row = |ty: &str| (0..24).map(|i| format!("b{i}: {ty}")).collect::<Vec<_>>().join(", ");
    write(
        dir.path(),
        "main.ts",
        &format!(
            "type Flags = {{ {} }}; const off: Flags = {{ {} }}; const on: Flags = {{ {} }}; console.log(off,on);",
            row("boolean"),
            row("false"),
            row("true")
        ),
    );
    let r = report(dir.path());
    assert!(finding(&r, "Flags")["message"].as_str().unwrap().contains("2 of their 16777216"));
    assert_eq!(rewrite(&r).matches("  | ").count(), 2);
}

#[test]
fn the_board_keeps_the_exact_count_above_machine_word_and_browser_precision() {
    let dir = app();
    let row = |ty: &str| (0..65).rev().map(|i| format!("b{i}: {ty}")).collect::<Vec<_>>().join(", ");
    write(
        dir.path(),
        "main.ts",
        &format!(
            "type Flags = {{ {} }}; const on: Flags = {{ {} }}; const off: Flags = {{ {} }}; console.log(off,on);",
            row("boolean"),
            row("true"),
            row("false")
        ),
    );
    let r = report(dir.path());
    assert!(finding(&r, "Flags")["message"].as_str().unwrap().contains("2 of their 36893488147419103232"));
    assert_eq!(rewrite(&r).matches("  | ").count(), 2);
    let mv = &r["moves"][0];
    assert_eq!(mv["proof"]["raw"], "36893488147419103232");
    assert_eq!(mv["proof"]["reachable"], 2);
    assert_eq!(mv["payoff"]["states_cut"], "36893488147419103230");
    assert_eq!(r["plan"]["endstate"]["states_cut"], "36893488147419103230");
    assert!(r["plan"]["endstate"]["patchId"].is_string());
}

#[test]
fn twelve_variants_factor_shared_payload_and_forbid_all_siblings() {
    let dir = app();
    let fields: String = (0..12).map(|i| format!("k{i}?: number; ")).collect();
    let values: String = (0..12).map(|i| format!("const v{i}: Choice = {{ id:'ok', k{i}:1 }};\n")).collect();
    write(dir.path(), "main.ts", &format!("interface Choice {{ id: string; {fields} }}\n{values}"));
    let r = report(dir.path());
    assert!(finding(&r, "Choice")["message"].as_str().unwrap().contains("12 of their 4096"));
    let ty = rewrite(&r);
    assert_eq!(ty.matches("id: string").count(), 1);
    assert_eq!(ty.matches("?: never").count(), 132);
}

#[test]
fn a_field_opened_through_a_cast_leaves_the_other_three_closed() {
    let dir = app();
    write(dir.path(), "state.ts", "export interface Status { a?:string; b?:string; c?:string; note?:string }");
    write(
        dir.path(),
        "writer.ts",
        "import type {Status} from './state'; export function update(s:Readonly<Status>) { (s as any).note='changed' }",
    );
    write(
        dir.path(),
        "main.ts",
        "import type {Status} from './state'; import {update} from './writer'; const x:Status={a:'a'};const y:Status={b:'b'};const z:Status={c:'c'};update(x);",
    );
    let r = report(dir.path());
    let f = finding(&r, "Status");
    assert!(f["message"].as_str().unwrap().contains("3 of their 8"));
    assert!(f["witness"].as_array().unwrap().iter().any(|w| w["path"] == "writer.ts" && w["note"] == "writes note"));
    assert!(rewrite(&r).contains("note?:string"));
}

#[test]
fn registry_keys_are_distinct_and_phase_order_changes_the_guard() {
    let dir = app();
    let root = dir.path();
    write(
        root,
        "global.ts",
        "export function singleton<T>(key:string,defaults:T){ const cells=globalThis.app.cells; return cells[key] ??= defaults; }",
    );
    write(
        root,
        "state.ts",
        r#"import {singleton} from './global';
        const s=singleton("runtime",{}); const unrelated=singleton("other",{});
        export function configure(){s.config=1}
        export function start(){if(!s.config) throw Error(); s.server=true}
        export function prepare(){s.prerender=true}
        export function read(){return s.server}
        export function noise(){unrelated.config=1}"#,
    );
    write(root, "api.ts", "export {configure,start,prepare,read} from './state';");
    write(root, "pre.ts", "import {prepare,read} from './api'; export function pre(){prepare();read()}");
    let main = "import {configure,start,read} from './api'; import {pre} from './pre'; pre(); configure(); start(); read();";
    write(root, "main.ts", main);
    let r = report(root);
    let f = finding(&r, "runtime");
    assert!(f["message"].as_str().unwrap().contains("config` set before `start"), "{f}");
    assert!(files(f).len() >= 4);
    for (replacement, expected) in [("start(); configure();", "set too late"), ("start();", "no observed setter call")] {
        write(root, "main.ts", &main.replace("configure(); start();", replacement));
        let changed = report(root);
        assert!(finding(&changed, "runtime")["message"].as_str().unwrap().contains(expected), "{changed}");
    }
}

#[test]
fn same_key_replacement_generation_and_revision_have_separate_guards() {
    let dir = app();
    let root = dir.path();
    let rpc = "const reading=new Map();const modules=new Map();let changes=0;
        export function know(key){ modules.set(key,true) }
        function allowed(key){return modules.get(key)}
        export function clock(){return changes}
        export function ask(key) {
          if (!allowed(key)) { reading.clear(); changes++; return }
          const sending = send(key).finally(()=>{if(reading.get(key)===sending) reading.delete(key)});
          reading.set(key,sending); return sending
        }";
    let view = "import {clock,ask} from './rpc';
        export function load(line,key) {
            const n=++line.asked; const changes=clock();
            const settled=ask(key).then(()=>{ if(n<=line.given) return; line.given=n; line.answered={changes}; });
            const out={settled:settled.finally(()=>{ if(line.out===out) delete line.out })};
            line.out=out;
        }
        export function fresh(line){return line.answered.changes===clock()}";
    write(root, "main.ts", "import {know} from './rpc'; import {load} from './view'; know('a'); load({},'a');");
    write(root, "rpc.ts", rpc);
    write(root, "view.ts", view);
    let r = report(root);
    let f = finding(&r, "reading");
    assert_eq!(files(f).len(), 3);
    let text = f["message"].as_str().unwrap();
    for guarantee in ["cannot delete", "cannot overwrite", "only the current request", "checks the current revision"] {
        assert!(text.contains(guarantee), "{text}");
    }
    for (file, src, before, after, violation) in [
        ("rpc.ts", rpc, "reading.get(key)===sending", "true", "can delete"),
        ("view.ts", view, "line.out===out", "true", "can clear"),
        ("view.ts", view, "n<=line.given", "false", "can overwrite"),
        ("view.ts", view, "line.answered.changes===clock()", "true", "can be reused"),
    ] {
        write(root, file, &src.replace(before, after));
        let r = report(root);
        let message = finding(&r, "reading")["message"].as_str().unwrap();
        assert!(message.contains(violation) && message.contains("different key keeps"), "{message}");
        write(root, file, src);
    }
}

#[test]
fn a_closed_module_gets_complete_assignments_and_preserves_every_original_read() {
    let dir = app();
    let source = "let loading=false;
let data:string|null=null;
let error:string|null=null;
export function begin(){loading=true; data=null; error=null;}
export function done(x:string){loading=false; data=x; error=null;}
export function fail(x:string){loading=false; data=null; error=x;}
export function view(){return {loading,data,error};}";
    write(dir.path(), "main.ts", source);
    let r = report(dir.path());
    let mut edits: Vec<_> = r["moves"][0]["edits"].as_array().unwrap().iter().filter(|e| e["kind"] == "rewrite").collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e["span"]["start"].as_u64().unwrap()));
    assert_eq!(edits.len(), 1, "{r}");
    let mut patched = source.to_owned();
    for edit in edits {
        let span = &edit["span"];
        patched.replace_range(
            span["start"].as_u64().unwrap() as usize..span["end"].as_u64().unwrap() as usize,
            edit["text"].as_str().unwrap(),
        );
    }
    assert!(patched.contains("loading: false, data: x") && patched.contains("error: (MainStateValue.error ?? null)"), "{patched}");
    write(dir.path(), "main.ts", &patched);
    assert!(report(dir.path())["findings"].as_array().unwrap().is_empty());
}

#[test]
fn tuple_factories_resolve_generic_aliases_and_spreads_without_swallowing_siblings() {
    let dir = app();
    write(dir.path(), "state.ts", "export type Result<T> = { readonly kind: 'yes' | 'no'; value?: T; message?: string }");
    write(
        dir.path(),
        "source.ts",
        "import type {Result as Row} from './state';
        type Answer=Row<number>;
        const tag={kind:'yes'} as const;
        export function pair(): readonly [Answer, {value:string}] {return [{...tag,value:42},{value:'not an Answer'}]}
        export function rejected(x:Answer={kind:'no',message:'no'}) {return x}",
    );
    write(
        dir.path(),
        "main.ts",
        "import {pair,rejected} from './source'; import type {Result} from './state';
        const [answer,unrelated]=pair(); unrelated.value='ok';
        const other={kind:'no',message:'error'} satisfies Result<number>; console.log(answer,other,rejected());",
    );
    let r = report(dir.path());
    let f = finding(&r, "Result");
    assert!(f["message"].as_str().unwrap().contains("2 of their 8"), "{f}");
    let patch = rewrite(&r);
    assert!(patch.contains("Result<T>") && patch.contains("readonly kind: 'yes'") && patch.contains("message?: never"), "{patch}");
}

#[test]
fn a_reader_can_be_a_library_callback_and_a_writer_through_it_cannot_hide() {
    let dir = app();
    let main = readers(dir.path(), 2);
    let code = format!("{main}[queued,done].forEach(value=>{{void value.done}})");
    write(dir.path(), "main.ts", &code);
    assert!(rewrite(&report(dir.path())).contains("failed?: never"));
    write(dir.path(), "main.ts", &code.replace("void value.done", "value.done='changed'"));
    assert!(report(dir.path())["moves"].as_array().unwrap().is_empty());
}

#[test]
fn separate_paths_can_share_a_product_and_keep_the_final_correlated_update() {
    for bits in [8, 10, 32] {
        let dir = app();
        let declarations: String = (0..bits).map(|i| format!("let f{i}=false;\n")).collect();
        let args = (0..bits).map(|i| format!("b{i}:boolean")).collect::<Vec<_>>().join(",");
        let conditions: String = (0..bits).map(|i| format!("if(b{i}) f{i}=true; else f{i}=false;\n")).collect();
        write(
            dir.path(),
            "main.ts",
            &format!(
                "{declarations}let first=false; let last=false;
            export function change({args}) {{ {conditions} first=true; last=true; }}
            export function clear() {{first=false; last=false;}}"
            ),
        );
        let r = report(dir.path());
        let f = finding(&r, "module");
        assert!(f["message"].as_str().unwrap().contains("`first` and `last` reach 2 of their 4"), "{f}");
    }
}

#[test]
fn a_registry_is_keyed_by_the_value_and_tracks_a_drain_in_a_nested_success_callback() {
    let dir = app();
    write(dir.path(), "globals.ts", "export function singleton(k){return globalThis.cells[k] ??= {}}");
    let implementation = "import {singleton} from './globals'; const key='one'; const obj=singleton(key);
        export async function start(resolve) {obj.pending??=[]; obj.pending.push(resolve);
          await work(); return ok();
          function ok(){obj.pending.forEach(fn=>fn());obj.pending=[]}
        }";
    write(dir.path(), "state.ts", implementation);
    write(dir.path(), "main.ts", "import {start} from './state'; start(()=>{})");
    let before = report(dir.path());
    assert!(finding(&before, "one")["message"].as_str().unwrap().contains("has a drain in `ok`"));
    write(dir.path(), "state.ts", &implementation.replace("return ok()", "return 0"));
    let after = report(dir.path());
    assert!(finding(&after, "one")["message"].as_str().unwrap().contains("no reachable callback drain"));
}

#[test]
fn a_pending_request_returned_before_replacement_does_not_race_itself() {
    let dir = app();
    write(dir.path(), "main.ts", "import {work} from './work'; work('a'); work('a')");
    write(
        dir.path(),
        "work.ts",
        "const pending=new Map();
        export function work(key) {
            const active=pending.get(key); if(active) return active.then(()=>work(key));
            const token=start(key).finally(()=>pending.delete(key)); pending.set(key,token); return token;
        }",
    );
    let r = report(dir.path());
    assert!(r["findings"].as_array().unwrap().is_empty(), "{r}");
}

#[test]
fn guarded_lexical_transitions_follow_the_same_live_bindings_across_importers() {
    let dir = app();
    let source = "let ready=false;let started=false;let finished=false;
        export function prepare(){ready=true}
        export function start(){if(ready) started=true}
        export function finish(){if(!started)return; finished=true}
        export function view(){return {ready,started,finished}}";
    write(dir.path(), "store.ts", source);
    write(dir.path(), "a.ts", "import {prepare,finish} from './store'; export const work=()=>{prepare();finish()}");
    write(dir.path(), "main.ts", "import {work} from './a'; import {start,view} from './store';work();start();work();view();");
    let r = report(dir.path());
    let f = finding(&r, "module `store`");
    assert!(f["message"].as_str().unwrap().contains("4 of their 8"), "{f}");
    assert!(files(f).contains("a.ts") && files(f).contains("main.ts"));
    write(dir.path(), "store.ts", &source.replace("if(ready) ", "").replace("if(!started)return; ", ""));
    assert!(report(dir.path())["findings"].as_array().unwrap().is_empty());
}

#[test]
fn forwarding_the_same_shape_twice_does_not_merge_the_two_receivers() {
    let dir = app();
    let main = readers(dir.path(), 1);
    let code = format!(
        "{main}function identity<T>(arg:T){{const value=arg;return value}}
        const real=identity(queued); const other=identity({{done:'before'}}); other.done='after';"
    );
    write(dir.path(), "main.ts", &code);
    assert_eq!(rewrite(&report(dir.path())).matches("?: never").count(), 6);
    write(dir.path(), "main.ts", &code.replace("other.done=", "real.done="));
    assert!(report(dir.path())["moves"].as_array().unwrap().is_empty());
}

#[test]
fn nested_common_payloads_and_generic_bounds_keep_their_own_braces() {
    let dir = app();
    write(
        dir.path(),
        "main.ts",
        "interface Task<T extends { id: string }> { meta: {token:string}; done?: T; queued?: T; failed?: T }
        const a:Task<{id:string}> = {meta:{token:'x'},done:{id:'a'}};
        const b:Task<{id:string}> = {meta:{token:'y'},queued:{id:'b'}};
        const c:Task<{id:string}> = {meta:{token:'z'},failed:{id:'c'}};",
    );
    let r = report(dir.path());
    let patch = rewrite(&r);
    assert!(patch.contains("type Task<T extends { id: string }> ="), "{patch}");
    assert_eq!(patch.matches("meta: {token:string}").count(), 1);
    assert_eq!(patch.matches("?: never").count(), 6);
}

#[test]
fn a_missing_import_in_a_payload_withholds_the_rewrite_until_it_resolves() {
    let dir = app();
    let root = dir.path();
    let main = readers(root, 1);
    write(root, "main.ts", &main);
    write(root, "state.ts", "import type {Text} from './payload'; export interface Task { done?: Text; failed?: Text; queued?: Text }");
    write(root, "payload.ts", "export type {Text} from './types'");
    let unresolved = report(root);
    assert!(finding(&unresolved, "Task")["message"].as_str().unwrap().contains("3 of their 8"));
    assert!(unresolved["moves"].as_array().unwrap().is_empty(), "{unresolved}");
    write(root, "types.ts", "export type Text = string");
    assert_eq!(rewrite(&report(root)).matches("?: never").count(), 6);
}

#[test]
fn reducer_initializers_and_aliased_setters_contribute_their_own_states() {
    let dir = app();
    let root = dir.path();
    write(
        root,
        "model.ts",
        "export interface Task { done?: string; failed?: string; queued?: string }
        export function reduce(task: Task, success: boolean): Task { return success ? {done:'yes'} : {failed:'no'} }",
    );
    let run = |source: &str| {
        write(root, "main.ts", &format!("import {{reduce,type Task}} from './model'; {source}"));
        report(root)
    };
    let array = run("const task=[false,true].reduce(reduce, {queued:'ready'}); void task");
    assert_eq!(rewrite(&array).matches("?: never").count(), 6);
    for code in [
        "import {useReducer as reduceWithState} from 'react'; const [task, dispatch] = reduceWithState(reduce,{queued:'ready'}); dispatch(true); void task",
        "import * as R from 'react'; const [task] = R.useReducer(reduce,'initial',value=>({queued:value})); void task",
    ] {
        let r = run(code);
        assert!(finding(&r, "Task")["message"].as_str().unwrap().contains("3 of their 8"), "{r}");
    }
    let r = run(
        "import {useState as pair} from 'react'; const [task, set] = pair<Task>({queued:'ready'}); const publish=set; publish(old=>({done:'ok',failed:'warn'})); void task",
    );
    let task = finding(&r, "Task");
    assert!(task["message"].as_str().unwrap().contains("4 of their 8"), "{task}");
    assert!(task["witness"].as_array().unwrap().iter().any(|w| w["note"] == "calls update"));
}

#[test]
fn contexts_join_their_providers_and_consumers_by_identity() {
    let dir = app();
    let root = dir.path();
    write(
        root,
        "context.ts",
        "import {createContext} from 'react';
        export interface Task {done?:string;failed?:string;queued?:string}
        export const tasks = createContext<Task>({queued:'wait'}); export const other = createContext({done:'already'});",
    );
    write(root, "setup.tsx", "import {tasks as A,other as B} from './context';
        export const element=<A.Provider value={{done:'ok'}}><A.Provider value={{failed:'no'}}><B.Provider value={{done:'x',failed:'y'}}/></A.Provider></A.Provider>");
    let main = "import {tasks,other} from './context'; import {element} from './setup'; import {useContext} from 'react';
        const value=useContext(tasks); const noise=useContext(other); void element; void value.done; noise.done='x'";
    write(root, "main.ts", main);
    let r = report(root);
    let f = finding(&r, "Task");
    assert!(f["message"].as_str().unwrap().contains("3 of their 8"), "{f}");
    assert_eq!(files(f).len(), 3);
    write(root, "main.ts", &main.replace("noise.done=", "value.done="));
    assert!(report(root)["findings"].as_array().unwrap().is_empty());
}
