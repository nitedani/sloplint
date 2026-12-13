//! Control pairs exercise the shipped checker and the flow report together.

mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::TempDir;

fn findings(rule: &str, files: &[(&str, &str)]) -> Vec<Value> {
    let dir = TempDir::new().unwrap();
    for &(path, source) in files {
        write(dir.path(), path, source);
    }
    let (exit, report) = json(dir.path(), &["--only", rule, "--fail-on", "none", "."]);
    assert_eq!(exit, 0);
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).cloned().collect()
}

fn pairs(rule: &str, samples: &[(&str, &str, &str, &str)]) {
    let mut files = vec![];
    for &(name, source, before, after) in samples {
        assert_eq!(source.matches(before).count(), 1, "{name}");
        files.push((format!("{name}-good.ts"), source.to_string()));
        files.push((format!("{name}-bad.ts"), source.replace(before, after)));
    }
    let input: Vec<_> = files.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    let hits = findings(rule, &input);
    for (path, _) in files {
        let got: Vec<_> = hits.iter().filter(|f| f["path"] == path).collect();
        assert_eq!(!got.is_empty(), path.ends_with("-bad.ts"), "{rule} {path}: {got:#?}");
    }
}

// C6b retained examples and counts only. The first five reduce AccountsCard:197,512,
// resolveVikeConfigInternal:336,337 and assertNoInfiniteHttpRedirect:38. The rest are reconstructions.
#[test]
fn nine_prototype_controls() {
    pairs(
        "prototype-chain-lookup",
        &[
            (
                "window",
                "const WINDOWS: Record<string,{said:string}> = {}; export function f(window:{window:string}, input:string) {return WINDOWS[window.window]?.said}",
                "window.window",
                "input",
            ),
            (
                "words",
                "const WINDOWS: Record<string,{label:string}> = {}; export function f(window:{window:string}, input:string) {const words = WINDOWS[window.window]; return words?.label}",
                "window.window",
                "input",
            ),
            (
                "old",
                "function values():Record<string,{value:number}>{return {}} export function f(input:string, config:{name:string}) {const old=values();return old[config.name]?.value}",
                "config.name",
                "input",
            ),
            (
                "new",
                "function values():Record<string,{value:number}>{return {}} export function f(input:string, k:'base'|'routes') {const next=values();return next[k]?.value}",
                "next[k]",
                "next[input]",
            ),
            (
                "redirect",
                "export function f(url:string){const graph:Record<string,Set<string>>={}; if(!url.startsWith('/')) return; graph[url] ??= new Set();return graph[url]}",
                "if(!url.startsWith('/')) return;",
                "",
            ),
            (
                "namespace",
                "export function f(key:string){const graph:Record<string,string>={};return graph[`path:${key}`] ?? ''}",
                "`path:${key}`",
                "key",
            ),
            (
                "bare",
                "export function f(key:string){const values:Record<string,string>=Object.create(null); return values[key] ?? ''}",
                "Object.create(null)",
                "{}",
            ),
            (
                "own",
                "export function f(key:string){const values:Record<string,string>={}; if(!Object.hasOwn(values,key))return; return values[key] ?? ''}",
                "if(!Object.hasOwn(values,key))return;",
                "",
            ),
            (
                "in",
                "export function f(key:string){const values:Record<string,string>={}; if(!(key in values))return; return values[key] ?? ''}",
                "if(!(key in values))return;",
                "",
            ),
        ],
    );
}

// limit-switches:56 and the six reads around PathEstimate:245–257, reduced separately.
#[test]
fn seven_index_controls() {
    let common = "type Mark={busy:boolean,at:number,end:number}; function time(){} export function f(marks:Mark[],n:number){let prior=marks.find(m=>m.end===n);";
    let examples = [
        ("busy", "return prior !== undefined && prior.busy", "prior !== undefined && ", ""),
        ("end", "return prior !== undefined && n>prior.end", "prior !== undefined && ", ""),
        ("at", "const spanned=prior!==undefined && prior.busy; return spanned ? n-prior.at : 0", "spanned ?", "true ?"),
        ("rate", "const spanned=prior!==undefined; time(); if(!spanned)return 0; return n-prior.end", "if(!spanned)return 0;", ""),
        (
            "train",
            "const spanned=prior!==undefined; const missing=!spanned; if(missing)return; return n-prior.end>10",
            "if(missing)return;",
            "",
        ),
        (
            "sample",
            "const spanned=prior!==undefined; time(); if(!spanned)return;return n-prior.end",
            "time();",
            "prior=marks.find(m=>m.end>n);",
        ),
    ];
    let sources: Vec<_> = examples.iter().map(|(_, body, _, _)| format!("{common}{body}}}")).collect();
    let mut cases: Vec<_> =
        examples.iter().zip(&sources).map(|(&(name, _, before, after), source)| (name, source.as_str(), before, after)).collect();
    cases.push(("prompt","type Ev={event:{prompt:string}};function isPrompt(x:Ev|undefined):x is Ev{return !!x} export function f(events:Ev[]){const next=events.slice(1).find(isPrompt);return isPrompt(next) && next.event.prompt}", "isPrompt(next) && ",""));
    pairs("unchecked-index-deref", &cases);
}

#[test]
fn nullable_argument() {
    pairs(
        "null-deref-on-feasible-path",
        &[("parameter", "export function f(value:string|null){if(value===null)return;return value.trim()}", "if(value===null)return;", "")],
    );
}

#[test]
fn member_and_index_reads() {
    pairs(
        "lossy-json-stringify",
        &[
            (
                "member",
                "interface Data {tags:string[]} export function f(data:Data) {return JSON.stringify(data.tags)}",
                "string[]",
                "Set<string>",
            ),
            (
                "index",
                "interface Data { [k:string]:string[] } export function f(data:Data,k:string){return JSON.stringify(data[k])}",
                "string[]",
                "Map<string,string>",
            ),
        ],
    );
}

#[test]
fn resolved_overload() {
    pairs(
        "lossy-json-stringify",
        &[(
            "overload",
            "function tags(s:'set'):Set<string>;function tags(s:'array'):string[]; function tags(s:string){return s==='set'?new Set<string>():[]} export function f(){return JSON.stringify(tags('array'))}",
            "tags('array')",
            "tags('set')",
        )],
    );
}

#[test]
fn awaited_fulfillment() {
    pairs(
        "lossy-json-stringify",
        &[("awaited", "export async function f(p:Promise<string[]>){return JSON.stringify(await p)}", "string[]", "Set<string>")],
    );
}

#[test]
fn optional_fields_getters_and_defaults() {
    pairs(
        "null-deref-on-feasible-path",
        &[
            ("field", "export function f(o:{user?:{id:number}}){return o.user?.id}", "user?.id", "user.id"),
            (
                "getter",
                "export class Request{get host(){if(Math.random())return 'ok'} get parts(){const host=this.host; if(!host)return [];return host.split('.')}}",
                "if(!host)return [];",
                "",
            ),
            (
                "legacy",
                "const req:any={};req.__defineGetter__('host',function(){if(Math.random())return 'ok'});req.__defineGetter__('parts',function(){const h=this.host; if(!h)return []; return h.split('.')});export {req}",
                "if(!h)return [];",
                "",
            ),
            (
                "selector",
                "export function f(select:()=>{pathname:string}|null){const {pathname}=select() || {};return pathname}",
                " || {}",
                "",
            ),
            ("default", "export function f(x:string|undefined='empty'){return x.trim()}", "undefined", "null"),
        ],
    );
}

#[test]
fn bounds_and_entries() {
    pairs(
        "unchecked-index-deref",
        &[
            ("tuple", "export function f(xs:[string,string?]){return xs[0].trim()}", "xs[0]", "xs[1]"),
            (
                "shorter",
                "export function f(xs:string[]){const a=xs.filter(Boolean);if(a.length>0){return a[0].trim()}}",
                "return a[0]",
                "a.pop();return a[0]",
            ),
            ("sparse", "export function f(){const a=['first','last'];return a[0].trim()}", "'first',", ","),
            (
                "map",
                "export function f(m:Map<string,string>,k:string){if(m.has(k))return m.get(k).trim()}",
                "string,string>",
                "string,string|undefined>",
            ),
        ],
    );
}

#[test]
fn dual_parser_preserves_the_validated_number() {
    let source = r#"export function parse(value:string){const ok = /^\d+$/.test(value) && !isNaN(parseFloat(value)) && isFinite(value as any); if (!ok) throw Error();return parseInt(value,10)}"#;
    let bad = source.replace(r#"/^\d+$/.test(value) && "#, "");
    let prefix = "export function px(s:string){return {count:parseInt(s,10),rest:s.slice(2)}}";
    let hits = findings("numeric-contract-violation", &[("valid.ts", source), ("bad.ts", &bad), ("prefix.ts", prefix)]);
    assert_eq!(hits.len(), 1, "{hits:#?}");
    assert_eq!(hits[0]["path"], "bad.ts");
    assert!(hits[0]["message"].as_str().unwrap().contains("1e2"));
}

#[test]
fn stable_properties_and_writes() {
    pairs(
        "unnecessary-condition",
        &[
            (
                "private",
                "export class C{#done=false;test(){if(this.#done)return;this.#done=Math.random()>0.5;if(this.#done)return 1}}",
                "this.#done=Math.random()>0.5;",
                "",
            ),
            (
                "computed",
                "export function f(x:{done:boolean},k:'done',mutate:()=>void){if(x[k])return;mutate();if(x[k])return 1}",
                "mutate();",
                "",
            ),
            (
                "awaited",
                "export async function f(x:{done:boolean}){if(x.done)return;await Promise.resolve();if(x.done)return 1}",
                "await Promise.resolve();",
                "",
            ),
        ],
    );
}

#[test]
fn only_an_actual_promise_can_float() {
    pairs(
        "floating-promise",
        &[(
            "union",
            "function save():Promise<void>|void{ return; } export function f(){save()}",
            "return;",
            "return Promise.reject(Error());",
        )],
    );
}

#[test]
fn thirty_third_guard_survives_twenty_aliases_and_wide_joins() {
    let mut source = "export function f(xs:string[],flag:boolean){".to_string();
    for i in 0..33 {
        source.push_str(&format!("const v{i}=xs.find(Boolean); const p{i}=v{i}!==undefined;"));
    }
    for i in 1..=20 {
        source.push_str(&format!("const a{i}={};", if i == 1 { "p32".to_string() } else { format!("a{}", i - 1) }));
    }
    for i in 0..250 {
        source.push_str(&format!("if(flag){{const n{i}=Math.random();if(n{i}<0)return;}}"));
    }
    for i in 0..32 {
        source.push_str(&format!("if(p{i})v{i}.trim();"));
    }
    source.push_str("if(!a20)return;return v32.trim()}");
    pairs("unchecked-index-deref", &[("wide", &source, "if(!a20)return;", "")]);
}

#[test]
fn referenced_projects_keep_their_own_null_and_index_options() {
    let source = "import type {Row} from '@row';export function f(xs:Row[]){return xs[0].name}";
    let files = [
        ("tsconfig.json", r#"{"files":[],"references":[{"path":"strict/tsconfig.app.json"},{"path":"loose/tsconfig.app.json"}]}"#),
        ("tsconfig.base.json", r#"{"compilerOptions":{"strict":true,"paths":{"@row":["./row.ts"]}}}"#),
        ("row.ts", "export type Row={name:string}"),
        (
            "strict/tsconfig.app.json",
            r#"{"extends":"../tsconfig.base.json","compilerOptions":{"noUncheckedIndexedAccess":true},"files":["a.ts"]}"#,
        ),
        (
            "loose/tsconfig.app.json",
            r#"{"extends":"../tsconfig.base.json","compilerOptions":{"noUncheckedIndexedAccess":false},"files":["a.ts"]}"#,
        ),
        ("strict/a.ts", source),
        ("loose/a.ts", source),
    ];
    let hits = findings("unchecked-index-deref", &files);
    assert_eq!(hits.len(), 1, "{hits:#?}");
    assert_eq!(hits[0]["path"], "strict/a.ts");
}

#[test]
fn exact_optional_property_distinguishes_missing_from_undefined() {
    let source = "export function f(o:{value?:string}){if ('value' in o) return o.value.trim()}";
    let files = [
        ("exact/tsconfig.json", r#"{"compilerOptions":{"strict":true,"exactOptionalPropertyTypes":true}}"#),
        ("loose/tsconfig.json", r#"{"compilerOptions":{"strict":true,"exactOptionalPropertyTypes":false}}"#),
        ("exact/f.ts", source),
        ("loose/f.ts", source),
    ];
    let hits = findings("null-deref-on-feasible-path", &files);
    assert_eq!(hits.len(), 1, "{hits:#?}");
    assert_eq!(hits[0]["path"], "loose/f.ts");
}

#[test]
fn short_circuit_does_not_hide_a_second_optional_field() {
    pairs(
        "null-deref-on-feasible-path",
        &[
            ("nested", "export function f(o?:{child:{name:string}}){return o?.child.name}", "child:", "child?:"),
            ("method", "export function f(o?:{get():string}){return o?.get().trim()}", "get():string", "get():string|null"),
            ("guard", "export function f(o?:{child:string}){if(o?.child)return o.child.trim()}", "if(o?.child)", ""),
            ("dynamic", "export function f(o:Record<string,()=>void>,k:string){o[k]()}", "()=>void", "(()=>void)|undefined"),
        ],
    );
}

#[test]
fn collection_versions_follow_aliases_and_deletes() {
    pairs(
        "unchecked-index-deref",
        &[
            ("resize", "export function f(){const a=['x'];const b=a;return a[0].trim()}", "return a", "b.length=0;return a"),
            ("pop", "export function f(){const a=['x'];const b=a;return a[0].trim()}", "return a", "b.pop();return a"),
            ("delete", "export function f(){const a=['x'];return a[0].trim()}", "return a", "delete a[0];return a"),
            (
                "stored",
                "export function f(m:Map<string,string|undefined>){m.set('x','ok');if(m.has('x'))return m.get('x').trim()}",
                "'ok'",
                "undefined",
            ),
            (
                "drop",
                "export function f(m:Map<string,string>,k:string){const alias=m;if(m.has(k)){return m.get(k).trim()}}",
                "return m",
                "alias.delete(k);return m",
            ),
            (
                "alias",
                "export function f(a:string[]){let x=a.find(Boolean);const ok=x!==undefined;if(!ok)return;return x.trim()}",
                "return x",
                "x=a.find(Boolean);return x",
            ),
            (
                "branch",
                "export function f(a:string[]){const x=a.find(Boolean);if(x===undefined)return;return x.trim()}",
                "x===undefined",
                "x===null",
            ),
        ],
    );
}

#[test]
fn coercion_uses_the_hook_selected_by_the_hint() {
    pairs(
        "numeric-contract-violation",
        &[
            (
                "number",
                "export function f(){const x={valueOf(){return '2'},toString(){return '3'}};return ' '.repeat(Number(x))}",
                "'2'",
                "'-2'",
            ),
            (
                "string",
                "export function f(){const x={valueOf(){return '2'},toString(){return '3'}};return ' '.repeat(parseInt(x as any,10))}",
                "'3'",
                "'-3'",
            ),
            ("false", "export function f(){return new Array(Number(false))}", "false", "undefined"),
            ("null", "export function f(){return new Array(Number(null))}", "null", "undefined"),
            ("empty", "export function f(){return new Array(Number(''))}", "''", "'4px'"),
        ],
    );
}

#[test]
fn assertions_protect_one_version_of_the_tested_location() {
    pairs(
        "null-deref-on-feasible-path",
        &[
            (
                "assignment",
                "import assert from 'node:assert'; export function f(o:{text?:string}){assert(o.text);return o.text.trim()}",
                "return o",
                "o.text=undefined;return o",
            ),
            (
                "unrelated",
                "import assert from 'node:assert'; export function f(x?:string){assert(x);return x.trim()}",
                "assert(x)",
                "assert(true,'x')",
            ),
            (
                "nested",
                "export class C {outcome?:{kind:string}; other=true; go(){return !!this.outcome && this.other && this.outcome.kind}}",
                "!!this.outcome && ",
                "",
            ),
        ],
    );
}

#[test]
fn conditional_promise_is_specialized_at_the_call() {
    pairs(
        "floating-promise",
        &[(
            "literal",
            "function save(asyncMode:boolean):Promise<void>|void{if(asyncMode)return Promise.reject(Error())} export function run(){save(false)}",
            "save(false)",
            "save(true)",
        )],
    );
}

#[test]
fn actual_omission_survives_a_cross_file_assertion() {
    let get = "export function get(x:{user?:{name:string}}){return x.user}";
    let read = "import {get} from './get';export function read(x:{user?:{name:string}}){return get(x)!.name}";
    let bad = "import {read} from './read';export function entry(){return read({})}";
    let check =
        |read: &str, entry: &str| findings("null-deref-on-feasible-path", &[("get.ts", get), ("read.ts", read), ("main.ts", entry)]);
    assert_eq!(check(read, bad).len(), 1);
    assert!(check(read, &bad.replace("read({})", "read({user:{name:'ok'}})")).is_empty());
    assert!(check(&read.replace("return get(x)!.name", "const user=get(x);if(user)return user.name"), bad).is_empty());
}

#[test]
fn an_async_return_belongs_to_the_fulfillment() {
    pairs(
        "null-deref-on-feasible-path",
        &[
            (
                "promise",
                "async function get(){if(Math.random())return null;return 'ok'} export async function read(){get().then(console.log);const s=await get(); if(!s)return;return s.trim()}",
                "if(!s)return;",
                "",
            ),
            (
                "null",
                "async function get(){return null} export async function read(){return get().then(console.log)}",
                "get().then",
                "(await get()).then",
            ),
        ],
    );
}

#[test]
fn reducer_initial_state_reaches_its_registered_selector() {
    let reducer = "const start={choice:null};export function reduce(state=start,{type,payload}={}){if(type==='choose'){return {...state,choice:payload}} return state}";
    let selector = "export const selected=s=>s.menu.choice;export const create=()=>s=>{const {label}=selected(s);return label}";
    let store = "import {createStore,combineReducers} from 'redux';import {reduce} from './reduce';import {selected} from './view';export function run(){const store=createStore(combineReducers({menu:reduce}));store.dispatch({type:'choose',payload:{label:'open'}});const state=store.getState();return selected(state)}";
    let check = |reduce: &str, view: &str, entry: &str| {
        findings("null-deref-on-feasible-path", &[("reduce.js", reduce), ("view.js", view), ("entry.js", entry)])
    };
    let hits = check(reducer, selector, store);
    assert_eq!(hits.len(), 1, "{hits:#?}");
    assert_eq!(hits[0]["trace"][0]["path"], "reduce.js");
    assert!(check(reducer, &selector.replace("selected(s);", "selected(s)||{};"), store).is_empty());
    assert!(check(&reducer.replace("choice:null", "choice:{label:''}"), selector, store).is_empty());
    assert!(check(reducer, selector, &store.replace("menu:reduce", "other:reduce")).is_empty());
    assert!(
        check(
            reducer,
            &selector.replace("const {label}=selected(s);", "const value=selected(s);if(!value)return;const {label}=value;"),
            store
        )
        .is_empty()
    );
}

#[test]
fn property_descriptors_distinguish_empty_text_from_absence() {
    pairs(
        "null-deref-on-feasible-path",
        &[(
            "descriptor",
            "const req:any={};Object.defineProperty(req,'parts',{get:function(){const h=this.host;return h.split('.')}});Object.defineProperty(req,'host',{get:function(){if(Math.random())return 'ok';return ''}});export {req}",
            "return ''",
            "return",
        )],
    );
}

#[test]
fn a_numeric_only_check_rejects_the_exponent_lexeme() {
    let raw = "export function read(x:string){if(!isNaN(parseFloat(x)) && Number.isFinite(x))return parseInt(x,10)}";
    pairs("numeric-contract-violation", &[("raw", raw, "Number.isFinite", "isFinite")]);
}

#[test]
fn every_implementation_must_handle_the_returned_promise() {
    pairs(
        "floating-promise",
        &[
            (
                "observed",
                "type Api={send():Promise<void>};type End=Api & {port:number};class A implements End {port=1;send(){const r=Promise.reject(Error());r.catch(()=>{});return r}} class B implements End {port=2;send(){const p=Promise.reject(Error());p.catch(()=>{});return p}} function go(api:Api){api.send()} export function run(){go(new A());go(new B())}",
                "p.catch(()=>{});",
                "",
            ),
            (
                "sometimes",
                "function send(ok:boolean){const p=Promise.reject(Error());p.catch(()=>{});return p} export function run(flag:boolean){send(flag)}",
                "p.catch",
                "if(ok)p.catch",
            ),
            (
                "handled",
                "function send(){let p=Promise.reject(Error());p.catch(()=>{});return p} export function run(){send()}",
                "return p",
                "p=Promise.reject(Error());return p",
            ),
        ],
    );
}

#[test]
fn regex_failure_is_null() {
    pairs(
        "unchecked-index-deref",
        &[("exec", "export function read(text:string){const m=/a/.exec(text);if(m===null)return;return m[0]}", "if(m===null)return;", "")],
    );
}

#[test]
fn the_live_optional_chain_receiver_keeps_its_identity() {
    pairs(
        "null-deref-on-feasible-path",
        &[
            (
                "read",
                "export function read(x:{opt?:{text:string}}){const a=x.opt;if(a?.text){const {text}=a;return text}}",
                "if(a?.text)",
                "",
            ),
            (
                "assert",
                "function assert(ok:unknown):asserts ok {if(!ok)throw Error()} export function read(x?:{ok:boolean,name:string}){assert(x?.ok);return x.name}",
                "assert(x?.ok);",
                "",
            ),
            (
                "replace",
                "export function read(x?:{ok:boolean,name:string}){const yes=x?.ok;if(yes){return x.name}}",
                "return x",
                "x=undefined;return x",
            ),
        ],
    );
}

#[test]
fn synchronous_receipts_and_observed_asynchronous_receipts() {
    let source = r#"type Receipt = {key:string} & {seq?:number}
        function receiptOf(key:string,result:number|Promise<number>):Receipt|Promise<Receipt>{
            const toAck=(n:number):Receipt=>({key,seq:n})
            if(typeof result==="number")return toAck(result)
            const receipt=result.then(toAck)
            receipt.catch(()=>{})
            return receipt
        }
        const api = {publish<U = unknown>(key:string,data:U):Receipt|Promise<Receipt>{return receiptOf(key,Promise.resolve(2))}}
        export function go(){api.publish('name',42)}"#;
    pairs("floating-promise", &[("receipt", source, "receipt.catch(()=>{})", "")]);
}

#[test]
fn an_external_receiver_may_supply_a_rejecting_implementation() {
    let source = "type Api={close():Promise<void>|void};class Local implements Api{close(){}} export function go(api:Api){api.close()}";
    assert_eq!(findings("floating-promise", &[("entry.ts", source)]).len(), 1);
}

#[test]
fn casts_do_not_validate_json() {
    pairs(
        "unnecessary-condition",
        &[
            (
                "init",
                "export function read(s:string){const x=JSON.parse(s) as Record<string,unknown>;if(x===null)return;return x.name}",
                "JSON.parse(s)",
                "Object.create(null) as object",
            ),
            (
                "write",
                "export function read(s:string){let x:Record<string,unknown>;try{x=JSON.parse(s) as Record<string,unknown>}catch{return}if(typeof x!=='object'||x===null)return;return x.name}",
                "JSON.parse(s)",
                "{name:s}",
            ),
        ],
    );
}

#[test]
fn a_text_only_tree_walker_yields_text_nodes() {
    pairs(
        "null-deref-on-feasible-path",
        &[(
            "tree",
            "export function read(){const walker=document.createTreeWalker(document.body,NodeFilter.SHOW_TEXT);for(let n=walker.nextNode();n;n=walker.nextNode())if(n.nodeValue.trim())return n}",
            "SHOW_TEXT",
            "SHOW_ALL",
        )],
    );
}
