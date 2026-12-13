//! A void signature can hide a result. Vary what it returns and where that result goes.
mod support;
use serde_json::Value;
use support::{json, write};
use tempfile::TempDir;

fn check(files: &[(&str, &str)], typed: &[u64], dropped: &[u64]) -> Value {
    let dir = TempDir::new().unwrap();
    for &(path, text) in files {
        write(dir.path(), path, text);
    }
    let (exit, report) = json(dir.path(), &["--only", "misused-promise,dropped-callback-promise", "--fail-on", "none", "."]);
    assert_eq!(exit, 0);
    for (name, expected) in [("misused-promise", typed), ("dropped-callback-promise", dropped)] {
        let mut lines = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|f| f["rule"] == name)
            .map(|f| {
                assert_eq!(f["path"], "main.ts");
                f["span"]["line"].as_u64().unwrap()
            })
            .collect::<Vec<_>>();
        lines.sort_unstable();
        assert_eq!(lines, expected, "{name}");
    }
    report
}

#[test]
fn the_actual_scheduler_and_throw_cross_the_import_boundary() {
    let registration = "import { later } from './api'
import { check } from './work'
export function start() {
  later(() => check())
}";
    let schedule = "export function defer(job: () => void) {
  const captured = job
  setTimeout(() => { captured() }, 100)
}";
    for (implementation, expected) in [
        ("try { await fetch('/') } catch (e) { console.error(e) }", false),
        ("try { return fetch('/') } catch (e) { console.error(e) }", true),
        ("try { await fetch('/') } catch (e) { throw e }", true),
        ("await fetch('/')", true),
    ] {
        let work = format!("export async function check() {{ {implementation} }}");
        let lines = if expected { &[4][..] } else { &[][..] };
        let report = check(
            &[
                ("main.ts", registration),
                ("api.ts", "export { defer as later } from './schedule'"),
                ("schedule.ts", schedule),
                ("work.ts", &work),
            ],
            lines,
            lines,
        );
        if expected {
            let proof = report["findings"].as_array().unwrap().iter().find(|f| f["rule"] == "dropped-callback-promise").unwrap();
            let paths = proof["trace"].as_array().unwrap().iter().map(|step| step["path"].as_str().unwrap()).collect::<Vec<_>>();
            assert_eq!(paths, ["main.ts", "schedule.ts", "work.ts"]);
        }
    }
}

#[test]
fn every_reaction_must_contain_the_result_it_produces() {
    let main = "function send(job: () => void) { job() }
async function save() { await fetch('/save') }
export function register(flag: boolean) {
  send(() => save().catch(() => {}))
  send(() => save().catch(e => { throw e }))
  send(() => save().finally(() => {}))
  send(() => save().then(() => {}, () => {}))
  send(() => save().then(() => { throw Error() }, () => {}))
  send(() => save().catch(() => Promise.reject('retry')))
  send(() => Promise.resolve(1))
  send(() => Promise.resolve(save()))
  send(async () => { try { await save() } catch {} finally { if (flag) throw Error() } })
  send(async () => {})
  ;[0].filter(async () => true)
}";
    check(&[("main.ts", main)], &[5, 6, 8, 9, 11, 12, 14], &[5, 6, 8, 9, 11, 12]);
}

#[test]
fn consumption_requires_an_invocation_and_tracks_every_continuation() {
    let dispatch = "export function send(fn:()=>void){ const alias = fn; enqueue(alias) }
function enqueue(job:()=>void){ setTimeout(()=>{ job() },1) }
export async function collect(fn:()=>void){const alias=fn; const x=alias(); await x }
export async function mixed(fn:()=>void,b:boolean){ const x=fn(); if(b) await x }
export function dead(fn:()=>void){function unused(){fn()} return 12}
export function stash(fn:()=>void){return fn}
export function sync(fn:()=>void){try{fn()} catch {}}";
    let main = "import {send, collect, mixed, dead, stash, sync} from './dispatch'
import { save } from './worker'
export async function run(flag: boolean) {
  send(save)
  await collect(save)
  await mixed(save,flag)
  dead(save)
  stash(save)
  sync(save)
  const erased: () => void = save
  send(erased)
}";
    check(
        &[("main.ts", main), ("dispatch.ts", dispatch), ("worker.ts", "export async function save(){await fetch('/save')}")],
        &[4, 6, 8, 9, 10],
        &[4, 6, 9, 11],
    );
}

#[test]
fn follow_returns_through_wrappers_and_native_reaction_chains() {
    let main = "function forward(fn: () => void) { return fn() }
function relay(fn: () => void) { return forward(fn) }
function forget(fn: () => void) { forward(fn) }
async function save() { await fetch('/save') }
export async function run() {
  await forward(save)
  forward(save)
  await relay(save)
  forget(save)
  await Promise.resolve(relay(save))
}";
    check(&[("main.ts", main)], &[7, 9], &[7, 9]);
}

#[test]
fn unrelated_method_names_are_not_platform_contracts() {
    let main = "declare const custom: {forEach(fn:()=>void):void,addEventListener(key:string,fn:()=>void):void}
declare function report(e:unknown):void
declare const customTask: {catch(fn:(e:unknown)=>void):Promise<void>}
function send(fn:()=>void){fn()}
async function save() { throw new Error() }
export function run() {
  custom.forEach(save)
  custom.addEventListener('tick',save)
  send(()=>customTask.catch(report))
  send(()=>save().catch(report))
  document.addEventListener('click',save)
  ;[1].forEach(save)
}";
    check(&[("main.ts", main)], &[7, 8, 9, 11, 12], &[9, 11, 12]);
}

#[test]
fn long_alias_chains_preserve_the_same_registration_and_rejection() {
    let aliases = (1..=64).map(|i| format!("const a{i}=a{};", i - 1)).collect::<String>();
    let main = format!(
        "function run(a0:()=>void){{{aliases} a64()}}\nexport function register(){{\nrun(()=>Promise.reject('lost'))\nrun(()=>Promise.resolve('ok'))\n}}"
    );
    check(&[("main.ts", &main)], &[3], &[3]);
}

#[test]
fn an_argument_in_a_rest_array_is_not_a_callee_local() {
    let source = "function audit(...args: unknown[]) {}
export async function register(key: object) {
  const handlers = new WeakMap<object, () => void>()
  handlers.set(key, async () => { throw Error('rejected') })
  audit('slot',key,Date.now(),handlers)
  const job = handlers.get(key)
  if(job) await job()
}";
    check(&[("main.ts", source)], &[4], &[]);
    check(&[("main.ts", &source.replace("await job()", "job()"))], &[4], &[4]);
}

#[test]
fn stored_callbacks_follow_the_published_map_and_every_reader() {
    let source = "import { publish } from './storage'
export function install(owner: object) {
  const handlers = new WeakMap<object, () => void>()
  function attach(key: object) {
    handlers.set(key, async () => { throw Error('failed') })
  }
  attach(owner)
  publish(owner, handlers)
}";
    let storage = "type Table = WeakMap<object, () => void>
const slot = Symbol.for('work')
const other = Symbol.for('other')
type Holder = { [slot]?: Table, [other]?: Table }
export function publish(owner: object, map: Table) { (owner as Holder)[slot] = map }
function read(owner: object) { return (owner as Holder)[slot] }
export async function collect(owner: object) {
  const table = read(owner)
  if (!table) return
  const task = table.get(owner)
  if (!task) return
  const pending: Promise<void>[] = []
  pending.push(Promise.resolve(task()).then(() => undefined))
  await Promise.all(pending)
}";
    check(&[("main.ts", source), ("storage.ts", storage)], &[], &[]);
    for mutation in [
        storage.replace("await Promise.all(pending)", "await Promise.all([])"),
        storage.replace("await Promise.all(pending)", "Promise.all(pending)"),
        storage.replace("await Promise.all(pending)", "await Promise.all(pending); task()"),
        storage.replace("await Promise.all(pending)", "if (Math.random()) await Promise.all(pending)"),
    ] {
        check(&[("main.ts", source), ("storage.ts", &mutation)], &[5], &[5]);
    }
    let different = storage.replace("return (owner as Holder)[slot]", "return (owner as Holder)[other]");
    check(&[("main.ts", source), ("storage.ts", &different)], &[5], &[]);
    let escaped =
        format!("declare function expose(x: unknown): void\n{}", source.replace("attach(owner)", "attach(owner); expose(handlers)"));
    check(&[("main.ts", &escaped), ("storage.ts", storage)], &[6], &[]);
}
