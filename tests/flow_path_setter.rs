//! General interprocedural multi-segment path-setter taint (`prototype-pollution-key`):
//! arbitrary cross-file path traversal writers (`for`, `for..of`, `while`, auto-vivifying `??=`,
//! `reduce`) and recursive `deepMerge`, with complete 3-key (`__proto__`/`constructor`/`prototype`)
//! and `Object.hasOwn` guard refinement.

mod support;

use support::{json, write};
use tempfile::TempDir;

fn report(files: &[(&str, &str)]) -> serde_json::Value {
    let td = TempDir::new().unwrap();
    for (path, text) in files {
        write(td.path(), path, text);
    }
    let (code, report) = json(td.path(), &["--fail-on", "none"]);
    assert_eq!(code, 0, "{report}");
    report
}

fn findings<'a>(report: &'a serde_json::Value, rule: &str) -> Vec<&'a serde_json::Value> {
    report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).collect()
}

fn lines(report: &serde_json::Value, rule: &str) -> Vec<(String, u64)> {
    let mut out: Vec<(String, u64)> = findings(report, rule)
        .into_iter()
        .map(|f| (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap()))
        .collect();
    out.sort();
    out
}

fn at(path: &str, ls: &[u64]) -> Vec<(String, u64)> {
    ls.iter().map(|l| (path.to_string(), *l)).collect()
}

const SET_UTIL: &str = "\
export function set(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    cur = cur[segs[i]]
  }
  cur[segs[segs.length - 1]] = val
}
";

#[test]
fn cross_file_dot_path_from_req_body_reports_with_cross_file_trace() {
    let handler = "\
import express from 'express'
import { set } from './utils/set'

const app = express()
const cfg: Record<string, any> = {}

app.post('/config', (req, res) => {
  set(cfg, req.body.path.split('.'), req.body.value)
  res.json({ ok: true })
})

export default app
";
    let res = report(&[("src/utils/set.ts", SET_UTIL), ("src/server.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/server.ts", &[8]));
    let finding = findings(&res, "prototype-pollution-key")[0];
    let paths: Vec<&str> = finding["trace"].as_array().unwrap().iter().map(|s| s["path"].as_str().unwrap()).collect();
    assert!(
        paths.contains(&"src/server.ts") && paths.contains(&"src/utils/set.ts"),
        "expected cross-file trace across handler and set util: {finding}"
    );
}

#[test]
fn cross_file_rfc6902_json_patch_reports() {
    let handler = "\
import express from 'express'
import { set } from './utils/set'

const app = express()
const doc: Record<string, any> = {}

app.patch('/doc', (req, res) => {
  const ops = JSON.parse(req.body)
  for (const op of ops) {
    set(doc, op.path.split('/').slice(1), op.value)
  }
  res.json(doc)
})

export default app
";
    let res = report(&[("src/utils/set.ts", SET_UTIL), ("src/patch.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/patch.ts", &[10]));
}

#[test]
fn cross_file_query_and_url_search_params_and_form_data_report() {
    let handler = "\
import express from 'express'
import { set } from './utils/set'

const app = express()
const state: Record<string, any> = {}

app.get('/q', (req, res) => {
  set(state, String(req.query.key).split('.'), req.query.val)
  res.json({ ok: true })
})

app.get('/sp', (req, res) => {
  const sp = new URLSearchParams(req.url.split('?')[1])
  for (const [k, v] of sp) {
    set(state, k.split('.'), v)
  }
  res.json({ ok: true })
})

export async function POST(request: Request) {
  const form = await request.formData()
  for (const [k, v] of form.entries()) {
    set(state, String(k).split('.'), v)
  }
  return new Response('ok')
}

export default app
";
    let res = report(&[("src/utils/set.ts", SET_UTIL), ("src/routes.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/routes.ts", &[8, 15, 23]));
}

#[test]
fn two_hop_wrapper_propagates_across_three_files() {
    let nested = "\
import { set } from './set'

export function setNested(target: Record<string, any>, path: string[], val: unknown): void {
  set(target, path, val)
}
";
    let apply = "\
import { setNested } from './nested'

export function applyPatch(doc: Record<string, any>, op: { path: string; value: unknown }): void {
  setNested(doc, op.path.split('/').slice(1), op.value)
}
";
    let server = "\
import express from 'express'
import { applyPatch } from './apply'

const app = express()
const doc: Record<string, any> = {}

app.patch('/apply', (req, res) => {
  const patch = JSON.parse(req.body)
  applyPatch(doc, patch)
  res.json(doc)
})

export default app
";
    let res = report(&[("src/set.ts", SET_UTIL), ("src/nested.ts", nested), ("src/apply.ts", apply), ("src/server.ts", server)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/server.ts", &[9]));
    let finding = findings(&res, "prototype-pollution-key")[0];
    let paths: Vec<&str> = finding["trace"].as_array().unwrap().iter().map(|s| s["path"].as_str().unwrap()).collect();
    assert!(
        paths.contains(&"src/server.ts")
            && paths.contains(&"src/apply.ts")
            && paths.contains(&"src/nested.ts")
            && paths.contains(&"src/set.ts"),
        "expected full multi-file trace: {finding}"
    );
}

#[test]
fn traversal_idioms_for_of_while_autovivify_and_reduce_report() {
    let helpers = "\
export function setForOf(root: Record<string, any>, path: string, val: unknown): void {
  const segs = path.split('.')
  let cur = root
  for (const seg of segs.slice(0, -1)) {
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}

export function setWhile(root: Record<string, any>, path: string, val: unknown): void {
  const parts = path.split('.')
  let cur = root
  while (parts.length > 1) {
    const seg = parts.shift()!
    cur[seg] = cur[seg] || {}
    cur = cur[seg]
  }
  cur[parts[0]] = val
}

export function setReduce(root: Record<string, any>, segs: string[], val: unknown): void {
  const parent = segs.slice(0, -1).reduce((acc, seg) => acc[seg], root)
  parent[segs[segs.length - 1]] = val
}
";
    let handler = "\
import express from 'express'
import { setForOf, setWhile, setReduce } from './helpers'

const app = express()
const store: Record<string, any> = {}

app.post('/a', (req, res) => {
  setForOf(store, req.body.path, req.body.value)
  setWhile(store, req.body.path, req.body.value)
  setReduce(store, req.body.path.split('.'), req.body.value)
  res.json({ ok: true })
})

export default app
";
    let res = report(&[("src/helpers.ts", helpers), ("src/server.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/server.ts", &[8, 9, 10]));
}

#[test]
fn safe_callers_constant_paths_null_proto_and_flat_writes_have_zero_findings() {
    let deep_set = "\
export function deepSet(root: Record<string, any>, path: string, val: unknown): void {
  const segs = path.split('.')
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    cur = (cur[segs[i]] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}

export function setFlat(target: Record<string, any>, key: string, val: unknown): void {
  target[key] = val
}
";
    let callers = "\
import express from 'express'
import { set } from './set'
import { deepSet, setFlat } from './deep'

const app = express()
const cfg: Record<string, any> = {}

app.post('/safe', (req, res) => {
  set(cfg, ['a', 'b'], 1)
  deepSet(cfg, 'a.b.c', 1)
  const dict = Object.create(null)
  set(dict, req.body.path.split('.'), req.body.value)
  const map = new Map()
  set(map as any, req.body.path.split('.'), req.body.value)
  setFlat(cfg, req.body.key, req.body.value)
  cfg[req.body.key] = req.body.value
  res.json({ ok: true })
})

export default app
";
    let res = report(&[("src/set.ts", SET_UTIL), ("src/deep.ts", deep_set), ("src/safe.ts", callers)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), Vec::<(String, u64)>::new(), "{res:#}");
}

#[test]
fn properly_guarded_setters_have_zero_findings() {
    let guarded = "\
const FORBIDDEN = new Set(['__proto__', 'constructor', 'prototype'])
const ALLOWED = ['theme', 'lang', 'layout']

export function setWithHasOwn(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (!Object.hasOwn(cur, seg)) return
    cur = cur[seg]
  }
  cur[segs[segs.length - 1]] = val
}

export function setWithHasOwnPropertyCall(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (!Object.prototype.hasOwnProperty.call(cur, seg)) return
    cur = cur[seg]
  }
  cur[segs[segs.length - 1]] = val
}

export function setWithThreeKeyCheck(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (seg === '__proto__' || seg === 'constructor' || seg === 'prototype') return
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}

export function setWithForbiddenSet(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (FORBIDDEN.has(seg)) return
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}

export function setWithInlineBlocklist(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (['__proto__', 'constructor', 'prototype'].includes(seg)) throw new Error('blocked')
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}

export function setWithAllowlist(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (!ALLOWED.includes(seg)) return
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}
";
    let handler = "\
import express from 'express'
import {
  setWithHasOwn,
  setWithHasOwnPropertyCall,
  setWithThreeKeyCheck,
  setWithForbiddenSet,
  setWithInlineBlocklist,
  setWithAllowlist,
} from './guarded'

const app = express()
const cfg: Record<string, any> = {}

app.post('/guarded', (req, res) => {
  const segs = req.body.path.split('.')
  setWithHasOwn(cfg, segs, req.body.value)
  setWithHasOwnPropertyCall(cfg, segs, req.body.value)
  setWithThreeKeyCheck(cfg, segs, req.body.value)
  setWithForbiddenSet(cfg, segs, req.body.value)
  setWithInlineBlocklist(cfg, segs, req.body.value)
  setWithAllowlist(cfg, segs, req.body.value)
  res.json({ ok: true })
})

export default app
";
    let res = report(&[("src/guarded.ts", guarded), ("src/handler.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), Vec::<(String, u64)>::new(), "{res:#}");
}

#[test]
fn incomplete_proto_only_guard_still_reports_for_path_setter_and_deep_merge() {
    let setters = "\
const ONLY_PROTO = new Set(['__proto__'])

export function setIncompleteCheck(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (seg === '__proto__') continue
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}

export function setIncompleteSet(root: Record<string, any>, segs: string[], val: unknown): void {
  let cur = root
  for (let i = 0; i < segs.length - 1; i++) {
    const seg = segs[i]
    if (ONLY_PROTO.has(seg)) continue
    cur = (cur[seg] ??= {})
  }
  cur[segs[segs.length - 1]] = val
}
";
    let handler = "\
import express from 'express'
import { setIncompleteCheck, setIncompleteSet } from './incomplete'

const app = express()
const cfg: Record<string, any> = {}

app.post('/incomplete', (req, res) => {
  setIncompleteCheck(cfg, req.body.path.split('.'), req.body.value)
  setIncompleteSet(cfg, req.body.path.split('.'), req.body.value)
  res.json({ ok: true })
})

export default app
";
    let res = report(&[("src/incomplete.ts", setters), ("src/handler.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/handler.ts", &[8, 9]));

    let merges = "\
export function incompleteDeepMerge(dst: Record<string, any>, src: Record<string, any>): Record<string, any> {
  for (const k of Object.keys(src)) {
    if (k === '__proto__') continue
    if (typeof src[k] === 'object' && src[k] !== null) {
      if (!dst[k]) dst[k] = {}
      incompleteDeepMerge(dst[k], src[k])
    } else {
      dst[k] = src[k]
    }
  }
  return dst
}

export function completeDeepMerge(dst: Record<string, any>, src: Record<string, any>): Record<string, any> {
  for (const k of Object.keys(src)) {
    if (k === '__proto__' || k === 'constructor' || k === 'prototype') continue
    if (typeof src[k] === 'object' && src[k] !== null) {
      if (!dst[k]) dst[k] = {}
      completeDeepMerge(dst[k], src[k])
    } else {
      dst[k] = src[k]
    }
  }
  return dst
}

export function hasOwnDeepMerge(dst: Record<string, any>, src: Record<string, any>): Record<string, any> {
  for (const k of Object.keys(src)) {
    if (!Object.hasOwn(dst, k)) continue
    if (typeof src[k] === 'object' && src[k] !== null) {
      hasOwnDeepMerge(dst[k], src[k])
    } else {
      dst[k] = src[k]
    }
  }
  return dst
}
";
    let res = report(&[("src/merge.ts", merges)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/merge.ts", &[6]), "{res:#}");
}

#[test]
fn direct_same_function_path_traversal_and_foreach_report() {
    let handler = "\
import express from 'express'
import { set } from './set'

const app = express()
const state: Record<string, any> = {}

app.post('/inline', (req, res) => {
  const segs = req.body.path.split('.')
  let cur = state
  for (let i = 0; i < segs.length - 1; i++) {
    cur = cur[segs[i]]
  }
  cur[segs[segs.length - 1]] = req.body.value
  res.json({ ok: true })
})

app.get('/foreach', (req, res) => {
  const sp = new URLSearchParams(req.url.split('?')[1])
  sp.forEach((value, key) => {
    set(state, key.split('.'), value)
  })
  res.json({ ok: true })
})

app.post('/reduce-inline', (req, res) => {
  const segs = req.body.path.split('.')
  const parent = segs.slice(0, -1).reduce((acc: any, seg: string) => (acc[seg] ??= {}), state)
  parent[segs[segs.length - 1]] = req.body.value
  res.json({ ok: true })
})

export default app
";
    let res = report(&[("src/set.ts", SET_UTIL), ("src/inline.ts", handler)]);
    assert_eq!(lines(&res, "prototype-pollution-key"), at("src/inline.ts", &[13, 19, 28]), "{res:#}");
}
