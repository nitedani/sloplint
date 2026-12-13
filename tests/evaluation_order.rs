//! Only propose a shorter traversal if skipping or interleaving callbacks is safe.
mod support;
use serde_json::Value;
use support::{json, write};
use tempfile::TempDir;

const PASSES: &str = "redundant-array-pass,filter-first";

fn scan(files: &[(&str, &str)], rules: &str) -> Value {
    let dir = TempDir::new().unwrap();
    for &(path, text) in files {
        write(dir.path(), path, text);
    }
    let (status, report) = json(dir.path(), &["--only", rules, "--fail-on", "none", "."]);
    assert_eq!(status, 0);
    assert_eq!(report["files"]["unparsed"], 0);
    report
}

fn lines(report: &Value, rule: &str) -> Vec<u64> {
    let mut lines = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["rule"] == rule)
        .map(|f| f["span"]["line"].as_u64().unwrap())
        .collect::<Vec<_>>();
    lines.sort_unstable();
    lines
}

#[test]
fn the_callback_body_behind_an_aliased_reexport_controls_edits_and_catches() {
    let source = "import { positive as ready } from './api'
export function scan(xs: number[]) {
  const predicate = ready
  try { xs.filter(predicate) } catch { return false }
  return xs.filter(x => ready(x)).length > 0
}";
    for (body, safe) in [("return n > 0", true), ("if (n < 0) throw Error(); return n > 0", false), ("declareWork(n); return n > 0", false)]
    {
        let helper = format!("export function test(n: number) {{ {body} }}");
        let report = scan(
            &[("main.ts", source), ("api.ts", "export {test as positive} from './helper'"), ("helper.ts", &helper)],
            "redundant-array-pass,ignored-pure-return,unthrowing-try",
        );
        for (rule, line) in [("redundant-array-pass", 5), ("ignored-pure-return", 4), ("unthrowing-try", 4)] {
            let expected = if safe { vec![line] } else { vec![] };
            assert_eq!(lines(&report, rule), expected, "{rule}: {body}");
        }
        let patches = report["plan"]["patches"].as_array().unwrap();
        if safe {
            assert!(!patches.is_empty(), "{body}");
            assert!(patches.iter().any(|p| p.to_string().contains("xs.some(x => ready(x))")), "{patches:?}");
        } else {
            assert!(patches.is_empty(), "{body}: {patches:?}");
        }
    }
}

#[test]
fn interleaving_flattening_with_mutation_changes_the_result() {
    let source = "export function demo(xs: number[], groups: number[][]) {
  const shared: number[] = []
  const a = xs.map(x => { shared.push(x); return shared }).flat()
  const b = groups.map(group => group).flat()
  const c = xs.map(x => [x]).flat(1)
  return [a, b, c]
}";
    let report = scan(&[("main.ts", source)], PASSES);
    assert_eq!(lines(&report, "redundant-array-pass"), [4, 5]);
    let patches = report["plan"]["patches"].to_string();
    assert!(patches.contains("groups.flatMap"));
    assert!(!patches.contains("+  const a ="));
}

#[test]
fn find_visits_holes_that_filter_skips() {
    let source = "export function pick(xs: {ready:boolean}[], ns: number[]) {
  const sparse = [, {ready:true}]
  return [
    sparse.filter(x=>x!.ready)[0],
    xs.filter(x=>x.ready)[0],
    [{ready:true}].filter(x=>x.ready)[0],
    ns.filter(x=>x>0).at(0),
    ns.filter(x=>x>0)[0],
    ns.filter(x=>{console.log(x);return x>0})[0],
    ns.filter(x=>x===undefined || x===1)[0],
    ns.filter(x=>x>0).at(1)
  ]
}";
    let report = scan(&[("main.ts", source)], PASSES);
    assert_eq!(lines(&report, "filter-first"), [6, 7, 8]);
}

#[test]
fn shared_regex_position_getters_and_dynamic_dispatch_are_observable() {
    let source = "class Count { n = 0; get ready(){ return this.n++ > 0 } }
class Pure { constructor(readonly n:number){} get ready(){ return this.n > 0 } }
const shared = /x/g, sticky = /x/y, pattern = /x/
export function run(xs: string[], counts: Count[], pure: Pure[], Boolean:(v:string)=>boolean) {
  return [
    xs.filter(x=>shared.test(x)).length>0,
    xs.filter(x=>sticky.test(x)).length>0,
    xs.filter(x=>pattern.test(x)).length>0,
    xs.filter(x=>/x/g.test(x)).length>0,
    counts.filter(x=>x.ready).length>0,
    pure.filter(x=>x.ready).length>0,
    xs.filter(Boolean).length>0
  ]
}";
    let report = scan(&[("main.ts", source)], PASSES);
    assert_eq!(lines(&report, "redundant-array-pass"), [8, 9, 11]);
}

#[test]
fn method_spelling_and_a_typescript_declaration_do_not_establish_identity() {
    let source = "class List {map(_: (x:number)=>number[]) {return {flat:()=>[9]}}}
export function a(xs: List) {return xs.map(x=>[x]).flat()}
export function b(xs: number[]){ const alias = xs; alias.filter = () => []; return xs.filter(x=>x>0).length>0 }
export function c(xs: number[]){ return xs.filter(Boolean).length>0 }
export function d(xs: number[]|undefined){ return xs?.filter(x=>x>0).length>0 }
export function e(xs: number[]|undefined){ if (!xs) return false; return xs.filter(x=>x>0).length>0 }
export function f(xs: bigint[]){ return xs.filter(x=>1n/x>0n).length>0 }";
    let report = scan(&[("main.ts", source)], PASSES);
    assert_eq!(lines(&report, "redundant-array-pass"), [4, 6]);
}

#[test]
fn synchronous_callbacks_and_platform_exceptions_survive_ignored_results() {
    let source = "export function run(xs:number[], s:string, fn:(s:string)=>string) {
  xs.toSorted((a,b)=>a-b)
  xs.toSorted((a,b)=>{console.log(a);return a-b})
  s.replace(/-/g,' ')
  s.replace('a',fn)
  s.replace('a', x=>{ console.log(x);return x})
  s.replace('a', x=>x.trim())
  s.trim()
  s.repeat(-1)
  s.replaceAll(/x/,'')
  s.replaceAll(/x/g,'')
  xs.with(xs.length,42)
  try {xs.map(x => {throw Error()})} catch {return 1}
}";
    let report = scan(&[("main.ts", source)], "ignored-pure-return,unthrowing-try");
    assert_eq!(lines(&report, "ignored-pure-return"), [2, 4, 7, 8, 11]);
    assert!(lines(&report, "unthrowing-try").is_empty());
}

#[test]
fn configured_library_versions_still_decide_which_methods_exist() {
    let source = "export function sort(xs: number[]) {xs.toSorted((a,b)=>a-b)}";
    for (target, expected) in [("ES2022", vec![]), ("ESNext", vec![1])] {
        let config = format!(r#"{{"compilerOptions":{{"target":"{target}","strict":true}}}}"#);
        let report = scan(&[("main.ts", source), ("tsconfig.json", &config)], "ignored-pure-return");
        assert_eq!(lines(&report, "ignored-pure-return"), expected, "{target}");
    }
}

#[test]
fn termination_must_hold_beyond_a_long_shared_chain() {
    let mut defs = String::new();
    for i in 0..80 {
        defs.push_str(&format!("function f{i}(x:number):boolean {{ return f{}(x) }}\n", i + 1));
    }
    for (last, safe) in [("x>0", true), ("f0(x)", false)] {
        let source = format!(
            "{defs}function f80(x:number):boolean {{ return {last} }}\nexport function any(xs:number[]){{return xs.filter(x=>f0(x) && f1(x)).length>0}}"
        );
        let report = scan(&[("main.ts", &source)], PASSES);
        assert_eq!(!lines(&report, "redundant-array-pass").is_empty(), safe, "{last}");
    }
}
