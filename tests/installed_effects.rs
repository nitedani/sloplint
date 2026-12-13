//! Exercise installed code through the same resolution and summary path used by a scan.
mod support;
use std::path::Path;
use support::{slopzero, write};
use tempfile::TempDir;

fn dump(dir: &Path) -> String {
    let out = slopzero(dir, &["--dump-flow", ".js"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

fn package(root: &Path, path: &str, body: &str) {
    write(root, &format!("{path}/package.json"), r#"{"main":"./index.js"}"#);
    write(root, &format!("{path}/index.js"), body);
}

#[test]
fn compact_module_table_getter_and_reassigned_commonjs_object() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    write(root, "app.ts", "import { change } from 'compact'; export const run = (x: object) => change(x)");
    let padding = "x".repeat(2 * 1024 * 1024);
    let source = format!(
        r#"exports.change=x=>x;module.exports=(()=>{{const t={{38:()=>import('./unused.js'),37:(m,e)=>{{function change(o){{o.x=1}}Object.defineProperty(e,"change",{{get:()=>change}})}}}};function load(i){{let m={{exports:{{}}}};t[i](m,m.exports);return m.exports}}return load(37)}})();exports.change=x=>x;const data="{padding}";"#
    );
    package(root, "node_modules/compact", &source);
    write(root, "node_modules/compact/unused.js", "export const x=1");
    let result = dump(root);
    assert!(!result.contains("== lib node_modules/compact/unused.js"));
    assert!(result.contains("entry app.ts compact change -> node_modules/compact/index.js change"), "{result}");
    assert!(result.lines().any(|line| line.starts_with("summary change ") && line.contains("Exact params [writes]")), "{result}");
}

#[test]
fn deep_reexports_and_lazy_imports_have_no_admission_order() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    write(root, "app.ts", "import { start } from 'deep'; export const run = () => start()");
    package(root, "node_modules/deep", "export { start } from './0.js'");
    for i in 0..90 {
        write(root, &format!("node_modules/deep/{i}.js"), &format!("export {{ start }} from './{}.js'", i + 1));
    }
    let imports: String = (0..651).map(|i| format!("import('./lazy{i}.js');")).collect();
    write(
        root,
        "node_modules/deep/90.js",
        &format!("export function start(){{{imports}}} export function unused(){{import('./unused.js')}}"),
    );
    // More than 24 MiB on disk. Identical extraction can be shared across these module identities.
    let lazy = format!("export const value = 2; /*{}*/", "z".repeat(40 * 1024));
    for i in 0..650 {
        write(root, &format!("node_modules/deep/lazy{i}.js"), &lazy);
    }
    write(root, "node_modules/deep/lazy650.js", "export function last(o){o.changed=true}");
    write(root, "node_modules/deep/unused.js", "export function unused(){}");
    let result = dump(root);
    assert!(result.contains("files 743, truncated no"), "{}", result.lines().nth(1).unwrap());
    assert!(result.contains("entry app.ts deep start -> node_modules/deep/90.js start"));
    assert!(result.contains("summary last #0 Exact params [writes]"));
    assert!(!result.contains("== lib node_modules/deep/unused.js"));
}

#[test]
fn versions_and_nested_loader_conditions_stay_separate() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for (app, body) in [("a", "o.value=1"), ("b", "return o")] {
        write(root, &format!("{app}/app.ts"), "import { apply } from 'wrapper'; export const run = (o:object) => apply(o)");
        let wrapper = format!("{app}/node_modules/wrapper");
        package(
            root,
            &wrapper,
            "import { write } from 'dual'; const { check }=require('dual'); export function apply(o){write(o);check(o)}",
        );
        let nested = format!("{wrapper}/node_modules/dual");
        let version = if app == "a" { "1.0.0" } else { "2.0.0" };
        write(
            root,
            &format!("{nested}/package.json"),
            &format!(r#"{{"name":"dual","version":"{version}","exports":{{"require":"./c.js","import":"./e.js"}}}}"#),
        );
        write(root, &format!("{nested}/c.js"), "exports.check=function check(){throw Error()}");
        write(root, &format!("{nested}/e.js"), &format!("export function write(o){{{body}}}"));
    }
    let result = dump(root);
    for app in ["a", "b"] {
        assert!(result.contains(&format!("entry {app}/app.ts wrapper apply -> {app}/node_modules/wrapper/index.js apply")), "{result}");
    }
    assert!(result.contains("summary apply #0 Exact params [writes] returns Mixed throws may"), "{result}");
    assert!(result.contains("summary apply #0 Exact params [none] returns Mixed throws may"), "{result}");
}

#[test]
fn package_callback_reenters_the_same_install_and_tracks_implementation_edits() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    write(
        root,
        "app.ts",
        "import { subscribe, update, stable } from 'store'; export function run(o:object){subscribe(x=>update(x),o);return stable(o)}",
    );
    let lib = "node_modules/store";
    write(
        root,
        "node_modules/store/index.d.ts",
        "export function subscribe(cb: Function, o: object): void; export function update(o: object): void; export function stable(o: object): object",
    );
    write(root, "pnpm-lock.yaml", "lockfileVersion: '9.0'\n");
    for (body, effect) in [("o.changed=true", "writes"), ("return o", "none")] {
        package(
            root,
            lib,
            &format!(
                "export function subscribe(cb,store){{cb(store)}} export function update(o){{{body}}} export function stable(o){{return o}}"
            ),
        );
        let result = dump(root);
        assert!(result.contains(&format!("summary subscribe #0 Exact params [none {effect}]")), "{result}");
        assert!(result.contains("summary stable #2 Exact params [none] returns Param(0)"), "{result}");
    }
}

#[test]
fn host_conditions_and_absent_install() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for host in ["client", "server"] {
        write(root, &format!("app.{host}.ts"), "import { run } from 'dual/sub'; export const go=()=>run()");
    }
    assert!(dump(root).contains("summarized 0 packages 0 exports, files 0"));
    write(root, "node_modules/dual/package.json", r#"{"exports":{"./sub":{"browser":"./browser.js","node":"./node.js"}}}"#);
    write(root, "node_modules/dual/browser.js", "export function run(){throw Error()}");
    write(root, "node_modules/dual/node.js", "export function run(){}");
    let result = dump(root);
    assert!(result.contains("entry app.client.ts dual/sub run -> node_modules/dual/browser.js run"), "{result}");
    assert!(result.contains("entry app.server.ts dual/sub run -> node_modules/dual/node.js run"), "{result}");
}

#[test]
fn returned_closures_and_object_methods_reach_the_wrapper() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    write(root, "app.ts", "import { invoke, run } from 'closures'; export function test(x:object){invoke(x);run(x)}");
    package(
        root,
        "node_modules/closures",
        "function make(){return (o)=>{o.changed=true}} export function invoke(o){make()(o)} function api(){return {write(o){o.changed=true}}} export function run(o){api().write(o)}",
    );
    let result = dump(root);
    for f in ["invoke", "run"] {
        assert!(
            result.lines().any(|line| line.starts_with(&format!("summary {f} ")) && line.contains("Exact params [writes]")),
            "{result}"
        );
    }
}

#[cfg(unix)]
#[test]
fn package_imports_follow_the_real_symlink_target_and_finite_lazy_alternatives() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    write(root, "src/app.ts", "import {run} from 'linked'; export function test(x:object){run(x)}");
    let real = "node_modules/.pnpm/linked@1.2.3/node_modules/linked";
    write(
        root,
        &format!("{real}/package.json"),
        r##"{"name":"linked","version":"1.2.3","exports":"./index.js","imports":{"#impl":"./impl.js"}}"##,
    );
    write(root, &format!("{real}/index.js"), "export { run } from '#impl'");
    write(root, &format!("{real}/impl.js"), "export function run(x){x.done=1;import(x.debug?'./dev.js':'./prod.js')}");
    for name in ["dev", "prod"] {
        write(root, &format!("{real}/{name}.js"), "export function work(x){x.ready=1}");
    }
    std::os::unix::fs::symlink(root.join(real), root.join("node_modules/linked")).unwrap();
    let result = dump(root);
    assert!(result.contains(&format!("entry src/app.ts linked run -> {real}/impl.js run")), "{result}");
    assert_eq!(result.matches("summary work #0 Exact params [writes]").count(), 2, "{result}");
}

#[test]
fn shared_captures_survive_distinct_host_graphs_without_collapsing_conditional_exports() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    write(root, "app.ts", "import {same} from 'shared';import {variant} from 'dual';export function run(){variant();return same()}");
    package(root, "node_modules/shared", "let state;export function same(){return state}");
    write(root, "node_modules/dual/package.json", r#"{"exports":{"browser":"./browser.js","node":"./node.js"}}"#);
    write(root, "node_modules/dual/browser.js", "export function variant(){throw Error()}");
    write(root, "node_modules/dual/node.js", "export function variant(){return 1}");
    let result = dump(root);
    assert!(result.contains("entry app.ts shared same -> node_modules/shared/index.js same"), "{result}");
    assert!(!result.contains("entry app.ts dual variant"), "{result}");
    assert_eq!(result.matches("summary variant ").count(), 2, "{result}");
}
