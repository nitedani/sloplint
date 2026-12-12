//! The `node_modules` code a program calls, read through `--dump-flow`: which export each call
//! reaches through ES and CommonJS re-exports, what its summary says, and the bounds that keep the
//! reading deterministic. No finding ever points into a library.

mod support;

use std::path::Path;
use support::{json, slopzero, write};
use tempfile::TempDir;

/// A repository whose `src/app.ts` calls into each kind of package `node_modules` holds.
const APP: &[(&str, &str)] = &[
    ("package.json", r#"{ "name": "app", "private": true }"#),
    (
        "src/app.ts",
        "import { assign } from 'esm-lib'\n\
         import { clone, fill, touch } from 'cjs-lib'\n\
         import { push2 } from 'bundle-lib'\n\
         import { tiny } from 'min-lib'\n\
         import { subscribe } from 'sub-lib'\n\
         \n\
         export function setIt(o: { value?: number }) {\n  assign(o, 1)\n}\n\
         export function copy(o: object) {\n  return clone(o)\n}\n\
         export function grow(xs: number[]) {\n  fill(xs, 1)\n  touch(xs)\n  push2(xs, 2)\n  tiny(xs)\n  return subscribe(() => {})\n}\n",
    ),
    // ESM, three re-export hops to a renamed declaration.
    (
        "node_modules/esm-lib/package.json",
        r#"{ "name": "esm-lib", "type": "module", "exports": { ".": { "types": "./index.d.ts", "import": "./dist/index.js" } } }"#,
    ),
    ("node_modules/esm-lib/dist/index.js", "export * from './a.js'\n"),
    ("node_modules/esm-lib/dist/a.js", "export { assign } from './b.js'\n"),
    ("node_modules/esm-lib/dist/b.js", "export { assignImpl as assign } from './c.js'\n"),
    ("node_modules/esm-lib/dist/c.js", "export function assignImpl(target, value) {\n  target.value = value\n}\n"),
    // CommonJS as `tsc` emits it: a getter re-export, `exports.x = x`, `__exportStar`, `module.exports = {…}`.
    ("node_modules/cjs-lib/package.json", r#"{ "name": "cjs-lib", "main": "lib/index.js" }"#),
    (
        "node_modules/cjs-lib/lib/index.js",
        "\"use strict\";\n\
         var __exportStar = (this && this.__exportStar) || function (m, exports) {\n\
         \x20 for (var p in m) if (p !== \"default\" && !Object.prototype.hasOwnProperty.call(exports, p)) exports[p] = m[p];\n\
         };\n\
         Object.defineProperty(exports, \"__esModule\", { value: true });\n\
         exports.fill = exports.clone = void 0;\n\
         var clone_1 = require(\"./clone\");\n\
         Object.defineProperty(exports, \"clone\", { enumerable: true, get: function () { return clone_1.clone; } });\n\
         function fill(list, value) {\n  list.push(value);\n  return list;\n}\n\
         exports.fill = fill;\n\
         __exportStar(require(\"./more\"), exports);\n",
    ),
    ("node_modules/cjs-lib/lib/clone.js", "\"use strict\";\nexports.clone = function clone(o) {\n  return Object.assign({}, o);\n};\n"),
    ("node_modules/cjs-lib/lib/more.js", "module.exports = {\n  touch: function (o) {\n    o.touched = true;\n  },\n};\n"),
    // CommonJS as a bundler emits it: getters installed on an export object.
    ("node_modules/bundle-lib/package.json", r#"{ "name": "bundle-lib", "main": "dist/index.cjs" }"#),
    (
        "node_modules/bundle-lib/dist/index.cjs",
        "\"use strict\";\n\
         var __defProp = Object.defineProperty;\n\
         var __export = (target, all) => {\n  for (var name in all) __defProp(target, name, { get: all[name], enumerable: true });\n};\n\
         var __toCommonJS = (mod) => __defProp({}, \"__esModule\", { value: true });\n\
         var src_exports = {};\n\
         __export(src_exports, {\n  push2: () => push2\n});\n\
         module.exports = __toCommonJS(src_exports);\n\
         function push2(list, item) {\n  list[0] = item;\n}\n",
    ),
    // A subscription whose result removes the listener again.
    ("node_modules/sub-lib/package.json", r#"{ "name": "sub-lib", "type": "module", "main": "index.js" }"#),
    (
        "node_modules/sub-lib/index.js",
        "const listeners = new Set()\nexport function subscribe(listener) {\n  listeners.add(listener)\n  return () => {\n    listeners.delete(listener)\n  }\n}\n",
    ),
    ("node_modules/min-lib/package.json", r#"{ "name": "min-lib", "main": "index.js" }"#),
];

/// A one-line bundle: what a minifier makes of `tiny` and three thousand declarations.
fn minified() -> String {
    let declarations: Vec<String> = (0..3000).map(|i| format!("var v{i}={i}")).collect();
    format!("export function tiny(o){{o.x=1}};{}\n", declarations.join(";"))
}

fn app() -> TempDir {
    let td = TempDir::new().unwrap();
    for (path, text) in APP {
        write(td.path(), path, text);
    }
    write(td.path(), "node_modules/min-lib/index.js", &minified());
    td
}

/// `--dump-flow`'s library part for the files whose path ends with `path`.
fn dump(dir: &Path, path: &str, threads: &str) -> Vec<String> {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_slopzero"))
        .current_dir(dir)
        .env("RAYON_NUM_THREADS", threads)
        .args(["--dump-flow", path])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    text.lines()
        .filter(|l| l.starts_with("libraries ") || l.starts_with("entry ") || l.starts_with("== lib ") || l.starts_with("summary "))
        .map(String::from)
        .collect()
}

fn lines_starting(dump: &[String], prefix: &str) -> Vec<String> {
    dump.iter().filter(|l| l.starts_with(prefix)).cloned().collect()
}

#[test]
fn esm_and_commonjs_exports_reach_their_declarations() {
    let td = app();
    let dump = dump(td.path(), ".js", "4");
    assert_eq!(
        lines_starting(&dump, "entry "),
        [
            "entry src/app.ts esm-lib assign -> node_modules/esm-lib/dist/c.js assignImpl",
            "entry src/app.ts cjs-lib clone -> node_modules/cjs-lib/lib/clone.js clone",
            "entry src/app.ts cjs-lib fill -> node_modules/cjs-lib/lib/index.js fill",
            "entry src/app.ts cjs-lib touch -> node_modules/cjs-lib/lib/more.js touch",
            "entry src/app.ts bundle-lib push2 -> node_modules/bundle-lib/dist/index.cjs push2",
            "entry src/app.ts sub-lib subscribe -> node_modules/sub-lib/index.js subscribe",
        ]
    );
    let summaries = lines_starting(&dump, "summary ");
    for expected in [
        "summary assignImpl #0 Exact params [writes none] returns Mixed throws never",
        "summary clone #0 Exact params [none] returns Fresh throws never",
        "summary fill #2 Exact params [appends none] returns Param(0) throws never",
        "summary touch #0 Exact params [writes] returns Mixed throws never",
        "summary subscribe #0 Exact params [none] returns Fresh throws never",
    ] {
        assert!(summaries.iter().any(|s| s == expected), "no `{expected}` in {summaries:#?}");
    }
    let bundle = self::dump(td.path(), ".cjs", "4");
    assert!(bundle.iter().any(|s| s.starts_with("summary push2 ") && s.contains(" Exact params [writes none]")), "{bundle:#?}");
    // Six packages are called; min-lib's export is the one that gets no summary.
    assert_eq!(dump[0], "libraries demanded 5 packages 7 exports, summarized 4 packages 6 exports, files 10, truncated no");
}

#[test]
fn a_minified_entry_is_opaque() {
    let td = app();
    let dump = dump(td.path(), "index.js", "4");
    assert!(!dump.iter().any(|l| l.contains("min-lib")), "the minified entry was parsed: {dump:#?}");
    // The same file, unminified, is read.
    write(td.path(), "node_modules/min-lib/index.js", "export function tiny(o) {\n  o.x = 1\n}\n");
    let dump = self::dump(td.path(), "index.js", "4");
    assert!(dump.iter().any(|l| l == "entry src/app.ts min-lib tiny -> node_modules/min-lib/index.js tiny"), "{dump:#?}");
}

/// A package whose export is declared `hops` re-exports below its entry.
fn chain(td: &Path, name: &str, hops: usize) {
    write(td, &format!("node_modules/{name}/package.json"), &format!(r#"{{ "name": "{name}", "type": "module", "main": "h0.js" }}"#));
    for hop in 0..hops {
        write(td, &format!("node_modules/{name}/h{hop}.js"), &format!("export {{ f }} from './h{}.js'\n", hop + 1));
    }
    write(td, &format!("node_modules/{name}/h{hops}.js"), "export function f(o) {\n  o.x = 1\n}\n");
}

#[test]
fn a_reexport_chain_past_six_hops_is_unknown() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/app.ts",
        "import { f as six } from 'six'\nimport { f as seven } from 'seven'\nexport const run = (o: object) => {\n  six(o)\n  seven(o)\n}\n",
    );
    chain(td.path(), "six", 6);
    chain(td.path(), "seven", 7);
    let entries = lines_starting(&dump(td.path(), "", "4"), "entry ");
    assert_eq!(entries, ["entry src/app.ts six f -> node_modules/six/h6.js f"]);
}

#[test]
fn truncation_is_stable() {
    // 650 packages, each one file: the file bound reads the first 600 in (package, path) order.
    let td = TempDir::new().unwrap();
    let names: Vec<String> = (0..650).map(|i| format!("p{i:03}")).collect();
    let imports: String = names.iter().map(|n| format!("import {{ f as {n} }} from '{n}'\n")).collect();
    let calls: String = names.iter().map(|n| format!("  {n}(o)\n")).collect();
    write(td.path(), "src/app.ts", &format!("{imports}export function run(o: object) {{\n{calls}}}\n"));
    for name in &names {
        write(
            td.path(),
            &format!("node_modules/{name}/package.json"),
            &format!(r#"{{ "name": "{name}", "type": "module", "main": "index.js" }}"#),
        );
        write(td.path(), &format!("node_modules/{name}/index.js"), "export function f(o) {\n  o.x = 1\n}\n");
    }
    let first = dump(td.path(), "", "8");
    assert_eq!(first[0], "libraries demanded 650 packages 650 exports, summarized 600 packages 600 exports, files 600, truncated yes");
    let read: Vec<String> = lines_starting(&first, "entry ").iter().map(|l| l.split_whitespace().nth(2).unwrap().to_string()).collect();
    assert_eq!(read, names[..600]);
    for threads in ["1", "8", "32"] {
        assert_eq!(dump(td.path(), "", threads), first, "with {threads} threads");
    }
}

#[test]
fn no_finding_points_into_a_library() {
    let td = app();
    // The same code full of what the rules report, in the app and in a library every file of which is read.
    let sloppy = "const listeners = new Set()\nexport function subscribe(listener) {\n  debugger\n  try { listeners.add(listener) } catch (e) {}\n  console.log('subscribed', listener)\n  return () => {\n    listeners.delete(listener)\n  }\n}\n";
    write(td.path(), "node_modules/sub-lib/index.js", sloppy);
    write(td.path(), "src/sloppy.js", sloppy);
    let dump = dump(td.path(), "", "4");
    assert!(dump[0].contains("files 10,"), "{dump:#?}");
    let (_, report) = json(td.path(), &["--fail-on", "none"]);
    let paths: Vec<&str> = report["findings"].as_array().unwrap().iter().map(|f| f["path"].as_str().unwrap()).collect();
    assert!(paths.contains(&"src/sloppy.js"), "{paths:#?}");
    assert!(paths.iter().all(|p| !p.contains("node_modules")), "{paths:#?}");
}

#[test]
fn externals_only_refine() {
    // Reading the libraries removes findings, or adds ones whose trace enters a library; nothing else.
    let td = app();
    let findings = |dir: &Path| -> Vec<(String, String, u64, bool)> {
        let (_, report) = json(dir, &["--fail-on", "none"]);
        let mut found: Vec<_> = report["findings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| {
                let into_library = f["trace"].as_array().is_some_and(|t| t.iter().any(|s| s.to_string().contains("node_modules")));
                (f["rule"].to_string(), f["path"].to_string(), f["span"]["line"].as_u64().unwrap(), into_library)
            })
            .collect();
        found.sort();
        found
    };
    let with = findings(td.path());
    std::fs::remove_dir_all(td.path().join("node_modules")).unwrap();
    assert!(slopzero(td.path(), &["--dump-flow", ""]).stdout.starts_with(b"lowered"), "the scan still runs");
    let without = findings(td.path());
    for finding in with.iter().filter(|f| !f.3) {
        assert!(without.contains(finding), "{finding:?} appears only when the libraries are read");
    }
}
