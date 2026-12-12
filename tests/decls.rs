//! The declarations of each file and what they reference, through the binary. The debug build's
//! Board rebuilds every runtime import from the declarations' references and checks it against the
//! linker's, so a reference read as a value instead of a type, a shadowed name taken for an import
//! or a lost re-export fails the run; each case also pins which modules form a cycle.

mod support;

use support::{slopzero, write};
use tempfile::TempDir;

fn app(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");
    for (path, text) in files {
        write(td.path(), path, text);
    }
    td
}

/// The files of each `module-cycle` finding, after a run the Board's check let through.
fn cycles(td: &TempDir) -> Vec<String> {
    let out = slopzero(td.path(), &["--only", "module-cycle", "--fail-on", "none", "--format", "json"]);
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let findings = report["findings"].as_array().unwrap().iter();
    findings.map(|f| f["message"].as_str().unwrap().rsplit(": ").next().unwrap().to_string()).collect()
}

const MAIN: &str = "import { a } from './a'\n\nconsole.log(a())\n";

#[test]
fn a_name_read_only_in_types_is_no_runtime_import() {
    let a = "import { b } from './b'\n\nexport function a(): number {\n  return b\n}\nexport type A = number\nexport class C {}\n";
    let b = "import type { A } from './a'\nimport { type C } from './a'\nimport { a } from './a'\n\n\
        export const b: A = 1\nexport function make(c: C, f: typeof a) {\n  return [c, f]\n}\n";
    let td = app(&[("src/main.ts", MAIN), ("src/a.ts", a), ("src/b.ts", b)]);
    assert!(cycles(&td).is_empty());
    write(td.path(), "src/b.ts", &format!("{b}export const later = () => a()\n"));
    assert_eq!(cycles(&td), ["src/a.ts, src/b.ts"]);
}

#[test]
fn a_shadowed_name_is_not_the_import() {
    let a = "import { b } from './b'\n\nexport function a() {\n  return b(1)\n}\n";
    let b = "import { a } from './a'\n\nexport function b(a: number) {\n  return a + 1\n}\n\
        export function c() {\n  const a = 2\n  return a\n}\nexport type T = typeof a\n";
    let td = app(&[("src/main.ts", MAIN), ("src/a.ts", a), ("src/b.ts", b)]);
    assert!(cycles(&td).is_empty());
}

#[test]
fn re_exports_carry_values_and_not_types() {
    let a = "import { b, nsB, type T } from './index'\n\nexport function a(t: T) {\n  return b + nsB.b + t\n}\n";
    let index = "export { b } from './b'\nexport * as nsB from './b'\nexport type { T } from './types'\nexport * from './c'\n";
    let b = "import { c } from './index'\n\nexport const b = 1\nexport const read = () => c\n";
    let c = "import type { a } from './a'\n\nexport const c = 2\nexport type F = typeof a\n";
    let files = [("src/main.ts", MAIN), ("src/a.ts", a), ("src/index.ts", index), ("src/b.ts", b), ("src/c.ts", c)];
    let td = app(&[files.as_slice(), &[("src/types.ts", "import { a } from './a'\n\nexport type T = ReturnType<typeof a>\n")]].concat());
    assert_eq!(cycles(&td), ["src/b.ts, src/index.ts"]);
}

#[test]
fn default_exports_and_renamed_exports_are_declarations() {
    let a = "import run, { b as renamed } from './b'\nimport Widget from './widget'\n\n\
        export function a() {\n  return run(renamed, new Widget())\n}\n";
    let b = "import { a } from './a'\n\nconst inner = () => a\nexport { inner as b }\nexport default function (x: unknown, y: unknown) {\n  return [x, y]\n}\n";
    let widget = "import type { a } from './a'\n\nexport default class {\n  f?: typeof a\n}\n";
    let td = app(&[("src/main.ts", MAIN), ("src/a.ts", a), ("src/b.ts", b), ("src/widget.ts", widget)]);
    assert_eq!(cycles(&td), ["src/a.ts, src/b.ts"]);
}

#[test]
fn require_and_side_effect_imports_load_their_module() {
    let a = "import './setup'\n\nexport function a() {\n  return require('./b').b\n}\n";
    let setup = "import x = require('./c')\n\nexport const setup = x\n";
    let c = "import { a } from './a'\n\nexport const c = () => a\n";
    let files = [("src/main.ts", MAIN), ("src/a.ts", a), ("src/setup.ts", setup), ("src/c.ts", c)];
    let td = app(&[files.as_slice(), &[("src/b.ts", "import './a'\n\nexport const b = 1\n")]].concat());
    assert_eq!(cycles(&td), ["src/a.ts, src/b.ts, src/c.ts, src/setup.ts"]);
}

#[test]
fn under_verbatim_module_syntax_an_import_without_type_loads_its_module() {
    let a = "import { b } from './b'\n\nexport function a() {\n  return b\n}\n";
    let b = "import { A } from './a'\n\nexport const b: A = 1\n";
    let td = app(&[("src/main.ts", MAIN), ("src/a.ts", &format!("{a}export type A = number\n")), ("src/b.ts", b)]);
    assert!(cycles(&td).is_empty());
    write(td.path(), "tsconfig.json", "{ \"compilerOptions\": { \"verbatimModuleSyntax\": true } }\n");
    assert_eq!(cycles(&td), ["src/a.ts, src/b.ts"]);
}
