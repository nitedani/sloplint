//! The seam rules that join facts across files: escapes resolved to one declaration, containers
//! changed by callers in other modules, and optional spreads counted per package.

mod support;

use support::{json, write};
use tempfile::TempDir;

/// The findings of one rule, as `path:line` with the witness notes.
fn findings(dir: &std::path::Path, rule: &str) -> Vec<(String, u64, Vec<String>)> {
    let (_, report) = json(dir, &["--only", rule, "--fail-on", "none"]);
    let list = report["findings"].as_array().unwrap();
    list.iter()
        .map(|f| {
            let notes = f["witness"].as_array().map_or_else(Vec::new, |w| {
                w.iter().map(|w| format!("{}:{} {}", w["path"].as_str().unwrap(), w["span"]["line"], w["note"].as_str().unwrap())).collect()
            });
            (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap(), notes)
        })
        .collect()
}

fn package(dir: &std::path::Path, files: &[&str]) {
    let exports: Vec<String> = files.iter().map(|f| format!("\"./{f}\": \"./src/{f}.ts\"")).collect();
    write(dir, "package.json", &format!("{{ \"name\": \"app\", \"exports\": {{ {} }} }}\n", exports.join(", ")));
}

#[test]
fn suppression_cluster_follows_imports_namespaces_and_local_uses() {
    let td = TempDir::new().unwrap();
    package(td.path(), &["store", "a", "b", "c"]);
    write(
        td.path(),
        "src/store.ts",
        "export function open() {\n  return { get: (k: string) => k }\n}\n\nexport const legacy = open() as any\n",
    );
    write(td.path(), "src/a.ts", "import { open } from './store'\n\nexport function a() {\n  // @ts-ignore\n  return open().all()\n}\n");
    write(
        td.path(),
        "src/b.ts",
        "import * as store from './store'\n\nexport function b() {\n  // @ts-ignore\n  return store.open().all()\n}\n",
    );
    write(td.path(), "src/c.ts", "import { open as connect } from './store'\n\nexport const c = connect() as unknown as number\n");
    // Four escapes in three files: one short of a cluster.
    assert_eq!(findings(td.path(), "suppression-cluster"), []);
    write(
        td.path(),
        "src/b.ts",
        "import * as store from './store'\n\nexport function b() {\n  // @ts-ignore\n  return [store.open().all(), (store.open as any)()]\n}\n",
    );
    let notes = [
        "src/a.ts:4 `@ts-ignore`",
        "src/b.ts:4 `@ts-ignore`",
        "src/b.ts:5 `as any`",
        "src/c.ts:3 `as unknown as`",
        "src/store.ts:5 `as any`",
    ];
    assert_eq!(findings(td.path(), "suppression-cluster"), [("src/store.ts".to_string(), 1, notes.map(String::from).to_vec())]);
}

#[test]
fn leaky_seam_joins_the_return_with_each_mutating_caller() {
    let td = TempDir::new().unwrap();
    package(td.path(), &["registry", "a", "b"]);
    write(
        td.path(),
        "src/registry.ts",
        "const handlers = new Map<string, () => void>()\n\nexport function getHandlers(fresh: boolean) {\n  if (fresh) return handlers\n  return handlers\n}\n",
    );
    // Callers that only read leave the seam intact.
    write(
        td.path(),
        "src/b.ts",
        "import { getHandlers } from './registry'\n\nexport function b() {\n  return getHandlers(false).get('x')\n}\n",
    );
    write(td.path(), "src/a.ts", "import { getHandlers } from './registry'\n\nexport function a() {\n  return getHandlers(true).size\n}\n");
    assert_eq!(findings(td.path(), "leaky-seam"), []);
    write(
        td.path(),
        "src/a.ts",
        "import { getHandlers } from './registry'\n\nexport function a() {\n  const all = getHandlers(true)\n  all.delete('x')\n}\n",
    );
    write(td.path(), "src/b.ts", "import { getHandlers } from './registry'\n\nexport function b() {\n  getHandlers(false).clear()\n}\n");
    let notes =
        ["src/registry.ts:5 also returns `handlers`", "src/a.ts:5 changes it through `delete`", "src/b.ts:4 changes it through `clear`"];
    assert_eq!(findings(td.path(), "leaky-seam"), [("src/registry.ts".to_string(), 4, notes.map(String::from).to_vec())]);
}

#[test]
fn optional_spread_ritual_lists_all_contributing_files_in_count_then_path_order() {
    let spreads = |n: usize| {
        let lines: Vec<String> = (0..n).map(|i| format!("    ...(p{i} !== undefined ? {{ p{i} }} : {{}}),")).collect();
        let params: Vec<String> = (0..n).map(|i| format!("p{i}?: string")).collect();
        format!("export function build({}) {{\n  return {{\n{}\n  }}\n}}\n", params.join(", "), lines.join("\n"))
    };
    let td = TempDir::new().unwrap();
    let names = ["a", "b", "c", "d", "e", "f"];
    package(td.path(), &names);
    for (name, count) in names.iter().zip([2, 6, 3, 5, 1, 4]) {
        write(td.path(), &format!("src/{name}.ts"), &spreads(count));
    }
    write(td.path(), ".slopzero.toml", "[rules]\n\"optional-spread-ritual\" = { max = 22 }\n");
    assert_eq!(findings(td.path(), "optional-spread-ritual"), []);
    write(td.path(), "src/e.ts", &spreads(2));
    let notes =
        ["src/b.ts:3 6 here", "src/d.ts:3 5 here", "src/f.ts:3 4 here", "src/c.ts:3 3 here", "src/a.ts:3 2 here", "src/e.ts:3 2 here"];
    assert_eq!(findings(td.path(), "optional-spread-ritual"), [("src/b.ts".to_string(), 3, notes.map(String::from).to_vec())]);
}

#[test]
fn deps_bag_reads_body_destructuring_and_its_limit() {
    let td = TempDir::new().unwrap();
    let source = "import { a, b, c, d } from '@acme/services'\n\nexport function run(deps?: { a?: unknown; b?: unknown; c?: unknown; d?: unknown }) {\n  const { a: x = a, b: y = b } = deps ?? {}\n  const { c: z = c } = deps!\n  return [x, y, z, deps?.d ?? d]\n}\n";
    write(td.path(), "src/run.ts", source);
    assert_eq!(findings(td.path(), "deps-bag"), []);
    write(td.path(), ".slopzero.toml", "[rules]\n\"deps-bag\" = { max = 3 }\n");
    let notes = [
        "src/run.ts:4 `deps.a` defaulted",
        "src/run.ts:4 `deps.b` defaulted",
        "src/run.ts:5 `deps.c` defaulted",
        "src/run.ts:6 `deps.d` defaulted",
    ];
    assert_eq!(findings(td.path(), "deps-bag"), [("src/run.ts".to_string(), 3, notes.map(String::from).to_vec())]);
}
