mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::tempdir;

fn findings(root: &std::path::Path, rules: &[&str]) -> Vec<Value> {
    let mut args = vec!["--fail-on", "none"];
    for rule in rules {
        args.extend(["--only", rule]);
    }
    let (exit, report) = json(root, &args);
    assert_eq!(exit, 0);
    report["findings"].as_array().unwrap().clone()
}

#[test]
fn package_cycle_uses_the_first_crossing_and_witnesses_the_shortest_cycle() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(root, "package.json", r#"{"workspaces":["packages/*"]}"#);
    for pkg in ["a", "b", "c", "d"] {
        write(root, &format!("packages/{pkg}/package.json"), &format!(r#"{{"name":"{pkg}","main":"index.ts"}}"#));
    }
    write(root, "packages/a/index.ts", "import 'b';");
    write(root, "packages/b/index.ts", "import 'c';");
    write(root, "packages/c/index.ts", "import 'a';\nimport 'b';");
    write(root, "packages/c/example.test.ts", "import 'd';");
    write(root, "packages/d/index.ts", "import 'c';");
    let found = findings(root, &["package-cycle"]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["path"], "packages/a/index.ts");
    assert_eq!(found[0]["measure"], 3);
    let witness = found[0]["witness"].as_array().unwrap();
    assert_eq!(witness.len(), 2);
    assert_eq!(witness[0]["path"], "packages/b/index.ts");
    assert_eq!(witness[1]["path"], "packages/c/index.ts");
}

const ADAPTER: &str = r#"
export function deliver(count: number) {
    const total = count * 2;
    if (total > 5) return total + 1;
    const remainder = total % 3;
    return remainder - count;
}
"#;

#[test]
fn adapter_packages_pair_by_name_even_when_their_source_directories_differ() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(root, "package.json", r#"{"workspaces":["first/*","second/*"]}"#);
    write(root, "first/alpha/package.json", r#"{"name":"@scope/alpha"}"#);
    write(root, "second/beta/package.json", r#"{"name":"@scope/beta"}"#);
    for action in ["ask", "interrupt", "resume"] {
        write(root, &format!("first/alpha/src/alpha-{action}.ts"), ADAPTER);
        write(root, &format!("second/beta/lib/beta-{action}.ts"), ADAPTER);
    }
    let found = findings(root, &["sibling-adapter-clone"]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["measure"], 3);
    assert!(found[0]["witness"].as_array().unwrap().iter().all(|w| w["note"].as_str().unwrap().contains("100%")));
    write(root, "second/beta/lib/beta-resume.ts", "export const entries = { a: 1, b: 2, c: 3 };");
    assert!(findings(root, &["sibling-adapter-clone"]).is_empty());
}

#[test]
fn linked_signatures_and_fetch_options_preserve_abort_signals() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(root, "transport.ts", "export async function collect(url: string, signal?: AbortSignal) { return fetch(url, { signal }); }");
    write(root, "public.ts", "export { collect as request } from './transport';");
    write(
        root,
        "caller.ts",
        r#"import { request } from './public';
export async function broken(url: string, cancellation: AbortSignal) {
    await request(url);
    return fetch(url, { signal: undefined });
}
export async function forwarded(url: string, opts: { signal: AbortSignal }) {
    const next = opts.signal;
    await request(url, next);
    return fetch(url, { ...opts });
}
"#,
    );
    let found = findings(root, &["missing-abort-propagation"]);
    assert_eq!(found.len(), 2);
    assert!(found.iter().all(|f| f["path"] == "caller.ts"));
    assert_eq!(found[0]["span"]["line"], 3);
    assert_eq!(found[1]["span"]["line"], 4);
}

fn module_body() -> String {
    let mut text = "function utility(value: number) { return value + 1; }\n".to_string();
    for family in ['a', 'b', 'c'] {
        text.push_str(&format!("let {family}State = 0;\n"));
        for member in 0..8 {
            text.push_str(&format!(
                "export function {family}{member}(input: number) {{\n    let value = utility(input) + {family}State;\n"
            ));
            for step in 1..24 {
                text.push_str(&format!("    value = (value + {step}) * 2;\n"));
            }
            text.push_str(&format!("    {family}State = value;\n    return value;\n}}\n"));
        }
    }
    text
}

#[test]
fn god_module_keeps_clusters_separate_when_everyone_calls_one_utility() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(root, "module.ts", &module_body());
    let found = findings(root, &["god-module", "low-cohesion-module"]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["rule"], "god-module");
    let witness = found[0]["witness"].as_array().unwrap();
    assert_eq!(witness.iter().filter(|w| w["note"].as_str().unwrap().starts_with("8 callables")).count(), 3);
    assert_eq!(witness.len(), 4);
    let padded = format!(
        "/*\n{}*/\n{}",
        "padding\n".repeat(650),
        module_body().lines().filter(|line| !line.contains("value = (value")).collect::<Vec<_>>().join("\n")
    );
    write(root, "short.ts", &padded);
    assert!(findings(root, &["god-module"]).iter().all(|f| f["path"] == "module.ts"));
}

#[test]
fn god_module_joins_calls_made_inside_callbacks() {
    let mut text = String::new();
    for family in ['a', 'b'] {
        for member in 0..13 {
            let next = match (family, member) {
                (_, 12) => "0".to_string(),
                ('a', 0) => "[input].map(() => b0(input))[0] + a1(input)".to_string(),
                _ => format!("{family}{}(input)", member + 1),
            };
            text.push_str(&format!("function {family}{member}(input: number): number {{\n    let value = input;\n"));
            for step in 1..24 {
                text.push_str(&format!("    value = (value + {step}) * 2;\n"));
            }
            text.push_str(&format!("    return value + {next};\n}}\n"));
        }
    }
    let repo = tempdir().unwrap();
    write(repo.path(), "module.ts", &text);
    assert!(findings(repo.path(), &["god-module"]).is_empty());
}

fn slice_body(second_call: &str) -> String {
    let mut text = String::new();
    for (name, input) in [("entry", "x"), ("align", "y"), ("scale", "z")] {
        text.push_str(&format!("{}function {name}(x: number, y: number, z: number) {{\n", if name == "entry" { "export " } else { "" }));
        for n in 1..=14 {
            text.push_str(&format!("    if ({input} === {n}) {input} += y + z;\n"));
        }
        let result = if name == "entry" { "align(x, y, z) + scale(z, x, y)" } else { "x + y + z" };
        text.push_str(&format!("    return {result};\n}}\n"));
    }
    text.push_str(second_call);
    text
}

#[test]
fn inlined_complexity_requires_helpers_with_one_call_site() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(root, "one.ts", &slice_body(""));
    write(root, "two.ts", &slice_body("\nalign(1, 2, 3);\n"));
    let found = findings(root, &["inlined-slice-complexity"]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["path"], "one.ts");
    assert_eq!(found[0]["measure"], 42);
    assert_eq!(found[0]["witness"].as_array().unwrap().len(), 3);
}

#[test]
fn read_modify_write_needs_the_same_key_and_an_intervening_call() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(
        root,
        "updates.ts",
        r#"
export async function update(key: string) {
    const state = await store.loadState(key);
    const changes = {...state, changed: true};
    await refresh();
    await audit();
    await count();
    await publish();
    await store.saveState((key), changes);
    await store.saveState(otherKey, changes);
}
export async function uninterrupted(key: string) {
    const state = await store.loadState(key);
    await store.saveState(key, state);
}
export async function serialized(key: string) {
    return lock.run(async () => transaction(async () => {
        const state = await store.loadState(key);
        await refresh();
        await store.saveState(key, state);
    }));
}
export async function updater(key: string) {
    const state = await store.loadState(key);
    await refresh();
    await store.updateState(key, () => state);
}
"#,
    );
    let found = findings(root, &["persisted-rmw-across-await"]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["measure"], 4);
    let lines: Vec<_> = found[0]["witness"].as_array().unwrap().iter().map(|w| w["span"]["line"].as_u64().unwrap()).collect();
    assert_eq!(lines, [3, 5, 6, 7, 8, 9]);
}

#[test]
fn check_and_act_matches_both_map_and_file_paths() {
    let repo = tempdir().unwrap();
    let root = repo.path();
    write(
        root,
        "cache.ts",
        r#"
const cache = new Map<string, number>();
const other = new Map<string, number>();
async function load() { return 1; }
export async function race(key: string) {
    if (!cache.has(key)) {
        const result = await load();
        other.set(key, result);
        cache.set(key, result);
    }
}
export async function files(path: string) {
    if (!fs.existsSync(path)) {
        await load();
        await fs.promises.writeFile(path, "new");
    }
}
export async function promiseCache(key: string) {
    if (!cache.has(key)) {
        const pending = load();
        await pause();
        cache.set(key, pending);
    }
}
export async function localCache(key: string) {
    const cache = new Map<string, number>();
    if (!cache.has(key)) cache.set(key, await load());
}
"#,
    );
    let found = findings(root, &["toctou-across-await"]);
    assert_eq!(found.len(), 2);
    assert!(found.iter().all(|f| f["witness"].as_array().unwrap().len() == 3));
}
