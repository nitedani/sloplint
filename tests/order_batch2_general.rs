#[path = "support/mod.rs"]
mod cli;
#[path = "support/variant.rs"]
mod variant;

use variant::{Variants, assert_variant_survival};

// Run every layout in the shared variant gate with both worker counts.
mod support {
    pub use crate::cli::{rules, write};

    pub fn json(dir: &std::path::Path, args: &[&str]) -> (i32, serde_json::Value) {
        let run = |threads: &str| {
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_slopzero"))
                .current_dir(dir)
                .env("RAYON_NUM_THREADS", threads)
                .args(args)
                .args(["--format", "json"])
                .output()
                .unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            (crate::cli::code(&out), serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap())
        };
        let (exit, one) = run("1");
        let (parallel_exit, four) = run("4");
        assert_eq!(exit, parallel_exit);
        assert_eq!(one["findings"], four["findings"]);
        (exit, one)
    }
}

const PUBLICATION: &str = "async-publication-barrier-race";
const REMOVAL: &str = "stale-handle-removal-notify";
const DRAIN: &str = "stream-premature-write-before-drain";

const CATALOG: &str = r#"
export class Catalog {
  pending: Promise<string>[] = []
  table = new Map<string, string>()
  async publish() {
    const work = this.pending.splice(0)
    const keys = await Promise.all(work)
    for (const key of keys) this.table.set(key, key)
  }
  async load(key: string, origin: (key: string) => Promise<string>) {
    if (this.pending.length) await this.publish()
    const hit = this.table.get(key)
    if (hit) return hit
    return origin(key)
  }
}
"#;

const POOL: &str = r#"
export function pool(send: (event: string, handle: object) => void) {
  const slots = new Map<string, { key: string }>()
  function acquire(key: string) {
    let item = slots.get(key)
    if (!item) {
      item = { key }
      slots.set(key, item)
      send('open', item)
    }
    return item
  }
  function release(item: { key: string }) {
    const current = slots.get(item.key)
    if (current) {
      slots.delete(item.key)
      send('close', item)
    }
  }
  return { acquire, release }
}
"#;

const PIPE: &str = r#"
export async function pipe(input: AsyncIterable<Uint8Array>, out: Writable) {
  for await (const chunk of input) {
    out.write(chunk)
  }
  out.end()
}
"#;

#[test]
fn publication_survives_extracted_registry_update() {
    let renamed = CATALOG.replace("Catalog", "Index").replace("pending", "worklist").replace("publish", "commit").replace("table", "data");
    let caller = CATALOG.replace("this.table.set(key, key)", "put(this.table, key)");
    let fixed = CATALOG
        .replace("this.pending.splice(0)", "this.pending.slice()")
        .replace("this.table.set(key, key)", "this.table.set(key, key)\n    this.pending = this.pending.slice(work.length)");
    assert_variant_survival(
        PUBLICATION,
        Variants {
            inline: CATALOG,
            alpha_renamed: &renamed,
            helper_name: "put",
            helper: "function put(map: Map<string, string>, k: string) { map.set(k, k) }",
            caller: &caller,
            hardened: &fixed,
        },
    );
}

#[test]
fn removal_survives_extracted_effects() {
    let renamed = POOL.replace("pool", "sessions").replace("slots", "handles").replace("key", "slot").replace("release", "revoke");
    let caller = POOL.replace("slots.delete(item.key)", "erase(slots, item)");
    let fixed = POOL.replace("if (current)", "if (current === item)");
    assert_variant_survival(
        REMOVAL,
        Variants {
            inline: POOL,
            alpha_renamed: &renamed,
            helper_name: "erase",
            helper: "function erase(map: Map<string, object>, handle: { key: string }) { map.delete(handle.key) }",
            caller: &caller,
            hardened: &fixed,
        },
    );
}

#[test]
fn drain_survives_extracted_write() {
    let renamed = PIPE.replace("pipe", "transfer").replace("out", "channel").replace("chunk", "bytes");
    let caller = PIPE.replace("out.write(chunk)", "send(out, chunk)");
    let fixed = format!(
        "import {{ once }} from 'node:events'\n{}",
        PIPE.replace("out.write(chunk)", "if (!out.write(chunk)) await once(out, 'drain')")
    );
    assert_variant_survival(
        DRAIN,
        Variants {
            inline: PIPE,
            alpha_renamed: &renamed,
            helper_name: "send",
            helper: "function send(sink: Writable, data: Uint8Array) { return sink.write(data) }",
            caller: &caller,
            hardened: &fixed,
        },
    );
}

#[test]
fn all_sites_survive_in_one_scan() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..67 {
        support::write(dir.path(), &format!("src/site{i}.ts"), &format!("{CATALOG}{POOL}{PIPE}"));
    }
    let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
    for rule in [PUBLICATION, REMOVAL, DRAIN] {
        let mut paths: Vec<_> =
            report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == rule).map(|f| f["path"].as_str().unwrap()).collect();
        assert_eq!(paths.len(), 67, "{rule}");
        paths.sort_unstable();
        paths.dedup();
        assert_eq!(paths.len(), 67, "{rule}");
    }
}

#[test]
fn drain_wait_must_cover_the_refusal_on_the_written_instance() {
    for (response, expected) in
        [("if (!ok) await ready(out)", 0), ("if (ok) await ready(out)", 1), ("if (!ok) await ready(other)", 1), ("if (!ok) ready(out)", 1)]
    {
        let dir = tempfile::tempdir().unwrap();
        support::write(
            dir.path(),
            "src/service.ts",
            "import { once } from 'node:events'\nexport function wait(s: Writable) { return once(s, 'drain') }",
        );
        support::write(dir.path(), "src/index.ts", "export { wait as service } from './service.js'");
        let source = PIPE
            .replace("out: Writable", "out: Writable, other: Writable")
            .replace("out.write(chunk)", &format!("const ok = out.write(chunk); {response}"));
        support::write(dir.path(), "src/main.ts", &format!("import {{ service as ready }} from './index.js'\n{source}"));
        let (_, report) = support::json(dir.path(), &["--fail-on", "none"]);
        let found = support::rules(&report);
        let study = cli::run_proof_study(dir.path(), "drain", None);
        let status = if expected == 0 { "exhaustive_within_scope" } else { "witness" };
        assert_eq!(study["cases"][0]["status"], status, "{response}: {study}");
        assert_eq!(found.iter().filter(|id| *id == DRAIN).count(), expected, "{response}: {found:?}");
    }
}
