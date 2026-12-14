//! End-to-end integration tests for `--study publication` (Async Queue-Take vs
//! Publication-Barrier Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

// ---------------------------------------------------------------------------
// 4-File Vitest-Shape Fixtures (Parent, Partial Fixes, Complete Fix)
// ---------------------------------------------------------------------------

const BARE_MOCKER_BROKEN: &str = r#"
export interface PendingMock {
  rawId: string
  importer: string
  factory: () => unknown
}

interface MockEntry {
  url: string
  id: string
  factory: () => unknown
}

class MockRegistry {
  private byUrl = new Map<string, MockEntry>()
  private byId = new Map<string, MockEntry>()

  register(_type: string, url: string, id: string, factory: () => unknown) {
    const entry = { url, id, factory }
    this.byUrl.set(url, entry)
    this.byId.set(id, entry)
  }

  get(url: string) {
    return this.byUrl.get(url)
  }

  getById(id: string) {
    return this.byId.get(id)
  }
}

async function resolvePending(item: PendingMock): Promise<MockEntry> {
  return { url: item.rawId, id: item.rawId, factory: item.factory }
}

export class BareModuleMocker {
  public queue: PendingMock[] = []
  private registry = new MockRegistry()

  protected getRegistry() {
    return this.registry
  }

  public async resolveMocks() {
    if (!this.queue.length) {
      return
    }
    const batch = this.queue
    this.queue = []
    const resolved = await Promise.all(batch.map(resolvePending))
    for (const { url, id, factory } of resolved) {
      this.getRegistry().register('manual', url, id, factory)
    }
  }

  public getByUrl(url: string) {
    const reg = this.getRegistry()
    return reg.get(url)
  }

  public getById(id: string) {
    const reg = this.getRegistry()
    return reg.getById(id)
  }
}
"#;

const BARE_MOCKER_FIXED: &str = r#"
export interface PendingMock {
  rawId: string
  importer: string
  factory: () => unknown
}

interface MockEntry {
  url: string
  id: string
  factory: () => unknown
}

class MockRegistry {
  private byUrl = new Map<string, MockEntry>()
  private byId = new Map<string, MockEntry>()

  register(_type: string, url: string, id: string, factory: () => unknown) {
    const entry = { url, id, factory }
    this.byUrl.set(url, entry)
    this.byId.set(id, entry)
  }

  get(url: string) {
    return this.byUrl.get(url)
  }

  getById(id: string) {
    return this.byId.get(id)
  }
}

async function resolvePending(item: PendingMock): Promise<MockEntry> {
  return { url: item.rawId, id: item.rawId, factory: item.factory }
}

export class BareModuleMocker {
  public queue: PendingMock[] = []
  public resolvingPromise: Promise<void> | undefined
  private registry = new MockRegistry()

  protected getRegistry() {
    return this.registry
  }

  public async resolveMocks() {
    if (this.queue.length) {
      const batch = this.queue
      this.queue = []
      const promise = this._resolveBatch(batch, this.resolvingPromise).finally(() => {
        if (this.resolvingPromise === promise) {
          this.resolvingPromise = undefined
        }
      })
      this.resolvingPromise = promise
    }
    await this.resolvingPromise
  }

  private async _resolveBatch(batch: PendingMock[], previous?: Promise<void>) {
    if (previous) {
      await previous
    }
    const resolved = await Promise.all(batch.map(resolvePending))
    for (const { url, id, factory } of resolved) {
      this.getRegistry().register('manual', url, id, factory)
    }
  }

  public getByUrl(url: string) {
    const reg = this.getRegistry()
    return reg.get(url)
  }

  public getById(id: string) {
    const reg = this.getRegistry()
    return reg.getById(id)
  }
}
"#;

const MODULE_MOCKER_SUBCLASS: &str = r#"
import { BareModuleMocker } from './bareModuleMocker'

export class ModuleMocker extends BareModuleMocker {
  public async wrapDynamicImport(id: string, _importer: string, _imported: string[]): Promise<unknown> {
    const mock = this.getById(id)
    if (!mock) {
      return
    }
    return mock.factory()
  }
}
"#;

const MODULE_RUNNER_BASE: &str = r#"
import type { ModuleMocker } from './moduleMocker'

export interface Transport {
  invoke(method: string, args: unknown[]): Promise<{ id: string; deps: string[]; code: string }>
}

export class ModuleRunner {
  constructor(
    protected readonly mocker: ModuleMocker,
    protected readonly transport: Transport,
  ) {}

  public async fetchModule(url: string, importer?: string): Promise<unknown> {
    const fetched = await this.transport.invoke('fetchModule', [url, importer])
    const mocked = await this.mocker.wrapDynamicImport(fetched.id, url, fetched.deps)
    if (mocked) {
      return mocked
    }
    return fetched.code
  }
}
"#;

const CALLER_BROKEN: &str = r#"
import { ModuleRunner } from './moduleRunner'

export class VitestModuleRunner extends ModuleRunner {
  private cache = new Map<string, unknown>()

  public async loadModule(url: string, importer?: string): Promise<unknown> {
    const cached = this.cache.get(url)
    if (this.mocker.queue.length) {
      await this.mocker.resolveMocks()
    }
    if (!cached) {
      const mock = this.mocker.getByUrl(url)
      if (mock) {
        return mock.factory()
      }
    }
    return super.fetchModule(url, importer)
  }
}
"#;

const CALLER_FIXED: &str = r#"
import { ModuleRunner } from './moduleRunner'

export class VitestModuleRunner extends ModuleRunner {
  private cache = new Map<string, unknown>()

  public async loadModule(url: string, importer?: string): Promise<unknown> {
    const cached = this.cache.get(url)
    if (this.mocker.queue.length || this.mocker.resolvingPromise) {
      await this.mocker.resolveMocks()
    }
    if (!cached) {
      const mock = this.mocker.getByUrl(url)
      if (mock) {
        return mock.factory()
      }
    }
    return super.fetchModule(url, importer)
  }
}
"#;

// ---------------------------------------------------------------------------
// Renamed & Moved Variant (Zero Identifier Overlap)
// ---------------------------------------------------------------------------

const RENAMED_COORDINATOR_BROKEN: &str = r#"
export interface WorkItem {
  specifier: string
  payload: () => string
}

async function hydrate(item: WorkItem): Promise<{ key: string; canonical: string; value: () => string }> {
  return { key: item.specifier, canonical: item.specifier, value: item.payload }
}

export class AssetCatalogue {
  public staged: WorkItem[] = []
  private table = new Map<string, () => string>()

  public async flushStaged() {
    if (this.staged.length === 0) {
      return
    }
    const items = [...this.staged]
    this.staged.length = 0
    const ready = await Promise.all(items.map(hydrate))
    for (const entry of ready) {
      this.table.set(entry.key, entry.value)
    }
  }

  public lookupDirect(key: string) {
    return this.table.get(key)
  }

  public lookupCanonical(canonical: string) {
    return this.table.get(canonical)
  }
}
"#;

const RENAMED_COORDINATOR_FIXED: &str = r#"
export interface WorkItem {
  specifier: string
  payload: () => string
}

async function hydrate(item: WorkItem): Promise<{ key: string; canonical: string; value: () => string }> {
  return { key: item.specifier, canonical: item.specifier, value: item.payload }
}

export class AssetCatalogue {
  public staged: WorkItem[] = []
  public activeFlush: Promise<void> | undefined
  private table = new Map<string, () => string>()

  public async flushStaged() {
    while (this.activeFlush) {
      await this.activeFlush
    }
    if (this.staged.length === 0) {
      return
    }
    const items = this.staged.splice(0)
    const work = (async () => {
      const ready = await Promise.all(items.map(hydrate))
      for (const entry of ready) {
        this.table.set(entry.key, entry.value)
      }
    })()
    this.activeFlush = work
    try {
      await work
    } finally {
      if (this.activeFlush === work) {
        this.activeFlush = undefined
      }
    }
  }

  public lookupDirect(key: string) {
    return this.table.get(key)
  }

  public lookupCanonical(canonical: string) {
    return this.table.get(canonical)
  }
}
"#;

const RENAMED_CALLER_BROKEN: &str = r#"
import type { AssetCatalogue } from '../core/catalogue'

export async function loadAsset(
  catalogue: AssetCatalogue,
  rpc: { fetchRaw: (k: string) => Promise<{ canonical: string; raw: string }> },
  key: string,
): Promise<string> {
  if (catalogue.staged.length > 0) {
    await catalogue.flushStaged()
  }
  const hit = catalogue.lookupDirect(key)
  if (hit) {
    return hit()
  }
  const fetched = await rpc.fetchRaw(key)
  const late = catalogue.lookupCanonical(fetched.canonical)
  if (late) {
    return late()
  }
  return fetched.raw
}
"#;

const RENAMED_CALLER_FIXED: &str = r#"
import type { AssetCatalogue } from '../core/catalogue'

export async function loadAsset(
  catalogue: AssetCatalogue,
  rpc: { fetchRaw: (k: string) => Promise<{ canonical: string; raw: string }> },
  key: string,
): Promise<string> {
  if (catalogue.staged.length > 0 || catalogue.activeFlush !== undefined) {
    await catalogue.flushStaged()
  }
  const hit = catalogue.lookupDirect(key)
  if (hit) {
    return hit()
  }
  const fetched = await rpc.fetchRaw(key)
  const late = catalogue.lookupCanonical(fetched.canonical)
  if (late) {
    return late()
  }
  return fetched.raw
}
"#;

// ---------------------------------------------------------------------------
// Controls: Best-Effort Cache, Direct Fallback, Unknown Rejection, Ambiguous
// ---------------------------------------------------------------------------

const BEST_EFFORT_CACHE_ONLY: &str = r#"
async function build(k: string): Promise<[string, string]> {
  return [k, k.toUpperCase()]
}

export class BestEffortCache {
  public pending: string[] = []
  private store = new Map<string, string>()

  public async warmup() {
    if (!this.pending.length) return
    const batch = this.pending.splice(0)
    const pairs = await Promise.all(batch.map(build))
    for (const [k, v] of pairs) {
      this.store.set(k, v)
    }
  }

  public peek(key: string) {
    return this.store.get(key)
  }

  public async readBestEffort(key: string) {
    if (this.pending.length) {
      await this.warmup()
    }
    return this.peek(key)
  }
}
"#;

const UNKNOWN_REJECTION_RECOVERY: &str = r#"
async function prepare(k: string): Promise<[string, string]> {
  return [k, k]
}

export class SwallowingLoader {
  public queue: string[] = []
  private entries = new Map<string, string>()

  public async flush() {
    if (!this.queue.length) return
    const batch = this.queue.splice(0)
    try {
      const pairs = await Promise.all(batch.map(prepare))
      for (const [k, v] of pairs) {
        this.entries.set(k, v)
      }
    } catch (_err) {
      // Swallows error with unknown recovery semantics.
    }
  }

  public get(key: string) {
    return this.entries.get(key)
  }

  public async load(key: string, origin: (k: string) => Promise<string>) {
    if (this.queue.length) {
      await this.flush()
    }
    const hit = this.get(key)
    if (hit) return hit
    return await origin(key)
  }
}
"#;

const UNCHAINED_TWO_BATCH_OVERWRITE: &str = r#"
async function prepare(k: string): Promise<[string, string]> {
  return [k, k]
}

export class UnchainedBarrierMocker {
  public queue: string[] = []
  public inFlight: Promise<void> | undefined
  private map = new Map<string, string>()

  public async flush() {
    if (this.queue.length) {
      const batch = this.queue
      this.queue = []
      const p = this._run(batch).finally(() => {
        if (this.inFlight === p) {
          this.inFlight = undefined
        }
      })
      this.inFlight = p
    }
    await this.inFlight
  }

  private async _run(batch: string[]) {
    const pairs = await Promise.all(batch.map(prepare))
    for (const [k, v] of pairs) {
      this.map.set(k, v)
    }
  }

  public find(k: string) {
    return this.map.get(k)
  }

  public async read(k: string, fetchOrigin: (k: string) => Promise<string>) {
    if (this.queue.length || this.inFlight) {
      await this.flush()
    }
    const found = this.find(k)
    if (found) return found
    const raw = await fetchOrigin(k)
    const late = this.find(k)
    return late ?? raw
  }
}
"#;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn metric<'a>(case: &'a Value, key: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|pair| pair[0] == key)
        .unwrap_or_else(|| panic!("missing metric `{key}` in {case}"))[1]
        .as_str()
        .unwrap()
}

fn strip_timings(mut v: Value) -> Value {
    v["analysis_ms"] = serde_json::json!(0);
    v["study_ms"] = serde_json::json!(0);
    v
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn write_four_file_vitest_fixture(root: &Path, bare_mocker: &str, caller: &str) {
    write(root, "package.json", r#"{"name":"vitest-shape","private":true,"type":"module"}"#);
    write(root, "src/runtime/bareModuleMocker.ts", bare_mocker);
    write(root, "src/runtime/moduleMocker.ts", MODULE_MOCKER_SUBCLASS);
    write(root, "src/runtime/moduleRunner.ts", MODULE_RUNNER_BASE);
    write(root, "src/runtime/startVitestModuleRunner.ts", caller);
}

fn run_slopzero_with_threads(dir: &Path, args: &[&str], threads: &str) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_slopzero")).current_dir(dir).env("RAYON_NUM_THREADS", threads).args(args).output().unwrap();
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[test]
fn vitest_four_file_matrix_proves_parent_both_partial_fixes_and_complete_fix() {
    // 1. Parent (broken caller + broken callee) -> 8/12 final misses, 4/12 fallback recoveries.
    let td_parent = TempDir::new().unwrap();
    write_four_file_vitest_fixture(td_parent.path(), BARE_MOCKER_BROKEN, CALLER_BROKEN);
    let out = slopzero(td_parent.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let rep: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(rep["study"], "publication");
    let cases = rep["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "cases: {cases:?}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(c["headline"], "The second import can read the original module while its mock is still being registered.");
    assert!(c["interactive"].is_null(), "Astra Round 8 cards use interactive: None");
    assert_eq!(metric(c, "Final lookup misses"), "8/12");
    assert_eq!(metric(c, "Primary lookup misses"), "12/12");
    assert_eq!(metric(c, "Fallback recoveries"), "4/12");
    assert_eq!(metric(c, "Serial controls"), "12/12 clean");
    assert_eq!(metric(c, "Empty-queue controls"), "12/12 clean");
    assert!(c["sites"].as_array().unwrap().len() >= 6, "expected sites across all 4 files: {}", c["sites"]);

    // 2. Partial fix A (fixed caller + broken callee) -> STILL 8/12 final misses!
    let td_caller_only = TempDir::new().unwrap();
    write_four_file_vitest_fixture(td_caller_only.path(), BARE_MOCKER_BROKEN, CALLER_FIXED);
    let out_co = slopzero(td_caller_only.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_co), 0);
    let rep_co: Value = serde_json::from_slice(&out_co.stdout).unwrap();
    let c_co = &rep_co["cases"][0];
    assert_eq!(c_co["status"], "witness");
    assert_eq!(metric(c_co, "Final lookup misses"), "8/12");
    assert_eq!(metric(c_co, "Fallback recoveries"), "4/12");
    assert!(
        c_co["observations"].as_array().unwrap().iter().any(|o| o.as_str().unwrap().contains("Partial fix (caller-only)")),
        "observations: {}",
        c_co["observations"]
    );

    // 3. Partial fix B (broken caller + fixed callee) -> STILL 8/12 final misses!
    let td_callee_only = TempDir::new().unwrap();
    write_four_file_vitest_fixture(td_callee_only.path(), BARE_MOCKER_FIXED, CALLER_BROKEN);
    let out_ce = slopzero(td_callee_only.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_ce), 0);
    let rep_ce: Value = serde_json::from_slice(&out_ce.stdout).unwrap();
    let c_ce = &rep_ce["cases"][0];
    assert_eq!(c_ce["status"], "witness");
    assert_eq!(metric(c_ce, "Final lookup misses"), "8/12");
    assert_eq!(metric(c_ce, "Fallback recoveries"), "4/12");
    assert!(
        c_ce["observations"].as_array().unwrap().iter().any(|o| o.as_str().unwrap().contains("Partial fix (callee-only)")),
        "observations: {}",
        c_ce["observations"]
    );

    // 4. Complete fix (fixed caller + fixed callee) -> 0/12 final misses, ExhaustiveWithinScope!
    let td_fixed = TempDir::new().unwrap();
    write_four_file_vitest_fixture(td_fixed.path(), BARE_MOCKER_FIXED, CALLER_FIXED);
    let out_fix = slopzero(td_fixed.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_fix), 0);
    let rep_fix: Value = serde_json::from_slice(&out_fix.stdout).unwrap();
    let c_fix = &rep_fix["cases"][0];
    assert_eq!(c_fix["status"], "exhaustive_within_scope");
    assert_eq!(metric(c_fix, "Final lookup misses"), "0/12");
    assert_eq!(metric(c_fix, "Primary lookup misses"), "0/12");
    assert_eq!(metric(c_fix, "Fallback recoveries"), "0/12");
    assert_eq!(metric(c_fix, "Serial controls"), "12/12 clean");
    assert_eq!(metric(c_fix, "Empty-queue controls"), "12/12 clean");
}

#[test]
fn renamed_and_moved_variant_proves_zero_hardcoding() {
    // Broken renamed/moved variant (`length = 0` drain + inline fallback).
    let td_bad = TempDir::new().unwrap();
    write(td_bad.path(), "package.json", r#"{"name":"renamed-pub","private":true,"type":"module"}"#);
    write(td_bad.path(), "lib/core/catalogue.ts", RENAMED_COORDINATOR_BROKEN);
    write(td_bad.path(), "lib/app/loader.ts", RENAMED_CALLER_BROKEN);

    let out_bad = slopzero(td_bad.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_bad), 0);
    let rep_bad: Value = serde_json::from_slice(&out_bad.stdout).unwrap();
    let cases_bad = rep_bad["cases"].as_array().unwrap();
    assert_eq!(cases_bad.len(), 1, "cases: {cases_bad:?}");
    assert_eq!(cases_bad[0]["status"], "witness");
    assert_eq!(metric(&cases_bad[0], "Final lookup misses"), "8/12");
    assert_eq!(metric(&cases_bad[0], "Fallback recoveries"), "4/12");

    // Fixed renamed/moved variant (`splice(0)` + `while (activeFlush) await` + `try/finally`).
    let td_ok = TempDir::new().unwrap();
    write(td_ok.path(), "package.json", r#"{"name":"renamed-pub","private":true,"type":"module"}"#);
    write(td_ok.path(), "lib/core/catalogue.ts", RENAMED_COORDINATOR_FIXED);
    write(td_ok.path(), "lib/app/loader.ts", RENAMED_CALLER_FIXED);

    let out_ok = slopzero(td_ok.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_ok), 0);
    let rep_ok: Value = serde_json::from_slice(&out_ok.stdout).unwrap();
    let cases_ok = rep_ok["cases"].as_array().unwrap();
    assert_eq!(cases_ok.len(), 1, "cases: {cases_ok:?}");
    assert_eq!(cases_ok[0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&cases_ok[0], "Final lookup misses"), "0/12");
}

#[test]
fn best_effort_negative_control_unknown_rejection_and_two_batch_overwrite() {
    // 1. Intentional best-effort cache read (no fallback route) -> 0 cases.
    let td_neg = TempDir::new().unwrap();
    write(td_neg.path(), "package.json", r#"{"name":"best-effort","private":true,"type":"module"}"#);
    write(td_neg.path(), "src/cache.ts", BEST_EFFORT_CACHE_ONLY);
    let out_neg = slopzero(td_neg.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_neg), 0);
    let rep_neg: Value = serde_json::from_slice(&out_neg.stdout).unwrap();
    assert_eq!(rep_neg["cases"].as_array().unwrap().len(), 0);

    // 2. Swallowed rejection recovery -> explicit Unknown.
    let td_unk = TempDir::new().unwrap();
    write(td_unk.path(), "package.json", r#"{"name":"unk-reject","private":true,"type":"module"}"#);
    write(td_unk.path(), "src/loader.ts", UNKNOWN_REJECTION_RECOVERY);
    let out_unk = slopzero(td_unk.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_unk), 0);
    let rep_unk: Value = serde_json::from_slice(&out_unk.stdout).unwrap();
    let c_unk = &rep_unk["cases"][0];
    assert_eq!(c_unk["status"], "unknown");
    assert!(c_unk["unknown_reason"].as_str().unwrap().contains("rejection recovery"));

    // 3. Unchained 2-batch barrier overwrite -> caught by 2-batch BFS explorer!
    let td_2b = TempDir::new().unwrap();
    write(td_2b.path(), "package.json", r#"{"name":"two-batch","private":true,"type":"module"}"#);
    write(td_2b.path(), "src/unchained.ts", UNCHAINED_TWO_BATCH_OVERWRITE);
    let out_2b = slopzero(td_2b.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_2b), 0);
    let rep_2b: Value = serde_json::from_slice(&out_2b.stdout).unwrap();
    let c_2b = &rep_2b["cases"][0];
    assert_eq!(c_2b["status"], "witness");
    assert!(c_2b["input"].as_str().unwrap().contains("2-batch barrier overwrite"), "input: {}", c_2b["input"]);

    // 4. Direct fallback without a second lookup -> 12/12 final misses, 0/12 fallback recoveries.
    let td_direct = TempDir::new().unwrap();
    write(td_direct.path(), "package.json", r#"{"name":"direct-fb","private":true,"type":"module"}"#);
    write(
        td_direct.path(),
        "src/direct.ts",
        r#"
async function prepare(k: string): Promise<[string, string]> {
  return [k, k]
}

export class DirectRegistry {
  public pending: string[] = []
  private map = new Map<string, string>()

  public async drain() {
    if (!this.pending.length) return
    const batch = this.pending.splice(0)
    const entries = await Promise.all(batch.map(prepare))
    for (const [k, v] of entries) {
      this.map.set(k, v)
    }
  }

  public hasPending() {
    return this.pending.length > 0
  }

  public get(k: string) {
    return this.map.get(k)
  }

  public async resolve(k: string, loadOrigin: (k: string) => Promise<string>) {
    if (this.hasPending()) {
      await this.drain()
    }
    const found = this.get(k)
    if (found) return found
    return await loadOrigin(k)
  }
}
"#,
    );
    let out_dir = slopzero(td_direct.path(), &["--study", "publication", "--format", "json"]);
    assert_eq!(code(&out_dir), 0);
    let rep_dir: Value = serde_json::from_slice(&out_dir.stdout).unwrap();
    let c_dir = &rep_dir["cases"][0];
    assert_eq!(c_dir["status"], "witness");
    assert_eq!(metric(c_dir, "Final lookup misses"), "12/12");
    assert_eq!(metric(c_dir, "Fallback recoveries"), "0/12");
}

#[test]
fn diff_contrast_formats_round_trip_and_thread_determinism() {
    let td = repo(&[
        ("package.json", r#"{"name":"vitest-diff","private":true,"type":"module"}"#),
        ("src/runtime/bareModuleMocker.ts", BARE_MOCKER_BROKEN),
        ("src/runtime/moduleMocker.ts", MODULE_MOCKER_SUBCLASS),
        ("src/runtime/moduleRunner.ts", MODULE_RUNNER_BASE),
        ("src/runtime/startVitestModuleRunner.ts", CALLER_BROKEN),
    ]);
    write(td.path(), "src/runtime/bareModuleMocker.ts", BARE_MOCKER_FIXED);
    write(td.path(), "src/runtime/startVitestModuleRunner.ts", CALLER_FIXED);
    commit(td.path(), "add shared publication barrier");

    // Broken base -> fixed head: resolved!
    let res_out = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "publication", "--format", "json"]);
    assert_eq!(code(&res_out), 0, "stderr: {}", String::from_utf8_lossy(&res_out.stderr));
    let j_res: Value = serde_json::from_slice(&res_out.stdout).unwrap();
    let c_res = &j_res["cases"][0];
    assert_eq!(c_res["status"], "exhaustive_within_scope");
    let contrast_res = metric(c_res, "Diff contrast");
    assert!(contrast_res.starts_with("resolved:") && contrast_res.contains("8/12 to 0/12"), "{contrast_res}");

    // Reverse diff (fixed base -> broken head): regression!
    let reg_out = slopzero(td.path(), &["--diff", "HEAD..HEAD~1", "--study", "publication", "--format", "json"]);
    assert_eq!(code(&reg_out), 0, "stderr: {}", String::from_utf8_lossy(&reg_out.stderr));
    let j_reg: Value = serde_json::from_slice(&reg_out.stdout).unwrap();
    let c_reg = &j_reg["cases"][0];
    assert_eq!(c_reg["status"], "witness");
    let contrast_reg = metric(c_reg, "Diff contrast");
    assert!(contrast_reg.starts_with("regression:") && contrast_reg.contains("0/12 to 8/12"), "{contrast_reg}");

    // Text / JSON / HTML / compact HTML round-trip on the broken state (`HEAD~1` via temp dir).
    let td_fmt = TempDir::new().unwrap();
    write_four_file_vitest_fixture(td_fmt.path(), BARE_MOCKER_BROKEN, CALLER_BROKEN);

    let txt_out = slopzero(td_fmt.path(), &["--study", "publication", "--format", "text"]);
    assert_eq!(code(&txt_out), 0);
    let txt = String::from_utf8(txt_out.stdout).unwrap();
    assert!(txt.contains("[publication]"), "{txt}");
    assert!(txt.contains("The second import can read the original module while its mock is still being registered."), "{txt}");
    assert!(txt.contains("Final lookup misses: 8/12"), "{txt}");

    let j1 = run_slopzero_with_threads(td_fmt.path(), &["--study", "publication", "--format", "json"], "1");
    let j4 = run_slopzero_with_threads(td_fmt.path(), &["--study", "publication", "--format", "json"], "4");
    assert_eq!(strip_timings(j1.clone()), strip_timings(j4));

    let html_out = slopzero(td_fmt.path(), &["--study", "publication", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildCard"));
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str(embedded).unwrap()), strip_timings(j1.clone()));

    let compact_out = slopzero(td_fmt.path(), &["--study", "publication", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1));

    // Included inside `--study all`.
    let all_out = slopzero(td_fmt.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "publication"),
        "expected publication case inside --study all"
    );
}
