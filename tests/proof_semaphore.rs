//! End-to-end and library-level proof tests for `fragmented-permit-deadlock`
//! (Bounded Permit-Fragmentation Deadlock Prover for partitioned/multi-waiter semaphores).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const MUTABLE_HASH_MAP_TS: &str = r#"
export interface MutableHashMap<K, V> extends Iterable<[K, V]> {
  readonly backingMap: Map<K, V>
}

const MutableHashMapProto = {
  [Symbol.iterator](this: MutableHashMap<unknown, unknown>) {
    return this.backingMap[Symbol.iterator]()
  },
}

export const empty = <K, V>(): MutableHashMap<K, V> => {
  const self = Object.create(MutableHashMapProto)
  self.backingMap = new Map<K, V>()
  return self
}

export const get = <K, V>(self: MutableHashMap<K, V>, key: K): V | undefined => self.backingMap.get(key)

export const set = <K, V>(self: MutableHashMap<K, V>, key: K, value: V): void => {
  self.backingMap.set(key, value)
}

export const remove = <K, V>(self: MutableHashMap<K, V>, key: K): void => {
  self.backingMap.delete(key)
}
"#;

const EFFECT_SEMAPHORE_PARENT: &str = r#"
import * as MutableHashMap from "./MutableHashMap"

interface Waiter {
  permits: number
  readonly resume: () => void
}

declare const Effect: {
  void: unknown
  sync<A>(f: () => A): A
  ensuring<A>(self: A, finalizer: unknown): A
  async(register: (resume: (value: unknown) => void) => void): unknown
}

export const makeUnsafe = <K>(options: { readonly permits: number }) => {
  const totalPermits = options.permits
  let free = totalPermits
  const partitions = MutableHashMap.empty<K, Set<Waiter>>()
  let waitingPermits = 0
  let pendingPermits = 0
  let releasing = false
  let iterator = partitions[Symbol.iterator]()

  const releaseUnsafe = (n: number): void => {
    if (n <= 0) return
    if (waitingPermits === 0) {
      free = Math.min(totalPermits, free + n)
      return
    }
    pendingPermits += n
    if (!releasing) {
      releasing = true
      try {
        while (pendingPermits > 0 && waitingPermits > 0) {
          let step = iterator.next()
          if (step.done) {
            iterator = partitions[Symbol.iterator]()
            step = iterator.next()
            if (step.done) {
              break
            }
          }
          const waiter = step.value[1].values().next().value
          if (waiter === undefined) {
            continue
          }
          waiter.permits -= 1
          waitingPermits -= 1
          pendingPermits -= 1
          if (waiter.permits === 0) {
            waiter.resume()
          }
        }
      } finally {
        releasing = false
      }
    }
    if (pendingPermits > 0) {
      free = Math.min(totalPermits, free + pendingPermits)
      pendingPermits = 0
    }
  }

  const take = (key: K, n: number) => {
    if (n <= 0 || n > totalPermits) return Effect.void
    if (waitingPermits === 0 && free >= n) {
      free -= n
      return Effect.void
    }
    const needed = n - free
    free = 0
    waitingPermits += needed
    return Effect.async((resume) => {
      let set = MutableHashMap.get(partitions, key)
      if (set === undefined) {
        set = new Set<Waiter>()
        MutableHashMap.set(partitions, key, set)
      }
      const cleanup = () => {
        set!.delete(entry)
        if (set!.size === 0) {
          MutableHashMap.remove(partitions, key)
        }
      }
      const entry: Waiter = {
        permits: needed,
        resume: () => {
          cleanup()
          resume(Effect.void)
        },
      }
      set.add(entry)
    })
  }

  const withPermits = <A>(key: K, permits: number, effect: A): A => {
    take(key, permits)
    return Effect.ensuring(effect, Effect.sync(() => releaseUnsafe(permits)))
  }

  return { take, releaseUnsafe, withPermits }
}
"#;

const EFFECT_SEMAPHORE_FIX: &str = r#"
import * as MutableHashMap from "./MutableHashMap"

interface Waiter {
  permits: number
  readonly resume: () => void
}

declare const Effect: {
  void: unknown
  sync<A>(f: () => A): A
  ensuring<A>(self: A, finalizer: unknown): A
  async(register: (resume: (value: unknown) => void) => void): unknown
}

export const makeUnsafe = <K>(options: { readonly permits: number }) => {
  const totalPermits = options.permits
  let free = totalPermits
  const partitions = MutableHashMap.empty<K, Set<Waiter>>()
  let waitingPermits = 0
  let pendingPermits = 0
  let releasing = false
  let iterator = partitions[Symbol.iterator]()
  let partial: Waiter | undefined = undefined

  const releaseUnsafe = (n: number): void => {
    if (n <= 0) return
    if (waitingPermits === 0) {
      free = Math.min(totalPermits, free + n)
      return
    }
    pendingPermits += n
    if (!releasing) {
      releasing = true
      try {
        while (pendingPermits > 0 && waitingPermits > 0) {
          let waiter = partial
          if (waiter === undefined) {
            let step = iterator.next()
            if (step.done) {
              iterator = partitions[Symbol.iterator]()
              step = iterator.next()
              if (step.done) {
                break
              }
            }
            waiter = step.value[1].values().next().value
            if (waiter === undefined) {
              continue
            }
          }
          const grant = Math.min(waiter.permits, pendingPermits)
          waiter.permits -= grant
          waitingPermits -= grant
          pendingPermits -= grant
          if (waiter.permits === 0) {
            waiter.resume()
          } else {
            partial = waiter
          }
        }
      } finally {
        releasing = false
      }
    }
    if (pendingPermits > 0) {
      free = Math.min(totalPermits, free + pendingPermits)
      pendingPermits = 0
    }
  }

  const take = (key: K, n: number) => {
    if (n <= 0 || n > totalPermits) return Effect.void
    if (waitingPermits === 0 && free >= n) {
      free -= n
      return Effect.void
    }
    const needed = n - free
    free = 0
    waitingPermits += needed
    return Effect.async((resume) => {
      let set = MutableHashMap.get(partitions, key)
      if (set === undefined) {
        set = new Set<Waiter>()
        MutableHashMap.set(partitions, key, set)
      }
      const cleanup = () => {
        if (partial === entry) {
          partial = undefined
        }
        set!.delete(entry)
        if (set!.size === 0) {
          MutableHashMap.remove(partitions, key)
        }
      }
      const entry: Waiter = {
        permits: needed,
        resume: () => {
          cleanup()
          resume(Effect.void)
        },
      }
      set.add(entry)
    })
  }

  const withPermits = <A>(key: K, permits: number, effect: A): A => {
    take(key, permits)
    return Effect.ensuring(effect, Effect.sync(() => releaseUnsafe(permits)))
  }

  return { take, releaseUnsafe, withPermits }
}
"#;

fn single_case(doc: &Value) -> Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 semaphore case, got: {doc}");
    cases[0].clone()
}

fn setup_two_file_dir(map_path: &str, map_src: &str, sem_path: &str, sem_src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"sem-test","private":true,"type":"module"}"#);
    write(td.path(), map_path, map_src);
    write(td.path(), sem_path, sem_src);
    td
}

#[test]
fn effect_parent_reproduces_exact_10824_deadlocks_and_default_cli_roundtrip() {
    let td = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", EFFECT_SEMAPHORE_PARENT);

    let doc = run_proof_study(td.path(), "semaphore", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness", "case: {case}");
    let inter = &case["interactive"];
    assert_eq!(inter["total_histories"], 15_744);
    assert_eq!(inter["deadlock_histories"], 10_824);
    assert_eq!(inter["whole_total"], 1_274);
    assert_eq!(inter["whole_deadlocks"], 863);
    assert_eq!(inter["split_total"], 14_470);
    assert_eq!(inter["split_deadlocks"], 9_961);
    assert_eq!(inter["witness"]["capacity"], 2);
    assert_eq!(inter["witness"]["requests"], serde_json::json!([2, 2]));
    assert_eq!(inter["witness"]["releases"], serde_json::json!([2]));
    assert_eq!(inter["witness"]["residual"], serde_json::json!([1, 1]));

    // Default `slopzero` CLI (zero flags) emits `fragmented-permit-deadlock` as P1 across all formats + 1-vs-4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "fragmented-permit-deadlock", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/PartitionedSemaphore.ts");
    assert!(findings[0]["message"].as_str().unwrap().contains("10,824"), "finding: {}", findings[0]);
    assert!(findings[0]["message"].as_str().unwrap().contains("C=2"), "finding: {}", findings[0]);

    assert_default_cli_proof_rule_roundtrip(td.path(), "fragmented-permit-deadlock", None);
}

#[test]
fn effect_fix_and_reversed_math_min_prove_zero_deadlocks_and_zero_cli_findings() {
    let td_fix = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", EFFECT_SEMAPHORE_FIX);
    let doc = run_proof_study(td_fix.path(), "semaphore", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "exhaustive_within_scope");
    let inter = &case["interactive"];
    assert_eq!(inter["total_histories"], 15_744);
    assert_eq!(inter["deadlock_histories"], 0);
    assert_eq!(inter["whole_total"], 1_274);
    assert_eq!(inter["whole_deadlocks"], 0);
    assert_eq!(inter["split_total"], 14_470);
    assert_eq!(inter["split_deadlocks"], 0);

    let (_, findings) = default_cli_proof_findings(td_fix.path(), "fragmented-permit-deadlock", None);
    assert!(findings.is_empty(), "fixed semaphore must emit 0 findings: {findings:?}");

    // Safe reversed `Math.min(pendingPermits, waiter.permits)` control.
    let reversed = EFFECT_SEMAPHORE_FIX.replace("Math.min(waiter.permits, pendingPermits)", "Math.min(pendingPermits, waiter.permits)");
    let td_rev = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", &reversed);
    let rev_doc = run_proof_study(td_rev.path(), "semaphore", None);
    let rev_case = single_case(&rev_doc);
    assert_eq!(rev_case["status"], "exhaustive_within_scope");
    assert_eq!(rev_case["interactive"]["deadlock_histories"], 0);
    let (_, rev_findings) = default_cli_proof_findings(td_rev.path(), "fragmented-permit-deadlock", None);
    assert!(rev_findings.is_empty(), "reversed Math.min must emit 0 findings: {rev_findings:?}");
}

#[test]
fn discarded_partial_owner_mutation_catches_8788_split_release_deadlocks() {
    let partial_fix = EFFECT_SEMAPHORE_FIX.replace("partial = waiter", "partial = undefined");
    let td = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", &partial_fix);

    let doc = run_proof_study(td.path(), "semaphore", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness", "case: {case}");
    let inter = &case["interactive"];
    assert_eq!(inter["total_histories"], 15_744);
    assert_eq!(inter["whole_total"], 1_274);
    assert_eq!(inter["whole_deadlocks"], 0);
    assert_eq!(inter["split_total"], 14_470);
    assert_eq!(inter["split_deadlocks"], 8_788);
    assert_eq!(inter["deadlock_histories"], 8_788);
    assert_eq!(inter["witness"]["capacity"], 2);
    assert_eq!(inter["witness"]["requests"], serde_json::json!([2, 2]));
    assert_eq!(inter["witness"]["releases"], serde_json::json!([1, 1]));
    assert_eq!(inter["witness"]["residual"], serde_json::json!([1, 1]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "fragmented-permit-deadlock", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "expected 1 finding on partial-fix mutation: {findings:?}");
    assert!(findings[0]["message"].as_str().unwrap().contains("[1, 1]"), "finding: {}", findings[0]);
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts_and_witnesses() {
    let rename_src = |s: &str| {
        s.replace("./MutableHashMap", "./bucketRegistry")
            .replace("MutableHashMapProto", "StoreProto")
            .replace("MutableHashMap", "BucketRegistry")
            .replace("backingMap", "innerTable")
            .replace("PartitionedSemaphore", "QuotaRouter")
            .replace("makeUnsafe", "buildRouter")
            .replace("totalPermits", "maxTokens")
            .replace("waitingPermits", "queuedDemand")
            .replace("pendingPermits", "availableBatch")
            .replace("releaseUnsafe", "returnQuota")
            .replace("withPermits", "runWithQuota")
            .replace("partitions", "lanes")
            .replace("releasing", "draining")
            .replace("let iterator", "let cursor")
            .replace("iterator.", "cursor.")
            .replace("iterator =", "cursor =")
            .replace("partial", "stickySlot")
            .replace("Waiter", "Ticket")
            .replace("waiter", "ticket")
            .replace("permits", "units")
            .replace("resume", "wake")
            .replace("entry", "record")
            .replace("cleanup", "detach")
            .replace("grant", "slice")
            .replace("step", "item")
    };

    let map_renamed = rename_src(MUTABLE_HASH_MAP_TS);
    let parent_renamed = rename_src(EFFECT_SEMAPHORE_PARENT);
    let fix_renamed = rename_src(EFFECT_SEMAPHORE_FIX);
    let forget_renamed = rename_src(&EFFECT_SEMAPHORE_FIX.replace("partial = waiter", "partial = undefined"));

    let td_p = setup_two_file_dir("src/bucketRegistry.ts", &map_renamed, "src/quotaRouter.ts", &parent_renamed);
    let p_case = single_case(&run_proof_study(td_p.path(), "semaphore", None));
    assert_eq!(p_case["status"], "witness");
    assert_eq!(p_case["interactive"]["deadlock_histories"], 10_824);
    assert_eq!(p_case["interactive"]["whole_deadlocks"], 863);
    assert_eq!(p_case["interactive"]["split_deadlocks"], 9_961);
    assert_eq!(p_case["interactive"]["witness"]["releases"], serde_json::json!([2]));

    let td_f = setup_two_file_dir("src/bucketRegistry.ts", &map_renamed, "src/quotaRouter.ts", &fix_renamed);
    let f_case = single_case(&run_proof_study(td_f.path(), "semaphore", None));
    assert_eq!(f_case["status"], "exhaustive_within_scope");
    assert_eq!(f_case["interactive"]["deadlock_histories"], 0);

    let td_b = setup_two_file_dir("src/bucketRegistry.ts", &map_renamed, "src/quotaRouter.ts", &forget_renamed);
    let b_case = single_case(&run_proof_study(td_b.path(), "semaphore", None));
    assert_eq!(b_case["status"], "witness");
    assert_eq!(b_case["interactive"]["whole_deadlocks"], 0);
    assert_eq!(b_case["interactive"]["split_deadlocks"], 8_788);
    assert_eq!(b_case["interactive"]["witness"]["releases"], serde_json::json!([1, 1]));
}

#[test]
fn diff_mode_contrasts_parent_to_fix_deadlock_reduction() {
    let td = repo(&[
        ("package.json", r#"{"name":"sem-diff","private":true,"type":"module"}"#),
        ("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS),
        ("src/PartitionedSemaphore.ts", EFFECT_SEMAPHORE_PARENT),
    ]);
    write(td.path(), "src/PartitionedSemaphore.ts", EFFECT_SEMAPHORE_FIX);
    commit(td.path(), "fix permit fragmentation with bulk grant and sticky partial waiter");

    let doc = run_proof_study(td.path(), "semaphore", Some("main..HEAD"));
    let case = single_case(&doc);
    assert_eq!(case["status"], "exhaustive_within_scope");
    assert_eq!(case["interactive"]["diff_contrast"]["base_deadlocks"], 10_824);
    assert_eq!(case["interactive"]["diff_contrast"]["head_deadlocks"], 0);
    assert_eq!(case["interactive"]["diff_contrast"]["base_whole_deadlocks"], 863);
    assert_eq!(case["interactive"]["diff_contrast"]["base_split_deadlocks"], 9_961);

    let (_, findings) = default_cli_proof_findings(td.path(), "fragmented-permit-deadlock", Some("main..HEAD"));
    assert!(findings.is_empty(), "fixed head in --diff must emit 0 findings: {findings:?}");
}

#[test]
fn class_based_map_pool_is_proved_without_effect_wrapper() {
    let buggy_class = r#"
interface PendingJob {
  need: number
  wake: () => void
}

export class FairPool<K> {
  private readonly cap: number
  private free: number
  private readonly queues = new Map<K, Set<PendingJob>>()
  private waiting = 0
  private pending = 0
  private cursor = this.queues.entries()

  constructor(cap: number) {
    this.cap = cap
    this.free = cap
  }

  release(n: number): void {
    if (this.waiting === 0) {
      this.free = Math.min(this.cap, this.free + n)
      return
    }
    this.pending += n
    while (this.pending > 0 && this.waiting > 0) {
      let step = this.cursor.next()
      if (step.done) {
        this.cursor = this.queues.entries()
        step = this.cursor.next()
        if (step.done) break
      }
      const job = step.value[1].values().next().value
      if (job === undefined) continue
      job.need -= 1
      this.waiting -= 1
      this.pending -= 1
      if (job.need === 0) {
        job.wake()
      }
    }
  }

  enqueue(key: K, n: number, resolve: () => void): void {
    if (n > this.cap) return
    this.waiting += n
    let set = this.queues.get(key)
    if (!set) {
      set = new Set<PendingJob>()
      this.queues.set(key, set)
    }
    const job: PendingJob = {
      need: n,
      wake: () => {
        set!.delete(job)
        resolve()
      },
    }
    set.add(job)
  }

  async runScoped<T>(key: K, n: number, work: () => Promise<T>): Promise<T> {
    this.enqueue(key, n, () => {})
    try {
      return await work()
    } finally {
      this.release(n)
    }
  }
}
"#;

    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"class-pool","private":true,"type":"module"}"#);
    write(td.path(), "src/pool.ts", buggy_class);

    let doc = run_proof_study(td.path(), "semaphore", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness", "case: {case}");
    assert_eq!(case["interactive"]["deadlock_histories"], 10_824);

    let (exit, findings) = default_cli_proof_findings(td.path(), "fragmented-permit-deadlock", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}

#[test]
fn unknown_soundness_blockers_and_unrelated_code_emit_zero_cli_findings() {
    // 1. Unknown external wake source (invokes `.resume()` outside allocator loop).
    let external_wake = EFFECT_SEMAPHORE_PARENT.replace(
        "return { take, releaseUnsafe, withPermits }",
        "const forceWake = (w: Waiter) => { w.resume() }\n  return { take, releaseUnsafe, withPermits, forceWake }",
    );
    let td_wake = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", &external_wake);
    let wake_case = single_case(&run_proof_study(td_wake.path(), "semaphore", None));
    assert_eq!(wake_case["status"], "unknown");
    assert!(wake_case["unknown_reason"].as_str().unwrap().contains("external wake"));
    let (_, wake_findings) = default_cli_proof_findings(td_wake.path(), "fragmented-permit-deadlock", None);
    assert!(wake_findings.is_empty(), "Unknown external wake must emit 0 CLI findings: {wake_findings:?}");

    // 2. Fractional / non-integer grant (`0.5`).
    let fractional = EFFECT_SEMAPHORE_PARENT
        .replace("waiter.permits -= 1", "waiter.permits -= 0.5")
        .replace("waitingPermits -= 1", "waitingPermits -= 0.5")
        .replace("pendingPermits -= 1", "pendingPermits -= 0.5");
    let td_frac = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", &fractional);
    let frac_case = single_case(&run_proof_study(td_frac.path(), "semaphore", None));
    assert_eq!(frac_case["status"], "unknown");
    assert!(frac_case["unknown_reason"].as_str().unwrap().contains("non-integer"));
    let (_, frac_findings) = default_cli_proof_findings(td_frac.path(), "fragmented-permit-deadlock", None);
    assert!(frac_findings.is_empty(), "Unknown fractional grant must emit 0 CLI findings: {frac_findings:?}");

    // 3. Suspended / async release.
    let async_rel = EFFECT_SEMAPHORE_PARENT
        .replace("const releaseUnsafe = (n: number): void => {", "const releaseUnsafe = async (n: number): Promise<void> => {");
    let td_async = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", &async_rel);
    let async_case = single_case(&run_proof_study(td_async.path(), "semaphore", None));
    assert_eq!(async_case["status"], "unknown");
    assert!(async_case["unknown_reason"].as_str().unwrap().contains("asynchronous"));
    let (_, async_findings) = default_cli_proof_findings(td_async.path(), "fragmented-permit-deadlock", None);
    assert!(async_findings.is_empty(), "Unknown async release must emit 0 CLI findings: {async_findings:?}");

    // 4. Dynamic capacity resizing.
    let dynamic_cap =
        EFFECT_SEMAPHORE_PARENT.replace("const totalPermits = options.permits", "let totalPermits = options.permits").replace(
            "return { take, releaseUnsafe, withPermits }",
            "const resize = (next: number) => { totalPermits = next }\n  return { take, releaseUnsafe, withPermits, resize }",
        );
    let td_cap = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", &dynamic_cap);
    let cap_case = single_case(&run_proof_study(td_cap.path(), "semaphore", None));
    assert_eq!(cap_case["status"], "unknown");
    assert!(cap_case["unknown_reason"].as_str().unwrap().contains("dynamic capacity resizing"));
    let (_, cap_findings) = default_cli_proof_findings(td_cap.path(), "fragmented-permit-deadlock", None);
    assert!(cap_findings.is_empty(), "Unknown dynamic capacity resize must emit 0 CLI findings: {cap_findings:?}");

    // 5. Unresolved queue ordering (opaque container without Map `[Symbol.iterator]` delegation).
    let opaque_map = r#"
export interface OpaqueBag<K, V> extends Iterable<[K, V]> {
  get(key: K): V | undefined
  set(key: K, value: V): void
  delete(key: K): void
}
export declare const empty: <K, V>() => OpaqueBag<K, V>
export declare const get: <K, V>(self: OpaqueBag<K, V>, key: K) => V | undefined
export declare const set: <K, V>(self: OpaqueBag<K, V>, key: K, value: V) => void
export declare const remove: <K, V>(self: OpaqueBag<K, V>, key: K) => void
"#;
    let td_order = setup_two_file_dir("src/MutableHashMap.ts", opaque_map, "src/PartitionedSemaphore.ts", EFFECT_SEMAPHORE_PARENT);
    let order_case = single_case(&run_proof_study(td_order.path(), "semaphore", None));
    assert_eq!(order_case["status"], "unknown");
    assert!(order_case["unknown_reason"].as_str().unwrap().contains("unresolved queue ordering"));
    let (_, order_findings) = default_cli_proof_findings(td_order.path(), "fragmented-permit-deadlock", None);
    assert!(order_findings.is_empty(), "Unknown queue ordering must emit 0 CLI findings: {order_findings:?}");

    // 6. Ordinary unrelated TS program: 0 cases, 0 findings.
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain","private":true,"type":"module"}"#);
    write(td_plain.path(), "src/counter.ts", "export function drain(n: number) { let x = n; while (x > 0) { x -= 1 } return x }\n");
    let plain_doc = run_proof_study(td_plain.path(), "semaphore", None);
    assert!(plain_doc["cases"].as_array().unwrap().is_empty());
    let (_, plain_findings) = default_cli_proof_findings(td_plain.path(), "fragmented-permit-deadlock", None);
    assert!(plain_findings.is_empty());
}

#[test]
fn only_and_ignore_filter_fragmented_permit_deadlock() {
    let td = setup_two_file_dir("src/MutableHashMap.ts", MUTABLE_HASH_MAP_TS, "src/PartitionedSemaphore.ts", EFFECT_SEMAPHORE_PARENT);

    let (exit_only, report_only) = json(td.path(), &["--only", "fragmented-permit-deadlock"]);
    assert_eq!(exit_only, 1);
    let rules_only: Vec<&str> = report_only["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap()).collect();
    assert_eq!(rules_only, ["fragmented-permit-deadlock"]);

    let (_, report_ignore) = json(td.path(), &["--ignore", "fragmented-permit-deadlock", "--fail-on", "none"]);
    assert!(
        !report_ignore["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "fragmented-permit-deadlock"),
        "ignored rule must not appear: {report_ignore}"
    );
}
