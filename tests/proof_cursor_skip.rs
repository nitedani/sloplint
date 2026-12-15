//! End-to-end and library-level proof tests for `post-flush-cursor-skip`
//! (exact finite scheduler cursor-skip prover across all 2,652 histories).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const VUE_SCHEDULER_PARENT: &str = r#"
export enum SchedulerJobFlags {
  QUEUED = 1 << 0,
  PRE = 1 << 1,
  ALLOW_RECURSE = 1 << 2,
  DISPOSED = 1 << 3,
}

export interface SchedulerJob {
  (): void
  id?: number
  flags?: SchedulerJobFlags
}

let isFlushing = false
let isFlushPending = false

const queue: SchedulerJob[] = []
let flushIndex = 0

const pendingPostFlushCbs: SchedulerJob[] = []
let activePostFlushCbs: SchedulerJob[] | null = null
let postFlushIndex = 0

const resolvedPromise = Promise.resolve()
let currentFlushPromise: Promise<void> | null = null

const getId = (job: SchedulerJob): number =>
  job.id == null ? (job.flags! & SchedulerJobFlags.PRE ? -1 : Infinity) : job.id

function findInsertionIndex(id: number): number {
  let start = isFlushing ? flushIndex + 1 : 0
  let end = queue.length

  while (start < end) {
    const middle = (start + end) >>> 1
    const middleJob = queue[middle]
    const middleJobId = getId(middleJob)
    if (
      middleJobId < id ||
      (middleJobId === id && middleJob.flags! & SchedulerJobFlags.PRE)
    ) {
      start = middle + 1
    } else {
      end = middle
    }
  }

  return start
}

export function queueJob(job: SchedulerJob): void {
  if (!(job.flags! & SchedulerJobFlags.QUEUED)) {
    const jobId = getId(job)
    const lastJob = queue[queue.length - 1]
    if (
      !lastJob ||
      (!(job.flags! & SchedulerJobFlags.PRE) && jobId >= getId(lastJob))
    ) {
      queue.push(job)
    } else {
      queue.splice(findInsertionIndex(jobId), 0, job)
    }

    job.flags! |= SchedulerJobFlags.QUEUED
    queueFlush()
  }
}

function queueFlush(): void {
  if (!isFlushing && !isFlushPending) {
    isFlushPending = true
    currentFlushPromise = resolvedPromise.then(flushJobs)
  }
}

export function queuePostFlushCb(cb: SchedulerJob): void {
  if (!(cb.flags! & SchedulerJobFlags.QUEUED)) {
    pendingPostFlushCbs.push(cb)
    cb.flags! |= SchedulerJobFlags.QUEUED
  }
  queueFlush()
}

export function flushPreFlushCbs(
  i: number = isFlushing ? flushIndex + 1 : 0,
): void {
  for (; i < queue.length; i++) {
    const cb = queue[i]
    if (cb && cb.flags! & SchedulerJobFlags.PRE) {
      queue.splice(i, 1)
      i--
      cb()
      cb.flags! &= ~SchedulerJobFlags.QUEUED
    }
  }
}

export function flushPostFlushCbs(): void {
  if (pendingPostFlushCbs.length) {
    const deduped = [...new Set(pendingPostFlushCbs)].sort(
      (a, b) => getId(a) - getId(b),
    )
    pendingPostFlushCbs.length = 0

    if (activePostFlushCbs) {
      activePostFlushCbs.push(...deduped)
      return
    }

    activePostFlushCbs = deduped
    for (
      postFlushIndex = 0;
      postFlushIndex < activePostFlushCbs.length;
      postFlushIndex++
    ) {
      const cb = activePostFlushCbs[postFlushIndex]
      if (!(cb.flags! & SchedulerJobFlags.DISPOSED)) cb()
      cb.flags! &= ~SchedulerJobFlags.QUEUED
    }
    activePostFlushCbs = null
    postFlushIndex = 0
  }
}

function flushJobs(): void {
  isFlushPending = false
  isFlushing = true

  try {
    for (flushIndex = 0; flushIndex < queue.length; flushIndex++) {
      const job = queue[flushIndex]
      if (job && !(job.flags! & SchedulerJobFlags.DISPOSED)) {
        job()
        job.flags! &= ~SchedulerJobFlags.QUEUED
      }
    }
  } finally {
    for (; flushIndex < queue.length; flushIndex++) {
      const job = queue[flushIndex]
      if (job) {
        job.flags! &= ~SchedulerJobFlags.QUEUED
      }
    }

    flushIndex = 0
    queue.length = 0

    flushPostFlushCbs()

    isFlushing = false
    currentFlushPromise = null
    if (queue.length || pendingPostFlushCbs.length) {
      flushJobs()
    }
  }
}
"#;

const VUE_SCHEDULER_FIX: &str = r#"
export enum SchedulerJobFlags {
  QUEUED = 1 << 0,
  PRE = 1 << 1,
  ALLOW_RECURSE = 1 << 2,
  DISPOSED = 1 << 3,
}

export interface SchedulerJob {
  (): void
  id?: number
  flags?: SchedulerJobFlags
}

const queue: SchedulerJob[] = []
let flushIndex = -1

const pendingPostFlushCbs: SchedulerJob[] = []
let activePostFlushCbs: SchedulerJob[] | null = null
let postFlushIndex = 0

const resolvedPromise = Promise.resolve()
let currentFlushPromise: Promise<void> | null = null

const getId = (job: SchedulerJob): number =>
  job.id == null ? (job.flags! & SchedulerJobFlags.PRE ? -1 : Infinity) : job.id

function findInsertionIndex(id: number): number {
  let start = flushIndex + 1
  let end = queue.length

  while (start < end) {
    const middle = (start + end) >>> 1
    const middleJob = queue[middle]
    const middleJobId = getId(middleJob)
    if (
      middleJobId < id ||
      (middleJobId === id && middleJob.flags! & SchedulerJobFlags.PRE)
    ) {
      start = middle + 1
    } else {
      end = middle
    }
  }

  return start
}

export function queueJob(job: SchedulerJob): void {
  if (!(job.flags! & SchedulerJobFlags.QUEUED)) {
    const jobId = getId(job)
    const lastJob = queue[queue.length - 1]
    if (
      !lastJob ||
      (!(job.flags! & SchedulerJobFlags.PRE) && jobId >= getId(lastJob))
    ) {
      queue.push(job)
    } else {
      queue.splice(findInsertionIndex(jobId), 0, job)
    }

    job.flags! |= SchedulerJobFlags.QUEUED
    queueFlush()
  }
}

function queueFlush(): void {
  if (!currentFlushPromise) {
    currentFlushPromise = resolvedPromise.then(flushJobs)
  }
}

export function queuePostFlushCb(cb: SchedulerJob): void {
  if (!(cb.flags! & SchedulerJobFlags.QUEUED)) {
    pendingPostFlushCbs.push(cb)
    cb.flags! |= SchedulerJobFlags.QUEUED
  }
  queueFlush()
}

export function flushPreFlushCbs(i: number = flushIndex + 1): void {
  for (; i < queue.length; i++) {
    const cb = queue[i]
    if (cb && cb.flags! & SchedulerJobFlags.PRE) {
      queue.splice(i, 1)
      i--
      cb()
      cb.flags! &= ~SchedulerJobFlags.QUEUED
    }
  }
}

export function flushPostFlushCbs(): void {
  if (pendingPostFlushCbs.length) {
    const deduped = [...new Set(pendingPostFlushCbs)].sort(
      (a, b) => getId(a) - getId(b),
    )
    pendingPostFlushCbs.length = 0

    if (activePostFlushCbs) {
      activePostFlushCbs.push(...deduped)
      return
    }

    activePostFlushCbs = deduped
    for (
      postFlushIndex = 0;
      postFlushIndex < activePostFlushCbs.length;
      postFlushIndex++
    ) {
      const cb = activePostFlushCbs[postFlushIndex]
      if (!(cb.flags! & SchedulerJobFlags.DISPOSED)) cb()
      cb.flags! &= ~SchedulerJobFlags.QUEUED
    }
    activePostFlushCbs = null
    postFlushIndex = 0
  }
}

function flushJobs(): void {
  try {
    for (flushIndex = 0; flushIndex < queue.length; flushIndex++) {
      const job = queue[flushIndex]
      if (job && !(job.flags! & SchedulerJobFlags.DISPOSED)) {
        job()
        job.flags! &= ~SchedulerJobFlags.QUEUED
      }
    }
  } finally {
    for (; flushIndex < queue.length; flushIndex++) {
      const job = queue[flushIndex]
      if (job) {
        job.flags! &= ~SchedulerJobFlags.QUEUED
      }
    }

    flushIndex = -1
    queue.length = 0

    flushPostFlushCbs()

    currentFlushPromise = null
    if (queue.length || pendingPostFlushCbs.length) {
      flushJobs()
    }
  }
}
"#;

fn setup_single_file(rel: &str, src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"cursor-skip-fixture","private":true,"type":"module"}"#);
    write(td.path(), rel, src);
    td
}

fn single_case(doc: &Value) -> &Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected exactly 1 case, got: {doc}");
    &cases[0]
}

fn assert_parent_counts(case: &Value) {
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_histories"], 2_652);
    assert_eq!(case["interactive"]["failing_histories"], 658);
    assert_eq!(case["interactive"]["idle_total"], 884);
    assert_eq!(case["interactive"]["idle_failures"], 0);
    assert_eq!(case["interactive"]["running_total"], 884);
    assert_eq!(case["interactive"]["running_failures"], 0);
    assert_eq!(case["interactive"]["post_total"], 884);
    assert_eq!(case["interactive"]["post_no_drain_total"], 442);
    assert_eq!(case["interactive"]["post_no_drain_failures"], 324);
    assert_eq!(case["interactive"]["post_pre_drain_total"], 442);
    assert_eq!(case["interactive"]["post_pre_drain_failures"], 334);
    assert_eq!(case["interactive"]["post_failures"], 658);

    // Shortest witness: 1-job missed pre-drain in post phase ([pre(1)] -> [] instead of [1]).
    assert_eq!(case["interactive"]["witness"]["phase"], "post");
    assert_eq!(case["interactive"]["witness"]["drain_policy"], "explicit-pre-drain");
    assert_eq!(case["interactive"]["witness"]["added_jobs"], serde_json::json!([{ "id": 1, "is_pre": true }]));
    assert_eq!(case["interactive"]["witness"]["actual_drained"], serde_json::json!([]));
    assert_eq!(case["interactive"]["witness"]["expected_drained"], serde_json::json!([1]));
    assert_eq!(case["interactive"]["witness"]["actual_remaining"], serde_json::json!([1]));
    assert_eq!(case["interactive"]["witness"]["expected_remaining"], serde_json::json!([]));

    // Shortest no-drain witness: 2-job ordering inversion ([2, 1] -> [2, 1] instead of [1, 2]).
    assert_eq!(case["interactive"]["no_drain_witness"]["phase"], "post");
    assert_eq!(case["interactive"]["no_drain_witness"]["drain_policy"], "no-drain");
    assert_eq!(
        case["interactive"]["no_drain_witness"]["added_jobs"],
        serde_json::json!([{ "id": 2, "is_pre": false }, { "id": 1, "is_pre": false }]),
    );
    assert_eq!(case["interactive"]["no_drain_witness"]["actual_remaining"], serde_json::json!([2, 1]));
    assert_eq!(case["interactive"]["no_drain_witness"]["expected_remaining"], serde_json::json!([1, 2]));
}

#[test]
fn vue_scheduler_parent_proves_658_of_2652_and_emits_default_cli_finding() {
    let td = setup_single_file("src/scheduler.ts", VUE_SCHEDULER_PARENT);

    let doc = run_proof_study(td.path(), "cursor-skip", None);
    let case = single_case(&doc);
    assert_parent_counts(case);

    // Default CLI (zero extra flags) emits `post-flush-cursor-skip` as P1 and round-trips across
    // text/JSON/SARIF/HTML/compact-HTML plus 1-vs-4 thread determinism.
    let (exit, findings) = default_cli_proof_findings(td.path(), "post-flush-cursor-skip", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 post-flush-cursor-skip finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/scheduler.ts");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("658 / 2,652"), "message: {msg}");
    assert!(msg.contains("324/442"), "message: {msg}");
    assert!(msg.contains("334/442"), "message: {msg}");

    assert_default_cli_proof_rule_roundtrip(td.path(), "post-flush-cursor-skip", None);
}

#[test]
fn vue_scheduler_fix_reversed_comparison_and_diff_contrast_are_clean() {
    // 1. Vue fix (`flushIndex = -1`, `flushIndex + 1`) -> 0 / 2,652 -> 0 CLI findings.
    let td_fix = setup_single_file("src/scheduler.ts", VUE_SCHEDULER_FIX);
    let doc_fix = run_proof_study(td_fix.path(), "cursor-skip", None);
    let case_fix = single_case(&doc_fix);
    assert_eq!(case_fix["status"], "exhaustive_within_scope");
    assert_eq!(case_fix["interactive"]["total_histories"], 2_652);
    assert_eq!(case_fix["interactive"]["failing_histories"], 0);
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "post-flush-cursor-skip", None);
    assert!(fix_findings.is_empty(), "fix must emit 0 CLI findings: {fix_findings:?}");

    // 2. Safe reversed comparison operand order control (`id > middleJobId`) -> 0 / 2,652 -> 0 CLI findings.
    let reversed_fix = VUE_SCHEDULER_FIX.replace("middleJobId < id", "id > middleJobId");
    assert_ne!(reversed_fix, VUE_SCHEDULER_FIX);
    let td_rev = setup_single_file("src/scheduler.ts", &reversed_fix);
    let doc_rev = run_proof_study(td_rev.path(), "cursor-skip", None);
    let case_rev = single_case(&doc_rev);
    assert_eq!(case_rev["status"], "exhaustive_within_scope");
    assert_eq!(case_rev["interactive"]["total_histories"], 2_652);
    assert_eq!(case_rev["interactive"]["failing_histories"], 0);
    let (_, rev_findings) = default_cli_proof_findings(td_rev.path(), "post-flush-cursor-skip", None);
    assert!(rev_findings.is_empty(), "reversed comparison control must emit 0 CLI findings: {rev_findings:?}");

    // 3. Reversed comparison operand order on the broken parent still proves 658 / 2,652.
    let reversed_parent = VUE_SCHEDULER_PARENT.replace("middleJobId < id", "id > middleJobId");
    let td_rev_parent = setup_single_file("src/scheduler.ts", &reversed_parent);
    let doc_rev_parent = run_proof_study(td_rev_parent.path(), "cursor-skip", None);
    assert_parent_counts(single_case(&doc_rev_parent));

    // 4. `--diff` contrast: parent (658/2,652) -> fix (0/2,652).
    let td_diff = repo(&[
        ("package.json", r#"{"name":"cursor-skip-diff","private":true,"type":"module"}"#),
        ("src/scheduler.ts", VUE_SCHEDULER_PARENT),
    ]);
    write(td_diff.path(), "src/scheduler.ts", VUE_SCHEDULER_FIX);
    commit(td_diff.path(), "fix: reset flushIndex to -1 before post-flush callbacks");

    let diff_doc = run_proof_study(td_diff.path(), "cursor-skip", Some("main..HEAD"));
    let diff_case = single_case(&diff_doc);
    assert_eq!(diff_case["status"], "exhaustive_within_scope");
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_failing"], 658);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_failing"], 0);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_post_no_drain"], 324);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_post_no_drain"], 0);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_post_pre_drain"], 334);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_post_pre_drain"], 0);
}

#[test]
fn mutation_reverting_post_flush_reset_to_zero_reproduces_658_of_2652() {
    let mutated = VUE_SCHEDULER_FIX.replace("flushIndex = -1\n    queue.length = 0", "flushIndex = 0\n    queue.length = 0");
    assert_ne!(mutated, VUE_SCHEDULER_FIX);
    let td = setup_single_file("src/scheduler.ts", &mutated);

    let doc = run_proof_study(td.path(), "cursor-skip", None);
    assert_parent_counts(single_case(&doc));

    let (exit, findings) = default_cli_proof_findings(td.path(), "post-flush-cursor-skip", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}

#[test]
fn renamed_files_identifiers_and_class_scheduler_preserve_exact_counts() {
    // 1. Completely renamed module-level scheduler.
    let renamed_module = r#"
enum TaskBits {
  ENQUEUED = 1 << 0,
  EARLY = 1 << 1,
  CANCELLED = 1 << 3,
}

interface TaskNode {
  (): void
  rank?: number
  bits?: TaskBits
}

let runningBatch = false
let scheduledBatch = false

const ring: TaskNode[] = []
let cursorPos = 0

const afterCallbacks: TaskNode[] = []
let liveAfter: TaskNode[] | null = null
let afterPos = 0

const micro = Promise.resolve()
let activePromise: Promise<void> | null = null

const readRank = (item: TaskNode): number =>
  item.rank == null ? (item.bits! & TaskBits.EARLY ? -1 : Infinity) : item.rank

function locateSlot(targetRank: number): number {
  let lo = runningBatch ? cursorPos + 1 : 0
  let hi = ring.length

  while (lo < hi) {
    const mid = (lo + hi) >>> 1
    const probe = ring[mid]
    const probeRank = readRank(probe)
    if (probeRank < targetRank || (probeRank === targetRank && probe.bits! & TaskBits.EARLY)) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }

  return lo
}

export function enqueueTask(item: TaskNode): void {
  if (!(item.bits! & TaskBits.ENQUEUED)) {
    const rank = readRank(item)
    const tail = ring[ring.length - 1]
    if (!tail || (!(item.bits! & TaskBits.EARLY) && rank >= readRank(tail))) {
      ring.push(item)
    } else {
      ring.splice(locateSlot(rank), 0, item)
    }
    item.bits! |= TaskBits.ENQUEUED
    scheduleDrain()
  }
}

function scheduleDrain(): void {
  if (!runningBatch && !scheduledBatch) {
    scheduledBatch = true
    activePromise = micro.then(drainAll)
  }
}

export function drainEarlyTasks(idx: number = runningBatch ? cursorPos + 1 : 0): void {
  for (; idx < ring.length; idx++) {
    const fn = ring[idx]
    if (fn && fn.bits! & TaskBits.EARLY) {
      ring.splice(idx, 1)
      idx--
      fn()
      fn.bits! &= ~TaskBits.ENQUEUED
    }
  }
}

export function drainAfterCallbacks(): void {
  if (afterCallbacks.length) {
    const sorted = [...new Set(afterCallbacks)].sort((a, b) => readRank(a) - readRank(b))
    afterCallbacks.length = 0
    liveAfter = sorted
    for (afterPos = 0; afterPos < liveAfter.length; afterPos++) {
      const fn = liveAfter[afterPos]
      if (!(fn.bits! & TaskBits.CANCELLED)) fn()
      fn.bits! &= ~TaskBits.ENQUEUED
    }
    liveAfter = null
    afterPos = 0
  }
}

function drainAll(): void {
  scheduledBatch = false
  runningBatch = true
  try {
    for (cursorPos = 0; cursorPos < ring.length; cursorPos++) {
      const fn = ring[cursorPos]
      if (fn && !(fn.bits! & TaskBits.CANCELLED)) {
        fn()
        fn.bits! &= ~TaskBits.ENQUEUED
      }
    }
  } finally {
    cursorPos = 0
    ring.length = 0
    drainAfterCallbacks()
    runningBatch = false
    activePromise = null
    if (ring.length || afterCallbacks.length) {
      drainAll()
    }
  }
}
"#;
    let td_mod = setup_single_file("src/core/taskRunner.ts", renamed_module);
    let doc_mod = run_proof_study(td_mod.path(), "cursor-skip", None);
    assert_parent_counts(single_case(&doc_mod));

    let (exit_mod, findings_mod) = default_cli_proof_findings(td_mod.path(), "post-flush-cursor-skip", None);
    assert_eq!(exit_mod, 1);
    assert_eq!(findings_mod.len(), 1);
    assert_eq!(findings_mod[0]["path"], "src/core/taskRunner.ts");

    // 2. Class-based scheduler variant.
    let class_scheduler = r#"
interface WorkItem {
  (): void
  order: number
  isPre?: boolean
}

export class BatchCoordinator {
  private active = false
  private items: WorkItem[] = []
  private ptr = 0
  private postItems: WorkItem[] = []

  private findPos(order: number): number {
    let lo = this.active ? this.ptr + 1 : 0
    let hi = this.items.length
    while (lo < hi) {
      const mid = (lo + hi) >>> 1
      const entry = this.items[mid]
      if (entry.order < order) {
        lo = mid + 1
      } else {
        hi = mid
      }
    }
    return lo
  }

  add(item: WorkItem): void {
    const tail = this.items[this.items.length - 1]
    if (!tail || (!item.isPre && item.order >= tail.order)) {
      this.items.push(item)
    } else {
      this.items.splice(this.findPos(item.order), 0, item)
    }
  }

  drainPre(k: number = this.active ? this.ptr + 1 : 0): void {
    for (; k < this.items.length; k++) {
      const cb = this.items[k]
      if (cb && cb.isPre) {
        this.items.splice(k, 1)
        k--
        cb()
      }
    }
  }

  private runPost(): void {
    const copy = this.postItems.slice()
    this.postItems.length = 0
    for (let i = 0; i < copy.length; i++) {
      copy[i]()
    }
  }

  flush(): void {
    this.active = true
    try {
      for (this.ptr = 0; this.ptr < this.items.length; this.ptr++) {
        this.items[this.ptr]()
      }
    } finally {
      this.ptr = 0
      this.items.length = 0
      this.runPost()
      this.active = false
      if (this.items.length || this.postItems.length) {
        this.flush()
      }
    }
  }
}
"#;
    let td_cls = setup_single_file("src/core/coordinator.ts", class_scheduler);
    let doc_cls = run_proof_study(td_cls.path(), "cursor-skip", None);
    assert_parent_counts(single_case(&doc_cls));

    let (exit_cls, findings_cls) = default_cli_proof_findings(td_cls.path(), "post-flush-cursor-skip", None);
    assert_eq!(exit_cls, 1);
    assert_eq!(findings_cls.len(), 1);
    assert_eq!(findings_cls[0]["path"], "src/core/coordinator.ts");
}

#[test]
fn live_main_job_post_deferred_and_soundness_blockers_emit_zero_findings() {
    // 1. Live main job occupies index 0 during post-flush (queue cleared only AFTER post-flush).
    let live_slot_zero = VUE_SCHEDULER_PARENT.replace(
        "flushIndex = 0\n    queue.length = 0\n\n    flushPostFlushCbs()",
        "flushIndex = 0\n    flushPostFlushCbs()\n    queue.length = 0",
    );
    assert_ne!(live_slot_zero, VUE_SCHEDULER_PARENT);

    // 2. Live main job preserved at index 0 via `queue.splice(1)`.
    let splice_keep_zero = VUE_SCHEDULER_PARENT.replace("queue.length = 0", "queue.splice(1)");
    assert_ne!(splice_keep_zero, VUE_SCHEDULER_PARENT);

    // 3. Post-flush callbacks deliberately deferred to next microtask.
    let post_deferred_microtask =
        VUE_SCHEDULER_PARENT.replace("    flushPostFlushCbs()\n", "    queueMicrotask(() => flushPostFlushCbs())\n");
    assert_ne!(post_deferred_microtask, VUE_SCHEDULER_PARENT);

    // 4. Newly queued work during post-flush deliberately deferred to a separate array.
    let deferred_during_post = VUE_SCHEDULER_PARENT
        .replace(
            "let isFlushPending = false",
            "let isFlushPending = false\nlet isPostFlushing = false\nconst deferredQueue: SchedulerJob[] = []",
        )
        .replace(
            "export function queueJob(job: SchedulerJob): void {\n  if (!(job.flags! & SchedulerJobFlags.QUEUED)) {",
            "export function queueJob(job: SchedulerJob): void {\n  if (isPostFlushing) { deferredQueue.push(job); return }\n  if (!(job.flags! & SchedulerJobFlags.QUEUED)) {",
        )
        .replace(
            "    flushPostFlushCbs()\n",
            "    isPostFlushing = true\n    flushPostFlushCbs()\n    isPostFlushing = false\n",
        );
    assert_ne!(deferred_during_post, VUE_SCHEDULER_PARENT);

    // 5. Custom opaque comparator in binary search.
    let opaque_comparator = VUE_SCHEDULER_PARENT
        .replace(
            "function findInsertionIndex(id: number): number {",
            "declare function customCompare(a: SchedulerJob, b: number): number\nfunction findInsertionIndex(id: number): number {",
        )
        .replace(
            "middleJobId < id ||\n      (middleJobId === id && middleJob.flags! & SchedulerJobFlags.PRE)",
            "customCompare(middleJob, id) < 0",
        );
    assert_ne!(opaque_comparator, VUE_SCHEDULER_PARENT);

    // 6. Shadowed `Array` intrinsic.
    let shadowed_array = format!("const Array = globalThis.Array\n{VUE_SCHEDULER_PARENT}");

    // 7. Unresolved external `getId` helper binding.
    let unresolved_helper = VUE_SCHEDULER_PARENT.replace(
        "const getId = (job: SchedulerJob): number =>\n  job.id == null ? (job.flags! & SchedulerJobFlags.PRE ? -1 : Infinity) : job.id",
        "import { getId } from './externalId'",
    );
    assert_ne!(unresolved_helper, VUE_SCHEDULER_PARENT);

    // 8. Missing pre-drain contract.
    let missing_pre_drain = VUE_SCHEDULER_PARENT.replace(
        r#"export function flushPreFlushCbs(
  i: number = isFlushing ? flushIndex + 1 : 0,
): void {
  for (; i < queue.length; i++) {
    const cb = queue[i]
    if (cb && cb.flags! & SchedulerJobFlags.PRE) {
      queue.splice(i, 1)
      i--
      cb()
      cb.flags! &= ~SchedulerJobFlags.QUEUED
    }
  }
}"#,
        "",
    );
    assert_ne!(missing_pre_drain, VUE_SCHEDULER_PARENT);

    for (label, src) in [
        ("live-slot-zero", live_slot_zero.as_str()),
        ("splice-keep-zero", splice_keep_zero.as_str()),
        ("post-deferred-microtask", post_deferred_microtask.as_str()),
        ("deferred-during-post", deferred_during_post.as_str()),
        ("opaque-comparator", opaque_comparator.as_str()),
        ("shadowed-array", shadowed_array.as_str()),
        ("unresolved-helper", unresolved_helper.as_str()),
        ("missing-pre-drain", missing_pre_drain.as_str()),
    ] {
        let td = setup_single_file("src/control.ts", src);
        let doc = run_proof_study(td.path(), "cursor-skip", None);
        let case = single_case(&doc);
        assert_eq!(case["status"], "unknown", "{label} must be Unknown, got: {case}");
        assert!(case["unknown_reason"].as_str().is_some_and(|s| !s.is_empty()), "{label} missing unknown_reason: {case}");

        let (_, findings) = default_cli_proof_findings(td.path(), "post-flush-cursor-skip", None);
        assert!(findings.is_empty(), "{label} (Unknown) must emit 0 CLI findings: {findings:?}");
    }

    // 9. Safe control: `isFlushing = false` cleared BEFORE `flushPostFlushCbs()` -> ExhaustiveWithinScope (0/2,652).
    let cleared_flag_before_post =
        VUE_SCHEDULER_PARENT.replace("flushPostFlushCbs()\n\n    isFlushing = false", "isFlushing = false\n    flushPostFlushCbs()");
    assert_ne!(cleared_flag_before_post, VUE_SCHEDULER_PARENT);
    let td_safe = setup_single_file("src/safe.ts", &cleared_flag_before_post);
    let doc_safe = run_proof_study(td_safe.path(), "cursor-skip", None);
    let case_safe = single_case(&doc_safe);
    assert_eq!(case_safe["status"], "exhaustive_within_scope");
    assert_eq!(case_safe["interactive"]["failing_histories"], 0);
    let (_, safe_findings) = default_cli_proof_findings(td_safe.path(), "post-flush-cursor-skip", None);
    assert!(safe_findings.is_empty(), "cleared-flag control must emit 0 CLI findings: {safe_findings:?}");

    // 10. Unrelated file produces 0 cases and 0 findings.
    let td_unrel = setup_single_file("src/unrelated.ts", "export function add(a: number, b: number) { return a + b }\n");
    let doc_unrel = run_proof_study(td_unrel.path(), "cursor-skip", None);
    assert!(doc_unrel["cases"].as_array().unwrap().is_empty());
    let (_, unrel_findings) = default_cli_proof_findings(td_unrel.path(), "post-flush-cursor-skip", None);
    assert!(unrel_findings.is_empty());
}
