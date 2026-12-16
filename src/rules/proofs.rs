//! Bridges the offline whole-program proof engines (`crate::study`) into default-ON built-in rules.
//!
//! Only mathematically proved bugs (`StudyStatus::Witness`) emit a `Finding`; `ExhaustiveWithinScope`
//! and `Unknown` remain silent.

use crate::correspondence::Correspondence;
use crate::finding::{Finding, MODULE_ANCHOR, Span, Witness};
use crate::model::{Program, RepoPath};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use crate::study::{self, StudyCase, StudyStatus};

const MAX_INLINE_INPUT_CHARS: usize = 140;
const MAX_OBSERVATIONS: usize = 3;
const MAX_ALTERNATIVES: usize = 2;

/// Resolves a 1-based `(line, column)` site into exact UTF-8 byte offsets in `program.snapshot`.
fn resolve_span(program: &Program, path: &RepoPath, line: u32, column: u32) -> Span {
    let line = line.max(1);
    let column = column.max(1);
    let Some(text) = program.snapshot.text(path) else {
        return Span { start: 0, end: 0, line, column };
    };
    let target = (line - 1) as usize;
    let mut offset = 0usize;
    for (idx, chunk) in text.split_inclusive('\n').enumerate() {
        if idx == target {
            let line_str = chunk.trim_end_matches(['\r', '\n']);
            let rel_start = line_str.char_indices().nth((column - 1) as usize).map_or(line_str.len(), |(byte_idx, _)| byte_idx);
            let start = (offset + rel_start) as u32;
            let trimmed_end = offset + line_str.trim_end().len();
            let end = trimmed_end.max(offset + rel_start) as u32;
            return Span { start, end, line, column };
        }
        offset += chunk.len();
    }
    Span { start: 0, end: 0, line, column }
}

fn compact_inline(text: &str, max_chars: usize) -> String {
    let normalized = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut chars = normalized.chars();
    let prefix: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() { format!("{prefix}…") } else { prefix }
}

fn fallback_path(program: &Program) -> Option<RepoPath> {
    let pkg = RepoPath::new("package.json");
    if program.snapshot.text(&pkg).is_some() {
        return Some(pkg);
    }
    program.snapshot.paths().iter().next().cloned()
}

fn witness_to_finding(rule: &'static Rule, program: &Program, case: &StudyCase) -> Option<Finding> {
    if case.status != StudyStatus::Witness {
        return None;
    }
    let (path, span) = match case.sites.first() {
        Some(site) => {
            let path = RepoPath::new(site.path.clone());
            let span = resolve_span(program, &path, site.line, site.column);
            (path, span)
        }
        None => (fallback_path(program)?, Span { start: 0, end: 0, line: 1, column: 1 }),
    };

    let anchor = program.function_at(&path, span).map_or(MODULE_ANCHOR, |id| program.function(id).anchor.as_str());
    let inline_input = compact_inline(&case.input, MAX_INLINE_INPUT_CHARS);
    let headline = if case.headline.trim().is_empty() { case.title.trim() } else { case.headline.trim() };
    let message = if !inline_input.is_empty() && !headline.contains(&inline_input) {
        format!("{headline} — counterexample: {inline_input}")
    } else {
        headline.to_string()
    };

    let subject = if case.id.is_empty() {
        format!("{}:{}", rule.id, case.title)
    } else {
        // Strip zero-padded line/column segments (e.g. `:00006`, `:0012`) from study case IDs so
        // inserting lines above an unrelated pre-existing proof finding never fabricates a "New"
        // regression during Judge verification.
        case.id.split(':').filter(|seg| !(seg.len() >= 4 && seg.bytes().all(|b| b.is_ascii_digit()))).collect::<Vec<_>>().join(":")
    };
    let mut finding = Finding::new(rule, &path, span, anchor, &subject, message);
    if !case.input.trim().is_empty() {
        finding.evidence.input = Some(case.input.clone());
    }

    for site in case.sites.iter().skip(1) {
        let w_path = RepoPath::new(site.path.clone());
        let w_span = resolve_span(program, &w_path, site.line, site.column);
        finding.witness.push(Witness { path: w_path, span: w_span, note: site.label.clone() });
    }
    for obs in case.observations.iter().filter(|o| !o.trim().is_empty()).take(MAX_OBSERVATIONS) {
        finding.witness.push(Witness { path: path.clone(), span, note: obs.clone() });
    }
    for alt in case.alternatives.iter().filter(|a| !a.breaks).rev().take(MAX_ALTERNATIVES) {
        let note = if alt.summary.trim().is_empty() {
            format!("safe alternative: {}", alt.label)
        } else {
            format!("safe alternative ({}): {}", alt.label, alt.summary)
        };
        finding.witness.push(Witness { path: path.clone(), span, note });
    }

    Some(finding)
}

fn emit_cases(rule: &'static Rule, program: &Program, mut cases: Vec<StudyCase>, out: &mut Vec<Finding>) {
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    for case in &cases {
        if let Some(finding) = witness_to_finding(rule, program, case) {
            out.push(finding);
        }
    }
}

macro_rules! proof_rule {
    ($name:ident, $id:literal, $priority:ident, $category:ident, $lane:ident, $engine:path, $summary:literal, $help:literal) => {
        pub static $name: Rule = Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: Priority::$priority,
            category: Category::$category,
            lane: Lane::$lane,
            shadows: &[],
            suppressible: true,
            max: None,
            run: Run::Program({
                fn run(program: &Program, out: &mut Vec<Finding>) {
                    emit_cases(&$name, program, $engine(program, None), out);
                }
                run
            }),
            rewitness: None,
        };
    };
}

pub static ABSENT_CONSUMER_BREAK: Rule = Rule {
    id: "absent-consumer-break",
    summary: "an exported TypeScript signature change breaks a synthesized downstream consumer even when base and head look mutually assignable",
    help: "preserve overload order and parameter/return compatibility for downstream type utilities such as Parameters<typeof fn> and wrapper functions",
    profile: None,
    priority: Priority::P1,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(|places: &Correspondence, out: &mut Vec<Finding>| {
        emit_cases(&ABSENT_CONSUMER_BREAK, places.after(), study::consumer::run(places.after(), Some(places.before())), out);
    }),
    rewitness: None,
};

proof_rule!(
    UTF8_CHUNK_BOUNDARY_CORRUPTION,
    "utf8-chunk-boundary-corruption",
    P1,
    Correctness,
    Local,
    study::chunks::run,
    "per-chunk UTF-8 decoding flushes incomplete multibyte sequences as U+FFFD when a stream splits across chunk boundaries",
    "keep a persistent StringDecoder('utf8') or TextDecoder('utf-8') with { stream: true } across chunks and flush once at EOF"
);

proof_rule!(
    CRASH_UNSAFE_PERSISTENCE,
    "crash-unsafe-persistence",
    P1,
    Errors,
    Shape,
    study::restart::run,
    "direct in-place file write or broken rename loses persisted state when a crash truncates the write mid-save",
    "write to a sibling temporary file in the same directory and atomically rename it over the target path"
);

proof_rule!(
    CI_TYPECHECK_BLIND_SPOT,
    "ci-typecheck-blind-spot",
    P2,
    Integrity,
    Shape,
    study::ci::run,
    "CI typecheck commands skip files covered by a declared sibling tsconfig, letting semantic type errors pass CI unnoticed",
    "add the minimal cover of tsc --noEmit -p <tsconfig> invocations to CI typecheck commands and avoid --noCheck or swallowed exit codes"
);

proof_rule!(
    FASTPATH_TRANSCRIPT_DIVERGENCE,
    "fastpath-transcript-divergence",
    P1,
    Correctness,
    Shape,
    study::parity::run,
    "an in-process fast path disagrees with its fallback subprocess stdout/stderr transcript on a proved input sequence",
    "align the fast-path output routing and formatting with the fallback baseline or route through one shared transcript builder"
);

proof_rule!(
    ASYNC_GENERATOR_CANCEL_DEADLOCK,
    "async-generator-cancel-deadlock",
    P1,
    Async,
    Shape,
    study::wake::run,
    "cancelling an async-generator stream leaves a pending wait unresolved before finally can release resources",
    "resolve or abort the pending wake promise when cancellation or disconnect arrives so the generator loop exits cleanly"
);

proof_rule!(
    MEMO_CACHE_KEY_OMISSION,
    "memo-cache-key-omission",
    P1,
    Correctness,
    Local,
    study::memo::run,
    "a memoized function omits an output-affecting input from its cache key or collapses distinct keys on NaN",
    "include every input that affects the computed result in the cache key and handle NaN without lossy string or equality collisions"
);

proof_rule!(
    MULTIVALUE_FIELD_LOSS,
    "multivalue-field-loss",
    P1,
    Correctness,
    Local,
    study::fields::run,
    "a FormData or URLSearchParams codec drops repeated values under the same key during round-trip serialization",
    "preserve repeated keys with getAll/append or an explicit multi-value representation instead of single-value get/set"
);

proof_rule!(
    STRICT_MODE_EFFECT_REPLAY_DRIFT,
    "strict-mode-effect-replay-drift",
    P1,
    Lifecycle,
    Local,
    study::replay::run,
    "a React Strict Mode double-invoked effect drifts the navigation destination or side effect across mount replay",
    "resolve relative destinations before the effect or guard replay with an explicit ref or idempotent cleanup"
);

proof_rule!(
    BACKING_BUFFER_RETENTION,
    "backing-buffer-retention",
    P2,
    Lifecycle,
    Local,
    study::buffers::run,
    "retaining a small typed-array subarray view pins a much larger backing ArrayBuffer in memory",
    "copy queued slices into right-sized owned Uint8Array buffers before storing them past the read window"
);

proof_rule!(
    DESTRUCTURING_ELISION_SLOT_SHIFT,
    "destructuring-elision-slot-shift",
    P1,
    Correctness,
    Local,
    study::bindings::run,
    "removing an unused array-destructuring binding without keeping its comma shifts every later destructured slot",
    "preserve elision commas when pruning unused bindings from array destructuring patterns"
);

proof_rule!(
    LEASE_DEADLINE_GAP,
    "lease-deadline-gap",
    P1,
    Async,
    Shape,
    study::leases::run,
    "client lease renewal timing leaves a gap past server expiry or can stall indefinitely on an unanswered reply",
    "renew with bounded margin before server expiry using a monotone clock and cap renewal reply waits"
);

proof_rule!(
    UNREAD_RESPONSE_BODY_LEAK,
    "unread-response-body-leak",
    P1,
    Lifecycle,
    Local,
    study::bodies::run,
    "an HTTP response body is left unread and uncancelled on an error, redirect, retry, or early-return path, leaking the connection",
    "drain or cancel response.body (for example await res.body?.cancel()) on every non-consuming exit path"
);

proof_rule!(
    SYMBOL_LOG_REDACTION_BYPASS,
    "symbol-log-redaction-bypass",
    P1,
    Integrity,
    Local,
    study::redaction::run,
    "log redaction walks only string keys while the formatter inspects enumerable Symbol keys, leaking secrets",
    "traverse Reflect.ownKeys or Object.getOwnPropertySymbols when redacting objects passed to util.inspect or console loggers"
);

proof_rule!(
    SCHEMA_ALLOF_FALSE_ACCEPT,
    "schema-allof-false-accept",
    P1,
    Contracts,
    Shape,
    study::schema::run,
    "JSON Schema allOf composition over closed and open branches falsely accepts properties rejected by the combined schema",
    "evaluate each allOf branch independently against its own closed property constraints instead of merging into a single open object"
);

proof_rule!(
    CONCURRENT_SCOPE_OWNERSHIP_LEAK,
    "concurrent-scope-ownership-leak",
    P1,
    Lifecycle,
    Shape,
    study::scopes::run,
    "out-of-order concurrent scope entry and exit corrupts the ambient predecessor chain or hides cleanup leaks",
    "track ownership per scope token and restore predecessor links safely even when nested or sibling scopes exit out of LIFO order"
);

proof_rule!(
    SQL_DROPPED_LIMIT_ZERO,
    "sql-dropped-limit-zero",
    P1,
    Correctness,
    Local,
    study::limits::run,
    "a truthiness check drops LIMIT 0 when building SQL queries, returning unbounded rows instead of an empty set",
    "check limit != null (or typeof limit === 'number') instead of truthiness so LIMIT 0 is emitted verbatim"
);

proof_rule!(
    ASYNC_PUBLICATION_BARRIER_RACE,
    "async-publication-barrier-race",
    P1,
    Async,
    Shape,
    study::publication::run,
    "concurrent lookups miss both primary and fallback registries while an async registration is suspended in flight",
    "publish an in-flight promise or shared barrier before suspending so concurrent readers await the same registration"
);

proof_rule!(
    HTTP_NEGOTIATION_SPECIFICITY_BUG,
    "http-negotiation-specificity-bug",
    P1,
    Correctness,
    Local,
    study::negotiation::run,
    "HTTP content negotiation violates RFC 9110 specificity or quality-value precedence for wildcard media ranges",
    "rank exact type/subtype matches ahead of type/* and */* per RFC 9110 before comparing q-values and fallback order"
);

proof_rule!(
    STREAM_PREMATURE_WRITE_BEFORE_DRAIN,
    "stream-premature-write-before-drain",
    P1,
    Async,
    Local,
    study::drain::run,
    "writing further chunks after stream.write() returns false without awaiting 'drain' breaks backpressure",
    "pause production and await the 'drain' event whenever stream.write() returns false"
);

proof_rule!(
    SSR_HYDRATION_MARKER_MISMATCH,
    "ssr-hydration-marker-mismatch",
    P1,
    Correctness,
    Local,
    study::hydration::run,
    "SSR hydration marker scanning miscounts nested comment boundaries, causing hydration tree drift",
    "track marker nesting depth across matching open and close comment tokens before concluding the hydrated range"
);

proof_rule!(
    SQL_UPSERT_CONFLICT_TRUNCATION,
    "sql-upsert-conflict-truncation",
    P1,
    Correctness,
    Local,
    study::upsert::run,
    "chained SQL upsert conflict clauses overwrite or drop earlier conflict actions across builder calls",
    "accumulate all conflict actions and target columns across chained builder calls rather than overwriting the active slot"
);

proof_rule!(
    SOURCEMAP_WRAPPER_OFFSET_DRIFT,
    "sourcemap-wrapper-offset-drift",
    P1,
    Correctness,
    Local,
    study::sourcemaps::run,
    "stack-frame remapping misapplies wrapper-prefix UTF-16 line or column offsets on first-line or later-line coordinates",
    "subtract the wrapper line offset for every line and subtract the wrapper column prefix only on the first wrapped line"
);

proof_rule!(
    ROUTE_HOOK_PATHNAME_MISMATCH,
    "route-hook-pathname-mismatch",
    P1,
    Correctness,
    Shape,
    study::route_match::run,
    "route selection and active-state hooks percent-decode pathnames differently, disagreeing on encoded segments or %2F delimiters",
    "share one pathname normalization and segment-decoding helper between router matching and active-link hooks"
);

proof_rule!(
    STALE_HANDLE_REMOVAL_NOTIFY,
    "stale-handle-removal-notify",
    P1,
    Lifecycle,
    Local,
    study::removal::run,
    "removing a stale handle evicts a newer registration under the same key or notifies subscribers with the wrong identity",
    "verify handle identity before deleting from the keyed registry and skip notifications when the handle was already superseded"
);

proof_rule!(
    CLAMPED_TIMER_RESET_CYCLE,
    "clamped-timer-reset-cycle",
    P1,
    Async,
    Local,
    study::countdown::run,
    "clamped setTimeout countdown resets or miscomputes remaining delay across chunks and never reaches the target deadline",
    "store an absolute deadline timestamp and schedule each clamped chunk from remaining = deadline - now until remaining <= 0"
);

proof_rule!(
    ARRAY_LENGTH_STRING_INVALIDATION,
    "array-length-string-invalidation",
    P1,
    Correctness,
    Shape,
    study::invalidation::run,
    "a reactive Proxy write trap compares array length keys lexicographically or misses deletions when length shrinks",
    "parse array indices numerically when comparing against the new length so shrinking an array invalidates every deleted index"
);

proof_rule!(
    SHADOWED_CONDITIONAL_EXPORT,
    "shadowed-conditional-export",
    P2,
    Contracts,
    Shape,
    study::export_order::run,
    "package.json#exports places default ahead of narrower conditions such as types or regenerates them in shadowed order",
    "order conditional exports from most specific to least specific with types first and default last in both package.json and its generator"
);

proof_rule!(
    REENTRANT_ONCE_CALLBACK,
    "reentrant-once-callback",
    P1,
    Lifecycle,
    Local,
    study::once::run,
    "a one-shot callback only marks itself stopped in finally, allowing synchronous reentrant triggers to invoke it twice",
    "claim or stop the one-shot handle before invoking the user callback so reentrant triggers are ignored immediately"
);

proof_rule!(
    SUBSCRIBE_GAP_STALE_SNAPSHOT,
    "subscribe-gap-stale-snapshot",
    P1,
    Lifecycle,
    Shape,
    study::subscribe_gap::run,
    "writes between observer construction and listener attachment leave the subscriber stuck on a stale snapshot",
    "re-read and reconcile the current store snapshot immediately after attaching the subscription listener"
);

proof_rule!(
    SUPERSEDED_STREAM_WRITE,
    "superseded-stream-write",
    P1,
    Async,
    Shape,
    study::latest::run,
    "a streaming submission sink omits or weakens the request-owner identity guard, letting an older superseded request overwrite a newer request's state",
    "guard every shared state or cache write inside the streaming sink with the exact per-request identity check (for example `if (ownerRef.current === requestController)`) before writing"
);

proof_rule!(
    HISTOGRAM_BUCKET_CONSERVATION,
    "histogram-bucket-conservation",
    P1,
    Correctness,
    Shape,
    study::histogram::run,
    "a histogram exporter drops a finite boundary or tail mass, overstates the overflow count, or emits duplicate +Inf/Infinity terminal labels",
    "skip non-finite/+Infinity bounds in the bucket loop, emit every finite boundary with count - prev, append total - prev for numeric exporters, and emit a single le=\"+Inf\" bucket for text exporters"
);

proof_rule!(
    HALF_OPEN_RANGE_ROUNDING,
    "half-open-range-rounding",
    P1,
    Correctness,
    Local,
    study::half_open::run,
    "half-open [min, max) float range mapping rounds 53-bit uniform draws to the excluded upper endpoint max",
    "when result >= max (with min < max and finite max), step down one IEEE-754 ULP (using -Number.MIN_VALUE for max === 0) or redraw in a rejection loop until result < max"
);

proof_rule!(
    DST_ELAPSED_TIME_DRIFT,
    "dst-elapsed-time-drift",
    P1,
    Correctness,
    Local,
    study::elapsed::run,
    "elapsed-time units (ms, seconds, minutes, hours) are added on a projected wall-clock Date or scaled wrongly, causing DST transition overshoot or drift",
    "apply elapsed-time units directly to the UTC epoch first, return immediately when no calendar parts exist, and only then project onto wall clock for calendar days/months/years"
);

proof_rule!(
    JSON_POINTER_RESOLUTION_BUG,
    "json-pointer-resolution-bug",
    P1,
    Correctness,
    Local,
    study::pointer::run,
    "local JSON Pointer (#/...) resolution walks only a fixed segment, rejects false Boolean schemas via truthiness, or unescapes ~0 before ~1",
    "split after #/, unescape ~1 to / before ~0 to ~ globally, walk every token with Object.hasOwn, and accept Boolean schema terminals"
);

proof_rule!(
    SAME_VALUE_ZERO_FOLDING,
    "same-value-zero-folding",
    P1,
    Correctness,
    Local,
    study::same_value::run,
    "a constant-value Set evaluator canonicalizes -0 to +0 via SameValueZero without tagging -0 on every numeric insertion path and restoring it on singleton readback",
    "tag -0 with a private sentinel Symbol using Object.is(v, -0) on every numeric Set.add path (literal, unary, binary, logical, call) and restore the sentinel to -0 on singleton readback"
);

proof_rule!(
    FRAGMENTED_PERMIT_DEADLOCK,
    "fragmented-permit-deadlock",
    P1,
    Async,
    Shape,
    study::semaphore::run,
    "a partitioned semaphore fragments released permits across multiple waiting partitions so pending drops to zero while every waiter remains blocked",
    "grant Math.min(waiter.permits, pending) in bulk, retain an unfinished partial owner across split and reentrant releases, and clear that slot on completion or cleanup"
);

proof_rule!(
    REPLACEMENT_TEMPLATE_DRIFT,
    "replacement-template-drift",
    P1,
    Correctness,
    Shape,
    study::replace_template::run,
    "passing a serialized value as a string replacement argument to String.prototype.replace/replaceAll triggers ECMAScript GetSubstitution (`$$`, `$&`, `$'`, `` $` ``) and silently corrupts configured inputs",
    "pass a replacer callback `() => serialized` (without invoking it eagerly) or escape every `$` with `.replace(/\\$/g, '$$$$')`"
);

proof_rule!(
    REUSED_EQUALITY_MATCH,
    "reused-equality-match",
    P1,
    Correctness,
    Local,
    study::equality_match::run,
    "structural Set or Map equality reuses matched right-hand entries across outer iterations or pops the tail without swapping in the matched index, turning multiset equality into asymmetric containment",
    "snapshot right-hand entries into an array and consume each matched index once via swap-and-pop (`remaining[i] = remaining[remaining.length - 1]; remaining.pop()`) or `remaining.splice(i, 1)`"
);

proof_rule!(
    ORPHANED_RESPONSE_COMPLETION,
    "orphaned-response-completion",
    P1,
    Async,
    Shape,
    study::response_completion::run,
    "an HTTP/streaming response handler only resolves its outer promise on `finish` while premature `close` aborts the inner writer and swallows AbortError, leaving the outer promise permanently pending",
    "attach `.finally(resolve)` or `.finally(() => resolve())` to the inner response-writer promise chain (or resolve on `close`) so premature client disconnects always settle the outer promise"
);

proof_rule!(
    THENABLE_SLOT_RELEASE,
    "thenable-slot-release",
    P1,
    Async,
    Shape,
    study::thenable_slot::run,
    "a concurrency-limiting semaphore guards slot retention with `instanceof Promise` or drops the thunk result before assimilation, releasing the slot early on structural thenables and exceeding capacity",
    "normalize every thunk result through `Promise.resolve(next.thunk())` (or check `typeof result?.then === 'function'`) and release the slot in both fulfill and reject handlers"
);

proof_rule!(
    LOGICAL_CLOCK_ID_REUSE,
    "logical-clock-id-reuse",
    P1,
    Correctness,
    Local,
    study::logical_clock::run,
    "a bit-packed logical-clock ID generator skips sequence-exhaustion carry on a backward or borrowed clock branch (or carries one call late), emitting the exact same packed ID twice",
    "reset sequence only on `now > lastTimestamp` and check `sequence >= M` carry (`lastTimestamp++; sequence = 0`) on every non-advancing clock reading without a separate backward-clock clamp branch"
);

proof_rule!(
    EXHAUSTED_RETRY_INPUT,
    "exhausted-retry-input",
    P1,
    Correctness,
    Shape,
    study::retry_input::run,
    "a retried transaction or suspended collection update consumes an outer `Iterable` inside its callback, losing one-shot generator input after rollback",
    "snapshot the `Iterable` eagerly (`Array.from(iter)`, `HashMap.fromIterable(iter)`, or `Array.from(iter).sort(...)`) before entering the suspended generator or `TxRef.update` callback"
);

proof_rule!(
    CAPTURED_GENERATED_CONSTANT,
    "captured-generated-constant",
    P1,
    Correctness,
    Shape,
    study::captured_constant::run,
    "a compiler or bundler constant-to-source emitter outputs bare shadowable global identifiers (`undefined`, `NaN`, `Infinity`, `-Infinity`) or wrong-sign infinities into an expression replacement, letting local bindings capture the injected value",
    "emit capture-free primitive expressions (`void 0`, `0/0`, `1/0`, `-1/0`), grouped where required for precedence or ASI safety, instead of bare global identifiers"
);

proof_rule!(
    CYCLIC_NEXT_HOP_RECONSTRUCTION,
    "cyclic-next-hop-reconstruction",
    P1,
    Correctness,
    Local,
    study::cyclic_next_hop::run,
    "all-pairs Floyd-Warshall binary64 relaxation installs a cyclic next-hop table that passes `dist[i][i] < 0` and loops forever in stateless reconstruction, or reverses tree-stack expansion into disconnected routes",
    "store immutable path-witness tree nodes during relaxation, push `(right, left)` onto an explicit LIFO stack so left expands first, and erase closed suffixes on repeated vertices"
);

proof_rule!(
    FORM_VALUE_REDECODE,
    "form-value-redecode",
    P1,
    Correctness,
    Shape,
    study::form_redecode::run,
    "a paired `URLSearchParams` decoder runs `decodeURIComponent` a second time on entry values that WHATWG `application/x-www-form-urlencoded` parsing already decoded, corrupting ordinary percent strings or throwing `URIError`",
    "remove the redundant `decodeURIComponent` call and consume the `URLSearchParams` entry value directly"
);

proof_rule!(
    POST_FLUSH_CURSOR_SKIP,
    "post-flush-cursor-skip",
    P1,
    Correctness,
    Shape,
    study::cursor_skip::run,
    "a job scheduler clears its main queue and resets its flush cursor to 0 before invoking post-flush callbacks while active-flush protection remains on, causing index 0 to be skipped by synchronous pre-drains and binary-search insertion",
    "reset the flush cursor to -1 before clearing the queue and invoking post-flush callbacks, and derive insertion and pre-drain start offsets from `cursor + 1` so an empty queue has no protected prefix"
);

proof_rule!(
    NAMESPACE_DEFAULT_SUBSTITUTION,
    "namespace-default-substitution",
    P1,
    Correctness,
    Shape,
    study::namespace_default::run,
    "a generated System.register setter assigns `mod.default || mod` or `mod.default ?? mod` without a subsequent copy loop restoring `default`, silently replacing explicit own falsy or nullish `default` exports with the entire namespace object",
    "test property presence (`\"default\" in mod ? mod[\"default\"] : mod`) instead of truthiness (`||`) or nullishness (`??`) when assigning the imported default slot"
);

proof_rule!(
    SPENT_THROTTLE_HANDLE,
    "spent-throttle-handle",
    P1,
    Async,
    Shape,
    study::spent_throttle::run,
    "a trailing-delivery one-shot timer throttle re-enters its wrapper on exact deadline delivery without clearing the spent timer handle first (or clears it only after re-entry), stranding buffered updates with zero live timers while work remains open",
    "clear the stored timer handle before re-entering the throttle wrapper in the setTimeout callback (or use an inclusive `now - last >= ms` elapsed check)"
);

proof_rule!(
    VALUED_BRANCH_PRUNING,
    "valued-branch-pruning",
    P1,
    Correctness,
    Local,
    study::trie_pruning::run,
    "deleting a key from a ternary search tree prunes a branch that still holds another key",
    "prune a reconstructed child only when its terminal value and all three child links are absent"
);

proof_rule!(
    REENTRANT_REVIVER_PATH_POLLUTION,
    "reentrant-reviver-path-pollution",
    P1,
    Correctness,
    Shape,
    study::reviver_pollution::run,
    "a deferred JSON/wire-protocol reviver invokes a nested parser sharing its outer deferred queue and writes back through a multi-segment path setter without placeholder identity or own-property prototype-key isolation, allowing reachable writes to Object.prototype or String.prototype",
    "isolate nested metadata parsing from the outer deferred queue (use plain JSON.parse or a reentrancy depth guard), verify own-property placeholder identity (`slot === entry`) before writing, and require Object.hasOwn plus __proto__/constructor/prototype guards in the path setter"
);

proof_rule!(
    QUOTED_METRIC_DESCRIPTION_LOSS,
    "quoted-metric-description-loss",
    P1,
    Correctness,
    Local,
    study::metric_quoting::run,
    "a quoted Server-Timing description loses data when parsed as an HTTP quoted string",
    "escape every backslash and double quote in the description before surrounding it with double quotes"
);

proof_rule!(
    INCREMENTAL_LINE_BREAK_DRIFT,
    "incremental-line-break-drift",
    P1,
    Correctness,
    Local,
    study::line_break::run,
    "an incremental edit leaves a cached line start inside a newly formed CRLF pair",
    "invalidate the line offsets when either edit boundary splits a CRLF pair in the updated text, including after deletion"
);

proof_rule!(
    MISSED_INITIAL_ABORT,
    "missed-initial-abort",
    P1,
    Async,
    Local,
    study::missed_abort::run,
    "a composed signal misses a prior abort or aborts on a live input",
    "check signal.aborted before registering each listener, forward the first abort immediately and stop registering listeners"
);
