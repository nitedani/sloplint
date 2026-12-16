<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="300">
  </picture>
</p>

`slopzero` is a pure-Rust static analyzer for TypeScript and JavaScript with a built-in TypeScript 7.1 type checker, cross-file dataflow and taint proofs, 57 whole-program offline proof engines, and 509 zero-config checks. Its refactor planner verifies multi-file patches against an in-memory copy of your repository before anything touches disk, with no AI service required.

```sh
pnpm dlx slopzero
pnpm dlx slopzero --diff main
pnpm dlx slopzero --fix
pnpm dlx slopzero --patch fixes.patch
pnpm dlx slopzero --format html > report.html
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/report-dark.png">
  <img alt="slopzero HTML report showing priority filters, a P1 floating-promise finding on checkout.ts with an inline verified diff, and Evidence disclosure" src="assets/report-light.png">
</picture>

## Cross-file bug proofs

`slopzero` tracks values, promises, and tainted inputs across imports, re-exports, and installed packages. When a caller passes a missing field or an unvalidated value into another file, the report prints the concrete failing input, a safe sibling call, and the step-by-step trace to the failing line.

- Cross-file null dereferences and impossible branches backed by witness inputs
- Installed dependency behavior via `node_modules` `LibrarySummaries`
- Unhandled promise rejections, async state races, and partial resource leaks in `Promise.all`
- Prototype pollution, unescaped dynamic `RegExp` inputs, `Set-Cookie` header overwrites, and Windows path slicing bugs

## Verified multi-file refactors

Every proposed edit is re-checked in memory with the type checker and full rule suite before it is offered. If two patches work alone but clash together, the planner drops the conflict and ships a clean combined end-state.

Structural moves include `BreakCycle` (extracting shared declarations into a new module and rewiring imports), `SplitModule`, `SynthesizeUnion`, and AST clone extraction alongside local async, safety, and type fixes. Apply them directly with `slopzero --fix`, preview touched files with `slopzero --fix --dry-run`, export a `git apply` diff with `slopzero --patch fixes.patch`, or restrict changes by rule with `--fix-rules`.

The standalone HTML report includes an offline **Patch** view with a cycle-break preview, collapsible refactor picker, `Download patch` and `Copy patch` export, and syntax-highlighted diffs.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/diff-studio-dark.png">
  <img alt="slopzero Patch view showing five edited files, cycle resolution from 2 to 0, health rising from 55 to 97, Download patch and Copy patch controls, and syntax-highlighted diffs" src="assets/diff-studio-light.png">
</picture>

## Whole-program offline proof engines

All 57 deterministic whole-program proof engines run **automatically on every `slopzero` scan** (and `absent-consumer-break` runs automatically on `--diff`) with zero extra flags, emitting findings only for mathematically proved bugs with concrete counterexamples and source sites:

| Rule | What it proves offline |
|---|---|
| `absent-consumer-break` | Synthesizes absent TypeScript callers on native TS 7.1 in `--diff` mode to expose breaking signature changes even when old and new functions look mutually assignable |
| `utf8-chunk-boundary-corruption` | Exhausts multi-byte UTF-8 chunk boundaries to catch streaming decoders that silently corrupt characters |
| `crash-unsafe-persistence` | Simulates mid-write crashes across byte prefixes to prove non-atomic state persistence loses data |
| `ci-typecheck-blind-spot` | Evaluates every `tsconfig` selected by CI scripts, injects semantic type mutants, and computes the minimal cover for blind files |
| `fastpath-transcript-divergence` | Runs product-automaton BFS over shared stdout/stderr transcripts to prove whether an in-process fast path disagrees with its subprocess baseline |
| `async-generator-cancel-deadlock` | Solves closed-wait Horn clauses on async-generator streams to catch cancellation deadlocks before `finally` releases pending holds |
| `memo-cache-key-omission` | Proves when a memoized function omits an output-affecting option from its cache key or collapses keys on `NaN` |
| `multivalue-field-loss` | Exhausts all 341 finite multi-value `FormData`/`URLSearchParams` sequences to expose repeated-key `getAll` data loss |
| `destructuring-elision-slot-shift` | Proves tree-shaker array-destructuring comma-elision slot shifts across arities 2–6 |
| `strict-mode-effect-replay-drift` | Proves React Strict Mode effect replay destination drift across the 48-mount navigation matrix |
| `backing-buffer-retention` | Proves hidden backing-`ArrayBuffer` retention across queued typed-array views and Pareto copy schedules |
| `lease-deadline-gap` | Solves closed-form and Floyd–Warshall DBM lease inequalities to expose client-renew vs server-expiry gaps and unanswered-reply stalls |
| `unread-response-body-leak` | Solves HTTP response-body ownership transfer and cancellation across error, redirect, retry, and abort paths |
| `symbol-log-redaction-bypass` | Proves log-redactor vs formatter traversal disagreements across enumerable Symbol keys (`util.inspect` vs `JSON.stringify`) |
| `schema-allof-false-accept` | Proves JSON Schema `allOf` closed×open composition acceptance-boundary false accepts across all 1,024 finite 3-key cases |
| `concurrent-scope-ownership-leak` | Replays all 576 out-of-order concurrent scope entry/exit schedules to expose predecessor-chain corruption and quiescence-hidden cleanup leaks |
| `sql-dropped-limit-zero` | Solves SQL pagination cardinality across simple `SELECT` and `UNION ALL` blocks to catch dropped `LIMIT 0` clauses without flagging `OFFSET 0` |
| `async-publication-barrier-race` | Explores run-to-suspension async queue-take schedules to expose concurrent registry lookup misses while registration is in flight |
| `http-negotiation-specificity-bug` | Proves RFC 9110 §12.5.1 HTTP content-negotiation specificity & quality selection across the 4,800-request wildcard matrix |
| `stream-premature-write-before-drain` | Proves Node/Web stream backpressure violations and premature writes before `'drain'` across 126 chunk sequences × H ∈ {1, 2, 3} |
| `ssr-hydration-marker-mismatch` | Proves SSR hydration comment-nesting & marker-depth parity across all balanced forests (0–4 nested pairs) via bounded DFA intersection |
| `sql-upsert-conflict-truncation` | Proves SQL upsert conflict-action preservation across chained builder methods and dialect joins over 158 clause lists and 1,264 conflict masks |
| `sourcemap-wrapper-offset-drift` | Proves stack-frame wrapper-prefix UTF-16 offset composition and ECMA-426 source-map remap fidelity across first-line and later-line coordinates |
| `route-hook-pathname-mismatch` | Proves route-selection vs active-state hook pathname percent-decoding parity across the 135-path matrix (lost matches, changed captures, and `%2F` preservation) |
| `stale-handle-removal-notify` | Proves keyed handle-registry stale removal identity and subscriber observation soundness via bounded handle-history BFS (`<= 4,096` states) |
| `clamped-timer-reset-cycle` | Proves multi-chunk clamped `setTimeout` countdown termination and elapsed-time reset cycles across the 24-point canonical grid |
| `array-length-string-invalidation` | Proves reactive Proxy read-trap to array-length write-trap invalidation fidelity across 89,440 `(L, d, i)` triples × string/numeric writes |
| `shadowed-conditional-export` | Proves ordered `package.json#exports` condition reachability (shadowed `types` branches after `default`) and build-hook generator drift |
| `reentrant-once-callback` | Proves reentrant one-shot callback invocation bounds across 484 explicit-stack histories (catching synchronous reentry before `finally` cleanup) |
| `subscribe-gap-stale-snapshot` | Proves external-store subscription-gap stale snapshots between observer construction and listener attachment across 6,652 write histories |
| `superseded-stream-write` | Explores all 14,012 ordered-start streaming request interleavings to catch superseded requests overwriting a newer submission's state when writes omit or weaken the ownership identity check |
| `histogram-bucket-conservation` | Proves histogram producer-to-exporter bucket boundary, per-bucket mass conservation, and single terminal `le="+Inf"` label preservation across `<= 32` affine cuts and 2,540 concrete grids per exporter |
| `half-open-range-rounding` | Proves IEEE-754 binary64 half-open `[min, max)` rounding violations over the full 53-bit fraction lattice (`4.75 × 10¹⁸` decisions across 528 integer pairs plus boundary intervals) |
| `dst-elapsed-time-drift` | Proves DST elapsed-time arithmetic drift across 174,182,400,504 millisecond decisions via exact piecewise-affine interval splitting (3,793 intervals) |
| `json-pointer-resolution-bug` | Proves exact node-identity local JSON Pointer (`#/...`) traversal, Boolean schema leaf handling, and RFC 6901 `~1`/`~0` escape ordering across 576 finite tree queries plus empty-token `#/$defs/` checks |
| `same-value-zero-folding` | Proves ECMAScript `SameValue` `-0` vs `+0` constant-folding fidelity across 17,607 expression and conditional-join decisions (14,691 depth-2 expressions + 2,916 joins) |
| `fragmented-permit-deadlock` | Exhausts all 15,744 finite release histories (1,274 whole-release + 14,470 split-release) to prove partitioned-semaphore permit fragmentation deadlocks and discarded partial-owner regressions |
| `replacement-template-drift` | Evaluates exact ECMAScript `GetSubstitution` (`$$`, `$&`, `` $` ``, `$'`) across 3,906 paths to prove when `String.prototype.replace`/`replaceAll` string arguments corrupt serialized values |
| `reused-equality-match` | Proves structural `Set` and `Map` multiset equality consumption across all 77,286 equal-length pairs (cardinalities 0–4) to catch reused right-hand matches and unswapped tail pops |
| `orphaned-response-completion` | Proves permanently pending outer response-completion promises across 157 canonical write/drain/disconnect histories via bounded event-product BFS (`<= 512` states), catching premature client disconnects that retire `finish` and broken `.finally(() => resolve)` / `.catch(resolve)` chains |
| `missing-generated-value-encoder` | Proves missing column driver encoders on generated SQL update hook values across 201,312 multi-dialect update matrices and consolidates clean builders via a dual-oracle 55,314-trace and export-map equivalence prover |
| `thenable-slot-release` | Exhausts all 9,324 finite concurrency schedules (`C = 1..=3`, 1–4 jobs × 6 job classes × 2 settlement policies) to prove when a semaphore releases slots early on structural thenables or dropped thunk results |
| `logical-clock-id-reuse` | Summarizes all 132 finite clock histories (42 behind, 84 ahead, 6 held) in O(1) to prove when bit-packed Snowflake / logical-clock ID generators skip sequence-exhaustion carry and emit duplicate packed IDs |
| `exhausted-retry-input` | Proves retried STM/transactional one-shot `Iterable` exhaustion across 6,270 finite batch/retry matrices (and verifies 4-file snapshot consolidation via `Judge` plus an independent 800-trace symbolic equivalence oracle) |
| `captured-generated-constant` | Evaluates emitted constant expressions across all 216 `(constant, local-shadowing environment, value/reciprocal observation)` decisions to prove when bare `undefined`, `NaN`, `Infinity`, or `-Infinity` identifiers capture local bindings or flip signed zero |
| `cyclic-next-hop-reconstruction` | Proves IEEE-754 binary64 Floyd-Warshall relaxation + path-reconstruction termination and edge continuity across all 1,105 deduplicated 0–3-edge graphs, catching cyclic next-hop tables passing `dist[i][i] < 0` and reversed tree-stack pushes |
| `form-value-redecode` | Exhausts all 9,302 WHATWG `URLSearchParams` round-trip decisions (`4,651` non-numeric words of lengths `0..=4` over `['%', '4', '0', 'F', 'a', '+', 'x', ' ']` × single field and repeated key) to prove when a paired decoder re-runs `decodeURIComponent` and corrupts percent strings or throws `URIError` |
| `inherited-error-node` | Checks 4,368 issue histories per formatter for inherited child lookups and verifies shared own-property walks over 16 symbolic cases and 8,578 histories |
| `schema-length-unit-drift` | Exhausts 24,024 finite Unicode decisions (`364` words × `11` limits × `3` checks × `{runtime, compiled}`) to prove UTF-16 `.length` vs JSON Schema Unicode scalar drift and consolidates repaired checks via a dual-oracle 2,376-trace equivalence prover |
| `post-flush-cursor-skip` | Exhausts all 2,652 finite scheduler histories (lengths 1–4 × ID permutations × pre-job masks across idle, running, and post-flush phases with and without explicit pre-drain) to prove when resetting a cleared queue's cursor to `0` instead of `-1` protects empty slot `0` and skips pre-drains or misorders queued jobs |
| `missed-initial-abort` | Checks 13 histories of one or two native signals to catch missed or premature cancellation when composing them |
| `namespace-default-substitution` | Re-parses generated `System.register` setter templates and exhausts all 134 finite setter-delivery histories per branch (268 across selected + enumerate branches) to prove when `mod.default \|\| mod` or `mod.default ?? mod` replaces explicit own falsy/nullish `default` exports without a restoring property-copy loop |
| `quoted-metric-description-loss` | Checks up to 2,730 round trips through the Server-Timing quoted-string parser to find descriptions damaged by incomplete escaping |
| `valued-branch-pruning` | Checks 33,320 ternary search tree deletions against an ordered map to prove when pruning erases a surviving key |
| `spent-throttle-handle` | Exhausts all 468 finite timer schedules (1–4 updates over `{0, 1, W-1, W, W+1}` gaps × 3 delivery delays) to prove when a trailing-delivery one-shot throttle re-enters without clearing its spent handle first and strands buffered updates with zero live timers |
| `reentrant-reviver-path-pollution` | Exhausts 1,550 finite nested path-traversal states plus 775 non-reentrant `JSON.parse` controls to prove when a reentrant deferred reviver paired with an unguarded or `__proto__`-only multi-segment path setter violates `Object.prototype` / `String.prototype` isolation |
| `incremental-line-break-drift` | Checks 55,520 edits for a cached line start inside a CRLF pair formed by insertion, replacement or deletion |

## How slopzero compares

[ESLint](https://eslint.org/docs/latest/use/core-concepts/) has the widest plugin ecosystem, [Biome](https://biomejs.dev/guides/linter/) pairs fast linting with formatting, [Oxlint](https://oxc.rs/docs/guide/usage/linter/type-aware) brings fast syntax and type-aware lint rules, and [Knip](https://knip.dev/) specializes in unused files, exports, and dependencies. `slopzero` focuses on whole-program proofs and verified refactors that single-file linters do not attempt.

| Capability | slopzero | ESLint | Biome | Oxlint | Knip |
|---|---|---|---|---|---|
| Single native binary, zero config | Yes | No | Yes | Yes | No |
| Built-in TypeScript 7.1 type checker | Yes | Via plugin | Partial | Via plugin | Via TypeScript |
| Cross-file null and taint witness traces | Yes | No | No | No | No |
| `node_modules` `LibrarySummaries` analysis | Yes | No | No | No | No |
| In-memory verified multi-file refactors | Yes | No | No | No | No |
| Offline HTML report and selective `.patch` studio | Yes | No | No | No | No |
| Git `patch-pileup` and diff-closure checks | Yes | No | No | No | No |
| Unused files, exports, and module cycles | Yes | Via plugins | Partial | Partial | Yes |
| Markdown and code comment checks | Yes | Via plugins | No | No | No |
| Code formatting | No | No | Yes | No | No |

## Measured performance

| Benchmark or metric | Measured result |
|---|---|
| Telefunc (warm analysis) | 1.4 s |
| Vike (warm analysis) | 3.5 s |
| Shareable HTML via `--format html` (gzip+base64) | ~80% smaller |
| Required config files | 0 (single Rust binary) |

## Pull requests and coding agents

Add [the review workflow](.github/workflows/slopzero.yml) to your default branch (or run `slopzero --init-github`). [GitHub Actions](docs/cli.md#github-actions) scans ready pull requests against the base revision, checks whether disappeared findings were fixed or merely moved, and updates one comment with no GitHub App or secrets required.

For local reviews and coding agents, `slopzero --format html > report.html` generates the compact interactive report and embeds the exact `--format json` payload gzip+base64-encoded inside `<script type="application/gzip+base64" id="slopzero-data-gz">`. Agents run one scan, hand the HTML report to the user, and decode the embedded JSON directly ([CLI reference](docs/cli.md#output)).

[Install and configure](docs/cli.md) · [509 rules](docs/rules.md) · [How it works](docs/architecture.md) · [MIT](LICENSE)
