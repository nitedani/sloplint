# Using slopzero

## Install

```sh
pnpm add -D slopzero
pnpm exec slopzero
```

For a standalone binary, [download a release](https://github.com/nitedani/slopzero/releases/latest) or run `cargo install --git https://github.com/nitedani/slopzero`. Releases cover Linux and macOS on x64 and arm64, and Windows on x64.

The binary includes a parser and a type checker. It works without Node or an installed dependency tree. An available `node_modules` gives a local scan access to package declarations and implementations.

## Review a change

```sh
slopzero --diff main
slopzero --diff origin/main...HEAD --fail-on p2
```

The first command compares the working tree with the merge base of `main` and `HEAD`. The second checks the committed branch. Use `A..B` to compare two exact commits.

The base supplies the configuration and allowlist (`--allow` cannot be combined with `--diff`). The report shows new and worsened findings. If a finding disappears, slopzero checks whether the change fixed it, masked it or moved it elsewhere.

## GitHub Actions

Copy [the workflow](../.github/workflows/slopzero.yml) to `.github/workflows/slopzero.yml` on your default branch. To create it locally, run `slopzero --init-github`. To open a prefilled GitHub editor, follow the link from `slopzero --init-github=link`.

When a pull request is ready, `github-actions[bot]` updates one comment and links to the scanned lines. New commits trigger another review. The workflow saves the full JSON report as an artifact. Findings alone do not fail the job.

The read-only job runs the latest published Linux binary against the two GitHub revisions. It never checks out or executes the proposed code. A separate job has permission to update the comment. The workflow uses the repository’s built-in token.

## Output

| Command | Result |
|---|---|
| `slopzero` | Terminal report with every finding and verified fixes (default `20s` budget) |
| `slopzero --fix` | Apply every verified fix and refactor from the combined end-state directly to disk (like `eslint --fix`) |
| `slopzero --fix --dry-run` | Preview affected files, rules and line stats without modifying any files on disk |
| `slopzero --patch fixes.patch` | Write the composed verified fixes as a `git apply`-compatible unified diff without mutating the repository |
| `slopzero --fix --fix-rules unused-binding,floating-promise` | Apply (or export with `--patch`) only verified moves targeting the named rules |
| `slopzero --diff origin/main` | New and worsened findings since the merge base with `origin/main` |
| `slopzero --format html > report.html` | Self-contained HTML report for user review that also embeds the exact `--format json` payload in `<script type="application/json" id="slopzero-data">` (required for AI agents presenting results to users) |
| `slopzero --format html --compact > report.html` | Offline HTML report with gzip+base64-compressed payloads in `#slopzero-data-gz` and `#slopzero-view-gz` (~80% smaller, decoded in modern browsers) |
| `slopzero --format json --budget 60s > report.json` | Headless JSON report for CI and scripts without a human viewer |
| `slopzero --format sarif > report.sarif` | SARIF 2.1.0 results for code scanning |
| `slopzero packages/app` | Findings under one path, with callers elsewhere in the repository |
| `slopzero --only floating-promise,swallowed-error` | Only the named rules |
| `slopzero --budget none` | Check every candidate fix with no time limit |
| `slopzero --study consumers --diff origin/main` | Run the absent-consumer TypeScript study between revisions |
| `slopzero --study chunks` | Run the UTF-8 chunk-boundary partition study |
| `slopzero --study restart` | Run the mid-save crash and recovery study |
| `slopzero --study ci` | Prove CI typecheck tsconfig coverage and synthesize minimal cover |
| `slopzero --study parity` | Prove fast-path vs fallback stderr transcript equivalence via 4-register product BFS |
| `slopzero --study wake` | Prove async-generator cancellation deadlocks and synthesize wake edge |
| `slopzero --study memo` | Prove cache-key input omissions and lossy NaN collisions via two-call replay |
| `slopzero --study fields` | Prove FormData / URLSearchParams multi-value codec fidelity across all 341 finite sequences |
| `slopzero --study replay` | Prove React Strict Mode effect replay destination drift across the 48-mount navigation matrix |
| `slopzero --study buffers` | Prove hidden backing-ArrayBuffer retention across queued typed-array views and Pareto copy schedules |
| `slopzero --study bindings` | Prove tree-shaker array-destructuring comma-elision slot shifts across arities 2–6 |
| `slopzero --study leases` | Prove client-renew vs server-expire lease deadline gaps, ties, and unanswered-reply stalls via closed-form and DBM timing analysis |
| `slopzero --study bodies` | Prove HTTP response-body ownership and unread cancellation obligations across redirect loops, helper handoffs, and pre-reader throws |
| `slopzero --study redaction` | Prove log-redactor vs formatter traversal disagreements across enumerable Symbol keys (`util.inspect` / `console.log` vs `JSON.stringify`) |
| `slopzero --study schema` | Prove JSON Schema `allOf` closed×open composition acceptance-boundary false accepts across all 1,024 finite 3-key cases and reachable exports |
| `slopzero --study scopes` | Prove concurrent scope ownership & predecessor-chain corruption across all 576 out-of-order entry/exit schedules (including quiescence-hidden leaks) |
| `slopzero --study limits` | Prove SQL pagination cardinality and dropped `LIMIT 0` queries across simple `SELECT` and `UNION ALL` compound blocks |
| `slopzero --study publication` | Prove async queue-take vs publication-barrier races where concurrent imports miss both primary and fallback registry lookups while registration is in flight |
| `slopzero --study negotiation` | Prove RFC 9110 §12.5.1 HTTP content-negotiation specificity & quality selection across the 4,800-request wildcard matrix and 320 no-wildcard controls |
| `slopzero --study drain` | Prove Node/Web stream backpressure and premature writes before `'drain'` across 126 chunk sequences × H ∈ {1, 2, 3} and bounded product-graph SCC analysis |
| `slopzero --study hydration` | Prove SSR hydration comment-nesting & marker-depth parity across all balanced forests (0–4 nested pairs) via bounded DFA language intersection |
| `slopzero --study upsert` | Prove SQL upsert conflict-action preservation across chained builder methods and dialect joins over the 3-key 8-mask conflict model (158 clause lists, 1,264 cases) |
| `slopzero --study sourcemaps` | Prove stack-frame wrapper-prefix UTF-16 offset & ECMA-426 source-map remap fidelity across first-line and later-line coordinates |
| `slopzero --study route-match` | Prove route-selection vs active-state hook pathname percent-decoding parity across the bounded 135-path matrix (lost matches, changed captures, and `%2F` delimiter preservation) |
| `slopzero --study removal` | Prove keyed handle-registry stale removal identity & subscriber observation soundness via bounded handle-history BFS (`<= 2` keys, `<= 6` calls, `<= 6` handles, `<= 4,096` states) |
| `slopzero --study countdown` | Prove multi-chunk clamped `setTimeout` countdown termination and elapsed-time reset cycles across the 24-point canonical grid and interval-split safe-integer domain |
| `slopzero --study invalidation` | Prove reactive Proxy read-trap to array-length write-trap invalidation fidelity across all 89,440 `(L, d, i)` triples x string/numeric writes (lexicographic missed deletions and excess invalidations) |
| `slopzero --study export-order` | Prove ordered `package.json#exports` reachability (shadowed `types` / narrower branches after `default`) and static build-hook generator regeneration drift |
| `slopzero --study once` | Prove reentrant one-shot callback invocation bounds across 484 explicit-stack histories (detecting synchronous reentry before `finally` cleanup vs pre-callout claim/stop) |
| `slopzero --study subscribe-gap` | Prove external-store subscription-gap stale snapshots between observer construction and listener attachment across all 6,652 bounded write histories (`0..=5` writes over `{0, 1, 2}`, 2,005 empty-gap controls) |
| `slopzero --study all --format html > study.html` | Run all studies and render the interactive HTML Study Laboratory |

Every enabled rule always runs and every finding is always reported in full. `--budget` (`20s` default, `60s`, `1m`, `500ms`, or `none`) bounds how long slopzero spends checking candidate fixes; it never drops findings and never changes the exit code.

`--study <consumers|chunks|restart|ci|parity|wake|memo|fields|replay|buffers|bindings|leases|bodies|redaction|schema|scopes|limits|publication|negotiation|drain|hydration|upsert|sourcemaps|route-match|removal|countdown|invalidation|export-order|once|subscribe-gap|all>` runs deterministic offline studies and renders `--format text`, `--format json`, or `--format html` (including `--compact`). Study runs always exit `0` on completion (outside `--fail-on`) and reject `--fix`, `--patch`, `--update-allow`, and `--format sarif` with exit `2`.

Use `--fix --dry-run` to preview planned file modifications, additions, deletions and line counts without writing to disk. Use `--patch <FILE>` to export the composed diff for `git apply` without mutating the working tree. Add `--fix-rules <RULES>` (comma-separated or repeated) to restrict `--fix` or `--patch` to verified moves for those rules.

The process exits with `0` below the threshold, `1` when a finding reaches it, or `2` for an input, configuration or Git error. The default threshold is `p1`. Use `--fail-on p2` for P1 and P2, `--fail-on none` to collect a report regardless of priority, or `--strict` to apply strict limits and exit `1` on any finding.

### Reviewing HTML

Open `report.html` in a browser or embedded viewer to filter by search, priority, rule, or scope, and inspect individual or combined patches. Use **Copy finding for agent** to copy the full path, source and trace. Use **←** and **→** to step between findings and **Esc** to return to the list. **Show all** expands the list. **All diffs** shows the full file-by-file combined diff with per-file `+`/`-` stats, jump list, collapse controls, unified/split layout, and **Copy full patch**.

### Reading the report from a program or AI agent

AI agents presenting results to a user MUST run `slopzero --format html > report.html` once, present `report.html` to the user, and parse the exact `--format json` document embedded inside:

```html
<script type="application/json" id="slopzero-data"> ... </script>
```

Never run `slopzero` twice for `--format json` and `--format text`. Use `--format json` only in headless CI or scripts with no human viewer. Pass `--compact` with `--format html` when sharing smaller offline reports: the same JSON payload is gzip-compressed and base64-encoded inside `<script type="application/gzip+base64" id="slopzero-data-gz">`.

- `findings` lists every finding with its location, priority, impact and trace.
- `moves` lists every verified fix and its `patchId`.
- `plan.endstate.patchId` names the combined patch in `plan.patches` (`null` when there is none).
- `plan.budget` reports `limit_ms`, `analysis_ms`, `planning_ms`, `complete`, `rounds`, `judge_runs`, and `fixes` (`found`, `checked`, `rejected`, `not_reached`).
- For `plan.constraintVersion` 2, each node's `requiresAny` lists prerequisites as a disjunction of conjunctions (for example, `[[1, 2], [4]]` means both 1 and 2, or 4); `benefitsAfter` lists optional improvements.

## Configuration

Run `slopzero --init` to create `.slopzero.toml` at the repository root.

```toml
fail_on = "p2"
budget = "20s"
exclude = ["scripts/**"]

[rules]
"console-log" = "off"
"cognitive-complexity" = { priority = "p2", max = 30 }

[[layer]]
name = "ui"
paths = ["src/components"]

[[layer]]
name = "domain"
paths = ["src/domain"]
```

List layers from highest to lowest. To suppress one finding, name the rule and give a reason.

```ts
// slopzero-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

To track existing findings as a baseline, run `slopzero --update-allow .slopzero.allow` and review the resulting keys before committing them.
