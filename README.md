<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="376">
  </picture>
</p>

<p align="center"><strong>A whole-program TypeScript and JavaScript linter that proves refactors before it suggests them.</strong></p>

<p align="center">
  <a href="https://www.npmjs.com/package/slopzero"><img alt="npm version" src="https://img.shields.io/npm/v/slopzero?style=flat-square&amp;color=f06a35&amp;labelColor=343b44"></a>
  <a href="https://github.com/nitedani/slopzero/actions/workflows/ci.yml"><img alt="CI on main" src="https://img.shields.io/github/actions/workflow/status/nitedani/slopzero/ci.yml?branch=main&amp;style=flat-square&amp;label=CI&amp;labelColor=343b44&amp;color=427453"></a>
  <a href="LICENSE"><img alt="MIT license" src="https://img.shields.io/badge/license-MIT-586675?style=flat-square&amp;labelColor=343b44"></a>
</p>

```sh
pnpm dlx slopzero                          # lint the repository you are in
pnpm dlx slopzero --format html > lint.html
pnpm dlx slopzero --diff main              # only what this branch adds or makes worse
```

One binary reads every file, links imports, calls and types across the repository and reports two kinds of results. Bugs it can show a path for, such as an unhandled promise or a resolver that never settles. Refactors it played on a model of the repository first, such as breaking an import cycle, splitting a module or replacing flag fields with a union.

## On a real repository

[vike](https://github.com/vikejs/vike) at `d0259b6`, 1,682 files, shortened:

```text
== Refactors: 18 independent group(s); apply in any order or in parallel ==

Applying all 19 non-conflicting move(s) together: files in a cycle 31 → 2, cures 24 finding(s),
cuts 6 impossible state(s), 0 regressions

1. packages/vike/src/server/runtime/globalContext.ts: clears 2 finding(s) (P2 ×2), 20 file(s) leave a cycle
   impact 87005
   break-cycle: 11 declarations in 3 files call each other, so moving code alone leaves this knot …   cycle 20 → 0 files
   move `debug`, `globalObject`, … (5 declarations, 41 lines) from globalContext.ts to a new module beside it
   invert `renderPageServer_universal` → `renderPageServer`: it takes `renderPageServer` as a parameter
      Or instead: break-cycle at packages/vike/src/server/runtime/globalContext.ts: 4 more file(s) edited, 138 more line(s) moved
```

Each refactor is listed once. `Unlocks:` follows a move that pays more after it, and `Or instead:` shows only how an alternative differs. Moves that the checker could not prove are listed separately under `Advice`.

The HTML report is one offline file. It shows each refactor's edits as before and after (side by side or unified, with Copy), steps through a bug's trace one source line at a time and loads 1,549 local findings a page at a time from data embedded in the page.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/showcase-html-dark.png">
  <img alt="slopzero's HTML report on vike: the composed end state, then the global context cycle cut with its impact and proof." src="assets/showcase-html-light.png" width="100%">
</picture>

## Ranking

Every list uses one number. A finding's impact is `severity × proof × blast × measure`:

| Factor | Values |
|---|---|
| severity | P1 1000, P2 100, P3 10, P4 1 |
| proof | traced path or exact graph fact 4, type checker 3, closed-world count 2, heuristic 1 |
| blast | `1 + log2(1 + production users)`, ×2 when production code reaches it, ÷2 in tests and `examples/` |
| measure | `1 + log2(measure)`: files in a cycle, states, complexity |

A refactor target or cluster scores the sum of its findings. A refactor is worth the impact it cures plus half of what each move it unlocks cures, per step. A traced production P1 ranks above a P1 in an example script and above thirty P3 style findings.

## Speed and precision

Full scans on real TypeScript repositories (byte-identical output at 1 and 32 threads):

| Repository | Wall time | Size | Cyclic files cut | Proven moves |
|---|---:|---:|---:|---:|
| [telefunc](https://github.com/brillout/telefunc) | 1.0 s | 741 files | 3 → 0 | 24 |
| [vike-react](https://github.com/vikejs/vike-react) | 1.0 s | 389 files | 0 → 0 | 4 |
| [vike](https://github.com/vikejs/vike) | 8.5 s | 1,682 files | 31 → 2 | 21 |
| openagent | 4.5 s | 1,801 files | 15 → 8 | 30 |

Across 18 open [telefunc](https://github.com/brillout/telefunc) pull requests (`--diff`), 3 of 4 reported P1 findings are real bugs (75% precision, 16 of 18 PRs pass the default P1 gate).

## Install

```sh
pnpm add -D slopzero                       # or npm, yarn, bun
cargo install --git https://github.com/nitedani/slopzero
```

Prebuilt binaries cover Linux and macOS (x64, arm64) and Windows (x64). The binary bundles the parser and type checker and runs without Node or `node_modules`. Installed dependencies give the checker their types.

## Usage

```sh
slopzero packages/app                      # report findings under this path
slopzero --format json                     # schema 6: findings, targets, moves, plan.dag, plan.endstate, plan.advice
slopzero --format sarif                    # fixes for text edits, codeFlows for traces and cycles
slopzero --top 20                          # the 20 highest-impact items of each list
slopzero --lane shape --summary
slopzero --fail-on p2                      # exit 1 on P1 or P2
slopzero --only floating-promise,swallowed-error
slopzero --explain param-mutation
```

Every format carries every finding and move. `--top N` is the only limit and applies to text and HTML. Exit code 1 means a finding reached `--fail-on` (default `p1`), 0 means none did, and 2 is a usage, configuration or Git error.

In CI:

```yaml
- uses: actions/checkout@v4
  with:
    fetch-depth: 0
- run: pnpm dlx slopzero --diff origin/${{ github.base_ref }}
```

`--diff` takes the base's `.slopzero.toml` and `.slopzero.allow`, so a pull request cannot lower its own bar. Its `closed:` line says whether each finding that disappeared was cured, hidden by a suppression or moved somewhere else.

## Configuration

`slopzero --init` writes a commented `.slopzero.toml`:

```toml
fail_on = "p2"
exclude = ["scripts/**"]

[rules]
"console-log" = "off"
"cognitive-complexity" = { priority = "p2", max = 30 }

[[layer]]                                  # top layer first
name = "ui"
paths = ["src/components"]
[[layer]]
name = "domain"
paths = ["src/domain"]
```

A suppression names the rule and gives a reason:

```ts
// slopzero-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

`slopzero --update-allow .slopzero.allow` records today's findings as a baseline.

## Rules

slopzero has 406 rules, all on by default. The [rule reference](docs/rules.md) lists each rule's priority and what it checks.

| Category | Rules | For example |
|---|---|---|
| correctness | 115 | `identical-branches`, `ignored-pure-return`, `unsafe-html-sink` |
| errors | 23 | `swallowed-error`, `dropped-error-cause`, `silent-guard` |
| async | 29 | `floating-promise`, `await-in-loop`, `stale-check-after-await` |
| lifecycle | 27 | `leaked-listener`, `rules-of-hooks`, `missing-jsx-key` |
| types | 39 | `any-type`, `double-cast`, `unnecessary-condition` |
| tests | 24 | `focused-test`, `tautological-assertion`, `deleted-assertion` |
| architecture | 43 | `module-cycle`, `unused-export`, `layer-inversion` |
| duplication | 8 | `duplicate-code`, `near-duplicate`, `asymmetric-clone-edit` |
| contracts | 32 | `flag-parameter`, `optionality-regression`, `speculative-option` |
| readability | 38 | `cognitive-complexity`, `nested-ternary`, `deep-nesting` |
| comments | 11 | `ai-prose-comment`, `ai-markdown-slop`, `stale-comment-reference` |
| integrity | 17 | `ai-artifact-leak`, `strictness-regression`, `suppression-added` |

[How the analyzer works](docs/architecture.md) · [MIT license](LICENSE)
