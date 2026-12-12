<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="376">
  </picture>
</p>

<p align="center"><strong>A TypeScript and JavaScript linter that plans refactors across files.</strong></p>

<p align="center">
  <a href="https://www.npmjs.com/package/slopzero"><img alt="npm version" src="https://img.shields.io/npm/v/slopzero?style=flat-square&amp;color=f06a35&amp;labelColor=343b44"></a>
  <a href="https://github.com/nitedani/slopzero/actions/workflows/ci.yml"><img alt="CI on main" src="https://img.shields.io/github/actions/workflow/status/nitedani/slopzero/ci.yml?branch=main&amp;style=flat-square&amp;label=CI&amp;labelColor=343b44&amp;color=427453"></a>
  <a href="LICENSE"><img alt="MIT license" src="https://img.shields.io/badge/license-MIT-586675?style=flat-square&amp;labelColor=343b44"></a>
</p>

```sh
pnpm dlx slopzero
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.png">
  <img alt="Moving limit from queue.ts to send.ts breaks a two-file import cycle. A discriminated union reduces eight possible Reply states to two." src="assets/hero-light.png" width="100%">
</picture>

## What is this?

A mail queue imports `send`. The sender imports the retry limit from the queue. Which way should the dependency go?

slopzero follows the imports, finds the one declaration that closes the loop and tries moving it. In this example, moving `limit` to `send.ts` removes the cycle. The same scan finds that `Reply` allows eight combinations of fields, yet the sender only builds two. It writes out the smaller type for you to review.

Run it in a repository with no setup. You get a ranked plan when the solver finds a move, plus checks for bugs such as lost errors, unhandled promises and conditional React hooks. **You make the edits.** Run it again to see what changed.

[Install](#install) · [Read the plan](#how-to-read-a-plan) · [Check a pull request](#check-a-pull-request) · [Browse the rules](docs/rules.md)

## Install

```sh
npx slopzero
npx slopzero --diff main
npx slopzero --top 20
```

The npm package runs a prebuilt binary on Linux and macOS (x64 or arm64) and Windows (x64). For the latest plan and HTML report shown here, build from Git with Rust, CMake and a C compiler.

```sh
cargo install --git https://github.com/nitedani/slopzero
```

The Rust binary includes the parser and TypeScript checker. It runs without Node, `typescript` or `node_modules`. Installing your project's dependencies gives the checker access to their types.

## How to read a plan

The first command below scans the mail queue. The second runs after the two edits. These are excerpts from the interactive terminal.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/showcase-plan-dark.png">
  <img alt="The plan breaks the cycle and synthesizes Reply. Three casts point to Message. After the edits the diff reports two cured, zero masked and zero relocated." src="assets/showcase-plan-light.png" width="100%">
</picture>

**Refactor targets** group findings that share a boundary, such as a function signature, a state model or a module. These make up the `shape` lane. A `local` finding fits inside one function. Targets fold in their local findings so you can change the boundary first.

**Move search** works like a chess engine. The `Board` models declarations and imports. Solvers try edits on that model, including cutting a cycle, splitting a module and replacing flags with a discriminated union. A target shows its best `move:` and the evidence for it, or why the filter rejected the candidates.

The blunder filter rejects moves that grow a runtime cycle, worsen a rechecked finding, widen a public entry point, risk changing load order or require an unavailable API. It also checks for edits that just move the problem around. The search ranks moves by architectural impact (P1 bugs, cycles broken, refactor targets cleared and states cut) across multi-step lines up to four moves deep. A line can break a cycle before splitting one of its modules, and the report explains why each line beats the next.

**Closed-world proofs** verify every visible use across the repository. For `Reply`, the analyzer checks every file for post-construction field writes, `delete` and `Object.assign` before synthesizing the union; if any file mutates a field, that slot stays open instead of claiming an unsound type. The `coverage` line counts closed functions and types and how many calls resolved.

**Cross-file clusters** trace related findings to one declaration. In the queue, three double casts in `cache.ts`, `parse.ts` and `retry.ts` all point to `Message`. The `casts-to` relation gives you one place to start investigating.

## Explore the report

```sh
slopzero --format html > slopzero.html
```

Open the file offline. The plan puts source and proposed replacements side by side. Select a cluster to see its root and linked files, expand a target to inspect the findings inside it, or filter local findings by priority, rule and text.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/showcase-html-dark.png">
  <img alt="The HTML report opens on the mail queue move plan. Each step shows its proof and source, with a Copy button beside the generated Reply union." src="assets/showcase-html-light.png" width="100%">
</picture>

### Coding-agent loop

Keep the starting commit fixed so each iteration checks the entire change.

```sh
start=$(git rev-parse HEAD)
slopzero --lane shape --summary
slopzero --format json > /tmp/plan.json
# Review a move, edit the code and run the project's tests.
slopzero --diff "$start" --fail-on p4
```

Read `plan`, look up its entries in `moves`, and inspect the proof and any replacement text. The JSON report also includes `clusters`, `targets[].move` and `findings[].links`. Run the full scan again to pick the next target. Use `slopzero --format sarif` for code scanning.

## Check a pull request

```yaml
- uses: actions/checkout@v4
  with:
    fetch-depth: 0
- run: npx slopzero --diff origin/${{ github.base_ref }}
```

`--diff main` compares the worktree with its merge base with `main`. Use `A..B` to compare two commits directly or `A...B` to compare their merge base with `B`. A finding that just changed location is inherited. The base supplies `.slopzero.toml` and `.slopzero.allow` so a pull request cannot lower its own threshold.

### Closure audit

What happened to the findings that disappeared? The `closed:` line distinguishes a **cure** from a **mask**, such as adding a suppression around unchanged code, and a **relocation**, such as spreading the same complexity over private helpers. Masked and relocated findings return at their original priority. The `mass:` line compares totals for complexity, state cells, escapes, decisions and suppressions.

In the queue, the audit found **2 cured, 0 masked, 0 relocated**. Three older casts remained. The diff passed because the change added no findings. Its `health` of 100 means no production lines fell inside a reported refactor target.

### Git history

slopzero compares syntax trees across revisions. It can spot a function that keeps accumulating defensive checks (`patch-pileup`), a component that keeps gaining state (`state-accretion`) and files in different directories that repeatedly change together (`shotgun-surgery`). A shallow clone limits this evidence.

## slopzero vs ESLint

slopzero has no formatting rules, so pair it with a formatter such as Prettier or Biome format. It is built to replace ESLint, typescript-eslint, Oxlint, Knip and CodeScene with one whole-program binary.

| Tool | What to use it for |
|---|---|
| [ESLint](https://eslint.org/docs/latest/use/core-concepts/) | Enforce JavaScript conventions with configurable rules, plugins and automatic fixes. |
| [typescript-eslint](https://typescript-eslint.io/getting-started/typed-linting/) | Run ESLint rules that use the TypeScript compiler's type information. |
| [Oxlint](https://oxc.rs/docs/guide/usage/linter) | Run a Rust linter with built-in rules and options for type-aware and cross-file checks. |
| [Biome](https://biomejs.dev/) | Format, lint and organize imports with one tool. |
| [Knip](https://knip.dev/) | Trace entry points to find unused files, exports and dependencies. |
| [CodeScene](https://codescene.io/docs/guides/technical/hotspots.html) | Use change history and code health to prioritize maintenance hotspots. |
| **slopzero** | Try refactors on a repository model, compare the resulting plans and check what a pull request actually fixed. |

## Usage

```sh
slopzero packages/app             # Analyze the repo, show findings under this path
slopzero --lane shape --summary   # Review the plan and refactor targets
slopzero --lane local             # Include local findings folded into targets
slopzero --sort path              # List findings by file
slopzero --top 20                 # Limit the text listing
slopzero --diff origin/main..HEAD
slopzero --fail-on p2             # Fail on P1 and P2
slopzero --strict                 # Fail on any priority and allow one-line comments only
slopzero --only swallowed-error,floating-promise
slopzero --ignore console-log
slopzero --explain param-mutation
slopzero --list-rules
slopzero --update
```

The terminal adapts to its width and respects `NO_COLOR`. Redirected text stays plain. Neither `--lane` nor `--top` changes the totals or exit status. The background update check runs at most once an hour and skips CI. Set `SLOPZERO_NO_UPDATE=1` to disable it.

| Priority | Meaning |
|---|---|
| P1 critical | A possible runtime bug, lost error, ineffective test or defeated check |
| P2 high | Coupling, duplication, type erosion or a broken contract |
| P3 medium | A function or file that is hard to follow |
| P4 low | Polish |

Exit **1** means a finding reached the `--fail-on` threshold. The default is `p1`. Choose `p2`, `p3`, `p4` or `none` to change it. Exit **0** means the run stayed below the threshold. Invalid flags, rule IDs, configuration, allowlists and Git revisions return **2**.

## Rules

slopzero has 406 rules, all on by default. The [rule reference](docs/rules.md) lists the priority, lane and behavior of each one.

Markdown checks catch broken tables, citation markers left by chat assistants and repetitive generated prose. The prose checks also cover source comments. They work in repositories without TypeScript.

<details>
<summary>Rules by category</summary>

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

</details>

## Configuration

Run `slopzero --init` to write a commented `.slopzero.toml` at the repository root. Add only the exceptions you need.

```toml
fail_on = "p2"                   # p1 (default), p2, p3, p4 or none; --fail-on overrides it
exclude = ["scripts/**"]         # added to node_modules, dist, build and the other built-in excludes

[rules]
"console-log" = "off"            # off, on, p1, p2, p3 or p4
"cognitive-complexity" = { priority = "p2", max = 30 }   # rules with a limit take `max`

[roots]
entries = ["src/plugins/*.ts"]   # files something outside the repository loads

[[package]]                      # applies to the files under `path`; later tables win
path = "packages/ui"
profile = "library"              # app or library
rules = { "module-state" = "off" }

[[layer]]                        # top layer first: a layer may import the layers after it
name = "ui"
paths = ["src/components", "src/pages"]
[[layer]]
name = "domain"
paths = ["src/domain"]
```

### Suppressions

```ts
// slopzero-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

Name the rules and give a reason of at least two words. A directive covers the next statement or declaration. In Markdown, `<!-- slopzero-ignore <rule>: <reason> -->` covers the next block.

A missing reason triggers `invalid-suppression`. A directive that hides nothing triggers `unused-suppression`. In a diff, a new directive triggers `suppression-added`.

Use `slopzero --update-allow .slopzero.allow` to record the current finding keys as a baseline. To read a different allowlist, pass `--allow PATH`.

## Architecture

One Rust binary parses with [oxc](https://oxc.rs) and checks types in process with [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/architecture-dark.png">
  <img alt="Syntax, types and Git history feed the symbol graph, closed-world frontier and call graph. The Board, blunder filter, search and causal graph produce text, JSON, SARIF and HTML." src="assets/architecture-light.png" width="100%">
</picture>

[How the analyzer works and how to add a rule](docs/architecture.md) · [MIT license](LICENSE)
