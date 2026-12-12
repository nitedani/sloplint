# slopzero

slopzero is a linter for TypeScript and JavaScript, with prose checks for Markdown. It is one Rust binary that parses with [oxc](https://oxc.rs) and type-checks with [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker, in process, so it needs no Node, no `typescript` package and no `node_modules`.

It analyzes the whole repository at once and ranks every finding from P1 (critical) to P4 (low). With `--diff` it reports only what a branch adds, which makes it a gate for pull requests.

## Install

```bash
npx slopzero                 # or: pnpm dlx slopzero
npx slopzero --diff main     # only what this branch adds over main
npx slopzero --top 20        # the 20 findings that matter most
cargo install --git https://github.com/nitedani/slopzero   # from source: needs cmake and a C compiler
```

The npm package runs a prebuilt binary for Linux (x64, arm64), macOS (arm64, x64) and Windows (x64).

## Output

```text
$ slopzero
== P1 critical (2) ==

P1[floating-promise]: Promises must be awaited, add void operator to ignore.
  --> src/index.ts:4:1
    4 | saveCart(items)
   = note: src/index.ts:4:1: This unhandled promise-like value has type `Promise<void>`.
   = help: await it, return it, or handle its rejection with `.catch`

P1[swallowed-error]: this `catch` has no binding and a path through it finishes normally
  --> src/cart.ts:10:5
   10 |   } catch {
   = help: rethrow (with `{ cause }`), return or log the error; a deliberate ignore needs `// slopzero-ignore swallowed-error: <why>`

== P2 high (1) ==

P2[unused-export]: no other module imports `Item`; this module uses it, so drop `export`
  --> src/cart.ts:3:18
    3 | export interface Item {
   = help: delete it, or drop `export` when the module uses it itself

slopzero: 3 finding(s) (P1: 2, P2: 1, P3: 0, P4: 0); 2 files analyzed, 0 generated, 0 skipped, 0 unparsed; 0 suppression(s)
```

## Priorities

| Priority | Meaning |
|---|---|
| P1 critical | The program is or may be wrong at runtime, an error is lost, a test proves nothing, or a check is defeated |
| P2 high | Rot that makes the next change harder or less safe: coupling, duplication, type erosion, broken contracts |
| P3 medium | A function or file is harder to read than it needs to be |
| P4 low | Polish |

The exit code is 1 when a finding is at or above `--fail-on`: `p1` by default, or `p2`, `p3`, `p4` or `none`. It is 0 otherwise, also in a repository without TypeScript, and 2 for a wrong flag, rule id, config, allowlist or git revision.

## Usage

```bash
slopzero packages/app           # analyze the whole repository, show findings under the path
slopzero --diff origin/main..HEAD
slopzero --fail-on p2           # exit 1 on P1 and P2 findings
slopzero --strict               # exit 1 on any finding, and allow one-line comments only
slopzero --only swallowed-error,floating-promise   # or --ignore
slopzero --format json          # or sarif; --sort path orders by file
slopzero --update               # install the latest release now
```

`--diff main` compares the worktree with its merge-base with `main`; `A..B` and `A...B` work as in git. Code that only moved is not new. `--top` shortens only the text output.

slopzero also looks for a new release in the background, at most once an hour and never in CI; `SLOPZERO_NO_UPDATE=1` turns that off.

## CI

```yaml
- uses: actions/checkout@v4
  with:
    fetch-depth: 0
- run: npx slopzero --diff origin/${{ github.base_ref }}
```

In diff mode `.slopzero.toml` and `.slopzero.allow` come from the base, so a pull request cannot lower its own bar.

## Rules

slopzero has 250 rules, all on by default. [docs/rules.md](docs/rules.md) lists each one with its priority, its lane and what it catches, and `slopzero --list-rules` prints them.

| Category | Rules | For example |
|---|---|---|
| correctness | 28 | `identical-branches`, `loose-equality`, `broken-markdown-table` |
| errors | 17 | `swallowed-error`, `dropped-error-cause`, `silent-guard` |
| async | 16 | `floating-promise`, `await-in-loop`, `stale-check-after-await` |
| lifecycle | 11 | `leaked-listener`, `uncleared-interval`, `unreleased-reader` |
| types | 35 | `any-type`, `double-cast`, `unnecessary-condition` |
| tests | 16 | `focused-test`, `tautological-assertion`, `deleted-assertion` |
| architecture | 36 | `module-cycle`, `unused-export`, `layer-inversion` |
| duplication | 7 | `duplicate-code`, `near-duplicate`, `asymmetric-clone-edit` |
| contracts | 24 | `flag-parameter`, `optionality-regression`, `speculative-option` |
| readability | 35 | `cognitive-complexity`, `nested-ternary`, `deep-nesting` |
| comments | 11 | `ai-prose-comment`, `ai-markdown-slop`, `stale-comment-reference` |
| integrity | 14 | `ai-artifact-leak`, `strictness-regression`, `suppression-added` |

## Suppressions

```ts
// slopzero-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

A directive covers the statement or declaration after it, names its rules and gives a reason of two or more words. In Markdown it is an HTML comment, `<!-- slopzero-ignore <rule>: <reason> -->`, and covers the block after it. A directive without a reason is `invalid-suppression`, one that hides nothing is `unused-suppression`, and in diff mode each one a change adds is `suppression-added`.

`slopzero --update-allow .slopzero.allow` writes the key of every current finding to an allowlist, so a large codebase can adopt slopzero and work through its backlog later.

## Configuration

Nothing is required. A `.slopzero.toml` at the repository root holds the exceptions:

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

## Architecture

[docs/architecture.md](docs/architecture.md) describes how slopzero models a repository and how to add a rule.

## License

MIT
