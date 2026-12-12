# slopzero

slopzero is a linter for TypeScript and JavaScript. It also checks Markdown files for broken tables, markers that AI chat assistants leave in pasted text, and AI-style prose. It is one Rust binary that parses with [oxc](https://oxc.rs) and type-checks with [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker, in process, so it needs no Node, no `typescript` package and no `node_modules`.

## What is this?

slopzero finds code that runs today but is wrong, or that makes the next change harder: lost errors, unawaited promises, conditional React hooks, functions too tangled to read, modules that import each other in a circle, copies that drifted apart. It reads the whole repository at once, with its types and its git history, and ranks every finding from P1 (critical) to P4 (low).

Findings fall in two lanes. A shape finding needs a boundary moved: a signature other code depends on, a state model, which module owns something. slopzero groups those into refactor targets, one per function or module, and lists them first. A local finding stays inside one function body.

A person or a coding agent works through the list in a loop:

```bash
slopzero --lane shape --summary     # one line per refactor target, worst first
slopzero --explain param-mutation   # what a rule checks, and how to fix or suppress it
slopzero                            # fix the top target, run again, repeat until clean
slopzero --diff origin/main         # in CI: fail only on what the branch adds
```

`slopzero --init` writes a commented `.slopzero.toml` to start from.

## slopzero vs ESLint

| | ESLint | slopzero |
|---|---|---|
| Setup | A config file, a plugin per framework, and `typescript-eslint` with a `tsconfig` for rules that need types | None |
| Runtime | Node, with ESLint and its plugins in `node_modules` | One binary with the TypeScript checker inside |
| What a rule reads | One file, and its types for type-aware rules | The whole repository: imports, calls, code copied across files, and git history (`patch-pileup`, `shotgun-surgery`, `state-accretion`) |
| Output | Findings per file | Findings ranked P1 to P4, refactor targets first |
| Pull requests | Lints the files a change touches | `--diff` reports only the findings a change adds |

slopzero has no formatting rules, so it runs next to ESLint, Biome or Prettier.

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
P1 blockers: 1 (floating-promise: 1); slopzero --only floating-promise

== Shape: 1 refactor target(s) (P2: 1) ==

P2 target  src/cart.ts  `total`  4 line(s)
   param-mutation  :17  `total` changes its parameter `items`, which its caller still holds
   = help: return a changed copy, or name the function for the change it makes (`apply*`, `update*`, `register*`)

== Local: 2 finding(s) (P1: 1, P3: 1) ==

-- P1 critical (1) --

P1[floating-promise]: the promise from `saveCart(..)` is neither awaited nor caught, so if it rejects, the error goes unhandled: Node's default is to crash the process, and a browser only logs it; `await` it, add `.catch(..)`, or mark a deliberate fire-and-forget with `void`
  --> src/index.ts:4:1
    4 | saveCart(items)
   = note: src/index.ts:4:1: This unhandled promise-like value has type `Promise<boolean>`.
   = help: await it, return it, or handle its rejection with `.catch`

-- P3 medium (1) --

P3[swallowed-error]: this `catch` has no binding and a path through it finishes normally
  --> src/cart.ts:11:5
   11 |   } catch {
   = help: rethrow (with `{ cause }`), return or log the error; a deliberate ignore needs `// slopzero-ignore swallowed-error: <why>`

slopzero: 3 finding(s) (P1: 1, P2: 1, P3: 1, P4: 0): 1 shape in 1 refactor target(s), 2 local; 2 files analyzed, 0 generated, 0 skipped, 0 unparsed; 0 suppression(s)
coverage: 0 of 2 functions and 1 of 1 types are closed (every use visible)
history: 1 commits read
health: 83 (17% of production lines are inside a refactor target)
```

### Moves, the Plan and clusters

A refactor target also shows a `move:` when slopzero finds an edit that clears its findings: moving the declarations two modules both need into a module neither imports, splitting a module, or replacing state flags that are never set together with one union type. slopzero applies every move to a model of the repository's modules and imports before printing it, and rejects one that would grow an import cycle, make a finding worse, export a new name from an entry point, change what code runs while a module loads, call an API the package's tsconfig target lacks, or move code without clearing anything. A target whose every candidate was rejected says why.

The `== Plan ==` section, before the refactor targets, lists the three best sequences of up to three moves: what each clears, how many files leave a cycle, and what it beats the next one on. A move can make another possible, such as breaking a cycle before splitting a module in it. Findings in several files that come from one declaration, such as a type that many functions take, print together as a cluster under `== Clusters ==`.

All of it prints in a plain run, with no flag; `--format json` has the same data under `moves`, `plan`, `clusters`, `targets[].move` and `findings[].links`.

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
slopzero --format html > slopzero.html   # one page with filters, no network needed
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

slopzero has 278 rules, all on by default. [docs/rules.md](docs/rules.md) lists each one with its priority, its lane and what it catches, and `slopzero --list-rules` prints them.

| Category | Rules | For example |
|---|---|---|
| correctness | 41 | `identical-branches`, `ignored-pure-return`, `unsafe-html-sink` |
| errors | 17 | `swallowed-error`, `dropped-error-cause`, `silent-guard` |
| async | 18 | `floating-promise`, `await-in-loop`, `stale-check-after-await` |
| lifecycle | 13 | `leaked-listener`, `rules-of-hooks`, `missing-jsx-key` |
| types | 35 | `any-type`, `double-cast`, `unnecessary-condition` |
| tests | 16 | `focused-test`, `tautological-assertion`, `deleted-assertion` |
| architecture | 37 | `module-cycle`, `unused-export`, `layer-inversion` |
| duplication | 8 | `duplicate-code`, `near-duplicate`, `asymmetric-clone-edit` |
| contracts | 31 | `flag-parameter`, `optionality-regression`, `speculative-option` |
| readability | 37 | `cognitive-complexity`, `nested-ternary`, `deep-nesting` |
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
