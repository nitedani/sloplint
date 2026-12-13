<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="376">
  </picture>
</p>

```sh
pnpm dlx slopzero                          # lint the repository you are in
pnpm dlx slopzero --format html > lint.html
pnpm dlx slopzero --diff main              # only what this branch adds or makes worse
```

## What is this?

slopzero checks TypeScript and JavaScript across a repository. It follows calls between files, shows how a bug can happen and checks proposed refactors on a copy in memory.

Run it yourself or have a coding agent run it. The CLI reports findings and proposed edits. You decide what to apply. It runs locally and uses no AI service.

It also reads Markdown. It flags broken tables, stray citation markers and repeated filler in documentation and code comments.

## slopzero vs ESLint, Biome, and Oxlint

[ESLint](https://eslint.org/docs/latest/use/core-concepts/) lets you assemble rules and plugins. [Biome](https://biomejs.dev/guides/linter/) includes a formatter and linter. [Oxlint](https://oxc.rs/docs/guide/usage/linter/type-aware) supports type-aware checks. Use slopzero when you want to trace a failure across files or see how several refactors work together.

## Reading a report

Open `lint.html` in a browser. The report works offline. Step through a failure, compare edits side by side or copy a unified diff.

`Unlocks:` lists refactors that depend on the proposed change. `Or instead:` shows how an alternative differs. Suggestions that still need a check appear under `Advice`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/showcase-html-dark.png">
  <img alt="A proposed refactor in the offline report for vike." src="assets/showcase-html-light.png" width="100%">
</picture>

## Install

```sh
pnpm add -D slopzero                       # or npm, yarn, bun
cargo install --git https://github.com/nitedani/slopzero
```

Prebuilt binaries cover Linux and macOS (x64, arm64) and Windows (x64).

The binary includes a parser and type checker. It runs without Node or installed dependencies. When `node_modules` is present, slopzero reads declarations and summarizes the dependency code your project uses on demand.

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

## GitHub Actions

```sh
slopzero --init-github                     # write .github/workflows/slopzero.yml
slopzero --init-github=link                # or open the printed link to add it on GitHub
```

Commit the [workflow](.github/workflows/slopzero.yml) to the default branch. Each time a pull request opens ready for review, leaves draft, reopens or receives a new commit, `github-actions[bot]` updates one comment. It links each finding to the scanned commit. The workflow run includes the full JSON report. Reviews are informational.

The scan runs on your repository’s GitHub Actions runner with the latest published Linux release. It reads both Git revisions without checking out or running the proposed code. Only the comment job has pull request write access. No app, extra secret or external service is required.

`--diff` takes the base's `.slopzero.toml` and `.slopzero.allow`, so a pull request cannot lower its own bar. Its `closed:` line says whether each finding that disappeared was cured, hidden by a suppression or moved somewhere else.

## Configuration

`slopzero --init` writes a commented `.slopzero.toml`.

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

A suppression names the rule and gives a reason.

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
