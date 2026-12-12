# sloplint

Fast, multi-language anti-slop structural linter written in Rust (`tree-sitter` + `rayon`), combining the strongest deterministic checks from:

- **[`deslop-please`](https://github.com/deterministic-machines/deslop-please)** — Ousterhout deep-module architecture (`module-cycle`, `tangle`, `field-leak`, `shallow-module`, `time-in-test`)
- **[`deslop-js`](https://github.com/millionco/deslop-js)** — dead surface, normalized AST clones, cognitive complexity, and TypeScript hygiene (`unused-export`, `identity-wrapper`, `duplicate-blocks`, `complex-function`, `ts-escape-hatch`)
- **[`deslop-GPT`](https://github.com/MrZoyo/deslop-GPT)** — deletion-first fail-visible hygiene & test-suite subtraction (`fail-open-catch`, `test-bloat`)
- **[`desloppify`](https://github.com/peteromallet/desloppify)** — query/command discipline, diff-narration comment hygiene, and anti-gaming suppressions (`mutating-query`, `comment-slop`)

Supports **TypeScript, TSX, JavaScript, JSX, Python, Rust, and Go** in a single static binary with **diff-scoped PR gating** (`--diff origin/main`) so existing repo debt never blocks new PRs while newly introduced slop fails immediately.

## Install

```bash
cargo install --git https://github.com/nitedani/sloplint
```

Or build from source:

```bash
cargo build --release
install -m 755 target/release/sloplint ~/.local/bin/sloplint
```

## Usage

```bash
# Lint the entire workspace (fails on high-confidence errors)
sloplint

# PR gate mode: analyze the full module graph, report ONLY slop introduced in the diff
sloplint --diff origin/main

# Strict mode: fail on warnings too
sloplint --diff origin/main --strict

# Machine-readable output
sloplint --format json
sloplint --format sarif

# Baseline existing debt into .sloplint.allow
sloplint --update-allow .sloplint.allow

# Filter rules or languages
sloplint --ignore shallow-module,comment-slop
sloplint --only module-cycle,duplicate-blocks,fail-open-catch
sloplint --lang ts,py

# List all rules
sloplint --list-rules
```

## Built-in Rules

| Rule | Default | Origin | What it catches |
|---|---|---|---|
| `module-cycle` | error | `deslop-please` | Circular runtime imports between workspace modules (ignores TS `import type` cycles) |
| `tangle` | warn | `deslop-please` | Parent and child directories mutually importing each other |
| `field-leak` | warn | `deslop-please` | Internal `_field` accessed across multiple external modules |
| `shallow-module` | warn | `deslop-please` | Wide export surface of tiny pass-through functions |
| `time-in-test` | error | `deslop-please` | Wall-clock `setTimeout`/`sleep`/`thread::sleep`/`time.Sleep` in tests (skips fake-timer suites) |
| `unused-export` | error | `deslop-js` | Exported symbol in an internal module never imported or referenced elsewhere |
| `identity-wrapper` | error | `deslop-js` | Pass-through function forwarding identical arguments unchanged |
| `duplicate-blocks` | error | `deslop-js` | Structurally duplicated code blocks across renamed identifiers/literals |
| `complex-function` | error/warn | `deslop-js` | High SonarSource cognitive complexity, deep control-flow nesting, or oversized functions |
| `ts-escape-hatch` | error | `deslop-js` | `any`, `as any`, `as unknown as`, `@ts-ignore`, `@ts-nocheck`, bare `@ts-expect-error` |
| `fail-open-catch` | error | `deslop-GPT` | Empty `catch {}` / `except: pass` or silent fail-open `return null/false/[]/{}` |
| `test-bloat` | warn | `deslop-GPT` | Assertion-free tests (verification theater) or tautological assertions (`expect(true).toBe(true)`) |
| `mutating-query` | warn | `desloppify` | Query-named functions (`get*`/`is*`/`has*`/`waitFor*`) mutating receiver state |
| `comment-slop` | warn | `desloppify` | Diff-narration comments (`no longer`, `previously`, `now uses`) or bare `sloplint-ignore` directives |

## Inline Suppressions (Anti-Gaming)

Suppress a specific line only with an explicit reason (bare suppressions are ignored and flagged by `comment-slop`):

```ts
// sloplint-ignore ts-escape-hatch: third-party SDK lacks generic typings
return payload as any
```

## Optional Config (`.sloplint.toml`)

```toml
ignore_rules = ["shallow-module"]
exclude_paths = ["generated", "vendor"]
max_cognitive_warn = 25
max_cognitive_error = 40
clone_min_tokens = 70
clone_min_lines = 7
```
