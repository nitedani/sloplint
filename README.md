# sloplint

A TypeScript and JavaScript anti-slop linter in one static binary. It parses with [oxc](https://oxc.rs), so rules see scopes, bindings and control flow, not text. As a PR gate it analyzes both the base and the head and reports only the findings the head adds: existing slop never blocks a PR, and slop that only moved is not new.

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
# Lint the repository
sloplint

# PR gate: what this branch adds over its merge-base with main (worktree included)
sloplint --diff main

# Two commits, or the merge-base of two commits against the second
sloplint --diff origin/main..HEAD
sloplint --diff main...feature

# One package of a monorepo: the whole repository is analyzed, findings under the path are shown
sloplint packages/app --diff main

sloplint --format json        # or sarif
sloplint --strict             # fail on warnings too (same as --fail-on warn)
sloplint --only swallowed-error
sloplint --list-rules
```

Exit codes: `0` when nothing is at or above `--fail-on` (default `error`), also in a repository with no TypeScript or JavaScript; `1` when something is; `2` for a wrong flag, rule id, config, allowlist or git revision.

## Rules

| Rule | Default | What it catches |
|---|---|---|
| `swallowed-error` | error | An empty `catch`, a `catch` path that ends without using the error (`void e` and `_ = e` do not count), `.catch(() => {})`, `.catch(noop)`, `.then(ok, () => null)` |
| `side-effect-ternary` | error | `ok ? resolve() : reject()` as a statement |
| `then-truthiness` | error | `if (x.then)`, `x && x.then`, `!!x?.then` on a value typed `any`, `unknown` or generic, instead of `typeof x.then === 'function'` |
| `unresolved-import` | warn | A relative, absolute or alias import that reaches no file |
| `parse-error` | error | A file or workspace manifest the parser rejects; it cannot be turned off |
| `invalid-suppression` | error | A `sloplint-ignore` with an unknown rule or no reason |
| `unused-suppression` | error | A `sloplint-ignore` that hides nothing |
| `generated-marker-added` | error | A hand-written file that gains a generated-code marker (diff mode) |

Imports resolve the way TypeScript does (tsconfig `paths` and `extends`, package `imports`, `.js` naming a `.ts` file) and workspace packages (`pnpm-workspace.yaml`, `workspaces`) resolve to their source through `exports`, `main` or `types`, all without `node_modules`.

Generated files are parsed but not linted: `@generated`, `auto-generated`, `do not edit` and similar in the leading comment, `*.gen.ts` and `*.generated.ts(x)`, files `.gitattributes` marks `linguist-generated`, and files an `.openapi-generator/FILES` manifest lists.

## Suppressions

```ts
// sloplint-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

A directive covers the statement or declaration after it, or the one it ends, and names its rules and a reason of two or more words. Block, JSDoc and JSX (`{/* … */}`) comments work too.

## Config (`.sloplint.toml`)

```toml
strict = false               # true: fail on warnings
exclude = ["scripts/**"]     # added to node_modules, dist, build and the other built-in excludes

[rules]
"side-effect-ternary" = "warn"   # off | warn | error
```

Unknown keys and rule ids are errors. In diff mode `.sloplint.toml` and `.sloplint.allow` are read from the base, so a PR cannot lower its own bar; its edits apply once it merges.

`sloplint --update-allow .sloplint.allow` writes the key of every current finding; listed findings are not reported. Keys hold no line numbers, so unrelated edits do not invalidate them.
