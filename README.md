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
sloplint --strict             # fail on warnings too, and allow one-line comments only (long-comment)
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
| `unused-export` | error | An export no other module imports, types and re-exports included, in a module that is not an entry point |
| `unused-file` | error | A file no entry point, framework convention, script or test reaches |
| `unused-binding` | error | A local, import or type nothing reads; `_`-prefixed names, parameters and exported names do not count |
| `module-cycle` | error | Modules that import each other at runtime; `import type`, type-only uses and `import()` do not count |
| `internal-mock` | error | `vi.mock` or `jest.mock` of a module of this repository |
| `dropped-error-cause` | error | `throw new X(..)` in a `catch` without `{ cause }` or a mention of the caught error |
| `callback-pyramid` | error | Function literals passed as arguments, nested three deep (`describe`/`it` blocks aside) |
| `flatmap-filter` | error | `flatMap(x => c ? [] : [x])` to filter; `Object.fromEntries(x.flatMap(..))` |
| `nested-ternary` | error | A conditional inside another conditional's branch, or inside `??` |
| `long-condition` | error | An `if` test with more than three `&&`/`\|\|` |
| `history-comment` | error | `previously`, `no longer`, `this PR`, a version number… in a comment with no URL |
| `tautological-jsdoc` | error | `@param reader the reader`, `@returns` repeating the function's name |
| `workaround-without-link` | error | `workaround`, `hack`, `FIXME`, `XXX`… with no link on the same or next comment line |
| `compat-shim` | error | `legacy`/`compat`/`shim` names, files and comments; `export const old = current`; `@deprecated` before 1.0; one function taking two argument orders |
| `mixed-positional-options` | error | `(a, { b }, c)`; callbacks, overload implementations and subclass methods aside |
| `import-alias` | error | `import { a as b }` when nothing in the file is named `a` |
| `any-type` | error | `any`, except a `catch` parameter, `T extends (...args: any[]) => any` or `Record<string, any>`, and overload implementations |
| `double-cast` | error | `as any`, `<any>x`, `as unknown as T` |
| `ts-ignore` | error | `@ts-ignore`, `@ts-nocheck`, a bare `@ts-expect-error`, at the start of a comment only |
| `unreasoned-disable` | error | `eslint-disable*`, `oxlint-disable*` without `-- reason`; `biome-ignore` without `: reason` |
| `time-in-test` | error | `setTimeout`, `sleep`, `delay`, `waitForTimeout` with a delay, in a test without fake timers |
| `wall-clock-assertion` | error | `Date.now()` or `performance.now()` inside `expect(..)` |
| `tautological-assertion` | error | `expect(x).toBe(x)`, a literal against a literal, `assert.equal(a, a)` |
| `focused-test` | error | `.only` on `it`, `test`, `describe` |
| `pure-forwarder` | error | A module-level function that only calls another with its own parameters, unchanged; entry-point exports, values and `obj.method(x)` aside |
| `mutating-query` | error | A `get*`/`is*`/`has*`/`can*`/`should*`/`find*`/`compute*` function that writes state it does not own; `OrCreate`/`OrInit`/`ensure` names and lazy caches (`??=`, `if (!x) x = …`, `if (x) return x`) aside |
| `duplicate-code` | error | The same statements, up to renamed locals and literal values: two whole function bodies, or a run of six or more three times; one finding per set of copies |
| `test-app-source-import` | error | An example, e2e or test app importing another package's `src/` by a relative path |
| `monkey-patch` | off / error | A method of a parameter or import replaced, a global added, another class's prototype patched; a `Symbol.for(..)` key with `configurable: true` and `g.x ??= {}` aside |
| `unload-listener` | off / error | A `pagehide`, `beforeunload` or `unload` listener |
| `uncleared-interval` | warn / error | `setInterval(..)` whose handle is thrown away |
| `test-only-export` | warn | An export of production code that only tests import |
| `silent-guard` | warn | `if (!x) return` (or `return null`, `continue`) on a value not typed `unknown`, with no comment, outside `parse*`/`validate*`/`is*` |
| `nested-call-chain` | warn | A call argument that is a call with three or more arguments holding calls |
| `cognitive-complexity` | warn | SonarSource cognitive complexity over `max` (20), each function, arrow and callback scored alone |
| `narration-comment` | warn | "This function…", "Here we…", or a comment repeating the next line's words |
| `long-comment` | warn | A comment over `max` (4) lines on a declaration that is not exported |
| `ai-prose-comment` | warn | `ensure`, `robust`, `seamless`, `comprehensive`, `leverage`, `Note that` |
| `todo-without-link` | warn | A `TODO` with no link; `TODO/<label>` aside |
| `alibi-comment` | warn | "just in case", "to be safe", "defensive" on a guard, `catch` or fallback |
| `too-many-positional` | warn | More than three positional parameters |
| `boolean-positional-args` | warn | A call with two or more boolean literals |
| `mixed-responsibility-name` | warn | `loadAndValidateAndSave` |
| `type-assertion` | warn | `as T`, except `as const` |
| `non-null-assertion` | warn | `x!` |
| `weak-assertions` | warn | A test whose every assertion is `toBeTruthy`, `toBeDefined`, `not.toThrow` or a bare `toHaveBeenCalled()` |
| `self-snapshot` | warn | `toMatchSnapshot()` on a computed value outside `e2e` |
| `leaked-listener` | warn | `addEventListener`/`.on` with an inline handler in a function, without `signal`, `once` or a returned disposer |
| `rollback-array` | warn | An `undo`/`rollback`/`cleanups` array of closures replayed in a `catch` |
| `overlapping-cleanup` | warn | Two cleanup mechanisms (registry, weak map, abort listener, close list) for one object in one function |
| `wrapper-registry` | warn | A public wrapper factory remembering what it wrapped in a module `WeakMap`/`WeakSet` |
| `unreleased-reader` | warn | `getReader()`, `tee()` or `clone()` with a path to a normal return that never releases or reads it |
| `sequential-await` | warn | `const a = await f(); const b = await g()` where `g` needs nothing from `a` |
| `await-in-loop` | warn | `await` in a `for..of` whose iterations share no value |
| `effect-fetch-setstate` | warn | A `useEffect` that loads data through `.then` or an async function into a state setter |
| `duplicate-store-factory` | warn | Two components in a file calling the same `create*` store factory in `useMemo` |
| `unstable-store-args` | warn | Inline or ternary-picked functions passed to `useSyncExternalStore` |
| `hoist-regex` | warn | A constant regex built inside a function (`g`/`y` regexes aside) |
| `tangle` | warn | A directory and its subdirectory that import each other at runtime, barrel re-exports aside |
| `unresolved-import` | warn | A relative, absolute or alias import that reaches no file |
| `near-duplicate` | warn | Functions of eight or more statements that share 80% of them |
| `duplicate-type-shape` | warn | An object type of four or more members declared again in another file |
| `forwarding-chain` | warn | Three or more pure forwarders in a row |
| `test-without-assertion` | warn | A test of three or more statements that asserts nothing, through its helpers, callbacks and page objects included |
| `single-implementation-interface` | warn | An interface or abstract class that one class implements and no entry point exports |
| `stacked-retry` | warn | A retry loop or `retry(…)` callback around a function that already retries |
| `complexity-regression` | warn | A function whose cognitive complexity rose by 5 or more, to 10 or more (diff mode) |
| `deleted-assertion` | warn | A test that lost assertions (diff mode) |
| `pr-oversized` | warn | A change over 100 source files or 2,500 lines of production code (diff mode) |
| `parse-error` | error | A file or workspace manifest the parser rejects; it cannot be turned off |
| `invalid-suppression` | error | A `sloplint-ignore` with an unknown rule or no reason |
| `unused-suppression` | error | A `sloplint-ignore` that hides nothing |
| `generated-marker-added` | error | A hand-written file that gains a generated-code marker (diff mode) |

`off / error` gives the default in an app and in a library. A package is a library when its manifest has `exports`, `main`, `module` or `bin` and is not `private`.

Imports resolve the way TypeScript does (tsconfig `paths` and `extends`, package `imports`, `.js` naming a `.ts` file) and workspace packages (`pnpm-workspace.yaml`, `workspaces`) resolve to their source through `exports`, `main` or `types`, all without `node_modules`. A relative import of a build output, such as a root shim's `require('./dist/x.js')`, resolves to its source too.

`unused-export` and `unused-file` start from the entry points: a manifest's `exports`, `main`, `module`, `types` and `bin`; files `package.json` scripts run; `index.html` module scripts; file paths written in tool configs such as `vite.config.ts`; Vike `+` files, Next `app/` and `pages/` files, Rakkas routes, Nest's `src/main` and decorated classes, Telefunc `.telefunc.` files and test setup files; anything under `scripts/` or `bin/`; files holding only `declare global` or `declare module` augmentations; and the globs under `[roots] entries`. An entry point's exports are its interface and are never reported. Where something sloplint cannot read may import a file (a computed `import()` or `require()`, a `.vue`, `.svelte`, `.astro` or `.mdx` file, a framework sloplint does not model, a package with no entry point), `unused-file` stays silent.

Generated files are parsed but not linted: `@generated`, `auto-generated`, `do not edit` and similar in the leading comment, `*.gen.ts` and `*.generated.ts(x)`, files `.gitattributes` marks `linguist-generated`, files an `.openapi-generator/FILES` manifest lists, and the build output under a tsconfig `outDir`.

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
"cognitive-complexity" = { level = "warn", max = 30 }   # rules with a limit take `max`

[roots]
entries = ["src/plugins/*.ts"]   # files something outside the repository loads
```

Unknown keys and rule ids are errors, and so is `max` on a rule without a limit. In diff mode `.sloplint.toml` and `.sloplint.allow` are read from the base, so a PR cannot lower its own bar; its edits apply once it merges.

`sloplint --update-allow .sloplint.allow` writes the key of every current finding; listed findings are not reported. Keys hold no line numbers, so unrelated edits do not invalidate them.
