# zeroslop

A TypeScript and JavaScript anti-slop linter in one static binary. It parses with [oxc](https://oxc.rs), so rules see scopes, bindings and control flow, not text, and type-checks with [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker in Rust, inside the same binary: no Node and no `typescript` install. As a PR gate it analyzes both the base and the head and reports only the findings the head adds: existing slop never blocks a PR, and slop that only moved is not new.

## Quick start

```bash
npx zeroslop                 # or: pnpm dlx zeroslop
npx zeroslop --diff main     # what this branch adds over main
```

The npm package runs a prebuilt binary for Linux (x64, arm64), macOS (arm64, x64) and Windows (x64). Elsewhere, or to build from source (with cmake and a C compiler):

```bash
cargo install --git https://github.com/nitedani/sloplint
```

## Usage

```bash
# Lint the whole repository
zeroslop .

# PR gate: what this branch adds over its merge-base with main (worktree included)
zeroslop --diff main

# Two commits, or the merge-base of two commits against the second
zeroslop --diff origin/main..HEAD
zeroslop --diff main...feature

# One package of a monorepo: the whole repository is analyzed, findings under the path are shown
zeroslop packages/app --diff main

zeroslop --strict             # fail on warnings too, and allow one-line comments only (long-comment)
zeroslop --only swallowed-error
zeroslop --list-rules
```

`--format text` (the default) prints each finding with its line and help; `--format json` gives every finding with its key, status (`new`, `worsened`) and witnesses; `--format sarif` gives SARIF 2.1.0 for code scanning, with each finding's key as its fingerprint.

Exit codes: `0` when nothing is at or above `--fail-on` (default `error`), also in a repository with no TypeScript or JavaScript; `1` when something is; `2` for a wrong flag, rule id, config, allowlist or git revision.

## Rules

| Rule | Default | What it catches |
|---|---|---|
| `swallowed-error` | error | An empty `catch`, a `catch` path that ends without using the error (`void e` and `_ = e` do not count), `.catch(() => {})`, `.catch(noop)`, `.then(ok, () => null)`; tests aside |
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
| `nested-ternary` | error | A conditional inside another conditional's consequent or inside `??`, or a third case chained in the alternates; `a ? x : b ? y : z` is fine |
| `long-condition` | error | An `if` test with more than three `&&`/`\|\|` |
| `history-comment` | error | `previously`, `no longer`, `used to`, `this PR`… in a comment with no URL; a dependency or browser version such as `react@19.2.0` is not history |
| `tautological-jsdoc` | error | `@param reader the reader`, `@returns` repeating the function's name |
| `workaround-without-link` | error | `workaround`, `hack`, `FIXME`, `XXX`… with no link anywhere in the comment block around it |
| `compat-shim` | error | `legacy`/`compat`/`shim` names, files and comments; `export const old = current`; `@deprecated` before 1.0; one function taking two argument orders |
| `mixed-positional-options` | error | `(a, { b }, c)`; callbacks, overload implementations and subclass methods aside |
| `import-alias` | error | `import { a as b }` when nothing in the file is named `a`, no other module's `a` is imported and `a` is no global such as `setTimeout`; `import { strict as assert } from 'node:assert'` aside |
| `any-type` | error | `any` outside tests, except a `catch` parameter, `T extends (...args: any[]) => any` or `Record<string, any>`, and overload implementations |
| `double-cast` | error | `as any`, `<any>x`, `as unknown as T`, outside tests |
| `ts-ignore` | error | `@ts-ignore`, `@ts-nocheck`, a bare `@ts-expect-error`, at the start of a comment only |
| `unreasoned-disable` | error | `eslint-disable*`, `oxlint-disable*` without `-- reason`; `biome-ignore` without `: reason` |
| `time-in-test` | error | `setTimeout`, `sleep`, `delay`, `waitForTimeout` with a delay, in a test without fake timers |
| `wall-clock-assertion` | error | `Date.now()` or `performance.now()` inside `expect(..)` |
| `tautological-assertion` | error | `expect(x).toBe(x)`, a literal against a literal, `assert.equal(a, a)` |
| `focused-test` | error | `.only` on `it`, `test`, `describe` |
| `pure-forwarder` | error | A module-level function that only returns a call of another with its own parameters, unchanged; entry-point exports, values and `obj.method(x)` aside |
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
| `unreleased-reader` | warn | `getReader()`, `tee()` or a `Request`/`Response` `clone()` with a path to a normal return that never releases or reads it |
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
| `field-leak` | warn | Another module reads a `private`, `protected` or `_`-prefixed member of a class or interface of this repository, on a receiver typed by annotation, `new Class()` or the class itself; subclasses and tests aside |
| `param-mutation` | warn | A function that writes to a parameter's fields or elements (`p.x = ..`, `p.push(..)`, `delete p.x`) when its name does not say so (`set*`, `add*`, `update*`, `register*`…) |
| `empty-string-sentinel` | warn | `return ''` in a `catch` or as a missing-value guard (`if (!x) return ''`), outside `format*`, `render*`, `to*`… functions |
| `sibling-naming` | warn | A file exporting functions named with three synonyms for one verb: `getUser`, `fetchPosts`, `loadComments` |
| `boolean-naming` | warn | Double negatives: `isNotReady`, `hasNoItems`, `!noCache`, `!isDisabled` aside |
| `hot-path-allocation` | warn | `new Intl.*`, `new TextEncoder()`, `new TextDecoder()` or a `Set`/`Map` of literals inside a loop, built from nothing the loop changes |
| `trivial-test` | warn | A test that asserts but calls nothing imported, defined outside it or handed to it: `expect(typeof parse).toBe('function')` |
| `repeated-literal` | warn | A string of eight or more characters written five or more times in a file's functions; paths, keys, types, `case` labels and `typeof` checks aside |
| `in-narrowing` | warn | `'p' in x` in an `if` or `?:` test, where `x` is typed as a union of this repository's types |
| `patch-pileup` | warn | A source file that keeps being patched (five fixes, reverts or workarounds in the last 200 commits; seven commits, half of them patches; or four commits on the branch) and carries the marks: a function of cognitive complexity 15 or more, or two findings such as `silent-guard`, `swallowed-error`, `compat-shim` or `double-cast` |
| `complexity-regression` | warn | A function whose cognitive complexity rose by 5 or more, to 10 or more (diff mode) |
| `deleted-assertion` | warn | A test that lost assertions (diff mode) |
| `pr-oversized` | warn | A change over 100 source files or 2,500 lines of production code (diff mode) |
| `surface-growth` | warn | An exported type that gains four or more members, or a file that gains eight or more exports, in one change (diff mode) |
| `suppression-added` | warn | A `zeroslop-ignore` directive the change adds (diff mode) |
| `parse-error` | error | A file or workspace manifest the parser rejects; it cannot be turned off |
| `invalid-suppression` | error | A `zeroslop-ignore` with an unknown rule or no reason |
| `unused-suppression` | error | A `zeroslop-ignore` that hides nothing |
| `generated-marker-added` | error | A hand-written file that gains a generated-code marker (diff mode) |

`off / error` gives the default in an app and in a library. A package is a library when its manifest has `exports`, `main`, `module` or `bin` and is not `private`.

Imports resolve the way TypeScript does (tsconfig `paths` and `extends`, package `imports`, `.js` naming a `.ts` file) and workspace packages (`pnpm-workspace.yaml`, `workspaces`) resolve to their source through `exports`, `main` or `types`, all without `node_modules`. A relative import of a build output, such as a root shim's `require('./dist/x.js')`, resolves to its source too.

`unused-export` and `unused-file` start from the entry points: a manifest's `exports`, `main`, `module`, `types` and `bin`, and the source files its `files` lists; files `package.json` scripts run; `index.html` module scripts; file paths written in tool configs such as `vite.config.ts`; Vike `+` files, Next `app/` and `pages/` files, Rakkas routes, Nest's `src/main` and decorated classes, Telefunc `.telefunc.` files and test setup files; anything under `scripts/` or `bin/`; files holding only `declare global` or `declare module` augmentations; and the globs under `[roots] entries`. An entry point's exports are its interface and are never reported. Where something zeroslop cannot read may import a file (a computed `import()` or `require()`, a `.vue`, `.svelte`, `.astro` or `.mdx` file, a framework zeroslop does not model, a package with no entry point), `unused-file` stays silent; in a package with a `.vue`, `.svelte`, `.astro` or `.mdx` file, `unused-export` does too.

Generated files are parsed but not linted: `@generated`, `auto-generated`, `do not edit` and similar in the leading comment, `*.gen.ts` and `*.generated.ts(x)`, files `.gitattributes` marks `linguist-generated`, files an `.openapi-generator/FILES` manifest lists, and the build output under a tsconfig `outDir`.

### Type-aware rules

These read the types TypeScript infers, through [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker ported to Rust and built into the binary: no Node, no `typescript` package, no `node_modules` needed. Each snapshot is checked as committed, with the repository's `tsconfig.json` (a strict one when there is none) and the types of installed packages when `node_modules` is there. They run on production source files. A type the checker cannot find (a package that is not installed, a missing `@types/node`) reads as `any`, so in a file that reads one, itself or through its imports, the rules `any` could mislead stay silent: `implied-eval`, `unnecessary-type-assertion`, `redundant-type-constituent`, `duplicate-type-constituent`, `object-to-string` and `unsorted-array-sort`. `unnecessary-condition` leaves alone what TypeScript cannot judge: a property or reassigned variable a call may have changed, an index read, a global some runtimes lack, `while (true)`, and files without `strictNullChecks`.

| Rule | Default | What it catches |
|---|---|---|
| `implied-eval` | error | A string of code passed to `setTimeout`, `setInterval` or `new Function` |
| `unnecessary-condition` | warn | A condition, `?.`, `??` or `== null` the types prove is always the same |
| `exhaustive-union` | warn | A `switch` on a union or enum that misses some of its members |
| `floating-promise` | warn | A promise that is neither awaited, returned, voided nor caught |
| `misused-promise` | warn | A promise used as a condition, or an async function passed where a void callback is expected |
| `await-non-promise` | warn | `await` on a value whose type is not Promise-like |
| `unnecessary-type-assertion` | warn | An `as T` or `!` that does not change the expression's type |
| `redundant-type-constituent` | warn | A union or intersection member another member overrides: `string \| any`, `unknown & T` |
| `duplicate-type-constituent` | warn | A union or intersection that repeats a member |
| `throw-non-error` | warn | Throwing a string, a number or a plain object instead of an `Error` |
| `object-to-string` | warn | An object without its own `toString()` turned into a string: `[object Object]` |
| `for-in-array` | warn | `for..in` over an array |
| `unsorted-array-sort` | warn | `.sort()` without a comparator on an array that is not of strings |
| `unbound-method` | warn | A class method that uses `this`, taken off its object without binding it |

### Policy rules

Off until `[policy]` in `.zeroslop.toml` turns them on, as errors unless `[rules]` sets another level.

| Rule | Default | What it catches | Turned on by |
|---|---|---|---|
| `unit-spec-policy` | off | A test file or `it`/`test` block the change adds, unless a commit of the change has a `Unit-spec: <path> — <why>` trailer naming it (diff mode) | `unit_specs = "restricted"` |
| `raw-sql` | off | `$queryRaw`, `$executeRaw`, their `Unsafe` forms or a `sql` template with no `// raw: <why>` on its line or the line above | `no_raw_sql = true` |
| `private-hash` | off | A `#private` class member | `no_private_hash = true` |
| `plain-error-throw` | off | `throw new Error(…)` or `throw new TypeError(…)` outside tests | `require_assert_usage = true` |
| `module-state` | off | A module-level `let` that is reassigned, or a module-level `Map`, `Set`, array or object the file changes, outside tests and `module_state_allowed` | `global_state = "getGlobalObject"` |
| `then-chain` | off | A `.then(…)` or `.catch(…)` chain outside tests, once per chain | `async_style = "await-only"` |
| `reexport-only-module` | off | A file the globs match whose every statement is `export … from` | `no_reexport_only = ["src/**/index.ts"]` |
| `console-log` | off | `console.log(…)` outside tests | `no_console_log = true` |
| `tailwind-arbitrary-px` | off | An arbitrary pixel value such as `w-[13px]` in a JSX `className` or `class` | `no_arbitrary_px = true` |

## Suppressions

```ts
// zeroslop-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

A directive covers the statement or declaration after it, or the one it ends, and names its rules and a reason of two or more words. Block, JSDoc and JSX (`{/* … */}`) comments work too.

## Config (`.zeroslop.toml`)

```toml
strict = false               # true: fail on warnings
exclude = ["scripts/**"]     # added to node_modules, dist, build and the other built-in excludes

[rules]
"side-effect-ternary" = "warn"   # off | warn | error
"cognitive-complexity" = { level = "warn", max = 30 }   # rules with a limit take `max`

[roots]
entries = ["src/plugins/*.ts"]   # files something outside the repository loads

[policy]                     # repository conventions, each turning on a policy rule
no_console_log = true
async_style = "await-only"

[[package]]                  # applies to the files `path` matches, later tables over earlier ones
path = "packages/ui"
profile = "library"          # app | library: which defaults apply
rules = { "console-log" = "off" }
policy = { no_arbitrary_px = true }
```

Unknown keys, values and rule ids are errors, and so is `max` on a rule without a limit. In diff mode `.zeroslop.toml` and `.zeroslop.allow` are read from the base, so a PR cannot lower its own bar; its edits apply once it merges.

`zeroslop --update-allow .zeroslop.allow` writes the key of every current finding; listed findings are not reported. Keys hold no line numbers, so unrelated edits do not invalidate them.
