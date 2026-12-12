# zeroslop

**An opinionated TypeScript linter for code that reads like it was written with care.**

zeroslop catches the code that compiles, passes review and slowly rots a codebase: errors swallowed in a `catch`, promises nobody awaits, tests that prove nothing, logic pasted three times, exports nobody imports, types that quietly turn into `any`. Every rule is on from the first run, and every finding says how much it matters, from **P1** (a runtime bug) to **P4** (polish).

- Zero config. One opinionated rule set, the same for every repository. `.zeroslop.toml` exists for the exceptions, not the setup.
- One native binary. Written in Rust. Parses with [oxc](https://oxc.rs), so rules see scopes, bindings, control flow and the module graph, not text, and type-checks with [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker in Rust, built into the same binary. No Node, no `typescript` package, no `node_modules` needed.
- The whole program. Imports resolve the way TypeScript resolves them, across workspace packages; rules follow calls, re-exports and copies from file to file.
- Ranked by priority. Findings come sorted from critical to polish, so `--top 20` is a review in itself.
- A fair PR gate. `--diff main` analyzes the base and the head and reports only what the change adds: existing debt never blocks a PR, and code that only moved is not new.

## Quick start

```bash
npx zeroslop                 # or: pnpm dlx zeroslop
npx zeroslop --diff main     # only what this branch adds over main
npx zeroslop --top 20        # the 20 findings that matter most
```

The npm package runs a prebuilt binary for Linux (x64, arm64), macOS (arm64, x64) and Windows (x64). Elsewhere, or to build from source (with cmake and a C compiler):

```bash
cargo install --git https://github.com/nitedani/zeroslop
```

## What it reports

```text
$ zeroslop
== P1 critical (3) ==

P1[floating-promise]: Promises must be awaited, add void operator to ignore.
  --> src/index.ts:4:3
    4 |   saveCart(items)
   = note: src/index.ts:4:3: This unhandled promise-like value has type `Promise<void>`.
   = help: await it, return it, or handle its rejection with `.catch`

P1[map-without-return]: this `.map` callback returns nothing, so `.map` reads `undefined`
  --> src/cart.ts:15:10
   15 |   return items.map((item) => {
   = help: return the value from the callback, or use `for…of` when nothing is built

P1[swallowed-error]: this `catch` has no binding and a path through it finishes normally
  --> src/cart.ts:9:5
    9 |   } catch {
   = help: rethrow (with `{ cause }`), return or log the error; a deliberate ignore needs `// zeroslop-ignore swallowed-error: <why>`

== P2 high (1) ==

P2[unused-export]: no other module imports `Item`; this module uses it, so drop `export`
  --> src/cart.ts:1:18
    1 | export interface Item {
   = help: delete it, or drop `export` when the module uses it itself

== P4 low (1) ==

P4[console-log]: `console.log` in source code
  --> src/index.ts:5:3
    5 |   console.log(total(items))
   = help: use the project's logger, or remove the debugging output

zeroslop: 5 finding(s) (P1: 3, P2: 1, P3: 0, P4: 1); 2 files analyzed, 0 generated, 0 skipped, 0 unparsed; 0 suppression(s)
```

Findings run from P1 to P4, each rule's together, the worst first. The exit code is 1 when a finding is at or above `--fail-on` (default `p1`).

| Priority | Means |
|---|---|
| **P1** critical | The program is or may be wrong at runtime, an error is lost, a resource leaks, a test proves nothing, or a check is defeated |
| **P2** high | Rot that makes the next change harder or less safe: coupling, duplication, type erosion, broken contracts |
| **P3** medium | One function or file harder to read than it must be |
| **P4** low | Polish |

## Usage

```bash
zeroslop                      # lint the repository
zeroslop packages/app         # the whole repository is analyzed, findings under the path are shown

zeroslop --diff main          # what this branch adds over its merge-base with main, worktree included
zeroslop --diff origin/main..HEAD
zeroslop --diff main...feature

zeroslop --top 20             # print the 20 most important findings
zeroslop --sort path          # order by file instead of priority
zeroslop --fail-on p2         # fail on P1 and P2 findings; p1 (default), p2, p3, p4 or none
zeroslop --strict             # fail on every finding (--fail-on p4), and allow one-line comments only (long-comment)
zeroslop --only swallowed-error,floating-promise
zeroslop --ignore console-log
zeroslop --format json        # or sarif, for code scanning
zeroslop --list-rules
```

`--format json` gives every finding with its key, priority, category, status (`new`, `worsened`) and witnesses, plus a per-priority summary; `--format sarif` gives SARIF 2.1.0 with each finding's key as its fingerprint and its priority as its rank. `--top` shortens only the text output: the exit code, the counts, JSON and SARIF keep every finding.

Exit codes: `0` when nothing is at or above `--fail-on` (default `p1`), also in a repository with no TypeScript or JavaScript; `1` when something is; `2` for a wrong flag, rule id, config, allowlist or git revision.

### In CI

```yaml
- uses: actions/checkout@v4
  with:
    fetch-depth: 0              # the merge-base must be in the clone
- run: npx zeroslop --diff origin/${{ github.base_ref }}
```

In diff mode `.zeroslop.toml` and `.zeroslop.allow` are read from the base, so a PR cannot lower its own bar; its edits apply once it merges.

## Rules

`monkey-patch`, `unload-listener` and `weak-boundary-type` check libraries only, and `barrel-bloat` apps only. A package is a library when its manifest has `exports`, `main`, `module` or `bin` and is not `private`.

### Structural rules

What one file's syntax, scopes and control flow show.

| Rule | Priority | Category | What it catches |
|---|---|---|---|
| `catch-falls-through` | P1 | errors | `let x; try { x = f() } catch { log() }` then `x.y`: the `catch` neither leaves nor sets `x`, and the read after it does not check it |
| `finally-overrides-error` | P1 | errors | A `return`, `throw`, `break` or `continue` that leaves a `finally` block, so the `try`'s error or result is lost |
| `focused-test` | P1 | tests | `.only` on `it`, `test`, `describe` |
| `identical-branches` | P1 | correctness | `if (c) A else A`, `c ? a : a`, or a `switch` case repeating another's statements; cases that only `return` or `throw` aside |
| `leaked-listener` | P1 | lifecycle | `addEventListener`/`.on` with an inline handler in a function, without `signal`, `once` or a returned disposer |
| `map-without-return` | P1 | correctness | A `.map`, `.filter`, `.find`, `.some`, `.every`, `.flatMap` or `.reduce` callback with a block body and no `return`, or a `.map` whose array is thrown away |
| `parse-error` | P1 | integrity | A file or workspace manifest the parser rejects; it cannot be turned off |
| `promise-constructor-antipattern` | P1 | async | `new Promise(async …)`, whose throws reject nothing, or a `new Promise` that only forwards another promise |
| `stale-check-after-await` | P1 | async | `if (!this.ready) { await init(); this.ready = true }`: shared state (`this.x`, `ref.current`, module state) checked before an `await` and relied on after it |
| `stub-implementation` | P1 | correctness | A production function that only throws `not implemented`, or whose empty body or bare `return` carries a `TODO`, `stub` or `placeholder` comment |
| `swallowed-error` | P1 | errors | An empty `catch`, a `catch` path that ends without using the error (`void e` and `_ = e` do not count), `.catch(() => {})`, `.catch(noop)`, `.then(ok, () => null)`; tests aside |
| `tautological-assertion` | P1 | tests | `expect(x).toBe(x)`, a literal against a literal, `assert.equal(a, a)` |
| `test-mode-branch` | P1 | integrity | Production code reading `NODE_ENV === 'test'`, `VITEST`, `JEST_WORKER_ID`, `PLAYWRIGHT`, `CYPRESS` or `IS_TEST` |
| `unawaited-async-assertion` | P1 | tests | `expect(…).resolves`, `expect(…).rejects` or `assert.rejects(…)` as a bare statement in a test: it never fails the test |
| `uncleared-interval` | P1 | lifecycle | `setInterval(..)` whose handle is thrown away |
| `unreachable-code` | P1 | correctness | Statements after a `return`, `throw`, `break` or `continue` that always leaves the block; hoisted functions, types and a closing `break` aside |
| `unreleased-reader` | P1 | lifecycle | `getReader()`, `tee()` or a `Request`/`Response` `clone()` with a path to a normal return that never releases or reads it |
| `any-type` | P2 | types | `any` outside tests, except a `catch` parameter, `T extends (...args: any[]) => any` or `Record<string, any>`, and overload implementations |
| `assert-never-throws` | P2 | contracts | An `assert*` function (or an `ensure*` declared `asserts x`) that never throws; `*Warning`, `*Info` and `*Log` aside |
| `boolean-state-soup` | P2 | types | Three or more boolean states that always change together, one at a time true: one state spread over several flags |
| `callback-pyramid` | P2 | readability | Function literals passed as arguments, nested three deep (`describe`/`it` blocks aside) |
| `cognitive-complexity` | P2 | readability | SonarSource cognitive complexity over `max` (20), each function, arrow and callback scored alone |
| `compat-shim` | P2 | architecture | `legacy`/`compat`/`shim` names, files and comments; `export const old = current`; `@deprecated` before 1.0; one function taking two argument orders |
| `derived-state-effect` | P2 | lifecycle | A `useEffect` that only computes a value and stores it with a state setter |
| `double-cast` | P2 | types | `as any`, `<any>x`, `as unknown as T`, outside tests |
| `dropped-error-cause` | P2 | errors | `throw new X(..)` in a `catch` without `{ cause }` or a mention of the caught error |
| `duplicate-settlement` | P2 | async | `resolve` or `reject` called again on a path that already settled the promise |
| `duplicate-store-factory` | P2 | duplication | Two components in a file calling the same `create*` store factory in `useMemo` |
| `effect-fetch-setstate` | P2 | lifecycle | A `useEffect` that loads data through `.then` or an async function into a state setter |
| `imported-state-mutation` | P2 | correctness | `items.push(x)`, `config.debug = true` or `cache.clear()` on state another module of the repository owns |
| `invalid-suppression` | P2 | integrity | A `zeroslop-ignore` with an unknown rule or no reason |
| `json-roundtrip-clone` | P2 | correctness | `JSON.parse(JSON.stringify(x))` in source, which drops `undefined`, functions and dates; use `structuredClone` |
| `loose-equality` | P2 | correctness | `==` and `!=`; `x == null` and `typeof x == 'string'` aside |
| `low-cohesion-module` | P2 | architecture | A file of more than 200 lines that holds three or more groups of exported code that never use each other |
| `module-state` | P2 | architecture | A module-level `let` that is reassigned, or a module-level `Map`, `Set`, array or object the file changes, outside tests |
| `monkey-patch` | P2 | correctness | A method of a parameter or import replaced, a global added, another class's prototype patched; a `Symbol.for(..)` key with `configurable: true` and `g.x ??= {}` aside |
| `overlapping-cleanup` | P2 | lifecycle | Two cleanup mechanisms (registry, weak map, abort listener, close list) for one object in one function |
| `param-mutation` | P2 | contracts | A function that writes to a parameter's fields or elements (`p.x = ..`, `p.push(..)`, `delete p.x`) when its name does not say so (`set*`, `add*`, `update*`, `register*`…) |
| `predicate-returns-non-boolean` | P2 | contracts | An `is*`, `has*`, `can*` or `should*` function declared or written to return a string, number, object or array |
| `race-timer-leak` | P2 | async | `Promise.race` against a `setTimeout` that nothing clears |
| `raw-sql` | P2 | correctness | `$queryRaw`, `$executeRaw`, their `Unsafe` forms or a `sql` template with no `// raw: <why>` on its line or the line above |
| `redundant-state-flag` | P2 | correctness | `hasError` or `isItemsEmpty` kept beside the `error` or `items` it describes; set in a `catch` aside |
| `repeated-condition` | P2 | correctness | The same test twice in one `if`/`else if` chain or one `&&`/`\|\|` chain |
| `silent-guard` | P2 | errors | `if (!x) return` (or `return null`, `continue`) on a value not typed `unknown`, with no comment, outside `parse*`/`validate*`/`is*` |
| `skipped-test` | P2 | tests | `it.skip`, `describe.skip`, `xit`, `xdescribe`, `xtest`, `test.fixme` |
| `speculative-option` | P2 | contracts | An option of a function that no call passes: a choice nobody makes |
| `stuck-inflight-flag` | P2 | async | `busy = true; await …; busy = false` with the reset outside `finally` |
| `sync-named-async` | P2 | contracts | A `*Sync` function that is `async` or returns a `Promise` |
| `then-truthiness` | P2 | correctness | `if (x.then)`, `x && x.then`, `!!x?.then` on a value typed `any`, `unknown` or generic, instead of `typeof x.then === 'function'` |
| `try-named-throws` | P2 | contracts | A `try*` function that throws itself |
| `ts-ignore` | P2 | types | `@ts-ignore`, `@ts-nocheck`, a bare `@ts-expect-error`, at the start of a comment only |
| `unchecked-cast-helper` | P2 | types | `(x: unknown) => x as T`: a helper that casts an untyped parameter without a check |
| `unload-listener` | P2 | lifecycle | A `pagehide`, `beforeunload` or `unload` listener |
| `unreasoned-disable` | P2 | integrity | `eslint-disable*`, `oxlint-disable*` without `-- reason`; `biome-ignore` without `: reason` |
| `unstable-store-args` | P2 | lifecycle | Inline or ternary-picked functions passed to `useSyncExternalStore` |
| `unvalidated-parse` | P2 | types | `JSON.parse(text) as T`, `(await res.json()) as T`: parsed input given a type nothing checked |
| `weak-boundary-type` | P2 | contracts | An exported signature that takes or returns `Function`, `Object`, `{}` or `Record<string, any>` |
| `wrapper-registry` | P2 | architecture | A public wrapper factory remembering what it wrapped in a module `WeakMap`/`WeakSet` |
| `zombie-branch` | P2 | correctness | A branch that can never run: its condition is a private `const` set to `true` or `false`, or a parameter every caller passes the same literal |
| `alibi-comment` | P3 | comments | "just in case", "to be safe", "defensive" on a guard, `catch` or fallback |
| `await-in-loop` | P3 | async | `await` in a `for..of` whose iterations share no value |
| `boolean-naming` | P3 | readability | Double negatives: `isNotReady`, `hasNoItems`, `!noCache`, `!isDisabled` aside |
| `boolean-positional-args` | P3 | contracts | A call with two or more boolean literals |
| `constant-parameter` | P3 | contracts | A parameter of a function only its file calls, passed the same literal at three or more calls |
| `deep-nesting` | P3 | readability | Loops, branches, `switch` and `try` nested five or more deep inside one function |
| `defensive-fallback-chain` | P3 | errors | `a?.b?.c?.d ?? ''` on a path the same function also reads without `?.`: a guess about what may be missing |
| `empty-string-sentinel` | P3 | errors | `return ''` in a `catch` or as a missing-value guard (`if (!x) return ''`), outside `format*`, `render*`, `to*`… functions |
| `feature-envy` | P3 | architecture | A method that uses five or more members of one parameter and nothing of its own class |
| `flag-parameter` | P3 | contracts | A boolean parameter whose only use picks between two different things the function does |
| `flatmap-filter` | P3 | readability | `flatMap(x => c ? [] : [x])` to filter; `Object.fromEntries(x.flatMap(..))` |
| `hot-path-allocation` | P3 | readability | `new Intl.*`, `new TextEncoder()`, `new TextDecoder()` or a `Set`/`Map` of literals inside a loop, built from nothing the loop changes |
| `in-narrowing` | P3 | types | `'p' in x` in an `if` or `?:` test, where `x` is typed as a union of this repository's types |
| `local-symbol-key` | P3 | correctness | `globalThis[Symbol('x')]`: a module-local symbol as a global key, which a second copy of the module misses; use `Symbol.for` |
| `log-and-rethrow` | P3 | errors | A `catch` that only logs the error and throws it again, under a caller that logs it too |
| `long-condition` | P3 | readability | An `if` test with more than three `&&`/`\|\|` |
| `low-cohesion-class` | P3 | architecture | A class of four or more methods whose members split into groups that never touch each other |
| `micro-helper-fragmentation` | P3 | readability | A function that calls five or more one-line helpers in a row, each used only there |
| `mirrored-expectation` | P3 | tests | `expect(f(x)).toEqual(f(x))`: a test whose expected value is computed the way the actual one is; determinism tests aside |
| `mixed-positional-options` | P3 | contracts | `(a, { b }, c)`; callbacks, overload implementations and subclass methods aside |
| `mixed-responsibility-name` | P3 | readability | `loadAndValidateAndSave` |
| `nested-call-chain` | P3 | readability | A call argument that is a call with three or more arguments holding calls |
| `nested-ternary` | P3 | readability | A conditional inside another conditional's consequent or inside `??`, or a third case chained in the alternates; `a ? x : b ? y : z` is fine |
| `non-null-assertion` | P3 | types | `x!` |
| `over-mocked-test` | P3 | tests | A test with three or more modules of this repository mocked that asserts only what the mocks were called with |
| `rollback-array` | P3 | errors | An `undo`/`rollback`/`cleanups` array of closures replayed in a `catch` |
| `self-snapshot` | P3 | tests | `toMatchSnapshot()` on a computed value outside `e2e` |
| `sequential-await` | P3 | async | `const a = await f(); const b = await g()` where `g` needs nothing from `a` |
| `side-effect-ternary` | P3 | readability | `ok ? resolve() : reject()` as a statement |
| `stringly-typed-params` | P3 | contracts | An exported function with three required parameters in a row that are all `string`, or all `number` |
| `then-chain` | P3 | async | A `.then(…)` or `.catch(…)` chain outside tests, once per chain |
| `time-in-test` | P3 | tests | `setTimeout`, `sleep`, `delay`, `waitForTimeout` with a delay, in a test without fake timers |
| `too-many-positional` | P3 | contracts | More than three positional parameters |
| `trivial-test` | P3 | tests | A test that asserts but calls nothing imported, defined outside it or handed to it: `expect(typeof parse).toBe('function')` |
| `type-assertion` | P3 | types | `as T`, except `as const` |
| `unused-binding` | P3 | architecture | A local, import or type nothing reads; `_`-prefixed names, parameters and exported names do not count |
| `unused-parameter` | P3 | readability | A trailing parameter a non-exported function never reads; `_`-prefixed names and imposed signatures aside |
| `unused-suppression` | P3 | integrity | A `zeroslop-ignore` that hides nothing |
| `variable-shadowing` | P3 | readability | A block declares a variable of the same name as one of its function's, which is read before and after the block |
| `wall-clock-assertion` | P3 | tests | `Date.now()` or `performance.now()` inside `expect(..)` |
| `weak-assertions` | P3 | tests | A test whose every assertion is `toBeTruthy`, `toBeDefined`, `not.toThrow` or a bare `toHaveBeenCalled()` |
| `workaround-without-link` | P3 | comments | `workaround`, `hack`, `FIXME`, `XXX`… with no link anywhere in the comment block around it |
| `console-log` | P4 | readability | `console.log(…)` outside tests, scripts, command lines (`bin/`, `cli/`, a `#!` file) and examples |
| `early-let-mutation` | P4 | readability | `let x;` then `if (…) x = a; else x = b;`: a mutable binding for what is one expression |
| `else-after-exit` | P4 | readability | An `else` after an `if` branch that always returns, throws, breaks or continues |
| `history-comment` | P4 | comments | `previously`, `no longer`, `used to`, `this PR`… in a comment with no URL; a dependency or browser version such as `react@19.2.0` is not history |
| `hoist-regex` | P4 | readability | A constant regex built inside a function (`g`/`y` regexes aside) |
| `hoistable-inner-function` | P4 | readability | A named inner function of five or more lines that uses nothing of the function around it |
| `identity-mapper` | P4 | readability | `.map(x => x)`, `.filter(() => true)`, `.then(x => x)` |
| `import-alias` | P4 | readability | `import { a as b }` when nothing in the file is named `a`, no other module's `a` is imported and `a` is no global such as `setTimeout`; `import { strict as assert } from 'node:assert'` aside |
| `long-comment` | P4 | comments | A comment over `max` (4) lines on a declaration that is not exported |
| `narration-comment` | P4 | comments | "This function…", "Here we…", or a comment repeating the next line's words |
| `repeated-literal` | P4 | readability | A string of eight or more characters written five or more times in a file's functions; paths, keys, types, `case` labels and `typeof` checks aside |
| `rethrow-only-catch` | P4 | errors | `catch (e) { throw e }` and nothing else |
| `roundtrip-conversion` | P4 | readability | `String(String(x))`, `Boolean(!!x)`, `Array.from([...x])`, `Object.entries(Object.fromEntries(x))` |
| `single-use-alias` | P4 | readability | `const result = expr; return result` |
| `stale-parameter-doc` | P4 | comments | A JSDoc `@param` naming a parameter the function no longer has |
| `stateless-class` | P4 | readability | A class of only static methods, or of one method that uses no state, used only to call them |
| `tautological-jsdoc` | P4 | comments | `@param reader the reader`, `@returns` repeating the function's name |
| `todo-without-link` | P4 | comments | A `TODO` with no link; `TODO/<label>` aside |
| `unthrowing-try` | P4 | errors | A `try` around code that cannot throw: no call, `new`, `await`, iteration or member access |
| `vague-error-message` | P4 | errors | `throw new Error()`, `new Error('failed')`, `'something went wrong'`; an error class of its own with no message aside |

### Prose rules

What comments and Markdown files say. zeroslop reads every `.md` file except changelogs, licenses and community files, and skips fenced and indented code, inline code, double-quoted text and URLs; `<!-- zeroslop-ignore <rule>: <reason> -->` covers the block after it.

| Rule | Priority | Category | What it catches |
|---|---|---|---|
| `ai-artifact-leak` | P1 | integrity | `oaicite`, `:contentReference[`, `turn0search3`, `grok_card` or `utm_source=chatgpt.com` in a source file or a Markdown file: a marker an AI chat assistant left in pasted text |
| `broken-markdown-table` | P2 | correctness | A Markdown table row with more or fewer cells than its header, or a `\|` inside a code span that splits a cell |
| `ai-markdown-slop` | P4 | comments | Bullets led by emoji, three `- **Lead-in.** text` bullets in a row, a headline heading (`The Hidden …`, `The … Trap`), two or more em-dashes in a file's prose or one in a heading |
| `ai-prose-comment` | P4 | comments | A comment or Markdown line with `delve`, `leverage`, `robust`, `seamless`, `it's worth noting`, `in today's`, `furthermore` and the like, or `it's not X, it's Y`; `ensure` and `Note that` in comments only |

### Semantic rules

What the linked program shows: the call graph, clone classes, tests and what they reach.

| Rule | Priority | Category | What it catches |
|---|---|---|---|
| `swapped-arguments` | P1 | correctness | A call passing two arguments named after each other's parameters: `area(height, width)` for `area(width, height)`; names under three characters aside |
| `test-without-assertion` | P1 | tests | A test of three or more statements that asserts nothing, through its helpers, callbacks and page objects included |
| `unit-mismatch` | P1 | correctness | An argument named in one unit passed where the parameter, or `setTimeout`/`setInterval`, takes another: `delaySeconds` for milliseconds, `sizeKb` for `maxBytes` |
| `duplicate-code` | P2 | duplication | The same statements, up to renamed locals and literal values: two whole function bodies, or a run of six or more three times; one finding per set of copies |
| `internal-mock` | P2 | tests | `vi.mock` or `jest.mock` of a module of this repository |
| `mutating-query` | P2 | contracts | A `get*`/`is*`/`has*`/`can*`/`should*`/`find*`/`compute*` function that writes state it does not own; `OrCreate`/`OrInit`/`ensure` names and lazy caches (`??=`, `if (!x) x = …`, `if (x) return x`) aside |
| `near-duplicate` | P2 | duplication | Functions of eight or more statements that share 80% of them |
| `stacked-retry` | P2 | errors | A retry loop or `retry(…)` callback around a function that already retries |
| `test-app-source-import` | P2 | tests | An example, e2e or test app importing another package's `src/` by a relative path |
| `data-clump` | P3 | contracts | The same three parameters, by name and type, in a row in three or more functions of one package |
| `duplicate-type-shape` | P3 | duplication | An object type of four or more members declared again in another file |
| `near-duplicate-type` | P3 | duplication | Two object types of four or more fields sharing 80% of them, but not all |
| `test-only-export` | P3 | tests | An export of production code that only tests import |
| `sibling-naming` | P4 | readability | A file exporting functions named with three synonyms for one verb: `getUser`, `fetchPosts`, `loadComments` |

### Architecture rules

How modules, packages and layers depend on each other.

| Rule | Priority | Category | What it catches |
|---|---|---|---|
| `layer-inversion` | P1 | architecture | An import that reaches past another package's `exports` into its files, or up a `[[layer]]` the config forbids |
| `call-site-ritual` | P2 | architecture | The same two calls of the repository, as consecutive statements, in three or more functions |
| `field-leak` | P2 | architecture | Another module reads a `private`, `protected` or `_`-prefixed member of a class or interface of this repository, on a receiver typed by annotation, `new Class()` or the class itself; subclasses and tests aside |
| `forwarding-chain` | P2 | architecture | Three or more pure forwarders in a row |
| `generic-imports-specific` | P2 | architecture | A module under `utils/`, `shared/`, `common/`, `core/` or `lib/` importing one under `pages/`, `features/` or `components/` |
| `hotspot-function` | P2 | architecture | A function with five or more P1 to P3 findings of three or more rules: where a refactor pays most |
| `hub-module` | P2 | architecture | A module that ten or more modules import and that imports `max` (15) or more itself |
| `module-cycle` | P2 | architecture | Modules that import each other at runtime; `import type`, type-only uses and `import()` do not count |
| `patch-pileup` | P2 | architecture | A source file that keeps being patched (five fixes, reverts or workarounds in the last 200 commits; seven commits, half of them patches; or four commits on the branch) and carries the marks: a function of cognitive complexity 15 or more, or two findings such as `silent-guard`, `swallowed-error`, `compat-shim` or `double-cast` |
| `tangle` | P2 | architecture | A directory and its subdirectory that import each other at runtime, barrel re-exports aside |
| `unresolved-import` | P2 | architecture | A relative, absolute or alias import that reaches no file |
| `unused-export` | P2 | architecture | An export no other module imports, types and re-exports included, in a module that is not an entry point |
| `unused-file` | P2 | architecture | A file no entry point, framework convention, script or test reaches |
| `barrel-bloat` | P3 | architecture | An internal `index` file that re-exports ten or more modules, whose importers each use one or two of them |
| `prop-drilling` | P3 | architecture | A value passed unchanged through four or more functions, over two or more files, before one reads it |
| `pure-forwarder` | P3 | architecture | A module-level function that only returns a call of another with its own parameters, unchanged; entry-point exports, values and `obj.method(x)` aside |
| `scattered-env-read` | P3 | architecture | The same `process.env.KEY` or `import.meta.env.KEY` read in three or more files of one package; examples aside |
| `single-implementation-interface` | P3 | architecture | An interface or abstract class that one class implements and no entry point exports |
| `temporal-coupling` | P3 | architecture | Two files with no import between them that change in the same commits most of the time |
| `unnecessary-export-hop` | P3 | architecture | A non-index module re-exporting a value only its own package imports |

Imports resolve the way TypeScript does (tsconfig `paths` and `extends`, package `imports`, `.js` naming a `.ts` file) and workspace packages (`pnpm-workspace.yaml`, `workspaces`) resolve to their source through `exports`, `main` or `types`, all without `node_modules`. A relative import of a build output, such as a root shim's `require('./dist/x.js')`, resolves to its source too.

`unused-export` and `unused-file` start from the entry points: a manifest's `exports`, `main`, `module`, `types` and `bin`, and the source files its `files` lists; files `package.json` scripts run; `index.html` module scripts; file paths written in tool configs such as `vite.config.ts`; Vike `+` files, Next `app/` and `pages/` files, Rakkas routes, Nest's `src/main` and decorated classes, Telefunc `.telefunc.` files and test setup files; anything under `scripts/` or `bin/`; files holding only `declare global` or `declare module` augmentations; and the globs under `[roots] entries`. An entry point's exports are its interface and are never reported. Where something zeroslop cannot read may import a file (a computed `import()` or `require()`, a `.vue`, `.svelte`, `.astro` or `.mdx` file, a framework zeroslop does not model, a package with no entry point), `unused-file` stays silent; in a package with a `.vue`, `.svelte`, `.astro` or `.mdx` file, `unused-export` does too.

Generated files are parsed but not linted: `@generated`, `auto-generated`, `do not edit` and similar in the leading comment, `*.gen.ts` and `*.generated.ts(x)`, files `.gitattributes` marks `linguist-generated`, files an `.openapi-generator/FILES` manifest lists, and the build output under a tsconfig `outDir`.

### Diff rules

These compare the base with the head, so they run with `--diff` only.

| Rule | Priority | Category | What it catches |
|---|---|---|---|
| `deleted-invariant` | P1 | integrity | A production function that loses an `assert(…)`, `assertUsage(…)` or `invariant(…)` with no other check or `throw` in its place |
| `generated-marker-added` | P1 | integrity | A hand-written file that gains a generated-code marker (diff mode) |
| `softened-failure` | P1 | errors | A production function that drops a `throw` and adds a `console.warn`/`console.error` or an empty `return` instead |
| `strictness-regression` | P1 | integrity | A `tsconfig*.json` that turns off `strict`, `strictNullChecks`, `noImplicitAny`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`, `noImplicitReturns`, `noFallthroughCasesInSwitch`, `verbatimModuleSyntax` or `isolatedModules`, through `extends` too; it cannot be suppressed |
| `asymmetric-clone-edit` | P2 | duplication | A change to one copy of duplicated code that leaves its other copies as they were |
| `bolted-on-parameter` | P2 | contracts | A parameter added to a function that already had three or more |
| `complexity-regression` | P2 | readability | A function whose cognitive complexity rose by 5 or more, to 10 or more (diff mode) |
| `default-changed` | P2 | contracts | An exported function whose default parameter value changed from one literal to another |
| `deleted-assertion` | P2 | tests | A test that lost assertions (diff mode) |
| `deleted-test` | P2 | tests | A deleted test file or removed tests, unless the same titles appear in another test file |
| `optionality-regression` | P2 | contracts | An exported parameter or type property that was optional at base and is required now |
| `stale-comment-reference` | P2 | comments | A comment naming in backticks a declaration the change removed |
| `suppression-added` | P2 | integrity | A `zeroslop-ignore` directive the change adds (diff mode) |
| `surface-growth` | P2 | contracts | An exported type that gains four or more members, or a file that gains eight or more exports, in one change (diff mode) |
| `sync-to-async` | P2 | contracts | An exported function that was synchronous at base and is `async` now |
| `type-widening-regression` | P2 | contracts | An exported parameter or return type that was concrete at base and is `any`, `unknown`, `object` or `Function` now |
| `misplaced-export` | P3 | architecture | A new export its module does not use and exactly one other module imports |
| `moved-and-modified` | P3 | integrity | A function moved to another file and rewritten in the same change |
| `pr-oversized` | P3 | integrity | A change over 100 source files or 2,500 lines of production code (diff mode) |

### Type-aware rules

These read the types TypeScript infers, through tsrs, the TypeScript 7.1 checker built into the binary. Each snapshot is checked as committed, with the repository's `tsconfig.json` (a strict one when there is none) and the types of installed packages when `node_modules` is there. They run on production source files.

A type the checker cannot find (a package that is not installed, a missing `@types/node`) reads as `any`, so in a file that reads one, itself or through its imports, the rules `any` could mislead stay silent: `implied-eval`, `unnecessary-type-assertion`, `redundant-type-constituent`, `duplicate-type-constituent`, `object-to-string`, `unsorted-array-sort`, `inconsistent-return`, `reject-non-error`, `unsafe-type-assertion`, `unsafe-template-value`, `unnecessary-type-conversion`, `unsafe-any-leak`, `unsafe-argument`, `non-instance-assignment`, `boolean-coercion-trap`, `unchecked-rejection-parameter` and `nullish-default-opportunity`. In a JavaScript file every parameter is `any`, so `unsafe-any-leak` and `unsafe-argument` skip it. `unnecessary-condition` leaves alone what TypeScript cannot judge: a property or reassigned variable a call may have changed, an index read, a global some runtimes lack, and `while (true)`; a rule that needs `strictNullChecks` stays silent in files without it.

| Rule | Priority | Category | What it catches |
|---|---|---|---|
| `array-delete` | P1 | correctness | `delete items[i]` on an array, which leaves a hole |
| `floating-promise` | P1 | async | A promise that is neither awaited, returned, voided nor caught |
| `implied-eval` | P1 | correctness | A string of code passed to `setTimeout`, `setInterval` or `new Function` |
| `misused-promise` | P1 | async | A promise used as a condition, or an async function passed where a void callback is expected |
| `misused-spread` | P1 | correctness | A promise, `Map`, function, array or class instance spread into an object |
| `mixed-plus-operands` | P1 | correctness | `+` on an object, a symbol, or a number and a bigint; number and string is fine |
| `unawaited-return-in-try` | P1 | async | `return promise` without `await` inside `try`, so a rejection skips the `catch` |
| `unsafe-unary-minus` | P1 | correctness | `-x` on a value that is not a number or a bigint |
| `confusing-void-expression` | P2 | types | The result of a call that returns nothing used as a value; `() => log(x)` is fine |
| `exhaustive-union` | P2 | types | A `switch` on a union or enum that misses some of its members |
| `for-in-array` | P2 | correctness | `for..in` over an array |
| `inconsistent-return` | P2 | correctness | A function that returns a value on some paths and nothing on others, unless it declares its return type |
| `non-instance-assignment` | P2 | types | A plain object where a class instance is expected |
| `object-to-string` | P2 | correctness | An object without its own `toString()` turned into a string: `[object Object]` |
| `reject-non-error` | P2 | errors | A promise rejected with a value that is not an `Error` |
| `unbound-method` | P2 | correctness | A class method that uses `this`, taken off its object without binding it |
| `unsafe-any-leak` | P2 | types | An `any` assigned, called, read from or returned |
| `unsafe-argument` | P2 | types | An `any` passed to a typed parameter |
| `unsafe-enum-comparison` | P2 | types | An enum compared with a raw value or another enum |
| `unsafe-template-value` | P2 | correctness | An object, array or symbol in a template literal |
| `unsafe-type-assertion` | P2 | types | An `as T` that narrows to a type the checker cannot prove; it replaces `type-assertion` there |
| `unsorted-array-sort` | P2 | correctness | `.sort()` without a comparator on an array that is not of strings |
| `useless-default-assignment` | P2 | types | A default for a value the types say is never `undefined` |
| `async-without-await` | P3 | async | An `async` function with no `await` |
| `await-non-promise` | P3 | async | `await` on a value whose type is not Promise-like |
| `boolean-coercion-trap` | P3 | types | A number or string, nullable or not, as a condition, where `0` and `''` read as false |
| `deprecated-use` | P3 | contracts | A use of something marked `@deprecated` |
| `generated-empty-object-type` | P3 | types | A type that resolves to `{}`, such as `Omit<{ a: number }, 'a'>` |
| `incompatible-accessors` | P3 | types | A getter whose type its setter does not accept |
| `mixed-enum` | P3 | types | An enum with both number and string members |
| `redundant-type-constituent` | P3 | types | A union or intersection member another member overrides: `string \| any`, `unknown & T` |
| `single-use-type-parameter` | P3 | types | A type parameter used once, such as `parse<T>(raw: string): T` |
| `throw-non-error` | P3 | errors | Throwing a string, a number or a plain object instead of an `Error` |
| `unchecked-rejection-parameter` | P3 | errors | A `.catch` callback parameter not typed `unknown` |
| `unnecessary-condition` | P3 | types | A condition, `?.`, `??` or `== null` the types prove is always the same |
| `unnecessary-type-conversion` | P3 | types | `String(str)`, `!!bool`, `+num`: a conversion to the type the value has |
| `unsafe-enum-assignment` | P3 | types | A raw value or another enum's member where an enum is expected |
| `duplicate-type-constituent` | P4 | types | A union or intersection that repeats a member |
| `filter-first` | P4 | readability | `.filter(..)[0]` instead of `.find(..)` |
| `index-membership` | P4 | readability | `indexOf(x) !== -1` instead of `.includes(x)` |
| `manual-starts-ends-with` | P4 | readability | A prefix or suffix check by index, `slice` or regex instead of `startsWith`/`endsWith` |
| `meaningless-void` | P4 | readability | `void` on a call that returns nothing, or on a value |
| `mutable-private-field` | P4 | types | A private field never reassigned after construction but not `readonly` |
| `nullish-default-opportunity` | P4 | readability | `a \|\| b` or `a ? a : b` for a default, which also replaces `0`, `''` and `false` |
| `optional-chain-opportunity` | P4 | readability | `a && a.b && a.b.c` instead of `a?.b?.c` |
| `reduce-initializer-cast` | P4 | types | `reduce(.., [] as T[])` instead of `reduce<T[]>(.., [])` |
| `redundant-boolean-comparison` | P4 | readability | A boolean compared with `true` or `false` |
| `return-this-type` | P4 | types | A method returning `this` typed as its class instead of `this` |
| `unnecessary-qualifier` | P4 | readability | A namespace or enum qualifier inside that namespace or enum |
| `unnecessary-template-expression` | P4 | readability | `${name}` alone in a template literal |
| `unnecessary-type-arguments` | P4 | types | A type argument equal to the parameter's default |
| `unnecessary-type-assertion` | P4 | types | An `as T` or `!` that does not change the expression's type |

## Suppressions

```ts
// zeroslop-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

A directive covers the statement or declaration after it, or the one it ends, and names its rules and a reason of two or more words. Block, JSDoc and JSX (`{/* … */}`) comments work too. A directive with no reason is `invalid-suppression`, one that hides nothing is `unused-suppression`, and in diff mode each one a change adds is `suppression-added`.

To adopt zeroslop on a large codebase, `zeroslop --update-allow .zeroslop.allow` writes the key of every current finding; listed findings are not reported. Keys hold no line numbers, so unrelated edits do not invalidate them, and the entry of a fixed finding disappears on the next update.

## Configuration

Nothing is required. A `.zeroslop.toml` at the repository root handles the exceptions:

```toml
fail_on = "p1"               # p1 | p2 | p3 | p4 | none; --fail-on overrides it
strict = false               # true: fail on every finding and allow one-line comments only
exclude = ["scripts/**"]     # added to node_modules, dist, build and the other built-in excludes

[rules]
"console-log" = "off"        # off | on | p1 | p2 | p3 | p4
"cognitive-complexity" = { priority = "p2", max = 30 }  # rules with a limit take `max`

[roots]
entries = ["src/plugins/*.ts"]   # files something outside the repository loads

[[package]]                  # applies to the files `path` matches, later tables over earlier ones
path = "packages/ui"
profile = "library"          # app | library: which rules apply
rules = { "module-state" = "off" }

[[layer]]                    # top layer first: a layer may import the ones listed after it, not before
name = "ui"
paths = ["src/components", "src/pages"]
[[layer]]
name = "domain"
paths = ["src/domain"]
```

Unknown keys, values and rule ids are errors, and so is `max` on a rule without a limit.

## How it works

zeroslop builds a complete model of the repository at one moment, a *program*: every file parsed, every import resolved, every exported name traced to its declaration, the call graph and the clone classes. Every rule runs on that program, and in diff mode on two of them, the base and the head, whose findings are subtracted by key. [docs/architecture.md](docs/architecture.md) walks through the pipeline and how to add a rule.

## License

MIT
