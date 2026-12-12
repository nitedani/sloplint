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
zeroslop --top 20             # the 20 most important findings
zeroslop --list-rules
```

Findings come errors first, then by priority, P1 (critical: a runtime bug, a lost error, a leak, a test that proves nothing) to P4 (low: polish), each rule's together; `--sort path` orders them by file instead, and `--top 20` prints only the first 20 while the exit code, the counts, JSON and SARIF keep all.

`--format text` (the default) prints each finding with its priority, line and help; `--format json` gives every finding with its key, priority, category, status (`new`, `worsened`) and witnesses; `--format sarif` gives SARIF 2.1.0 for code scanning, with each finding's key as its fingerprint.

Exit codes: `0` when nothing is at or above `--fail-on` (default `error`), also in a repository with no TypeScript or JavaScript; `1` when something is; `2` for a wrong flag, rule id, config, allowlist or git revision.

## Rules

| Rule | Priority | Default | What it catches |
|---|---|---|---|
| `swallowed-error` | P1 | error | An empty `catch`, a `catch` path that ends without using the error (`void e` and `_ = e` do not count), `.catch(() => {})`, `.catch(noop)`, `.then(ok, () => null)`; tests aside |
| `side-effect-ternary` | P3 | error | `ok ? resolve() : reject()` as a statement |
| `then-truthiness` | P2 | error | `if (x.then)`, `x && x.then`, `!!x?.then` on a value typed `any`, `unknown` or generic, instead of `typeof x.then === 'function'` |
| `unused-export` | P2 | error | An export no other module imports, types and re-exports included, in a module that is not an entry point |
| `unused-file` | P2 | error | A file no entry point, framework convention, script or test reaches |
| `unused-binding` | P3 | error | A local, import or type nothing reads; `_`-prefixed names, parameters and exported names do not count |
| `module-cycle` | P2 | error | Modules that import each other at runtime; `import type`, type-only uses and `import()` do not count |
| `internal-mock` | P2 | error | `vi.mock` or `jest.mock` of a module of this repository |
| `dropped-error-cause` | P2 | error | `throw new X(..)` in a `catch` without `{ cause }` or a mention of the caught error |
| `callback-pyramid` | P2 | error | Function literals passed as arguments, nested three deep (`describe`/`it` blocks aside) |
| `flatmap-filter` | P3 | error | `flatMap(x => c ? [] : [x])` to filter; `Object.fromEntries(x.flatMap(..))` |
| `nested-ternary` | P3 | error | A conditional inside another conditional's consequent or inside `??`, or a third case chained in the alternates; `a ? x : b ? y : z` is fine |
| `long-condition` | P3 | error | An `if` test with more than three `&&`/`\|\|` |
| `history-comment` | P4 | error | `previously`, `no longer`, `used to`, `this PR`… in a comment with no URL; a dependency or browser version such as `react@19.2.0` is not history |
| `tautological-jsdoc` | P4 | error | `@param reader the reader`, `@returns` repeating the function's name |
| `workaround-without-link` | P3 | error | `workaround`, `hack`, `FIXME`, `XXX`… with no link anywhere in the comment block around it |
| `compat-shim` | P2 | error | `legacy`/`compat`/`shim` names, files and comments; `export const old = current`; `@deprecated` before 1.0; one function taking two argument orders |
| `mixed-positional-options` | P3 | error | `(a, { b }, c)`; callbacks, overload implementations and subclass methods aside |
| `import-alias` | P4 | error | `import { a as b }` when nothing in the file is named `a`, no other module's `a` is imported and `a` is no global such as `setTimeout`; `import { strict as assert } from 'node:assert'` aside |
| `any-type` | P2 | error | `any` outside tests, except a `catch` parameter, `T extends (...args: any[]) => any` or `Record<string, any>`, and overload implementations |
| `double-cast` | P2 | error | `as any`, `<any>x`, `as unknown as T`, outside tests |
| `ts-ignore` | P2 | error | `@ts-ignore`, `@ts-nocheck`, a bare `@ts-expect-error`, at the start of a comment only |
| `unreasoned-disable` | P2 | error | `eslint-disable*`, `oxlint-disable*` without `-- reason`; `biome-ignore` without `: reason` |
| `time-in-test` | P3 | error | `setTimeout`, `sleep`, `delay`, `waitForTimeout` with a delay, in a test without fake timers |
| `wall-clock-assertion` | P3 | error | `Date.now()` or `performance.now()` inside `expect(..)` |
| `tautological-assertion` | P1 | error | `expect(x).toBe(x)`, a literal against a literal, `assert.equal(a, a)` |
| `focused-test` | P1 | error | `.only` on `it`, `test`, `describe` |
| `pure-forwarder` | P3 | error | A module-level function that only returns a call of another with its own parameters, unchanged; entry-point exports, values and `obj.method(x)` aside |
| `mutating-query` | P2 | error | A `get*`/`is*`/`has*`/`can*`/`should*`/`find*`/`compute*` function that writes state it does not own; `OrCreate`/`OrInit`/`ensure` names and lazy caches (`??=`, `if (!x) x = …`, `if (x) return x`) aside |
| `duplicate-code` | P2 | error | The same statements, up to renamed locals and literal values: two whole function bodies, or a run of six or more three times; one finding per set of copies |
| `test-app-source-import` | P2 | error | An example, e2e or test app importing another package's `src/` by a relative path |
| `monkey-patch` | P2 | off / error | A method of a parameter or import replaced, a global added, another class's prototype patched; a `Symbol.for(..)` key with `configurable: true` and `g.x ??= {}` aside |
| `unload-listener` | P2 | off / error | A `pagehide`, `beforeunload` or `unload` listener |
| `uncleared-interval` | P1 | warn / error | `setInterval(..)` whose handle is thrown away |
| `test-only-export` | P3 | warn | An export of production code that only tests import |
| `silent-guard` | P2 | warn | `if (!x) return` (or `return null`, `continue`) on a value not typed `unknown`, with no comment, outside `parse*`/`validate*`/`is*` |
| `nested-call-chain` | P3 | warn | A call argument that is a call with three or more arguments holding calls |
| `cognitive-complexity` | P2 | warn | SonarSource cognitive complexity over `max` (20), each function, arrow and callback scored alone |
| `narration-comment` | P4 | warn | "This function…", "Here we…", or a comment repeating the next line's words |
| `long-comment` | P4 | warn | A comment over `max` (4) lines on a declaration that is not exported |
| `ai-prose-comment` | P4 | warn | `ensure`, `robust`, `seamless`, `comprehensive`, `leverage`, `Note that` |
| `todo-without-link` | P4 | warn | A `TODO` with no link; `TODO/<label>` aside |
| `alibi-comment` | P3 | warn | "just in case", "to be safe", "defensive" on a guard, `catch` or fallback |
| `too-many-positional` | P3 | warn | More than three positional parameters |
| `boolean-positional-args` | P3 | warn | A call with two or more boolean literals |
| `mixed-responsibility-name` | P3 | warn | `loadAndValidateAndSave` |
| `type-assertion` | P3 | warn | `as T`, except `as const` |
| `non-null-assertion` | P3 | warn | `x!` |
| `weak-assertions` | P3 | warn | A test whose every assertion is `toBeTruthy`, `toBeDefined`, `not.toThrow` or a bare `toHaveBeenCalled()` |
| `self-snapshot` | P3 | warn | `toMatchSnapshot()` on a computed value outside `e2e` |
| `leaked-listener` | P1 | warn | `addEventListener`/`.on` with an inline handler in a function, without `signal`, `once` or a returned disposer |
| `rollback-array` | P3 | warn | An `undo`/`rollback`/`cleanups` array of closures replayed in a `catch` |
| `overlapping-cleanup` | P2 | warn | Two cleanup mechanisms (registry, weak map, abort listener, close list) for one object in one function |
| `wrapper-registry` | P2 | warn | A public wrapper factory remembering what it wrapped in a module `WeakMap`/`WeakSet` |
| `unreleased-reader` | P1 | warn | `getReader()`, `tee()` or a `Request`/`Response` `clone()` with a path to a normal return that never releases or reads it |
| `sequential-await` | P3 | warn | `const a = await f(); const b = await g()` where `g` needs nothing from `a` |
| `await-in-loop` | P3 | warn | `await` in a `for..of` whose iterations share no value |
| `effect-fetch-setstate` | P2 | warn | A `useEffect` that loads data through `.then` or an async function into a state setter |
| `duplicate-store-factory` | P2 | warn | Two components in a file calling the same `create*` store factory in `useMemo` |
| `unstable-store-args` | P2 | warn | Inline or ternary-picked functions passed to `useSyncExternalStore` |
| `hoist-regex` | P4 | warn | A constant regex built inside a function (`g`/`y` regexes aside) |
| `tangle` | P2 | warn | A directory and its subdirectory that import each other at runtime, barrel re-exports aside |
| `unresolved-import` | P2 | warn | A relative, absolute or alias import that reaches no file |
| `near-duplicate` | P2 | warn | Functions of eight or more statements that share 80% of them |
| `duplicate-type-shape` | P3 | warn | An object type of four or more members declared again in another file |
| `forwarding-chain` | P2 | warn | Three or more pure forwarders in a row |
| `test-without-assertion` | P1 | warn | A test of three or more statements that asserts nothing, through its helpers, callbacks and page objects included |
| `single-implementation-interface` | P3 | warn | An interface or abstract class that one class implements and no entry point exports |
| `stacked-retry` | P2 | warn | A retry loop or `retry(…)` callback around a function that already retries |
| `field-leak` | P2 | warn | Another module reads a `private`, `protected` or `_`-prefixed member of a class or interface of this repository, on a receiver typed by annotation, `new Class()` or the class itself; subclasses and tests aside |
| `param-mutation` | P2 | warn | A function that writes to a parameter's fields or elements (`p.x = ..`, `p.push(..)`, `delete p.x`) when its name does not say so (`set*`, `add*`, `update*`, `register*`…) |
| `empty-string-sentinel` | P3 | warn | `return ''` in a `catch` or as a missing-value guard (`if (!x) return ''`), outside `format*`, `render*`, `to*`… functions |
| `sibling-naming` | P4 | warn | A file exporting functions named with three synonyms for one verb: `getUser`, `fetchPosts`, `loadComments` |
| `boolean-naming` | P3 | warn | Double negatives: `isNotReady`, `hasNoItems`, `!noCache`, `!isDisabled` aside |
| `hot-path-allocation` | P3 | warn | `new Intl.*`, `new TextEncoder()`, `new TextDecoder()` or a `Set`/`Map` of literals inside a loop, built from nothing the loop changes |
| `trivial-test` | P3 | warn | A test that asserts but calls nothing imported, defined outside it or handed to it: `expect(typeof parse).toBe('function')` |
| `repeated-literal` | P4 | warn | A string of eight or more characters written five or more times in a file's functions; paths, keys, types, `case` labels and `typeof` checks aside |
| `in-narrowing` | P3 | warn | `'p' in x` in an `if` or `?:` test, where `x` is typed as a union of this repository's types |
| `patch-pileup` | P2 | warn | A source file that keeps being patched (five fixes, reverts or workarounds in the last 200 commits; seven commits, half of them patches; or four commits on the branch) and carries the marks: a function of cognitive complexity 15 or more, or two findings such as `silent-guard`, `swallowed-error`, `compat-shim` or `double-cast` |
| `complexity-regression` | P2 | warn | A function whose cognitive complexity rose by 5 or more, to 10 or more (diff mode) |
| `deleted-assertion` | P2 | warn | A test that lost assertions (diff mode) |
| `pr-oversized` | P3 | warn | A change over 100 source files or 2,500 lines of production code (diff mode) |
| `surface-growth` | P2 | warn | An exported type that gains four or more members, or a file that gains eight or more exports, in one change (diff mode) |
| `suppression-added` | P2 | warn | A `zeroslop-ignore` directive the change adds (diff mode) |
| `promise-constructor-antipattern` | P1 | warn | `new Promise(async …)`, whose throws reject nothing, or a `new Promise` that only forwards another promise |
| `layer-inversion` | P1 | warn | An import that reaches past another package's `exports` into its files, or up a `[[layer]]` the config forbids |
| `zombie-branch` | P2 | warn | A branch that can never run: its condition is a private `const` set to `true` or `false`, or a parameter every caller passes the same literal |
| `weak-boundary-type` | P2 | off / warn | An exported signature that takes or returns `Function`, `Object`, `{}` or `Record<string, any>` |
| `speculative-option` | P2 | warn | An option of a function that no call passes: a choice nobody makes |
| `boolean-state-soup` | P2 | warn | Three or more boolean states that always change together, one at a time true: one state spread over several flags |
| `low-cohesion-module` | P2 | warn | A file of more than 200 lines that holds three or more groups of exported code that never use each other |
| `deep-nesting` | P3 | warn | Loops, branches, `switch` and `try` nested five or more deep inside one function |
| `variable-shadowing` | P3 | warn | A block declares a variable of the same name as one of its function's, which is read before and after the block |
| `stringly-typed-params` | P3 | warn | An exported function with three required parameters in a row that are all `string`, or all `number` |
| `flag-parameter` | P3 | warn | A boolean parameter whose only use picks between two different things the function does |
| `data-clump` | P3 | warn | The same three parameters, by name and type, in a row in three or more functions of one package |
| `micro-helper-fragmentation` | P3 | warn | A function that calls five or more one-line helpers in a row, each used only there |
| `feature-envy` | P3 | warn | A method that uses five or more members of one parameter and nothing of its own class |
| `prop-drilling` | P3 | warn | A value passed unchanged through four or more functions, over two or more files, before one reads it |
| `barrel-bloat` | P3 | warn / off | An internal `index` file that re-exports ten or more modules, whose importers each use one or two of them |
| `temporal-coupling` | P3 | warn | Two files with no import between them that change in the same commits most of the time |
| `defensive-fallback-chain` | P3 | warn | `a?.b?.c?.d ?? ''` on a path the same function also reads without `?.`: a guess about what may be missing |
| `log-and-rethrow` | P3 | warn | A `catch` that only logs the error and throws it again, under a caller that logs it too |
| `over-mocked-test` | P3 | warn | A test with three or more modules of this repository mocked that asserts only what the mocks were called with |
| `else-after-exit` | P4 | warn | An `else` after an `if` branch that always returns, throws, breaks or continues |
| `early-let-mutation` | P4 | warn | `let x;` then `if (…) x = a; else x = b;`: a mutable binding for what is one expression |
| `stateless-class` | P4 | warn | A class of only static methods, or of one method that uses no state, used only to call them |
| `parse-error` | P1 | error | A file or workspace manifest the parser rejects; it cannot be turned off |
| `invalid-suppression` | P2 | error | A `zeroslop-ignore` with an unknown rule or no reason |
| `unused-suppression` | P3 | error | A `zeroslop-ignore` that hides nothing |
| `generated-marker-added` | P1 | error | A hand-written file that gains a generated-code marker (diff mode) |

`off / error` gives the default in an app and in a library. A package is a library when its manifest has `exports`, `main`, `module` or `bin` and is not `private`.

Imports resolve the way TypeScript does (tsconfig `paths` and `extends`, package `imports`, `.js` naming a `.ts` file) and workspace packages (`pnpm-workspace.yaml`, `workspaces`) resolve to their source through `exports`, `main` or `types`, all without `node_modules`. A relative import of a build output, such as a root shim's `require('./dist/x.js')`, resolves to its source too.

`unused-export` and `unused-file` start from the entry points: a manifest's `exports`, `main`, `module`, `types` and `bin`, and the source files its `files` lists; files `package.json` scripts run; `index.html` module scripts; file paths written in tool configs such as `vite.config.ts`; Vike `+` files, Next `app/` and `pages/` files, Rakkas routes, Nest's `src/main` and decorated classes, Telefunc `.telefunc.` files and test setup files; anything under `scripts/` or `bin/`; files holding only `declare global` or `declare module` augmentations; and the globs under `[roots] entries`. An entry point's exports are its interface and are never reported. Where something zeroslop cannot read may import a file (a computed `import()` or `require()`, a `.vue`, `.svelte`, `.astro` or `.mdx` file, a framework zeroslop does not model, a package with no entry point), `unused-file` stays silent; in a package with a `.vue`, `.svelte`, `.astro` or `.mdx` file, `unused-export` does too.

Generated files are parsed but not linted: `@generated`, `auto-generated`, `do not edit` and similar in the leading comment, `*.gen.ts` and `*.generated.ts(x)`, files `.gitattributes` marks `linguist-generated`, files an `.openapi-generator/FILES` manifest lists, and the build output under a tsconfig `outDir`.

### Type-aware rules

These read the types TypeScript infers, through [tsrs](https://github.com/oxc-project/tsrs), the TypeScript 7.1 checker ported to Rust and built into the binary: no Node, no `typescript` package, no `node_modules` needed. Each snapshot is checked as committed, with the repository's `tsconfig.json` (a strict one when there is none) and the types of installed packages when `node_modules` is there. They run on production source files. A type the checker cannot find (a package that is not installed, a missing `@types/node`) reads as `any`, so in a file that reads one, itself or through its imports, the rules `any` could mislead stay silent: `implied-eval`, `unnecessary-type-assertion`, `redundant-type-constituent`, `duplicate-type-constituent`, `object-to-string`, `unsorted-array-sort`, `inconsistent-return`, `reject-non-error`, `unsafe-type-assertion`, `unsafe-template-value`, `unnecessary-type-conversion`, and the policy rules `unsafe-any-leak`, `unsafe-argument`, `non-instance-assignment`, `boolean-coercion-trap` and `nullish-default-opportunity`. `unnecessary-condition` leaves alone what TypeScript cannot judge: a property or reassigned variable a call may have changed, an index read, a global some runtimes lack, and `while (true)`; a rule that needs `strictNullChecks` stays silent in files without it.

| Rule | Priority | Default | What it catches |
|---|---|---|---|
| `implied-eval` | P1 | error | A string of code passed to `setTimeout`, `setInterval` or `new Function` |
| `unnecessary-condition` | P3 | warn | A condition, `?.`, `??` or `== null` the types prove is always the same |
| `exhaustive-union` | P2 | warn | A `switch` on a union or enum that misses some of its members |
| `floating-promise` | P1 | warn | A promise that is neither awaited, returned, voided nor caught |
| `misused-promise` | P1 | warn | A promise used as a condition, or an async function passed where a void callback is expected |
| `await-non-promise` | P3 | warn | `await` on a value whose type is not Promise-like |
| `unnecessary-type-assertion` | P4 | warn | An `as T` or `!` that does not change the expression's type |
| `redundant-type-constituent` | P3 | warn | A union or intersection member another member overrides: `string \| any`, `unknown & T` |
| `duplicate-type-constituent` | P4 | warn | A union or intersection that repeats a member |
| `throw-non-error` | P3 | warn | Throwing a string, a number or a plain object instead of an `Error` |
| `object-to-string` | P2 | warn | An object without its own `toString()` turned into a string: `[object Object]` |
| `for-in-array` | P2 | warn | `for..in` over an array |
| `unsorted-array-sort` | P2 | warn | `.sort()` without a comparator on an array that is not of strings |
| `unbound-method` | P2 | warn | A class method that uses `this`, taken off its object without binding it |
| `array-delete` | P1 | warn | `delete items[i]` on an array, which leaves a hole |
| `unsafe-unary-minus` | P1 | warn | `-x` on a value that is not a number or a bigint |
| `unawaited-return-in-try` | P1 | warn | `return promise` without `await` inside `try`, so a rejection skips the `catch` |
| `misused-spread` | P1 | warn | A promise, `Map`, function, array or class instance spread into an object |
| `mixed-plus-operands` | P1 | warn | `+` on an object, a symbol, or a number and a bigint; number and string is fine |
| `useless-default-assignment` | P2 | warn | A default for a value the types say is never `undefined` |
| `confusing-void-expression` | P2 | warn | The result of a call that returns nothing used as a value; `() => log(x)` is fine |
| `inconsistent-return` | P2 | warn | A function that returns a value on some paths and nothing on others, unless it declares its return type |
| `reject-non-error` | P2 | warn | A promise rejected with a value that is not an `Error` |
| `unsafe-type-assertion` | P2 | warn | An `as T` that narrows to a type the checker cannot prove; it replaces `type-assertion` there |
| `unsafe-template-value` | P2 | warn | An object, array or symbol in a template literal |
| `unsafe-enum-comparison` | P2 | warn | An enum compared with a raw value or another enum |
| `async-without-await` | P3 | warn | An `async` function with no `await` |
| `deprecated-use` | P3 | warn | A use of something marked `@deprecated` |
| `single-use-type-parameter` | P3 | warn | A type parameter used once, such as `parse<T>(raw: string): T` |
| `unnecessary-type-conversion` | P3 | warn | `String(str)`, `!!bool`, `+num`: a conversion to the type the value has |
| `incompatible-accessors` | P3 | warn | A getter whose type its setter does not accept |
| `mixed-enum` | P3 | warn | An enum with both number and string members |
| `unsafe-enum-assignment` | P3 | warn | A raw value or another enum's member where an enum is expected |
| `generated-empty-object-type` | P3 | warn | A type that resolves to `{}`, such as `Omit<{ a: number }, 'a'>` |
| `redundant-boolean-comparison` | P4 | warn | A boolean compared with `true` or `false` |
| `unnecessary-template-expression` | P4 | warn | `${name}` alone in a template literal |
| `unnecessary-type-arguments` | P4 | warn | A type argument equal to the parameter's default |
| `unnecessary-qualifier` | P4 | warn | A namespace or enum qualifier inside that namespace or enum |
| `meaningless-void` | P4 | warn | `void` on a call that returns nothing, or on a value |
| `filter-first` | P4 | warn | `.filter(..)[0]` instead of `.find(..)` |
| `index-membership` | P4 | warn | `indexOf(x) !== -1` instead of `.includes(x)` |
| `manual-starts-ends-with` | P4 | warn | A prefix or suffix check by index, `slice` or regex instead of `startsWith`/`endsWith` |
| `reduce-initializer-cast` | P4 | warn | `reduce(.., [] as T[])` instead of `reduce<T[]>(.., [])` |
| `return-this-type` | P4 | warn | A method returning `this` typed as its class instead of `this` |
| `mutable-private-field` | P4 | warn | A private field never reassigned after construction but not `readonly` |

### Policy rules

Off until `[policy]` in `.zeroslop.toml` turns them on, as errors unless `[rules]` sets another level.

| Rule | Priority | Default | What it catches | Turned on by |
|---|---|---|---|---|
| `unit-spec-policy` | P3 | off | A test file or `it`/`test` block the change adds, unless a commit of the change has a `Unit-spec: <path> — <why>` trailer naming it (diff mode) | `unit_specs = "restricted"` |
| `raw-sql` | P3 | off | `$queryRaw`, `$executeRaw`, their `Unsafe` forms or a `sql` template with no `// raw: <why>` on its line or the line above | `no_raw_sql = true` |
| `private-hash` | P4 | off | A `#private` class member | `no_private_hash = true` |
| `plain-error-throw` | P3 | off | `throw new Error(…)` or `throw new TypeError(…)` outside tests | `require_assert_usage = true` |
| `module-state` | P2 | off | A module-level `let` that is reassigned, or a module-level `Map`, `Set`, array or object the file changes, outside tests and `module_state_allowed` | `global_state = "getGlobalObject"` |
| `then-chain` | P3 | off | A `.then(…)` or `.catch(…)` chain outside tests, once per chain | `async_style = "await-only"` |
| `reexport-only-module` | P3 | off | A file the globs match whose every statement is `export … from` | `no_reexport_only = ["src/**/index.ts"]` |
| `console-log` | P4 | off | `console.log(…)` outside tests | `no_console_log = true` |
| `tailwind-arbitrary-px` | P4 | off | An arbitrary pixel value such as `w-[13px]` in a JSX `className` or `class` | `no_arbitrary_px = true` |
| `unsafe-any-leak` | P2 | off | An `any` assigned, called, read from or returned | `strict_types = true` |
| `unsafe-argument` | P2 | off | An `any` passed to a typed parameter | `strict_types = true` |
| `non-instance-assignment` | P2 | off | A plain object where a class instance is expected | `strict_types = true` |
| `boolean-coercion-trap` | P3 | off | A number, string or nullable value as a condition, where `0` and `''` read as false | `strict_types = true` |
| `unchecked-rejection-parameter` | P3 | off | A `.catch` callback parameter not typed `unknown` | `strict_types = true` |
| `optional-chain-opportunity` | P4 | off | `a && a.b && a.b.c` instead of `a?.b?.c` | `strict_nullish_style = true` |
| `nullish-default-opportunity` | P4 | off | `a \|\| b` for a default, which also replaces `0`, `''` and `false` | `strict_nullish_style = true` |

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

[[layer]]                    # top layer first: a layer may import the ones listed after it, not before
name = "ui"
paths = ["src/components", "src/pages"]
[[layer]]
name = "domain"
paths = ["src/domain"]
```

Unknown keys, values and rule ids are errors, and so is `max` on a rule without a limit. In diff mode `.zeroslop.toml` and `.zeroslop.allow` are read from the base, so a PR cannot lower its own bar; its edits apply once it merges.

`zeroslop --update-allow .zeroslop.allow` writes the key of every current finding; listed findings are not reported. Keys hold no line numbers, so unrelated edits do not invalidate them.
