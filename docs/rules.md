# Rules

Every rule slopzero runs, grouped by what it reads. `slopzero --list-rules` prints the same list. Priorities run from P1 (the program is or may be wrong) to P4 (polish); `[rules]` in `.slopzero.toml` can turn a rule off or give it another priority. The lane says where a fix lands: `shape` moves a boundary (a signature other code depends on, a state model, which module owns something), `local` stays inside one function body.

`monkey-patch`, `unload-listener` and `weak-boundary-type` check libraries only, and `barrel-bloat` apps only. A package is a library when its manifest has `exports`, `main`, `module` or `bin` and is not `private`.

## Structural rules

What one file's syntax, scopes and control flow show.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `array-callback-return` | P1 | local | correctness | A `.filter`, `.find`, `.some`, `.every`, `.reduce`, `.flatMap` or `.sort` callback with a block body where a path, or a bare `return`, gives no value; a callback with no `return` at all is `map-without-return` |
| `async-promise-executor` | P1 | local | async | `new Promise(async (resolve) => …)`: a throw inside the executor becomes an unhandled rejection and the promise never settles |
| `catch-falls-through` | P1 | local | errors | `let x; try { x = f() } catch { log() }` then `x.y`: the `catch` neither leaves nor sets `x`, and the read after it does not check it |
| `command-injection` | P1 | local | correctness | `exec` or `execSync` from `child_process` given a command built with a template or `+`, or `spawn` and `execFile` the same with `shell: true`; tests aside |
| `constant-binary-expression` | P1 | local | correctness | `x === {}`, `!a === null`, `typeof x === 'strng'`, `a + b ?? 0`, `null ?? x`, `on \|\| true`, `x && false`: an outcome that never depends on the other operand |
| `duplicate-case` | P1 | local | correctness | Two `case` labels of one `switch` with the same test, so the later case never runs; tests with calls aside |
| `finally-overrides-error` | P1 | local | errors | A `return`, `throw`, `break` or `continue` that leaves a `finally` block, so the `try`'s error or result is lost |
| `focused-test` | P1 | local | tests | `.only` on `it`, `test`, `describe` |
| `identical-branches` | P1 | local | correctness | `if (c) A else A`, `c ? a : a`, or a `switch` case repeating another's statements; cases that only `return` or `throw` aside |
| `identical-operands` | P1 | local | correctness | `a.x === a.x`, `n - n`, `x !== x` (a NaN test, `Number.isNaN(x)`): the same expression without calls on both sides of a comparison, `-`, `/`, `%`, `&`, `\|` or `^` |
| `ignored-pure-return` | P1 | local | correctness | `s.trim();`, `xs.toSorted();`, `s.replace(/a/g, b);`, `xs.filter(f);` as a statement: a call that returns a new string or array and changes nothing |
| `impossible-length-check` | P1 | local | correctness | `xs.length < 0`, `xs.length >= 0`, or `0 > seen.size` on a `new Set` or `new Map`: always false or always true |
| `parse-error` | P1 | local | integrity | A file or workspace manifest the parser rejects; it cannot be turned off |
| `promise-constructor-antipattern` | P1 | local | async | A `new Promise` that only forwards another promise; an `async` executor is `async-promise-executor` |
| `stale-check-after-await` | P1 | local | async | `if (!this.ready) { await init(); this.ready = true }`: shared state (`this.x`, `ref.current`, module state) checked before an `await` and relied on after it |
| `stub-implementation` | P1 | local | correctness | A production function that only throws `not implemented`, or whose empty body or bare `return` carries a `TODO`, `stub` or `placeholder` comment |
| `tautological-assertion` | P1 | local | tests | An assertion that cannot fail: `expect(x).toBe(x)`, `assert.equal(a, a)`, a literal against an equal literal (or an unequal one under `.not`), `expect(true).toBeTruthy()` |
| `test-mode-branch` | P1 | local | integrity | Production code reading `NODE_ENV === 'test'`, `VITEST`, `JEST_WORKER_ID`, `PLAYWRIGHT`, `CYPRESS` or `IS_TEST` |
| `unawaited-async-assertion` | P1 | local | tests | `expect(…).resolves`, `expect(…).rejects` or `assert.rejects(…)` as a bare statement in a test: it never fails the test |
| `uncleared-interval` | P1 | local | lifecycle | `setInterval(..)` whose handle is thrown away |
| `unreachable-code` | P1 | local | correctness | Statements after a `return`, `throw`, `break` or `continue` that always leaves the block; hoisted functions, types and a closing `break` aside |
| `unsafe-html-sink` | P1 | local | correctness | `el.innerHTML`, `document.write`, `insertAdjacentHTML` or `dangerouslySetInnerHTML` given markup from a parameter, a prop, `location` or a response body that no `sanitize*` or `escape*` function passed; tests aside |
| `unsafe-negation` | P1 | local | correctness | `!key in object`, `!value instanceof Class`: the `!` negates the left operand only |
| `any-type` | P2 | local | types | `any` outside tests, except a `catch` parameter, `T extends (...args: any[]) => any` or `Record<string, any>`, and overload implementations |
| `assert-never-throws` | P2 | shape | contracts | An `assert*` function (or an `ensure*` declared `asserts x`) that never throws; `*Warning`, `*Info` and `*Log` aside |
| `boolean-state-soup` | P2 | local | types | Three or more boolean states that always change together, one at a time true: one state spread over several flags |
| `catastrophic-regex` | P2 | local | correctness | `(a+)+`, `(\w+\s?)*`, `(\d\|\w)+`, `(a\|aa)+` in a regex literal or `new RegExp('…')`: a repeated group that can match the same text in many ways, so a failing match takes exponential time |
| `cognitive-complexity` | P2 | shape | readability | Cognitive complexity (branches, loops and handlers, weighted by nesting) over `max` (20), each function, arrow and callback scored alone |
| `compat-shim` | P2 | shape | architecture | `legacy`/`compat`/`shim` names, files and comments; `export const old = current`; `@deprecated` before 1.0; one function taking two argument orders |
| `derived-state-effect` | P2 | local | lifecycle | A `useEffect` that only computes a value and stores it with a state setter |
| `double-cast` | P2 | local | types | `as any`, `<any>x`, `as unknown as T`, outside tests |
| `dropped-error-cause` | P2 | local | errors | `throw new X(..)` in a `catch` without `{ cause }` or a mention of the caught error |
| `duplicate-settlement` | P2 | local | async | `resolve` or `reject` called again on a path that already settled the promise |
| `duplicate-store-factory` | P2 | shape | duplication | Two components in a file calling the same `create*` store factory in `useMemo` |
| `effect-fetch-setstate` | P2 | local | lifecycle | A `useEffect` that loads data through `.then` or an async function into a state setter |
| `imported-state-mutation` | P2 | local | correctness | `items.push(x)`, `config.debug = true` or `cache.clear()` on state another module of the repository owns |
| `invalid-suppression` | P2 | local | integrity | A `slopzero-ignore` with an unknown rule or no reason |
| `json-roundtrip-clone` | P2 | local | correctness | `JSON.parse(JSON.stringify(x))` in source, which drops `undefined`, functions and dates; use `structuredClone` |
| `leaked-listener` | P2 | local | lifecycle | `addEventListener`/`.on` with an inline handler in a function, without `signal`, `once` or a returned disposer |
| `loose-equality` | P2 | local | correctness | `==` and `!=`; `x == null` and `typeof x == 'string'` aside |
| `low-cohesion-module` | P2 | shape | architecture | A file of more than 200 lines that holds three or more groups of exported code that never use each other |
| `monkey-patch` | P2 | local | correctness | A method of a parameter or import replaced, a global added, another class's prototype patched; a `Symbol.for(..)` key with `configurable: true` and `g.x ??= {}` aside |
| `overlapping-cleanup` | P2 | local | lifecycle | Two cleanup mechanisms (registry, weak map, abort listener, close list) for one object in one function |
| `param-mutation` | P2 | shape | contracts | A function that writes to a parameter's fields or elements (`p.x = ..`, `p.push(..)`, `delete p.x`) when its name does not say so (`set*`, `add*`, `update*`, `register*`…) |
| `predicate-returns-non-boolean` | P2 | shape | contracts | An `is*`, `has*`, `can*` or `should*` function declared or written to return a string, number, object or array |
| `prototype-pollution-key` | P2 | local | correctness | `for (const k in src) target[k] = src[k]`, or a loop over `Object.keys`/`Object.entries`, writing into a parameter's object with no `__proto__`, `constructor` or `hasOwn` check; tests aside |
| `race-timer-leak` | P2 | local | async | `Promise.race` against a `setTimeout` that nothing clears |
| `raw-sql` | P2 | local | correctness | SQL spliced from values passed to `$queryRawUnsafe`, `unsafe`, `raw`, `query`, `execute` or `exec` without bound placeholders or `// raw: <why>` |
| `redundant-state-flag` | P2 | local | correctness | `hasError` or `isItemsEmpty` kept beside the `error` or `items` it describes; set in a `catch` aside |
| `repeated-condition` | P2 | local | correctness | The same test twice in one `if`/`else if` chain or one `&&`/`\|\|` chain |
| `skipped-test` | P2 | local | tests | `it.skip`, `describe.skip`, `xit`, `xdescribe`, `xtest`, `test.fixme` |
| `speculative-option` | P2 | shape | contracts | An option of a function that no call passes: a choice nobody makes |
| `stuck-inflight-flag` | P2 | local | async | `busy = true; await …; busy = false` with the reset outside `finally` |
| `switch-fallthrough` | P2 | local | correctness | A `case` with statements that can run on into the next case, with no `// falls through` comment |
| `sync-named-async` | P2 | shape | contracts | A `*Sync` function that is `async` or returns a `Promise` |
| `template-curly-in-string` | P2 | local | correctness | `'Hello ${name}'` in quotes where `name` is a variable in scope; `${ENV_VAR}` and tests aside |
| `then-truthiness` | P2 | local | correctness | `if (x.then)`, `x && x.then`, `!!x?.then` on a value typed `any`, `unknown` or generic, instead of `typeof x.then === 'function'` |
| `try-named-throws` | P2 | shape | contracts | A `try*` function that throws itself |
| `ts-ignore` | P2 | local | types | `@ts-ignore`, `@ts-nocheck`, a bare `@ts-expect-error`, at the start of a comment only |
| `unbounded-concurrency` | P2 | shape | async | `Promise.all(urls.map(async (u) => fetch(u)))` and other I/O per item (`readFile`, `exec`, `query`…) with no limiter; array literals, chunks and tests aside |
| `unchecked-cast-helper` | P2 | local | types | `(x: unknown) => x as T`: a helper that casts an untyped parameter without a check |
| `unload-listener` | P2 | local | lifecycle | A `pagehide`, `beforeunload` or `unload` listener |
| `unreasoned-disable` | P2 | local | integrity | `eslint-disable*`, `oxlint-disable*` without `-- reason`; `biome-ignore` without `: reason` |
| `unstable-store-args` | P2 | local | lifecycle | Inline or ternary-picked functions passed to `useSyncExternalStore` |
| `unvalidated-parse` | P2 | local | types | `JSON.parse(text) as T`, `(await res.json()) as T`: parsed input given a type nothing checked |
| `weak-boundary-type` | P2 | shape | contracts | An exported signature that takes or returns `Function`, `Object`, `{}` or `Record<string, any>` |
| `wrapper-registry` | P2 | shape | architecture | A public wrapper factory remembering what it wrapped in a module `WeakMap`/`WeakSet` |
| `zombie-branch` | P2 | local | correctness | A branch that can never run: its condition is a private `const` set to `true` or `false`, or a parameter every caller passes the same literal |
| `alibi-comment` | P3 | local | comments | "just in case", "to be safe", "defensive" on a guard, `catch` or fallback |
| `await-in-loop` | P3 | local | async | `await` in a `for..of` whose iterations share no value |
| `boolean-naming` | P3 | local | readability | Double negatives: `isNotReady`, `hasNoItems`, `!noCache`, `!isDisabled` aside |
| `boolean-positional-args` | P3 | shape | contracts | A call with two or more boolean literals |
| `callback-pyramid` | P3 | local | readability | Function literals passed as arguments, nested three deep (`describe`/`it` blocks aside) |
| `constant-parameter` | P3 | shape | contracts | A parameter of a function only its file calls, passed the same literal at three or more calls |
| `control-flow-as-table` | P3 | shape | readability | An `if`/`else if` chain or `switch` of six or more branches that each compare one value with a literal and return or assign a constant: a lookup table |
| `deep-nesting` | P3 | local | readability | Loops, branches, `switch` and `try` nested five or more deep inside one function |
| `defensive-fallback-chain` | P3 | local | errors | `a?.b?.c?.d ?? ''` on a path the same function also reads without `?.`: a guess about what may be missing |
| `empty-string-sentinel` | P3 | local | errors | `return ''` in a `catch` or as a missing-value guard (`if (!x) return ''`), outside `format*`, `render*`, `to*`… functions |
| `exclusive-optional-fields` | P3 | shape | contracts | `assert(!(o.a && o.b))`, `if (o.a && o.b) throw`, or `if (o.a)` asserting `!o.b` with its mirror: two optional fields kept apart by checks instead of a discriminated union; parsed `values`, `args` and `query` aside |
| `feature-envy` | P3 | shape | architecture | A method that uses five or more members of one parameter and nothing of its own class |
| `flag-parameter` | P3 | shape | contracts | A boolean parameter whose only use picks between two different things the function does |
| `hot-path-allocation` | P3 | local | readability | `new Intl.*`, `new TextEncoder()`, `new TextDecoder()` or a `Set`/`Map` of literals inside a loop, built from nothing the loop changes |
| `in-narrowing` | P3 | local | types | `'p' in x` in an `if` or `?:` test, where `x` is typed as a union of this repository's types |
| `local-symbol-key` | P3 | local | correctness | `globalThis[Symbol('x')]`: a module-local symbol as a global key, which a second copy of the module misses; use `Symbol.for` |
| `log-and-rethrow` | P3 | local | errors | A `catch` that only logs the error and throws it again, under a caller that logs it too |
| `long-condition` | P3 | local | readability | An `if` test with more than three `&&`/`\|\|` |
| `low-cohesion-class` | P3 | shape | architecture | A class of four or more methods whose members split into groups that never touch each other |
| `map-without-return` | P3 | local | correctness | A `.map`, `.filter`, `.find`, `.some`, `.every`, `.flatMap` or `.reduce` callback with a block body and no `return`, or a `.map` whose array is thrown away |
| `micro-helper-fragmentation` | P3 | local | readability | A function that calls five or more one-line helpers in a row, each used only there |
| `mirrored-expectation` | P3 | local | tests | `expect(f(x)).toEqual(f(x))`: a test whose expected value is computed the way the actual one is; determinism tests aside |
| `mixed-positional-options` | P3 | shape | contracts | `(a, { b }, c)`; callbacks, overload implementations and subclass methods aside |
| `mixed-responsibility-name` | P3 | local | readability | `loadAndValidateAndSave` |
| `module-state` | P3 | local | architecture | A module-level `let` that is reassigned, or a module-level `Map`, `Set`, array or object the file changes, outside tests |
| `nested-ternary` | P3 | local | readability | A conditional inside another conditional's consequent or inside `??`, or a third case chained in the alternates; `a ? x : b ? y : z` is fine |
| `over-mocked-test` | P3 | local | tests | A test with three or more modules of this repository mocked that asserts only what the mocks were called with |
| `rollback-array` | P3 | local | errors | An `undo`/`rollback`/`cleanups` array of closures replayed in a `catch` |
| `sequential-await` | P3 | local | async | `const a = await f(); const b = await g()` where `g` needs nothing from `a` |
| `side-effect-ternary` | P3 | local | readability | `ok ? resolve() : reject()` as a statement |
| `silent-guard` | P3 | local | errors | `if (!x) return` (or `return null`, `continue`) on a value not typed `unknown`, with no comment, outside `parse*`/`validate*`/`is*` |
| `stringly-typed-params` | P3 | shape | contracts | An exported function with three required parameters in a row that are all `string`, or all `number` |
| `swallowed-error` | P3 | local | errors | An empty `catch`, a `catch` path that ends without using the error (`void e` and `_ = e` do not count), `.catch(() => {})`, `.catch(noop)`, `.then(ok, () => null)`; tests aside |
| `then-chain` | P3 | local | async | A `.then(…)` or `.catch(…)` chain outside tests, once per chain |
| `time-in-test` | P3 | local | tests | `setTimeout`, `sleep`, `delay`, `waitForTimeout` with a delay, in a test without fake timers |
| `too-many-positional` | P3 | shape | contracts | More than three positional parameters |
| `trivial-test` | P3 | local | tests | A test that asserts but calls nothing imported, defined outside it or handed to it: `expect(typeof parse).toBe('function')` |
| `unreleased-reader` | P3 | local | lifecycle | `getReader()`, `tee()` or a `Request`/`Response` `clone()` with a path to a normal return that never releases or reads it |
| `unused-binding` | P3 | local | architecture | A local, import or type nothing reads; `_`-prefixed names, parameters and exported names do not count |
| `unused-parameter` | P3 | local | readability | A trailing parameter a non-exported function never reads; `_`-prefixed names and imposed signatures aside |
| `unused-suppression` | P3 | local | integrity | A `slopzero-ignore` that hides nothing |
| `variable-shadowing` | P3 | local | readability | A block declares a variable of the same name as one of its function's, which is read before and after the block |
| `wall-clock-assertion` | P3 | local | tests | `Date.now()` or `performance.now()` inside `expect(..)` |
| `workaround-without-link` | P3 | local | comments | `workaround`, `hack`, `FIXME`, `XXX`… with no link anywhere in the comment block around it |
| `console-log` | P4 | local | readability | `console.log(…)` outside tests, scripts, command lines (`bin/`, `cli/`, a `#!` file) and examples |
| `early-let-mutation` | P4 | local | readability | `let x;` then `if (…) x = a; else x = b;`: a mutable binding for what is one expression |
| `else-after-exit` | P4 | local | readability | An `else` after an `if` branch that always returns, throws, breaks or continues |
| `history-comment` | P4 | local | comments | `previously`, `no longer`, `used to`, `this PR`… in a comment with no URL; a dependency or browser version such as `react@19.2.0` is not history |
| `hoist-regex` | P4 | local | readability | A constant regex built inside a function (`g`/`y` regexes aside) |
| `hoistable-inner-function` | P4 | local | readability | A named inner function of five or more lines that uses nothing of the function around it |
| `identity-mapper` | P4 | local | readability | `.map(x => x)`, `.filter(() => true)`, `.then(x => x)` |
| `import-alias` | P4 | local | readability | `import { a as b }` when nothing in the file is named `a`, no other module's `a` is imported and `a` is no global such as `setTimeout`; `import { strict as assert } from 'node:assert'` aside |
| `long-comment` | P4 | local | comments | A comment over `max` (4) lines on a declaration that is not exported |
| `narration-comment` | P4 | local | comments | "This function…", "Here we…", or a comment repeating the next line's words |
| `non-null-assertion` | P4 | local | types | `x!` |
| `redundant-array-pass` | P4 | local | readability | `.filter(f).length` compared with 0, or `.map(f).flat()`: an array built only to read one thing from it |
| `repeated-literal` | P4 | local | readability | A string of eight or more characters written five or more times in a file's functions; paths, keys, types, `case` labels and `typeof` checks aside |
| `rethrow-only-catch` | P4 | local | errors | `catch (e) { throw e }` and nothing else |
| `roundtrip-conversion` | P4 | local | readability | `String(String(x))`, `Boolean(!!x)`, `Array.from([...x])`, `Object.entries(Object.fromEntries(x))` |
| `single-use-alias` | P4 | local | readability | `const result = expr; return result` |
| `stale-parameter-doc` | P4 | local | comments | A JSDoc `@param` naming a parameter the function no longer has |
| `stateless-class` | P4 | local | readability | A class of only static methods, or of one method that uses no state, used only to call them |
| `tautological-jsdoc` | P4 | local | comments | `@param reader the reader`, `@returns` repeating the function's name |
| `todo-without-link` | P4 | local | comments | A `TODO` with no link; `TODO/<label>` aside |
| `type-assertion` | P4 | local | types | `as T`, except `as const` |
| `unthrowing-try` | P4 | local | errors | A `try` around code that cannot throw: no call, `new`, `await`, iteration or member access |
| `vague-error-message` | P4 | local | errors | `throw new Error()`, `new Error('failed')`, `'something went wrong'`; an error class of its own with no message aside |
| `weak-assertions` | P4 | local | tests | A test whose every assertion is `toBeTruthy`, `toBeDefined`, `not.toThrow` or a bare `toHaveBeenCalled()` |

## Prose rules

What comments and Markdown files say. slopzero reads every `.md` file except changelogs, licenses and community files, and skips fenced and indented code, inline code, double-quoted text and URLs; `<!-- slopzero-ignore <rule>: <reason> -->` covers the block after it.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `ai-artifact-leak` | P1 | local | integrity | `oaicite`, `:contentReference[`, `turn0search3`, `grok_card` or `utm_source=chatgpt.com` in a source file or a Markdown file: a marker an AI chat assistant left in pasted text |
| `broken-markdown-table` | P2 | local | correctness | A Markdown table row with more or fewer cells than its header, or a `\|` inside a code span that splits a cell |
| `ai-markdown-slop` | P4 | local | comments | Structural generated-Markdown patterns: emoji-led bullet lists, three `- **Lead-in.** text` bullets in a row (skipping backticked API/CLI reference lists), high-density em-dash overuse (four or more with dense prose or two in one sentence), repetitive identical sentence/bullet openings, or hollow recap sections |
| `ai-prose-comment` | P4 | local | comments | Generated-sounding comments or Markdown prose: structural contrast rhetoric (`it's not just X, it's Y`), unmistakable AI filler idioms (`it is worth noting`, `tapestry of`, `delve into`), or a cluster of two or more buzzwords (`robust`, `seamless`, `leverage`, `comprehensive`, etc.) in the same comment or paragraph; skips commented-out code |

## Semantic rules

What the linked program shows: the call graph, clone classes, tests and what they reach.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `swapped-arguments` | P1 | local | correctness | A call passing two arguments named after each other's parameters: `area(height, width)` for `area(width, height)`; names under three characters aside |
| `test-without-assertion` | P1 | local | tests | A test of three or more statements that asserts nothing, through its helpers, callbacks and page objects included |
| `unit-mismatch` | P1 | local | correctness | An argument named in one unit passed where the parameter, or `setTimeout`/`setInterval`, takes another: `delaySeconds` for milliseconds, `sizeKb` for `maxBytes` |
| `duplicate-code` | P2 | shape | duplication | The same statements, up to renamed locals and literal values: two whole function bodies, or a run of six or more three times; one finding per set of copies |
| `inlined-slice-complexity` | P2 | shape | readability | A function whose one-use private helpers together reach twice the `cognitive-complexity` limit (40) while none reaches it alone, and two or more of them take three or more parameters or mutate one |
| `mutating-query` | P2 | shape | contracts | A `get*`/`is*`/`has*`/`can*`/`should*`/`find*`/`compute*` function that writes state it does not own; `OrCreate`/`OrInit`/`ensure` names and lazy caches (`??=`, `if (!x) x = …`, `if (x) return x`) aside |
| `near-duplicate` | P2 | shape | duplication | Functions of eight or more statements that share 80% of them |
| `sibling-adapter-clone` | P2 | shape | duplication | Two packages or sibling directories with three or more files that pair by name (`claude-ask.ts` and `codex-ask.ts`) and share 60% or more of their code |
| `stacked-retry` | P2 | local | errors | A retry loop or `retry(…)` callback around a function that already retries |
| `test-app-source-import` | P2 | local | tests | An example, e2e or test app importing another package's `src/` by a relative path |
| `data-clump` | P3 | shape | contracts | The same three parameters, by name and type, in a row in three or more functions of one package |
| `duplicate-type-shape` | P3 | shape | duplication | An object type of four or more members declared again in another file |
| `impossible-states` | P3 | shape | contracts | Two or more pieces of state (React cells, class fields, module or closure `let`s, optional fields of an object type) that the code never sets in some of the combinations their types allow, such as busy while failed |
| `internal-mock` | P3 | local | tests | `vi.mock` or `jest.mock` of a module of this repository |
| `near-duplicate-type` | P3 | shape | duplication | Two object types of four or more fields sharing 80% of them, but not all |
| `test-only-export` | P3 | local | tests | An export of production code that only tests import |
| `sibling-naming` | P4 | local | readability | A file exporting functions named with three synonyms for one verb: `getUser`, `fetchPosts`, `loadComments` |

## React rules

What a component's or custom hook's hook calls, state cells, effects and rendered lists show: `useState`, `useReducer`, `useEffect`, their dependency arrays and `.map` into JSX.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `rules-of-hooks` | P1 | local | lifecycle | `useX()` inside an `if`, loop, `switch`, `?:`, `&&`, `try`, after an early `return`, in a callback, or in a function that is neither a component nor a `use*` hook, in a file with JSX or a React import; `use()`, tests and stories aside |
| `deps-suppression-density` | P2 | shape | integrity | Three or more `react-hooks/exhaustive-deps` disables on the hooks of one component, or one on a `useMemo` or `useCallback` |
| `effect-cascade` | P2 | shape | lifecycle | Effects that set state other effects depend on: a chain through two or more effects, a cycle, or one cell set by three or more effects; subscriptions with a cleanup aside |
| `missing-jsx-key` | P2 | local | lifecycle | `items.map((item) => <Row />)` without a `key`, or a `<>` fragment returned from `.map` |
| `reset-effect` | P2 | shape | lifecycle | `useEffect(() => { setA(null); setB(0) }, [id])`: an effect that only sets cells back to constants when a dependency changes; effects with a cleanup or that touch something outside React aside |
| `state-explosion` | P2 | shape | architecture | A component or custom hook with `max` (9) or more `useState` or `useReducer` cells of its own; tests and stories aside |
| `uncleaned-resource` | P2 | local | lifecycle | An effect that starts `setInterval`, `subscribe`, `addEventListener`, `new WebSocket`, an observer or a worker that its cleanup does not release; `{ once: true }`, an aborted `signal` and a handle kept in a ref aside |

## Closed-world rules

What the program shows about declarations whose every use slopzero sees: what each call and JSX site passes, which member names the code reads and writes, and where a union is tested. A function, component or type a package exports to the outside world is not closed, so these rules never report a library's public API.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `duplicate-union` | P3 | shape | duplication | A string-literal union of three or more members declared again with the same members in another file; a re-export and generated files aside |
| `phantom-option-member` | P3 | shape | contracts | A member of a destructured options parameter, or a `p.m ?? e` read, that no call passes; or an optional member of a type that code reads and nothing sets |
| `repeated-dispatch` | P3 | shape | architecture | A string-literal union of three or more members that four or more functions in three or more files each test member by member: every new member must be added in each; `max` sets the number of functions |
| `unpassed-prop` | P3 | shape | contracts | A destructured prop of a component with two or more JSX sites, none spreading props, that no site passes |
| `write-only-field` | P3 | shape | contracts | A type member that code writes and nothing reads, by name or as a string key; types with an index signature and values passed to `JSON.stringify` or `postMessage` aside |
| `dead-default` | P4 | local | contracts | A parameter default that never applies: each call passes a literal, an object, or a value that cannot be `undefined` |
| `unused-result` | P4 | local | contracts | A function returning a value whose three or more calls all throw it away; `void`, `Promise<void>` and `this` returns aside |

## Boundary rules

How values cross a module's edges: injected dependencies, casts and probes, stripped fields, type escapes and test doubles.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `cast-and-probe` | P2 | shape | types | Casts to `Record<string, unknown>`, `any`, an index signature or an inline object type read by member or index: five or more in a function, or eight in a file; type predicates and `asserts` functions aside |
| `deps-bag` | P2 | shape | contracts | A function with `max` (6) or more `deps.x ?? impl` or `{ x = impl } = deps` defaults on one optional parameter; literal defaults, React props and tests aside |
| `leaky-seam` | P2 | shape | architecture | An exported function that returns a module-level `Map`, `Set`, array or object by reference, which a caller in another module mutates; copies, `Readonly` returns and tests aside |
| `suppression-cluster` | P2 | shape | types | A declaration of the repository whose uses need five or more `@ts-ignore`, `@ts-expect-error`, `as any` or `as unknown as` escapes in three or more files |
| `test-double-in-prod-type` | P2 | shape | integrity | An exported union with a `'fake'`, `'mock'`, `'stub'`, `'dummy'` or `'test'` member, or a property so named, that production code reads in a condition; test tooling aside |
| `dto-strip` | P3 | shape | types | `const { a: _a, b: _b, c: _c, ...rest } = value`: a rest destructuring that drops three or more properties into `_`-prefixed names |
| `optional-spread-ritual` | P3 | shape | types | `...(x !== undefined ? { x } : {})`, mirrored or with `!= null`, written `max` (20) or more times in one package |

## Async rules

The order of reads, writes, checks and `await`s in one async function, where another call can run in between.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `missing-abort-propagation` | P2 | local | async | A function with an `AbortSignal` in scope that calls `fetch`, or a function of the repository that takes a signal, without passing one |
| `persisted-rmw-across-await` | P2 | shape | async | `const s = await readState(); await work(); await writeState(s)`: a read of persisted state, an `await` of other work, then a write of the same key built from the read; inside a lock or with an updater aside |
| `toctou-across-await` | P2 | local | async | `if (!cache.has(k)) { await load(); cache.set(k, v) }` on a module or instance map, or `exists(p)`, an `await`, then a write to `p`: two callers both pass the check; storing the promise itself aside |

## Architecture rules

How modules, packages and layers depend on each other.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `layer-inversion` | P1 | shape | architecture | An import that reaches past another package's `exports` into its files, or up a `[[layer]]` the config forbids |
| `call-site-ritual` | P2 | shape | architecture | The same two calls of the repository, as consecutive statements, in three or more functions |
| `field-leak` | P2 | shape | architecture | Another module reads a `private`, `protected` or `_`-prefixed member of a class or interface of this repository, on a receiver typed by annotation, `new Class()` or the class itself; subclasses and tests aside |
| `forwarding-chain` | P2 | shape | architecture | Three or more pure forwarders in a row |
| `generic-imports-specific` | P2 | shape | architecture | A module under `utils/`, `shared/`, `common/`, `core/` or `lib/` importing one under `pages/`, `features/` or `components/` |
| `god-module` | P2 | shape | architecture | A source file of 600 or more code lines and 25 or more top-level callables, with two or more clusters of three or more callables that never call each other, or 15 or more exports |
| `hotspot-function` | P2 | shape | architecture | A function with five or more P1 to P3 findings of three or more rules: where a refactor pays most |
| `hub-module` | P2 | shape | architecture | A module that ten or more modules import and that imports `max` (15) or more itself |
| `module-cycle` | P2 | shape | architecture | Modules that import each other at runtime; `import type`, type-only uses and `import()` do not count |
| `package-cycle` | P2 | shape | architecture | Workspace packages that import each other at runtime, directly or through other packages; type-only and test imports aside |
| `tangle` | P2 | shape | architecture | A directory and its subdirectory that import each other at runtime, barrel re-exports aside |
| `unresolved-import` | P2 | shape | architecture | A relative, absolute or alias import that reaches no file |
| `unused-export` | P2 | local | architecture | An export no other module imports, types and re-exports included, in a module that is not an entry point |
| `unused-file` | P2 | local | architecture | A file no entry point, framework convention, script or test reaches |
| `barrel-bloat` | P3 | shape | architecture | An internal `index` file that re-exports ten or more modules, whose importers each use one or two of them |
| `prop-drilling` | P3 | shape | architecture | A value passed unchanged through four or more functions, over two or more files, before one reads it |
| `pure-forwarder` | P3 | shape | architecture | A module-level function that only returns a call of another with its own parameters, unchanged; entry-point exports, values and `obj.method(x)` aside |
| `scattered-env-read` | P3 | shape | architecture | The same `process.env.KEY` or `import.meta.env.KEY` read in three or more files of one package; examples aside |
| `single-implementation-interface` | P3 | shape | architecture | An interface or abstract class that one class implements and no entry point exports |
| `unnecessary-export-hop` | P3 | local | architecture | A non-index module re-exporting a value only its own package imports |

Imports resolve the way TypeScript does (tsconfig `paths` and `extends`, package `imports`, `.js` naming a `.ts` file) and workspace packages (`pnpm-workspace.yaml`, `workspaces`) resolve to their source through `exports`, `main` or `types`, all without `node_modules`. A relative import of a build output, such as a root shim's `require('./dist/x.js')`, resolves to its source too.

`unused-export` and `unused-file` start from the entry points: a manifest's `exports`, `main`, `module`, `types` and `bin`, and the source files its `files` lists; files `package.json` scripts run; `index.html` module scripts; file paths written in tool configs such as `vite.config.ts`; Vike `+` files, Next `app/` and `pages/` files, Rakkas routes, Nest's `src/main` and decorated classes, Telefunc `.telefunc.` files and test setup files; anything under `scripts/` or `bin/`; files holding only `declare global` or `declare module` augmentations; and the globs under `[roots] entries`. An entry point's exports are its interface and are never reported. Where something slopzero cannot read may import a file (a computed `import()` or `require()`, a `.vue`, `.svelte`, `.astro` or `.mdx` file, a framework slopzero does not model, a package with no entry point), `unused-file` stays silent; in a package with a `.vue`, `.svelte`, `.astro` or `.mdx` file, `unused-export` does too.

Generated files are parsed but not linted: `@generated`, `auto-generated`, `do not edit` and similar in the leading comment, `*.gen.ts` and `*.generated.ts(x)`, files `.gitattributes` marks `linguist-generated`, files an `.openapi-generator/FILES` manifest lists, and the build output under a tsconfig `outDir`.

## History rules

What the latest 200 commits without merges show about the files and declarations they changed. Outside git they find nothing.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `patch-pileup` | P2 | shape | architecture | A function where three or more commits each added a defensive guard that still survives (regardless of commit message) and cognitive complexity is 15 or more, or a scarred file repeatedly patched across commits |
| `state-accretion` | P2 | shape | architecture | A component, class or module whose state grew in three or more commits, lost at most one slot in the window, and now holds six or more (four or more for module state) |
| `branch-accretion` | P3 | shape | architecture | A function to which four or more commits each added a branch that is still there, now of cognitive complexity 15 or more; the guards `patch-pileup` counts and a function that is one `switch` aside |
| `function-churn-thrash` | P3 | shape | architecture | A function of eight or more statements changed in six or more commits within 30 days, a third or more of its body replaced in three of them, while its statement count stayed within 25% |
| `interface-churn` | P3 | shape | contracts | An exported interface or object type whose members changed in four or more commits and that now has five or more optional members, or half of them optional |
| `shotgun-surgery` | P3 | shape | architecture | Four or more files in two or more directories that change together in four or more commits of at most 12 files; a file and its own test, platform siblings and release commits aside |
| `temporal-coupling` | P3 | shape | architecture | Two files with no import between them that change in the same commits most of the time |

## Diff rules

These compare the base with the head, so they run with `--diff` only.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `deleted-invariant` | P1 | local | integrity | A production function that loses an `assert(…)`, `assertUsage(…)` or `invariant(…)` with no other check or `throw` in its place |
| `generated-marker-added` | P1 | local | integrity | A hand-written file that gains a generated-code marker (diff mode) |
| `softened-failure` | P1 | local | errors | A production function that drops a `throw` and adds a `console.warn`/`console.error` or an empty `return` instead |
| `strictness-regression` | P1 | local | integrity | A `tsconfig*.json` that turns off `strict`, `strictNullChecks`, `noImplicitAny`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`, `noImplicitReturns`, `noFallthroughCasesInSwitch`, `verbatimModuleSyntax` or `isolatedModules`, through `extends` too; it cannot be suppressed |
| `asymmetric-clone-edit` | P2 | shape | duplication | A change to one copy of duplicated code that leaves its other copies as they were |
| `bolted-on-parameter` | P2 | shape | contracts | A parameter added to a function that already had three or more |
| `complexity-regression` | P2 | shape | readability | A function whose cognitive complexity rose by 5 or more, to 10 or more (diff mode) |
| `default-changed` | P2 | shape | contracts | An exported function whose default parameter value changed from one literal to another |
| `deleted-assertion` | P2 | local | tests | A test that lost assertions (diff mode) |
| `deleted-test` | P2 | local | tests | A deleted test file or removed tests, unless the same titles appear in another test file |
| `optionality-regression` | P2 | shape | contracts | An exported parameter or type property that was optional at base and is required now |
| `stale-comment-reference` | P2 | local | comments | A comment naming in backticks a declaration the change removed |
| `suppression-added` | P2 | local | integrity | A `slopzero-ignore` directive the change adds (diff mode) |
| `surface-growth` | P2 | shape | contracts | An exported type that gains four or more members, or a file that gains eight or more exports, in one change (diff mode) |
| `sync-to-async` | P2 | shape | contracts | An exported function that was synchronous at base and is `async` now |
| `type-widening-regression` | P2 | shape | contracts | An exported parameter or return type that was concrete at base and is `any`, `unknown`, `object` or `Function` now |
| `misplaced-export` | P3 | shape | architecture | A new export its module does not use and exactly one other module imports |
| `moved-and-modified` | P3 | local | integrity | A function moved to another file and rewritten in the same change |
| `pr-oversized` | P3 | local | integrity | A change over 100 source files or 2,500 lines of production code (diff mode) |

## Type-aware rules

These read the types TypeScript infers, through tsrs, the TypeScript 7.1 checker built into the binary. Each snapshot is checked as committed, with the repository's `tsconfig.json` (a strict one when there is none) and the types of installed packages when `node_modules` is there. They run on production source files.

A type the checker cannot find (a package that is not installed, a missing `@types/node`) reads as `any`, so in a file that reads one, itself or through its imports, the rules `any` could mislead stay silent: `implied-eval`, `unnecessary-type-assertion`, `redundant-type-constituent`, `duplicate-type-constituent`, `object-to-string`, `unsorted-array-sort`, `inconsistent-return`, `reject-non-error`, `unsafe-type-assertion`, `unsafe-template-value`, `unnecessary-type-conversion`, `unsafe-any-leak`, `unsafe-argument`, `non-instance-assignment`, `unchecked-rejection-parameter` and `nullish-default-opportunity`. In a JavaScript file every parameter is `any`, so `unsafe-any-leak` and `unsafe-argument` skip it. `unnecessary-condition` leaves alone what TypeScript cannot judge: a property or reassigned variable a call may have changed, an index read, a global some runtimes lack, and `while (true)`; a rule that needs `strictNullChecks` stays silent in files without it.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `array-delete` | P1 | local | correctness | `delete items[i]` on an array, which leaves a hole |
| `floating-promise` | P1 | local | async | A promise that is neither awaited, returned, voided nor caught |
| `implied-eval` | P1 | local | correctness | A string of code passed to `setTimeout`, `setInterval` or `new Function` |
| `misused-promise` | P1 | local | async | A promise used as a condition, or an async function passed where a void callback is expected |
| `misused-spread` | P1 | local | correctness | A promise, `Map`, function, array or class instance spread into an object |
| `mixed-plus-operands` | P1 | local | correctness | `+` on an object, a symbol, or a number and a bigint; number and string is fine |
| `unawaited-return-in-try` | P1 | local | async | `return promise` without `await` inside `try`, so a rejection skips the `catch` |
| `unsafe-unary-minus` | P1 | local | correctness | `-x` on a value that is not a number or a bigint |
| `confusing-void-expression` | P4 | local | types | The result of a call that returns nothing used as a value; `() => log(x)` is fine |
| `exhaustive-union` | P2 | local | types | A `switch` on a union or enum that misses some of its members |
| `for-in-array` | P2 | local | correctness | `for..in` over an array |
| `inconsistent-return` | P2 | local | correctness | A function that returns a value on some paths and nothing on others, unless it declares its return type |
| `non-instance-assignment` | P2 | local | types | A plain object where a class instance is expected |
| `object-to-string` | P2 | local | correctness | An object without its own `toString()` turned into a string: `[object Object]` |
| `reject-non-error` | P2 | local | errors | A promise rejected with a value that is not an `Error` |
| `unbound-method` | P2 | local | correctness | A class method that uses `this`, taken off its object without binding it |
| `unsafe-any-leak` | P2 | local | types | An `any` assigned, called, read from or returned |
| `unsafe-argument` | P2 | local | types | An `any` passed to a typed parameter |
| `unsafe-enum-comparison` | P2 | local | types | An enum compared with a raw value or another enum |
| `unsafe-template-value` | P2 | local | correctness | An object, array or symbol in a template literal |
| `unsafe-type-assertion` | P2 | local | types | An `as T` that narrows to a type the checker cannot prove; it replaces `type-assertion` there |
| `unsorted-array-sort` | P2 | local | correctness | `.sort()` without a comparator on an array that is not of strings |
| `useless-default-assignment` | P2 | local | types | A default for a value the types say is never `undefined` |
| `async-without-await` | P3 | local | async | An `async` function with no `await` |
| `await-non-promise` | P3 | local | async | `await` on a value whose type is not Promise-like |
| `deprecated-use` | P3 | local | contracts | A use of something marked `@deprecated` |
| `generated-empty-object-type` | P3 | local | types | A type that resolves to `{}`, such as `Omit<{ a: number }, 'a'>` |
| `incompatible-accessors` | P3 | local | types | A getter whose type its setter does not accept |
| `mixed-enum` | P3 | local | types | An enum with both number and string members |
| `redundant-type-constituent` | P3 | local | types | A union or intersection member another member overrides: `string \| any`, `unknown & T` |
| `single-use-type-parameter` | P3 | local | types | A type parameter used once, such as `parse<T>(raw: string): T` |
| `throw-non-error` | P3 | local | errors | Throwing a string, a number or a plain object instead of an `Error` |
| `unchecked-rejection-parameter` | P3 | local | errors | A `.catch` callback parameter not typed `unknown` |
| `unnecessary-condition` | P3 | local | types | A condition, `?.`, `??` or `== null` the types prove is always the same |
| `unnecessary-type-conversion` | P3 | local | types | `String(str)`, `!!bool`, `+num`: a conversion to the type the value has |
| `unsafe-enum-assignment` | P3 | local | types | A raw value or another enum's member where an enum is expected |
| `duplicate-type-constituent` | P4 | local | types | A union or intersection that repeats a member |
| `filter-first` | P4 | local | readability | `.filter(..)[0]` instead of `.find(..)` |
| `index-membership` | P4 | local | readability | `indexOf(x) !== -1` instead of `.includes(x)` |
| `manual-starts-ends-with` | P4 | local | readability | A prefix or suffix check by index, `slice` or regex instead of `startsWith`/`endsWith` |
| `meaningless-void` | P4 | local | readability | `void` on a call that returns nothing, or on a value |
| `mutable-private-field` | P4 | local | types | A private field never reassigned after construction but not `readonly` |
| `nullish-default-opportunity` | P4 | local | readability | `a \|\| b` or `a ? a : b` for a default, which also replaces `0`, `''` and `false` |
| `optional-chain-opportunity` | P4 | local | readability | `a && a.b && a.b.c` instead of `a?.b?.c` |
| `reduce-initializer-cast` | P4 | local | types | `reduce(.., [] as T[])` instead of `reduce<T[]>(.., [])` |
| `redundant-boolean-comparison` | P4 | local | readability | A boolean compared with `true` or `false` |
| `return-this-type` | P4 | local | types | A method returning `this` typed as its class instead of `this` |
| `unnecessary-qualifier` | P4 | local | readability | A namespace or enum qualifier inside that namespace or enum |
| `unnecessary-template-expression` | P4 | local | readability | `${name}` alone in a template literal |
| `unnecessary-type-arguments` | P4 | local | types | A type argument equal to the parameter's default |
| `unnecessary-type-assertion` | P4 | local | types | An `as T` or `!` that does not change the expression's type |
