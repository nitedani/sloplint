# Rules

Run `slopzero --list-rules` to list all 509 rules or `slopzero --explain floating-promise` for one example and its fix.

P1 is the highest priority and P4 the lowest. A `local` fix stays inside a function. A `shape` fix changes a shared boundary, such as a function signature or a module’s exports.

`monkey-patch`, `unload-listener` and `weak-boundary-type` check libraries only, and `barrel-bloat` apps only. A package is a library when its manifest has `exports`, `main`, `module` or `bin` and is not `private`.

| Category | Rules | For example |
|---|---|---|
| correctness | 178 | `identical-branches`, `ignored-pure-return`, `unsafe-html-sink` |
| errors | 24 | `swallowed-error`, `dropped-error-cause`, `silent-guard` |
| async | 41 | `floating-promise`, `await-in-loop`, `stale-check-after-await` |
| lifecycle | 34 | `leaked-listener`, `rules-of-hooks`, `missing-jsx-key` |
| types | 39 | `any-type`, `double-cast`, `unnecessary-condition` |
| tests | 25 | `focused-test`, `tautological-assertion`, `deleted-assertion` |
| architecture | 45 | `module-cycle`, `unused-export`, `layer-inversion` |
| duplication | 16 | `duplicate-code`, `near-duplicate`, `asymmetric-clone-edit` |
| contracts | 36 | `flag-parameter`, `optionality-regression`, `speculative-option` |
| readability | 41 | `cognitive-complexity`, `nested-ternary`, `deep-nesting` |
| comments | 11 | `ai-prose-comment`, `ai-markdown-slop`, `stale-comment-reference` |
| integrity | 19 | `ai-artifact-leak`, `strictness-regression`, `suppression-added` |

## Structural rules

What one file's syntax, scopes and control flow show.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `array-callback-return` | P1 | local | correctness | A `.filter`, `.find`, `.some`, `.every`, `.reduce`, `.flatMap` or `.sort` callback with a block body where a path, or a bare `return`, gives no value; a callback with no `return` at all is `map-without-return` |
| `async-promise-executor` | P1 | local | async | `new Promise(async (resolve) => …)`: a throw inside the executor becomes an unhandled rejection and the promise never settles |
| `async-read-before-await` | P1 | local | async | A property of an object read into a local before an `await` that receives that same object, and only used after the `await` |
| `date-month-zero-indexed-bug` | P2 | local | correctness | Off-by-one 0-indexed `Date` month bug: `setMonth(12)`/`setUTCMonth(12)` overflowing to next year, formatting `getMonth()`/`getUTCMonth()` without `+ 1`, or comparing `getMonth() === 12` |
| `date-utc-two-digit-year` | P2 | local | correctness | `Date.UTC(year, ...)` with a non-constant or two-digit year silently maps years 0-99 into 1900-1999 |
| `defensive-optional-chain-after-assert` | P3 | local | readability | Optional chaining `x?.` on a binding already narrowed non-null by `assert(x)` in the same block |
| `edge-top-level-node-import` | P1 | local | architecture | A top-level static `node:*` builtin import in an edge/worker-targeted package crashes non-Node runtimes at module load |
| `fanout-shared-mutable-payload` | P1 | local | correctness | A loop delivering the same mutable binary buffer (`Uint8Array`/`ArrayBuffer`/`Buffer`/`DataView`) to multiple listeners without cloning per recipient |
| `hardcoded-posix-path-split` | P2 | local | correctness | Calling `.split('/')`, `.startsWith('/')`, `.endsWith('/')`, or `.lastIndexOf('/')` directly on a raw OS filesystem path without separator normalization |
| `html-nested-interactive-hydration` | P1 | local | correctness | Invalid HTML5 element nesting in JSX (`<button>`/`<a>` inside `<button>`/`<a>`, `<form>` inside `<form>`, block elements inside `<p>`, or `<tr>` directly inside `<table>` without `<tbody>`/`<thead>`/`<tfoot>`), which browsers repair before React hydrates |
| `http-header-case-or-media-type` | P2 | local | correctness | Case-sensitive or parameter-blind HTTP header / `Content-Type` handling (spreading unknown headers over a hardcoded header key, exact `=== 'application/json'` check, or uppercase `req.headers['Content-Type']`) |
| `node-engine-unsupported-api` | P1 | local | correctness | A runtime API newer than the package's declared `engines.node` minimum version crashes on supported Node releases |
| `object-assign-proto-hijack` | P1 | local | correctness | `Object.assign(target, src)` or `Object.defineProperties(target, src)` copying directly from `JSON.parse(...)` or an HTTP request body into a normal object without filtering `__proto__`/`constructor`/`prototype` or validating the schema |
| `promise-all-partial-resource-leak` | P1 | local | correctness | `Promise.all(...)` allocating resources (files, connections, locks, temp dirs, browsers, servers) whose handles are only closed after `Promise.all` resolves: if any promise rejects, already-resolved resources leak |
| `regexp-unescaped-dynamic-input` | P1 | local | correctness | `new RegExp(...)` interpolating a dynamic string (URL, path, prefix, host, name, key, word, delimiter) into a template or concatenation without escaping regex metacharacters |
| `repeated-branch-subexpression` | P4 | local | readability | The same non-trivial call expression repeated verbatim across every branch of an `if`/`else` |
| `set-cookie-header-overwrite` | P1 | local | correctness | Calling `headers.set('set-cookie', ...)` overwrites all previously set `Set-Cookie` headers instead of appending |
| `shallow-clone-nested-mutable` | P2 | local | correctness | A shallow clone (`{ ...orig }` or `Object.assign({}, orig)`) followed by mutating a nested property or collection in place, corrupting the original |
| `spread-concat-then-iterate` | P3 | local | readability | `[...a, ...b].filter/some/find/every/forEach(...)` allocates a throwaway concatenated array copy just to iterate |
| `stale-async-state-overwrite` | P1 | local | correctness | Reading shared/outer/`this` state before an `await` and writing back a value derived from that pre-await snapshot after `await` without re-reading or synchronizing, losing concurrent updates |
| `unbounded-stream-buffer` | P1 | local | correctness | A stream reader loop or `'data'` handler accumulating chunks into memory without enforcing a byte or length cap |
| `unquoted-json-template-interpolation` | P1 | local | correctness | Hand-assembled JSON object or array template literal interpolating an unescaped value inside double quotes (`"${expr}"`), which breaks JSON or allows injection when the value contains quotes, backslashes, or control characters |
| `url-credential-leak-in-log` | P1 | local | correctness | A connection URL or DSN interpolated directly into an Error message or log call without redacting credentials |
| `windows-drive-or-sep-slice` | P2 | local | correctness | Cross-platform path slicing bug that breaks on Windows drive letters or backslash separators: manually stripping `file://` with `.replace`/`.slice`, using `new URL(..., import.meta.url).pathname` as a filesystem path, or `.split('/')` on an unnormalized OS path |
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
| `stale-snapshot-before-mutation` | P1 | local | correctness | A container (`Headers`, `Map`, `Set`, array, or object) is copied into a fresh local snapshot before mutating the original container and returning the stale snapshot |
| `stub-implementation` | P1 | local | correctness | A production function that only throws `not implemented`, or whose empty body or bare `return` carries a `TODO`, `stub` or `placeholder` comment |
| `tautological-assertion` | P1 | local | tests | An assertion that cannot fail: `expect(x).toBe(x)`, `assert.equal(a, a)`, a literal against an equal literal (or an unequal one under `.not`), `expect(true).toBeTruthy()` |
| `test-mode-branch` | P1 | local | integrity | Production code reading `NODE_ENV === 'test'`, `VITEST`, `JEST_WORKER_ID`, `PLAYWRIGHT`, `CYPRESS` or `IS_TEST` |
| `unawaited-async-assertion` | P1 | local | tests | `expect(…).resolves`, `expect(…).rejects` or `assert.rejects(…)` as a bare statement in a test: it never fails the test |
| `uncleared-interval` | P1 | local | lifecycle | `setInterval(..)` whose handle is thrown away, directly or by a wrapper that hands it back (`unrefTimer(setInterval(…))`) |
| `unreachable-code` | P1 | local | correctness | Statements after a `return`, `throw`, `break` or `continue` that always leaves the block; hoisted functions, types and a closing `break` aside |
| `unsafe-html-sink` | P1 | local | correctness | `el.innerHTML`, `document.write`, `insertAdjacentHTML` or `dangerouslySetInnerHTML` given markup from a parameter, a prop, `location` or a response body that no `sanitize*` or `escape*` function passed; tests aside |
| `unsafe-negation` | P1 | local | correctness | `!key in object`, `!value instanceof Class`: the `!` negates the left operand only |
| `any-type` | P2 | local | types | `any` outside tests, except a `catch` parameter, `T extends (...args: any[]) => any` or `Record<string, any>`, and overload implementations |
| `assert-never-throws` | P2 | shape | contracts | An `assert*` function (or an `ensure*` declared `asserts x`) that never throws; `*Warning`, `*Info` and `*Log` aside |
| `boolean-state-soup` | P2 | local | types | Three or more boolean states that always change together, one at a time true: one state spread over several flags |
| `catastrophic-regex` | P2 | local | correctness | `(a+)+$`, `(\w+\s?)*$`, `(\w\|\d)+!`, `(a\|aa)+b` in a regex literal or `new RegExp('…')`: an input on which a failing match takes over a million steps, exponential in its length; or polynomial, when the regex runs on text from a request, a URL, a file or a response (followed through calls), or of degree 3 or more on a parameter's text |
| `cognitive-complexity` | P2 | shape | readability | Cognitive complexity (branches, loops and handlers, weighted by nesting) over `max` (20), each function, arrow and callback scored alone |
| `compat-shim` | P2 | shape | architecture | `legacy`/`compat`/`shim` names, files and comments; `export const old = current`; `@deprecated` before 1.0; one function taking two argument orders |
| `derived-state-effect` | P2 | local | lifecycle | A `useEffect` that only computes a value and stores it with a state setter |
| `double-cast` | P2 | local | types | `as any`, `<any>x`, `as unknown as T`, outside tests |
| `dual-package-instanceof` | P2 | local | correctness | `expr instanceof ImportedClass` on a class imported from a third-party package with no brand or structural fallback, which returns `false` across duplicate copies or dual ESM/CJS builds |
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
| `socket-once-listener-leak` | P2 | local | correctness | Attaching `socket.once` for `'close'`, `'error'`, `'end'`, or `'finish'` on a keep-alive socket inside a handler or Promise without removing it via `off`, `removeListener`, or `removeAllListeners` on completion |
| `speculative-option` | P2 | shape | contracts | An option of a function that no call passes: a choice nobody makes |
| `ssr-nondeterministic-render` | P2 | local | correctness | `Math.random()`, `crypto.randomUUID()`, `Date.now()`, or zero-argument `new Date()` formatting called during React component render and flowing into JSX output or `useState`, causing SSR hydration mismatches |
| `stuck-inflight-flag` | P2 | local | async | `busy = true; await …; busy = false` with the reset outside `finally` |
| `switch-fallthrough` | P2 | local | correctness | A `case` with statements that can run on into the next case, with no `// falls through` comment |
| `sync-named-async` | P2 | shape | contracts | A `*Sync` function that is `async` or returns a `Promise` |
| `template-curly-in-string` | P2 | local | correctness | `'Hello ${name}'` in quotes where `name` is a variable in scope; `${ENV_VAR}` and tests aside |
| `test-order-state-leak` | P2 | local | tests | A test mutating shared state (`process.env`, `globalThis`, builtin methods, imported singletons, or outer `let` bindings) without restoring it in `finally`/`afterEach`, or a `set*`/`install*`/`register*` helper setting a one-way sticky boolean latch with no reset path |
| `then-truthiness` | P2 | local | correctness | `if (x.then)`, `x && x.then`, `!!x?.then` on a value typed `any`, `unknown` or generic, instead of `typeof x.then === 'function'` |
| `try-named-throws` | P2 | shape | contracts | A `try*` function that throws itself |
| `ts-ignore` | P2 | local | types | `@ts-ignore`, `@ts-nocheck`, a bare `@ts-expect-error`, at the start of a comment only |
| `unbounded-concurrency` | P2 | shape | async | `Promise.all(urls.map(async (u) => fetch(u)))` and other I/O per item (`readFile`, `exec`, `query`…) with no limiter; array literals, chunks and tests aside |
| `unchecked-cast-helper` | P2 | local | types | `(x: unknown) => x as T`: a helper that casts an untyped parameter without a check |
| `unload-listener` | P2 | local | lifecycle | A `pagehide`, `beforeunload` or `unload` listener |
| `unreasoned-disable` | P2 | local | integrity | `eslint-disable*`, `oxlint-disable*` without `-- reason`; `biome-ignore` without `: reason` |
| `unstable-store-args` | P2 | local | lifecycle | Inline or ternary-picked functions passed to `useSyncExternalStore` |
| `unvalidated-parse` | P2 | local | types | `JSON.parse(text) as T`, `(await res.json()) as T`: parsed input given a type nothing checked |
| `url-dot-segment-route-collapse` | P2 | local | correctness | Interpolating an unencoded dynamic path segment directly after `/` into navigation, `new URL(...)`, or `fetch(...)` without `encodeURIComponent(...)` or `..`/`.` validation, letting WHATWG URL normalization collapse the route |
| `url-extension-check-with-query` | P2 | local | correctness | Checking a file extension (`.endsWith('.js')` or `extname(...)`) directly on an unstripped URL or request path (`req.url`, `originalUrl`, `href`) without stripping query strings or hashes first |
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
| `mismatched-timer-cleanup` | P1 | local | correctness | A timer created with `setTimeout` cleared with `clearInterval` (or `setInterval` cleared with `clearTimeout`) |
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
| `redundant-array-pass` | P4 | local | readability | An unnecessary intermediate array when `.some(f)` or `.flatMap(f)` preserves callback effects and evaluation order |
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
| `transaction-id-lost` | P1 | shape | correctness | A transaction-scoped session method forwards a caller parameter into a prepared query or driver command without falling back to `this.<txField>`, so callers omitting it or passing `undefined` silently auto-commit outside the transaction |
| `unit-mismatch` | P1 | local | correctness | An argument named in one unit passed where the parameter, or `setTimeout`/`setInterval`, takes another: `delaySeconds` for milliseconds, `sizeKb` for `maxBytes` |
| `wire-identity-truncation-collision` | P1 | shape | correctness | An integer identifier admitted without an upper bound `< 2^w` before an 8-bit or 16-bit binary wire encoder, allowing distinct accepted IDs `(x, x + 2^w)` to collide to identical wire bytes |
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
| `under-tested-threshold-constant` | P3 | shape | correctness | A numeric threshold constant or default parameter in a pure exported function that can move across a wider integer interval while every direct literal test assertion still passes |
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
| `divergent-index-policy` | P3 | shape | duplication | Three or more source files in the same package implementing overlapping local decimal-key or canonical array-index recognizers with divergent policies |
| `duplicate-constructor-projection` | P3 | shape | duplication | Three or more source files in the same package constructing the same resolved class with the same ordered object-literal key projection while each caller keeps its own argument expressions |
| `duplicate-listener-dispatch` | P3 | shape | duplication | Three or more structurally compatible synchronous listener-dispatch loops that can share a `visit`/`deliver` helper without altering completion timing, abort semantics, or byte-view ownership |
| `duplicate-literal-catalog` | P3 | shape | duplication | A string-literal union type alias that repeats the exact set of literals already listed in an immutable runtime catalog array in the same package |
| `duplicate-regexp-language` | P3 | shape | duplication | Three or more source files in the same package defining private constant extension-matcher regexes that recognize the exact same DFA language and are used only for boolean `.test(...)` |
| `duplicate-union` | P3 | shape | duplication | A string-literal union of three or more members declared again with the same members in another file; a re-export and generated files aside |
| `phantom-option-member` | P3 | shape | contracts | A member of a destructured options parameter, or a `p.m ?? e` read, that no call passes; or an optional member of a type that code reads and nothing sets |
| `redundant-sort-pass` | P3 | shape | correctness | Three or more consecutive pure boolean `.sort()` passes on the same array that can collapse into one linear O(n) stable bin-scatter pass while keeping any leading non-transitive comparator intact |
| `repeated-dispatch` | P3 | shape | architecture | A string-literal union of three or more members that four or more functions in three or more files each test member by member: every new member must be added in each; `max` sets the number of functions |
| `repeated-immutable-map-rebuild` | P3 | shape | correctness | An immutable record-deletion helper invoked repeatedly inside `.reduce()` or a loop, copying object maps on every iteration instead of batching deletions in one reference-identity-preserving pass |
| `repeated-response-encoding` | P3 | shape | duplication | Repeated conditional HTTP response-body encoding or UTF-8 BOM-stripping text decode across adapters, separating BOM preservation proofs from dual-oracle verified consolidation |
| `scattered-import-emission` | P3 | shape | duplication | Three or more source files in the same package scattering JavaScript module-specifier import-emission fragments, separating Oxc round-trip corruption from verified consolidation |
| `unpaired-registry-contract` | P3 | shape | contracts | Paired handler registries of three or more modules whose tag or prefix property widens to `string` without a compile-time `satisfies` tuple contract |
| `duplicate-retry-protocol` | P3 | shape | duplication | Two or more bounded async write-retry loops in the same package duplicating the same transactional commit-push-rollback protocol and `committed`/`pushed` contract |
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
| `eager-heavy-dependency-cut` | P3 | shape | architecture | A production entry statically imports a heavy package (>= 150 KB of JS/TS source) whose bindings are only used inside deferred functions, reporting the exact minimum cut of static imports needed to detach it |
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

## Flow rules

What an abstract interpreter proves over each function's lowered body, on every path, and through the summaries of the functions it calls: values and where they were allocated, text from outside reaching a sink, handles and promises, render and effect timing, and regex automata. A finding names the path that proves it. A call nothing knows can only silence a finding, never cause one.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `ambient-state-across-await` | P1 | local | async | A request's value stored in module state and restored only after an `await`, a timer or a callback: another request running in between reads it |
| `broken-regex` | P1 | local | correctness | A regex that cannot work as written: an empty class `[]`, a backreference to a group that cannot have matched, a surrogate pair split without the `u` flag, or `new RegExp('\d')` whose escape the string ate |
| `broken-sort-comparator` | P1 | local | correctness | `xs.sort((a, b) => a > b)` or a comparator that never returns a negative number or ignores a parameter: the order depends on the engine |
| `direct-state-or-prop-mutation` | P1 | local | lifecycle | `state.items.push(x); setState(state)` or a prop changed in place: React compares by identity and skips the update |
| `eval-or-script-url` | P1 | local | correctness | `eval`, `new Function` or a script string reached by a value that is not a constant, or a literal `javascript:` URL in `href` or `src` |
| `invalid-dom-event-usage` | P1 | local | lifecycle | `removeEventListener(type, () => …)` with a new function, or `event.currentTarget` read after an `await`: nothing is removed, or the target is `null` |
| `invalid-loop-direction` | P1 | local | correctness | `for (let i = 0; i < n; i--)`: the step moves the counter away from the only bound, so the loop never ends or never runs |
| `loop-mutation-index-skip` | P1 | local | correctness | `for (let i = 0; i < xs.length; i++) if (bad(xs[i])) xs.splice(i, 1)`: removing an element shifts the next one into `i`, and the loop skips it |
| `non-global-regex-in-all-method` | P1 | local | correctness | `s.matchAll(/x/)` or `s.replaceAll(/x/, y)` with a regex without the `g` flag: it throws a `TypeError` |
| `null-deref-on-feasible-path` | P1 | local | correctness | `if (x == null) log(…)` that neither returns nor assigns, then `x.y`: the function's own test shows the value can be absent where it is dereferenced |
| `path-traversal-fs-sink` | P1 | local | correctness | A file-system call given a path built from a request or a URL with no `basename` or containment check: `../` reads outside the directory |
| `reentrant-acquire` | P1 | local | async | A call that takes a non-reentrant lock while this function already holds it: the second acquire waits for itself |
| `render-phase-impurity-or-ref-access` | P1 | local | lifecycle | A component body that writes outer state, reads `ref.current` or does I/O while rendering: renders can run twice or be thrown away |
| `request-forgery` | P1 | local | correctness | A server-side `fetch` whose host comes from a request or a URL parameter: the caller picks which server this one calls |
| `shared-constant-mutation` | P1 | local | correctness | `DEFAULTS.list.push(x)` or `CONFIG.mode = m` inside a function, on an object a module-level literal allocated: every later call sees the change |
| `unassigned-variable-read` | P1 | local | correctness | `let total; for (…) total += x`: a variable read on a path where nothing has assigned it, so it is `undefined` |
| `unconditional-recursion` | P1 | local | correctness | A function that calls itself, or a getter that reads its own property, on every path from its start: it overflows the stack |
| `unescaped-template-context` | P1 | local | correctness | `<script>${JSON.stringify(data)}</script>`, an attribute or a URL attribute of built HTML with a value its context does not escape: a `</script>` in the value ends the script |
| `unmodified-loop-condition` | P1 | local | correctness | `while (node)` whose body never writes `node` or anything a call in it could change, and has no exit: the loop never ends |
| `unsettled-promise` | P1 | local | async | `new Promise((resolve, reject) => …)` with a path that calls neither, or a stored resolver that a throw skips while the promise is awaited elsewhere: the waiter hangs |
| `unstable-dep-effect-loop` | P1 | local | lifecycle | An effect that depends on an object or function created during render and sets state on every run: each render makes a new dependency, so it loops |
| `use-after-close` | P1 | local | lifecycle | A second `response.json()` without `clone()`, a header set after `res.end()`, or a read after `close()`: a use of a handle every path has already released |
| `weak-crypto` | P1 | local | correctness | An ECB cipher, a constant IV, `algorithms: ['none']`, a JWT decoded and used without verify, or `Math.random()` used for a key, an IV, a salt or a session token |
| `aliased-input-mutation` | P2 | shape | contracts | An exported function that deletes, assigns or reorders a field of an argument (`delete options.x`, `Object.assign(opts, …)`), or stores it and changes it later: the caller's object changes under it |
| `delayed-rejection` | P2 | local | async | `const p = load(); await other(); await p`: if `p` rejects while the function waits on `other`, the rejection is unhandled |
| `dropped-callback-promise` | P2 | local | async | An `async` function passed where the callee calls it and drops the result: its rejection is never handled |
| `dropped-disposer` | P2 | local | lifecycle | `subscribe(listener)`, `store.watch(f)` or `on(event, f)` as a statement whose returned unsubscribe function is thrown away |
| `error-enumeration-loss` | P2 | local | errors | `JSON.stringify(err)`, `{ ...err }` or `Object.assign({}, err)` on an `Error`: `message`, `stack` and `cause` are not enumerable and are lost |
| `falsy-cache-lookup` | P2 | local | correctness | Testing `const v = map.get(k); if (!v)` before `map.set(k, ...)` silently misses cached falsy values (`false`, `0`, `''`, `null`) |
| `falsy-caught-value` | P2 | local | errors | `catch (e) { … }` then `if (e)`, or `.catch((e) => e && …)`: a thrown `null`, `0` or `''` takes the branch meant for "nothing was thrown" |
| `incomplete-url-host-check` | P2 | local | correctness | `url.includes('example.com')`, `startsWith('https://example.com')` without the trailing `/`, or `endsWith('example.com')` without the leading `.`, guarding a redirect or a fetch |
| `lossy-json-stringify` | P2 | local | correctness | `JSON.stringify(value)` without a replacer on a value holding a `Map`, `Set` or `bigint`: maps and sets become `{}` and a `bigint` throws |
| `nullable-guard-gap-on-any` | P2 | local | correctness | `typeof data === 'object'` or `if (data)` used as a guard on an `any` value from `JSON.parse` or a request, then `data.x`: `typeof null` is `'object'` |
| `numeric-contract-violation` | P2 | local | correctness | A value that can be `NaN`, `0`, negative or fractional on some path reaching an argument that requires otherwise: `process.kill(pid)` with `pid = Number('')`, `setTimeout(f, NaN)`, `new Array(-1)` |
| `partial-function-on-external-text` | P2 | local | errors | `decodeURIComponent(param)`, `new URL(value)` or `atob(header)` on text from a request, a URL or a file, with no handler between the throw and an exported entry point: one `%` crashes it |
| `prototype-chain-lookup` | P2 | local | correctness | `table[key]`, `key in table` or `table.hasOwnProperty(k)` on a plain object used as a dictionary, with a key from input: `constructor` and `__proto__` read as present |
| `resource-leak-on-error-path` | P2 | local | lifecycle | A handle the function releases on its normal path but not when a call between the acquire and the release throws |
| `single-iteration-loop` | P2 | local | correctness | A loop whose body returns, throws or breaks on every path, so it never reaches its second iteration |
| `stale-state-in-deferred-callback` | P2 | local | lifecycle | An effect's timer, listener or `.then` callback that sets a state cell from its value while the effect's dependencies omit the cell: it reads the value of the render that created it |
| `stateful-regex-lastindex` | P2 | local | correctness | A `g` or `y` regex kept in a module or a field and used with `test` or `exec` without resetting `lastIndex`: each call starts where the last one stopped |
| `timing-unsafe-secret-compare` | P2 | local | correctness | `token === expected` on a secret: the comparison returns at the first differing byte, so its timing leaks the secret |
| `unchecked-fetch-status` | P2 | local | errors | `await (await fetch(url)).json()` with no read of `ok` or `status`: an error page is parsed as data |
| `unchecked-index-deref` | P2 | local | correctness | `items[0].name`, `map.get(k).value` or `match(s)[1].trim()` with no length, `has` or `undefined` check on the path: the read can be `undefined` where it is dereferenced |
| `unhandled-node-callback-error` | P2 | local | errors | A callback that the API calls with an error first, `(err, value) => …`, that never reads `err` |
| `unsafe-dynamic-regexp` | P2 | local | correctness | `new RegExp(input)` with text from a request, a URL or a file that no escaper passed: the text runs as a pattern |
| `unvalidated-postmessage-origin` | P2 | local | correctness | A `message` listener that reads `event.data` with no check of `event.origin`, or `postMessage(data, '*')` to `parent`, `top` or `opener` |
| `url-authority-injection` | P2 | local | correctness | `origin + path` or `` `${base}${path}` `` where `path` is not proved to start with `/`: a value like `@evil.example` changes the host |
| `dead-overwrite-before-read` | P3 | local | correctness | `let x = compute(); x = other()`: a value assigned and overwritten on every path before anything reads it |
| `explicit-undefined-override` | P3 | local | correctness | `{ ...stored, ...patch }` where `patch` writes a field as `undefined` on some path: the stored value is erased, not kept |
| `glob-pattern-injection` | P3 | local | correctness | A glob or pattern-matching call given a path from input: `*` and `**` in the path match files the caller did not name |
| `lossy-split-index` | P3 | local | correctness | `url.split('#')[1]`, `path.split('.').pop()` or `.at(-1)` on text whose grammar allows the separator zero times or more than once: `'#a#b'` gives `'a'`, not `'a#b'` |
| `meaningful-falsy-conflation` | P3 | local | correctness | `if (!value)` on a value the code sets to two different falsy constants on purpose (`null` for absent, `''` or `0` for empty), so both take one branch |
| `prefix-containment-without-boundary` | P3 | local | correctness | `file.startsWith(dir)` as a containment check where `dir` has no trailing separator: `/data-other` passes a check for `/data` |
| `stream-pipe-unhandled-error` | P3 | local | errors | `readable.pipe(writable)` with no `'error'` listener on the source: an error is unhandled and the destination stays open |
| `sync-io-in-async-handler` | P3 | local | async | `readFileSync`, `execSync` or another blocking call inside an `async` function that also awaits: it stalls every request while it runs |
| `unbounded-retention-chain` | P3 | local | lifecycle | `node.prev = last; last = node` on module state with nothing ever cutting the link: every call keeps every earlier object alive |

## Pack rules

One walk per pack over a file's syntax, a rule per node kind; `type-only-import-export-leak`, `self-import`, `missing-or-invalid-named-import`, `undeclared-package-dependency` and `mutable-esm-export` read the linked modules. Rules that restate a TypeScript compiler error (`immutable-binding-reassignment`, `undeclared-variable`, `invalid-super-usage`, `invalid-constructor-or-setter-return`, `invalid-builtin-call-or-new`, `unbound-this-in-function`, `missing-or-invalid-named-import`, `invalid-promise-combinator-args`) check only files the checker does not: JavaScript without `checkJs`, and files under `@ts-nocheck`.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `accidental-thenable-property` | P1 | shape | async | An object or class with a `then` method that is not a promise: `await` and `resolve` call it |
| `array-callback-extra-args` | P1 | local | correctness | `xs.map(parseInt)` or `xs.forEach(fn)` where `fn` takes a second parameter that means something else: the index is passed as it |
| `array-fill-shared-reference` | P1 | local | correctness | `new Array(n).fill([])` or `.fill({})`: every element is the same object |
| `assignment-in-condition` | P1 | local | correctness | `if (x = y)` with no extra parentheses: an assignment where a comparison was meant |
| `bad-bitwise-or-xor-power` | P1 | local | correctness | `2 ^ 8` meant as a power, `a \| b` on booleans, a shift count outside 0 to 31, or a mask that can never match |
| `broken-comparison-chain-or-range` | P1 | local | correctness | `a < b < c`, or a range test that can never hold (`x > 5 && x < 3`) |
| `broken-date-or-buffer-api` | P1 | local | correctness | `new Date(2024, 12, 1)` (months count from 0), `new Date(2024)` (milliseconds, not a year) or `new Buffer(n)` |
| `collection-misuse` | P1 | local | correctness | `map[key]` or `map.key` on a `Map`, `set.has(obj)` with a freshly created object, or `Object.keys(map)`: a lookup that never finds what was stored |
| `concurrent-snapshot-without-local-context` | P1 | local | tests | `toMatchSnapshot` in a `test.concurrent` with the global `expect`: concurrent tests write each other's snapshots |
| `conditional-expect-in-test` | P1 | local | tests | An `expect` inside an `if`, a `catch` or a callback that may not run: the test passes without checking it |
| `debugger-statement` | P1 | local | integrity | A `debugger` statement or `page.pause()` left in committed code: it stops execution when a debugger is attached |
| `duplicate-enum-value` | P1 | local | types | Two members of one enum with the same value: a value maps back to one name only |
| `duplicate-jsx-prop` | P1 | local | correctness | Two props with one name on an element, or a prop followed by a spread that overrides it |
| `duplicate-object-or-class-member` | P1 | local | correctness | Two members of one object literal or class with the same key: the later one silently replaces the first |
| `hardcoded-secret` | P1 | local | integrity | A provider token in an exact known format (`ghp_…`, `AKIA…`, `sk_live_…`) or a PEM private key in source |
| `immutable-binding-reassignment` | P1 | local | correctness | An assignment to a `const`, an import or a class name, in a file the TypeScript checker does not check: it throws at runtime |
| `invalid-builtin-call-or-new` | P1 | local | correctness | `Math()`, `JSON()`, `new Symbol()` or `new BigInt()`, in a file the checker does not check: it throws a `TypeError` |
| `invalid-constructor-or-setter-return` | P1 | local | correctness | `return value` in a setter or a constructor, in a file the checker does not check: the value is ignored or replaces the instance |
| `invalid-describe-callback` | P1 | local | tests | An `async` `describe` callback or one that returns a value: its tests are collected after the suite closes |
| `invalid-expect-call` | P1 | local | tests | `expect(x)` with no matcher, `expect()` with no value, or a matcher that is not called (`.toBeTruthy`) |
| `invalid-fetch-options` | P1 | local | correctness | `fetch(url, { method: 'GET', body })`, a `body` that is an object, or `headers` that are not strings: the request throws or sends `[object Object]` |
| `invalid-nan-or-neg-zero-check` | P1 | local | correctness | `x === NaN`, `case NaN`, `xs.indexOf(NaN)` or `x === -0`: comparisons that never tell `NaN` or `-0` apart |
| `invalid-promise-combinator-args` | P1 | local | async | `Promise.all(a, b)` or `Promise.race(p)` with arguments that are not one iterable of promises, in a file the checker does not check |
| `invalid-super-usage` | P1 | local | correctness | `this` before `super()` in a derived constructor, `super()` missing or called twice, or `super` outside a method, in a file the checker does not check |
| `leaked-jsx-render-value` | P1 | local | correctness | `{count && <List />}` with a number or string on the left: `0` or `''` is rendered |
| `misrefactored-assign-op` | P1 | local | correctness | `a += a + b` or `a -= a - b`: the target repeated inside a compound assignment |
| `missing-getter-return` | P1 | local | correctness | A getter with a path that ends without `return`: the property reads as `undefined` there |
| `missing-or-invalid-named-import` | P1 | shape | architecture | An import of a name the target module does not export, in a file the checker does not check: the binding is `undefined` |
| `non-null-asserted-chain-or-coalesce` | P1 | local | types | `a?.b!` or `(x ?? y)!`: a `!` that asserts away the `undefined` the chain or the default was written to handle |
| `numeric-precision-loss` | P1 | local | correctness | An integer literal above `2 ** 53` or a decimal literal with more digits than a double keeps: the value in the program differs from the one written |
| `promise-executor-return` | P1 | local | async | `new Promise((resolve) => value)` returning a value from the executor: the value is ignored |
| `promise-finally-return-value` | P1 | local | async | `.finally(() => value)`: the callback's return value is ignored, and the promise keeps the earlier result |
| `react-broken-or-deprecated-api` | P1 | local | lifecycle | `ReactDOM.render`, `findDOMNode`, string refs, `componentWillMount` or a `setState` call during render |
| `self-assignment` | P1 | local | correctness | `x = x` or `obj.a = obj.a`: an assignment that changes nothing, usually a typo for another name |
| `self-import` | P1 | shape | architecture | A module importing itself |
| `shadowed-restricted-name` | P1 | local | correctness | A variable, parameter or function named `undefined`, `NaN`, `Infinity`, `eval` or `arguments` |
| `standalone-expect-outside-test` | P1 | local | tests | An `expect` outside any `it` or `test`, or in a `describe` body: it runs at collection time, not as a test |
| `string-case-or-char-mismatch` | P1 | local | correctness | `s.toLowerCase() === 'Foo'` or `s.charAt(0) === 'ab'`: a comparison that can never be true |
| `temporal-dead-zone-read` | P1 | local | correctness | A `let`, `const` or `class` read before its declaration runs, or a `case` declaration read from another case: a `ReferenceError` |
| `trojan-bidi-or-invisible-char` | P1 | local | integrity | A bidirectional control or an invisible character in source: the code a reviewer sees is not the code that runs |
| `unbound-this-in-function` | P1 | local | correctness | `this` inside a plain function that is not a method, in a file the checker does not check: `undefined` in strict code |
| `undeclared-package-dependency` | P1 | shape | architecture | An import of a package the importing package's `package.json` does not list: it works only while another package installs it |
| `undeclared-variable` | P1 | local | correctness | A read of a name no scope declares and no global provides, in a file the checker does not check: a `ReferenceError` at runtime |
| `unexpected-multiline-call` | P1 | local | correctness | A line starting with `(` or `` ` `` right after an expression with no semicolon: it calls the previous line's value |
| `unsafe-declaration-merging` | P1 | shape | types | An interface and a class with the same name: the interface's members are assumed on instances the class never initializes |
| `unsafe-iframe-sandbox` | P1 | local | correctness | `<iframe sandbox="allow-scripts allow-same-origin">`: together they let the framed page remove its own sandbox |
| `unsafe-optional-chaining` | P1 | local | correctness | `a?.b + 1`, `const { x } = a?.b` or `new a?.B()`: the chain yields `undefined` where a value is required |
| `unstable-nested-component` | P1 | local | lifecycle | A component defined inside another component's body: each render creates a new type, so React remounts it and loses its state |
| `valued-branch-pruning` | P1 | local | correctness | Deleting a key from a ternary search tree prunes a branch that still holds another key |
| `var-closure-in-loop` | P1 | local | correctness | A closure created in a loop that captures a `var` the loop changes: every closure sees the last value |
| `void-dom-element-with-children` | P1 | local | correctness | `<img>`, `<input>` or `<br>` with children or `dangerouslySetInnerHTML`: React throws |
| `accumulating-spread-in-loop` | P2 | local | readability | `acc = { ...acc, [k]: v }` or `acc = [...acc, x]` in a loop or `reduce`: each step copies everything so far, quadratic time |
| `array-index-as-jsx-key` | P2 | local | lifecycle | `key={index}` on a list that is reordered, filtered or prepended: React keeps the wrong item's state |
| `await-inside-promise-combinator` | P2 | local | async | `Promise.all([await a(), await b()])`: the awaits run one after the other before `all` sees them |
| `boxed-primitive-wrapper` | P2 | local | correctness | `new String(s)`, `new Number(n)` or `new Boolean(b)`: an object that is always truthy and never `===` the primitive |
| `broken-accessibility-markup` | P2 | local | correctness | An `aria-*` attribute that does not exist, a `role` that is not a role, or a role without its required properties |
| `coercing-global-isnan-isfinite` | P2 | local | correctness | `isNaN(value)` or `isFinite(value)` on a value that is not a number: it coerces first, so `isNaN('')` is `false` |
| `const-enum-hazard` | P2 | shape | types | An exported `const enum`: under `isolatedModules` and other compilers its members are not inlined and the import fails at runtime |
| `controlled-input-without-handler` | P2 | local | correctness | `<input value={v} />` or `checked={c}` without `onChange` or `readOnly`: the field cannot be edited |
| `deprecated-js-construct` | P2 | local | correctness | `__proto__`, `arguments.callee`, octal literals or other forms strict mode rejects, in a script |
| `duplicate-test-title-or-hook` | P2 | local | tests | Two tests with one title in a suite, or the same hook twice: reports cannot tell them apart |
| `empty-destructuring-pattern` | P2 | local | correctness | `const {} = value` or `function f({ a: {} })`: a pattern that binds nothing, usually a default `{ a = {} }` written as a nested pattern |
| `export-or-hoisting-bug-in-test` | P2 | local | tests | An `export` from a test file, or a variable read inside a hoisted `vi.mock` factory before its declaration |
| `generator-without-yield` | P2 | local | correctness | A `function*` with no `yield`: it returns an iterator that is done at once |
| `library-process-exit` | P2 | shape | lifecycle | `process.exit()` in a library: it kills the program that imported it |
| `mutable-esm-export` | P2 | shape | architecture | An exported `let` that the module reassigns after load while an importer copied it at load: the copy keeps the old value |
| `sparse-array-hole` | P2 | local | correctness | `[a, , b]` or `Array(n).map(f)`: holes that `map`, `forEach` and `filter` skip |
| `test-return-and-done-antipattern` | P2 | local | tests | A test that takes `done` and also returns a promise: the runner fails it or waits on one of them only |
| `type-only-import-export-leak` | P2 | shape | architecture | An import or export of types only, written as a value import, where the value import loads a module inside a cycle or a module with load-time effects |
| `unstable-memo-or-context-prop` | P2 | shape | lifecycle | An object, array or function created during render passed to a memoized component or a context provider: every render invalidates it |
| `unused-expression-statement` | P2 | local | correctness | An expression statement whose value is thrown away and that changes nothing: `a === b;`, `x.y;`, `f;` |
| `unused-or-shadowed-label` | P2 | local | correctness | A label no `break` or `continue` names, or `() => { key: value }`: a body with a labeled statement, not an object |
| `empty-control-block` | P3 | local | correctness | `if (x) {}`, `for (…) {}` or `while (x) {}` with an empty body: the code that belonged there is missing |
| `unused-private-class-member` | P3 | local | architecture | A `#private` or `private` field or method that nothing in the class reads |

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
| `filter-first` | P4 | local | readability | A filter that can stop at the first match without changing callback effects or the result on sparse arrays |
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

## Whole-program proof rules

Deterministic offline proof engines that run automatically on every scan (`absent-consumer-break` runs automatically in `--diff` mode) and emit findings only when a concrete counterexample proves the bug.

| Rule | Priority | Lane | Category | What it catches |
|---|---|---|---|---|
| `absent-consumer-break` | P1 | shape | contracts | An exported TypeScript signature change that breaks a synthesized downstream consumer even when base and head look mutually assignable |
| `array-length-string-invalidation` | P1 | shape | correctness | A reactive Proxy write trap that compares array length keys lexicographically or misses deletions when length shrinks |
| `async-generator-cancel-deadlock` | P1 | shape | async | An async-generator stream cancellation path that leaves a pending wait unresolved before `finally` can release resources |
| `async-publication-barrier-race` | P1 | shape | async | Concurrent registry lookups that miss both primary and fallback maps while an async registration is suspended in flight |
| `backing-buffer-retention` | P2 | local | lifecycle | Queued typed-array subarray views that retain a much larger backing `ArrayBuffer` |
| `captured-generated-constant` | P1 | shape | correctness | A compiler or bundler constant-to-source emitter outputting bare shadowable global identifiers (`undefined`, `NaN`, `Infinity`, `-Infinity`) or wrong-sign infinities into an expression replacement |
| `ci-typecheck-blind-spot` | P2 | shape | integrity | CI typecheck commands that skip files covered by a declared sibling `tsconfig` |
| `clamped-timer-reset-cycle` | P1 | local | async | A clamped `setTimeout` countdown that resets or miscomputes remaining delay across chunks and never reaches the deadline |
| `concurrent-scope-ownership-leak` | P1 | shape | lifecycle | Out-of-order concurrent scope entry and exit that corrupts the predecessor chain or hides cleanup leaks |
| `crash-unsafe-persistence` | P1 | shape | errors | Direct in-place writes or broken renames that lose persisted state when a crash truncates the write mid-save |
| `cyclic-next-hop-reconstruction` | P1 | local | correctness | All-pairs Floyd-Warshall binary64 relaxation installing a cyclic next-hop table that passes `dist[i][i] < 0` and loops forever in stateless reconstruction, or reversing tree-stack push order into disconnected routes |
| `destructuring-elision-slot-shift` | P1 | local | correctness | Array-destructuring binding pruning that drops a comma and shifts every later destructured slot |
| `dst-elapsed-time-drift` | P1 | local | correctness | Elapsed-time units (ms, seconds, minutes, hours) added on a projected wall-clock Date or mis-scaled, overshooting across DST transitions |
| `exhausted-retry-input` | P1 | shape | correctness | A retried transaction or suspended collection update consuming an outer `Iterable` inside its callback, losing one-shot generator input after rollback |
| `fastpath-transcript-divergence` | P1 | shape | correctness | An in-process fast path whose stdout/stderr transcript diverges from its fallback subprocess baseline |
| `form-value-redecode` | P1 | shape | correctness | A paired `URLSearchParams` decoder running `decodeURIComponent` a second time after WHATWG `application/x-www-form-urlencoded` parsing already decoded percent escapes, corrupting ordinary strings or throwing `URIError` |
| `fragmented-permit-deadlock` | P1 | shape | async | A partitioned semaphore that fragments released permits across multiple waiting partitions until pending reaches zero with every waiter still blocked |
| `half-open-range-rounding` | P1 | local | correctness | A half-open `[min, max)` float range mapping whose IEEE-754 binary64 rounding emits the excluded upper endpoint `max` |
| `histogram-bucket-conservation` | P1 | shape | correctness | A histogram exporter that drops a finite boundary or tail mass, overstates the overflow count, or emits duplicate `le="Infinity"` and `le="+Inf"` terminal labels |
| `http-negotiation-specificity-bug` | P1 | local | correctness | HTTP content negotiation violating RFC 9110 media-range specificity or quality-value precedence |
| `incremental-line-break-drift` | P1 | local | correctness | An incremental edit leaves a phantom line start inside a new CRLF pair, so the cached line count disagrees with a full scan |
| `json-pointer-resolution-bug` | P1 | local | correctness | Local JSON Pointer (`#/...`) traversal that ignores nested segments, rejects `false` Boolean schemas via truthiness, or unescapes `~0` before `~1` |
| `lease-deadline-gap` | P1 | shape | async | Client lease renewal timing that leaves an expiry gap past the server deadline or stalls on an unanswered reply |
| `logical-clock-id-reuse` | P1 | local | correctness | A bit-packed logical-clock ID generator that skips sequence-exhaustion carry on a backward or borrowed clock branch (or carries one call late), emitting the same packed ID twice |
| `memo-cache-key-omission` | P1 | local | correctness | A memoized function omitting an output-affecting input from its cache key or collapsing distinct keys on `NaN` |
| `missed-initial-abort` | P1 | local | async | A signal composer that misses an already-aborted input or aborts immediately for a live input |
| `missing-generated-value-encoder` | P1 | shape | correctness | A SQL update-set dialect builder that wraps explicit assignments with their column driver encoder while interpolating generated update hook values without attaching the column encoder |
| `multivalue-field-loss` | P1 | local | correctness | A `FormData` or `URLSearchParams` codec that drops repeated values under the same key |
| `namespace-default-substitution` | P1 | shape | correctness | A generated `System.register` setter assigning `mod.default \|\| mod` or `mod.default ?? mod` without a subsequent copy loop restoring `default`, replacing explicit own falsy or nullish `default` exports with the namespace object |
| `orphaned-response-completion` | P1 | shape | async | An HTTP/streaming response handler whose outer completion promise only resolves on `finish`, leaving premature client disconnects permanently pending after the inner writer swallows `AbortError` |
| `post-flush-cursor-skip` | P1 | shape | correctness | A job scheduler that clears its main queue and resets its flush cursor to `0` instead of `-1` before invoking post-flush callbacks, protecting empty slot `0` so synchronous pre-drains skip job `0` and binary insertion misorders queued jobs |
| `quoted-metric-description-loss` | P1 | local | correctness | A `Server-Timing` header whose quoted `desc` parameter loses data when the description contains a double quote or backslash |
| `reentrant-once-callback` | P1 | local | lifecycle | A one-shot callback that only stops in `finally`, letting synchronous reentrant triggers invoke it twice |
| `reentrant-reviver-path-pollution` | P1 | shape | correctness | A deferred JSON/wire-protocol reviver invoking a nested parser sharing its outer deferred queue and writing back via a multi-segment path setter without placeholder identity or own-property prototype-key guards, permitting writes to `Object.prototype` or `String.prototype` |
| `replacement-template-drift` | P1 | shape | correctness | Passing a serialized value as a string replacement argument to `String.prototype.replace`/`replaceAll` triggers ECMAScript `GetSubstitution` (`$$`, `$&`, `$'`, `` $` ``) and corrupts configured inputs |
| `reused-equality-match` | P1 | local | correctness | Structural `Set` or `Map` equality that reuses matched right-hand entries or pops the tail without swapping in the matched index |
| `route-hook-pathname-mismatch` | P1 | shape | correctness | Route selection and active-state hooks percent-decoding pathnames inconsistently or splitting `%2F` |
| `same-value-zero-folding` | P1 | local | correctness | A constant-value `Set` evaluator canonicalizing `-0` to `+0` via `SameValueZero` without tagging every numeric insertion path and restoring `-0` on singleton readback |
| `schema-allof-false-accept` | P1 | shape | contracts | JSON Schema `allOf` closed×open composition falsely accepting properties rejected by the combined schema |
| `inherited-error-node` | P1 | local | correctness | An inherited function is mistaken for a child error node and throws before the mapper runs |
| `schema-length-unit-drift` | P1 | shape | correctness | String schema runtime or compiled length validators measuring UTF-16 `.length` instead of RFC 8259 / JSON Schema 2020-12 Unicode scalar values (`minLength`/`maxLength`) |
| `shadowed-conditional-export` | P2 | shape | contracts | `package.json#exports` placing `default` ahead of narrower conditions such as `types` or regenerating them out of order |
| `sourcemap-wrapper-offset-drift` | P1 | local | correctness | Stack-frame remapping misapplying wrapper-prefix UTF-16 line or column offsets across wrapped lines |
| `spent-throttle-handle` | P1 | shape | async | Trailing-delivery one-shot timer throttle re-entering its wrapper at exact deadline without clearing the spent timer handle first (or clearing it only after re-entry), stranding buffered updates with zero live timers while work remains open |
| `sql-dropped-limit-zero` | P1 | local | correctness | A truthiness check dropping `LIMIT 0` in SQL query builders, returning unbounded rows instead of an empty set |
| `sql-upsert-conflict-truncation` | P1 | local | correctness | Chained SQL upsert conflict clauses overwriting or dropping earlier conflict actions |
| `ssr-hydration-marker-mismatch` | P1 | local | correctness | SSR hydration comment-marker scanning miscounting nested comment boundaries |
| `stale-handle-removal-notify` | P1 | local | lifecycle | Removing a stale handle evicting a newer keyed registration or notifying subscribers with the wrong identity |
| `stream-premature-write-before-drain` | P1 | local | async | Writing chunks after `stream.write()` returns `false` without awaiting `'drain'` |
| `strict-mode-effect-replay-drift` | P1 | local | lifecycle | A React Strict Mode replayed effect drifting the navigation destination across mount replay |
| `subscribe-gap-stale-snapshot` | P1 | shape | lifecycle | Store writes between observer construction and listener attachment leaving a subscriber stuck on a stale snapshot |
| `superseded-stream-write` | P1 | shape | async | A streaming submission sink that omits or weakens the request-owner identity guard, letting an older superseded request overwrite a newer request's state |
| `symbol-log-redaction-bypass` | P1 | local | integrity | Log redaction walking only string keys while the formatter prints enumerable `Symbol` keys |
| `thenable-slot-release` | P1 | shape | async | A concurrency-limiting semaphore guarding slot retention with `instanceof Promise` or dropping the thunk result before assimilation, releasing the slot early on structural thenables and exceeding capacity |
| `unread-response-body-leak` | P1 | local | lifecycle | An HTTP response body left unread and uncancelled on an error, redirect, retry, or early-return path |
| `utf8-chunk-boundary-corruption` | P1 | local | correctness | Per-chunk UTF-8 decoding flushing incomplete multibyte sequences as `U+FFFD` across chunk boundaries |
