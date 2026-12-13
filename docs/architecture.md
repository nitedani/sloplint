# Architecture

slopzero builds a complete model of the repository at one moment, a *program*, and runs every rule on it. In diff mode it builds two programs, the base and the head, and judges the head's findings against the base's. Rules never see a diff: a rule that is right on one snapshot is right on a change.

## Concepts

- **Snapshot** (`src/snapshot.rs`): the repository's files at one moment, read from the worktree or a git tree, with its latest 200 commits.
- **File facts** (`src/model.rs`): what the parser learned about one file, as plain data: imports, exports, functions with their parameters (type text, optional, default), calls, writes, throws and assertions, types with their fields and private members, `process.env` and `import.meta.env` reads, names a comment cites in backticks, suppression directives.
- **Program** (`src/model.rs`): every file's facts, resolved and linked: where each import leads, who reads each export, which files any entry point reaches, the call graph, clone classes.
- **Rule** (`src/rules/mod.rs`): an id, a priority (P1 to P4), a category and how it runs. `RULES` is the one list; `--list-rules`, rule-id validation, SARIF and the test that checks `docs/rules.md` read it.
- **Finding** (`src/finding.rs`): a rule, a path, a span and a key, `rule:path#anchor:content`. The anchor is the chain of enclosing named declarations and the content a normalized hash of the subject, so a key holds no line number.
- **Markdown** (`src/markdown.rs`): a `.md` file read as lines (code, table, heading, list item, quote or prose), with code spans, quotes and URLs blanked out of the prose.
- **Configuration** (`src/config.rs`): `.slopzero.toml`, the allowlist and the command-line filters, validated.
- **FlowBody** (`src/model/flow.rs`): one function body lowered to locals, ops and basic blocks with explicit edges, which the flow engines interpret.
- **Summary** (`src/program/summaries.rs`): what calling a function does, computed once from its `FlowBody` and its callees' summaries.
- **Correspondence** (`src/correspondence.rs`): which file, declaration, function and parameter of the base is which of the head.
- **Gate** (`src/gate.rs`): the one pass that decides which raw findings the policy reports, for every run kind.
- **Closure** (`src/closure.rs`): what closed a base finding the head no longer has: a fix, a mask over the same code, or the same code moved into helpers.
- **Impact** (`src/impact.rs`): one integer per finding that every list sorts by.
- **Board** (`src/plan/board.rs`): the program's modules, declaration homes and runtime imports, with the edits of the moves applied so far.
- **Refactor DAG** (`src/plan/dag.rs`): one node per proven move, with `conflicts`, `requires` and `unlocks` between them.
- **Report** (`src/output.rs`): everything a run shows, built once and rendered as text, a terminal page, JSON, SARIF or HTML.

## The parser and the checker stay in `src/front/`

Only `src/front/` names `oxc_*` and `tsrs_*` crates; a test fails if any other file does. It exposes five things: `analyze_file`, which turns one file's text into `FileFacts` (each function body lowered to a `FlowBody` among them) and the findings of the local rules and syntax packs, `facts`, which extracts the same facts alone from any revision's text, `Resolver`, which resolves a specifier over a snapshot, `typecheck::check`, which runs the type-aware rules on a linked program, and `oracle::types`, which answers the type of a list of spans. Everything after it reads plain data, `src/flow/` included, so a parser upgrade touches one directory, and the fingerprint hashes slopzero's own numbering of node kinds so allowlist keys survive it.

## The pipeline

1. **Locate and read.** `snapshot::locate` finds the git toplevel. A full scan reads the worktree; `--diff A` reads `merge-base(A, HEAD)` and the worktree, `A..B` reads two trees, `A...B` reads `merge-base(A, B)` and `B`. Trees come from `git ls-tree` and one `git cat-file --batch`. One `git log` per snapshot gives its history; in diff mode the commits of the change are marked.
2. **Load the configuration**, from the base in diff mode.
3. **Discover the workspace** (`src/workspace.rs`): packages from `pnpm-workspace.yaml` and `workspaces`, each with its tsconfig, JSX runtime and profile, and the kind of every file: source, test, story, config, declaration or generated.
4. **Analyze each file** in parallel (`src/front/`): parse, build scopes and the control-flow graph, extract the facts, run the `Local` rules. Each Markdown file goes to the `Markdown` rules instead, and its `<!-- slopzero-ignore -->` directives are kept.
5. **Resolve every import** the way TypeScript does, with `oxc_resolver` over an in-memory view of the snapshot. Workspace packages resolve to their source through `exports`, `main` or `types`, and an import of a build output resolves to the file it is built from, so nothing needs `node_modules`.
6. **Link** (`src/program/`): find the entry points, trace each imported name through re-exports and `export *` to its declaration, record who reads each export as a value or a type, mark which files a production entry point, only tests, or nothing reaches, and keep the runtime import edges. Then resolve calls, summarize each function by interpreting its `FlowBody` (see below), find clone classes, and resolve the type of each typed member read.
7. **Type-check** the snapshot and run the `TypeAware` rules (see below).
8. **Run the program rules.** `Program` rules read the linked program. In diff mode the base is built in parallel with the head, and the `Delta` rules (`diff::delta`) compare the two through one `Correspondence`.
9. **Gate** (`gate::gate`): every raw finding, the delta rules' included, goes through one pass. Rules the policy turns off drop out, a rule with a `max` keeps the findings whose measure reaches it, and a finding drops when an active rule's finding that lists its rule in `shadows` covers its span. `Findings` rules then read the program together with the findings left, and suppressions apply.
10. **Judge the change** (`diff::report`). Each head finding is matched to the base by key: more instances or a larger measure under a key is new or worsened, the rest inherited. A finding whose key vanished inherits only when its enclosing declaration corresponds to the vanished one's. For each base finding the head no longer has, `closure` decides whether it was fixed, masked (a cast, a `!`, a `@ts-*` directive or an empty catch over the same code) or relocated into helpers; a masked or relocated finding is reported again under its own rule and priority.
11. **Rank** (`impact.rs`). Every finding gets one impact; refactor targets (`targets.rs`) and clusters sum their findings' impacts.
12. **Plan** (`plan::run`): the move engine proposes refactors, proves each on the Board and composes them into one end state (see below).
13. **Report.** One `Report` value renders as `text` (or a terminal page when stdout is a terminal), `json` (`schema: 6`), `sarif` (2.1.0) or `html`, one self-contained page. `--top N` keeps the N highest-impact items of each section and is the only cap. The exit code is 1 when a finding's priority is at or above `--fail-on`.

## Linking at symbol level

An import names symbols, not files. `Linker::trace` follows a name through `export { a as b } from`, `export * from` (a local export shadows a star export) and imported bindings exported again, so `unused-export` knows which declaration each import reads and whether it reads it as a value or only as a type. Runtime edges leave out `import type` and type-only uses, so `module-cycle` sees only cycles that run. Where something slopzero cannot read may import a file, `unused-file` stays silent instead of guessing.

## Type checking

`src/front/typecheck.rs` runs [tsrs](https://github.com/oxc-project/tsrs), a Rust port of the TypeScript 7.1 checker, in process: no Node and no `typescript` install. Every parsed file of the snapshot goes to tsrs through `source_overrides`, under the repository's root, so the base and the head of a diff are each checked as committed. The TypeScript `lib.*.d.ts` files are bundled in the binary; only what the snapshot lacks, such as `node_modules`, is read from disk. The repository's `tsconfig.json` files apply; a repository without one is checked with a strict default (`strict`, `noUncheckedIndexedAccess`, bundler resolution), and files no tsconfig includes go to an inferred program.

A `TypeAware` rule is one or more tsrs lint rules by their tsrs names, each with the options `options` gives it; tsrs reports its findings as byte ranges, which become slopzero findings keyed on the innermost node oxc finds there. Two filters keep them to what the checker can know:

- **Missing types.** A file whose imports or globals do not resolve (`TS2307`, `TS2304`, and their kin), or that imports such a file, is partly typed `any`. There the rules that need every type, such as `unnecessary-type-assertion` and `redundant-type-constituent`, stay silent.
- **Blind spots.** `unnecessary-condition` drops a verdict on a member or a reassigned variable that narrowing decided and a check on a global. A rule that says it needs `strictNullChecks` reports nothing in a file compiled without it.

The checker runs one snapshot at a time on a thread with a 512 MiB stack.

## Flow engines

Each function body is lowered once, on the walk that built its scopes and control-flow graph (`src/front/flow/lower.rs`), to a `FlowBody`: locals, ops and basic blocks with explicit edges. A `try` gives every op that may throw an unwind edge to its handler, an `await` or a `yield` always has one, and a `finally` is copied once per way into it, so no edge is implicit. `order` is the blocks in reverse postorder with loop heads marked. A body with a `with` statement or more than 20,000 ops is opaque: it gets no summary and no finding. Debug builds check on every file that each statement `oxc_cfg` reaches produced an op or a terminator.

`src/flow/interp.rs` runs a `Domain` over a body: a worklist in `order`, joins at merges, widening at a loop head after three visits, narrowing on both edges of a branch by its `Test`, and the state before an op that may throw sent along its unwind edge. A call resolves to a function's summary, a closure of the same body, or a row of the platform table (`src/flow/platform.rs`: what `push`, `setTimeout`, `JSON.parse` and the rest of the built-ins do, as data); anything else goes through `apply_unknown`, which can only remove what a domain knows, so a callee nothing knows never adds a finding. A domain is one type implementing the trait; adding one edits nothing in the interpreter.

`src/program/summaries.rs` computes every function's `Summary` bottom-up over the strongly connected components of the call graph (Tarjan, callees first), with the effects domain (`src/flow/effects.rs`): what the function mutates, lets escape, invokes, reads and writes outside itself, returns and throws. A recursive component iterates its members in id order from the empty summary until none changes, at most 8 rounds, and is truncated after that; components of one level run in parallel. The call graph's own effect bits stay as it computes them. Flow rules report the `FlowFinding`s of their `FlowKind` with a `Trace`, the path that proves them, which every output format prints. Syntax packs (`src/front/local/pack_*.rs`) are one walk per pack over a file's nodes, a rule per arm.

### The type oracle

`src/front/oracle.rs` answers what the TypeScript 7.1 checker infers for a list of spans. `tsrs_lint`'s engine answers rule names only and keeps its program to itself, so the oracle builds a second program with tsrs's public API: the snapshot's texts and in-repo symlinks over the disk through `tsrs_vfs::wrapvfs`, one strict configuration with `allowJs` and `noUncheckedIndexedAccess` off, each bare specifier that slopzero resolves to the same file from every importer as a `paths` entry (so workspace packages resolve without `node_modules`), and `tsrs_compiler::new_program`. `Checker` is neither `Send` nor `Sync`, so files are answered through the program's checker pool (`Program::for_each_checker_group`), one task per checker; tsrs orders union members by kind and value, so the answers are the same on any number of threads. A span becomes the outermost node that starts and ends there (`tsrs_astnav::get_touching_token`, then its parents), and `Checker::get_type_at_location` gives its type, reduced to an `OracleType`: a `TyTag`, which of `null` and `undefined` it includes, `any`, `unknown`, `never`, a tuple's length, the members of a literal union, whether an index read may be `undefined`, whether it is a type callers hand over to be changed, and for a call the declaration it resolves to. `program::build` stores in each file's `oracle_types`, by span, the types of every lowered body's parameters, calls, member and index reads and awaits, and of the spans `flow::report::oracle_queries` adds.

Verdict: go. No API it needs is private. It costs a second program: on openagent (233,000 lines), 230,659 spans in 1,614 files, 56% of them typed (neither `any` nor `unknown`), take a run from 4.98 s and 773 MB to 5.44 s and 1,141 MB (best of five; RSS median); vike's 32,607 spans (49% typed) add no time beyond the noise and 88 MB, telefunc's 53,049 (59% typed) 0.1 s and 98 MB. Most `any` is a package the checkouts have no `node_modules` for. One checker instead of the pool saves about 200 MB on openagent and adds 1.4 s.

### Wave-5 engines

Each engine is a domain or a walk over the same `FlowBody`s and summaries, and each reports through `flow::report` with a `Trace`:

| Engine | Module | What it proves |
|---|---|---|
| 1, values | `src/flow/value.rs` | which `null`, `undefined` and falsy values reach a local and from where, number intervals, text grammars, numeric contracts of platform calls |
| 2, taint | `src/flow/taint.rs` | outside text followed across calls into the sink that parses it, with the escapers on its way |
| 3, handles | `src/flow/protocol.rs` | acquired handles a throw or a path leaves unreleased, use after release, disposers, locks and retention chains |
| 4, regex | `src/flow/regex/` | patterns that cannot work as written and inputs that make a backtracking matcher blow up |
| React | `src/flow/react.rs` | when each closure of a component runs and where each value comes from, for render, effect and event rules |

`src/front/oracle.rs` gives the engines the checker's type for a span (see the type oracle above); a call into `node_modules` reads a summary that `src/program/externals.rs` computed on demand with the same lowering and fixed point. Library files never join `Program::files`, so no finding points into them. `src/program/machines.rs` reads the state machines the front extracted, across files: which slots code outside a machine may write and which states are reachable.

## The clone engine

Every function body of a source file becomes a sequence of elements: one per statement and one per place inside a compound statement, with the body's own names blinded and literals reduced to their kind. A suffix array and its LCP array over all bodies give every repeated run at every offset. Repeats that agree under a one-to-one renaming of locals form a clone class: two whole bodies, or a run of six or more three times. A run of statements of one shape counts as one element, so tables of data are not copies.

## The base sets the bar

In diff mode `.slopzero.toml` and `.slopzero.allow` come from the base: a change cannot turn a rule off, widen an exclude or allowlist its own findings, and its edits apply once it merges. `suppression-added` reports each directive the change adds, `generated-marker-added` a hand-written file that gains a generated-code banner, and `deleted-assertion` a test that loses assertions.

## What a change does to a contract

`Delta` rules read the base and the head side by side through one `Correspondence` (`src/correspondence.rs`): a file follows its rename, a function its declaration, anchor, content or kept statements, and a parameter its name, so an inserted parameter shifts no comparison. They report what no single snapshot shows: a parameter or property that turned required (`optionality-regression`), a concrete type that turned `any` (`type-widening-regression`), a changed default, a new `async`, a fourth parameter, a check or a `throw` that went away (`deleted-invariant`, `softened-failure`), a weaker tsconfig (`strictness-regression`), removed tests, a comment naming a deleted declaration, one copy of duplicated code fixed and the others not, and a function moved and rewritten in one go.

## History and scars

`patch-pileup` correlates two signals. The history says a file keeps being patched: five fixes, reverts or workarounds among its recent commits, seven commits half of which are patches, or four commits on the branch under review. The code says the patches left marks: a function of cognitive complexity 15 or more, or two findings of rules that mark patched code (`silent-guard`, `swallowed-error`, `compat-shim`, `double-cast` and the like). Either alone is common; both together point at a module to consolidate. The finding's measure is its number of patches, so a branch that patches it once more worsens it.

`temporal-coupling` reads the same history for pairs: two source files of one package that change together in five or more commits, seven in ten of the commits to either, with no import between them, share a contract that has no home. Sweeps (commits of more than ten files, releases, formatting) are not evidence, and neither are files kept in step by design: `x.client.ts` beside `x.server.ts`, or siblings that export the same names, such as one locale table per language.

## The move engine

`plan::run` turns reported findings into refactors a person can make. Solvers (`plan/cycle.rs`, `plan/split.rs`, `plan/chunks.rs`, `plan/demand.rs`, `plan/states.rs`) propose candidate edits; `plan/legality.rs` holds the one definition of what a move may do (relocate only, keep load order, keep behavior), which the solvers read to prune. Each candidate is played on the Board and judged: a candidate with no edits, or whose judged effect cures nothing, is advice, reported in its own section and never ranked among moves. `plan/dag.rs` links the proven moves: moves whose footprints do not interact are independent, and an interacting pair is played in both orders to find `conflicts`, `requires` and `unlocks`. `plan/endstate.rs` takes the conflict-free set with the most impact, applies it on one Board in the DAG's order and proves the combination; a move that regresses there is dropped and the rest proven again.

## Stable core and brittle edges

| Brittle edge | Kept behind |
|---|---|
| The parser's AST, semantic model and control-flow graph | `src/front/` (a test fails on any other file that names the parser's or the checker's crates) |
| The TypeScript checker's version and API | `src/front/oracle.rs`, `src/front/typecheck.rs` |
| Framework entry conventions (Vike pointers, Nest decorators, script directories) | `src/program/roots.rs` |
| ECMAScript, Web, Node and React built-ins | `src/flow/platform.rs` and `src/flow/platform/` rows |
| `node_modules` layout, CommonJS forms, minified files | `src/program/externals.rs`, `src/front/library.rs` |
| git plumbing formats | `src/history.rs`, `src/snapshot.rs` |
| SARIF 2.1.0 and the JSON schema | `src/output.rs` |

The rest (ids, the import graph, linking, summaries, correspondence, the gate, closure, impact, the Board, the solvers, the DAG and the report model) is core and names none of them.

## Glossary

| Term | Meaning |
|---|---|
| Program | One snapshot's file facts, resolved and linked, with summaries and history |
| FlowBody | A function body as locals, ops and blocks with explicit edges |
| Summary | What a call to a function does, computed bottom-up over the call graph |
| Oracle | The type checker answering the type of a span |
| Correspondence | The pairing of base and head files, declarations, functions and parameters |
| Gate | The pass from raw findings to the findings the policy reports |
| Status | A reported finding's verdict against the base: new, worsened, inherited, masked or relocated |
| Closure | Why a base finding left: fixed, masked or relocated |
| Impact | `severity × proof × blast × measure_term`, in integer fixed point |
| Board | The module graph with the moves applied so far |
| Move | Edits proven on the Board to cure findings without new ones |
| Advice | A candidate the Board cannot prove |
| Refactor DAG | Proven moves with `conflicts`, `requires` and `unlocks` |
| End state | The conflict-free set of moves applied together and proven |
| Report | The one value every output format renders |

## Adding a rule

1. Pick how it runs. A rule that reads one file's syntax is `Run::Local` and lives in `src/front/local/`; one that reads Markdown prose is `Run::Markdown`, or `Run::LocalAndMarkdown` when it reads comments too; one that is an arm of a syntax pack is `Run::Pack` and lives in that pack's file; one that needs other files is `Run::Program` in `src/rules/`, reading only `Program`, and a flow rule is a `flow_rule!` that reports one `FlowKind`; one that compares base and head is `Run::Delta`; a rule of the type checker is `Run::TypeAware` with its tsrs names and lives in `src/front/typecheck.rs`.
2. Declare a `pub static RULE: Rule` with a kebab-case id that names the defect, a summary, a help line, a priority, a category and a lane (`Shape` when the fix moves a boundary, `Local` when it stays inside one function body), the more generic rules its finding replaces on the same span (`shadows`), and `profile` when it checks only apps or only libraries. Every rule is on by default: slopzero is one opinionated rule set, and `.slopzero.toml` only turns rules down or changes their priority.
3. Add it to `RULES` in id order, to its table in `docs/rules.md` with its priority and category, and to its category's count in the README.
4. Add corpus cases in `tests/corpus/<id>/tp/` and `fp/`: a file or a directory, where `// ^ <id>` (`<!-- ^ <id> -->` in Markdown) expects a finding starting on the line above and a directory's own `.slopzero.toml` applies. Diff-mode and history behavior gets a test in `tests/cli.rs`.
