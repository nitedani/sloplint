# Architecture

slopzero builds a complete model of the repository at one moment, a *program*, and runs every rule on it. In diff mode it builds two programs, the base and the head, and subtracts the base's findings from the head's. Rules never see a diff: a rule that is right on one snapshot is right on a change.

## Concepts

- **Snapshot** (`src/snapshot.rs`): the repository's files at one moment, read from the worktree or a git tree, with its latest 200 commits.
- **File facts** (`src/model.rs`): what the parser learned about one file, as plain data: imports, exports, functions with their parameters (type text, optional, default), calls, writes, throws and assertions, types with their fields and private members, `process.env` and `import.meta.env` reads, names a comment cites in backticks, suppression directives.
- **Program** (`src/model.rs`): every file's facts, resolved and linked: where each import leads, who reads each export, which files any entry point reaches, the call graph, clone classes.
- **Rule** (`src/rules/mod.rs`): an id, a priority (P1 to P4), a category and how it runs. `RULES` is the one list; `--list-rules`, rule-id validation, SARIF and the test that checks `docs/rules.md` read it.
- **Finding** (`src/finding.rs`): a rule, a path, a span and a key, `rule:path#anchor:content`. The anchor is the chain of enclosing named declarations and the content a normalized hash of the subject, so a key holds no line number.
- **Markdown** (`src/markdown.rs`): a `.md` file read as lines (code, table, heading, list item, quote or prose), with code spans, quotes and URLs blanked out of the prose.
- **Configuration** (`src/config.rs`): `.slopzero.toml`, the allowlist and the command-line filters, validated.

## The parser and the checker stay in `src/front/`

Only `src/front/` names `oxc_*` and `tsrs_*` crates; a test fails if any other file does. It exposes four things: `analyze_file`, which turns one file's text into `FileFacts` and the findings of the local rules, `facts`, which extracts the same facts alone from any revision's text, `Resolver`, which resolves a specifier over a snapshot, and `typecheck::check`, which runs the type-aware rules on a linked program. Everything after it reads plain data, so a parser upgrade touches one directory, and the fingerprint hashes slopzero's own numbering of node kinds so allowlist keys survive it.

## The pipeline

1. **Locate and read.** `snapshot::locate` finds the git toplevel. A full scan reads the worktree; `--diff A` reads `merge-base(A, HEAD)` and the worktree, `A..B` reads two trees, `A...B` reads `merge-base(A, B)` and `B`. Trees come from `git ls-tree` and one `git cat-file --batch`. One `git log` per snapshot gives its history; in diff mode the commits of the change are marked.
2. **Load the configuration**, from the base in diff mode.
3. **Discover the workspace** (`src/workspace.rs`): packages from `pnpm-workspace.yaml` and `workspaces`, each with its tsconfig, JSX runtime and profile, and the kind of every file: source, test, story, config, declaration or generated.
4. **Analyze each file** in parallel (`src/front/`): parse, build scopes and the control-flow graph, extract the facts, run the `Local` rules. Each Markdown file goes to the `Markdown` rules instead, and its `<!-- slopzero-ignore -->` directives are kept.
5. **Resolve every import** the way TypeScript does, with `oxc_resolver` over an in-memory view of the snapshot. Workspace packages resolve to their source through `exports`, `main` or `types`, and an import of a build output resolves to the file it is built from, so nothing needs `node_modules`.
6. **Link** (`src/program/`): find the entry points, trace each imported name through re-exports and `export *` to its declaration, record who reads each export as a value or a type, mark which files a production entry point, only tests, or nothing reaches, and keep the runtime import edges. Then resolve calls, summarize each function's effects through what it calls, find clone classes, and resolve the type of each typed member read.
7. **Type-check** the snapshot and run the `TypeAware` rules (see below).
8. **Run the program rules**: `Program` rules read the linked program, and a rule with a `max` keeps the findings whose measure reaches it. Rules the configuration turns off drop out, and a finding drops when an active rule's finding that lists its rule in `shadows` covers its span. `Findings` rules then read the linked program together with the findings left, and suppressions apply.
9. **Subtract.** In diff mode each head finding is matched to the base by key: more instances or a larger measure under a key is new or worsened, the rest inherited. A finding whose key vanished but whose content reappears elsewhere only moved. `Delta` rules compare the two programs directly.
10. **Order and render.** By default findings sort by priority (P1 to P4), then rule, then worst measure first; `--sort path` sorts by file. The report renders as text, grouped by priority, JSON or SARIF; `--top` shortens only the text. The exit code is 1 when a finding's priority is at or above `--fail-on`.

## Linking at symbol level

An import names symbols, not files. `Linker::trace` follows a name through `export { a as b } from`, `export * from` (a local export shadows a star export) and imported bindings exported again, so `unused-export` knows which declaration each import reads and whether it reads it as a value or only as a type. Runtime edges leave out `import type` and type-only uses, so `module-cycle` sees only cycles that run. Where something slopzero cannot read may import a file, `unused-file` stays silent instead of guessing.

## Type checking

`src/front/typecheck.rs` runs [tsrs](https://github.com/oxc-project/tsrs), a Rust port of the TypeScript 7.1 checker, in process: no Node and no `typescript` install. Every parsed file of the snapshot goes to tsrs through `source_overrides`, under the repository's root, so the base and the head of a diff are each checked as committed. The TypeScript `lib.*.d.ts` files are bundled in the binary; only what the snapshot lacks, such as `node_modules`, is read from disk. The repository's `tsconfig.json` files apply; a repository without one is checked with a strict default (`strict`, `noUncheckedIndexedAccess`, bundler resolution), and files no tsconfig includes go to an inferred program.

A `TypeAware` rule is one or more tsrs lint rules by their tsrs names, each with the options `options` gives it; tsrs reports its findings as byte ranges, which become slopzero findings keyed on the innermost node oxc finds there. Two filters keep them to what the checker can know:

- **Missing types.** A file whose imports or globals do not resolve (`TS2307`, `TS2304`, and their kin), or that imports such a file, is partly typed `any`. There the rules that need every type, such as `unnecessary-type-assertion` and `redundant-type-constituent`, stay silent.
- **Blind spots.** `unnecessary-condition` drops a verdict on a member or a reassigned variable that narrowing decided and a check on a global. A rule that says it needs `strictNullChecks` reports nothing in a file compiled without it.

The checker runs one snapshot at a time on a thread with a 512 MiB stack.

## The clone engine

Every function body of a source file becomes a sequence of elements: one per statement and one per place inside a compound statement, with the body's own names blinded and literals reduced to their kind. A suffix array and its LCP array over all bodies give every repeated run at every offset. Repeats that agree under a one-to-one renaming of locals form a clone class: two whole bodies, or a run of six or more three times. A run of statements of one shape counts as one element, so tables of data are not copies.

## The base sets the bar

In diff mode `.slopzero.toml` and `.slopzero.allow` come from the base: a change cannot turn a rule off, widen an exclude or allowlist its own findings, and its edits apply once it merges. `suppression-added` reports each directive the change adds, `generated-marker-added` a hand-written file that gains a generated-code banner, and `deleted-assertion` a test that loses assertions.

## What a change does to a contract

`Delta` rules read the base and the head side by side, matching a function across them by its path and anchor (`same_functions`), a test by its title and a clone class by its content. They report what no single snapshot shows: a parameter or property that turned required (`optionality-regression`), a concrete type that turned `any` (`type-widening-regression`), a changed default, a new `async`, a fourth parameter, a check or a `throw` that went away (`deleted-invariant`, `softened-failure`), a weaker tsconfig (`strictness-regression`), removed tests, a comment naming a deleted declaration, one copy of duplicated code fixed and the others not, and a function moved and rewritten in one go.

## History and scars

`patch-pileup` correlates two signals. The history says a file keeps being patched: five fixes, reverts or workarounds among its recent commits, seven commits half of which are patches, or four commits on the branch under review. The code says the patches left marks: a function of cognitive complexity 15 or more, or two findings of rules that mark patched code (`silent-guard`, `swallowed-error`, `compat-shim`, `double-cast` and the like). Either alone is common; both together point at a module to consolidate. The finding's measure is its number of patches, so a branch that patches it once more worsens it.

`temporal-coupling` reads the same history for pairs: two source files of one package that change together in five or more commits, seven in ten of the commits to either, with no import between them, share a contract that has no home. Sweeps (commits of more than ten files, releases, formatting) are not evidence, and neither are files kept in step by design: `x.client.ts` beside `x.server.ts`, or siblings that export the same names, such as one locale table per language.

## Adding a rule

1. Pick how it runs. A rule that reads one file's syntax is `Run::Local` and lives in `src/front/local/`; one that reads Markdown prose is `Run::Markdown`, or `Run::LocalAndMarkdown` when it reads comments too; one that needs other files is `Run::Program` in `src/rules/`, reading only `Program`; one that compares base and head is `Run::Delta`; a rule of the type checker is `Run::TypeAware` with its tsrs names and lives in `src/front/typecheck.rs`.
2. Declare a `pub static RULE: Rule` with a kebab-case id that names the defect, a summary, a help line, a priority, a category and a lane (`Shape` when the fix moves a boundary, `Local` when it stays inside one function body), the more generic rules its finding replaces on the same span (`shadows`), and `profile` when it checks only apps or only libraries. Every rule is on by default: slopzero is one opinionated rule set, and `.slopzero.toml` only turns rules down or changes their priority.
3. Add it to `RULES` in id order, to its table in `docs/rules.md` with its priority and category, and to its category's count in the README.
4. Add corpus cases in `tests/corpus/<id>/tp/` and `fp/`: a file or a directory, where `// ^ <id>` (`<!-- ^ <id> -->` in Markdown) expects a finding starting on the line above and a directory's own `.slopzero.toml` applies. Diff-mode and history behavior gets a test in `tests/cli.rs`.
