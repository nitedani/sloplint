# How slopzero follows a call

```js
// user.js
export function name(user) {
  return user.profile.name
}
```

```js
// main.js
import { name } from './user.js'
name({})
```

The call passes an empty object. Reading `profile` returns `undefined`, so reading `name` throws. The useful evidence spans two files. Change the argument to `{ profile: { name: 'Ada' } }` and that call succeeds.

## From source to finding

1. [Read the files](../src/snapshot.rs). A snapshot holds one working tree or Git revision. The [workspace](../src/workspace.rs) identifies packages, entry points and TypeScript settings.
2. [Parse each file](../src/front/). The parser and type checker stay in this directory. They provide source ranges, bindings, types and the paths through each function, including exits through a throw.
3. [Link the call](../src/program/). Resolve the imported name to its declaration. Follow re-exports and distinguish type references from runtime imports. Local scans can also read installed dependency implementations.
4. [Follow the value](../src/program/semantics.rs). Track the argument into the parameter, then follow the property reads. Keep calls with different inputs separate where the analysis can distinguish them.
5. [Report the evidence](../src/output.rs). Each finding has a rule, a location and a stable key. A trace can also show the input and the path to the failing operation.

## What the proof engines share

The front end turns each function into a [flow body](../src/model/flow.rs) of operations and branches. The [linked program](../src/model.rs) gives each function an ID. A [summary](../src/program/summaries.rs) records what a call can change, return or throw. When functions call each other, a change to one summary sends its callers back for another pass.

The [proof engines](../src/study/) share four ways to follow a call. They trace [text](../src/study/word_flow.rs), [values](../src/study/value_flow.rs), [shared objects](../src/study/heap_flow.rs) and [event order](../src/study/order_flow.rs). Each uses the same [call targets](../src/flow/observe.rs) and flow bodies without parsing the source again. For example, the [UTF-8 check](../src/study/chunks.rs) follows a chunk into a decoding helper, then tests where a split can corrupt a character.

## What changed on a branch?

A [diff scan](cli.md#review-a-change) analyzes both snapshots using the base configuration and allowlist. It can catch a new failure in an unchanged function when a caller changes elsewhere.

[Correspondence](../src/correspondence.rs) matches declarations across renames and edits. When a finding disappears, [closure checks](../src/closure.rs) look for code moved into helpers or a diagnostic hidden by a cast or suppression.

## What does a checked patch mean?

The [planner](../src/plan/) tries edits on a copy in memory. It checks each proposal with its prerequisites, then scans the selected edits together. Two edits can work separately and introduce a finding together. Review the combined patch before applying it and run your tests. Static checks can miss runtime behavior.

[Ranking](../src/impact.rs) considers the strongest consequence first. Within that group, it compares the benefit of a change with the work involved. The calculation accounts for affected callers, broken cycles and impossible states removed.

## Adding a rule

Register the rule in [`RULES`](../src/rules/mod.rs), update the [catalog](rules.md) and check the rule count in the README. Add a failing case under `tests/corpus/<rule>/tp/` and a similar safe case under `fp/`. Mark the offending line with `// ^ <rule>` on the next line. For a rule that compares revisions, add a Git fixture in [the CLI tests](../tests/cli.rs).
