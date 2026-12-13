# Using slopzero

## Install

```sh
pnpm add -D slopzero
pnpm exec slopzero
```

For a standalone binary, [download a release](https://github.com/nitedani/slopzero/releases/latest) or run `cargo install --git https://github.com/nitedani/slopzero`. Releases cover Linux and macOS on x64 and arm64, and Windows on x64.

The binary includes a parser and a type checker. It works without Node or an installed dependency tree. An available `node_modules` gives a local scan access to package declarations and implementations.

## Review a change

```sh
slopzero --diff main
slopzero --diff origin/main...HEAD --fail-on p2
```

The first command compares the working tree with the merge base of `main` and `HEAD`. The second checks the committed branch. Use `A..B` to compare two exact commits.

The base supplies the configuration and allowlist. The report shows new and worsened findings. If a finding disappears, slopzero checks whether the change fixed it, masked it or moved it elsewhere.

## GitHub Actions

Copy [the workflow](../.github/workflows/slopzero.yml) to `.github/workflows/slopzero.yml` on your default branch. To create it locally, run `slopzero --init-github`. To open a prefilled GitHub editor, follow the link from `slopzero --init-github=link`.

When a pull request is ready, `github-actions[bot]` updates one comment and links to the scanned lines. New commits trigger another review. The workflow saves the full JSON report as an artifact. Findings alone do not fail the job.

The read-only job runs the latest published Linux binary against the two Git revisions. It never checks out or executes the proposed code. A separate job has permission to update the comment. The workflow uses the repository’s built-in token.

## Output

| Command | Result |
|---|---|
| `slopzero --format html > report.html` | Interactive review in T3 Code or a browser. Use **Copy finding for agent** to copy the full path, source and trace |
| `slopzero --format json > report.json` | Findings, targets, edits, prerequisites and the combined patch |
| `slopzero --format sarif > report.sarif` | SARIF results for code scanning |
| `slopzero --summary` | A short terminal report |
| `slopzero --top 20` | The first 20 items in each text or HTML list |
| `slopzero packages/app` | Findings under one path, with callers elsewhere in the repository |
| `slopzero --only floating-promise,swallowed-error` | Only the named rules |
| `slopzero --lane shape` | Changes to shared boundaries |

`--top` and `--lane` change the display. They leave the exit status unchanged.

The process exits with `0` below the threshold, `1` when a finding reaches it, or `2` for an input, configuration or Git error. The default threshold is `p1`. Use `--fail-on p2` for P1 and P2 or `--fail-on none` to collect a report regardless of priority.

### Reviewing HTML in T3 Code

Choose a finding to see the source and suggested change. Use **←** and **→** to move between findings and **Esc** to return to the list. **Show all** expands the list. **All diffs** shows the combined patch when several edits are available.

### Reading a JSON plan

In schema 6, look up `plan.endstate.patchId` in `plan.patches` to get the combined change. A null ID means there is no combined patch. The individual edits in `moves` can include alternatives that conflict.

For `plan.constraintVersion` 2, read each node's `requiresAny`. For example, `[[1, 2], [4]]` requires either both nodes 1 and 2 or node 4. An empty list means no prerequisite. The older `requires` field is null when it cannot express the requirement. `benefitsAfter` lists optional improvements.

## Configuration

Run `slopzero --init` to create `.slopzero.toml` at the repository root.

```toml
fail_on = "p2"
exclude = ["scripts/**"]

[rules]
"console-log" = "off"
"cognitive-complexity" = { priority = "p2", max = 30 }

[[layer]]
name = "ui"
paths = ["src/components"]

[[layer]]
name = "domain"
paths = ["src/domain"]
```

List layers from highest to lowest. To suppress one finding, name the rule and give a reason.

```ts
// slopzero-ignore swallowed-error: a missing file means "absent" here
try { statSync(path); return true } catch { return false }
```

To track existing findings as a baseline, run `slopzero --update-allow .slopzero.allow` and review the resulting keys before committing them.
