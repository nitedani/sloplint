<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wordmark-dark.png">
    <img alt="slopzero" src="assets/wordmark-light.png" width="300">
  </picture>
</p>

## What is this?

slopzero is a TypeScript and JavaScript linter. It traces bugs across files and checks proposed refactors on an in-memory copy of your code.

```sh
pnpm dlx slopzero
pnpm dlx slopzero --diff main
pnpm dlx slopzero --format html > report.html
pnpm dlx slopzero --format json --budget 60s > report.json
```

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/report-dark.png">
  <img alt="A Vike refactor that stops at the first matching HTML tag with Array.some" src="assets/report-light.png">
</picture>

## Pull requests

Add [this workflow](.github/workflows/slopzero.yml) to your default branch. [GitHub Actions](docs/cli.md#github-actions) scans ready pull requests and updates one comment with new or worsened findings. No app or secrets required.

## slopzero vs ESLint, Biome, and Oxlint

[ESLint](https://eslint.org/docs/latest/use/core-concepts/) supports custom rules and plugins. [Biome](https://biomejs.dev/guides/linter/) combines linting and formatting. [Oxlint](https://oxc.rs/docs/guide/usage/linter/type-aware) offers type-aware checks.

Use slopzero to see which caller passed a missing value or which imports would change if you moved a function. It also checks Markdown and code comments.

Run it locally or open `--format html > report.html` in a browser. Coding agents presenting results to a user should run `--format html > report.html` once, share the HTML report, and read its embedded `#slopzero-data` [JSON payload](docs/cli.md#output) directly. The scan requires no AI service.

[Install and configure](docs/cli.md) · [422 rules](docs/rules.md) · [How it works](docs/architecture.md) · [MIT](LICENSE)
