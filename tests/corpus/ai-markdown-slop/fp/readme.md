# AGENTS.md — Vike

## Usage

- **Note**: the cache lives in `.cache`.
- `--top` prints the first findings.
- Some **bold** words inside an item.
- ✅ Linux
- ❌ Windows
- ⚠️ macOS, untested

1. **Read.** The parser reads the file.
2. **Check.** The rules run.
3. **Report.** The findings print.

## Flags

- **`--diff`**: compares against a base.
- **`--only`**: runs the named rules.
- **`--format`**: picks the output.

## Terms

- **slopzero.toml**: the config file.
- **useConfig()**: reads the config.
- **max_width**: the widest line.

## Packages

- 📦 core
- 📦 cli

| Flag | Meaning |
|---|---|
| `--a` | one — two — three |

The parser reads the file — then the checker runs.

- `--top` — prints the first findings.
- Fast mode — skips the type check.
- Plain output — no color.

## Steps

1. It runs the parser.
2. It runs the rules.
3. It runs the report.

This tool reads files. It prints findings. This tool exits.

## Summary

- Run it before you push.
- Read every finding.
- Fix or suppress each one.

## The Hidden Cost of Slop

```text
a — b — c
```
