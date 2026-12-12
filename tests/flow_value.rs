//! Engine 1, the value domain, end to end: every counterexample a finding prints breaks the
//! code it names when the platform runs it, and the three places the domain must stay silent
//! (a callback's error, an accumulator, a fresh copy) stay silent while their neighbours fire.

mod support;

use std::fs;
use std::path::Path;
use support::{json, write};
use tempfile::TempDir;

/// The rules whose findings print the input that breaks the code: `(breaks on `…`)`.
const WITNESSED: &[&str] = &[
    "numeric-contract-violation",
    "partial-function-on-external-text",
    "lossy-split-index",
    "prototype-chain-lookup",
    "falsy-caught-value",
    "nullable-guard-gap-on-any",
];

fn copy_cases(from: &Path, to: &Path) {
    for entry in fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            fs::create_dir_all(&target).unwrap();
            copy_cases(&path, &target);
        } else {
            fs::copy(&path, &target).unwrap();
        }
    }
}

/// The text between the `n`th pair of backticks.
fn quoted(message: &str, n: usize) -> &str {
    message.split('`').nth(2 * n + 1).unwrap_or_else(|| panic!("no quote {n} in {message}"))
}

fn counterexample(message: &str) -> Option<&str> {
    let (_, rest) = message.rsplit_once("(breaks on `")?;
    rest.strip_suffix("`)")
}

/// A JS number literal as the platform reads it: `NaN`, `-1`, `Infinity`, `2.5`.
fn number(text: &str) -> f64 {
    match text {
        "NaN" => f64::NAN,
        "Infinity" => f64::INFINITY,
        "-Infinity" => f64::NEG_INFINITY,
        _ => text.parse().unwrap_or_else(|_| panic!("not a number: {text}")),
    }
}

/// ToIntegerOrInfinity.
fn integer(n: f64) -> f64 {
    if n.is_nan() { 0.0 } else { n.trunc() }
}

/// Whether the platform call `call` rejects the number `n` (ECMA-262 and Node's own checks).
fn rejects_number(call: &str, n: f64) -> bool {
    if call.contains(".repeat(") {
        let count = integer(n);
        return count < 0.0 || count.is_infinite();
    }
    if call.contains(".toFixed(") {
        let digits = integer(n);
        return !(0.0..=100.0).contains(&digits);
    }
    if call.contains(".toPrecision(") {
        let digits = integer(n);
        return !(1.0..=100.0).contains(&digits);
    }
    if call.contains(".toString(") {
        let radix = integer(n);
        return !(2.0..=36.0).contains(&radix);
    }
    if call.starts_with("new Array(") {
        return n.is_nan() || n < 0.0 || n.fract() != 0.0 || n > f64::from(u32::MAX);
    }
    if call.starts_with("Buffer.alloc(") {
        return n.is_nan() || n < 0.0;
    }
    if call.starts_with("process.kill(") {
        // `0` and negative pids signal a process group; anything not an integer throws.
        return n.is_nan() || n.fract() != 0.0 || n <= 0.0;
    }
    panic!("no numeric contract known for `{call}`")
}

fn decodes_as_uri(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let Some(hex) = text.get(i + 1..i + 3) else { return false };
            let Ok(byte) = u8::from_str_radix(hex, 16) else { return false };
            out.push(byte);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    std::str::from_utf8(&out).is_ok()
}

/// The HTML spec's forgiving-base64 decode.
fn decodes_as_base64(text: &str) -> bool {
    let mut data: String = text.chars().filter(|c| !matches!(c, ' ' | '\t' | '\n' | '\x0c' | '\r')).collect();
    if data.len().is_multiple_of(4) {
        for _ in 0..2 {
            if data.ends_with('=') {
                data.pop();
            }
        }
    }
    data.len() % 4 != 1 && data.chars().all(|c| c.is_ascii_alphanumeric() || c == '+' || c == '/')
}

/// StringToBigInt: a decimal, `0x`, `0o` or `0b` integer, surrounding white space allowed.
fn parses_as_bigint(text: &str) -> bool {
    let text = text.trim();
    let lower = text.to_ascii_lowercase();
    let digits = |s: &str, radix: u32| !s.is_empty() && s.chars().all(|c| c.is_digit(radix));
    match lower.get(..2) {
        Some("0x") => digits(&lower[2..], 16),
        Some("0o") => digits(&lower[2..], 8),
        Some("0b") => digits(&lower[2..], 2),
        _ => text.is_empty() || digits(text, 10),
    }
}

/// An absolute URL needs a scheme: a letter, then letters, digits, `+`, `-` or `.`, then `:`.
fn parses_as_url(text: &str) -> bool {
    let Some((scheme, _)) = text.split_once(':') else { return false };
    let mut chars = scheme.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic()) && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
}

fn rejects_text(call: &str, input: &str) -> bool {
    let name = call.split('(').next().unwrap();
    match name {
        "decodeURIComponent" | "decodeURI" => !decodes_as_uri(input),
        "atob" => !decodes_as_base64(input),
        "BigInt" => !parses_as_bigint(input),
        "new URL" => !parses_as_url(input),
        _ => panic!("no parser known for `{call}`"),
    }
}

/// Which part of `text.split(sep)` the source line reads.
enum Part {
    Index(usize),
    Last,
}

fn part_read(line: &str) -> Part {
    if line.contains(".pop()") || line.contains(".at(-1)") {
        return Part::Last;
    }
    if let Some((_, after)) = line.split_once(")[") {
        return Part::Index(after.split(']').next().unwrap().parse().unwrap());
    }
    // `const [, value] = text.split(sep)`: the position in the pattern.
    let pattern = line.split_once('[').and_then(|(_, rest)| rest.split_once(']')).map(|(p, _)| p).unwrap();
    let position = pattern.split(',').position(|name| !name.trim().is_empty()).unwrap();
    Part::Index(position)
}

/// The part means "the rest after the separator"; it is not when the separator does not occur
/// exactly once.
fn split_loses(line: &str, sep: &str, input: &str) -> bool {
    let parts: Vec<&str> = input.split(sep).collect();
    let read = match part_read(line) {
        Part::Index(k) => parts.get(k).copied(),
        Part::Last => parts.last().copied(),
    };
    let meant = input.split_once(sep).map(|(_, rest)| rest);
    read != meant
}

/// Properties every plain object finds on `Object.prototype`.
const OBJECT_PROTOTYPE: &[&str] = &[
    "constructor",
    "__proto__",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toString",
    "toLocaleString",
    "valueOf",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

fn falsy(literal: &str) -> bool {
    matches!(literal, "null" | "undefined" | "0" | "-0" | "0n" | "''" | "\"\"" | "false" | "NaN")
}

/// Whether `input` makes the code the finding names fail as its message says.
fn breaks(rule: &str, message: &str, line: &str, input: &str) -> bool {
    match rule {
        "numeric-contract-violation" => rejects_number(quoted(message, 2), number(input)),
        "partial-function-on-external-text" => rejects_text(quoted(message, 0), input),
        "lossy-split-index" => split_loses(line, quoted(message, 1), input),
        "prototype-chain-lookup" => quoted(message, 0).contains('[') && OBJECT_PROTOTYPE.contains(&input),
        "falsy-caught-value" => input.strip_prefix("throw ").is_some_and(falsy),
        // `typeof null === 'object'`, and reading a member of `null` throws.
        "nullable-guard-gap-on-any" => input == "null",
        _ => panic!("{rule} prints no counterexample"),
    }
}

#[test]
fn every_printed_counterexample_breaks_the_code() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let root = TempDir::new().unwrap();
    for rule in WITNESSED {
        let dir = root.path().join(rule);
        fs::create_dir_all(&dir).unwrap();
        copy_cases(&corpus.join(rule).join("tp"), &dir);
    }
    let (_, report) = json(root.path(), &[".", "--fail-on", "none"]);
    let mut checked = std::collections::BTreeMap::<&str, usize>::new();
    for finding in report["findings"].as_array().unwrap() {
        let rule = finding["rule"].as_str().unwrap();
        let Some(rule) = WITNESSED.iter().copied().find(|r| *r == rule) else { continue };
        let message = finding["message"].as_str().unwrap();
        let input = counterexample(message).unwrap_or_else(|| panic!("{rule} printed no counterexample: {message}"));
        let source = fs::read_to_string(root.path().join(finding["path"].as_str().unwrap())).unwrap();
        let line = source.lines().nth(finding["span"]["line"].as_u64().unwrap() as usize - 1).unwrap();
        assert!(breaks(rule, message, line, input), "`{input}` does not break `{line}`: {message}");
        *checked.entry(rule).or_default() += 1;
    }
    for rule in WITNESSED {
        assert!(checked.contains_key(rule), "no {rule} counterexample was checked: {checked:?}");
    }
}

#[test]
fn the_evaluator_tells_a_breaking_input_from_a_harmless_one() {
    assert!(rejects_number("' '.repeat(n)", -1.0) && !rejects_number("' '.repeat(n)", 0.0));
    assert!(rejects_number("process.kill(pid)", f64::NAN) && !rejects_number("process.kill(pid)", 42.0));
    assert!(rejects_text("decodeURIComponent(s)", "%") && !rejects_text("decodeURIComponent(s)", "%20"));
    assert!(rejects_text("atob(s)", "%") && !rejects_text("atob(s)", "YQ=="));
    assert!(rejects_text("new URL(s)", "/a") && !rejects_text("new URL(s)", "https://a.b/"));
    assert!(split_loses("s.split('#')[1]", "#", "#a#b") && !split_loses("s.split('#')[1]", "#", "#a"));
    assert!(split_loses("s.split('.').pop()", ".", "a") && !split_loses("s.split('.').pop()", ".", "a.b"));
    assert!(split_loses("const [, v] = s.split('=')", "=", "=a=b") && !split_loses("const [, v] = s.split('=')", "=", "k=v"));
    assert!(falsy("null") && !falsy("new Error()"));
}

fn findings_on(root: &Path, rule: &str) -> Vec<(String, u64)> {
    let (_, report) = json(root, &[".", "--fail-on", "none"]);
    let mut found: Vec<(String, u64)> = report["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["rule"] == rule)
        .map(|f| (f["path"].as_str().unwrap().to_string(), f["span"]["line"].as_u64().unwrap()))
        .collect();
    found.sort();
    found
}

/// A Node callback's first parameter is an argument the callee passes, `null` on success: not
/// a thrown value. A rejection handler on a promise nothing here made does receive one.
#[test]
fn a_callback_error_is_not_caught() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/read.ts",
        "import { readFile } from 'node:fs'\n\
         import { fetchReport } from 'report-client'\n\
         \n\
         export function read(path: string, done: (text: string) => void) {\n\
         \x20 readFile(path, 'utf8', (err, data) => {\n\
         \x20   if (err) {\n\
         \x20     console.error(err.message)\n\
         \x20     return\n\
         \x20   }\n\
         \x20   done(data)\n\
         \x20 })\n\
         }\n\
         \n\
         export function load(id: string) {\n\
         \x20 return fetchReport(id).catch((reason: unknown) => {\n\
         \x20   if (reason) {\n\
         \x20     return { failed: true }\n\
         \x20   }\n\
         \x20   return { failed: false }\n\
         \x20 })\n\
         }\n",
    );
    assert_eq!(findings_on(td.path(), "falsy-caught-value"), [("src/read.ts".to_string(), 16)]);
}

/// Appending to an array the caller handed over is how an accumulator works; deleting a field of
/// options the caller reads afterwards is not.
#[test]
fn an_accumulator_is_no_mutation() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/lib.ts",
        "export function gather(names: string[], extra: string) {\n\
         \x20 names.push(extra)\n\
         \x20 return names.length\n\
         }\n\
         \n\
         export function compile(source: string, options: { strict?: boolean; mode: string }) {\n\
         \x20 delete options.strict\n\
         \x20 return `${options.mode}:${source}`\n\
         }\n",
    );
    write(
        td.path(),
        "src/main.ts",
        "import { compile, gather } from './lib'\n\
         \n\
         export function main(source: string) {\n\
         \x20 const names: string[] = []\n\
         \x20 gather(names, source)\n\
         \x20 const options = { strict: true, mode: 'fast' }\n\
         \x20 const out = compile(source, options)\n\
         \x20 return [names.join(','), options.strict, out]\n\
         }\n",
    );
    assert_eq!(findings_on(td.path(), "aliased-input-mutation"), [("src/lib.ts".to_string(), 7)]);
}

/// `.slice().reverse()` and `[...xs].sort()` change a copy the function made; `.sort()` on the
/// parameter changes the caller's array.
#[test]
fn fresh_copies_are_no_mutation() {
    let td = TempDir::new().unwrap();
    write(
        td.path(),
        "src/lib.ts",
        "export function reversed(items: string[]) {\n\
         \x20 return items.slice().reverse()\n\
         }\n\
         \n\
         export function sorted(items: string[]) {\n\
         \x20 return [...items].sort()\n\
         }\n\
         \n\
         export function ordered(items: string[]) {\n\
         \x20 return items.sort()\n\
         }\n",
    );
    write(
        td.path(),
        "src/main.ts",
        "import { ordered, reversed, sorted } from './lib'\n\
         \n\
         export function main() {\n\
         \x20 const items = ['b', 'a', 'c']\n\
         \x20 const all = [reversed(items), sorted(items), ordered(items)]\n\
         \x20 return [items[0], all]\n\
         }\n",
    );
    assert_eq!(findings_on(td.path(), "aliased-input-mutation"), [("src/lib.ts".to_string(), 10)]);
}
