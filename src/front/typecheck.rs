//! The type-aware rules: one snapshot type-checked in process by tsrs, a Rust port of TypeScript 7.1.
//!
//! tsrs reads the snapshot's own texts through `source_overrides`, so a base and a head are each
//! checked as committed; only what the snapshot lacks, such as `node_modules`, comes from disk, and
//! the TypeScript `lib.*.d.ts` files are bundled in the binary. `engine::run` takes no file system of
//! ours, so a path a snapshot lacks but the disk has, such as a file only the worktree adds, can
//! still join that snapshot's program through a tsconfig `include` glob or an import.

use super::local::LineIndex;
use super::{fingerprint, narrowing};
use crate::config::Policy;
use crate::finding::{Finding, Level, MODULE_ANCHOR, RuleId, Witness};
use crate::model::{FileId, FileKind, Program, RepoPath, Resolution};
use crate::rules::{Category, Priority, RULES, Rule, Run};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_semantic::{AstNode, NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;
use tsrs_core::collections::OrderedMap;
use tsrs_core::json::{JsonMap, Value};
use tsrs_lint::engine::{self, Options};
use tsrs_lint::payload::{Config, ConfiguredRule, Payload};

macro_rules! type_rule {
    ($name:ident, $id:literal, [$($tsrs:literal),+], $level:ident, $priority:ident, $category:ident, $summary:literal, $help:literal $(, shadows: $shadows:expr)?) => {
        pub static $name: Rule = Rule {
            id: $id,
            summary: $summary,
            help: $help,
            default: [Level::$level; 2],
            priority: Priority::$priority,
            category: Category::$category,
            shadows: type_rule!(@shadows $($shadows)?),
            suppressible: true,
            max: None,
            run: Run::TypeAware(&[$($tsrs),+]),
            rewitness: None,
        };
    };
    (@shadows) => { &[] };
    (@shadows $shadows:expr) => { $shadows };
}

type_rule!(
    AWAIT_NON_PROMISE,
    "await-non-promise",
    ["await-thenable"],
    Warn,
    P3,
    Async,
    "`await` on a value whose type is not Promise-like",
    "drop the `await`, or await the promise the value was meant to be"
);
type_rule!(
    DUPLICATE_TYPE_CONSTITUENT,
    "duplicate-type-constituent",
    ["no-duplicate-type-constituents"],
    Warn,
    P4,
    Types,
    "A union or intersection that repeats a member",
    "remove the repeated member"
);
type_rule!(
    EXHAUSTIVE_UNION,
    "exhaustive-union",
    ["switch-exhaustiveness-check"],
    Warn,
    P2,
    Types,
    "A `switch` on a union or enum that misses some of its members",
    "add a `case` for each missing member, or a `default` that asserts `never`"
);
type_rule!(
    FLOATING_PROMISE,
    "floating-promise",
    ["no-floating-promises"],
    Warn,
    P1,
    Async,
    "A promise that is neither awaited, returned, voided nor caught",
    "await it, return it, or handle its rejection with `.catch`"
);
type_rule!(
    FOR_IN_ARRAY,
    "for-in-array",
    ["no-for-in-array"],
    Warn,
    P2,
    Correctness,
    "`for..in` over an array, which walks string keys and inherited properties",
    "use `for..of`, or `.entries()` when the index matters"
);
type_rule!(
    IMPLIED_EVAL,
    "implied-eval",
    ["no-implied-eval"],
    Error,
    P1,
    Correctness,
    "A string of code run by `setTimeout`, `setInterval` or `new Function`",
    "pass a function instead of a string of code"
);
type_rule!(
    MISUSED_PROMISE,
    "misused-promise",
    ["no-misused-promises"],
    Warn,
    P1,
    Async,
    "A promise used as a condition, or an async function where a void callback is expected",
    "await the promise first, or wrap the async callback so its rejection is handled"
);
type_rule!(
    OBJECT_TO_STRING,
    "object-to-string",
    ["no-base-to-string"],
    Warn,
    P2,
    Correctness,
    "An object without its own `toString()` turned into a string: `[object Object]`",
    "format the fields you mean, or give the type a `toString()`"
);
type_rule!(
    REDUNDANT_TYPE_CONSTITUENT,
    "redundant-type-constituent",
    ["no-redundant-type-constituents"],
    Warn,
    P3,
    Types,
    "A union or intersection member that another member already overrides: `string | any`, `unknown & T`",
    "remove the member that has no effect"
);
type_rule!(
    THROW_NON_ERROR,
    "throw-non-error",
    ["only-throw-error"],
    Warn,
    P3,
    Errors,
    "Throwing a value that is not an `Error`, so it carries no stack",
    "throw an `Error`, or a subclass of it"
);
type_rule!(
    UNBOUND_METHOD,
    "unbound-method",
    ["unbound-method"],
    Warn,
    P2,
    Correctness,
    "A class method that uses `this`, taken off its object without binding it",
    "call it as a method, bind it, or make it an arrow function property"
);
type_rule!(
    UNNECESSARY_CONDITION,
    "unnecessary-condition",
    ["no-unnecessary-condition"],
    Warn,
    P3,
    Types,
    "A condition, `?.` or `??` that the types prove is always the same",
    "remove the check, or fix the type that says it cannot happen"
);
type_rule!(
    UNNECESSARY_TYPE_ASSERTION,
    "unnecessary-type-assertion",
    ["no-unnecessary-type-assertion"],
    Warn,
    P4,
    Types,
    "An `as T` or `!` that does not change the expression's type",
    "remove the assertion"
);
type_rule!(
    UNSORTED_ARRAY_SORT,
    "unsorted-array-sort",
    ["require-array-sort-compare"],
    Warn,
    P2,
    Correctness,
    "`.sort()` without a comparator on an array that is not of strings, which sorts numbers as text",
    "pass a comparator such as `(a, b) => a - b`"
);

/// The repository root for a snapshot built in memory, which has no directory of its own.
const VIRTUAL_ROOT: &str = "/repo";

/// What a repository without a `tsconfig.json` is checked with; `noUncheckedIndexedAccess` keeps a
/// bounds check such as `if (items[0] === undefined)` from reading as an unnecessary condition.
const DEFAULT_OPTIONS: &str = r#"{"strict":true,"noUncheckedIndexedAccess":true,"target":"ESNext","module":"ESNext","moduleResolution":"bundler","jsx":"preserve","noEmit":true}"#;

/// The checker spreads one run over every core itself, so a base and a head take turns.
static CHECKER: Mutex<()> = Mutex::new(());

/// The checker's codes for a type it cannot find: a module, a package's types, a global, JSX.
const MISSING_TYPES: &[&str] =
    &["TS2304", "TS2305", "TS2307", "TS2503", "TS2580", "TS2582", "TS2591", "TS2593", "TS2688", "TS2724", "TS2792", "TS7016", "TS7026"];

/// The rules a missing type misleads: the checker reads it as `any`, which these take at face value.
static NEED_EVERY_TYPE: [&Rule; 6] = [
    &DUPLICATE_TYPE_CONSTITUENT,
    &IMPLIED_EVAL,
    &OBJECT_TO_STRING,
    &REDUNDANT_TYPE_CONSTITUENT,
    &UNNECESSARY_TYPE_ASSERTION,
    &UNSORTED_ARRAY_SORT,
];

/// Each type-aware rule's findings in the program's `Source` files, where the policy turns it on.
pub fn check(program: &Program, policy: &Policy) -> Result<Vec<Finding>, String> {
    let snapshot = &program.snapshot;
    let root = match snapshot.root.as_deref().and_then(|r| r.to_str()) {
        Some(root) => root.replace('\\', "/").trim_end_matches('/').to_string(),
        None => VIRTUAL_ROOT.to_string(),
    };
    // Every file is checked, for the types it cannot find; only `Source` files are linted.
    let mut configs: BTreeMap<Vec<&'static str>, Vec<String>> = BTreeMap::new();
    for facts in program.files.iter().filter(|f| f.parsed) {
        let profile = program.profile(&facts.path);
        let rules: Vec<&'static str> = RULES
            .iter()
            .filter_map(|rule| match rule.run {
                Run::TypeAware(names) if policy.level(RuleId::of(rule), &facts.path, profile) != Level::Off => Some(names),
                _ => None,
            })
            .flatten()
            .copied()
            .filter(|_| facts.kind == FileKind::Source)
            .collect();
        configs.entry(rules).or_default().push(format!("{root}/{}", facts.path));
    }
    if configs.keys().all(|rules| rules.is_empty()) {
        return Ok(Vec::new());
    }
    let mut source_overrides = OrderedMap::default();
    for (path, text) in snapshot.texts() {
        source_overrides.insert(format!("{root}/{path}"), text.to_string());
    }
    if !snapshot.paths().iter().any(|p| p.file_name() == "tsconfig.json") {
        source_overrides.insert(format!("{root}/tsconfig.json"), default_tsconfig(program));
    }
    let configs = configs
        .into_iter()
        .map(|(rules, file_paths)| Config {
            file_paths,
            rules: rules.into_iter().map(|name| ConfiguredRule { name: name.to_string(), options: options(name) }).collect(),
        })
        .collect();
    let payload = Payload { configs, source_overrides, report_syntactic: false, report_semantic: true };
    let frames = run(&payload, &root)?;
    findings(program, &root, &frames)
}

/// `while (true)` is how a loop that ends inside says so.
fn options(tsrs: &str) -> Value {
    match tsrs {
        "no-unnecessary-condition" => {
            Value::Object(JsonMap::from_iter([("allowConstantLoopConditions".into(), Value::String("only-allowed-literals".into()))]))
        }
        _ => Value::Null,
    }
}

/// A strict config that lists the snapshot's TypeScript files, so nothing else on disk joins them.
fn default_tsconfig(program: &Program) -> String {
    let files: Vec<&str> = program
        .snapshot
        .texts()
        .map(|(path, _)| path.as_str())
        .filter(|path| [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| path.ends_with(ext)))
        .collect();
    format!(r#"{{"compilerOptions":{DEFAULT_OPTIONS},"files":{}}}"#, serde_json::to_string(&files).expect("strings serialize"))
}

/// Runs the checker on a thread with the deep stack it recurses into, and returns its framed output.
fn run(payload: &Payload, root: &str) -> Result<Vec<u8>, String> {
    let _turn = CHECKER.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    tsrs_core::fast::set_enabled(true);
    let options = Options { suppress_program_diagnostics: true, ..Default::default() };
    std::thread::scope(|scope| {
        let checker = std::thread::Builder::new()
            .name("zeroslop-typecheck".into())
            .stack_size(512 << 20)
            .spawn_scoped(scope, || {
                let mut out = Vec::new();
                engine::run(payload, options, root, &mut out).map(|()| out)
            })
            .map_err(|e| format!("cannot start the type checker: {e}"))?;
        checker.join().map_err(|_| "the type checker crashed".to_string())?
    })
    .map_err(|e| format!("the type checker failed: {e}"))
}

#[derive(Deserialize)]
struct Frame {
    rule: Option<String>,
    file_path: Option<String>,
    range: Option<Range>,
    message: Message,
    #[serde(default)]
    labeled_ranges: Vec<Labeled>,
}

#[derive(Deserialize, Clone, Copy)]
struct Range {
    pos: u32,
    end: u32,
}

#[derive(Deserialize)]
struct Message {
    id: String,
    description: String,
}

/// What a rule says when it cannot judge a file whose config leaves `strictNullChecks` off, where
/// every type may hold `null`: none of its findings there are trusted.
const NO_STRICT_NULL_CHECKS: &str = "noStrictNullCheck";

#[derive(Deserialize)]
struct Labeled {
    label: String,
    range: Range,
}

#[derive(Deserialize)]
struct ErrorFrame {
    error: String,
}

/// Each frame is a little-endian `u32` length, a type byte (0 error, 1 diagnostic, 2 timing) and JSON.
fn decode(out: &[u8]) -> Result<Vec<Frame>, String> {
    let mut frames = Vec::new();
    let mut rest = out;
    while !rest.is_empty() {
        let (Some(length), Some(&kind)) = (rest.get(..4), rest.get(4)) else {
            return Err("the type checker wrote a truncated frame".to_string());
        };
        let length = u32::from_le_bytes(length.try_into().expect("four bytes")) as usize;
        let body = rest.get(5..5 + length).ok_or("the type checker wrote a truncated frame")?;
        rest = &rest[5 + length..];
        match kind {
            0 => {
                let error: ErrorFrame = serde_json::from_slice(body).map_err(|e| format!("unreadable type checker error: {e}"))?;
                return Err(error.error);
            }
            1 => frames.push(serde_json::from_slice(body).map_err(|e| format!("unreadable type checker diagnostic: {e}"))?),
            _ => {}
        }
    }
    Ok(frames)
}

/// Rule diagnostics as findings; the checker's own messages about the code's types are left to `tsc`.
fn findings(program: &Program, root: &str, out: &[u8]) -> Result<Vec<Finding>, String> {
    let mut missing = BTreeSet::new();
    let mut by_file: BTreeMap<RepoPath, Vec<(&'static Rule, Frame)>> = BTreeMap::new();
    for frame in decode(out)? {
        let Some(path) = frame.file_path.as_deref().and_then(|p| p.strip_prefix(root)?.strip_prefix('/')) else { continue };
        match frame.rule.as_deref().and_then(zeroslop_rule) {
            Some(rule) => by_file.entry(RepoPath::new(path)).or_default().push((rule, frame)),
            None if MISSING_TYPES.contains(&frame.message.id.as_str()) => _ = missing.insert(RepoPath::new(path)),
            None => {}
        }
    }
    let partial = partially_typed(program, &missing);
    let mut findings = Vec::new();
    for (path, mut frames) in by_file {
        let blind: Vec<&Rule> =
            frames.iter().filter(|(_, frame)| frame.message.id == NO_STRICT_NULL_CHECKS).map(|(rule, _)| *rule).collect();
        frames.retain(|(rule, _)| !blind.iter().any(|r| std::ptr::eq(*r, *rule)));
        if program.file(&path).is_some_and(|file| partial[file]) {
            frames.retain(|(rule, _)| !NEED_EVERY_TYPE.iter().any(|r| std::ptr::eq(*r, *rule)));
        }
        let Some(text) = program.snapshot.text(&path) else { continue };
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(text);
        for (rule, frame) in frames {
            let range = frame.range.unwrap_or(Range { pos: 0, end: 0 });
            let node = innermost(&semantic, range);
            if std::ptr::eq(rule, &UNNECESSARY_CONDITION) && node.is_some_and(|n| narrowing::blind_spot(&semantic, n, &frame.message.id)) {
                continue;
            }
            let (anchor, content) = match node {
                Some(node) => (fingerprint::anchor(&semantic, node), fingerprint::content(&semantic, node)),
                None => (MODULE_ANCHOR.to_string(), 0),
            };
            findings.push(Finding {
                rule: RuleId::of(rule),
                path: path.clone(),
                span: lines.span(range.pos, range.end),
                anchor,
                content,
                measure: 1,
                message: frame.message.description,
                witness: frame
                    .labeled_ranges
                    .into_iter()
                    .map(|l| Witness { path: path.clone(), span: lines.span(l.range.pos, l.range.end), note: l.label })
                    .collect(),
            });
        }
    }
    Ok(findings)
}

/// The files that read a type the checker could not find, in themselves or through their imports.
fn partially_typed(program: &Program, missing: &BTreeSet<RepoPath>) -> Vec<bool> {
    let mut importers: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
    for (file, resolutions) in program.resolutions.iter().enumerate() {
        for resolution in resolutions {
            if let Resolution::File(target) = resolution
                && let Some(target) = program.file(target)
            {
                importers[target].push(file);
            }
        }
    }
    let mut partial = vec![false; program.files.len()];
    let mut queue: Vec<FileId> = missing.iter().filter_map(|path| program.file(path)).collect();
    while let Some(file) = queue.pop() {
        if !std::mem::replace(&mut partial[file], true) {
            queue.extend(&importers[file]);
        }
    }
    partial
}

fn zeroslop_rule(tsrs: &str) -> Option<&'static Rule> {
    RULES.iter().copied().find(|rule| matches!(rule.run, Run::TypeAware(names) if names.contains(&tsrs)))
}

/// The innermost node around `range`: what the finding is keyed by, as every other rule's is.
fn innermost(semantic: &Semantic, range: Range) -> Option<NodeId> {
    let around = |n: &&AstNode| {
        let span = n.kind().span();
        span.start <= range.pos && range.end <= span.end
    };
    semantic.nodes().iter().filter(around).last().map(|n| n.id())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Filters;
    use crate::snapshot::Snapshot;

    fn rules_found(files: &[(&str, &str)]) -> Vec<(String, String, u32)> {
        let snapshot = Snapshot::from_texts(files);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let mut found: Vec<_> = analysis
            .findings
            .iter()
            .filter(|f| matches!(f.rule.rule().run, Run::TypeAware(_)))
            .map(|f| (f.rule.name().to_string(), f.path.to_string(), f.span.line))
            .collect();
        found.sort();
        found
    }

    #[test]
    fn checks_types_across_files_without_node_modules() {
        let found = rules_found(&[
            ("src/api.ts", "export async function save(): Promise<void> {}\nexport type Shape = 'circle' | 'square';\n"),
            (
                "src/main.ts",
                "import { save, type Shape } from './api';\nexport function area(s: Shape): number {\n  save();\n  switch (s) {\n    case 'circle': return 1;\n  }\n  return 0;\n}\n",
            ),
        ]);
        assert_eq!(
            found,
            [
                ("exhaustive-union".to_string(), "src/main.ts".to_string(), 4),
                ("floating-promise".to_string(), "src/main.ts".to_string(), 3)
            ]
        );
    }

    #[test]
    fn spans_are_byte_offsets_after_non_ascii_text() {
        let text = "// é ü 日本\nexport function f(x: string): string {\n  return x ?? 'é';\n}\n";
        let snapshot = Snapshot::from_texts(&[("a.ts", text)]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let finding = analysis.findings.iter().find(|f| f.rule.name() == "unnecessary-condition").expect("a finding");
        assert_eq!(&text[finding.span.start as usize..finding.span.end as usize], "x");
        assert_eq!((finding.span.line, finding.span.column), (3, 10));
    }

    #[test]
    fn a_rule_the_policy_turns_off_is_not_checked() {
        let snapshot = Snapshot::from_texts(&[("a.ts", "export async function f() {}\nf();\n")]);
        let ignore = ["floating-promise".to_string()];
        let filters = Filters { strict: false, only: &[], ignore: &ignore, allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        assert!(check(&analysis.program, &policy).unwrap().is_empty());
    }
}
