use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{ArgShape, Call, FileFacts, FileId, FileKind, Program, RepoPath, TypeDecl};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "phantom-option-member",
    summary: "An option member no call passes, or an optional type member code reads and nothing sets",
    help: "remove the member and the code that reads it; add it back when a caller sets it",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Sites or readers a finding lists.
pub(super) const WITNESSES: usize = 6;

/// Calls a function needs before a member none of them passes says more than that the function is new.
const MIN_SITES: usize = 2;

/// Calls whose result is text parsed into a value of whatever type the code names next to them;
/// `json<` is a JSON helper given the type: `readJson<PackageJson>(path)`.
const PARSES: &[&str] = &[
    "json<",
    "Json<",
    "JSON.parse(",
    "JSON5.parse(",
    "json5.parse(",
    "yaml.parse(",
    "YAML.parse(",
    "yaml.load(",
    "YAML.load(",
    "toml.parse(",
    "TOML.parse(",
    ".json()",
];

fn run(program: &Program, out: &mut Vec<Finding>) {
    let unpassed = unpassed_options(program, out);
    unset_members(program, &unpassed, out);
}

/// A member of a destructured options parameter, or a `p.m ?? e` member, of a closed function whose
/// every call passes nothing there or an object literal without that key. Returns the members it reports.
fn unpassed_options<'p>(program: &'p Program, out: &mut Vec<Finding>) -> BTreeSet<&'p str> {
    let mut unpassed = BTreeSet::new();
    for (id, &(file, index)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source || !program.frontier.closed.get(id).copied().unwrap_or(false) {
            continue;
        }
        let mut sites: Vec<(&RepoPath, &Call)> = program.demand.callers.get(id).map_or_else(Vec::new, |callers| {
            callers.iter().map(|&(caller, call)| (program.function_path(caller), &program.function(caller).calls[call])).collect()
        });
        if sites.len() < MIN_SITES || sites.iter().any(|(_, call)| call.spreads) {
            continue;
        }
        sites.sort_by_key(|(path, call)| (*path, call.span.start));
        let function = &facts.functions[index];
        for (position, param) in function.params.iter().enumerate().filter(|(_, p)| !p.rest) {
            let shapes: Vec<Option<&ArgShape>> = sites.iter().map(|(_, call)| call.shapes.get(position)).collect();
            let closed = shapes.iter().all(|s| matches!(s, None | Some(ArgShape::Undefined | ArgShape::Object { open: false, .. })));
            // When no call passes an object, the parameter itself is what nobody passes.
            if !closed || !shapes.iter().any(|s| matches!(s, Some(ArgShape::Object { .. }))) {
                continue;
            }
            let passed: BTreeSet<&str> = shapes
                .iter()
                .filter_map(|s| match s {
                    Some(ArgShape::Object { keys, .. }) => Some(keys.iter().map(String::as_str)),
                    _ => None,
                })
                .flatten()
                .collect();
            let destructured = param.members.iter().map(|m| (m.name.as_str(), m.span));
            let bagged = facts.seams.deps_bags.iter().filter(|b| b.function == index && param.name.as_deref() == Some(b.param.as_str()));
            let mut reported = BTreeSet::new();
            for (member, span) in destructured.chain(bagged.map(|b| (b.member.as_str(), b.span))) {
                if passed.contains(member) || !reported.insert(member) {
                    continue;
                }
                let message = format!("no call of `{}` passes `{member}` ({} calls)", function.label(), sites.len());
                let subject = format!("{}.{member}", function.label());
                let mut finding = Finding::new(&RULE, &facts.path, span, &function.anchor, &subject, message);
                finding.measure = sites.len() as u32;
                for ((path, call), shape) in sites.iter().zip(&shapes).take(WITNESSES) {
                    finding.witness.push(Witness { path: (*path).clone(), span: call.span, note: passes(*shape) });
                }
                out.push(finding);
                unpassed.insert(member);
            }
        }
    }
    unpassed
}

fn passes(shape: Option<&ArgShape>) -> String {
    match shape {
        Some(ArgShape::Object { keys, .. }) if keys.is_empty() => "passes `{}`".to_string(),
        Some(ArgShape::Object { keys, .. }) => format!("passes `{{ {} }}`", keys.join(", ")),
        Some(ArgShape::Undefined) => "passes `undefined`".to_string(),
        _ => "passes nothing there".to_string(),
    }
}

/// An optional member of a closed type that some code reads and no code writes, by name. A member
/// `unpassed_options` reported is the same finding seen from the type.
fn unset_members(program: &Program, unpassed: &BTreeSet<&str>, out: &mut Vec<Finding>) {
    let set: BTreeSet<&str> =
        program.files.iter().flat_map(|f| f.names.written.iter().chain(&f.names.quoted)).map(String::as_str).collect();
    let mut candidates = Vec::new();
    for &(file, index) in &program.frontier.closed_types {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let decl = &facts.types[index];
        for field in decl.fields.iter().filter(|f| f.optional && !set.contains(f.name.as_str()) && !unpassed.contains(f.name.as_str())) {
            let readers: Vec<FileId> = (0..program.files.len()).filter(|&f| has(&program.files[f].names.read, &field.name)).collect();
            if !readers.is_empty() {
                candidates.push((file, decl, field, readers));
            }
        }
    }
    if candidates.is_empty() {
        return;
    }
    let parsed = parsed_types(program, &candidates.iter().map(|(_, decl, _, _)| decl.name.as_str()).collect());
    let external = open_param_types(program);
    for (file, decl, field, readers) in candidates {
        if parsed.contains(decl.name.as_str()) || external.contains(decl.name.as_str()) {
            continue;
        }
        let facts = &program.files[file];
        let message = format!("`{}.{}` is optional and read, but nothing sets it", decl.name, field.name);
        let subject = format!("{}.{}", decl.name, field.name);
        let mut finding = Finding::new(&RULE, &facts.path, field.span, &decl.anchor, &subject, message);
        finding.measure = readers.len() as u32;
        finding.witness = uses(program, &readers, (file, decl), &field.name, "read here");
        out.push(finding);
    }
}

/// Whether a sorted name list holds `name`.
pub(super) fn has(names: &[String], name: &str) -> bool {
    names.binary_search_by(|n| n.as_str().cmp(name)).is_ok()
}

/// Of `names`, the types that a parse call's line, or one of the three after it, names: the parser
/// sets their members.
fn parsed_types<'n>(program: &Program, names: &BTreeSet<&'n str>) -> BTreeSet<&'n str> {
    let mut out = BTreeSet::new();
    for facts in &program.files {
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let lines: Vec<&str> = text.lines().collect();
        for (at, _) in lines.iter().enumerate().filter(|(_, l)| PARSES.iter().any(|p| l.contains(p))) {
            for line in &lines[at..lines.len().min(at + 4)] {
                out.extend(names.iter().filter(|n| word_at(line, n, 0).is_some()));
            }
        }
    }
    out
}

/// The type names in the parameter annotations of open functions: a root's export, a callback.
/// Their callers may be outside the program, and set the members there.
fn open_param_types(program: &Program) -> BTreeSet<&str> {
    let open = (0..program.calls.functions.len()).filter(|&id| !program.frontier.closed.get(id).copied().unwrap_or(false));
    let types = open.flat_map(|id| program.function(id).params.iter().filter_map(|p| p.type_text.as_deref()));
    types.flat_map(|t| t.split(|c: char| !is_ident(c))).filter(|w| !w.is_empty()).collect()
}

/// One witness per file, the declaring file first, at the first line outside `decl` and outside
/// comments that names `name`.
pub(super) fn uses(program: &Program, files: &[FileId], (declared_in, decl): (FileId, &TypeDecl), name: &str, note: &str) -> Vec<Witness> {
    let mut out = Vec::new();
    let ordered = files.iter().filter(|&&f| f == declared_in).chain(files.iter().filter(|&&f| f != declared_in));
    for &file in ordered.take(WITNESSES) {
        let facts: &FileFacts = &program.files[file];
        let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
        let mut from = 0;
        let found = loop {
            let Some(at) = word_at(text, name, from) else { break None };
            from = at + name.len();
            let line_start = text[..at].rfind('\n').map_or(0, |n| n + 1);
            let line = text[line_start..].trim_start();
            let in_decl = file == declared_in && decl.span.start as usize <= at && at < decl.span.end as usize;
            if !in_decl && !line.starts_with("//") && !line.starts_with('*') && !line.starts_with("/*") {
                break Some(at);
            }
        };
        let span = found.map_or(Span { start: 0, end: 0, line: 1, column: 1 }, |at| {
            let line = text[..at].matches('\n').count() as u32 + 1;
            let column = text[..at].rsplit('\n').next().map_or(0, |s| s.chars().count()) as u32 + 1;
            Span { start: at as u32, end: (at + name.len()) as u32, line, column }
        });
        out.push(Witness { path: facts.path.clone(), span, note: note.to_string() });
    }
    out
}

/// The first offset at or after `from` where `name` stands as a whole word.
fn word_at(text: &str, name: &str, from: usize) -> Option<usize> {
    text[from..].match_indices(name).map(|(at, _)| from + at).find(|&at| {
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        !before.is_some_and(is_ident) && !after.is_some_and(is_ident)
    })
}

fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '$'
}

#[cfg(test)]
pub(super) mod tests {
    use crate::config::{Filters, Policy};
    use crate::finding::{Finding, Span};
    use crate::model::{ArgShape, FileKind, PatternMember, Program, TypeKind};
    use crate::snapshot::Snapshot;

    /// The program of `files`, with the Frontier and Demand W8 builds for it: every function,
    /// interface and object alias closed, every resolved call a site.
    pub(in crate::rules) fn program(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let mut program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let functions = program.calls.functions.len();
        program.frontier.closed = vec![true; functions];
        for (file, facts) in program.files.iter().enumerate() {
            let types = facts.types.iter().enumerate().filter(|(_, t)| !matches!(t.kind, TypeKind::Class { .. }));
            program.frontier.closed_types.extend(types.map(|(index, _)| (file, index)));
        }
        program.demand.callers = vec![Vec::new(); functions];
        for (caller, targets) in program.calls.targets.iter().enumerate() {
            for (call, target) in targets.iter().enumerate() {
                if let Some(target) = target {
                    program.demand.callers[*target].push((caller, call));
                }
            }
        }
        program
    }

    /// `run`'s findings, as `path:line message`.
    pub(in crate::rules) fn report(program: &Program, run: fn(&Program, &mut Vec<Finding>)) -> Vec<String> {
        let mut out = Vec::new();
        run(program, &mut out);
        out.iter().map(|f| format!("{}:{} {}", f.path, f.span.line, f.message)).collect()
    }

    /// Opens the type named `name`, as W8 does for one a root exposes.
    pub(in crate::rules) fn open_type(program: &mut Program, name: &str) {
        let files = &program.files;
        program.frontier.closed_types.retain(|&(file, index)| files[file].types[index].name != name);
    }

    fn function(program: &Program, name: &str) -> usize {
        let id = (0..program.calls.functions.len()).find(|&id| program.function(id).name.as_deref() == Some(name));
        id.unwrap_or_else(|| panic!("no function `{name}`"))
    }

    /// What each call of `callee` passes, in path and source order: W8's argument shapes.
    fn pass(program: &mut Program, callee: &str, sites: &[&[ArgShape]]) {
        let target = function(program, callee);
        let mut callers = program.demand.callers[target].clone();
        callers.sort_by_key(|&(caller, call)| (program.function_path(caller).clone(), program.function(caller).calls[call].span.start));
        assert_eq!(callers.len(), sites.len(), "calls of `{callee}`");
        for ((caller, call), shapes) in callers.into_iter().zip(sites) {
            let (file, index) = program.calls.functions[caller];
            program.files[file].functions[index].calls[call].shapes = shapes.to_vec();
        }
    }

    /// The members `function`'s parameter at `position` destructures, each on `line`: W8's pattern members.
    fn destructure(program: &mut Program, name: &str, position: usize, members: &[&str], line: u32) {
        let (file, index) = program.calls.functions[function(program, name)];
        let span = Span { start: 0, end: 0, line, column: 1 };
        let members = members.iter().map(|m| PatternMember { name: m.to_string(), defaulted: true, span }).collect();
        program.files[file].functions[index].params[position].members = members;
    }

    fn object(keys: &[&str]) -> ArgShape {
        ArgShape::Object { keys: keys.iter().map(|k| k.to_string()).collect(), open: false }
    }

    const LOG: &str = "export interface LogOptions { level?: string; color?: boolean }\n\
        export function log(text: string, { level = 'info', color = false }: LogOptions = {}) {\n  return color ? `[${level}] ${text}` : text\n}\n";
    const APP: &str = "import { log } from './log'\n\
        export function a() { return log('a', { level: 'warn' }) }\nexport function b() { return log('b', {}) }\nexport function c() { return log('c') }\n";

    /// `log` called from `app.ts`, with `LogOptions` open so only part (a) can see `color`.
    fn logged(sites: &[&[ArgShape]]) -> Program {
        let mut program = program(&[("src/log.ts", LOG), ("src/app.ts", APP)]);
        open_type(&mut program, "LogOptions");
        destructure(&mut program, "log", 1, &["level", "color"], 2);
        pass(&mut program, "log", sites);
        program
    }

    const STAMP: &str = "export function stamp(name: string, deps?: { now?: () => number; tz?: string }) {\n\
        const now = deps?.now ?? Date.now\n  const tz = deps?.tz ?? Intl.DateTimeFormat().resolvedOptions().timeZone\n  return `${name}@${now()}${tz}`\n}\n\
        export function x() { return stamp('x', { tz: 'UTC' }) }\nexport function y() { return stamp('y') }\n";

    #[test]
    fn reports_a_destructured_option_no_call_passes() {
        let literal = ArgShape::Literal("'a'".to_string());
        let program = logged(&[&[literal.clone(), object(&["level"])], &[literal.clone(), object(&[])], &[literal]]);
        assert_eq!(report(&program, super::run), ["src/log.ts:2 no call of `log` passes `color` (3 calls)"]);
        let mut out = Vec::new();
        super::run(&program, &mut out);
        let witness: Vec<String> = out[0].witness.iter().map(|w| format!("{}:{} {}", w.path, w.span.line, w.note)).collect();
        assert_eq!(witness, ["src/app.ts:2 passes `{ level }`", "src/app.ts:3 passes `{}`", "src/app.ts:4 passes nothing there"]);
        assert_eq!(out[0].measure, 3);
    }

    #[test]
    fn reports_a_defaulted_member_of_an_optional_parameter_no_call_passes() {
        let mut program = program(&[("src/stamp.ts", STAMP)]);
        let name = ArgShape::Literal("'x'".to_string());
        pass(&mut program, "stamp", &[&[name.clone(), object(&["tz"])], &[name]]);
        assert_eq!(report(&program, super::run), ["src/stamp.ts:2 no call of `stamp` passes `now` (2 calls)"]);
    }

    #[test]
    fn a_call_that_passes_the_member_or_an_unknown_value_keeps_it() {
        let text = ArgShape::Literal("'a'".to_string());
        for third in
            [object(&["color"]), ArgShape::Other, ArgShape::Object { keys: vec![], open: true }, ArgShape::Literal("1".to_string())]
        {
            let program = logged(&[&[text.clone(), object(&["level"])], &[text.clone(), object(&[])], &[text.clone(), third.clone()]]);
            assert_eq!(report(&program, super::run), Vec::<String>::new(), "{third:?}");
        }
    }

    #[test]
    fn needs_two_calls_an_object_at_the_position_and_no_spread() {
        let text = ArgShape::Literal("'a'".to_string());
        // Only `undefined` and nothing: the parameter is what no call passes, a `speculative-option`.
        let program = logged(&[&[text.clone(), ArgShape::Undefined], std::slice::from_ref(&text), std::slice::from_ref(&text)]);
        assert_eq!(report(&program, super::run), Vec::<String>::new());
        let mut program = logged(&[&[text.clone(), object(&[])], &[text.clone(), object(&[])], &[text.clone(), object(&[])]]);
        let (file, index) = program.calls.functions[function(&program, "c")];
        program.files[file].functions[index].calls[0].spreads = true;
        assert_eq!(report(&program, super::run), Vec::<String>::new());
        let mut program = program_with_one_call();
        open_type(&mut program, "LogOptions");
        destructure(&mut program, "log", 1, &["level", "color"], 2);
        pass(&mut program, "log", &[&[text, object(&[])]]);
        assert_eq!(report(&program, super::run), Vec::<String>::new());
    }

    fn program_with_one_call() -> Program {
        program(&[("src/log.ts", LOG), ("src/app.ts", "import { log } from './log'\nexport function a() { return log('a', {}) }\n")])
    }

    #[test]
    fn skips_an_open_function_and_one_a_test_file_declares() {
        let text = ArgShape::Literal("'a'".to_string());
        let sites: &[&[ArgShape]] = &[&[text.clone(), object(&[])], &[text.clone(), object(&[])], &[text]];
        let mut open = logged(sites);
        let log = function(&open, "log");
        open.frontier.closed[log] = false;
        assert_eq!(report(&open, super::run), Vec::<String>::new());
        let mut program = program(&[("src/log.test.ts", LOG), ("src/app.ts", &APP.replace("'./log'", "'./log.test'"))]);
        open_type(&mut program, "LogOptions");
        assert_eq!(program.files[program.files.iter().position(|f| f.path.as_str() == "src/log.test.ts").unwrap()].kind, FileKind::Test);
        destructure(&mut program, "log", 1, &["level", "color"], 2);
        pass(&mut program, "log", sites);
        assert_eq!(report(&program, super::run), Vec::<String>::new());
    }

    const RUN: &str = "export interface RunOptions { dir: string; dryRun?: boolean; verbose: boolean }\n\
        export function run(options: RunOptions) {\n  if (options.dryRun || options.verbose) return 'dry'\n  return options.dir\n}\n\
        export function main() { return run({ dir: '.', verbose: false }) }\n";

    #[test]
    fn reports_an_optional_member_code_reads_and_nothing_sets() {
        // `verbose` is required: the type checker already makes every caller set it.
        let program = program(&[("src/run.ts", &RUN.replace(", verbose: false", ""))]);
        assert_eq!(report(&program, super::run), ["src/run.ts:1 `RunOptions.dryRun` is optional and read, but nothing sets it"]);
        let mut out = Vec::new();
        super::run(&program, &mut out);
        assert_eq!(
            format!("{}:{} {}", out[0].witness[0].path, out[0].witness[0].span.line, out[0].witness[0].note),
            "src/run.ts:3 read here"
        );
    }

    #[test]
    fn a_write_or_a_quote_anywhere_sets_the_member() {
        for (path, text) in [
            ("src/cli.ts", "import { run } from './run'\nexport const dry = () => run({ dir: '.', verbose: false, dryRun: true })\n"),
            ("src/cli.ts", "export const set = (o: { dryRun?: boolean }) => { o.dryRun = true }\n"),
            ("src/cli.ts", "export const flags = ['dryRun', 'verbose']\n"),
            ("src/cli.test.ts", "import { test } from 'vitest'\ntest('dry', () => ({ dryRun: true }))\n"),
        ] {
            assert_eq!(report(&program(&[("src/run.ts", RUN), (path, text)]), super::run), Vec::<String>::new(), "{text}");
        }
    }

    #[test]
    fn skips_a_type_parse_calls_fill_or_an_open_function_takes() {
        for load in [
            "import type { RunOptions } from './run'\nexport const load = (t: string) => JSON.parse(t) as RunOptions\n",
            "import type { RunOptions } from './run'\nexport async function load(r: Response) {\n  const options = (await r.json()) as\n    RunOptions\n  return options\n}\n",
            "import type { RunOptions } from './run'\nimport { readJson } from './json'\nexport const load = () => readJson<RunOptions>('run.json')\n",
        ] {
            assert_eq!(report(&program(&[("src/run.ts", RUN), ("src/load.ts", load)]), super::run), Vec::<String>::new(), "{load}");
        }
        // A root's export or a callback: W8 leaves it open, and its callers outside the program set the members.
        let mut exported = program(&[("src/run.ts", RUN)]);
        let run = function(&exported, "run");
        exported.frontier.closed[run] = false;
        assert_eq!(report(&exported, super::run), Vec::<String>::new());
    }

    #[test]
    fn skips_an_open_type_and_one_a_test_file_declares() {
        let mut open = program(&[("src/run.ts", RUN)]);
        open_type(&mut open, "RunOptions");
        assert_eq!(report(&open, super::run), Vec::<String>::new());
        let test = RUN.replace("export function main", "import { test } from 'vitest'\ntest('main', () => main())\nexport function main");
        assert_eq!(report(&program(&[("src/run.test.ts", &test)]), super::run), Vec::<String>::new());
    }

    #[test]
    fn reports_a_member_once_when_both_parts_see_it() {
        let text = ArgShape::Literal("'a'".to_string());
        let mut program = program(&[("src/log.ts", LOG), ("src/app.ts", APP)]);
        destructure(&mut program, "log", 1, &["level", "color"], 2);
        let sites: &[&[ArgShape]] = &[&[text.clone(), object(&["level"])], &[text.clone(), object(&[])], &[text]];
        pass(&mut program, "log", sites);
        assert_eq!(report(&program, super::run), ["src/log.ts:2 no call of `log` passes `color` (3 calls)"]);
        // Without part (a)'s sites, part (b) sees the same member from its type.
        let mut type_only = program;
        let log = function(&type_only, "log");
        type_only.demand.callers[log].clear();
        assert_eq!(report(&type_only, super::run), ["src/log.ts:1 `LogOptions.color` is optional and read, but nothing sets it"]);
    }
}
