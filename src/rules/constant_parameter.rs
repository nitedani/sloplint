//! `getConfigDefinedAt('Config', …)` at every one of ten calls: a parameter the program never
//! varies, so the value belongs inside the function.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{ArgShape, FileKind, FunctionId, Program};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "constant-parameter",
    summary: "A parameter that each of three or more calls passes the same literal",
    help: "drop the parameter and use the value inside the function",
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

const MIN_SITES: usize = 3;
const WITNESSES: usize = 6;

/// A parameter of `function` that every call passes as `literal`.
struct Constant<'p> {
    function: FunctionId,
    name: String,
    literal: &'p str,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for Constant { function: id, name, literal } in constants(program) {
        let function = program.function(id);
        let sites = &program.demand.callers[id];
        let message = format!("all {} calls pass `{literal}` as `{name}`", sites.len());
        let mut finding = super::at_function(&RULE, program, id, message);
        finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", function.content).as_bytes());
        finding.measure = sites.len() as u32;
        finding.witness = sites
            .iter()
            .take(WITNESSES)
            .map(|(caller, call)| Witness {
                path: program.function_path(*caller).clone(),
                span: program.function(*caller).calls[*call].span,
                note: format!("passes `{literal}`"),
            })
            .collect();
        out.push(finding);
    }
}

fn constants(program: &Program) -> Vec<Constant<'_>> {
    let mut out = Vec::new();
    for id in 0..program.calls.functions.len() {
        let function = program.function(id);
        let sites = &program.demand.callers[id];
        // An assertion's message or flag is the point of each call, not a fixed setting.
        let asserts = function.name.as_deref().is_some_and(|n| n.starts_with("assert") || n.starts_with("expect") || n == "invariant");
        if !reportable(program, id) || sites.len() < MIN_SITES || asserts {
            continue;
        }
        let shape = |(caller, call): &(FunctionId, usize), position: usize| program.function(*caller).calls[*call].shapes.get(position);
        for (position, param) in function.params.iter().enumerate().filter(|(_, p)| !p.rest) {
            let Some(ArgShape::Literal(literal)) = shape(&sites[0], position) else { continue };
            if !sites.iter().all(|site| shape(site, position) == Some(&ArgShape::Literal(literal.clone()))) {
                continue;
            }
            if matches!(literal.as_str(), "true" | "false") && most_in_one_package(program, sites) < MIN_SITES {
                continue;
            }
            let name = param.name.clone().unwrap_or_else(|| format!("parameter {}", position + 1));
            out.push(Constant { function: id, name, literal });
        }
    }
    out
}

/// A closed function of production code that only calls reach.
fn reportable(program: &Program, id: FunctionId) -> bool {
    let file = program.calls.functions[id].0;
    program.frontier.closed[id] && program.files[file].kind == FileKind::Source && program.demand.renders[id].is_empty()
}

/// The most calls one package makes: a flag a few packages each pass once is still a choice.
fn most_in_one_package(program: &Program, sites: &[(FunctionId, usize)]) -> usize {
    let mut per_package: BTreeMap<Option<&str>, usize> = BTreeMap::new();
    for (caller, _) in sites {
        *per_package.entry(program.workspace.package_of(program.function_path(*caller)).map(|p| p.dir.as_str())).or_default() += 1;
    }
    per_package.into_values().max().unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::program;
    use crate::snapshot::Snapshot;

    const APP: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true }"#);

    /// `function: parameter = literal` for each parameter every call passes the same literal.
    fn constants(files: &[(&str, &str)]) -> Vec<String> {
        let snapshot = Snapshot::from_texts(files);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let program = &analysis.program;
        let label = |c: &super::Constant| format!("{}: {} = {}", program.function(c.function).label(), c.name, c.literal);
        super::constants(program).iter().map(label).collect()
    }

    const DEFINED_AT: (&str, &str) =
        ("src/defined.ts", "export function definedAt(kind: string, name: string) {\n  return `${kind}.${name}`\n}\n");
    const A: (&str, &str) = (
        "src/a.ts",
        "import { definedAt } from './defined'\nexport function a() {\n  return [definedAt('Config', 'a'), definedAt('Config', 'b')]\n}\n",
    );
    const INDEX: (&str, &str) = ("src/index.ts", "import { a } from './a'\nimport { b } from './b'\na()\nb()\n");

    #[test]
    fn a_literal_every_call_across_files_passes() {
        let b = ("src/b.ts", "import { definedAt } from './defined'\nexport function b() {\n  return definedAt('Config', 'c')\n}\n");
        assert_eq!(constants(&[APP, DEFINED_AT, A, b, INDEX]), ["definedAt: kind = 'Config'"]);
    }

    #[test]
    fn one_call_with_another_value_keeps_the_parameter() {
        let b = ("src/b.ts", "export function b() {}\n");
        let test = ("src/defined.test.ts", "import { definedAt } from './defined'\ntest('x', () => {\n  definedAt('Hook', 'c')\n})\n");
        assert!(constants(&[APP, DEFINED_AT, A, b, test, INDEX]).is_empty());
    }

    #[test]
    fn assertions_and_flags_spread_over_packages_are_kept() {
        let checks = |name: &str| {
            let calls = format!("  {name}(false, 'a')\n  {name}(false, 'b')\n  {name}(false, 'c')\n");
            format!(
                "function {name}(ok: boolean, message: string) {{\n  if (!ok) console.info(message)\n}}\nexport function run() {{\n{calls}}}\n"
            )
        };
        let (assert, check) = (checks("assertInfo"), checks("checkInfo"));
        let flag = "export function render(name: string, strict: boolean) {\n  return strict ? name : ''\n}\n";
        let caller = |a: &str, b: &str| {
            format!(
                "import {{ render }} from '../../core/src/flag'\nexport function show() {{\n  return [render('{a}', true), render('{b}', true)]\n}}\n"
            )
        };
        let manifest = |name: &str| format!(r#"{{ "name": "{name}", "private": true }}"#);
        let (core, app, web) = (manifest("core"), manifest("app"), manifest("web"));
        let (one, two) = (caller("a", "b"), caller("c", "d"));
        let index = "import { run as a } from './assert'\nimport { run as c } from './check'\na()\nc()\n";
        let entry = "import { show } from './show'\nshow()\n";
        let files = [
            ("packages/core/package.json", core.as_str()),
            ("packages/core/src/assert.ts", assert.as_str()),
            ("packages/core/src/check.ts", check.as_str()),
            ("packages/core/src/flag.ts", flag),
            ("packages/core/src/index.ts", index),
            ("packages/app/package.json", app.as_str()),
            ("packages/app/src/show.ts", one.as_str()),
            ("packages/app/src/index.ts", entry),
            ("packages/web/package.json", web.as_str()),
            ("packages/web/src/show.ts", two.as_str()),
            ("packages/web/src/index.ts", entry),
        ];
        assert_eq!(constants(&files), ["checkInfo: ok = false"]);
    }
}
