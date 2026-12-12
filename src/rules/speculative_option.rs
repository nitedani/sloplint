//! `function quotaBar(used, total, band?)` where none of its ten calls passes `band`: an option
//! every caller declines, kept for a caller that does not exist.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{ArgShape, FileKind, FunctionId, Program};

pub static RULE: Rule = Rule {
    id: "speculative-option",
    summary: "An option of a function that no call passes: a choice nobody makes",
    help: "remove the option and keep the behavior every caller gets; add it back when a caller needs it",
    profile: None,
    priority: Priority::P2,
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

/// An optional positional parameter of `function` that no call passes.
struct Unpassed {
    function: FunctionId,
    name: String,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for Unpassed { function: id, name } in unpassed(program) {
        let function = program.function(id);
        let sites = &program.demand.callers[id];
        let message = format!("0 of {} calls pass `{name}`, so every call gets what leaving it out does", sites.len());
        let mut finding = super::at_function(&RULE, program, id, message);
        finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", function.content).as_bytes());
        finding.measure = sites.len() as u32;
        finding.witness = sites
            .iter()
            .take(WITNESSES)
            .map(|(caller, call)| Witness {
                path: program.function_path(*caller).clone(),
                span: program.function(*caller).calls[*call].span,
                note: format!("leaves out `{name}`"),
            })
            .collect();
        out.push(finding);
    }
}

fn unpassed(program: &Program) -> Vec<Unpassed> {
    let mut out = Vec::new();
    for id in 0..program.calls.functions.len() {
        let function = program.function(id);
        let sites = &program.demand.callers[id];
        if !reportable(program, id) || sites.len() < MIN_SITES || overloaded(program, id) {
            continue;
        }
        // `onChange(value, listener?)`: an event hook's callback is how a later caller subscribes.
        let event = function.name.as_deref().is_some_and(|n| n.strip_prefix("on").is_some_and(|rest| rest.starts_with(char::is_uppercase)));
        let last = function.params.len().saturating_sub(1);
        for (position, param) in function.params.iter().enumerate().filter(|(_, p)| p.optional && !p.rest) {
            if event && position == last && param.type_text.as_deref().is_some_and(|t| t.contains("=>")) {
                continue;
            }
            let left_out = |(caller, call): &(FunctionId, usize)| {
                matches!(program.function(*caller).calls[*call].shapes.get(position), None | Some(ArgShape::Undefined))
            };
            if sites.iter().all(left_out) {
                let name = param.name.clone().unwrap_or_else(|| format!("parameter {}", position + 1));
                out.push(Unpassed { function: id, name });
            }
        }
    }
    out
}

/// A closed function of production code that only calls reach.
fn reportable(program: &Program, id: FunctionId) -> bool {
    let file = program.calls.functions[id].0;
    program.frontier.closed[id] && program.files[file].kind == FileKind::Source && program.demand.renders[id].is_empty()
}

/// Overload signatures before the implementation say which arguments go together.
fn overloaded(program: &Program, id: FunctionId) -> bool {
    let Some(name) = program.function(id).name.as_deref() else { return false };
    let Some(text) = program.snapshot.text(program.function_path(id)) else { return false };
    let declared = format!("function {name}");
    text.match_indices(&declared).filter(|(at, _)| text[at + declared.len()..].starts_with(['(', '<'])).count() > 1
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::program;
    use crate::snapshot::Snapshot;

    const APP: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true }"#);

    /// `function: parameter` for each option no call passes.
    fn unpassed(files: &[(&str, &str)]) -> Vec<String> {
        let snapshot = Snapshot::from_texts(files);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&snapshot, &filters).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let program = &analysis.program;
        super::unpassed(program).into_iter().map(|u| format!("{}: {}", program.function(u.function).label(), u.name)).collect()
    }

    const BAR: (&str, &str) = (
        "src/bar.ts",
        "export function quotaBar(used: number, total: number, band?: number, label = 'quota') {\n  return `${label}${used}/${total}${band ?? ''}`\n}\n",
    );
    const INDEX: (&str, &str) = ("src/index.ts", "import { show } from './a'\nshow()\n");

    #[test]
    fn an_option_no_call_in_the_program_passes() {
        let calls = "import { quotaBar } from './bar'\nexport function show() {\n  return [quotaBar(1, 2), quotaBar(3, 4, undefined)]\n}\n";
        let test = "import { quotaBar } from './bar'\ntest('bar', () => {\n  quotaBar(5, 6, undefined, 'x')\n})\n";
        let found = unpassed(&[APP, BAR, ("src/a.ts", calls), ("src/bar.test.ts", test), INDEX]);
        assert_eq!(found, ["quotaBar: band"]);
    }

    #[test]
    fn a_test_that_passes_the_option_counts() {
        let calls = "import { quotaBar } from './bar'\nexport function show() {\n  return [quotaBar(1, 2), quotaBar(3, 4)]\n}\n";
        let test = "import { quotaBar } from './bar'\ntest('bar', () => {\n  quotaBar(5, 6, 7, 'x')\n})\n";
        let found = unpassed(&[APP, BAR, ("src/a.ts", calls), ("src/bar.test.ts", test), INDEX]);
        assert!(found.is_empty(), "{found:?}");
    }

    #[test]
    fn a_function_passed_on_called_outside_a_function_or_exported_by_the_package_is_open() {
        let three = "export function show() {\n  return [quotaBar(1, 2), quotaBar(3, 4), quotaBar(5, 6)]\n}\n";
        let passed_on = format!("import {{ quotaBar }} from './bar'\n{three}export const all = () => [1].map(quotaBar)\n");
        assert!(unpassed(&[APP, BAR, ("src/a.ts", &passed_on), INDEX]).is_empty(), "passed on");
        let module_level = format!("import {{ quotaBar }} from './bar'\n{three}export const top = quotaBar(7, 8, 9)\n");
        assert!(unpassed(&[APP, BAR, ("src/a.ts", &module_level), INDEX]).is_empty(), "called outside a function");
        let library = ("package.json", r#"{ "name": "lib", "version": "1.0.0", "exports": "./src/index.ts" }"#);
        let barrel = ("src/index.ts", "export { quotaBar } from './bar'\nexport * from './a'\n");
        let calls = format!("import {{ quotaBar }} from './bar'\n{three}");
        assert!(unpassed(&[library, BAR, ("src/a.ts", &calls), barrel]).is_empty(), "exported by the package");
        assert_eq!(unpassed(&[APP, BAR, ("src/a.ts", &calls), INDEX]), ["quotaBar: band", "quotaBar: label"]);
    }

    #[test]
    fn overloads_and_event_callbacks_are_kept() {
        let overloaded = "function pick(a: string): string\nfunction pick(a: string, b?: number): string\nfunction pick(a: string, b?: number) {\n  return a + (b ?? '')\n}\nexport const x = () => [pick('a'), pick('b'), pick('c')]\n";
        let event = "function onUpdate(key: string, listener?: () => void) {\n  return listener ? key : ''\n}\nexport const y = () => [onUpdate('a'), onUpdate('b'), onUpdate('c')]\n";
        let index = ("src/index.ts", "import { x } from './pick'\nimport { y } from './event'\nx()\ny()\n");
        assert!(unpassed(&[APP, ("src/pick.ts", overloaded), ("src/event.ts", event), index]).is_empty());
    }
}
