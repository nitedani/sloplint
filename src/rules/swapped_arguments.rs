//! `draw(height, width)` against `function draw(width, height)`: two arguments named after each
//! other's parameters. The types agree, so only the names tell the roles were crossed.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "swapped-arguments",
    summary: "A call passing two arguments named after each other's parameters: `draw(height, width)` for `draw(width, height)`",
    help: "pass the arguments in the order the parameters name them",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Shorter names, such as `a` and `b` or `x` and `y`, are too generic to have roles.
const MIN_NAME: usize = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for caller in 0..program.calls.functions.len() {
        let function = program.function(caller);
        for (call, target) in function.calls.iter().zip(&program.calls.targets[caller]) {
            let Some(target) = *target else { continue };
            let params: Vec<Option<&str>> = program.function(target).params.iter().filter(|p| !p.rest).map(|p| p.name.as_deref()).collect();
            let Some((first, second)) = swapped(&call.args, &params) else { continue };
            // `startsWith(a, b) || startsWith(b, a)` asks both ways on purpose.
            let in_order = function.calls.iter().zip(&program.calls.targets[caller]).any(|(other, t)| {
                *t == Some(target)
                    && other
                        .args
                        .iter()
                        .zip(&params)
                        .filter(|(a, p)| a.as_deref() == **p && [first, second].contains(&a.as_deref().unwrap_or("")))
                        .count()
                        == 2
            });
            if in_order {
                continue;
            }
            let message = format!("`{first}` and `{second}` are passed to each other's parameters of `{}`", call.name);
            let path = program.function_path(caller);
            let mut finding = Finding::new(&RULE, path, call.span, &function.anchor, &format!("{}({first},{second})", call.name), message);
            let note = "the parameters, in their order".to_string();
            finding.witness.push(Witness { path: program.function_path(target).clone(), span: program.function(target).span, note });
            out.push(finding);
        }
    }
}

/// The first pair of arguments where each is named like the other's parameter.
fn swapped<'c>(args: &'c [Option<String>], params: &[Option<&str>]) -> Option<(&'c str, &'c str)> {
    let n = args.len().min(params.len());
    for i in 0..n {
        for j in i + 1..n {
            let (Some(a), Some(b)) = (args[i].as_deref(), args[j].as_deref()) else { continue };
            if a != b && a.len() >= MIN_NAME && b.len() >= MIN_NAME && !numbered(a, b) && params[j] == Some(a) && params[i] == Some(b) {
                return Some((a, b));
            }
        }
    }
    None
}

/// `root1` and `root2` number the caller's own values and the callee's slots separately, so crossing
/// them, as in `startsWith(root2, root1)`, names no role.
fn numbered(a: &str, b: &str) -> bool {
    let digit = |c: char| c.is_ascii_digit();
    a.trim_end_matches(digit) == b.trim_end_matches(digit)
}
