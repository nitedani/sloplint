use super::pure_forwarder::forwards;
use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "forwarding-chain",
    summary: "Three or more functions in a row that each only pass their parameters on",
    help: "call the function at the end of the chain directly",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_FORWARDERS: usize = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    let count = program.calls.functions.len();
    let next: Vec<_> = (0..count).map(|id| forwards(program, id)).collect();
    let mut forwarded_to = vec![false; count];
    for target in next.iter().flatten() {
        forwarded_to[*target] = true;
    }
    for head in (0..count).filter(|id| next[*id].is_some() && !forwarded_to[*id]) {
        let mut chain = vec![head];
        while let Some(target) = next[*chain.last().expect("a chain starts with its head")].filter(|t| !chain.contains(t)) {
            chain.push(target);
        }
        let forwarders = chain.iter().filter(|id| next[**id].is_some()).count();
        if forwarders < MIN_FORWARDERS {
            continue;
        }
        let end = program.calls.summaries[head].forwards_to.map_or("its target", |f| program.function(f).label());
        let message = format!("{forwarders} functions in a row only pass their parameters on before `{end}` runs");
        let mut finding = at_function(&RULE, program, head, message);
        finding.measure = forwarders as u32;
        finding.witness =
            chain[1..].iter().map(|hop| function_witness(program, *hop, format!("then `{}`", program.function(*hop).label()))).collect();
        out.push(finding);
    }
}
