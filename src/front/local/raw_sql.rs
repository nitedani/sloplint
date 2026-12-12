use super::{Cx, callee_name};
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "raw-sql",
    summary: "Raw SQL (`$queryRaw`, `$executeRaw`, their `Unsafe` forms, or a `sql` template) with no `// raw:` reason (`[policy] no_raw_sql`)",
    help: "use the query builder, or say why it cannot express this in a `// raw: <why>` comment on the line above",
    default: [Level::Off; 2],
    priority: Priority::P3,
    category: Category::Policy,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const RAW_METHODS: &[&str] = &["$queryRaw", "$executeRaw", "$queryRawUnsafe", "$executeRawUnsafe"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let reasons: Vec<u32> = cx
        .comments()
        .filter(|(_, body)| body.trim_start().starts_with("raw:"))
        .map(|(comment, _)| cx.span(comment.span.start, comment.span.end).line)
        .collect();
    for node in cx.nodes() {
        let name = match node.kind() {
            AstKind::CallExpression(call) => callee_name(&call.callee).filter(|n| RAW_METHODS.contains(n)),
            AstKind::TaggedTemplateExpression(t) => callee_name(&t.tag).filter(|n| RAW_METHODS.contains(n) || *n == "sql"),
            _ => None,
        };
        let Some(name) = name else { continue };
        let line = cx.span(node.kind().span().start, node.kind().span().start).line;
        if !reasons.iter().any(|l| *l == line || *l + 1 == line) {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` runs raw SQL with no `// raw:` reason")));
        }
    }
}
