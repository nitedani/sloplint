use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::PropertyKey;

pub static RULE: Rule = Rule {
    id: "private-hash",
    summary: "A `#private` class member (`[policy] no_private_hash`)",
    help: "use a TypeScript `private` member",
    default: [Level::Off; 2],
    priority: Priority::P4,
    category: Category::Policy,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let key = match node.kind() {
            AstKind::PropertyDefinition(p) => &p.key,
            AstKind::MethodDefinition(m) => &m.key,
            AstKind::AccessorProperty(a) => &a.key,
            _ => continue,
        };
        if let PropertyKey::PrivateIdentifier(id) = key {
            out.push(cx.finding(&RULE, node.id(), format!("`#{}` is a `#private` member", id.name)));
        }
    }
}
