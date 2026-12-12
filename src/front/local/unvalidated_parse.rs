use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "unvalidated-parse",
    summary: "Parsed input cast straight to a type: `JSON.parse(text) as T`, `(await res.json()) as T`, `yaml.parse(text) as T`",
    help: "validate the parsed value (a schema, a type guard) and let the check give it its type",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &["unsafe-type-assertion", "type-assertion"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use crate::model::FileKind;
use oxc_ast::ast::{Expression, TSType};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.nodes() {
        let (expression, ty) = match node.kind() {
            AstKind::TSAsExpression(e) => (&e.expression, &e.type_annotation),
            AstKind::TSTypeAssertion(e) => (&e.expression, &e.type_annotation),
            _ => continue,
        };
        if matches!(ty, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)) || is_const(ty) {
            continue;
        }
        let mut inner = expression.get_inner_expression();
        if let Expression::AwaitExpression(a) = inner {
            inner = a.argument.get_inner_expression();
        }
        let Expression::CallExpression(call) = inner else { continue };
        let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { continue };
        let object = super::root_name(&callee.object).unwrap_or("");
        let parses = match callee.property.name.as_str() {
            "json" => call.arguments.is_empty(),
            "parse" => matches!(object, "JSON" | "yaml" | "YAML" | "toml" | "TOML" | "JSON5" | "json5"),
            "load" => matches!(object, "yaml" | "YAML"),
            _ => false,
        };
        if parses {
            out.push(cx.finding(&RULE, node.id(), "parsed input is cast to a type nothing checked".to_string()));
        }
    }
}

fn is_const(ty: &TSType) -> bool {
    matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, oxc_ast::ast::TSTypeName::IdentifierReference(id) if id.name == "const"))
}
