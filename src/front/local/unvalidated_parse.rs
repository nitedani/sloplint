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
        if matches!(ty, TSType::TSUnknownKeyword(_) | TSType::TSAnyKeyword(_)) || is_const(ty) || is_unknown_record(ty) {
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

fn is_unknown_record(ty: &TSType) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => is_unknown_record(&p.type_annotation),
        TSType::TSTypeReference(r) => {
            let is_record = matches!(&r.type_name, oxc_ast::ast::TSTypeName::IdentifierReference(id) if id.name == "Record");
            let args = r.type_arguments.as_ref().map(|a| a.params.as_slice()).unwrap_or_default();
            is_record && matches!(args, [TSType::TSStringKeyword(_), TSType::TSUnknownKeyword(_)])
        }
        TSType::TSTypeLiteral(l) if !l.members.is_empty() => l.members.iter().all(|m| match m {
            oxc_ast::ast::TSSignature::TSIndexSignature(i) => {
                matches!(i.type_annotation.type_annotation, TSType::TSUnknownKeyword(_))
            }
            oxc_ast::ast::TSSignature::TSPropertySignature(p) => {
                p.type_annotation.as_ref().is_some_and(|t| matches!(t.type_annotation, TSType::TSUnknownKeyword(_)))
            }
            _ => false,
        }),
        _ => false,
    }
}
