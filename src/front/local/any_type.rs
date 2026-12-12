use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{TSType, TSTypeName};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "any-type",
    summary: "An explicit `any`, which turns type checking off for everything it touches",
    help: "use `unknown` and narrow it, or write the real type",
    default: [Level::Error; 2],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let overloaded = cx.overloaded_names();
    for node in cx.nodes() {
        if let AstKind::TSAnyKeyword(_) = node.kind()
            && !exempt(cx, node.id(), &overloaded)
        {
            out.push(cx.finding(&RULE, node.id(), "`any` turns type checking off here".to_string()));
        }
    }
}

/// A `catch` parameter, the constraint idioms `T extends (...args: any[]) => any` and
/// `T extends Record<string, any>`, and the signature of an overload implementation.
fn exempt(cx: &Cx, any: NodeId, overloaded: &std::collections::BTreeSet<&str>) -> bool {
    let span = cx.semantic.nodes().kind(any).span();
    // `as any` and `<any>x` are double-cast findings.
    if matches!(cx.parent(any).1, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)) {
        return true;
    }
    cx.ancestors(any).any(|(id, kind)| match kind {
        AstKind::CatchParameter(_) => true,
        AstKind::TSTypeParameter(p) => p.constraint.as_ref().is_some_and(|c| {
            let idiom = match c {
                TSType::TSFunctionType(_) => true,
                TSType::TSTypeReference(r) => matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "Record"),
                _ => false,
            };
            idiom && c.span().contains_inclusive(span)
        }),
        AstKind::Function(f) if f.body.is_some() => {
            let in_signature =
                f.params.span.contains_inclusive(span) || f.return_type.as_ref().is_some_and(|r| r.span.contains_inclusive(span));
            in_signature && is_overload_implementation(cx, id, overloaded)
        }
        _ => false,
    })
}

fn is_overload_implementation(cx: &Cx, function: NodeId, overloaded: &std::collections::BTreeSet<&str>) -> bool {
    cx.function_name(function).is_some_and(|n| overloaded.contains(n))
}
