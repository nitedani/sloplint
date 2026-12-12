use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::JSXAttributeName;
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "tailwind-arbitrary-px",
    summary: "A Tailwind arbitrary pixel value such as `w-[13px]` in a JSX `className` (`[policy] no_arbitrary_px`)",
    help: "use a value from the design scale (`w-3`), or add the size to the theme",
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
    let attributes: Vec<_> = cx
        .nodes()
        .filter_map(|n| match n.kind() {
            AstKind::JSXAttribute(a) if matches!(&a.name, JSXAttributeName::Identifier(id) if matches!(id.name.as_str(), "className" | "class")) => {
                Some(a.span)
            }
            _ => None,
        })
        .collect();
    for node in cx.nodes() {
        let (AstKind::StringLiteral(_) | AstKind::TemplateElement(_)) = node.kind() else { continue };
        let span = node.kind().span();
        if attributes.iter().any(|a| a.start <= span.start && span.end <= a.end)
            && let Some(value) = arbitrary_px(span.source_text(cx.text()))
        {
            out.push(cx.finding(&RULE, node.id(), format!("`{value}` is an arbitrary pixel value")));
        }
    }
}

/// The first `-[<digits>px]` in a class list.
fn arbitrary_px(text: &str) -> Option<&str> {
    text.match_indices("-[").find_map(|(i, _)| {
        let rest = &text[i + 2..];
        let digits = rest.bytes().take_while(|b| b.is_ascii_digit() || *b == b'.').count();
        (digits > 0 && rest[digits..].starts_with("px]")).then(|| &text[i..i + 2 + digits + 3])
    })
}
