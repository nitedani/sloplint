use super::{Cx, comment_lines};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Comment;

pub static RULE: Rule = Rule {
    id: "long-comment",
    summary: "A comment block over `max` lines (1 under `--strict`) on a declaration that is not exported",
    help: "keep one line that states the constraint the code cannot show",
    profile: None,
    priority: Priority::P4,
    category: Category::Comments,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: Some(4),
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let max = if cx.strict() { 1 } else { cx.max(&RULE) } as usize;
    let comments: Vec<(&Comment, &str)> = cx.comments().collect();
    let mut i = 0;
    while i < comments.len() {
        let mut group = vec![comments[i]];
        while comments[i].0.is_line()
            && let Some(next) = comments.get(i + 1).filter(|n| n.0.is_line() && adjacent(cx, comments[i].0, n.0))
        {
            group.push(*next);
            i += 1;
        }
        i += 1;
        let (first, last) = (group[0].0, group[group.len() - 1].0);
        if first.is_legal() || !cx.stands_alone(first) {
            continue;
        }
        let lines = group.iter().flat_map(|(_, body)| comment_lines(body)).filter(|l| !l.is_empty()).count();
        if lines > max && documents_private_declaration(cx, last) {
            let message = format!("this comment runs {lines} lines on a declaration that is not exported");
            let body: Vec<&str> = group.iter().map(|(_, b)| *b).collect();
            out.push(cx.text_finding(&RULE, first.span.start, last.span.end, &body.join("\n"), message));
        }
    }
}

fn adjacent(cx: &Cx, a: &Comment, b: &Comment) -> bool {
    let between = &cx.text()[a.span.end as usize..b.span.start as usize];
    between.trim().is_empty() && between.matches('\n').count() == 1
}

fn documents_private_declaration(cx: &Cx, comment: &Comment) -> bool {
    let Some(node) = cx.commented_node(comment) else { return false };
    let node_start = oxc_span::GetSpan::span(&cx.semantic.nodes().kind(node)).start as usize;
    let between = cx.text().get(comment.span.end as usize..node_start).unwrap_or("");
    if between.bytes().filter(|&b| b == b'\n').count() > 1 {
        return false;
    }
    let declaration = matches!(
        cx.semantic.nodes().kind(node),
        AstKind::Function(_)
            | AstKind::Class(_)
            | AstKind::VariableDeclaration(_)
            | AstKind::MethodDefinition(_)
            | AstKind::PropertyDefinition(_)
            | AstKind::TSInterfaceDeclaration(_)
            | AstKind::TSTypeAliasDeclaration(_)
            | AstKind::TSEnumDeclaration(_)
    );
    let exported = cx.ancestors(node).any(|(_, k)| {
        matches!(k, AstKind::ExportNamedDeclaration(_) | AstKind::ExportDeclaration(_) | AstKind::ExportDefaultDeclaration(_))
    });
    declaration && !exported
}
