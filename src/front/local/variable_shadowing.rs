use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_span::GetSpan;
use oxc_syntax::symbol::SymbolFlags;

pub static RULE: Rule = Rule {
    id: "variable-shadowing",
    summary: "A block declares a variable of the same name as one of its function's, which is read before and after the block",
    help: "rename the inner variable for what it holds",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for inner in scoping.symbol_ids() {
        let name = scoping.symbol_name(inner);
        let flags = scoping.symbol_flags(inner);
        if name.starts_with('_') || !flags.intersects(SymbolFlags::BlockScopedVariable) || flags.is_catch_variable() {
            continue;
        }
        let scope = scoping.symbol_scope_id(inner);
        let declaration = scoping.symbol_declaration(inner);
        // A loop's own counter, or a variable of a function's top level, is not inside a block.
        let in_loop_head = cx
            .ancestors(declaration)
            .take(3)
            .any(|(_, k)| matches!(k, AstKind::ForStatement(_) | AstKind::ForInStatement(_) | AstKind::ForOfStatement(_)));
        if in_loop_head || scoping.scope_flags(scope).is_function() || scoping.scope_flags(scope).is_top() {
            continue;
        }
        let mut outer = None;
        for ancestor in scoping.scope_ancestors(scope).skip(1) {
            if let Some(found) = scoping.get_binding(ancestor, scoping.symbol_ident(inner)) {
                outer = Some(found);
                break;
            }
            if scoping.scope_flags(ancestor).is_function() {
                break;
            }
        }
        let Some(outer) = outer else { continue };
        let outer_flags = scoping.symbol_flags(outer);
        if !outer_flags.intersects(SymbolFlags::BlockScopedVariable | SymbolFlags::FunctionScopedVariable)
            || outer_flags.is_catch_variable()
        {
            continue;
        }
        let block = nodes.kind(scoping.get_node_id(scope)).span();
        let at = |r: &oxc_semantic::Reference| nodes.kind(r.node_id()).span().start;
        let reads: Vec<u32> = scoping.get_resolved_references(outer).filter(|r| r.is_read()).map(at).collect();
        let read_around = reads.iter().any(|s| *s < block.start) && reads.iter().any(|s| *s > block.end);
        let inner_read = scoping.get_resolved_references(inner).any(|r| r.is_read());
        if read_around && inner_read {
            let span = scoping.symbol_span(inner);
            let mut finding = cx.finding(&RULE, declaration, format!("this `{name}` hides the function's own `{name}` inside this block"));
            finding.span = cx.span(span.start, span.end);
            let outer_span = scoping.symbol_span(outer);
            finding.witness.push(Witness {
                path: cx.path().clone(),
                span: cx.span(outer_span.start, outer_span.end),
                note: format!("the outer `{name}`, read before and after the block"),
            });
            out.push(finding);
        }
    }
}
