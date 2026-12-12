use super::Cx;
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::model::JsxRuntime;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::BindingPattern;
use oxc_semantic::NodeId;
use oxc_syntax::symbol::SymbolId;

pub static RULE: Rule = Rule {
    id: "unused-binding",
    summary: "A local variable, function, class, import or type that nothing reads",
    help: "delete it, or prefix its name with `_` when it has to exist",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let source_type = cx.semantic.source_type();
    if source_type.is_typescript_definition() {
        return;
    }
    let scoping = cx.semantic.scoping();
    let has_jsx = cx.nodes().any(|n| matches!(n.kind(), AstKind::JSXElement(_) | AstKind::JSXFragment(_)));
    for symbol in scoping.symbol_ids() {
        let name = scoping.symbol_name(symbol);
        let flags = scoping.symbol_flags(symbol);
        let read = scoping.get_resolved_references(symbol).any(|r| r.is_read() || r.is_type());
        let global_script = !source_type.is_module() && scoping.symbol_scope_id(symbol) == scoping.root_scope_id();
        let react_in_scope = name == "React" && flags.is_import() && has_jsx && cx.jsx != JsxRuntime::Automatic;
        if read
            || name.starts_with('_')
            || flags.is_type_parameter()
            || flags.is_enum_member()
            || flags.is_catch_variable()
            || flags.is_ambient()
            || global_script
            || react_in_scope
        {
            continue;
        }
        let declaration = scoping.symbol_declaration(symbol);
        if !exempt(cx, symbol, declaration) {
            let span = scoping.symbol_span(symbol);
            let mut finding = cx.finding(&RULE, declaration, format!("`{name}` is declared but never read"));
            finding.span = cx.span(span.start, span.end);
            finding.content = xxhash_rust::xxh3::xxh3_64(format!("{name}\n{}", fingerprint::content(cx.semantic, declaration)).as_bytes());
            out.push(finding);
        }
    }
}

/// Bindings that exist for something other than being read: exported ones, parameters, a
/// function expression's own name, keys omitted by a rest pattern, ambient declarations.
fn exempt(cx: &Cx, symbol: SymbolId, declaration: NodeId) -> bool {
    let nodes = cx.semantic.nodes();
    match nodes.kind(declaration) {
        AstKind::Function(f) if f.is_expression() => return true,
        AstKind::Class(c) if c.is_expression() => return true,
        AstKind::FormalParameter(_) | AstKind::FormalParameterRest(_) => return true,
        AstKind::VariableDeclarator(d) => {
            if let BindingPattern::ObjectPattern(pattern) = &d.id
                && let Some(rest) = &pattern.rest
                && !rest.span.contains_inclusive(cx.semantic.scoping().symbol_span(symbol))
            {
                return true;
            }
        }
        _ => {}
    }
    for ancestor in nodes.ancestor_kinds(declaration) {
        match ancestor {
            AstKind::ExportDeclaration(_)
            | AstKind::ExportNamedDeclaration(_)
            | AstKind::ExportDefaultDeclaration(_)
            | AstKind::FormalParameters(_)
            | AstKind::CatchParameter(_)
            | AstKind::TSIndexSignature(_)
            | AstKind::TSGlobalDeclaration(_)
            | AstKind::TSExternalModuleDeclaration(_) => return true,
            AstKind::TSNamespaceDeclaration(n) if n.declare => return true,
            AstKind::Function(_)
            | AstKind::ArrowFunctionExpression(_)
            | AstKind::Class(_)
            | AstKind::StaticBlock(_)
            | AstKind::Program(_) => return false,
            _ => {}
        }
    }
    false
}
