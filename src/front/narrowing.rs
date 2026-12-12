//! Where an `unnecessary-condition` verdict is the type checker's blind spot rather than the code's.
//!
//! TypeScript keeps a property's or a reassigned variable's narrowing across the calls, awaits and
//! callbacks that may change it (`if (this.ended) return` after `this.send()`), and its lib declares
//! globals that some runtimes lack (`navigator.clipboard`, `globalThis.localStorage`).

use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, IdentifierReference};
use oxc_semantic::{NodeId, Semantic};

/// The verdicts TypeScript reaches by narrowing.
const NARROWED: &[&str] = &["alwaysTruthy", "alwaysFalsy", "never", "comparisonBetweenLiteralTypes", "noOverlapBooleanExpression"];

/// Whether the verdict `id` about the condition at `node` rests on narrowing that a call may have
/// undone, or on a global some runtime may lack.
pub fn blind_spot(semantic: &Semantic, node: NodeId, id: &str) -> bool {
    let narrowed = NARROWED.contains(&id);
    let misjudged = |e: &Expression| {
        let e = e.get_inner_expression();
        on_global(semantic, e)
            || narrowed && (member_object(e).is_some() || matches!(e, Expression::Identifier(r) if reassigned(semantic, r)))
    };
    let object = match semantic.nodes().kind(node) {
        AstKind::BinaryExpression(binary) => return misjudged(&binary.left) || misjudged(&binary.right),
        AstKind::UnaryExpression(unary) => return misjudged(&unary.argument),
        AstKind::CallExpression(call) if call.optional => return misjudged(&call.callee),
        AstKind::IdentifierReference(reference) => return global(semantic, reference) || narrowed && reassigned(semantic, reference),
        AstKind::StaticMemberExpression(member) => &member.object,
        AstKind::ComputedMemberExpression(member) => &member.object,
        AstKind::PrivateFieldExpression(member) => &member.object,
        _ => return false,
    };
    // `a?.b` is reported at the whole read; its subject is `a`.
    if id == "neverOptionalChain" { misjudged(object) } else { narrowed || on_global(semantic, object) }
}

/// A variable written after its declaration, by an assignment or an update.
fn reassigned(semantic: &Semantic, reference: &IdentifierReference) -> bool {
    let scoping = semantic.scoping();
    let symbol = reference.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
    symbol.is_some_and(|symbol| scoping.get_resolved_references(symbol).any(|r| r.is_write()))
}

/// A name nothing in the file declares, such as `window` or `navigator`; `undefined` is a value.
fn global(semantic: &Semantic, reference: &IdentifierReference) -> bool {
    let scoping = semantic.scoping();
    let unresolved = reference.reference_id.get().is_none_or(|r| scoping.get_reference(r).symbol_id().is_none());
    unresolved && !matches!(reference.name.as_str(), "undefined" | "NaN" | "Infinity")
}

/// The object of a property read, through `?.` too.
fn member_object<'e, 'a>(e: &'e Expression<'a>) -> Option<&'e Expression<'a>> {
    match e {
        Expression::ChainExpression(chain) => chain.expression.as_member_expression().map(|m| m.object()),
        e => e.as_member_expression().map(|m| m.object()),
    }
}

/// A name or property chain that starts at a global.
fn on_global(semantic: &Semantic, e: &Expression) -> bool {
    let mut e = e.get_inner_expression();
    while let Some(object) = member_object(e) {
        e = object.get_inner_expression();
    }
    matches!(e, Expression::Identifier(r) if global(semantic, r))
}
