//! Casts and the type each one names.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{CastFact, Function, TypeRef};
use oxc_ast::AstKind;
use oxc_ast::ast::{IdentifierReference, TSType, TSTypeName};
use oxc_syntax::symbol::{SymbolFlags, SymbolId};

/// Every `x as T` and `<T>x` whose `T` names a type this file declares or imports, once per type
/// it names; `as const`, keywords and global types such as `Record` name none themselves, but
/// their type arguments may.
pub fn casts(cx: &Cx, bindings: &ImportBindings, functions: &[Function]) -> Vec<CastFact> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let (span, ty) = match node.kind() {
            AstKind::TSAsExpression(e) => (e.span, &e.type_annotation),
            AstKind::TSTypeAssertion(e) => (e.span, &e.type_annotation),
            _ => continue,
        };
        let span = cx.span(span.start, span.end);
        // Functions are in source order, so the last one around the cast is the innermost.
        let function = functions.iter().rposition(|f| f.span.contains(span));
        let mut targets = Vec::new();
        named(cx, bindings, ty, &mut targets);
        out.extend(targets.into_iter().map(|target| CastFact { function, target, span }));
    }
    out
}

fn named(cx: &Cx, bindings: &ImportBindings, ty: &TSType, out: &mut Vec<TypeRef>) {
    match ty {
        TSType::TSTypeReference(r) => match reference(cx, bindings, &r.type_name) {
            Some(found) if !out.contains(&found) => out.push(found),
            Some(_) => {}
            None => r.type_arguments.iter().flat_map(|a| &a.params).for_each(|t| named(cx, bindings, t, out)),
        },
        TSType::TSArrayType(a) => named(cx, bindings, &a.element_type, out),
        TSType::TSUnionType(u) => u.types.iter().for_each(|t| named(cx, bindings, t, out)),
        TSType::TSIntersectionType(i) => i.types.iter().for_each(|t| named(cx, bindings, t, out)),
        TSType::TSParenthesizedType(p) => named(cx, bindings, &p.type_annotation, out),
        TSType::TSTypeOperatorType(o) => named(cx, bindings, &o.type_annotation, out),
        _ => {}
    }
}

/// The declared or imported type a name refers to; `None` for a global, a type parameter or `const`.
fn reference(cx: &Cx, bindings: &ImportBindings, name: &TSTypeName) -> Option<TypeRef> {
    match name {
        TSTypeName::IdentifierReference(id) => {
            let symbol = symbol(cx, id)?;
            if cx.semantic.scoping().symbol_flags(symbol).contains(SymbolFlags::TypeParameter) {
                return None;
            }
            let import = bindings.get(&symbol).filter(|(_, n)| n != "*").cloned();
            Some(TypeRef { name: id.name.to_string(), import })
        }
        TSTypeName::QualifiedName(q) => {
            let TSTypeName::IdentifierReference(ns) = &q.left else { return None };
            let (import, _) = bindings.get(&symbol(cx, ns)?).filter(|(_, n)| n == "*")?;
            let name = q.right.name.to_string();
            Some(TypeRef { name: name.clone(), import: Some((*import, name)) })
        }
        TSTypeName::ThisExpression(_) => None,
    }
}

fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    cx.semantic.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::front::FilePolicy;
    use crate::model::{FileKind, JsxRuntime, RepoPath, TypeRef};
    use crate::snapshot::Snapshot;

    /// The function and the type of each cast fact of `text`.
    fn casts(text: &str) -> Vec<(Option<usize>, TypeRef)> {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, policy: &policy };
        let facts = crate::front::facts(&RepoPath::new("src/a.ts"), text, &file).unwrap();
        facts.casts.into_iter().map(|c| (c.function, c.target)).collect()
    }

    /// A type named `name`, through `import` when given.
    fn named(name: &str, import: Option<usize>) -> TypeRef {
        TypeRef { name: name.to_string(), import: import.map(|i| (i, name.to_string())) }
    }

    #[test]
    fn a_cast_names_the_declared_or_imported_type_and_the_function_around_it() {
        let text = "import type { Spawn } from './spawn'\nimport * as api from './api'\n\
            interface Local { a: number }\n\
            export const top = {} as Local\n\
            export function f(x: unknown) {\n  const g = () => x as unknown as Spawn\n  return [<Local>x, x as api.Request, g]\n}\n";
        let expected = [
            (None, named("Local", None)),
            (Some(1), named("Spawn", Some(0))),
            (Some(0), named("Local", None)),
            (Some(0), named("Request", Some(1))),
        ];
        assert_eq!(casts(text), expected);
    }

    #[test]
    fn keywords_const_globals_and_type_parameters_name_no_type_but_type_arguments_may() {
        let text = "type Row = { id: string }\n\
            export function f<T>(x: unknown) {\n  return [x as unknown, x as string, [1] as const, x as T, x as Record<string, unknown>, x as Partial<Row>, x as Row[] | null]\n}\n";
        let found: Vec<String> = casts(text).into_iter().map(|(_, target)| target.name).collect();
        assert_eq!(found, ["Row", "Row"]);
    }
}
