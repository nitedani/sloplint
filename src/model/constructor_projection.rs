//! Plain-data facts for repeated constructor object-literal projections
//! (`duplicate-constructor-projection`).

use crate::finding::Span;

/// All constructor-projection sites, class declarations, and reflection/namespace hazards in one file.
#[derive(Clone, Debug, Default)]
pub struct ConstructorProjectionFacts {
    pub sites: Vec<ConstructorProjectionSite>,
    pub classes: Vec<ConstructorClassFact>,
    /// Local named value exports mapping `(exported_name, local_name)` for `export { A as B }`.
    pub local_value_exports: Vec<(String, String)>,
    /// Import indices (into `FileFacts::imports`) whose namespace binding is enumerated or escaped.
    pub namespace_enumerated_imports: Vec<usize>,
    /// True if this file contains dynamic/reflection hazards (`eval`, `with`, `Error.captureStackTrace`,
    /// `.stack`, or `Function.prototype.toString`).
    pub has_reflection_hazard: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstructorCalleeOrigin {
    /// Static ES module import (`import { C } from '...'` or `import C from '...'`).
    Imported {
        import_index: usize,
        /// Exported name (`"default"` for a default import).
        imported_name: String,
    },
    /// Top-level class declared in the same file.
    LocalClass { class_name: String },
}

/// One `new C({ k1: E1, k2: E2, ... }, M1, ...)` site eligible for constructor-projection sharing.
#[derive(Clone, Debug)]
pub struct ConstructorProjectionSite {
    pub span: Span,
    /// Exact byte span `[start, end)` of the `NewExpression`.
    pub new_span: (u32, u32),
    pub anchor: String,
    pub callee_local: String,
    pub callee_origin: ConstructorCalleeOrigin,
    /// Ordered object-literal keys (`len >= 2`), strictly ordinary non-computed identifier/string keys.
    pub keys: Vec<String>,
    /// Exact byte spans `[start, end)` of each object property's value expression `E_i` in key order.
    pub key_exprs: Vec<(u32, u32)>,
    /// Exact byte spans `[start, end)` of each trailing positional argument `M_j` in order.
    pub extra_args: Vec<(u32, u32)>,
}

/// One property extracted from an inline or local options object type.
#[derive(Clone, Debug)]
pub struct ConstructorObjectPropFact {
    pub key: String,
    pub type_text: String,
    pub optional: bool,
}

/// One constructor parameter extracted from a top-level class declaration.
#[derive(Clone, Debug)]
pub struct ConstructorParamFact {
    pub name: Option<String>,
    /// Verbatim TypeScript type annotation text, if present.
    pub type_text: Option<String>,
    pub optional: bool,
    pub is_rest: bool,
    /// Property types when the parameter type is an inline object type or a local interface/type literal.
    pub inline_props: Vec<ConstructorObjectPropFact>,
}

/// One top-level class declaration in a file.
#[derive(Clone, Debug)]
pub struct ConstructorClassFact {
    pub name: String,
    /// Exact byte span `[start, end)` of the enclosing top-level declaration statement.
    pub decl_span: (u32, u32),
    pub decorated: bool,
    pub is_abstract: bool,
    pub has_type_params: bool,
    pub is_reassigned: bool,
    pub has_constructor_overloads: bool,
    pub constructor_params: Vec<ConstructorParamFact>,
}
