//! Plain-data facts for immutable string-literal tuple catalogs and string-literal union aliases
//! (`duplicate-literal-catalog`).

use crate::finding::Span;

/// All immutable string-literal catalogs, union aliases, and catalog projections extracted from one file.
#[derive(Clone, Debug, Default)]
pub struct LiteralCatalogFacts {
    pub catalogs: Vec<LiteralCatalogFact>,
    pub aliases: Vec<LiteralUnionAliasFact>,
    pub projections: Vec<CatalogProjectionFact>,
}

/// One top-level immutable string-literal tuple catalog (`const ids = ['a', 'b'] as const`).
#[derive(Clone, Debug)]
pub struct LiteralCatalogFact {
    pub name: String,
    /// Span of the binding identifier (used for witness locations).
    pub span: Span,
    /// Byte span `[start, end)` of the enclosing top-level declaration statement.
    pub decl_span: (u32, u32),
    /// Decoded string literals in exact source order.
    pub literals: Vec<String>,
    /// Canonical sorted deduplicated string literals (`len >= 2`).
    pub unique_sorted: Vec<String>,
    /// Exported symbol name when the catalog binding is exported as a value from its module.
    pub exported_as: Option<String>,
}

/// One top-level non-generic string-literal union type alias, with optional open string tail.
#[derive(Clone, Debug)]
pub struct LiteralUnionAliasFact {
    pub name: String,
    /// Span of the type alias identifier (used for finding locations).
    pub span: Span,
    /// Byte span `[start, end)` of the alias RHS `TSType` annotation (the replacement target).
    pub rhs_span: (u32, u32),
    pub anchor: String,
    /// Canonical sorted deduplicated string literals (`len >= 2`).
    pub unique_sorted: Vec<String>,
    /// Preserved verbatim open string tail, e.g. `(string & {})`, if present.
    pub open_tail: Option<String>,
    /// True if the open tail appeared before the literal members rather than after them.
    pub open_tail_leading: bool,
}

/// An existing top-level non-generic type alias directly projecting `(typeof catalog)[number]`.
#[derive(Clone, Debug)]
pub struct CatalogProjectionFact {
    pub name: String,
    pub catalog_name: String,
    pub exported: bool,
}
