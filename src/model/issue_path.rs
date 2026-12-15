//! A closed error tree, its segment lookup and the two observable path sources.
use crate::finding::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChildLookup {
    OrdinaryLookup,
    NullishAssign,
    InOperator,
    OwnPropertyCheck,
    OwnPropertyDescriptor,
}

impl ChildLookup {
    pub fn own(self) -> bool {
        matches!(self, Self::OwnPropertyCheck | Self::OwnPropertyDescriptor)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathSource {
    Issue,
    Copied,
}

#[derive(Clone, Debug)]
pub struct IssueWalk {
    pub span: Span,
    pub lookup_span: Span,
    pub push_span: Span,
    pub lookup: ChildLookup,
    pub null_root: bool,
    pub null_child: bool,
    pub source: PathSource,
    pub root: String,
    pub path: String,
    pub issue: String,
    pub mapper: String,
    pub errors: String,
    /// Assignment alone cannot install a child over the inherited __proto__ setter.
    pub defines_proto: bool,
}

impl IssueWalk {
    pub fn shareable(&self) -> bool {
        self.lookup.own() && !self.null_root && !self.null_child && self.defines_proto
    }
}
