//! String-literal union types, and the tests of a value against one string literal.

use super::local::Cx;
use crate::model::{Function, LiteralTest, UnionDecl};

/// Type aliases whose members are all string literals.
pub fn unions(_cx: &Cx) -> Vec<UnionDecl> {
    Vec::new()
}

/// `x.status === 'done'` and `case 'done'`, in source order.
pub fn literal_tests(_cx: &Cx, _functions: &[Function]) -> Vec<LiteralTest> {
    Vec::new()
}
