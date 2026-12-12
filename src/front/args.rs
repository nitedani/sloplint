//! What each call passes at each position, whether its caller uses what it returns, and the
//! members a parameter destructures.

use super::local::Cx;
use crate::model::{ArgShape, PatternMember};
use oxc_ast::ast::{BindingPattern, CallExpression};
use oxc_semantic::NodeId;

/// What `call` passes at each position, in order.
pub fn shapes(_cx: &Cx, _call: &CallExpression) -> Vec<ArgShape> {
    Vec::new()
}

/// `call` spreads an argument, so what it passes at each position is not known.
pub fn spreads(_call: &CallExpression) -> bool {
    false
}

/// The call at `node` throws away what it returns.
pub fn discarded(_cx: &Cx, _node: NodeId) -> bool {
    false
}

/// The members an object pattern destructures; empty for any other pattern.
pub fn members(_cx: &Cx, _pattern: &BindingPattern) -> Vec<PatternMember> {
    Vec::new()
}

/// An object pattern with a rest member.
pub fn open(_pattern: &BindingPattern) -> bool {
    false
}
