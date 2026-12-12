//! State machines: pieces of state with a small domain, read from React cells, class fields,
//! module and closure `let`s and the optional fields of object types, with the writes each run makes.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{Function, StateMachine};

pub fn machines(_cx: &Cx, _bindings: &ImportBindings, _functions: &[Function]) -> Vec<StateMachine> {
    Vec::new()
}
