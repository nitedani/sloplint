//! Casts and the type each one names.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{CastFact, Function};

pub fn casts(_cx: &Cx, _bindings: &ImportBindings, _functions: &[Function]) -> Vec<CastFact> {
    Vec::new()
}
