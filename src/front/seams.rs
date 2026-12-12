//! Facts about a file's boundaries: option defaults, cast probes, strips, escapes, test doubles.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{Function, Seams};

pub fn seams(_cx: &Cx, _functions: &[Function], _bindings: &ImportBindings) -> Seams {
    Seams::default()
}
