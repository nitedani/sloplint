//! The JSX elements of one file that name a component, with the attributes each passes.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{Function, Render};

pub fn renders(_cx: &Cx, _bindings: &ImportBindings, _functions: &[Function]) -> Vec<Render> {
    Vec::new()
}
