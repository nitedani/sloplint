//! Guards, catches, fallbacks and branches in function bodies, hashed so they match across revisions.

use super::local::Cx;
use crate::model::{Decision, Function};

pub fn decisions(_cx: &Cx, _functions: &[Function]) -> Vec<Decision> {
    Vec::new()
}
