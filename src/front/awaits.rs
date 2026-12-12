//! Per async function, the reads, writes, checks and awaits of its body, in order.

use super::local::Cx;
use crate::model::{AsyncTrace, Function};

pub fn traces(_cx: &Cx, _functions: &[Function]) -> Vec<AsyncTrace> {
    Vec::new()
}
