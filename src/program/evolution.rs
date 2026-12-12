//! The lineage of each head declaration through the history window: what each commit added to it
//! and removed from it.

use crate::config::Policy;
use crate::model::{Evolution, Program};

pub fn trace(_program: &Program, _policy: &Policy) -> Evolution {
    Evolution::default()
}
