//! The closed part of the program: the functions and types every use of which slopzero sees.

use crate::model::{Coverage, Frontier, Program};
use std::collections::BTreeSet;

pub fn find(program: &Program) -> Frontier {
    Frontier { closed: vec![false; program.calls.functions.len()], closed_types: BTreeSet::new(), coverage: Coverage::default() }
}
