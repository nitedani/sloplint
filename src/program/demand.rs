//! Per function, the sites that feed it: the calls that target it and the JSX elements that render it.

use crate::model::{Demand, Program};

pub fn index(program: &Program) -> Demand {
    let functions = program.calls.functions.len();
    Demand { callers: vec![Vec::new(); functions], renders: vec![Vec::new(); functions] }
}
