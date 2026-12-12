//! The program as a graph: cycles between workspace packages, clusters of callables in a file, and
//! slices of a function with the private helpers only it calls.

use crate::model::{Geometry, Program};

pub fn measure(_program: &Program) -> Geometry {
    Geometry::default()
}
