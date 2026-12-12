//! The state a file holds outside React: class fields and module-level bindings it changes.

use super::local::Cx;
use crate::model::{ClassState, ModuleStateSlot};

pub fn class_states(_cx: &Cx) -> Vec<ClassState> {
    Vec::new()
}

pub fn module_state_slots(_cx: &Cx) -> Vec<ModuleStateSlot> {
    Vec::new()
}
