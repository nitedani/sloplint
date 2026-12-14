//! Crash-prefix and restart-recovery persistence simulation (`--study restart`).

use crate::model::Program;
use crate::study::StudyCase;

pub fn run(_head: &Program, _base: Option<&Program>) -> Vec<StudyCase> {
    Vec::new()
}
