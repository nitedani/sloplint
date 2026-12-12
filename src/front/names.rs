//! The member names one file reads, writes, and writes as string literals.

use super::local::Cx;
use crate::model::NameUses;

pub fn names(_cx: &Cx) -> NameUses {
    NameUses::default()
}
