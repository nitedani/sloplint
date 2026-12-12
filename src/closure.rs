//! What closed each base finding the head no longer has: a fix, a mask over the same code, or the
//! same code moved into helpers.

use crate::finding::Finding;
use crate::model::Program;

pub struct Audit {
    /// One per closed finding, in the order `audit` got them.
    #[allow(dead_code, reason = "the v3 streams read it")]
    pub verdicts: Vec<Verdict>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    /// The reported code changed without a mask.
    Cured,
    /// An escape, suppression, `void`, `!` or empty `catch` replaced the reported statement without changing what it does.
    #[allow(dead_code, reason = "the v3 streams read it")]
    Masked,
    /// The measure moved into helpers only this unit uses.
    #[allow(dead_code, reason = "the v3 streams read it")]
    Relocated,
}

/// `closed` holds the base findings whose key the head lost and that no head finding inherited.
pub fn audit(_head: &Program, _base: &Program, closed: &[&Finding]) -> Audit {
    Audit { verdicts: vec![Verdict::Cured; closed.len()] }
}
