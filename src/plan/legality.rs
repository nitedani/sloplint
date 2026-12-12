//! What a move may do, one definition each: the solvers read these to prune their candidates.

use crate::model::{DeclKind, Init, TopDecl, Use};

/// A new module of fewer lines is a file for a helper, which a person would rather not create.
pub const MICRO_LINES: u32 = 10;

/// A split keeping this many tenths of a module's lines where only the module reaches them
/// relocates the code without reducing coupling.
const RELOCATED_TENTHS: u32 = 9;

/// Whether a split that leaves `kept` of a module's `total` lines in the module and in new modules
/// only it imports merely relocated its code.
pub fn relocates(kept: u32, total: u32) -> bool {
    kept * 10 >= total * RELOCATED_TENTHS
}

/// It runs code at load, or is a `let`: what a reader sees depends on when its module loads.
pub fn ordered(decl: &TopDecl) -> bool {
    decl.init == Init::Effect || decl.kind == DeclKind::Let
}

/// `u` reads `target` while its module loads, so moving one of them away from the other changes
/// what it reads.
pub fn load_order_blocks(target: &TopDecl, u: &Use) -> bool {
    ordered(target) && u.value && u.at_load
}

#[cfg(test)]
mod tests {
    use super::relocates;

    #[test]
    fn a_split_relocates_from_nine_tenths_kept() {
        assert_eq!([relocates(89, 100), relocates(90, 100), relocates(370, 415), relocates(370, 410)], [false, true, false, true]);
    }
}
