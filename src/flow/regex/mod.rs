//! Engine 4, regex automata: a pattern parsed as the language reads it, its defects, whether it can
//! match the empty string, and an input that makes a backtracking matcher take over a million
//! steps, proved on the pattern's automaton and checked by counting the paths the matcher walks.

mod ambiguity;
mod charset;
mod nfa;
mod syntax;

pub use ambiguity::{Attack, Growth};
pub use syntax::Defect;

/// A pattern with its flags, as `new RegExp(pattern, flags)` reads it.
pub struct Regex {
    parsed: syntax::Parsed,
    flags: syntax::Flags,
}

impl Regex {
    /// `None` for flags or a pattern the language rejects, or a pattern this parser does not read.
    pub fn parse(pattern: &str, flags: &str) -> Option<Regex> {
        let flags = syntax::Flags::parse(flags)?;
        Some(Regex { parsed: syntax::parse(pattern, flags)?, flags })
    }

    pub fn defects(&self) -> &[Defect] {
        &self.parsed.defects
    }

    /// Whether some match can be empty, which leaves `lastIndex` where it was.
    pub fn matches_empty(&self) -> bool {
        self.parsed.node.nullable()
    }

    /// An input on which a failing match backtracks for over a million steps; `None` when the
    /// pattern has none, or has a backreference or is too large to prove one for.
    pub fn attack(&self) -> Option<Attack> {
        ambiguity::attack(&nfa::build(&self.parsed.node, self.flags)?)
    }
}

/// The escapes in a string literal's source that the string drops but a pattern needs: in a
/// string `'\d'` is `d`, so `new RegExp('\d+')` reads `d+`.
pub fn lost_escapes(raw: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\'
            && let Some(next) = chars.next()
            && "dDwWsSbB.()[]{}*+?|^$pP".contains(next)
            && !out.iter().any(|e| e.ends_with(next))
        {
            out.push(format!("\\{next}"));
        }
    }
    out
}
