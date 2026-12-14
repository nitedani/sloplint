//! Plain-data facts and pure-Rust DFA product-automaton language-equivalence prover
//! for repeated constant extension-matcher regular expressions (`duplicate-regexp-language`).

use crate::finding::Span;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Maximum number of alternation branches supported in an extension-matcher regex.
pub const MAX_ALTERNATIVES: usize = 64;

/// Maximum number of reachable product-automaton states explored before failing closed.
pub const MAX_PRODUCT_STATES: usize = 4096;

const MAX_EXTENSION_LEN: usize = 32;

/// Canonical grouping key: `(allow_query, effective_case_insensitive, sorted_unique_extensions)`.
pub type CanonicalExtensionKey = (bool, bool, Vec<String>);

/// All constant extension-matcher regex declarations and module safety hazards in one file.
#[derive(Clone, Debug, Default)]
pub struct RegExpLanguageFacts {
    pub decls: Vec<RegExpConstDecl>,
    /// Import indices (into `FileFacts::imports`) whose namespace binding is enumerated or escaped.
    pub namespace_enumerated_imports: Vec<usize>,
    /// True if this file contains dynamic/reflection hazards (`eval`, `with`, or `RegExp` prototype mutation).
    pub has_reflection_hazard: bool,
}

/// One `.test(arg)` call referencing a module-level constant regex binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegExpTestCall {
    /// Exact byte span `[start, end)` of the receiver identifier (e.g. `cssFileRE`).
    pub receiver_span: (u32, u32),
    /// Exact byte span `[start, end)` of the enclosing `re.test(arg)` call expression.
    pub call_span: (u32, u32),
    /// Exact byte span `[start, end)` of the single argument expression passed to `.test(...)`.
    pub arg_span: (u32, u32),
    /// True when this `.test(...)` call sits inside a TypeScript `as` or `<T>` type assertion.
    pub in_type_assertion: bool,
}

/// One private module-level constant extension-matcher regex whose every reference is `.test(...)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegExpConstDecl {
    pub name: String,
    pub span: Span,
    /// Exact byte span `[start, end)` of the enclosing top-level `const` statement.
    pub decl_stmt_span: (u32, u32),
    /// Exact byte spans `[start, end)` of private single-use local string/array `const` helper
    /// statements referenced exclusively by this regex's initializer.
    pub helper_stmt_spans: Vec<(u32, u32)>,
    pub matcher: ExtensionMatcher,
    pub test_calls: Vec<RegExpTestCall>,
}

/// Parsed representation of a supported extension-matcher regular expression:
/// `\.(ext1|ext2|...)($|\?)`, `\.(ext1|ext2|...)$`, `\.ext1($|\?)`, or `\.ext1$`,
/// with optional `i` flag and no stateful flags (`g`/`y`), backreferences, or lookbehinds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExtensionMatcher {
    pub pattern: String,
    pub flags: String,
    pub extensions: Vec<String>,
    pub allow_query: bool,
    pub case_insensitive: bool,
}

impl ExtensionMatcher {
    /// Parse a regex pattern and flags string into an `ExtensionMatcher`, or `None` if unsupported.
    pub fn parse(pattern: &str, flags: &str) -> Option<Self> {
        let case_insensitive = match flags {
            "" => false,
            "i" => true,
            _ => return None,
        };

        let rest = pattern.strip_prefix(r"\.")?;
        let (body, allow_query) = if let Some(b) = rest
            .strip_suffix(r"($|\?)")
            .or_else(|| rest.strip_suffix(r"(\?|$)"))
            .or_else(|| rest.strip_suffix(r"(?:$|\?)"))
            .or_else(|| rest.strip_suffix(r"(?:\?|$)"))
        {
            (b, true)
        } else {
            let b = rest.strip_suffix('$')?;
            (b, false)
        };

        let inner = if let Some(inner) = body.strip_prefix("(?:").and_then(|s| s.strip_suffix(')')) {
            inner
        } else if let Some(inner) = body.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            inner
        } else if !body.contains('|') {
            body
        } else {
            return None;
        };

        let parts: Vec<&str> = inner.split('|').collect();
        if parts.is_empty() || parts.len() > MAX_ALTERNATIVES {
            return None;
        }

        let mut extensions = Vec::with_capacity(parts.len());
        for part in parts {
            if part.is_empty() || part.len() > MAX_EXTENSION_LEN {
                return None;
            }
            if !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
                return None;
            }
            extensions.push(part.to_string());
        }

        Some(Self { pattern: pattern.to_string(), flags: flags.to_string(), extensions, allow_query, case_insensitive })
    }

    /// Canonical grouping key independent of alternative order or duplicate branches.
    pub fn canonical_key(&self) -> CanonicalExtensionKey {
        let has_ascii_letter = self.extensions.iter().any(|e| e.bytes().any(|b| b.is_ascii_alphabetic()));
        let effective_ci = self.case_insensitive && has_ascii_letter;
        let mut exts: Vec<String> = self.extensions.iter().map(|e| if effective_ci { e.to_ascii_lowercase() } else { e.clone() }).collect();
        exts.sort();
        exts.dedup();
        (self.allow_query, effective_ci, exts)
    }

    /// Render a clean deduplicated JS/TS regex literal preserving first-seen extension order.
    pub fn render_literal(&self) -> String {
        let mut seen = BTreeSet::new();
        let mut ordered = Vec::with_capacity(self.extensions.len());
        for ext in &self.extensions {
            let key = if self.case_insensitive { ext.to_ascii_lowercase() } else { ext.clone() };
            if seen.insert(key) {
                ordered.push(ext.as_str());
            }
        }
        let body = if ordered.len() == 1 { ordered[0].to_string() } else { format!("({})", ordered.join("|")) };
        let suffix = if self.allow_query { r"($|\?)" } else { "$" };
        let flags = if self.case_insensitive { "i" } else { "" };
        format!(r"/\.{body}{suffix}/{flags}")
    }

    /// Run the exact compiled DFA on `input`.
    pub fn accepts(&self, input: &str) -> bool {
        let dfa = CompiledDfa::build(self);
        let mut state = dfa.start;
        for ch in input.chars() {
            state = dfa.step(state, ch);
        }
        dfa.accept[state]
    }
}

/// Failure returned when the DFA product-automaton equivalence proof does not succeed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EquivalenceError {
    /// Found a shortest distinguishing string where one DFA accepts and the other rejects.
    Counterexample { shortest: String, left_accepts: bool, right_accepts: bool, states_visited: usize },
    /// Exhausted the product-automaton state budget without completing the proof.
    StateLimitExceeded { states_visited: usize },
}

struct CompiledDfa {
    start: usize,
    dot_state: usize,
    absorbing: Option<usize>,
    case_insensitive: bool,
    accept: Vec<bool>,
    /// Transition map per prefix state for characters that advance a known prefix.
    prefix_next: Vec<BTreeMap<char, usize>>,
}

impl CompiledDfa {
    fn build(matcher: &ExtensionMatcher) -> Self {
        let words: BTreeSet<String> = matcher
            .extensions
            .iter()
            .map(|ext| {
                let norm = if matcher.case_insensitive { ext.to_ascii_lowercase() } else { ext.clone() };
                format!(".{norm}")
            })
            .collect();

        // Collect all distinct prefixes starting from `""` and `"."`.
        let mut prefix_set = BTreeSet::new();
        prefix_set.insert(String::new());
        for word in &words {
            for len in 1..=word.len() {
                prefix_set.insert(word[..len].to_string());
            }
        }

        let mut prefixes: Vec<String> = Vec::with_capacity(prefix_set.len());
        let mut prefix_ids: BTreeMap<String, usize> = BTreeMap::new();
        // Keep `""` at state 0 and `"."` at state 1 for direct indexing.
        prefix_ids.insert(String::new(), 0);
        prefixes.push(String::new());
        if prefix_set.contains(".") {
            prefix_ids.insert(".".to_string(), 1);
            prefixes.push(".".to_string());
        }
        for p in prefix_set {
            if !prefix_ids.contains_key(&p) {
                let id = prefixes.len();
                prefix_ids.insert(p.clone(), id);
                prefixes.push(p);
            }
        }

        let dot_state = prefix_ids.get(".").copied().unwrap_or(0);
        let mut accept: Vec<bool> = prefixes.iter().map(|p| words.contains(p)).collect();
        let mut prefix_next: Vec<BTreeMap<char, usize>> = vec![BTreeMap::new(); prefixes.len()];

        for (id, p) in prefixes.iter().enumerate() {
            if p.is_empty() {
                continue;
            }
            for (next_p, &next_id) in &prefix_ids {
                if next_p.len() == p.len() + 1
                    && let Some(suffix) = next_p.strip_prefix(p.as_str())
                    && let Some(ch) = suffix.chars().next()
                {
                    prefix_next[id].insert(ch, next_id);
                }
            }
        }

        let absorbing = if matcher.allow_query {
            let id = accept.len();
            accept.push(true);
            prefix_next.push(BTreeMap::new());
            Some(id)
        } else {
            None
        };

        Self { start: 0, dot_state, absorbing, case_insensitive: matcher.case_insensitive, accept, prefix_next }
    }

    fn step(&self, state: usize, raw_ch: char) -> usize {
        if self.absorbing == Some(state) {
            return state;
        }
        let ch = if self.case_insensitive { raw_ch.to_ascii_lowercase() } else { raw_ch };
        if let Some(abs) = self.absorbing
            && ch == '?'
            && self.accept[state]
        {
            return abs;
        }
        if ch == '.' {
            return self.dot_state;
        }
        self.prefix_next[state].get(&ch).copied().unwrap_or(self.start)
    }
}

/// Partition UTF-16 code units into exact behavioral equivalence classes across both DFAs:
/// every literal extension character (both cases when either matcher is case-insensitive),
/// `.`, `?`, and one representative "other" character.
fn partition_alphabet(left: &ExtensionMatcher, right: &ExtensionMatcher) -> Vec<char> {
    let any_ci = left.case_insensitive || right.case_insensitive;
    let mut chars = BTreeSet::new();
    chars.insert('.');
    chars.insert('?');
    for ext in left.extensions.iter().chain(&right.extensions) {
        for ch in ext.chars() {
            chars.insert(ch);
            if any_ci && ch.is_ascii_alphabetic() {
                chars.insert(ch.to_ascii_lowercase());
                chars.insert(ch.to_ascii_uppercase());
            }
        }
    }
    for sentinel in ['_', '~', '!', '\x01'] {
        if !chars.contains(&sentinel) {
            chars.insert(sentinel);
            break;
        }
    }
    chars.into_iter().collect()
}

/// Prove exact language equality of `left` and `right` over all UTF-16 strings via bounded
/// breadth-first product-automaton search (capped at [`MAX_PRODUCT_STATES`]).
///
/// Returns `Ok(states_visited)` iff `L(left) == L(right)` on every string, or `Err` with the
/// shortest distinguishing counterexample string (e.g. `".styl"`).
pub fn prove_dfa_equivalence(left: &ExtensionMatcher, right: &ExtensionMatcher) -> Result<usize, EquivalenceError> {
    prove_dfa_equivalence_bounded(left, right, MAX_PRODUCT_STATES)
}

fn prove_dfa_equivalence_bounded(left: &ExtensionMatcher, right: &ExtensionMatcher, max_states: usize) -> Result<usize, EquivalenceError> {
    let dfa_l = CompiledDfa::build(left);
    let dfa_r = CompiledDfa::build(right);
    let alphabet = partition_alphabet(left, right);

    let mut seen: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut parents: Vec<Option<(usize, char)>> = Vec::new();
    let mut queue: VecDeque<(usize, usize, usize)> = VecDeque::new();

    seen.insert((dfa_l.start, dfa_r.start), 0);
    parents.push(None);
    queue.push_back((dfa_l.start, dfa_r.start, 0));

    let mut visited = 0usize;
    while let Some((ql, qr, node_idx)) = queue.pop_front() {
        visited += 1;
        if visited > max_states {
            return Err(EquivalenceError::StateLimitExceeded { states_visited: visited - 1 });
        }
        let acc_l = dfa_l.accept[ql];
        let acc_r = dfa_r.accept[qr];
        if acc_l != acc_r {
            let mut chars = Vec::new();
            let mut cur = node_idx;
            while let Some((prev, ch)) = parents[cur] {
                chars.push(ch);
                cur = prev;
            }
            chars.reverse();
            let shortest: String = chars.into_iter().collect();
            return Err(EquivalenceError::Counterexample { shortest, left_accepts: acc_l, right_accepts: acc_r, states_visited: visited });
        }
        for &ch in &alphabet {
            let nl = dfa_l.step(ql, ch);
            let nr = dfa_r.step(qr, ch);
            if let std::collections::btree_map::Entry::Vacant(entry) = seen.entry((nl, nr)) {
                let next_idx = parents.len();
                entry.insert(next_idx);
                parents.push(Some((node_idx, ch)));
                queue.push_back((nl, nr, next_idx));
            }
        }
    }

    Ok(visited)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vike_complete_pattern_proves_equivalent_and_dropped_styl_returns_dot_styl() {
        let full = ExtensionMatcher::parse(r"\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\?)", "").unwrap();
        let reordered = ExtensionMatcher::parse(r"\.(postcss|pcss|stylus|styl|scss|sass|less|css)(\?|$)", "").unwrap();
        let dropped_styl = ExtensionMatcher::parse(r"\.(css|less|sass|scss|stylus|pcss|postcss)($|\?)", "").unwrap();

        let states = prove_dfa_equivalence(&full, &reordered).expect("reordered alternatives must prove equal");
        assert_eq!(states, 32, "expected exact 32 reachable product states for 8 CSS extensions");

        let err = prove_dfa_equivalence(&full, &dropped_styl).expect_err("dropping .styl must fail equivalence");
        assert_eq!(
            err,
            EquivalenceError::Counterexample {
                shortest: ".styl".to_string(),
                left_accepts: true,
                right_accepts: false,
                states_visited: 27,
            }
        );
        assert!(full.accepts("a/b/foo.styl"));
        assert!(full.accepts("foo.styl?inline"));
        assert!(!dropped_styl.accepts("foo.styl"));
        assert!(dropped_styl.accepts("foo.stylus"));
    }

    #[test]
    fn case_sensitivity_and_query_suffix_distinguished() {
        let with_query = ExtensionMatcher::parse(r"\.(css|scss)($|\?)", "").unwrap();
        let end_only = ExtensionMatcher::parse(r"\.(css|scss)$", "").unwrap();
        let err = prove_dfa_equivalence(&with_query, &end_only).unwrap_err();
        assert!(matches!(
            err,
            EquivalenceError::Counterexample { ref shortest, left_accepts: true, right_accepts: false, .. }
                if shortest == ".css?"
        ));

        let ci = ExtensionMatcher::parse(r"\.css$", "i").unwrap();
        let cs = ExtensionMatcher::parse(r"\.css$", "").unwrap();
        let err_ci = prove_dfa_equivalence(&ci, &cs).unwrap_err();
        assert!(matches!(
            err_ci,
            EquivalenceError::Counterexample { ref shortest, left_accepts: true, right_accepts: false, .. }
                if shortest.eq_ignore_ascii_case(".css") && shortest != ".css"
        ));

        // Exact equality between `/\.(a|A)$/` and `/\.a$/i`.
        let explicit_cases = ExtensionMatcher::parse(r"\.(a|A)$", "").unwrap();
        let folded = ExtensionMatcher::parse(r"\.a$", "i").unwrap();
        assert!(prove_dfa_equivalence(&explicit_cases, &folded).is_ok());
    }

    #[test]
    fn rejects_unsupported_flags_and_features() {
        assert!(ExtensionMatcher::parse(r"\.(css|less)($|\?)", "g").is_none());
        assert!(ExtensionMatcher::parse(r"\.(css|less)($|\?)", "y").is_none());
        assert!(ExtensionMatcher::parse(r"\.(css|less)($|\?)", "m").is_none());
        assert!(ExtensionMatcher::parse(r"\.(css|\1)($|\?)", "").is_none());
        assert!(ExtensionMatcher::parse(r"(?<=foo)\.(css|less)$", "").is_none());
        assert!(ExtensionMatcher::parse(r"^\.(css|less)$", "").is_none());

        // > 64 alternatives rejected.
        let too_many = (0..65).map(|i| format!("e{i}")).collect::<Vec<_>>().join("|");
        assert!(ExtensionMatcher::parse(&format!(r"\.({too_many})$"), "").is_none());
        let at_cap = (0..64).map(|i| format!("e{i}")).collect::<Vec<_>>().join("|");
        assert!(ExtensionMatcher::parse(&format!(r"\.({at_cap})$"), "").is_some());
    }

    #[test]
    fn fails_closed_on_product_state_limit() {
        let full = ExtensionMatcher::parse(r"\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\?)", "").unwrap();
        assert_eq!(prove_dfa_equivalence_bounded(&full, &full, 10), Err(EquivalenceError::StateLimitExceeded { states_visited: 10 }));
    }
}
