//! Plain-data facts and pure-Rust symbolic generated-JS emitter algebra for
//! `scattered-import-emission`.
//!
//! Tracks JavaScript module-specifier import-emission fragments across source files,
//! records bounded Oxc ESM module-mode round-trip results over the 585-string alphabet
//! (`{'"', '\'', '\\', '\n', 'a', 'n', ' ', 'é'}`, lengths `0..=3`), and provides a
//! canonical symbolic concatenation algebra + 585-input concrete writer cross-check
//! for independent equivalence verification.

use crate::finding::Span;

/// Maximum number of import-emission slots analyzed in one package group.
pub const MAX_IMPORT_EMISSION_SLOTS: usize = 32;

/// Maximum number of distinct source files consolidated in one package group.
pub const MAX_IMPORT_EMISSION_FILES: usize = 8;

/// Maximum number of Oxc module-mode fragment round-trip checks per package group.
pub const MAX_IMPORT_EMISSION_FRAGMENT_CHECKS: usize = 32_768;

/// Exact 8-symbol alphabet used by the bounded module-specifier round-trip oracle.
pub const ROUND_TRIP_ALPHABET: [char; 8] = ['"', '\'', '\\', '\n', 'a', 'n', ' ', 'é'];

/// Maximum input length enumerated over `ROUND_TRIP_ALPHABET` (`0..=3`).
pub const ROUND_TRIP_MAX_LEN: usize = 3;

/// Exact number of test strings per slot: `1 + 8 + 64 + 512 = 585`.
pub const ROUND_TRIP_INPUTS_PER_SLOT: usize = 585;

/// Supported JavaScript module-specifier import-emission forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ImportEmissionForm {
    /// Side-effect import: `import ${spec}` / `import "${spec}"`.
    SideEffectImport,
    /// Default import: `import ${binding} from ${spec}` / `import ${binding} from "${spec}"`.
    DefaultImport,
    /// Dynamic import: `import(${spec})` / `import("${spec}")`.
    DynamicImport,
    /// Quoted module-specifier literal shared by import/export emission sites.
    QuotedSpecifier,
}

impl ImportEmissionForm {
    pub fn label(self) -> &'static str {
        match self {
            Self::SideEffectImport => "side-effect-import",
            Self::DefaultImport => "default-import",
            Self::DynamicImport => "dynamic-import",
            Self::QuotedSpecifier => "quoted-specifier",
        }
    }
}

/// Encoding used for the module specifier inside an import-emission slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SpecifierEncoding {
    /// Safe ECMAScript `JSON.stringify(expr)` literal encoding.
    JsonStringify,
    /// Raw quote interpolation (`"${expr}"` or `'${expr}'`).
    RawQuotes(char),
    /// Unquoted or non-JSON coercion (e.g. `String(expr)`).
    Other,
}

/// Bounded Oxc ESM module-mode round-trip verification summary for one slot.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RoundTripResult {
    pub checked: usize,
    pub invalid_or_wrong_shape: usize,
    pub different_decoded_name: usize,
    pub shortest_counterexample: Option<String>,
}

impl RoundTripResult {
    pub fn total_failures(&self) -> usize {
        self.invalid_or_wrong_shape + self.different_decoded_name
    }
}

/// How an import-emission fragment sits inside its enclosing expression for safe rewriting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportSiteHost {
    /// Entire expression `expr_span` is replaced directly by the helper call.
    WholeExpr,
    /// Fragment `[frag_start, frag_end)` inside a template literal is replaced by `${helper(...)}`.
    TemplateFragment { frag_start: u32, frag_end: u32 },
    /// Contiguous operands `[frag_start, frag_end)` inside a `+` string-concatenation chain.
    ConcatChain { frag_start: u32, frag_end: u32, lead_lit: Option<String>, tail_lit: Option<String> },
}

/// Metadata for an adjacent single-use immutable local temporary (`const tmp = <site>; ...use(tmp)...`)
/// that can be safely inlined at its sole read without altering evaluation order or line budget.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlineTempSite {
    pub name: String,
    pub decl_stmt_span: (u32, u32),
    pub single_use_span: (u32, u32),
}

/// One extracted JavaScript import-emission site in a source file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportEmissionSite {
    pub span: Span,
    pub form: ImportEmissionForm,
    pub encoding: SpecifierEncoding,
    /// Byte span `[start, end)` of the enclosing expression (template literal, `+` chain, or call).
    pub expr_span: (u32, u32),
    /// How this fragment maps onto `expr_span` for rewriting.
    pub host: ImportSiteHost,
    /// Exact source text of the module-specifier expression argument (trimmed).
    pub spec_expr_source: String,
    /// For `DefaultImport`, exact source text of the binding expression argument (trimmed).
    pub binding_expr_source: Option<String>,
    /// Static literal prefix prepended inside the specifier string (used for round-trip modeling).
    pub spec_static_prefix: String,
    /// Static literal suffix appended inside the specifier string (used for round-trip modeling).
    pub spec_static_suffix: String,
    /// Optional adjacent single-use immutable temporary eligible for safe inlining.
    pub inline_temp: Option<InlineTempSite>,
    /// Import indices (into `FileFacts::imports`) referenced by this site's proof path.
    pub proof_imports: Vec<usize>,
    /// Bounded Oxc ESM module-mode round-trip proof result over the 585-string alphabet.
    pub round_trip: RoundTripResult,
}

/// All extracted import-emission sites and safety hazards in one source file.
#[derive(Clone, Debug, Default)]
pub struct ImportEmissionFacts {
    pub sites: Vec<ImportEmissionSite>,
    /// Import indices (into `FileFacts::imports`) whose namespace binding is enumerated or escaped.
    pub namespace_enumerated_imports: Vec<usize>,
    /// True if the file shadows `JSON`/`String`, mutates `JSON.stringify`, or uses `eval`/`with`.
    pub has_hazard: bool,
}

/// One atomic piece inside a symbolic emitted-string concatenation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymbolicAtom {
    /// Fixed literal string bytes.
    Lit(String),
    /// Formal helper parameter (`0`-indexed) inside a leaf template.
    Param(usize),
    /// Unchanged caller input expression (whitespace-normalized canonical expression key).
    Expr(String),
    /// Exact ECMAScript `JSON.stringify(<inner>)` over a primitive string term.
    JsonStringify(SymbolicTerm),
    /// Exact ECMAScript `String(<inner>)` coercion (tracked to diagnose raw/broken encoders).
    StringCoerce(SymbolicTerm),
}

/// Ordered concatenation of symbolic string atoms, normalized by coalescing adjacent literals
/// and dropping empty string literals.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolicTerm {
    pub atoms: Vec<SymbolicAtom>,
}

impl SymbolicTerm {
    pub fn empty() -> Self {
        Self { atoms: Vec::new() }
    }

    pub fn lit(s: impl Into<String>) -> Self {
        let s = s.into();
        if s.is_empty() { Self::empty() } else { Self { atoms: vec![SymbolicAtom::Lit(s)] } }
    }

    pub fn from_atoms(atoms: Vec<SymbolicAtom>) -> Self {
        let mut out = Self { atoms: Vec::with_capacity(atoms.len()) };
        for atom in atoms {
            out.push(atom);
        }
        out
    }

    pub fn push(&mut self, atom: SymbolicAtom) {
        match atom {
            SymbolicAtom::Lit(s) if s.is_empty() => {}
            SymbolicAtom::Lit(s) => {
                if let Some(SymbolicAtom::Lit(prev)) = self.atoms.last_mut() {
                    prev.push_str(&s);
                } else {
                    self.atoms.push(SymbolicAtom::Lit(s));
                }
            }
            SymbolicAtom::JsonStringify(inner) => {
                self.atoms.push(SymbolicAtom::JsonStringify(inner.normalized()));
            }
            SymbolicAtom::StringCoerce(inner) => {
                let norm = inner.normalized();
                if norm.atoms.len() == 1
                    && let SymbolicAtom::Lit(s) = &norm.atoms[0]
                {
                    self.push(SymbolicAtom::Lit(s.clone()));
                } else if norm.atoms.is_empty() {
                    // `String("")` is `""`.
                } else {
                    self.atoms.push(SymbolicAtom::StringCoerce(norm));
                }
            }
            other => self.atoms.push(other),
        }
    }

    pub fn extend_term(&mut self, other: SymbolicTerm) {
        for atom in other.atoms {
            self.push(atom);
        }
    }

    pub fn normalized(self) -> Self {
        Self::from_atoms(self.atoms)
    }

    /// Substitute `Param(i)` with `args[i]`, returning `None` on out-of-bounds parameter index.
    pub fn instantiate(&self, args: &[SymbolicTerm]) -> Option<Self> {
        let mut out = Self::empty();
        for atom in &self.atoms {
            match atom {
                SymbolicAtom::Lit(s) => out.push(SymbolicAtom::Lit(s.clone())),
                SymbolicAtom::Param(idx) => {
                    let arg = args.get(*idx)?;
                    out.extend_term(arg.clone());
                }
                SymbolicAtom::Expr(e) => out.push(SymbolicAtom::Expr(e.clone())),
                SymbolicAtom::JsonStringify(inner) => {
                    out.push(SymbolicAtom::JsonStringify(inner.instantiate(args)?));
                }
                SymbolicAtom::StringCoerce(inner) => {
                    out.push(SymbolicAtom::StringCoerce(inner.instantiate(args)?));
                }
            }
        }
        Some(out)
    }

    /// Evaluate a symbolic term concretely by binding every `Param(i)` (or `Expr`) to concrete strings.
    pub fn eval_concrete(&self, param_values: &[&str], expr_value: &str) -> String {
        let mut out = String::new();
        for atom in &self.atoms {
            match atom {
                SymbolicAtom::Lit(s) => out.push_str(s),
                SymbolicAtom::Param(i) => {
                    if let Some(v) = param_values.get(*i) {
                        out.push_str(v);
                    }
                }
                SymbolicAtom::Expr(_) => out.push_str(expr_value),
                SymbolicAtom::JsonStringify(inner) => {
                    let evaluated = inner.eval_concrete(param_values, expr_value);
                    // `serde_json::to_string` matches ECMAScript QuoteJSONString on UTF-8 strings.
                    if let Ok(encoded) = serde_json::to_string(&evaluated) {
                        out.push_str(&encoded);
                    }
                }
                SymbolicAtom::StringCoerce(inner) => {
                    out.push_str(&inner.eval_concrete(param_values, expr_value));
                }
            }
        }
        out
    }
}

/// Parsed pure symbolic template of one helper function in the synthesized leaf module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafHelperTemplate {
    pub param_count: usize,
    pub body: SymbolicTerm,
}

/// Concrete 585-input disagreement summary between two symbolic terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConcreteDisagreement {
    pub total_inputs: usize,
    pub failing_inputs: usize,
    pub shortest_counterexample: String,
    pub expected_output: String,
    pub actual_output: String,
}

/// Enumerate all 585 strings of length `0..=3` over `ROUND_TRIP_ALPHABET` in shortest-first
/// lexicographic order.
pub fn enumerate_round_trip_inputs() -> Vec<String> {
    let mut out = Vec::with_capacity(ROUND_TRIP_INPUTS_PER_SLOT);
    out.push(String::new());
    for &c0 in &ROUND_TRIP_ALPHABET {
        out.push(c0.to_string());
    }
    for &c0 in &ROUND_TRIP_ALPHABET {
        for &c1 in &ROUND_TRIP_ALPHABET {
            let mut s = String::with_capacity(4);
            s.push(c0);
            s.push(c1);
            out.push(s);
        }
    }
    for &c0 in &ROUND_TRIP_ALPHABET {
        for &c1 in &ROUND_TRIP_ALPHABET {
            for &c2 in &ROUND_TRIP_ALPHABET {
                let mut s = String::with_capacity(6);
                s.push(c0);
                s.push(c1);
                s.push(c2);
                out.push(s);
            }
        }
    }
    out
}

/// Compare `expected` and `actual` symbolic terms across all 585 concrete alphabet inputs
/// (substituting each input string for every `Expr` and for `Param(spec_param)`).
pub fn find_concrete_disagreement(
    expected: &SymbolicTerm,
    actual: &SymbolicTerm,
    spec_param: usize,
    binding_sample: &str,
) -> Option<ConcreteDisagreement> {
    let inputs = enumerate_round_trip_inputs();
    let mut failing = 0usize;
    let mut first: Option<(String, String, String)> = None;

    for input in &inputs {
        let params: [&str; 2] = if spec_param == 0 { [input.as_str(), binding_sample] } else { [binding_sample, input.as_str()] };
        let exp = expected.eval_concrete(&params, input);
        let act = actual.eval_concrete(&params, input);
        if exp != act {
            failing += 1;
            if first.is_none() {
                first = Some((input.clone(), exp, act));
            }
        }
    }

    first.map(|(shortest_counterexample, expected_output, actual_output)| ConcreteDisagreement {
        total_inputs: inputs.len(),
        failing_inputs: failing,
        shortest_counterexample,
        expected_output,
        actual_output,
    })
}

/// Format a counterexample string concisely for diagnostics while preserving exact visible characters
/// (e.g. `"` renders as `` `"` ``, `\n` renders as `` `\n` ``).
pub fn format_counterexample(ce: &str) -> String {
    let mut escaped = String::with_capacity(ce.len() + 2);
    escaped.push('`');
    for ch in ce.chars() {
        match ch {
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\t' => escaped.push_str("\\t"),
            '`' => escaped.push_str("\\`"),
            other => escaped.push(other),
        }
    }
    escaped.push('`');
    escaped
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_alphabet_has_exact_585_inputs_in_shortest_first_order() {
        let inputs = enumerate_round_trip_inputs();
        assert_eq!(inputs.len(), ROUND_TRIP_INPUTS_PER_SLOT);
        assert_eq!(inputs[0], "");
        assert_eq!(inputs[1], "\"");
        assert_eq!(inputs[2], "'");
        assert_eq!(inputs[3], "\\");
        assert_eq!(inputs[4], "\n");
        assert_eq!(inputs[8], "é");
        assert_eq!(inputs[9], "\"\"");
    }

    #[test]
    fn raw_double_quote_writer_disagrees_on_exact_429_of_585_inputs_with_shortest_quote() {
        let safe_writer =
            SymbolicTerm::from_atoms(vec![SymbolicAtom::JsonStringify(SymbolicTerm::from_atoms(vec![SymbolicAtom::Param(0)]))]);
        let broken_writer = SymbolicTerm::from_atoms(vec![
            SymbolicAtom::Lit("\"".to_string()),
            SymbolicAtom::Param(0),
            SymbolicAtom::Lit("\"".to_string()),
        ]);

        assert_eq!(find_concrete_disagreement(&safe_writer, &safe_writer, 0, "_v"), None);

        let mismatch = find_concrete_disagreement(&safe_writer, &broken_writer, 0, "_v").expect("raw quote writer must disagree");
        assert_eq!(mismatch.total_inputs, 585);
        assert_eq!(mismatch.failing_inputs, 429);
        assert_eq!(mismatch.shortest_counterexample, "\"");
        assert_eq!(mismatch.expected_output, "\"\\\"\"");
        assert_eq!(mismatch.actual_output, "\"\"\"");
    }

    #[test]
    fn symbolic_term_normalizes_and_instantiates_helper_templates_byte_for_byte() {
        let helper = LeafHelperTemplate {
            param_count: 1,
            body: SymbolicTerm::from_atoms(vec![
                SymbolicAtom::Lit("import ".to_string()),
                SymbolicAtom::JsonStringify(SymbolicTerm::from_atoms(vec![SymbolicAtom::Param(0)])),
            ]),
        };

        let mut expanded = SymbolicTerm::lit("\n");
        expanded.extend_term(helper.body.instantiate(&[SymbolicTerm::from_atoms(vec![SymbolicAtom::Expr("url".to_string())])]).unwrap());

        let original = SymbolicTerm::from_atoms(vec![
            SymbolicAtom::Lit("\nimport ".to_string()),
            SymbolicAtom::JsonStringify(SymbolicTerm::from_atoms(vec![SymbolicAtom::Expr("url".to_string())])),
        ]);
        assert_eq!(expanded, original);
    }
}
