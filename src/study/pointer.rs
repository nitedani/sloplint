//! Pure-Rust Exact Node-Identity Local JSON Pointer Prover (`json-pointer-resolution-bug`).
//!
//! Evaluates extracted local `#/...` JSON Pointer resolvers against finite exact-node-identity
//! JSON trees across 6 query families (`576` in-scope decisions: direct definition `32`,
//! top-level property `32`, definition containing a property `128`, nested property `128`,
//! missing nested property `128`, scalar `type` through a definition `128`) plus a separate
//! explicit empty-token extension probe (`{"$defs":{"":false}}` with `#/$defs/`) and a
//! multi-escape global-replace check.
//!
//! Compares exact `NodeId` identity against an explicit `Missing` outcome so structurally equal
//! nodes cannot hide a wrong target and a rejecting Boolean `false` schema is never conflated with
//! a missing node. Emits `StudyStatus::Witness` with the shortest-fragment-first counterexample
//! only on mathematically proved bugs; `ExhaustiveWithinScope` and `Unknown` remain silent in CLI.

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const DIALECT_DEFS_KEYS: [&str; 2] = ["$defs", "definitions"];
pub const KEY_NAMES: [&str; 4] = ["a", "/", "~", "~1"];
pub const IN_SCOPE_DECISIONS: u64 = 576;

pub const MAX_TOKENS: usize = 8;
pub const MAX_TREE_NODES: usize = 64;
pub const MAX_QUERIES: usize = 4_096;
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PrefixHandling {
    /// Strips leading `#` (`ref.slice(1)` / `ref.replace(/^#/, "")`), then validates `""` or `"/..."`.
    StripHash,
    /// Strips leading `#/` (`ref.slice(2)` / `ref.replace(/^#\//, "")`), handling `"#"` separately.
    StripHashSlash,
    /// Accepts raw pointer with optional `#` prefix.
    StripHashOptional,
}

impl PrefixHandling {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StripHash => "strip-hash",
            Self::StripHashSlash => "strip-hash-slash",
            Self::StripHashOptional => "strip-hash-optional",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EmptyTokenMode {
    /// Filters out empty tokens (`.filter(Boolean)`, `.filter(s => s.length > 0)`, `if (!seg) continue`).
    FilterEmpty,
    /// Preserves interior and trailing empty tokens per RFC 6901.
    PreserveEmpty,
}

impl EmptyTokenMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FilterEmpty => "filter-empty",
            Self::PreserveEmpty => "preserve-empty",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EscapeDecodeMode {
    /// RFC 6901 order: global `~1` -> `/` before global `~0` -> `~` (or single-pass regex/scanner).
    Rfc6901,
    /// Reversed order: `~0` -> `~` before `~1` -> `/`, turning `~01` into `/` instead of `~1`.
    ReversedOrder,
    /// Decodes `~1`/`~0` on the pointer string before splitting on `/`.
    DecodeBeforeSplit,
    /// Performs no RFC 6901 `~1`/`~0` unescaping on segments.
    Missing,
    /// Decodes only `~1` -> `/` and omits `~0` -> `~`.
    OnlySlash,
    /// Decodes only `~0` -> `~` and omits `~1` -> `/`.
    OnlyTilde,
    /// Uses non-global `.replace("~1", "/")` or `.replace(/~1/, "/")` (only replaces first escape).
    NonGlobal,
}

impl EscapeDecodeMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Rfc6901 => "rfc6901 (~1 then ~0, global)",
            Self::ReversedOrder => "reversed (~0 before ~1)",
            Self::DecodeBeforeSplit => "decode-before-split",
            Self::Missing => "missing-decode",
            Self::OnlySlash => "only-slash (~1 only)",
            Self::OnlyTilde => "only-tilde (~0 only)",
            Self::NonGlobal => "non-global-replace",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TraversalMode {
    /// Loops over every reference token from root.
    FullLoop {
        /// False when a truthiness check (`if (!cur)` / `if (!next)`) rejects `false` Boolean leaves.
        accepts_falsy_leaf: bool,
        /// True when own-property lookup (`Object.hasOwn`, `hasOwnProperty.call`, `in`) guards each step.
        checks_own_property: bool,
    },
    /// Fixed single-hop lookup (`segments[0]`, `segments[1]`), ignoring remaining tokens.
    FixedDefLookup {
        /// True when truthiness (`if (!defs[name])`) rejects `false` Boolean leaves.
        rejects_falsy_leaf: bool,
        /// True when `segments[0]` is restricted to `"$defs"` / `"definitions"`.
        restricts_to_defs_key: bool,
    },
}

impl TraversalMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FullLoop { accepts_falsy_leaf: true, checks_own_property: true } => "full-loop-own-property",
            Self::FullLoop { accepts_falsy_leaf: true, checks_own_property: false } => "full-loop-indexed",
            Self::FullLoop { accepts_falsy_leaf: false, .. } => "full-loop-falsy-reject",
            Self::FixedDefLookup { rejects_falsy_leaf: true, .. } => "fixed-def-lookup-falsy-reject",
            Self::FixedDefLookup { rejects_falsy_leaf: false, .. } => "fixed-def-lookup",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TerminalContract {
    /// JSON Schema `$ref` resolver: valid targets are non-array objects or booleans.
    JsonSchema { validates_schema_terminal: bool, rejects_boolean_terminal: bool },
    /// Generic RFC 6901 JSON Pointer resolver: any JSON value (including scalars) is valid.
    AnyJsonValue,
}

impl TerminalContract {
    pub const fn label(self) -> &'static str {
        match self {
            Self::JsonSchema { validates_schema_terminal: true, rejects_boolean_terminal: false } => "json-schema-validated",
            Self::JsonSchema { rejects_boolean_terminal: true, .. } => "json-schema-rejects-boolean",
            Self::JsonSchema { validates_schema_terminal: false, .. } => "json-schema-unvalidated",
            Self::AnyJsonValue => "any-json-value",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallerEvidence {
    pub path: String,
    pub fn_name: String,
    pub reads_dollar_ref: bool,
    pub converts_result: bool,
    pub caches_by_ref: bool,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PointerResolverIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub site: StudySite,
    pub decode_site: Option<StudySite>,
    pub traversal_site: Option<StudySite>,
    pub terminal_site: Option<StudySite>,
    pub caller: Option<CallerEvidence>,
    pub prefix: PrefixHandling,
    pub empty_tokens: EmptyTokenMode,
    pub decode: EscapeDecodeMode,
    pub traversal: TraversalMode,
    pub terminal: TerminalContract,
    /// True when the resolver explicitly documents an RFC 6901 empty-key contract so filtering out
    /// empty tokens is an in-contract failure.
    pub explicit_empty_key_contract: bool,
    /// Non-empty when a soundness blocker prevents an exact proof (`StudyStatus::Unknown`).
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Exact Node-Identity JSON Tree
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct NodeId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonNode {
    Bool(bool),
    Str(String),
    Object(Vec<(String, NodeId)>),
}

#[derive(Debug, Clone)]
pub struct JsonTree {
    nodes: Vec<JsonNode>,
    root: NodeId,
}

impl JsonTree {
    fn new() -> Self {
        Self { nodes: Vec::with_capacity(16), root: NodeId(0) }
    }

    fn alloc(&mut self, node: JsonNode) -> Result<NodeId, String> {
        if self.nodes.len() >= MAX_TREE_NODES {
            return Err(format!("JSON tree exceeded {MAX_TREE_NODES}-node bound"));
        }
        let id = NodeId(self.nodes.len());
        self.nodes.push(node);
        Ok(id)
    }

    fn set_root(&mut self, root: NodeId) {
        self.root = root;
    }

    pub fn node(&self, id: NodeId) -> &JsonNode {
        &self.nodes[id.0]
    }

    pub fn get_own(&self, id: NodeId, key: &str) -> Option<NodeId> {
        match &self.nodes[id.0] {
            JsonNode::Object(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| *v),
            _ => None,
        }
    }

    pub fn render(&self, id: NodeId) -> String {
        match &self.nodes[id.0] {
            JsonNode::Bool(b) => b.to_string(),
            JsonNode::Str(s) => serde_json::to_string(s).unwrap_or_else(|_| format!("\"{s}\"")),
            JsonNode::Object(entries) => {
                let mut out = String::from("{");
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let ek = serde_json::to_string(k).unwrap_or_else(|_| format!("\"{k}\""));
                    out.push_str(&ek);
                    out.push(':');
                    out.push_str(&self.render(*v));
                }
                out.push('}');
                out
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LeafKind {
    False,
    True,
    StringSchema,
    IntegerSchema,
}

impl LeafKind {
    const ALL: [Self; 4] = [Self::False, Self::True, Self::StringSchema, Self::IntegerSchema];

    fn alloc(self, tree: &mut JsonTree) -> Result<NodeId, String> {
        match self {
            Self::False => tree.alloc(JsonNode::Bool(false)),
            Self::True => tree.alloc(JsonNode::Bool(true)),
            Self::StringSchema => {
                let s = tree.alloc(JsonNode::Str("string".to_string()))?;
                tree.alloc(JsonNode::Object(vec![("type".to_string(), s)]))
            }
            Self::IntegerSchema => {
                let s = tree.alloc(JsonNode::Str("integer".to_string()))?;
                tree.alloc(JsonNode::Object(vec![("type".to_string(), s)]))
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolveOutcome {
    /// Reached an exact node by unique `NodeId` identity.
    Node(NodeId),
    /// Missing key, non-object step, or rejected non-schema terminal.
    Missing,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum QueryFamily {
    DirectDefinition,
    TopLevelProperty,
    DefinitionContainingProperty,
    NestedProperty,
    MissingNestedProperty,
    ScalarTypeThroughDefinition,
}

impl QueryFamily {
    pub const ALL: [Self; 6] = [
        Self::DirectDefinition,
        Self::TopLevelProperty,
        Self::DefinitionContainingProperty,
        Self::NestedProperty,
        Self::MissingNestedProperty,
        Self::ScalarTypeThroughDefinition,
    ];

    pub const fn key(self) -> &'static str {
        match self {
            Self::DirectDefinition => "direct",
            Self::TopLevelProperty => "outside",
            Self::DefinitionContainingProperty => "parent",
            Self::NestedProperty => "nested",
            Self::MissingNestedProperty => "missing",
            Self::ScalarTypeThroughDefinition => "scalar",
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::DirectDefinition => "Direct definition",
            Self::TopLevelProperty => "Top-level property",
            Self::DefinitionContainingProperty => "Definition containing a property",
            Self::NestedProperty => "Nested property",
            Self::MissingNestedProperty => "Missing nested property",
            Self::ScalarTypeThroughDefinition => "Scalar `type` through a definition",
        }
    }

    pub const fn index(self) -> usize {
        match self {
            Self::DirectDefinition => 0,
            Self::TopLevelProperty => 1,
            Self::DefinitionContainingProperty => 2,
            Self::NestedProperty => 3,
            Self::MissingNestedProperty => 4,
            Self::ScalarTypeThroughDefinition => 5,
        }
    }
}

/// Independently encodes reference tokens into an RFC 6901 URI fragment `#/...` one escaped
/// character at a time (`~` -> `~0`, `/` -> `~1`).
pub fn encode_pointer(tokens: &[&str]) -> String {
    let mut out = String::from("#");
    for token in tokens {
        out.push('/');
        for ch in token.chars() {
            match ch {
                '~' => out.push_str("~0"),
                '/' => out.push_str("~1"),
                _ => out.push(ch),
            }
        }
    }
    out
}

/// Exact RFC 6901 reference oracle on `tree`.
fn oracle_resolve(tree: &JsonTree, tokens: &[&str], reject_scalar_schema: bool) -> Result<ResolveOutcome, String> {
    if tokens.len() > MAX_TOKENS {
        return Err(format!("token count {} exceeded {MAX_TOKENS}-token bound", tokens.len()));
    }
    let mut cur = tree.root;
    for &tok in tokens {
        let Some(next) = tree.get_own(cur, tok) else {
            return Ok(ResolveOutcome::Missing);
        };
        cur = next;
    }
    if reject_scalar_schema && !matches!(tree.node(cur), JsonNode::Bool(_) | JsonNode::Object(_)) {
        return Ok(ResolveOutcome::Missing);
    }
    Ok(ResolveOutcome::Node(cur))
}

/// Evaluates the extracted resolver IR on `(tree, defs_key, fragment)`.
fn eval_resolver(ir: &PointerResolverIr, tree: &JsonTree, defs_key: &str, fragment: &str) -> (ResolveOutcome, String) {
    let Some(rest) = fragment.strip_prefix('#') else {
        return (ResolveOutcome::Missing, fragment.to_string());
    };
    if rest.is_empty() {
        return (apply_terminal(tree, tree.root, ir.terminal), String::new());
    }
    if !rest.starts_with('/') {
        return (ResolveOutcome::Missing, rest.to_string());
    }

    let decoded_tokens: Vec<String> = match ir.decode {
        EscapeDecodeMode::DecodeBeforeSplit => {
            let unescaped = rest.replace("~1", "/").replace("~0", "~");
            match ir.empty_tokens {
                EmptyTokenMode::FilterEmpty => unescaped.split('/').filter(|s| !s.is_empty()).map(str::to_string).collect(),
                EmptyTokenMode::PreserveEmpty => unescaped.strip_prefix('/').unwrap_or(&unescaped).split('/').map(str::to_string).collect(),
            }
        }
        mode => {
            let raw_segments: Vec<&str> = match ir.empty_tokens {
                EmptyTokenMode::FilterEmpty => rest.split('/').filter(|s| !s.is_empty()).collect(),
                EmptyTokenMode::PreserveEmpty => rest[1..].split('/').collect(),
            };
            raw_segments.into_iter().map(|seg| decode_segment(seg, mode)).collect()
        }
    };

    match ir.traversal {
        TraversalMode::FixedDefLookup { rejects_falsy_leaf, restricts_to_defs_key } => {
            if decoded_tokens.is_empty() {
                return (apply_terminal(tree, tree.root, ir.terminal), String::new());
            }
            if restricts_to_defs_key && decoded_tokens[0] != defs_key {
                return (ResolveOutcome::Missing, encode_pointer_owned(&decoded_tokens));
            }
            let Some(container) = tree.get_own(tree.root, &decoded_tokens[0]) else {
                return (ResolveOutcome::Missing, encode_pointer_owned(&decoded_tokens));
            };
            let Some(def_name) = decoded_tokens.get(1) else {
                return (ResolveOutcome::Missing, String::new());
            };
            let Some(def_id) = tree.get_own(container, def_name) else {
                return (ResolveOutcome::Missing, encode_pointer_owned(&decoded_tokens[1..]));
            };
            let remaining = if decoded_tokens.len() > 2 { encode_pointer_owned(&decoded_tokens[2..]) } else { String::new() };
            if rejects_falsy_leaf && matches!(tree.node(def_id), JsonNode::Bool(false)) {
                return (ResolveOutcome::Missing, remaining);
            }
            (apply_terminal(tree, def_id, ir.terminal), remaining)
        }
        TraversalMode::FullLoop { accepts_falsy_leaf, checks_own_property: _ } => {
            let mut cur = tree.root;
            for (idx, key) in decoded_tokens.iter().enumerate() {
                let Some(next) = tree.get_own(cur, key) else {
                    return (ResolveOutcome::Missing, encode_pointer_owned(&decoded_tokens[idx..]));
                };
                if !accepts_falsy_leaf && matches!(tree.node(next), JsonNode::Bool(false)) {
                    return (ResolveOutcome::Missing, encode_pointer_owned(&decoded_tokens[idx..]));
                }
                cur = next;
            }
            (apply_terminal(tree, cur, ir.terminal), String::new())
        }
    }
}

fn decode_segment(seg: &str, mode: EscapeDecodeMode) -> String {
    match mode {
        EscapeDecodeMode::Rfc6901 => seg.replace("~1", "/").replace("~0", "~"),
        EscapeDecodeMode::ReversedOrder => seg.replace("~0", "~").replace("~1", "/"),
        EscapeDecodeMode::Missing => seg.to_string(),
        EscapeDecodeMode::OnlySlash => seg.replace("~1", "/"),
        EscapeDecodeMode::OnlyTilde => seg.replace("~0", "~"),
        EscapeDecodeMode::NonGlobal => seg.replacen("~1", "/", 1).replacen("~0", "~", 1),
        EscapeDecodeMode::DecodeBeforeSplit => seg.to_string(),
    }
}

fn encode_pointer_owned(tokens: &[String]) -> String {
    let refs: Vec<&str> = tokens.iter().map(String::as_str).collect();
    encode_pointer(&refs)
}

fn apply_terminal(tree: &JsonTree, id: NodeId, terminal: TerminalContract) -> ResolveOutcome {
    match terminal {
        TerminalContract::AnyJsonValue => ResolveOutcome::Node(id),
        TerminalContract::JsonSchema { validates_schema_terminal, rejects_boolean_terminal } => {
            if rejects_boolean_terminal && matches!(tree.node(id), JsonNode::Bool(_)) {
                return ResolveOutcome::Missing;
            }
            if validates_schema_terminal && !matches!(tree.node(id), JsonNode::Bool(_) | JsonNode::Object(_)) {
                return ResolveOutcome::Missing;
            }
            ResolveOutcome::Node(id)
        }
    }
}

fn scalar_contract_rejects_non_schema(ir: &PointerResolverIr) -> bool {
    match ir.terminal {
        TerminalContract::AnyJsonValue => false,
        TerminalContract::JsonSchema { validates_schema_terminal, .. } => {
            validates_schema_terminal || matches!(ir.traversal, TraversalMode::FixedDefLookup { .. })
        }
    }
}

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FamilyCounts {
    pub family: QueryFamily,
    pub total: u64,
    pub wrong: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PointerWitness {
    pub fragment: String,
    pub family: String,
    pub doc_json: String,
    pub actual: String,
    pub expected: String,
    pub remaining_suffix: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtensionProbeResult {
    pub total: u64,
    pub wrong: u64,
    pub witness: Option<PointerWitness>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PointerProof {
    pub total_decisions: u64,
    pub wrong_decisions: u64,
    pub families: [FamilyCounts; 6],
    pub shortest_witness: Option<PointerWitness>,
    pub empty_token_extension: ExtensionProbeResult,
    pub multi_escape_extension: ExtensionProbeResult,
}

impl PointerProof {
    pub fn has_default_cli_bug(&self, ir: &PointerResolverIr) -> bool {
        self.wrong_decisions > 0
            || self.multi_escape_extension.wrong > 0
            || (ir.explicit_empty_key_contract && self.empty_token_extension.wrong > 0)
    }

    pub fn primary_witness(&self, ir: &PointerResolverIr) -> Option<&PointerWitness> {
        if let Some(ref w) = self.shortest_witness {
            return Some(w);
        }
        if let Some(ref w) = self.multi_escape_extension.witness {
            return Some(w);
        }
        if ir.explicit_empty_key_contract {
            return self.empty_token_extension.witness.as_ref();
        }
        None
    }
}

/// Evaluates an extracted `PointerResolverIr` across all 6 core query families (`576` exact
/// node-identity decisions) plus the explicit empty-token (`#/$defs/`) and multi-escape probes.
pub fn prove_resolver(ir: &PointerResolverIr) -> Result<PointerProof, String> {
    if let Some(reason) = ir.unknown_reasons.first() {
        return Err(reason.clone());
    }

    let reject_scalar = scalar_contract_rejects_non_schema(ir);
    let mut families = [
        FamilyCounts { family: QueryFamily::DirectDefinition, total: 0, wrong: 0 },
        FamilyCounts { family: QueryFamily::TopLevelProperty, total: 0, wrong: 0 },
        FamilyCounts { family: QueryFamily::DefinitionContainingProperty, total: 0, wrong: 0 },
        FamilyCounts { family: QueryFamily::NestedProperty, total: 0, wrong: 0 },
        FamilyCounts { family: QueryFamily::MissingNestedProperty, total: 0, wrong: 0 },
        FamilyCounts { family: QueryFamily::ScalarTypeThroughDefinition, total: 0, wrong: 0 },
    ];

    let mut total_queries: usize = 0;
    let mut wrong_decisions: u64 = 0;
    let mut best_witness: Option<((usize, String, usize, String), PointerWitness)> = None;

    let mut check_query =
        |family: QueryFamily, tree: &JsonTree, defs_key: &str, tokens: &[&str], designated: ResolveOutcome| -> Result<(), String> {
            total_queries += 1;
            if total_queries > MAX_QUERIES {
                return Err(format!("query count {total_queries} exceeded {MAX_QUERIES}-query budget"));
            }
            let oracle = oracle_resolve(tree, tokens, reject_scalar)?;
            if oracle != designated {
                return Err(format!("internal oracle mismatch on family {:?} tokens {:?}", family, tokens));
            }
            let fragment = encode_pointer(tokens);
            let (actual, remaining) = eval_resolver(ir, tree, defs_key, &fragment);
            let fc = &mut families[family.index()];
            fc.total += 1;
            if actual != designated {
                fc.wrong += 1;
                wrong_decisions += 1;
                let doc_json = tree.render(tree.root);
                let rank = (fragment.len(), fragment.clone(), family.index(), doc_json.clone());
                if best_witness.as_ref().is_none_or(|(cur, _)| &rank < cur) {
                    let witness = PointerWitness {
                        fragment,
                        family: family.label().to_string(),
                        doc_json,
                        actual: render_outcome(tree, actual),
                        expected: render_outcome(tree, designated),
                        remaining_suffix: remaining,
                    };
                    best_witness = Some((rank, witness));
                }
            }
            Ok(())
        };

    for &dk in &DIALECT_DEFS_KEYS {
        // Nested-tree families (4 x 4 x 4 = 64 trees x 4 queries = 256 per dialect -> 512 total).
        for &id in &KEY_NAMES {
            for &prop in &KEY_NAMES {
                for &leaf in &LeafKind::ALL {
                    let mut tree = JsonTree::new();
                    let leaf_id = leaf.alloc(&mut tree)?;
                    let type_str_id = tree.alloc(JsonNode::Str("object".to_string()))?;
                    let props_id = tree.alloc(JsonNode::Object(vec![(prop.to_string(), leaf_id)]))?;
                    let def_id =
                        tree.alloc(JsonNode::Object(vec![("type".to_string(), type_str_id), ("properties".to_string(), props_id)]))?;
                    let container_id = tree.alloc(JsonNode::Object(vec![(id.to_string(), def_id)]))?;
                    let root_id = tree.alloc(JsonNode::Object(vec![(dk.to_string(), container_id)]))?;
                    tree.set_root(root_id);

                    check_query(QueryFamily::DefinitionContainingProperty, &tree, dk, &[dk, id], ResolveOutcome::Node(def_id))?;
                    check_query(QueryFamily::NestedProperty, &tree, dk, &[dk, id, "properties", prop], ResolveOutcome::Node(leaf_id))?;
                    check_query(QueryFamily::MissingNestedProperty, &tree, dk, &[dk, id, "properties", "b"], ResolveOutcome::Missing)?;
                    let scalar_expected = if reject_scalar { ResolveOutcome::Missing } else { ResolveOutcome::Node(type_str_id) };
                    check_query(QueryFamily::ScalarTypeThroughDefinition, &tree, dk, &[dk, id, "type"], scalar_expected)?;
                }
            }
        }

        // Shallow-tree families: direct definition (16 per dialect -> 32) and top-level property (16 per dialect -> 32).
        for &id in &KEY_NAMES {
            for &leaf in &LeafKind::ALL {
                for &(top, family) in &[(dk, QueryFamily::DirectDefinition), ("properties", QueryFamily::TopLevelProperty)] {
                    let mut tree = JsonTree::new();
                    let leaf_id = leaf.alloc(&mut tree)?;
                    let top_id = tree.alloc(JsonNode::Object(vec![(id.to_string(), leaf_id)]))?;
                    let root_id = tree.alloc(JsonNode::Object(vec![(top.to_string(), top_id)]))?;
                    tree.set_root(root_id);

                    check_query(family, &tree, dk, &[top, id], ResolveOutcome::Node(leaf_id))?;
                }
            }
        }
    }

    // Separate explicit empty-token extension probe: `{"$defs":{"":false}}` with `#/$defs/`.
    let empty_token_extension = probe_empty_token_extension(ir, reject_scalar)?;

    // Separate explicit multi-escape probe for non-global `.replace("~1", "/")` / `.replace("~0", "~")`.
    let multi_escape_extension = probe_multi_escape_extension(ir, reject_scalar)?;

    Ok(PointerProof {
        total_decisions: total_queries as u64,
        wrong_decisions,
        families,
        shortest_witness: best_witness.map(|(_, w)| w),
        empty_token_extension,
        multi_escape_extension,
    })
}

fn probe_empty_token_extension(ir: &PointerResolverIr, reject_scalar: bool) -> Result<ExtensionProbeResult, String> {
    let mut tree = JsonTree::new();
    let leaf_id = tree.alloc(JsonNode::Bool(false))?;
    let defs_id = tree.alloc(JsonNode::Object(vec![(String::new(), leaf_id)]))?;
    let root_id = tree.alloc(JsonNode::Object(vec![("$defs".to_string(), defs_id)]))?;
    tree.set_root(root_id);

    let tokens = ["$defs", ""];
    let expected = oracle_resolve(&tree, &tokens, reject_scalar)?;
    let fragment = encode_pointer(&tokens);
    let (actual, remaining) = eval_resolver(ir, &tree, "$defs", &fragment);
    if actual != expected {
        Ok(ExtensionProbeResult {
            total: 1,
            wrong: 1,
            witness: Some(PointerWitness {
                fragment,
                family: "Empty-token extension".to_string(),
                doc_json: tree.render(tree.root),
                actual: render_outcome(&tree, actual),
                expected: render_outcome(&tree, expected),
                remaining_suffix: remaining,
            }),
        })
    } else {
        Ok(ExtensionProbeResult { total: 1, wrong: 0, witness: None })
    }
}

fn probe_multi_escape_extension(ir: &PointerResolverIr, reject_scalar: bool) -> Result<ExtensionProbeResult, String> {
    let cases = ["a/b/c", "a~b~c"];
    let mut wrong = 0u64;
    let mut first: Option<PointerWitness> = None;

    for key in cases {
        let mut tree = JsonTree::new();
        let leaf_id = tree.alloc(JsonNode::Bool(true))?;
        let defs_id = tree.alloc(JsonNode::Object(vec![(key.to_string(), leaf_id)]))?;
        let root_id = tree.alloc(JsonNode::Object(vec![("$defs".to_string(), defs_id)]))?;
        tree.set_root(root_id);

        let tokens = ["$defs", key];
        let expected = oracle_resolve(&tree, &tokens, reject_scalar)?;
        let fragment = encode_pointer(&tokens);
        let (actual, remaining) = eval_resolver(ir, &tree, "$defs", &fragment);
        if actual != expected {
            wrong += 1;
            if first.is_none() {
                first = Some(PointerWitness {
                    fragment,
                    family: "Repeated escape in single token".to_string(),
                    doc_json: tree.render(tree.root),
                    actual: render_outcome(&tree, actual),
                    expected: render_outcome(&tree, expected),
                    remaining_suffix: remaining,
                });
            }
        }
    }

    Ok(ExtensionProbeResult { total: cases.len() as u64, wrong, witness: first })
}

fn render_outcome(tree: &JsonTree, outcome: ResolveOutcome) -> String {
    match outcome {
        ResolveOutcome::Node(id) => tree.render(id),
        ResolveOutcome::Missing => "missing/thrown".to_string(),
    }
}

// ---------------------------------------------------------------------------
// Formatting & StudyCase Builder
// ---------------------------------------------------------------------------

fn collect_sites(ir: &PointerResolverIr) -> Vec<StudySite> {
    let mut raw = Vec::new();
    raw.push(ir.site.clone());
    if let Some(ref s) = ir.decode_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = ir.traversal_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = ir.terminal_site {
        raw.push(s.clone());
    }
    if let Some(ref c) = ir.caller {
        raw.push(c.site.clone());
    }
    let mut seen = BTreeMap::<(String, u32, u32), ()>::new();
    let mut out = Vec::new();
    for site in raw {
        if seen.insert((site.path.clone(), site.line, site.column), ()).is_none() {
            out.push(site.clone());
        }
    }
    out
}

fn witness_headline(ir: &PointerResolverIr, proof: &PointerProof, w: &PointerWitness) -> String {
    if proof.wrong_decisions > 0 {
        match (&ir.traversal, ir.decode) {
            (TraversalMode::FixedDefLookup { .. }, _) => format!(
                "`{}` resolves only a fixed definition segment and misresolves {} / {} local JSON Pointer queries (shortest: `{}`)",
                ir.fn_name, proof.wrong_decisions, proof.total_decisions, w.fragment,
            ),
            (_, EscapeDecodeMode::ReversedOrder) => format!(
                "`{}` unescapes `~0` before `~1`, breaking {} / {} RFC 6901 JSON Pointer queries (shortest: `{}`)",
                ir.fn_name, proof.wrong_decisions, proof.total_decisions, w.fragment,
            ),
            (_, EscapeDecodeMode::DecodeBeforeSplit) => format!(
                "`{}` decodes `~1`/`~0` before splitting on `/`, breaking {} / {} RFC 6901 JSON Pointer queries (shortest: `{}`)",
                ir.fn_name, proof.wrong_decisions, proof.total_decisions, w.fragment,
            ),
            (_, EscapeDecodeMode::Missing | EscapeDecodeMode::OnlySlash | EscapeDecodeMode::OnlyTilde) => format!(
                "`{}` omits complete RFC 6901 `~1`/`~0` unescaping, breaking {} / {} local JSON Pointer queries (shortest: `{}`)",
                ir.fn_name, proof.wrong_decisions, proof.total_decisions, w.fragment,
            ),
            (TraversalMode::FullLoop { accepts_falsy_leaf: false, .. }, _) => format!(
                "`{}` uses a truthiness check that rejects `false` Boolean schemas, breaking {} / {} queries (shortest: `{}`)",
                ir.fn_name, proof.wrong_decisions, proof.total_decisions, w.fragment,
            ),
            _ => format!(
                "`{}` misresolves {} / {} local JSON Pointer queries (shortest: `{}`)",
                ir.fn_name, proof.wrong_decisions, proof.total_decisions, w.fragment,
            ),
        }
    } else if proof.multi_escape_extension.wrong > 0 {
        format!(
            "`{}` uses non-global `.replace()` for RFC 6901 escapes, misresolving repeated escapes such as `{}`",
            ir.fn_name, w.fragment,
        )
    } else {
        format!("`{}` filters out empty reference tokens, violating its RFC 6901 empty-key contract on `{}`", ir.fn_name, w.fragment,)
    }
}

type Cache = BTreeMap<(EmptyTokenMode, EscapeDecodeMode, TraversalMode, TerminalContract), PointerProof>;

fn cached(cache: &mut Cache, ir: &PointerResolverIr) -> Result<PointerProof, String> {
    if let Some(reason) = ir.unknown_reasons.first() {
        return Err(reason.clone());
    }
    let key = (ir.empty_tokens, ir.decode, ir.traversal, ir.terminal);
    if let Some(proof) = cache.get(&key) {
        return Ok(proof.clone());
    }
    let proof = prove_resolver(ir)?;
    cache.insert(key, proof.clone());
    Ok(proof)
}

fn build_case(cache: &mut Cache, ir: &PointerResolverIr, base_ir: Option<&PointerResolverIr>, id: String) -> StudyCase {
    let sites = collect_sites(ir);
    let source_digests = vec![(ir.path.clone(), ir.source_digest.clone())];
    let scope = format!(
        "Local RFC 6901 JSON Pointer trees over $defs/definitions, names {{a, /, ~, ~1}}, leaves {{false, true, string, integer}} ({IN_SCOPE_DECISIONS} in-scope decisions across 6 query families, <= {MAX_TOKENS} tokens, <= {MAX_TREE_NODES} nodes/tree) + 1 empty-token extension probe (#/$defs/)"
    );
    let assumptions = vec![
        "Local `#/...` JSON Pointer references against finite plain-object JSON trees without prototype pollution".to_string(),
        "Exact node-identity comparison distinguishes structurally equal nodes at different positions and separates Boolean `false` from `Missing`"
            .to_string(),
        "RFC 6901 §3–§4 requires splitting on `/` before unescaping `~1` -> `/` then `~0` -> `~`".to_string(),
    ];

    match cached(cache, ir) {
        Err(reason) => StudyCase {
            study: "pointer".to_string(),
            id,
            title: format!("{} ({})", ir.fn_name, ir.path),
            headline: format!("Local JSON Pointer resolution in `{}` is outside proved scope: {reason}", ir.fn_name),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests,
            sites,
            summary_metrics: vec![
                ("status".to_string(), "unknown".to_string()),
                ("traversal".to_string(), ir.traversal.label().to_string()),
                ("decode".to_string(), ir.decode.label().to_string()),
            ],
            input: String::new(),
            observations: vec![format!("Soundness blocker: {reason}")],
            alternatives: Vec::new(),
            interactive: Some(serde_json::json!({
                "status": "unknown",
                "reason": reason,
                "prefix": ir.prefix.label(),
                "empty_tokens": ir.empty_tokens.label(),
                "decode": ir.decode.label(),
                "traversal": ir.traversal.label(),
                "terminal": ir.terminal.label(),
            })),
            coverage: "stopped at Unknown (soundness blocker)".to_string(),
            unknown_reason: Some(reason),
        },
        Ok(proof) => {
            let mut observations = vec![format!(
                "Evaluated {} / {} wrong in-scope decisions across 6 query families (direct {}/{}, top-level property {}/{}, definition containing property {}/{}, nested property {}/{}, missing nested property {}/{}, scalar type {}/{}).",
                proof.wrong_decisions,
                proof.total_decisions,
                proof.families[0].wrong,
                proof.families[0].total,
                proof.families[1].wrong,
                proof.families[1].total,
                proof.families[2].wrong,
                proof.families[2].total,
                proof.families[3].wrong,
                proof.families[3].total,
                proof.families[4].wrong,
                proof.families[4].total,
                proof.families[5].wrong,
                proof.families[5].total,
            )];

            if let Some(ref ew) = proof.empty_token_extension.witness {
                observations.push(format!(
                    "Empty-token extension probe (`{}` on {}): 1 / 1 wrong — returns {} instead of {}.",
                    ew.fragment, ew.doc_json, ew.actual, ew.expected,
                ));
            } else {
                observations.push("Empty-token extension probe (`#/$defs/` on {\"$defs\":{\"\":false}}): 0 / 1 wrong.".to_string());
            }

            if let Some(ref c) = ir.caller {
                observations.push(format!(
                    "Caller `{}` ({}:{}): reads_$ref={}, converts={}, caches_by_ref={}.",
                    c.fn_name, c.site.path, c.site.line, c.reads_dollar_ref, c.converts_result, c.caches_by_ref,
                ));
            }

            if let Some(base) = base_ir {
                match cached(cache, base) {
                    Ok(base_proof) => {
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} wrong in-scope decisions (empty-token extension {} -> {}).",
                            base_proof.wrong_decisions,
                            proof.wrong_decisions,
                            base_proof.empty_token_extension.wrong,
                            proof.empty_token_extension.wrong,
                        ));
                    }
                    Err(err) => {
                        observations.push(format!("Base-to-head diff: base was Unknown ({err}); head is now within proved scope."));
                    }
                }
            }

            let summary_metrics = vec![
                ("total_decisions".to_string(), proof.total_decisions.to_string()),
                ("wrong_decisions".to_string(), proof.wrong_decisions.to_string()),
                ("direct_wrong".to_string(), proof.families[0].wrong.to_string()),
                ("outside_wrong".to_string(), proof.families[1].wrong.to_string()),
                ("parent_wrong".to_string(), proof.families[2].wrong.to_string()),
                ("nested_wrong".to_string(), proof.families[3].wrong.to_string()),
                ("missing_wrong".to_string(), proof.families[4].wrong.to_string()),
                ("scalar_wrong".to_string(), proof.families[5].wrong.to_string()),
                ("empty_token_wrong".to_string(), proof.empty_token_extension.wrong.to_string()),
                ("empty_token_total".to_string(), proof.empty_token_extension.total.to_string()),
                ("multi_escape_wrong".to_string(), proof.multi_escape_extension.wrong.to_string()),
            ];

            let families_json = serde_json::json!({
                "direct": { "total": proof.families[0].total, "wrong": proof.families[0].wrong },
                "outside": { "total": proof.families[1].total, "wrong": proof.families[1].wrong },
                "parent": { "total": proof.families[2].total, "wrong": proof.families[2].wrong },
                "nested": { "total": proof.families[3].total, "wrong": proof.families[3].wrong },
                "missing": { "total": proof.families[4].total, "wrong": proof.families[4].wrong },
                "scalar": { "total": proof.families[5].total, "wrong": proof.families[5].wrong },
            });

            let empty_ext_json = match &proof.empty_token_extension.witness {
                Some(ew) => serde_json::json!({
                    "total": proof.empty_token_extension.total,
                    "wrong": proof.empty_token_extension.wrong,
                    "fragment": ew.fragment,
                    "doc": ew.doc_json,
                    "actual": ew.actual,
                    "expected": ew.expected,
                }),
                None => serde_json::json!({
                    "total": proof.empty_token_extension.total,
                    "wrong": 0,
                }),
            };

            let multi_ext_json = match &proof.multi_escape_extension.witness {
                Some(mw) => serde_json::json!({
                    "total": proof.multi_escape_extension.total,
                    "wrong": proof.multi_escape_extension.wrong,
                    "fragment": mw.fragment,
                    "doc": mw.doc_json,
                    "actual": mw.actual,
                    "expected": mw.expected,
                }),
                None => serde_json::json!({
                    "total": proof.multi_escape_extension.total,
                    "wrong": 0,
                }),
            };

            if proof.has_default_cli_bug(ir)
                && let Some(w) = proof.primary_witness(ir)
            {
                let headline = witness_headline(ir, &proof, w);
                let input = format!("fragment=\"{}\" on {} => actual={}, expected={}", w.fragment, w.doc_json, w.actual, w.expected,);
                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({}, {}, {})", ir.traversal.label(), ir.decode.label(), ir.empty_tokens.label()),
                        summary: format!(
                            "{} / {} wrong in-scope decisions (empty-token extension {}/{})",
                            proof.wrong_decisions,
                            proof.total_decisions,
                            proof.empty_token_extension.wrong,
                            proof.empty_token_extension.total,
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "rfc6901-full-walk".to_string(),
                        label: "Full RFC 6901 own-property walk with ~1 before ~0 and Boolean leaves".to_string(),
                        summary: format!(
                            "0 / {} wrong in-scope decisions and 0 / 1 empty-token failures: slice `#/`, split on `/`, unescape `~1` -> `/` then `~0` -> `~`, walk own properties, and accept Boolean schemas",
                            proof.total_decisions,
                        ),
                        outcome: vec![format!("fragment=\"{}\" on {} => {}", w.fragment, w.doc_json, w.expected)],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let interactive = serde_json::json!({
                    "status": "witness",
                    "prefix": ir.prefix.label(),
                    "empty_tokens": ir.empty_tokens.label(),
                    "decode": ir.decode.label(),
                    "traversal": ir.traversal.label(),
                    "terminal": ir.terminal.label(),
                    "explicit_empty_key_contract": ir.explicit_empty_key_contract,
                    "total_decisions": proof.total_decisions,
                    "wrong_decisions": proof.wrong_decisions,
                    "families": families_json,
                    "empty_token_extension": empty_ext_json,
                    "multi_escape_extension": multi_ext_json,
                    "witness": {
                        "fragment": w.fragment,
                        "family": w.family,
                        "doc": w.doc_json,
                        "actual": w.actual,
                        "expected": w.expected,
                        "remaining_suffix": w.remaining_suffix,
                    },
                });

                StudyCase {
                    study: "pointer".to_string(),
                    id,
                    title: format!("{} ({})", ir.fn_name, ir.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} in-scope decisions wrong (empty-token extension {}/{})",
                        proof.wrong_decisions, proof.total_decisions, proof.empty_token_extension.wrong, proof.empty_token_extension.total,
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "prefix": ir.prefix.label(),
                    "empty_tokens": ir.empty_tokens.label(),
                    "decode": ir.decode.label(),
                    "traversal": ir.traversal.label(),
                    "terminal": ir.terminal.label(),
                    "explicit_empty_key_contract": ir.explicit_empty_key_contract,
                    "total_decisions": proof.total_decisions,
                    "wrong_decisions": 0u64,
                    "families": families_json,
                    "empty_token_extension": empty_ext_json,
                    "multi_escape_extension": multi_ext_json,
                });

                StudyCase {
                    study: "pointer".to_string(),
                    id,
                    title: format!("{} ({})", ir.fn_name, ir.path),
                    headline: format!(
                        "`{}` matches exact RFC 6901 node-identity resolution across all {} in-scope decisions (empty-token extension {}/{})",
                        ir.fn_name, proof.total_decisions, proof.empty_token_extension.wrong, proof.empty_token_extension.total,
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} in-scope decisions wrong (empty-token extension {}/{})",
                        proof.total_decisions, proof.empty_token_extension.wrong, proof.empty_token_extension.total,
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact local JSON Pointer resolution prover over `program` (with optional `before`
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = word_flow::pointer(program);
    let base_map: BTreeMap<(String, String), PointerResolverIr> = before
        .map(word_flow::pointer)
        .map(|ir| ir.into_iter().map(|r| ((r.path.clone(), r.fn_name.clone()), r)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for ir in head_ir.iter() {
        let base_id = format!("pointer:{}:{}", ir.path, ir.fn_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}#{count}") };
        let base_ir = base_map.get(&(ir.path.clone(), ir.fn_name.clone()));
        cases.push(build_case(&mut cache, ir, base_ir, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_ir(
        empty_tokens: EmptyTokenMode,
        decode: EscapeDecodeMode,
        traversal: TraversalMode,
        terminal: TerminalContract,
    ) -> PointerResolverIr {
        PointerResolverIr {
            path: "src/schema.ts".to_string(),
            source_digest: "fnv1a:0000000000000000".to_string(),
            fn_name: "resolveRef".to_string(),
            site: StudySite {
                path: "src/schema.ts".to_string(),
                line: 1,
                column: 1,
                label: "resolver".to_string(),
                excerpt: String::new(),
            },
            decode_site: None,
            traversal_site: None,
            terminal_site: None,
            caller: None,
            prefix: PrefixHandling::StripHash,
            empty_tokens,
            decode,
            traversal,
            terminal,
            explicit_empty_key_contract: false,
            unknown_reasons: Vec::new(),
        }
    }

    #[test]
    fn zod_parent_exact_424_of_576_and_shortest_witness() {
        let ir = sample_ir(
            EmptyTokenMode::FilterEmpty,
            EscapeDecodeMode::Rfc6901,
            TraversalMode::FixedDefLookup { rejects_falsy_leaf: true, restricts_to_defs_key: true },
            TerminalContract::JsonSchema { validates_schema_terminal: false, rejects_boolean_terminal: false },
        );
        let proof = prove_resolver(&ir).unwrap();
        assert_eq!(proof.total_decisions, 576);
        assert_eq!(proof.wrong_decisions, 424);
        assert_eq!(proof.families[0].wrong, 8);
        assert_eq!(proof.families[1].wrong, 32);
        assert_eq!(proof.families[2].wrong, 0);
        assert_eq!(proof.families[3].wrong, 128);
        assert_eq!(proof.families[4].wrong, 128);
        assert_eq!(proof.families[5].wrong, 128);
        let w = proof.shortest_witness.as_ref().unwrap();
        assert_eq!(w.fragment, "#/$defs/a");
        assert_eq!(w.expected, "false");
        assert_eq!(w.actual, "missing/thrown");
    }

    #[test]
    fn zod_fix_is_0_of_576_in_scope_and_1_of_1_empty_token_extension() {
        let ir = sample_ir(
            EmptyTokenMode::FilterEmpty,
            EscapeDecodeMode::Rfc6901,
            TraversalMode::FullLoop { accepts_falsy_leaf: true, checks_own_property: true },
            TerminalContract::JsonSchema { validates_schema_terminal: true, rejects_boolean_terminal: false },
        );
        let proof = prove_resolver(&ir).unwrap();
        assert_eq!(proof.total_decisions, 576);
        assert_eq!(proof.wrong_decisions, 0);
        assert_eq!(proof.empty_token_extension.total, 1);
        assert_eq!(proof.empty_token_extension.wrong, 1);
        let ew = proof.empty_token_extension.witness.as_ref().unwrap();
        assert_eq!(ew.fragment, "#/$defs/");
        assert_eq!(ew.actual, r#"{"":false}"#);
        assert_eq!(ew.expected, "false");
    }

    #[test]
    fn reversed_decode_order_is_exact_104_of_576_starting_at_tilde01() {
        let ir = sample_ir(
            EmptyTokenMode::FilterEmpty,
            EscapeDecodeMode::ReversedOrder,
            TraversalMode::FullLoop { accepts_falsy_leaf: true, checks_own_property: true },
            TerminalContract::JsonSchema { validates_schema_terminal: true, rejects_boolean_terminal: false },
        );
        let proof = prove_resolver(&ir).unwrap();
        assert_eq!(proof.total_decisions, 576);
        assert_eq!(proof.wrong_decisions, 104);
        assert_eq!(proof.families[0].wrong, 8);
        assert_eq!(proof.families[1].wrong, 8);
        assert_eq!(proof.families[2].wrong, 32);
        assert_eq!(proof.families[3].wrong, 56);
        assert_eq!(proof.families[4].wrong, 0);
        assert_eq!(proof.families[5].wrong, 0);
        let w = proof.shortest_witness.as_ref().unwrap();
        assert_eq!(w.fragment, "#/$defs/~01");
    }

    #[test]
    fn full_rfc6901_resolver_is_0_of_576_and_0_of_1_empty_token() {
        let ir = sample_ir(
            EmptyTokenMode::PreserveEmpty,
            EscapeDecodeMode::Rfc6901,
            TraversalMode::FullLoop { accepts_falsy_leaf: true, checks_own_property: true },
            TerminalContract::JsonSchema { validates_schema_terminal: true, rejects_boolean_terminal: false },
        );
        let proof = prove_resolver(&ir).unwrap();
        assert_eq!(proof.total_decisions, 576);
        assert_eq!(proof.wrong_decisions, 0);
        assert_eq!(proof.empty_token_extension.wrong, 0);
        assert_eq!(proof.multi_escape_extension.wrong, 0);
        assert!(!proof.has_default_cli_bug(&ir));
    }
}
