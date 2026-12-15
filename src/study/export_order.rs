//! Pure Rust Generated Conditional Exports Order Prover (`--study export-order`).
//!
//! For each linked generator group or standalone
//! conditional-exports manifest:
//! 1. Validates bounds (`<= 512` subpaths, `<= 8` independent condition flags, `<= 8` nesting
//!    levels, `<= 1,000,000` node visits).
//! 2. Evaluates each `package.json#exports` subpath as an ordered decision tree (tracking
//!    fall-through separately from terminal `null` blocking) over all valid condition sets
//!    (`{mode in {import, require}, types in {false, true}}` plus any other declared conditions).
//! 3. Proves which explicit `types` (or narrower) branches are shadowed by an earlier `default`
//!    (or broader) branch, records clean runtime-only controls, and notes TypeScript extension
//!    substitution for matching-stem `.d.*` pairs without claiming a live compiler error.
//! 4. Compares committed manifest decision trees against linked generator object-literal templates
//!    to prove producer-template regeneration drift even when manifests are currently clean.
//! 5. Contrasts `base..head` revisions under `--diff` with concrete witness replay.

use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_SUBPATHS: usize = 512;
pub const MAX_CONDITIONS: usize = 8;
pub const MAX_NESTING: usize = 8;
pub const MAX_VISITS: usize = 1_000_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CondBranch {
    pub key: String,
    pub key_site: StudySite,
    pub value: ExportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExportTree {
    Target { value: String, site: StudySite },
    Null { site: StudySite },
    Conditions { entries: Vec<CondBranch>, site: StudySite },
    Array { items: Vec<ExportTree>, site: StudySite },
    Unmodeled { reason: String, site: StudySite },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubpathExportIr {
    pub subpath: String,
    pub subpath_site: StudySite,
    pub is_pattern: bool,
    pub tree: ExportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestIr {
    pub manifest_path: String,
    pub package_dir: String,
    pub package_name: String,
    pub digest: String,
    pub generator_site: Option<StudySite>,
    pub subpaths: Vec<SubpathExportIr>,
    pub subpaths_exceeded: Option<usize>,
    pub has_conditional_exports: bool,
    pub manifest_unknowns: Vec<(String, StudySite)>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum TemplateSlotKey {
    Root,
    LiteralSubpath(String),
    DynamicSubpath,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratorTemplateIr {
    pub slot: TemplateSlotKey,
    pub site: StudySite,
    pub tree: ExportTree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratorIr {
    pub path: String,
    pub fn_name: String,
    pub fn_site: StudySite,
    pub digest: String,
    pub templates: Vec<GeneratorTemplateIr>,
    pub root_entry: Option<String>,
    pub unknown_reasons: Vec<(String, StudySite)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HookLinkKind {
    Resolved { generator_idx: usize },
    UnresolvedImport { specifier: String },
    MissingExport { generator_path: String, export_name: String },
    NotExportGenerator { generator_path: String, export_name: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildHookLinkIr {
    pub manifest_path: String,
    pub config_path: String,
    pub config_digest: String,
    pub hook_site: StudySite,
    pub link: HookLinkKind,
    pub entry_list: Option<Vec<String>>,
    pub entry_list_unknown: Option<String>,
    pub build_entry_mismatch: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExportOrderProgramIr {
    pub manifests: Vec<ManifestIr>,
    pub generators: Vec<GeneratorIr>,
    pub links: Vec<BuildHookLinkIr>,
}

// ---------------------------------------------------------------------------
// Decision-Tree Evaluator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalOutcome {
    Selected { target: String, matched_path: Vec<String>, leaf_site: StudySite },
    BlockedNull { matched_path: Vec<String>, site: StudySite },
    FallThrough,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DecisionSig {
    Selected(Vec<String>),
    BlockedNull(Vec<String>),
    FallThrough,
}

impl EvalOutcome {
    fn sig(&self) -> DecisionSig {
        match self {
            Self::Selected { matched_path, .. } => DecisionSig::Selected(matched_path.clone()),
            Self::BlockedNull { matched_path, .. } => DecisionSig::BlockedNull(matched_path.clone()),
            Self::FallThrough => DecisionSig::FallThrough,
        }
    }

    fn describe(&self) -> String {
        match self {
            Self::Selected { target, matched_path, .. } => {
                if matched_path.is_empty() {
                    format!("`{target}`")
                } else {
                    format!("{} -> `{target}`", matched_path.join("."))
                }
            }
            Self::BlockedNull { matched_path, .. } => {
                if matched_path.is_empty() {
                    "null (blocked)".to_string()
                } else {
                    format!("{} -> null (blocked)", matched_path.join("."))
                }
            }
            Self::FallThrough => "fall-through (unmatched)".to_string(),
        }
    }
}

// Cache only the route through the ordered conditions. Each instance supplies its own targets and sites.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Contract {
    Branches(Vec<(String, Contract)>),
    Array(Vec<Contract>),
    Target,
    Null,
    Unmodeled(String),
}

impl ExportTree {
    fn contract(&self) -> Contract {
        match self {
            Self::Target { .. } => Contract::Target,
            Self::Null { .. } => Contract::Null,
            Self::Conditions { entries, .. } => Contract::Branches(entries.iter().map(|e| (e.key.clone(), e.value.contract())).collect()),
            Self::Array { items, .. } => Contract::Array(items.iter().map(Self::contract).collect()),
            Self::Unmodeled { reason, .. } => Contract::Unmodeled(reason.clone()),
        }
    }
}

type ProofCache = BTreeMap<Contract, BTreeMap<BTreeSet<String>, Option<Vec<usize>>>>;

fn cached_tree(
    tree: &ExportTree,
    sets: &[BTreeSet<String>],
    cache: &mut ProofCache,
    visits: &mut usize,
) -> Result<Vec<EvalOutcome>, String> {
    let rows = cache.entry(tree.contract()).or_default();
    let mut outcomes = Vec::with_capacity(sets.len());
    for active in sets {
        if let Some(route) = rows.get(active) {
            let Some(route) = route else {
                outcomes.push(EvalOutcome::FallThrough);
                continue;
            };
            let mut cursor = tree;
            let mut matched_path = vec![];
            for &i in route {
                cursor = match cursor {
                    ExportTree::Conditions { entries, .. } => {
                        matched_path.push(entries[i].key.clone());
                        &entries[i].value
                    }
                    ExportTree::Array { items, .. } => &items[i],
                    _ => unreachable!("route stops at a leaf"),
                }
            }
            outcomes.push(match cursor {
                ExportTree::Target { value, site } => {
                    EvalOutcome::Selected { target: value.clone(), matched_path, leaf_site: site.clone() }
                }
                ExportTree::Null { site } => EvalOutcome::BlockedNull { matched_path, site: site.clone() },
                _ => unreachable!("selected route has a terminal value"),
            });
        } else {
            let mut route = vec![];
            let outcome = eval_tree_inner(tree, active, &mut Vec::new(), 0, visits, &mut route)?;
            rows.insert(active.clone(), (!matches!(outcome, EvalOutcome::FallThrough)).then_some(route));
            outcomes.push(outcome);
        }
    }
    Ok(outcomes)
}

/// Evaluates an ordered conditional export tree under `active` conditions, tracking
/// fall-through separately from terminal `null` blocking.
pub fn eval_tree(tree: &ExportTree, active: &BTreeSet<String>, visits: &mut usize) -> Result<EvalOutcome, String> {
    let mut path = Vec::new();
    eval_tree_inner(tree, active, &mut path, 0, visits, &mut vec![])
}

fn eval_tree_inner(
    tree: &ExportTree,
    active: &BTreeSet<String>,
    path: &mut Vec<String>,
    depth: usize,
    visits: &mut usize,
    route: &mut Vec<usize>,
) -> Result<EvalOutcome, String> {
    *visits += 1;
    if *visits > MAX_VISITS {
        return Err(format!("decision-tree node visit bound ({MAX_VISITS}) exceeded"));
    }
    if depth > MAX_NESTING {
        return Err(format!("export condition nesting depth exceeds bound of {MAX_NESTING}"));
    }
    match tree {
        ExportTree::Target { value, site } => {
            Ok(EvalOutcome::Selected { target: value.clone(), matched_path: path.clone(), leaf_site: site.clone() })
        }
        ExportTree::Null { site } => Ok(EvalOutcome::BlockedNull { matched_path: path.clone(), site: site.clone() }),
        ExportTree::Conditions { entries, .. } => {
            for (i, branch) in entries.iter().enumerate() {
                if branch.key != "default" && !active.contains(&branch.key) {
                    continue;
                }
                path.push(branch.key.clone());
                route.push(i);
                let res = eval_tree_inner(&branch.value, active, path, depth + 1, visits, route)?;
                path.pop();
                match res {
                    EvalOutcome::Selected { .. } | EvalOutcome::BlockedNull { .. } => return Ok(res),
                    EvalOutcome::FallThrough => {
                        route.pop();
                        continue;
                    }
                }
            }
            Ok(EvalOutcome::FallThrough)
        }
        ExportTree::Array { items, .. } => {
            for (i, item) in items.iter().enumerate() {
                route.push(i);
                let res = eval_tree_inner(item, active, path, depth + 1, visits, route)?;
                match res {
                    EvalOutcome::Selected { .. } | EvalOutcome::BlockedNull { .. } => return Ok(res),
                    EvalOutcome::FallThrough => {
                        route.pop();
                        continue;
                    }
                }
            }
            Ok(EvalOutcome::FallThrough)
        }
        ExportTree::Unmodeled { reason, .. } => Err(reason.clone()),
    }
}

fn collect_non_default_conditions(tree: &ExportTree, out: &mut BTreeSet<String>) -> Result<(), String> {
    match tree {
        ExportTree::Conditions { entries, .. } => {
            for b in entries {
                if b.key != "default" {
                    out.insert(b.key.clone());
                }
                collect_non_default_conditions(&b.value, out)?;
            }
            Ok(())
        }
        ExportTree::Array { items, .. } => {
            for it in items {
                collect_non_default_conditions(it, out)?;
            }
            Ok(())
        }
        ExportTree::Unmodeled { reason, .. } => Err(reason.clone()),
        ExportTree::Target { .. } | ExportTree::Null { .. } => Ok(()),
    }
}

fn enumerate_condition_sets(conds: &BTreeSet<String>) -> Result<Vec<BTreeSet<String>>, String> {
    if conds.len() > MAX_CONDITIONS {
        return Err(format!("independent condition count ({}) exceeds bound of {MAX_CONDITIONS}", conds.len()));
    }
    let has_import = conds.contains("import");
    let has_require = conds.contains("require");
    let other_flags: Vec<String> = conds.iter().filter(|c| c.as_str() != "import" && c.as_str() != "require").cloned().collect();

    let modes: Vec<Option<&str>> = match (has_import, has_require) {
        (true, true) => vec![Some("import"), Some("require")],
        (true, false) => vec![Some("import"), None],
        (false, true) => vec![Some("require"), None],
        (false, false) => vec![None],
    };

    let mask_count = 1usize << other_flags.len();
    let mut sets = Vec::with_capacity(modes.len() * mask_count);
    for mode in &modes {
        for mask in 0..mask_count {
            let mut active = BTreeSet::new();
            if let Some(m) = mode {
                active.insert((*m).to_string());
            }
            for (bit, flag) in other_flags.iter().enumerate() {
                if (mask & (1usize << bit)) != 0 {
                    active.insert(flag.clone());
                }
            }
            sets.push(active);
        }
    }
    sets.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    Ok(sets)
}

#[derive(Debug, Clone)]
struct TreeLeaf {
    path_keys: Vec<String>,
    target: Option<String>,
    site: StudySite,
}

fn collect_leaves(tree: &ExportTree, path: &mut Vec<String>, out: &mut Vec<TreeLeaf>) {
    match tree {
        ExportTree::Target { value, site } => {
            if !path.is_empty() {
                out.push(TreeLeaf { path_keys: path.clone(), target: Some(value.clone()), site: site.clone() });
            }
        }
        ExportTree::Null { site } => {
            if !path.is_empty() {
                out.push(TreeLeaf { path_keys: path.clone(), target: None, site: site.clone() });
            }
        }
        ExportTree::Conditions { entries, .. } => {
            for b in entries {
                path.push(b.key.clone());
                collect_leaves(&b.value, path, out);
                path.pop();
            }
        }
        ExportTree::Array { items, .. } => {
            for it in items {
                collect_leaves(it, path, out);
            }
        }
        ExportTree::Unmodeled { .. } => {}
    }
}

#[derive(Debug, Clone)]
struct LeafCondObj {
    outer_path: Vec<String>,
    site: StudySite,
}

fn collect_leaf_cond_objects(tree: &ExportTree, outer: &mut Vec<String>, out: &mut Vec<LeafCondObj>) {
    match tree {
        ExportTree::Conditions { entries, site } => {
            let has_terminal_child = entries.iter().any(|b| matches!(b.value, ExportTree::Target { .. } | ExportTree::Null { .. }));
            if has_terminal_child {
                out.push(LeafCondObj { outer_path: outer.clone(), site: site.clone() });
            }
            for b in entries {
                outer.push(b.key.clone());
                collect_leaf_cond_objects(&b.value, outer, out);
                outer.pop();
            }
        }
        ExportTree::Array { items, .. } => {
            for it in items {
                collect_leaf_cond_objects(it, outer, out);
            }
        }
        _ => {}
    }
}

fn is_same_stem_ts_substitution(runtime: &str, decl: &str) -> bool {
    if runtime == decl {
        return false;
    }
    let expected = runtime
        .strip_suffix(".mjs")
        .map(|base| format!("{base}.d.mts"))
        .or_else(|| runtime.strip_suffix(".cjs").map(|base| format!("{base}.d.cts")))
        .or_else(|| runtime.strip_suffix(".js").map(|base| format!("{base}.d.ts")));
    expected.as_deref() == Some(decl)
}

pub(super) fn tree_has_conditions(tree: &ExportTree) -> bool {
    match tree {
        ExportTree::Conditions { entries, .. } => !entries.is_empty(),
        ExportTree::Array { items, .. } => items.iter().any(tree_has_conditions),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Entry-List -> Public Subpaths Derivation
// ---------------------------------------------------------------------------

fn derive_public_subpaths(entries: &[String], root_entry: Option<&str>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for raw in entries {
        let norm = raw.trim().strip_prefix("./").unwrap_or(raw.trim());
        if root_entry.is_some_and(|r| r == norm || r.strip_prefix("./") == Some(norm)) {
            out.insert(".".to_string());
            continue;
        }
        // Strip leading source directory segment (e.g. `src/foo/bar.ts` -> `foo/bar.ts`).
        let stripped = norm.split_once('/').map_or(norm, |(_, rest)| rest);
        let no_ext = strip_source_ext(stripped);
        let sub = if no_ext == "index" {
            ".".to_string()
        } else if let Some(dir) = no_ext.strip_suffix("/index") {
            format!("./{dir}")
        } else {
            format!("./{no_ext}")
        };
        out.insert(sub);
    }
    out
}

fn strip_source_ext(path: &str) -> &str {
    for ext in [".tsx", ".mts", ".cts", ".ts", ".jsx", ".mjs", ".cjs", ".js"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

// ---------------------------------------------------------------------------
// Proof Data Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct ShadowedBranch {
    package_name: String,
    manifest_path: String,
    subpath: String,
    condition_set: Vec<String>,
    shadowed_path: Vec<String>,
    shadowed_target: String,
    shadowed_site: StudySite,
    selected_path: Vec<String>,
    selected_target: String,
    selected_site: StudySite,
    generator_site: Option<StudySite>,
    same_stem_ts: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RegenDisagreement {
    package_name: String,
    manifest_path: String,
    subpath: String,
    condition_set: Vec<String>,
    manifest_outcome: String,
    template_outcome: String,
    manifest_site: StudySite,
    generator_site: StudySite,
    generator_site_key: (TemplateSlotKey, Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PackageSummary {
    package_name: String,
    manifest_path: String,
    conditional_subpaths: usize,
    typed_decisions: usize,
    shadowed_branches: usize,
    runtime_controls: usize,
    runtime_controls_default: usize,
    regen_disagreements: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct GeneratorSiteSummary {
    slot: TemplateSlotKey,
    outer_path: Vec<String>,
    site: StudySite,
    shadows_branch: bool,
    governed_decisions: usize,
    disagreements: usize,
}

#[derive(Debug, Clone)]
struct GroupProof {
    group_id: String,
    title: String,
    generator_label: Option<String>,
    generator_fn_site: Option<StudySite>,
    source_digests: Vec<(String, String)>,
    packages: Vec<PackageSummary>,
    generator_sites: Vec<GeneratorSiteSummary>,
    total_conditional_subpaths: usize,
    total_typed_decisions: usize,
    shadowed_branches: Vec<ShadowedBranch>,
    same_stem_ts_count: usize,
    runtime_controls_total: usize,
    runtime_controls_default: usize,
    regen_disagreements: Vec<RegenDisagreement>,
    manifest_unknowns: Vec<(String, StudySite)>,
    producer_unknown: Option<(String, Option<StudySite>)>,
    bound_unknown: Option<String>,
    extra_sites: Vec<StudySite>,
}

impl GroupProof {
    fn shadowing_generator_sites(&self) -> usize {
        self.generator_sites.iter().filter(|s| s.shadows_branch).count()
    }

    fn disagreeing_generator_sites(&self) -> usize {
        self.generator_sites.iter().filter(|s| s.disagreements > 0).count()
    }

    fn shortest_shadowed(&self) -> Option<&ShadowedBranch> {
        self.shadowed_branches.first()
    }

    fn shortest_disagreement(&self) -> Option<&RegenDisagreement> {
        self.regen_disagreements.first()
    }

    fn status(&self) -> StudyStatus {
        if self.bound_unknown.is_some() {
            return StudyStatus::Unknown;
        }
        if !self.shadowed_branches.is_empty() || !self.regen_disagreements.is_empty() {
            return StudyStatus::Witness;
        }
        if !self.manifest_unknowns.is_empty() || self.producer_unknown.is_some() {
            return StudyStatus::Unknown;
        }
        StudyStatus::ExhaustiveWithinScope
    }
}

// ---------------------------------------------------------------------------
// Grouping & Top-Level Entry
// ---------------------------------------------------------------------------

enum ExportGroup<'a> {
    Generator { generator: &'a GeneratorIr, members: Vec<(&'a ManifestIr, &'a BuildHookLinkIr)> },
    UnresolvedLink { manifest: &'a ManifestIr, link: &'a BuildHookLinkIr },
    Standalone { manifest: &'a ManifestIr },
}

impl<'a> ExportGroup<'a> {
    fn group_id(&self) -> String {
        match self {
            Self::Generator { generator, .. } => format!("export-order:generator:{}:{}", generator.path, generator.fn_name),
            Self::Standalone { manifest } if manifest.generator_site.is_some() => {
                format!("export-order:generator:{}:{}", manifest.manifest_path, manifest.package_name)
            }
            Self::UnresolvedLink { manifest, .. } | Self::Standalone { manifest } => {
                format!("export-order:manifest:{}", manifest.manifest_path)
            }
        }
    }

    fn manifest_paths(&self) -> BTreeSet<String> {
        match self {
            Self::Generator { members, .. } => members.iter().map(|(m, _)| m.manifest_path.clone()).collect(),
            Self::UnresolvedLink { manifest, .. } | Self::Standalone { manifest } => BTreeSet::from([manifest.manifest_path.clone()]),
        }
    }
}

fn build_groups<'a>(ir: &'a ExportOrderProgramIr) -> Vec<ExportGroup<'a>> {
    let manifest_map: BTreeMap<&str, &'a ManifestIr> = ir.manifests.iter().map(|m| (m.manifest_path.as_str(), m)).collect();
    let mut gen_members: BTreeMap<usize, Vec<(&'a ManifestIr, &'a BuildHookLinkIr)>> = BTreeMap::new();
    let mut unresolved: Vec<(&'a ManifestIr, &'a BuildHookLinkIr)> = Vec::new();
    let mut linked_paths: BTreeSet<&str> = BTreeSet::new();

    for link in &ir.links {
        let Some(&manifest) = manifest_map.get(link.manifest_path.as_str()) else { continue };
        match &link.link {
            HookLinkKind::Resolved { generator_idx } => {
                if linked_paths.insert(manifest.manifest_path.as_str()) {
                    gen_members.entry(*generator_idx).or_default().push((manifest, link));
                }
            }
            HookLinkKind::UnresolvedImport { .. } | HookLinkKind::MissingExport { .. } | HookLinkKind::NotExportGenerator { .. } => {
                if linked_paths.insert(manifest.manifest_path.as_str()) {
                    unresolved.push((manifest, link));
                }
            }
        }
    }

    let mut groups = Vec::new();
    for (gen_idx, mut members) in gen_members {
        members.sort_by(|a, b| a.0.manifest_path.cmp(&b.0.manifest_path));
        groups.push(ExportGroup::Generator { generator: &ir.generators[gen_idx], members });
    }
    for (manifest, link) in unresolved {
        groups.push(ExportGroup::UnresolvedLink { manifest, link });
    }
    for manifest in &ir.manifests {
        if !linked_paths.contains(manifest.manifest_path.as_str()) {
            groups.push(ExportGroup::Standalone { manifest });
        }
    }
    groups.sort_by_key(ExportGroup::group_id);
    groups
}

/// Runs the Generated Conditional Exports Order Prover across `head` (and optional `base`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = ProofCache::new();
    let head_ir = super::value_flow::export_order(head);
    let head_groups = build_groups(&head_ir);
    if head_groups.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(super::value_flow::export_order);
    let base_groups: Vec<ExportGroup<'_>> = base_ir.as_ref().map(build_groups).unwrap_or_default();
    let base_proofs: Vec<(String, BTreeSet<String>, GroupProof)> =
        base_groups.iter().map(|g| (g.group_id(), g.manifest_paths(), prove_group(g, &mut cache))).collect();

    let mut cases = Vec::new();
    let mut used_ids = BTreeSet::new();

    for group in &head_groups {
        let proof = prove_group(group, &mut cache);
        let head_paths = group.manifest_paths();
        let base_match = base_proofs
            .iter()
            .find(|(bid, _, _)| *bid == proof.group_id)
            .or_else(|| base_proofs.iter().find(|(_, bpaths, _)| !bpaths.is_disjoint(&head_paths)))
            .map(|(_, _, bp)| (bp, base_groups.iter().find(|g| g.group_id() == bp.group_id)));

        let base_pair = base_match.and_then(|(bp, bg)| bg.map(|g| (g, bp)));
        cases.push(build_case(group, &proof, base.is_some(), base_pair, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

// ---------------------------------------------------------------------------
// Core Prover
// ---------------------------------------------------------------------------

fn prove_group(group: &ExportGroup<'_>, cache: &mut ProofCache) -> GroupProof {
    let group_id = group.group_id();
    let mut visits = 0usize;

    let (title, generator_opt, members, unresolved_link) = match group {
        ExportGroup::Generator { generator, members } => {
            let pkg_count = members.len();
            let title = format!(
                "Conditional exports order for `{}` (`{}` across {} package{})",
                generator.fn_name,
                generator.path,
                pkg_count,
                if pkg_count == 1 { "" } else { "s" }
            );
            (title, Some(*generator), members.clone(), None)
        }
        ExportGroup::UnresolvedLink { manifest, link } => (
            format!("Conditional exports order in `{}` (`{}`)", manifest.package_name, manifest.manifest_path),
            None,
            vec![(*manifest, *link)],
            Some(*link),
        ),
        ExportGroup::Standalone { manifest } => {
            (format!("Conditional exports order in `{}` (`{}`)", manifest.package_name, manifest.manifest_path), None, vec![], None)
        }
    };

    let manifests_only: Vec<(&ManifestIr, Option<&BuildHookLinkIr>)> = match group {
        ExportGroup::Generator { .. } | ExportGroup::UnresolvedLink { .. } => members.iter().map(|(m, l)| (*m, Some(*l))).collect(),
        ExportGroup::Standalone { manifest } => vec![(*manifest, None)],
    };

    let mut source_digests: BTreeMap<String, String> = BTreeMap::new();
    let mut manifest_unknowns: Vec<(String, StudySite)> = Vec::new();
    let mut producer_unknown: Option<(String, Option<StudySite>)> = None;
    let mut bound_unknown: Option<String> = None;
    let mut extra_sites: Vec<StudySite> = Vec::new();

    if let Some(generator) = generator_opt {
        source_digests.insert(generator.path.clone(), generator.digest.clone());
        if let Some((reason, site)) = generator.unknown_reasons.first() {
            producer_unknown = Some((reason.clone(), Some(site.clone())));
            extra_sites.push(site.clone());
        }
    }

    if let Some(link) = unresolved_link {
        source_digests.insert(link.config_path.clone(), link.config_digest.clone());
        extra_sites.push(link.hook_site.clone());
        let reason = match &link.link {
            HookLinkKind::UnresolvedImport { specifier } => {
                format!("unresolved generator import `{specifier}` in `{}`", link.config_path)
            }
            HookLinkKind::MissingExport { generator_path, export_name } => {
                format!("generator export `{export_name}` not found in `{generator_path}`")
            }
            HookLinkKind::NotExportGenerator { generator_path, export_name } => {
                format!("hook target `{export_name}` in `{generator_path}` does not write `.exports`")
            }
            HookLinkKind::Resolved { .. } => unreachable!(),
        };
        producer_unknown = Some((reason, Some(link.hook_site.clone())));
    }

    // Build generator leaf site summaries and slot -> template index.
    let mut slot_templates: BTreeMap<TemplateSlotKey, &ExportTree> = BTreeMap::new();
    let mut gen_site_map: BTreeMap<(TemplateSlotKey, Vec<String>), usize> = BTreeMap::new();
    let mut generator_sites: Vec<GeneratorSiteSummary> = Vec::new();

    if let Some(generator) = generator_opt
        && producer_unknown.is_none()
    {
        for tpl in &generator.templates {
            if !tree_has_conditions(&tpl.tree) {
                continue;
            }
            slot_templates.entry(tpl.slot.clone()).or_insert(&tpl.tree);
            let mut leaf_objs = Vec::new();
            collect_leaf_cond_objects(&tpl.tree, &mut Vec::new(), &mut leaf_objs);
            let tpl_shadowed_outer = match template_shadowed_outer_paths(&tpl.tree, &mut visits) {
                Ok(set) => set,
                Err(reason) => {
                    producer_unknown = Some((reason, Some(tpl.site.clone())));
                    BTreeSet::new()
                }
            };
            for obj in leaf_objs {
                let key = (tpl.slot.clone(), obj.outer_path.clone());
                if let std::collections::btree_map::Entry::Vacant(e) = gen_site_map.entry(key) {
                    let idx = generator_sites.len();
                    let shadows_branch = tpl_shadowed_outer.contains(&obj.outer_path);
                    generator_sites.push(GeneratorSiteSummary {
                        slot: tpl.slot.clone(),
                        outer_path: obj.outer_path,
                        site: obj.site,
                        shadows_branch,
                        governed_decisions: 0,
                        disagreements: 0,
                    });
                    e.insert(idx);
                }
            }
        }
        if slot_templates.is_empty() && producer_unknown.is_none() {
            producer_unknown = Some((
                format!("generator `{}` in `{}` has no extractable conditional export templates", generator.fn_name, generator.path),
                Some(generator.fn_site.clone()),
            ));
        }
    }

    let mut packages: Vec<PackageSummary> = Vec::new();
    let mut shadowed_branches: Vec<ShadowedBranch> = Vec::new();
    let mut regen_disagreements: Vec<RegenDisagreement> = Vec::new();
    let mut total_conditional_subpaths = 0usize;
    let mut total_typed_decisions = 0usize;
    let mut same_stem_ts_count = 0usize;
    let mut runtime_controls_total = 0usize;
    let mut runtime_controls_default = 0usize;

    for (manifest, link_opt) in &manifests_only {
        source_digests.insert(manifest.manifest_path.clone(), manifest.digest.clone());
        if let Some(link) = link_opt {
            source_digests.insert(link.config_path.clone(), link.config_digest.clone());
            if producer_unknown.is_none() {
                if let Some(ref reason) = link.entry_list_unknown {
                    producer_unknown = Some((reason.clone(), Some(link.hook_site.clone())));
                } else if let Some(ref mismatch) = link.build_entry_mismatch {
                    producer_unknown = Some((mismatch.clone(), Some(link.hook_site.clone())));
                }
            }
        }
        if let Some(count) = manifest.subpaths_exceeded {
            bound_unknown =
                Some(format!("`{}` declares {count} export subpaths, exceeding bound of {MAX_SUBPATHS}", manifest.manifest_path));
        }
        manifest_unknowns.extend(manifest.manifest_unknowns.clone());

        // Verify entry-list -> manifest conditional subpath set equality when linked cleanly.
        if let (Some(generator), Some(link)) = (generator_opt, link_opt)
            && producer_unknown.is_none()
            && let Some(ref entries) = link.entry_list
        {
            let derived = derive_public_subpaths(entries, generator.root_entry.as_deref());
            let actual: BTreeSet<String> =
                manifest.subpaths.iter().filter(|s| tree_has_conditions(&s.tree)).map(|s| s.subpath.clone()).collect();
            if derived != actual {
                producer_unknown = Some((
                    format!(
                        "build hook entries in `{}` derive {} subpath(s) that do not match `{}` conditional exports ({} subpath(s))",
                        link.config_path,
                        derived.len(),
                        manifest.manifest_path,
                        actual.len()
                    ),
                    Some(link.hook_site.clone()),
                ));
            }
        }

        let mut pkg_cond_subpaths = 0usize;
        let mut pkg_typed = 0usize;
        let mut pkg_shadowed = 0usize;
        let mut pkg_runtime_total = 0usize;
        let mut pkg_runtime_default = 0usize;
        let mut pkg_disagreements = 0usize;

        for sub in &manifest.subpaths {
            if !tree_has_conditions(&sub.tree) {
                continue;
            }
            pkg_cond_subpaths += 1;
            total_conditional_subpaths += 1;

            if sub.is_pattern && producer_unknown.is_none() && generator_opt.is_some() {
                producer_unknown = Some((
                    format!(
                        "subpath wildcard pattern `{}` in `{}` is outside static regeneration parity",
                        sub.subpath, manifest.manifest_path
                    ),
                    Some(sub.subpath_site.clone()),
                ));
            }

            let mut m_conds = BTreeSet::new();
            if let Err(reason) = collect_non_default_conditions(&sub.tree, &mut m_conds) {
                manifest_unknowns.push((reason, sub.subpath_site.clone()));
                continue;
            }
            let m_sets = match enumerate_condition_sets(&m_conds) {
                Ok(s) => s,
                Err(reason) => {
                    bound_unknown = Some(reason);
                    continue;
                }
            };

            let has_types_cond = m_conds.contains("types");

            // Pair with generator template if available and valid.
            let paired_tpl: Option<(TemplateSlotKey, &ExportTree)> = if generator_opt.is_some() && producer_unknown.is_none() {
                let slot = match_template_slot(&sub.subpath, &slot_templates);
                match slot {
                    Some((sk, tree)) => Some((sk, tree)),
                    None => {
                        producer_unknown = Some((
                            format!("no linked generator template covers subpath `{}` of `{}`", sub.subpath, manifest.manifest_path),
                            Some(sub.subpath_site.clone()),
                        ));
                        None
                    }
                }
            } else {
                None
            };

            // 1. Evaluate every condition set on the manifest (and paired generator template).
            let eval_sets = if let Some((_, tpl_tree)) = paired_tpl {
                let mut combined = m_conds.clone();
                if let Err(reason) = collect_non_default_conditions(tpl_tree, &mut combined) {
                    producer_unknown = Some((reason, Some(sub.subpath_site.clone())));
                    m_sets.clone()
                } else {
                    match enumerate_condition_sets(&combined) {
                        Ok(s) => s,
                        Err(reason) => {
                            bound_unknown = Some(reason);
                            continue;
                        }
                    }
                }
            } else {
                m_sets.clone()
            };

            let mut reachable_leaves = BTreeSet::new();
            let manifest_rows = match cached_tree(&sub.tree, &eval_sets, cache, &mut visits) {
                Ok(rows) => rows,
                Err(reason) => {
                    bound_unknown = Some(reason);
                    continue;
                }
            };
            let template_rows = if let Some((_, tpl)) = paired_tpl {
                match cached_tree(tpl, &eval_sets, cache, &mut visits) {
                    Ok(rows) => rows,
                    Err(reason) => {
                        bound_unknown = Some(reason);
                        continue;
                    }
                }
            } else {
                vec![]
            };
            for (row, active) in eval_sets.iter().enumerate() {
                let m_out = &manifest_rows[row];
                match m_out {
                    EvalOutcome::Selected { matched_path, leaf_site, .. } => {
                        reachable_leaves.insert((matched_path.clone(), leaf_site.line, leaf_site.column));
                    }
                    EvalOutcome::BlockedNull { matched_path, site } => {
                        reachable_leaves.insert((matched_path.clone(), site.line, site.column));
                    }
                    EvalOutcome::FallThrough => {}
                }

                let is_typed_eval = active.contains("types");
                if has_types_cond {
                    if is_typed_eval {
                        pkg_typed += 1;
                        total_typed_decisions += 1;
                    } else {
                        pkg_runtime_total += 1;
                        runtime_controls_total += 1;
                        if matches!(&m_out, EvalOutcome::Selected { matched_path, .. } if matched_path.last().map(String::as_str) == Some("default"))
                        {
                            pkg_runtime_default += 1;
                            runtime_controls_default += 1;
                        }
                    }
                } else if !active.is_empty() {
                    pkg_typed += 1;
                    total_typed_decisions += 1;
                }

                // Paired template evaluation & regeneration-drift comparison.
                if let Some((ref slot_key, _)) = paired_tpl {
                    let t_out = &template_rows[row];
                    let outer = outer_path_for_active(active, m_out, t_out);
                    let site_idx_opt = gen_site_map
                        .get(&(slot_key.clone(), outer.clone()))
                        .copied()
                        .or_else(|| gen_site_map.iter().find(|((sk, _), _)| sk == slot_key).map(|(_, &idx)| idx));
                    if is_typed_eval && let Some(idx) = site_idx_opt {
                        generator_sites[idx].governed_decisions += 1;
                    }
                    if m_out.sig() != t_out.sig() {
                        pkg_disagreements += 1;
                        let (gen_site, gen_key) = if let Some(idx) = site_idx_opt {
                            generator_sites[idx].disagreements += 1;
                            (
                                generator_sites[idx].site.clone(),
                                (generator_sites[idx].slot.clone(), generator_sites[idx].outer_path.clone()),
                            )
                        } else {
                            (sub.subpath_site.clone(), (slot_key.clone(), outer))
                        };
                        let m_site = match m_out {
                            EvalOutcome::Selected { leaf_site, .. } => leaf_site.clone(),
                            EvalOutcome::BlockedNull { site, .. } => site.clone(),
                            EvalOutcome::FallThrough => sub.subpath_site.clone(),
                        };
                        regen_disagreements.push(RegenDisagreement {
                            package_name: manifest.package_name.clone(),
                            manifest_path: manifest.manifest_path.clone(),
                            subpath: sub.subpath.clone(),
                            condition_set: active.iter().cloned().collect(),
                            manifest_outcome: m_out.describe(),
                            template_outcome: t_out.describe(),
                            manifest_site: m_site,
                            generator_site: gen_site,
                            generator_site_key: gen_key,
                        });
                    }
                }
            }

            // 2. Find every unreachable / shadowed terminal leaf in this manifest subpath.
            let mut leaves = Vec::new();
            collect_leaves(&sub.tree, &mut Vec::new(), &mut leaves);
            for leaf in leaves {
                if reachable_leaves.contains(&(leaf.path_keys.clone(), leaf.site.line, leaf.site.column)) {
                    continue;
                }
                let req: BTreeSet<String> = leaf.path_keys.iter().filter(|k| k.as_str() != "default").cloned().collect();
                if req.contains("import") && req.contains("require") {
                    continue;
                }
                // Find the minimal valid condition set satisfying `req`.
                let Some(row) = eval_sets.iter().position(|s| req.is_subset(s)) else { continue };
                let witness_active = &eval_sets[row];
                let selected = manifest_rows[row].clone();
                let (selected_path, selected_target, selected_site) = match selected {
                    EvalOutcome::Selected { target, matched_path, leaf_site } => (matched_path, target, leaf_site),
                    EvalOutcome::BlockedNull { matched_path, site } => (matched_path, "null".to_string(), site),
                    EvalOutcome::FallThrough => continue,
                };
                let shadowed_target = leaf.target.unwrap_or_else(|| "null".to_string());
                let same_stem_ts = is_same_stem_ts_substitution(&selected_target, &shadowed_target);
                if same_stem_ts {
                    same_stem_ts_count += 1;
                }
                let outer_path: Vec<String> = leaf.path_keys[..leaf.path_keys.len().saturating_sub(1)].to_vec();
                let linked_gen_site = paired_tpl
                    .as_ref()
                    .and_then(|(sk, _)| gen_site_map.get(&(sk.clone(), outer_path.clone())).map(|&idx| generator_sites[idx].site.clone()));

                pkg_shadowed += 1;
                shadowed_branches.push(ShadowedBranch {
                    package_name: manifest.package_name.clone(),
                    manifest_path: manifest.manifest_path.clone(),
                    subpath: sub.subpath.clone(),
                    condition_set: witness_active.iter().cloned().collect(),
                    shadowed_path: leaf.path_keys,
                    shadowed_target,
                    shadowed_site: leaf.site,
                    selected_path,
                    selected_target,
                    selected_site,
                    generator_site: linked_gen_site,
                    same_stem_ts,
                });
            }
        }

        packages.push(PackageSummary {
            package_name: manifest.package_name.clone(),
            manifest_path: manifest.manifest_path.clone(),
            conditional_subpaths: pkg_cond_subpaths,
            typed_decisions: pkg_typed,
            shadowed_branches: pkg_shadowed,
            runtime_controls: pkg_runtime_total,
            runtime_controls_default: pkg_runtime_default,
            regen_disagreements: pkg_disagreements,
        });
    }

    // Minimize subpath length, active conditions count, then deterministic lexicographic order.
    shadowed_branches.sort_by(|a, b| {
        a.subpath
            .len()
            .cmp(&b.subpath.len())
            .then_with(|| a.condition_set.len().cmp(&b.condition_set.len()))
            .then_with(|| a.subpath.cmp(&b.subpath))
            .then_with(|| a.condition_set.cmp(&b.condition_set))
            .then_with(|| a.manifest_path.cmp(&b.manifest_path))
            .then_with(|| a.shadowed_site.line.cmp(&b.shadowed_site.line))
            .then_with(|| a.shadowed_site.column.cmp(&b.shadowed_site.column))
    });
    regen_disagreements.sort_by(|a, b| {
        a.subpath
            .len()
            .cmp(&b.subpath.len())
            .then_with(|| a.condition_set.len().cmp(&b.condition_set.len()))
            .then_with(|| a.subpath.cmp(&b.subpath))
            .then_with(|| a.condition_set.cmp(&b.condition_set))
            .then_with(|| a.manifest_path.cmp(&b.manifest_path))
            .then_with(|| a.manifest_site.line.cmp(&b.manifest_site.line))
            .then_with(|| a.manifest_site.column.cmp(&b.manifest_site.column))
    });

    GroupProof {
        group_id,
        title,
        generator_label: generator_opt.map(|g| format!("{}#{}", g.path, g.fn_name)),
        generator_fn_site: match group {
            ExportGroup::Standalone { manifest } => manifest.generator_site.clone(),
            _ => generator_opt.map(|g| g.fn_site.clone()),
        },
        source_digests: source_digests.into_iter().collect(),
        packages,
        generator_sites,
        total_conditional_subpaths,
        total_typed_decisions,
        shadowed_branches,
        same_stem_ts_count,
        runtime_controls_total,
        runtime_controls_default,
        regen_disagreements,
        manifest_unknowns,
        producer_unknown,
        bound_unknown,
        extra_sites,
    }
}

fn match_template_slot<'a>(
    subpath: &str,
    slot_templates: &BTreeMap<TemplateSlotKey, &'a ExportTree>,
) -> Option<(TemplateSlotKey, &'a ExportTree)> {
    if subpath == "." {
        slot_templates.get(&TemplateSlotKey::Root).map(|&t| (TemplateSlotKey::Root, t))
    } else if let Some(&t) = slot_templates.get(&TemplateSlotKey::LiteralSubpath(subpath.to_string())) {
        Some((TemplateSlotKey::LiteralSubpath(subpath.to_string()), t))
    } else {
        slot_templates.get(&TemplateSlotKey::DynamicSubpath).map(|&t| (TemplateSlotKey::DynamicSubpath, t))
    }
}

fn outer_path_for_active(active: &BTreeSet<String>, m_out: &EvalOutcome, t_out: &EvalOutcome) -> Vec<String> {
    let from_out = |o: &EvalOutcome| -> Option<Vec<String>> {
        match o {
            EvalOutcome::Selected { matched_path, .. } | EvalOutcome::BlockedNull { matched_path, .. } if matched_path.len() >= 2 => {
                Some(matched_path[..matched_path.len() - 1].to_vec())
            }
            _ => None,
        }
    };
    if let Some(p) = from_out(t_out).or_else(|| from_out(m_out)) {
        return p;
    }
    if active.contains("import") {
        vec!["import".to_string()]
    } else if active.contains("require") {
        vec!["require".to_string()]
    } else {
        Vec::new()
    }
}

fn template_shadowed_outer_paths(tree: &ExportTree, visits: &mut usize) -> Result<BTreeSet<Vec<String>>, String> {
    let mut conds = BTreeSet::new();
    collect_non_default_conditions(tree, &mut conds)?;
    let sets = enumerate_condition_sets(&conds)?;
    let mut reachable = BTreeSet::new();
    for active in &sets {
        match eval_tree(tree, active, visits)? {
            EvalOutcome::Selected { matched_path, leaf_site, .. } => {
                reachable.insert((matched_path, leaf_site.line, leaf_site.column));
            }
            EvalOutcome::BlockedNull { matched_path, site } => {
                reachable.insert((matched_path, site.line, site.column));
            }
            EvalOutcome::FallThrough => {}
        }
    }
    let mut leaves = Vec::new();
    collect_leaves(tree, &mut Vec::new(), &mut leaves);
    let mut shadowed_outers = BTreeSet::new();
    for leaf in leaves {
        if reachable.contains(&(leaf.path_keys.clone(), leaf.site.line, leaf.site.column)) {
            continue;
        }
        let req: BTreeSet<String> = leaf.path_keys.iter().filter(|k| k.as_str() != "default").cloned().collect();
        if req.contains("import") && req.contains("require") {
            continue;
        }
        let outer = leaf.path_keys[..leaf.path_keys.len().saturating_sub(1)].to_vec();
        shadowed_outers.insert(outer);
    }
    Ok(shadowed_outers)
}

// ---------------------------------------------------------------------------
// Diff Contrast & Witness Replay
// ---------------------------------------------------------------------------

fn replay_condition_on_group(
    group: &ExportGroup<'_>,
    manifest_path: &str,
    subpath: &str,
    condition_set: &[String],
) -> Option<(String, Option<String>)> {
    let active: BTreeSet<String> = condition_set.iter().cloned().collect();
    let mut visits = 0usize;

    let (manifest, generator_opt) = match group {
        ExportGroup::Generator { generator, members } => {
            let m = members.iter().find(|(m, _)| m.manifest_path == manifest_path).map(|(m, _)| *m)?;
            (m, Some(*generator))
        }
        ExportGroup::UnresolvedLink { manifest, .. } | ExportGroup::Standalone { manifest } => {
            if manifest.manifest_path != manifest_path {
                return None;
            }
            (*manifest, None)
        }
    };

    let sub = manifest.subpaths.iter().find(|s| s.subpath == subpath)?;
    let m_out = eval_tree(&sub.tree, &active, &mut visits).ok()?;

    let tpl_desc = generator_opt.and_then(|generator| {
        let mut slots = BTreeMap::new();
        for tpl in &generator.templates {
            if tree_has_conditions(&tpl.tree) {
                slots.entry(tpl.slot.clone()).or_insert(&tpl.tree);
            }
        }
        let (_, tpl_tree) = match_template_slot(subpath, &slots)?;
        eval_tree(tpl_tree, &active, &mut visits).ok().map(|o| o.describe())
    });

    Some((m_out.describe(), tpl_desc))
}

fn compute_diff_contrast(
    has_base: bool,
    base_pair: Option<(&ExportGroup<'_>, &GroupProof)>,
    head_group: &ExportGroup<'_>,
    head: &GroupProof,
) -> (Option<String>, Option<String>) {
    if !has_base {
        return (None, None);
    }
    let Some((base_group, base)) = base_pair else {
        let note = if !head.shadowed_branches.is_empty() {
            format!("new export-order witness in head ({}/{} shadowed branches)", head.shadowed_branches.len(), head.total_typed_decisions)
        } else if !head.regen_disagreements.is_empty() {
            format!(
                "new regeneration-drift witness in head (0 shadowed now, {} disagreements across {}/{} generator sites)",
                head.regen_disagreements.len(),
                head.disagreeing_generator_sites(),
                head.generator_sites.len()
            )
        } else {
            format!("new clean conditional exports in head (0/{} shadowed)", head.total_typed_decisions)
        };
        return (Some(note), None);
    };

    let bs = base.shadowed_branches.len();
    let hs = head.shadowed_branches.len();
    let bd = base.regen_disagreements.len();
    let hd = head.regen_disagreements.len();
    let bg = base.shadowing_generator_sites();
    let hg = head.shadowing_generator_sites();

    let note = if bs > 0 && hs == 0 && hd == 0 && head.status() == StudyStatus::ExhaustiveWithinScope {
        format!(
            "resolved: shadowed branches {bs}/{} -> 0/{} and shadowing generator sites {bg}/{} -> 0/{} (0 regeneration disagreements)",
            base.total_typed_decisions,
            head.total_typed_decisions,
            base.generator_sites.len(),
            head.generator_sites.len()
        )
    } else if bs > 0 && hs == 0 && hd > 0 {
        format!(
            "partially fixed (regeneration drift): manifest shadowed branches {bs}/{} -> 0/{}, but {hd} regeneration disagreements remain across {}/{} generator sites",
            base.total_typed_decisions,
            head.total_typed_decisions,
            head.disagreeing_generator_sites(),
            head.generator_sites.len()
        )
    } else if bs == 0 && bd == 0 && (hs > 0 || hd > 0) {
        format!("regression: shadowed branches 0 -> {hs}/{} and regeneration disagreements 0 -> {hd}", head.total_typed_decisions)
    } else if bs != hs || bd != hd || bg != hg {
        format!(
            "changed: shadowed branches {bs}/{} -> {hs}/{}, regeneration disagreements {bd} -> {hd}",
            base.total_typed_decisions, head.total_typed_decisions
        )
    } else {
        format!("unchanged: {hs}/{} shadowed branches, {hd} regeneration disagreements in both base and head", head.total_typed_decisions)
    };

    let replay_note = if let Some(bw) = base.shortest_shadowed() {
        replay_condition_on_group(head_group, &bw.manifest_path, &bw.subpath, &bw.condition_set).map(|(m_desc, t_desc)| {
            let conds = format!("{{{}}}", bw.condition_set.join(", "));
            match t_desc {
                Some(td) => format!(
                    "Replayed base witness {} `{}` {conds} on head: manifest selects {m_desc}; linked generator template selects {td}.",
                    bw.package_name, bw.subpath
                ),
                None => format!("Replayed base witness {} `{}` {conds} on head: manifest selects {m_desc}.", bw.package_name, bw.subpath),
            }
        })
    } else if let Some(bd_w) = base.shortest_disagreement() {
        replay_condition_on_group(head_group, &bd_w.manifest_path, &bd_w.subpath, &bd_w.condition_set).map(|(m_desc, t_desc)| {
            let conds = format!("{{{}}}", bd_w.condition_set.join(", "));
            match t_desc {
                Some(td) => format!(
                    "Replayed base drift witness {} `{}` {conds} on head: manifest selects {m_desc}; linked generator template selects {td}.",
                    bd_w.package_name, bd_w.subpath
                ),
                None => {
                    format!("Replayed base drift witness {} `{}` {conds} on head: manifest selects {m_desc}.", bd_w.package_name, bd_w.subpath)
                }
            }
        })
    } else if let Some(hw) = head.shortest_shadowed() {
        replay_condition_on_group(base_group, &hw.manifest_path, &hw.subpath, &hw.condition_set).map(|(m_desc, t_desc)| {
            let conds = format!("{{{}}}", hw.condition_set.join(", "));
            match t_desc {
                Some(td) => format!(
                    "Replayed head witness {} `{}` {conds} on base: base manifest selected {m_desc}; base generator template selected {td}.",
                    hw.package_name, hw.subpath
                ),
                None => format!("Replayed head witness {} `{}` {conds} on base: base manifest selected {m_desc}.", hw.package_name, hw.subpath),
            }
        })
    } else if let Some(hd_w) = head.shortest_disagreement() {
        replay_condition_on_group(base_group, &hd_w.manifest_path, &hd_w.subpath, &hd_w.condition_set).map(|(m_desc, t_desc)| {
            let conds = format!("{{{}}}", hd_w.condition_set.join(", "));
            match t_desc {
                Some(td) => format!(
                    "Replayed head drift witness {} `{}` {conds} on base: base manifest selected {m_desc}; base generator template selected {td}.",
                    hd_w.package_name, hd_w.subpath
                ),
                None => format!("Replayed head drift witness {} `{}` {conds} on base: base manifest selected {m_desc}.", hd_w.package_name, hd_w.subpath),
            }
        })
    } else {
        None
    };

    (Some(note), replay_note)
}

// ---------------------------------------------------------------------------
// StudyCase Construction (`interactive: None`, clean `studyOps.buildCard`)
// ---------------------------------------------------------------------------

fn build_case(
    head_group: &ExportGroup<'_>,
    proof: &GroupProof,
    has_base: bool,
    base_pair: Option<(&ExportGroup<'_>, &GroupProof)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let mut id = proof.group_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{}-{suffix}", proof.group_id);
        suffix += 1;
    }

    let status = proof.status();
    let (diff_note, replay_note) = compute_diff_contrast(has_base, base_pair, head_group, proof);
    let sites = collect_case_sites(proof);

    let unknown_reason = if let Some(ref b) = proof.bound_unknown {
        Some(b.clone())
    } else if let Some((ref reason, _)) = proof.producer_unknown {
        Some(format!("producer linkage unknown: {reason}"))
    } else {
        proof.manifest_unknowns.first().map(|(r, _)| r.clone())
    };

    let headline = build_headline(proof, status);
    let summary_metrics = build_metrics(proof, diff_note.as_deref());
    let input = build_input(proof);
    let observations = build_observations(proof, diff_note.as_deref(), replay_note.as_deref());
    let coverage = build_coverage(proof, status);

    StudyCase {
        study: "export-order".to_string(),
        id,
        title: proof.title.clone(),
        headline,
        status,
        scope: format!(
            "ordered conditional exports decision tree + static build-hook generator templates; bounded <= {MAX_SUBPATHS} subpaths, <= {MAX_CONDITIONS} conditions, <= {MAX_NESTING} nesting levels, <= {MAX_VISITS} node visits"
        ),
        assumptions: default_assumptions(),
        source_digests: proof.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason,
    }
}

fn build_headline(proof: &GroupProof, status: StudyStatus) -> String {
    let pkg_count = proof.packages.len();
    let shadowed = proof.shadowed_branches.len();
    let total = proof.total_typed_decisions;
    let disagreements = proof.regen_disagreements.len();
    let gen_total = proof.generator_sites.len();
    let gen_shadow = proof.shadowing_generator_sites();

    match status {
        StudyStatus::Unknown => {
            let reason = proof
                .bound_unknown
                .as_deref()
                .or_else(|| proof.producer_unknown.as_ref().map(|(r, _)| r.as_str()))
                .or_else(|| proof.manifest_unknowns.first().map(|(r, _)| r.as_str()))
                .unwrap_or("unmodeled export feature");
            format!("Conditional exports order could not be proved within scope: {reason}.")
        }
        StudyStatus::Witness if shadowed > 0 => {
            let w = proof.shortest_shadowed().expect("non-empty shadowed");
            let conds = format!("{{{}}}", w.condition_set.join(", "));
            let producer_tail = if let Some((ref reason, _)) = proof.producer_unknown {
                format!("; producer linkage unknown ({reason})")
            } else if gen_total > 0 {
                format!(" across {gen_shadow}/{gen_total} shadowing generator sites ({disagreements} regeneration disagreements)")
            } else {
                String::new()
            };
            format!(
                "Earlier `default` shadows {shadowed}/{total} explicit conditional export branches across {pkg_count} package(s){producer_tail}; shortest witness `{}` `{}` {conds} selects `{}` instead of `{}`.",
                w.package_name, w.subpath, w.selected_target, w.shadowed_target
            )
        }
        StudyStatus::Witness => {
            let d = proof.shortest_disagreement().expect("non-empty disagreements");
            let conds = format!("{{{}}}", d.condition_set.join(", "));
            format!(
                "Producer-template drift: committed manifests have 0/{total} shadowed branches now, but regeneration disagrees on {disagreements}/{total} decisions across {}/{gen_total} generator sites (shortest witness `{}` `{}` {conds}: manifest {}, generator {}).",
                proof.disagreeing_generator_sites(),
                d.package_name,
                d.subpath,
                d.manifest_outcome,
                d.template_outcome
            )
        }
        StudyStatus::ExhaustiveWithinScope => {
            if gen_total > 0 {
                format!(
                    "All {total}/{total} typed conditional export decisions across {pkg_count} package(s) are reachable (0/{total} shadowed, 0/{total} regeneration disagreements across {gen_total}/{gen_total} generator sites; {}/{} runtime-only controls select `default`).",
                    proof.runtime_controls_default, proof.runtime_controls_total
                )
            } else {
                format!(
                    "All {total}/{total} conditional export decisions across {pkg_count} package(s) are reachable (0/{total} shadowed; {}/{} runtime-only controls select `default`).",
                    proof.runtime_controls_default, proof.runtime_controls_total
                )
            }
        }
    }
}

fn build_metrics(proof: &GroupProof, diff_note: Option<&str>) -> Vec<(String, String)> {
    let mut m = vec![
        ("Packages".to_string(), proof.packages.len().to_string()),
        ("Conditional subpaths".to_string(), proof.total_conditional_subpaths.to_string()),
        ("Shadowed branches".to_string(), format!("{}/{}", proof.shadowed_branches.len(), proof.total_typed_decisions)),
        (
            "Runtime-only controls".to_string(),
            format!("{}/{} select default", proof.runtime_controls_default, proof.runtime_controls_total),
        ),
    ];
    if proof.generator_label.is_some() || proof.producer_unknown.is_some() {
        if let Some((ref reason, _)) = proof.producer_unknown {
            m.push(("Producer linkage".to_string(), format!("unknown ({reason})")));
        } else {
            m.push((
                "Generator sites".to_string(),
                format!("{}/{} shadowing", proof.shadowing_generator_sites(), proof.generator_sites.len()),
            ));
            m.push((
                "Regeneration disagreements".to_string(),
                format!(
                    "{} across {}/{} generator sites",
                    proof.regen_disagreements.len(),
                    proof.disagreeing_generator_sites(),
                    proof.generator_sites.len()
                ),
            ));
        }
    }
    if let Some(w) = proof.shortest_shadowed() {
        m.push(("Shortest witness".to_string(), format!("{} `{}` {{{}}}", w.package_name, w.subpath, w.condition_set.join(", "))));
    } else if let Some(d) = proof.shortest_disagreement() {
        m.push(("Shortest drift witness".to_string(), format!("{} `{}` {{{}}}", d.package_name, d.subpath, d.condition_set.join(", "))));
    } else {
        m.push(("Shortest witness".to_string(), "none".to_string()));
    }
    if let Some(note) = diff_note {
        m.push(("Diff contrast".to_string(), note.to_string()));
    }
    m
}

fn build_input(proof: &GroupProof) -> String {
    if let Some(w) = proof.shortest_shadowed() {
        format!("package = {}, subpath = \"{}\", conditions = {{{}}}", w.package_name, w.subpath, w.condition_set.join(", "))
    } else if let Some(d) = proof.shortest_disagreement() {
        format!(
            "package = {}, subpath = \"{}\", conditions = {{{}}} (regeneration drift)",
            d.package_name,
            d.subpath,
            d.condition_set.join(", ")
        )
    } else {
        format!(
            "all {} conditional subpaths x enumerated condition sets ({} typed decisions, {} runtime controls)",
            proof.total_conditional_subpaths, proof.total_typed_decisions, proof.runtime_controls_total
        )
    }
}

fn build_observations(proof: &GroupProof, diff_note: Option<&str>, replay_note: Option<&str>) -> Vec<String> {
    let mut obs = Vec::new();

    if let Some(w) = proof.shortest_shadowed() {
        let conds = format!("{{{}}}", w.condition_set.join(", "));
        let gen_part = w.generator_site.as_ref().map_or_else(String::new, |g| format!(" (produced by {}:{}:{})", g.path, g.line, g.column));
        obs.push(format!(
            "Shortest shadowed witness: {} subpath `{}` with {conds} selects `{}` (`{}`) before explicit `{}` (`{}`){gen_part}.",
            w.package_name,
            w.subpath,
            w.selected_target,
            w.selected_path.join("."),
            w.shadowed_target,
            w.shadowed_path.join(".")
        ));
    }

    if let Some(d) = proof.shortest_disagreement() {
        let conds = format!("{{{}}}", d.condition_set.join(", "));
        obs.push(format!(
            "Shortest regeneration-drift witness: {} subpath `{}` with {conds} currently selects {} in manifest, while linked generator site {}:{}:{} emits {}.",
            d.package_name,
            d.subpath,
            d.manifest_outcome,
            d.generator_site.path,
            d.generator_site.line,
            d.generator_site.column,
            d.template_outcome
        ));
    }

    if proof.runtime_controls_total > 0 {
        obs.push(format!(
            "Runtime-only controls (without `types`): {}/{} select `default` cleanly.",
            proof.runtime_controls_default, proof.runtime_controls_total
        ));
    }

    for pkg in &proof.packages {
        obs.push(format!(
            "Package `{}` ({}): {} conditional subpaths, {}/{} shadowed branches, {} regeneration disagreements, {}/{} runtime-only controls clean.",
            pkg.package_name,
            pkg.manifest_path,
            pkg.conditional_subpaths,
            pkg.shadowed_branches,
            pkg.typed_decisions,
            pkg.regen_disagreements,
            pkg.runtime_controls_default,
            pkg.runtime_controls
        ));
    }

    for gs in &proof.generator_sites {
        let slot_label = match &gs.slot {
            TemplateSlotKey::Root => "root `.`".to_string(),
            TemplateSlotKey::LiteralSubpath(s) => format!("subpath `{s}`"),
            TemplateSlotKey::DynamicSubpath => "dynamic subpath".to_string(),
        };
        let outer_label = if gs.outer_path.is_empty() { "top-level".to_string() } else { gs.outer_path.join(".") };
        obs.push(format!(
            "Generator site {}:{}:{} ({slot_label} -> {outer_label}): governs {} typed decision(s), shadows={}, disagreements={}.",
            gs.site.path, gs.site.line, gs.site.column, gs.governed_decisions, gs.shadows_branch, gs.disagreements
        ));
    }

    if proof.same_stem_ts_count > 0 || proof.total_typed_decisions > 0 {
        obs.push(format!(
            "TypeScript extension substitution caveat: {}/{} shadowed branch pairs share a matching `.d.*` stem; TypeScript extension substitution may still resolve matching-stem declaration files, so this proves unreachable explicit conditional export choices and regeneration drift without claiming a live compiler error.",
            proof.same_stem_ts_count,
            proof.shadowed_branches.len()
        ));
    }

    if let Some((ref reason, _)) = proof.producer_unknown {
        obs.push(format!("Producer linkage unknown: {reason}. Direct manifest artifact analysis remains valid where parsed cleanly."));
    }
    for (reason, _) in &proof.manifest_unknowns {
        obs.push(format!("Manifest unknown: {reason}."));
    }
    if let Some(ref b) = proof.bound_unknown {
        obs.push(format!("Bound exceeded: {b}."));
    }
    if let Some(note) = diff_note {
        obs.push(format!("Diff contrast vs base: {note}."));
    }
    if let Some(replay) = replay_note {
        obs.push(replay.to_string());
    }

    obs
}

fn build_coverage(proof: &GroupProof, status: StudyStatus) -> String {
    match status {
        StudyStatus::Unknown => {
            "incomplete (duplicate JSON/JS keys, unmodeled spread/computed key, unresolved generator linkage, or bound exceeded)"
                .to_string()
        }
        StudyStatus::Witness if proof.producer_unknown.is_some() => format!(
            "direct manifest decision-tree proof across {} conditional subpaths ({} typed decisions); producer regeneration linkage is unknown",
            proof.total_conditional_subpaths, proof.total_typed_decisions
        ),
        _ => format!(
            "exhaustive decision-tree evaluation across {} conditional subpaths ({} typed decisions, {} runtime controls) and {} linked generator template site(s)",
            proof.total_conditional_subpaths,
            proof.total_typed_decisions,
            proof.runtime_controls_total,
            proof.generator_sites.len()
        ),
    }
}

fn collect_case_sites(proof: &GroupProof) -> Vec<StudySite> {
    let mut sites = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |s: &StudySite| {
        if seen.insert((s.path.clone(), s.line, s.column, s.label.clone())) {
            sites.push(s.clone());
        }
    };

    if let Some(ref fn_site) = proof.generator_fn_site {
        push(fn_site);
    }
    for gs in &proof.generator_sites {
        push(&gs.site);
    }
    if let Some(w) = proof.shortest_shadowed() {
        push(&w.selected_site);
        push(&w.shadowed_site);
        if let Some(ref g) = w.generator_site {
            push(g);
        }
    }
    if let Some(d) = proof.shortest_disagreement() {
        push(&d.manifest_site);
        push(&d.generator_site);
    }
    for (_, site) in &proof.manifest_unknowns {
        push(site);
    }
    if let Some((_, Some(ref site))) = proof.producer_unknown {
        push(site);
    }
    for site in &proof.extra_sites {
        push(site);
    }
    sites
}

fn default_assumptions() -> Vec<String> {
    vec![
        "Node.js conditional exports evaluate object keys in exact source order; the first matching condition wins, `default` matches every condition set, nested unmatched condition objects fall through, and terminal `null` blocks fall-through.".to_string(),
        "Static build-hook linkage assumes a successful package build invokes the resolved generator hook and JSON serialization preserves object property order; no build script is executed.".to_string(),
        "TypeScript extension substitution may still resolve matching-stem `.d.*` declaration files even when an explicit `types` branch is shadowed; this study proves unreachable explicit export choices and regeneration drift rather than a live compiler error.".to_string(),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str, line: u32) -> StudySite {
        StudySite { path: "package.json".to_string(), line, column: 1, label: label.to_string(), excerpt: label.to_string() }
    }

    #[test]
    fn fallthrough_differs_from_terminal_null_blocking() {
        // `{ "node": { "require": "./node.cjs" }, "default": "./fallback.mjs" }`
        let fallthrough_tree = ExportTree::Conditions {
            site: mk_site("root", 1),
            entries: vec![
                CondBranch {
                    key: "node".to_string(),
                    key_site: mk_site("node", 2),
                    value: ExportTree::Conditions {
                        site: mk_site("node_obj", 2),
                        entries: vec![CondBranch {
                            key: "require".to_string(),
                            key_site: mk_site("require", 3),
                            value: ExportTree::Target { value: "./node.cjs".to_string(), site: mk_site("node.cjs", 3) },
                        }],
                    },
                },
                CondBranch {
                    key: "default".to_string(),
                    key_site: mk_site("default", 4),
                    value: ExportTree::Target { value: "./fallback.mjs".to_string(), site: mk_site("fallback", 4) },
                },
            ],
        };
        let mut visits = 0;
        let active_import = BTreeSet::from(["node".to_string(), "import".to_string()]);
        let out = eval_tree(&fallthrough_tree, &active_import, &mut visits).unwrap();
        assert!(matches!(out, EvalOutcome::Selected { ref target, .. } if target == "./fallback.mjs"), "{out:?}");

        // `{ "browser": null, "default": "./node.mjs" }`
        let null_block_tree = ExportTree::Conditions {
            site: mk_site("root", 1),
            entries: vec![
                CondBranch {
                    key: "browser".to_string(),
                    key_site: mk_site("browser", 2),
                    value: ExportTree::Null { site: mk_site("null", 2) },
                },
                CondBranch {
                    key: "default".to_string(),
                    key_site: mk_site("default", 3),
                    value: ExportTree::Target { value: "./node.mjs".to_string(), site: mk_site("node.mjs", 3) },
                },
            ],
        };
        let active_browser = BTreeSet::from(["browser".to_string(), "import".to_string()]);
        let out_null = eval_tree(&null_block_tree, &active_browser, &mut visits).unwrap();
        assert!(matches!(out_null, EvalOutcome::BlockedNull { .. }), "{out_null:?}");
    }
}

#[cfg(test)]
mod manifest_tests {
    use super::*;

    #[test]
    fn json_parser_preserves_exact_key_order_and_flags_duplicates() {
        let text = r#"{
  "name": "@demo/pkg",
  "exports": {
    ".": {
      "import": { "default": "./dist/index.mjs", "types": "./dist/index.d.mts" },
      "require": { "types": "./dist/index.d.cts", "default": "./dist/index.cjs" }
    }
  }
}"#;
        let m = parse_manifest("packages/demo/package.json", text);
        assert!(m.manifest_unknowns.is_empty());
        assert_eq!(m.subpaths.len(), 1);
        let ExportTree::Conditions { entries, .. } = &m.subpaths[0].tree else { panic!("expected conditions") };
        assert_eq!(entries[0].key, "import");
        let ExportTree::Conditions { entries: imp, .. } = &entries[0].value else { panic!("expected import") };
        assert_eq!(imp.iter().map(|b| b.key.as_str()).collect::<Vec<_>>(), vec!["default", "types"]);
        let ExportTree::Conditions { entries: req, .. } = &entries[1].value else { panic!("expected require") };
        assert_eq!(req.iter().map(|b| b.key.as_str()).collect::<Vec<_>>(), vec!["types", "default"]);

        let dup_text = r#"{"name":"dup","exports":{".":{"import":{"types":"./a.d.ts","types":"./b.d.ts","default":"./a.js"}}}}"#;
        let dup_m = parse_manifest("packages/dup/package.json", dup_text);
        assert!(!dup_m.manifest_unknowns.is_empty(), "expected duplicate key unknown");
    }
}

// The workspace's JSON map drops duplicate keys and sorts the rest. Retain the member sequence for exports.
#[derive(serde::Deserialize)]
struct Package<'a> {
    name: Option<String>,
    #[serde(borrow)]
    exports: Option<Ordered<'a>>,
}

#[derive(serde::Deserialize)]
struct MemberName<'a>(#[serde(borrow)] std::borrow::Cow<'a, str>);

enum Ordered<'a> {
    Members(Vec<(MemberName<'a>, Ordered<'a>)>),
    Array(Vec<Ordered<'a>>),
    Target(String),
    Null,
    Invalid,
}

impl<'de: 'a, 'a> serde::Deserialize<'de> for Ordered<'a> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Order;
        impl<'de> serde::de::Visitor<'de> for Order {
            type Value = Ordered<'de>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a package export")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut entries = vec![];
                while let Some(entry) = map.next_entry()? {
                    entries.push(entry);
                }
                Ok(Ordered::Members(entries))
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut items = vec![];
                while let Some(item) = seq.next_element()? {
                    items.push(item);
                }
                Ok(Ordered::Array(items))
            }
            fn visit_str<E>(self, s: &str) -> Result<Self::Value, E> {
                Ok(Ordered::Target(s.into()))
            }
            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(Ordered::Null)
            }
            fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> {
                Ok(Ordered::Invalid)
            }
            fn visit_u64<E>(self, _: u64) -> Result<Self::Value, E> {
                Ok(Ordered::Invalid)
            }
            fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                Ok(Ordered::Invalid)
            }
            fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                Ok(Ordered::Invalid)
            }
        }
        d.deserialize_any(Order)
    }
}

struct ManifestSites<'a> {
    text: &'a str,
    lines: crate::front::local::LineIndex<'a>,
    unknowns: Vec<(String, StudySite)>,
}

impl ManifestSites<'_> {
    fn tree(&mut self, value: Ordered, site: StudySite, depth: usize) -> ExportTree {
        let reason = match value {
            _ if depth > MAX_NESTING + 1 => "export condition nesting bound exceeded".to_string(),
            Ordered::Target(value) => return ExportTree::Target { value, site },
            Ordered::Null => return ExportTree::Null { site },
            Ordered::Array(items) => {
                let items = items.into_iter().map(|item| self.tree(item, site.clone(), depth + 1)).collect();
                return ExportTree::Array { items, site };
            }
            Ordered::Members(members) => {
                let mut keys = BTreeSet::new();
                let mut entries = vec![];
                for (MemberName(key), child) in members {
                    let mut key_site = site.clone();
                    if let std::borrow::Cow::Borrowed(s) = key {
                        let start = (s.as_ptr() as usize - self.text.as_ptr() as usize - 1) as u32;
                        let span = self.lines.span(start, start + s.len() as u32 + 2);
                        key_site.line = span.line;
                        key_site.column = span.column;
                        key_site.excerpt = self.text[start as usize..].lines().next().unwrap_or_default().chars().take(120).collect();
                    }
                    key_site.label = format!("export key {key}");
                    if !keys.insert(key.clone()) {
                        let reason = format!("duplicate key {key} in JSON conditional exports");
                        self.unknowns.push((reason.clone(), key_site.clone()));
                        return ExportTree::Unmodeled { reason, site: key_site };
                    }
                    let value = self.tree(child, key_site.clone(), depth + 1);
                    entries.push(CondBranch { key: key.into_owned(), key_site, value });
                }
                return ExportTree::Conditions { entries, site };
            }
            Ordered::Invalid => "unsupported boolean or number in conditional exports".to_string(),
        };
        self.unknowns.push((reason.clone(), site.clone()));
        ExportTree::Unmodeled { reason, site }
    }
}

pub(super) fn parse_manifest(path: &str, text: &str) -> ManifestIr {
    let package_dir = crate::workspace::parent(path).to_owned();
    let mut package_name = if package_dir.is_empty() { path.into() } else { package_dir.clone() };
    let mut sites = ManifestSites { text, lines: crate::front::local::LineIndex::new(text), unknowns: vec![] };
    let root = StudySite { path: path.into(), line: 1, column: 1, label: "package.json#exports".into(), excerpt: String::new() };
    let mut subpaths = vec![];
    let mut subpaths_exceeded = None;
    match serde_json::from_str::<Package>(text) {
        Ok(pkg) => {
            if let Some(name) = pkg.name {
                package_name = name
            }
            if let Some(exports) = pkg.exports {
                match sites.tree(exports, root.clone(), 0) {
                    ExportTree::Conditions { entries, .. } if entries.iter().any(|e| e.key.starts_with('.')) => {
                        if entries.iter().any(|e| !e.key.starts_with('.')) {
                            sites.unknowns.push(("mixed subpath and condition keys".into(), root.clone()))
                        } else if entries.len() > MAX_SUBPATHS {
                            subpaths_exceeded = Some(entries.len());
                        } else {
                            subpaths = entries
                                .into_iter()
                                .map(|e| SubpathExportIr {
                                    is_pattern: e.key.contains('*'),
                                    subpath: e.key,
                                    subpath_site: e.key_site,
                                    tree: e.value,
                                })
                                .collect();
                        }
                    }
                    tree if tree_has_conditions(&tree) => {
                        subpaths.push(SubpathExportIr { subpath: ".".into(), subpath_site: root.clone(), is_pattern: false, tree })
                    }
                    _ => {}
                }
            }
        }
        Err(e) => sites.unknowns.push((e.to_string(), root.clone())),
    }
    let digest = super::value_flow::digest_bytes(text.as_bytes());
    ManifestIr {
        manifest_path: path.into(),
        package_dir,
        package_name,
        digest,
        subpaths_exceeded,
        has_conditional_exports: subpaths.iter().any(|s| tree_has_conditions(&s.tree)),
        subpaths,
        manifest_unknowns: sites.unknowns,
        generator_site: None,
    }
}

pub(super) fn generated_map(g: &GeneratorIr) -> ManifestIr {
    let subpaths = g
        .templates
        .iter()
        .map(|t| {
            let subpath = match &t.slot {
                TemplateSlotKey::Root => ".".into(),
                TemplateSlotKey::LiteralSubpath(s) => s.clone(),
                TemplateSlotKey::DynamicSubpath => "./*".into(),
            };
            SubpathExportIr {
                subpath,
                is_pattern: matches!(t.slot, TemplateSlotKey::DynamicSubpath),
                subpath_site: t.site.clone(),
                tree: t.tree.clone(),
            }
        })
        .collect();
    ManifestIr {
        manifest_path: g.path.clone(),
        package_name: g.fn_name.clone(),
        package_dir: crate::workspace::parent(&g.path).into(),
        digest: g.digest.clone(),
        generator_site: Some(g.fn_site.clone()),
        subpaths,
        subpaths_exceeded: None,
        has_conditional_exports: true,
        manifest_unknowns: g.unknown_reasons.clone(),
    }
}
