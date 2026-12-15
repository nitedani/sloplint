//! Whole-program default-ON rule (`missing-generated-value-encoder`) proving when a SQL
//! update-set dialect builder wraps explicit column assignments with the column's driver
//! encoder (`sql.param(val, col)` / `mapToDriverValue`) while interpolating generated update
//! hook values (`onUpdateFn()` / `$onUpdateFn()`) without attaching the column encoder.
//!
//! Strictly separates historical bug-fixing from equivalence refactoring: emits a P1 finding
//! whenever any dialect drops the column encoder, and exposes verified clean families
//! (`0` failures, strict nullish `??` fallback with column encoder attached across all dialects)
//! for `ConsolidateGeneratedEncoder`.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{
    ColumnClassInfo, DriverEncodeSite, ExplicitUpdateMapperInfo, FileId, FileKind, GeneratedEncoderProof, GeneratedValueHandling,
    ImportKind, MAX_GENERATED_ENCODER_CALLERS, Program, RepoPath, Resolution, prove_generated_encoder,
};
use crate::workspace;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "missing-generated-value-encoder",
    summary: "Generated column update hook value bypasses its column's driver encoder while explicit updates encode it",
    help: "wrap generated update hook values with the column encoder (e.g. sql.param(col.onUpdateFn(), col)) so custom codecs run on both explicit and generated updates",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// One participating dialect update-set builder site in a package family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedUpdateMember {
    pub file: FileId,
    pub site_index: usize,
}

/// One grounded package-level family of dialect update-set builders.
#[derive(Clone, Debug)]
pub struct GeneratedEncoderFamily {
    pub package_dir: String,
    pub members: Vec<GeneratedUpdateMember>,
    pub proof: GeneratedEncoderProof,
    pub driver_file: FileId,
    pub driver_site: DriverEncodeSite,
    pub explicit_mapper_file: FileId,
    pub explicit_mapper: ExplicitUpdateMapperInfo,
    pub column_class: Option<(FileId, ColumnClassInfo)>,
    pub export_reducer: Option<(FileId, usize)>,
    pub leaf_path: Option<RepoPath>,
    /// True only when all dialect branches already attach the column encoder via strict `??`
    /// fallback and share a uniform separator, tag variable, set parameter, and hook property.
    pub all_clean_nullish_bound: bool,
}

/// Detect all grounded generated-column-encoder update-set builder families across `program`.
pub fn detect(program: &Program) -> Vec<GeneratedEncoderFamily> {
    let mut by_pkg: BTreeMap<String, Vec<FileId>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if !facts.parsed || !matches!(facts.kind, FileKind::Source | FileKind::Config) {
            continue;
        }
        let pkg = package_dir(program, file);
        by_pkg.entry(pkg).or_default().push(file);
    }

    let runtime_adj = runtime_adjacency(program);
    let mut families = Vec::new();
    let mut reserved_paths: BTreeSet<RepoPath> = BTreeSet::new();

    for (pkg_dir, pkg_files) in by_pkg {
        let mut driver_candidate: Option<(FileId, DriverEncodeSite)> = None;
        let mut explicit_candidate: Option<(FileId, ExplicitUpdateMapperInfo)> = None;
        let mut export_reducer: Option<(FileId, usize)> = None;
        let mut param_classes = Vec::new();
        let mut noop_encoders = Vec::new();
        let mut param_ctors = Vec::new();
        let mut custom_codecs = Vec::new();
        let mut column_classes = Vec::new();
        let mut members: Vec<GeneratedUpdateMember> = Vec::new();

        for &file in &pkg_files {
            let facts = &program.files[file];
            let ge = &facts.generated_encoder;
            if export_reducer.is_none() && !ge.export_reducers.is_empty() {
                export_reducer = Some((file, 0));
            }
            if facts.kind != FileKind::Source || ge.has_hazard {
                continue;
            }
            if driver_candidate.is_none()
                && let Some(drv) = ge.driver_sites.iter().find(|d| !d.inline_only && d.bare_passthrough)
            {
                driver_candidate = Some((file, drv.clone()));
            }
            if explicit_candidate.is_none()
                && let Some(exp) = ge.explicit_mappers.iter().find(|m| m.wraps_with_column)
            {
                explicit_candidate = Some((file, exp.clone()));
            }
            param_classes.extend(ge.param_classes.iter().cloned());
            noop_encoders.extend(ge.noop_encoders.iter().cloned());
            param_ctors.extend(ge.param_ctors.iter().cloned());
            custom_codecs.extend(ge.custom_codecs.iter().cloned());
            for cc in &ge.column_classes {
                column_classes.push((file, cc.clone()));
            }
            for (site_index, site) in ge.update_sites.iter().enumerate() {
                if site.uses_inline_mode || site.handling == GeneratedValueHandling::PreEncodedOrRaw {
                    continue;
                }
                members.push(GeneratedUpdateMember { file, site_index });
            }
        }

        if members.is_empty() {
            continue;
        }
        // Grounding precondition 1: concrete driver encoder site that invokes `encoder.mapToDriverValue`
        // on `Param` while passing bare scalars through unencoded.
        let Some((driver_file, driver_site)) = driver_candidate else {
            continue;
        };
        // Grounding precondition 2: explicit update mapper wraps explicit scalar values with their column.
        let Some((explicit_mapper_file, explicit_mapper)) = explicit_candidate else {
            continue;
        };
        if explicit_mapper.param_class_name != driver_site.param_class_name
            && !param_ctors.iter().any(|c| c.param_class_name == driver_site.param_class_name)
        {
            continue;
        }
        // Grounding precondition 3: at least one differentiating (non-identity) codec exists for
        // `driver_site.map_method` (abstain on identity-only codecs).
        let has_differentiating_codec = custom_codecs.iter().any(|c| c.map_method == driver_site.map_method && c.is_differentiating);
        if !has_differentiating_codec {
            continue;
        }

        // Verify optional/default noop encoder connection whenever a site uses `BoundMissingEncoder`.
        let param_class_optional = param_classes.iter().any(|p| {
            p.class_name == driver_site.param_class_name
                && p.encoder_optional
                && p.default_encoder_ident
                    .as_ref()
                    .is_none_or(|def| noop_encoders.iter().any(|n| n.ident == *def && n.map_method == driver_site.map_method))
        });

        members.retain(|m| {
            let site = &program.files[m.file].generated_encoder.update_sites[m.site_index];
            match &site.handling {
                GeneratedValueHandling::BoundMissingEncoder { param_method, .. } => {
                    param_class_optional
                        || param_ctors.iter().any(|c| {
                            c.method_name == *param_method && c.param_class_name == driver_site.param_class_name && c.encoder_optional
                        })
                }
                GeneratedValueHandling::UnwrappedInterpolation { .. } | GeneratedValueHandling::BoundWithColumnEncoder { .. } => true,
                GeneratedValueHandling::PreEncodedOrRaw => false,
            }
        });

        if members.is_empty() {
            continue;
        }

        members.sort_by(|a, b| {
            let pa = program.files[a.file].path.as_str();
            let pb = program.files[b.file].path.as_str();
            let sa = program.files[a.file].generated_encoder.update_sites[a.site_index].method_bytes;
            let sb = program.files[b.file].generated_encoder.update_sites[b.site_index].method_bytes;
            (pa, sa).cmp(&(pb, sb))
        });

        let bound_flags: Vec<bool> = members
            .iter()
            .filter_map(|m| program.files[m.file].generated_encoder.update_sites[m.site_index].handling.attaches_encoder())
            .collect();
        if bound_flags.len() != members.len() {
            continue;
        }

        let proof = prove_generated_encoder(&bound_flags);

        // Match column base class carrying the family's hook property.
        let primary_hook = &program.files[members[0].file].generated_encoder.update_sites[members[0].site_index].hook_prop;
        let column_class = column_classes
            .iter()
            .find(|(_, cc)| cc.hook_prop == *primary_hook && cc.is_abstract)
            .or_else(|| column_classes.iter().find(|(_, cc)| cc.hook_prop == *primary_hook))
            .cloned();

        let distinct_files: BTreeSet<FileId> = members.iter().map(|m| m.file).collect();
        let all_clean_nullish_bound = proof.total_failures() == 0
            && distinct_files.len() >= 2
            && distinct_files.len() <= MAX_GENERATED_ENCODER_CALLERS
            && members.len() == distinct_files.len()
            && !distinct_files.iter().any(|&f| in_runtime_cycle(&runtime_adj, f))
            && is_uniform_clean_family(program, &members);

        let leaf_path = if all_clean_nullish_bound {
            let chosen = choose_leaf_path(program, &pkg_dir, &distinct_files, export_reducer.is_some(), &reserved_paths);
            if let Some(ref lp) = chosen {
                reserved_paths.insert(lp.clone());
            }
            chosen
        } else {
            None
        };

        families.push(GeneratedEncoderFamily {
            package_dir: pkg_dir,
            members,
            proof,
            driver_file,
            driver_site,
            explicit_mapper_file,
            explicit_mapper,
            column_class,
            export_reducer,
            leaf_path,
            all_clean_nullish_bound,
        });
    }

    families.sort_by(|a, b| {
        let pa = program.files[a.members[0].file].path.as_str();
        let pb = program.files[b.members[0].file].path.as_str();
        let sa = program.files[a.members[0].file].generated_encoder.update_sites[a.members[0].site_index].span.start;
        let sb = program.files[b.members[0].file].generated_encoder.update_sites[b.members[0].site_index].span.start;
        (pa, sa).cmp(&(pb, sb))
    });

    families
}

fn is_uniform_clean_family(program: &Program, members: &[GeneratedUpdateMember]) -> bool {
    let Some(first_m) = members.first() else { return false };
    let first = &program.files[first_m.file].generated_encoder.update_sites[first_m.site_index];
    if !first.handling.is_clean_nullish_bound() || first.separator_literal.is_none() {
        return false;
    }
    members.iter().all(|m| {
        let s = &program.files[m.file].generated_encoder.update_sites[m.site_index];
        s.handling == first.handling
            && s.separator_literal == first.separator_literal
            && s.tag_var == first.tag_var
            && s.set_param == first.set_param
            && s.hook_prop == first.hook_prop
            && s.set_type == first.set_type
            && s.return_type == first.return_type
    })
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for family in detect(program) {
        if family.proof.total_failures() == 0 {
            continue;
        }
        let failing_members: Vec<&GeneratedUpdateMember> = family
            .members
            .iter()
            .filter(|m| {
                let s = &program.files[m.file].generated_encoder.update_sites[m.site_index];
                s.handling.attaches_encoder() == Some(false)
            })
            .collect();
        let Some(primary) = failing_members.first() else {
            continue;
        };
        let primary_facts = &program.files[primary.file];
        let primary_site = &primary_facts.generated_encoder.update_sites[primary.site_index];
        let witness_desc = family
            .proof
            .shortest_witness
            .as_ref()
            .map(|w| format!("shortest witness: {}-column update produces {}", w.column_count, w.format_vectors()))
            .unwrap_or_else(|| "generated column value bypasses driver encoder".to_string());

        let explicit_pass = family.proof.explicit_comparisons.saturating_sub(family.proof.failing_explicit);
        let message = format!(
            "{}/{} update-set builders drop the column driver encoder (`{}`) on generated `{}` values ({}/{} parameter vectors wrong; {}/{} generated fail, {}/{} explicit-only pass; {witness_desc})",
            failing_members.len(),
            family.members.len(),
            family.driver_site.map_method,
            primary_site.hook_prop,
            family.proof.total_failures(),
            family.proof.total_comparisons,
            family.proof.failing_generated,
            family.proof.generated_comparisons,
            explicit_pass,
            family.proof.explicit_comparisons,
        );

        let subject = format!("missing-generated-encoder:{}:{}", primary_site.method_name, primary_site.hook_prop);
        let mut finding = Finding::new(&RULE, &primary_facts.path, primary_site.span, MODULE_ANCHOR, &subject, message);
        finding.measure = failing_members.len() as u32;

        for sib in &failing_members[1..] {
            let sib_facts = &program.files[sib.file];
            let sib_site = &sib_facts.generated_encoder.update_sites[sib.site_index];
            let note = match &sib_site.handling {
                GeneratedValueHandling::BoundMissingEncoder { param_method, .. } => {
                    format!("`{}` omits column encoder argument in `{}.{param_method}(...)`", sib_site.method_name, sib_site.tag_var)
                }
                _ => format!("`{}` interpolates generated `{}` directly without column encoder", sib_site.method_name, sib_site.hook_prop),
            };
            finding.witness.push(Witness { path: sib_facts.path.clone(), span: sib_site.span, note });
        }

        finding.witness.push(Witness {
            path: program.files[family.explicit_mapper_file].path.clone(),
            span: family.explicit_mapper.span,
            note: format!(
                "explicit update path `{}` wraps values with `{}` and column encoder",
                family.explicit_mapper.fn_name, family.explicit_mapper.param_class_name
            ),
        });
        finding.witness.push(Witness {
            path: program.files[family.driver_file].path.clone(),
            span: family.driver_site.span,
            note: format!(
                "driver invokes `{}` only on `{}` instances and passes bare values through unencoded",
                family.driver_site.map_method, family.driver_site.param_class_name
            ),
        });

        out.push(finding);
    }
}

fn choose_leaf_path(
    program: &Program,
    pkg_dir: &str,
    distinct_files: &BTreeSet<FileId>,
    has_export_reducer: bool,
    reserved_paths: &BTreeSet<RepoPath>,
) -> Option<RepoPath> {
    let common_dir = common_ancestor_dir(program, pkg_dir, distinct_files);
    let ext = choose_extension(program, distinct_files);

    let mut candidate_dirs: Vec<String> = Vec::new();
    let mut push_dir = |d: String| {
        if (pkg_dir.is_empty() || d == pkg_dir || d.starts_with(&format!("{pkg_dir}/"))) && !candidate_dirs.contains(&d) {
            candidate_dirs.push(d);
        }
    };

    push_dir(common_dir.clone());
    push_dir(join_dir(&common_dir, "internal"));
    push_dir(join_dir(&join_dir(pkg_dir, "src"), "internal"));
    push_dir(join_dir(pkg_dir, "internal"));

    for dir in candidate_dirs {
        for suffix in 0..=16usize {
            let stem = if suffix == 0 { "assignments".to_string() } else { format!("assignments{suffix}") };
            let rel = if dir.is_empty() { format!("{stem}.{ext}") } else { format!("{dir}/{stem}.{ext}") };
            let candidate = RepoPath::new(rel);
            if program.file(&candidate).is_some() || program.snapshot.text(&candidate).is_some() || reserved_paths.contains(&candidate) {
                continue;
            }
            if !has_export_reducer && is_public_export_path(program, pkg_dir, &candidate) {
                continue;
            }
            if would_violate_layers(program, distinct_files, &candidate) {
                continue;
            }
            if would_create_tangle(program, distinct_files, &candidate) {
                continue;
            }
            return Some(candidate);
        }
    }

    None
}

fn choose_extension(program: &Program, files: &BTreeSet<FileId>) -> &'static str {
    let mut any_ts = false;
    let mut all_mts = true;
    let mut all_cts = true;
    for &f in files {
        match program.files[f].path.as_str().rsplit('.').next() {
            Some("ts" | "tsx") => {
                any_ts = true;
                all_mts = false;
                all_cts = false;
            }
            Some("mts") => {
                any_ts = true;
                all_cts = false;
            }
            Some("cts") => {
                any_ts = true;
                all_mts = false;
            }
            _ => {
                all_mts = false;
                all_cts = false;
            }
        }
    }
    if all_mts {
        "mts"
    } else if all_cts {
        "cts"
    } else if any_ts {
        "ts"
    } else {
        "js"
    }
}

fn common_ancestor_dir(program: &Program, pkg_dir: &str, files: &BTreeSet<FileId>) -> String {
    let mut iter = files.iter().map(|&f| workspace::parent(program.files[f].path.as_str()));
    let Some(first) = iter.next() else {
        return pkg_dir.to_string();
    };
    let mut prefix: Vec<&str> = if first.is_empty() { Vec::new() } else { first.split('/').collect() };
    for dir in iter {
        let parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
        let common = prefix.iter().zip(&parts).take_while(|(a, b)| a == b).count();
        prefix.truncate(common);
    }
    let joined = prefix.join("/");
    if !pkg_dir.is_empty() && joined != pkg_dir && !joined.starts_with(&format!("{pkg_dir}/")) { pkg_dir.to_string() } else { joined }
}

fn join_dir(base: &str, child: &str) -> String {
    if base.is_empty() { child.to_string() } else { format!("{base}/{child}") }
}

fn is_public_export_path(program: &Program, pkg_dir: &str, candidate: &RepoPath) -> bool {
    let Some(pkg) = program.workspace.packages.iter().find(|p| p.dir == pkg_dir) else {
        return false;
    };
    let rel_to_pkg = if pkg_dir.is_empty() {
        candidate.as_str()
    } else {
        candidate.as_str().strip_prefix(pkg_dir).and_then(|s| s.strip_prefix('/')).unwrap_or(candidate.as_str())
    };
    let rel_dot = format!("./{rel_to_pkg}");
    let rel_stem = strip_js_ts_ext(&rel_dot);

    for field in ["main", "module"] {
        if let Some(target) = pkg.manifest.get(field).and_then(Value::as_str)
            && path_matches_export_target(&rel_dot, rel_stem, target)
        {
            return true;
        }
    }
    if let Some(exports) = pkg.manifest.get("exports") {
        let mut targets = Vec::new();
        collect_export_targets(exports, &mut targets);
        if targets.iter().any(|t| path_matches_export_target(&rel_dot, rel_stem, t)) {
            return true;
        }
    }
    false
}

fn collect_export_targets<'a>(value: &'a Value, out: &mut Vec<&'a str>) {
    match value {
        Value::String(s) => out.push(s.as_str()),
        Value::Array(arr) => {
            for item in arr {
                collect_export_targets(item, out);
            }
        }
        Value::Object(map) => {
            for v in map.values() {
                collect_export_targets(v, out);
            }
        }
        _ => {}
    }
}

fn path_matches_export_target(rel_dot: &str, rel_stem: &str, target: &str) -> bool {
    let norm = if target.starts_with("./") { target.to_string() } else { format!("./{target}") };
    if let Some((prefix, suffix)) = norm.split_once('*') {
        let suffix_stem = strip_js_ts_ext(suffix);
        return (rel_dot.starts_with(prefix) && rel_dot.ends_with(suffix))
            || (rel_stem.starts_with(prefix) && rel_stem.ends_with(suffix_stem));
    }
    rel_dot == norm || rel_stem == strip_js_ts_ext(&norm)
}

fn strip_js_ts_ext(path: &str) -> &str {
    for ext in [".tsx", ".mts", ".cts", ".ts", ".jsx", ".mjs", ".cjs", ".js"] {
        if let Some(s) = path.strip_suffix(ext) {
            return s;
        }
    }
    path
}

fn would_violate_layers(program: &Program, callers: &BTreeSet<FileId>, target: &RepoPath) -> bool {
    if program.layers.is_empty() {
        return false;
    }
    let Some(target_layer) = program.layers.iter().position(|l| l.contains(target)) else {
        return false;
    };
    callers.iter().any(|&f| program.layers.iter().position(|l| l.contains(&program.files[f].path)).is_some_and(|own| target_layer < own))
}

fn would_create_tangle(program: &Program, callers: &BTreeSet<FileId>, target: &RepoPath) -> bool {
    let target_dir = workspace::parent(target.as_str());
    let mut new_down: BTreeSet<(&str, &str)> = BTreeSet::new();
    let mut new_up: BTreeSet<(&str, &str)> = BTreeSet::new();
    for &caller in callers {
        let importer_dir = workspace::parent(program.files[caller].path.as_str());
        if let Some(child) = child_of(importer_dir, target_dir) {
            new_down.insert((importer_dir, child));
        } else if let Some(child) = child_of(target_dir, importer_dir) {
            new_up.insert((target_dir, child));
        }
    }
    if new_down.is_empty() && new_up.is_empty() {
        return false;
    }
    if new_down.iter().any(|pair| new_up.contains(pair)) {
        return true;
    }

    let counted = |file: usize| !matches!(program.files[file].kind, FileKind::Test | FileKind::Story | FileKind::Generated);
    for (from, edges) in program.runtime_edges.iter().enumerate() {
        for edge in edges.iter().filter(|e| !e.reexport && counted(from) && counted(e.to)) {
            let importer_dir = workspace::parent(program.files[from].path.as_str());
            let edge_target_dir = workspace::parent(program.files[edge.to].path.as_str());
            if let Some(child) = child_of(importer_dir, edge_target_dir)
                && new_up.contains(&(importer_dir, child))
            {
                return true;
            }
            if let Some(child) = child_of(edge_target_dir, importer_dir)
                && new_down.contains(&(edge_target_dir, child))
            {
                return true;
            }
        }
    }
    false
}

fn child_of<'d>(parent: &str, dir: &'d str) -> Option<&'d str> {
    let rest = if parent.is_empty() { dir } else { dir.strip_prefix(parent)?.strip_prefix('/')? };
    let name = rest.split('/').next().filter(|n| !n.is_empty())?;
    Some(&dir[..dir.len() - rest.len() + name.len()])
}

fn package_dir(program: &Program, file: FileId) -> String {
    program.workspace.package_of(&program.files[file].path).map_or_else(String::new, |p| p.dir.clone())
}

fn runtime_adjacency(program: &Program) -> Vec<Vec<FileId>> {
    let mut adj = vec![Vec::new(); program.files.len()];
    for (file, facts) in program.files.iter().enumerate() {
        for (imp_idx, imp) in facts.imports.iter().enumerate() {
            if imp.type_only || !matches!(imp.kind, ImportKind::Static | ImportKind::ReExport | ImportKind::Require) {
                continue;
            }
            if let Some(Resolution::File(path)) = program.resolutions[file].get(imp_idx)
                && let Some(target) = program.file(path)
            {
                adj[file].push(target);
            }
        }
        adj[file].sort_unstable();
        adj[file].dedup();
    }
    adj
}

fn in_runtime_cycle(adj: &[Vec<FileId>], start: FileId) -> bool {
    let mut stack = adj[start].clone();
    let mut visited = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if visited.insert(cur) {
            stack.extend(adj[cur].iter().copied());
        }
    }
    false
}
