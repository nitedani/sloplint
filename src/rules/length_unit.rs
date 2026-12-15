//! Whole-program default-ON rule (`schema-length-unit-drift`) proving when a string schema's
//! runtime length validators and/or compiled JS templates measure UTF-16 `.length` instead of
//! RFC 8259 / JSON Schema 2020-12 Unicode scalar values (`minLength` / `maxLength`), even when
//! runtime and compiler agree with each other.
//!
//! Strictly separates bug-fixing from equivalence refactoring: emits a P1 finding whenever any
//! runtime or compiled length check contradicts the exported Unicode scalar JSON Schema contract,
//! and exposes verified clean families (`0` failures across all 3 canonical runtime guards and all
//! 3 canonical compiled templates) for `ConsolidateLengthUnit`.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{
    CounterUnit, FileId, FileKind, ImportKind, LengthCheckKind, LengthScanPolicy, Program, RepoPath, Resolution, SchemaLengthUnitProof,
    prove_schema_length_unit,
};
use crate::workspace;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "schema-length-unit-drift",
    summary: "String schema runtime or compiled length check measures UTF-16 code units while exported JSON Schema specifies Unicode scalar values",
    help: "measure Unicode scalar values (e.g. surrogate-pair adjusted `codePointLength` with canonical `U > B` / `B <= U < 2B` / `B <= U <= 2B` fast paths) in both runtime and compiled validators to match JSON Schema `minLength`/`maxLength`",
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

/// One matched runtime length check member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuntimeCheckRef {
    pub file: FileId,
    pub index: usize,
}

/// One matched compiled length template member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompiledTemplateRef {
    pub file: FileId,
    pub index: usize,
}

/// One grounded package-level schema Unicode length family.
#[derive(Clone, Debug)]
pub struct LengthUnitFamily {
    pub package_dir: String,
    pub contract: Option<(FileId, usize)>,
    pub runtime_checks: [Option<RuntimeCheckRef>; 3],
    pub compiled_templates: [Option<CompiledTemplateRef>; 3],
    pub proof: SchemaLengthUnitProof,
    pub leaf_path: Option<RepoPath>,
    /// True only when all 3 runtime checks and all 3 compiled templates already enforce exact
    /// canonical Unicode scalar fast paths and are unrefactored sibling consolidation candidates.
    pub refactor_eligible: bool,
}

/// Detect all grounded schema Unicode length families across `program`.
pub fn detect(program: &Program) -> Vec<LengthUnitFamily> {
    let mut by_pkg: BTreeMap<String, Vec<FileId>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if !facts.parsed || facts.kind != FileKind::Source || facts.length_unit.has_hazard {
            continue;
        }
        let pkg = package_dir(program, file);
        by_pkg.entry(pkg).or_default().push(file);
    }

    let runtime_adj = runtime_adjacency(program);
    let mut families = Vec::new();
    let mut reserved_paths: BTreeSet<RepoPath> = BTreeSet::new();

    for (pkg_dir, pkg_files) in by_pkg {
        let mut counter_units: BTreeMap<String, CounterUnit> = BTreeMap::new();
        let mut contracts: Vec<(FileId, usize)> = Vec::new();
        let mut all_runtime: Vec<RuntimeCheckRef> = Vec::new();
        let mut all_compiled: Vec<CompiledTemplateRef> = Vec::new();

        for &file in &pkg_files {
            let lu = &program.files[file].length_unit;
            for c in &lu.counters {
                counter_units.insert(c.fn_name.clone(), c.unit);
            }
            for (idx, contract) in lu.contracts.iter().enumerate() {
                if !contract.excluded {
                    contracts.push((file, idx));
                }
            }
            for (idx, rt) in lu.runtime_checks.iter().enumerate() {
                if !rt.excluded {
                    all_runtime.push(RuntimeCheckRef { file, index: idx });
                }
            }
            for (idx, ct) in lu.compiled_templates.iter().enumerate() {
                if !ct.excluded {
                    all_compiled.push(CompiledTemplateRef { file, index: idx });
                }
            }
        }

        // Exclude runtime checks whose helper function is a byte or grapheme counter.
        all_runtime.retain(|r| {
            let rt = &program.files[r.file].length_unit.runtime_checks[r.index];
            !matches!(rt.helper_fn.as_deref().and_then(|name| counter_units.get(name)), Some(CounterUnit::Bytes | CounterUnit::Graphemes))
        });

        if all_runtime.is_empty() {
            continue;
        }

        // Group candidate runtime checks by file so each checks module forms one family.
        let mut runtime_by_file: BTreeMap<FileId, Vec<RuntimeCheckRef>> = BTreeMap::new();
        for r in all_runtime {
            runtime_by_file.entry(r.file).or_default().push(r);
        }

        let contract = contracts.first().copied();

        for (checks_file, file_checks) in runtime_by_file {
            let mut rt_slots: [Option<RuntimeCheckRef>; 3] = [None; 3];
            let mut bound_names: [Option<String>; 3] = [None, None, None];

            if let Some((cfile, cidx)) = contract {
                let c = &program.files[cfile].length_unit.contracts[cidx];
                for r in &file_checks {
                    let rt = &program.files[r.file].length_unit.runtime_checks[r.index];
                    let matches_contract = match rt.kind {
                        LengthCheckKind::Maximum => c.max_field.as_deref() == Some(rt.bound_field.as_str()),
                        LengthCheckKind::Minimum => c.min_field.as_deref() == Some(rt.bound_field.as_str()),
                        LengthCheckKind::Exact => true,
                    };
                    if matches_contract && rt_slots[rt.kind.index()].is_none() {
                        rt_slots[rt.kind.index()] = Some(*r);
                        bound_names[rt.kind.index()] = Some(rt.bound_field.clone());
                    }
                }
                // Require at least one check directly bound to the exported JSON Schema minLength/maxLength.
                if rt_slots[LengthCheckKind::Maximum.index()].is_none() && rt_slots[LengthCheckKind::Minimum.index()].is_none() {
                    continue;
                }
            } else {
                // Without an exported JSON Schema contract, only admit a complete 3-guard canonical
                // scalar family for behavior-preserving consolidation (never emitting drift findings).
                for r in &file_checks {
                    let rt = &program.files[r.file].length_unit.runtime_checks[r.index];
                    if rt.policy.is_canonical_for(rt.kind) && rt_slots[rt.kind.index()].is_none() {
                        rt_slots[rt.kind.index()] = Some(*r);
                        bound_names[rt.kind.index()] = Some(rt.bound_field.clone());
                    }
                }
                if !rt_slots.iter().all(Option::is_some) {
                    continue;
                }
            }

            // Match compiled templates in the same package whose bound fields match the runtime checks.
            let mut comp_slots: [Option<CompiledTemplateRef>; 3] = [None; 3];
            for ct_ref in &all_compiled {
                let ct = &program.files[ct_ref.file].length_unit.compiled_templates[ct_ref.index];
                let k = ct.kind.index();
                if comp_slots[k].is_some() {
                    continue;
                }
                if bound_names[k].as_deref() == Some(ct.bound_field.as_str()) {
                    let emitter_ok = ct.policy == LengthScanPolicy::RawUtf16
                        || ct.already_refactored
                        || program.files[ct_ref.file].length_unit.has_scalar_template_emitter;
                    if emitter_ok {
                        comp_slots[k] = Some(*ct_ref);
                    }
                }
            }

            let rt_policies: [Option<LengthScanPolicy>; 3] =
                rt_slots.map(|opt| opt.map(|r| program.files[r.file].length_unit.runtime_checks[r.index].policy));
            let has_any_compiled = comp_slots.iter().any(Option::is_some);
            let comp_policies: Option<[Option<LengthScanPolicy>; 3]> = has_any_compiled
                .then(|| comp_slots.map(|opt| opt.map(|c| program.files[c.file].length_unit.compiled_templates[c.index].policy)));

            let proof = prove_schema_length_unit(&rt_policies, comp_policies.as_ref());

            // Without a JSON Schema contract, never emit findings — skip if any check is non-zero.
            if contract.is_none() && proof.total_failures() > 0 {
                continue;
            }

            let refactor_eligible = is_refactor_eligible(program, &runtime_adj, checks_file, &rt_slots, &comp_slots, &proof);
            let leaf_path = if refactor_eligible {
                let compile_file = comp_slots[0].unwrap().file;
                let chosen = choose_sibling_leaf_path(program, &pkg_dir, checks_file, compile_file, &reserved_paths);
                if let Some(ref lp) = chosen {
                    reserved_paths.insert(lp.clone());
                }
                chosen
            } else {
                None
            };
            let refactor_eligible = refactor_eligible && leaf_path.is_some();

            families.push(LengthUnitFamily {
                package_dir: pkg_dir.clone(),
                contract,
                runtime_checks: rt_slots,
                compiled_templates: comp_slots,
                proof,
                leaf_path,
                refactor_eligible,
            });
        }
    }

    families.sort_by(|a, b| {
        let primary_key = |f: &LengthUnitFamily| {
            let r = f.runtime_checks.iter().flatten().next().unwrap();
            let path = program.files[r.file].path.as_str();
            let start = program.files[r.file].length_unit.runtime_checks[r.index].span.start;
            (path, start)
        };
        primary_key(a).cmp(&primary_key(b))
    });

    families
}

fn is_refactor_eligible(
    program: &Program,
    runtime_adj: &[Vec<FileId>],
    checks_file: FileId,
    rt_slots: &[Option<RuntimeCheckRef>; 3],
    comp_slots: &[Option<CompiledTemplateRef>; 3],
    proof: &SchemaLengthUnitProof,
) -> bool {
    if proof.total_failures() > 0 {
        return false;
    }
    let [Some(r0), Some(r1), Some(r2)] = *rt_slots else { return false };
    let [Some(c0), Some(c1), Some(c2)] = *comp_slots else { return false };
    let compile_file = c0.file;
    if c1.file != compile_file || c2.file != compile_file || checks_file == compile_file {
        return false;
    }
    if workspace::parent(program.files[checks_file].path.as_str()) != workspace::parent(program.files[compile_file].path.as_str()) {
        return false;
    }
    if in_runtime_cycle(runtime_adj, checks_file) || in_runtime_cycle(runtime_adj, compile_file) {
        return false;
    }
    if !program.files[compile_file].length_unit.has_scalar_template_emitter {
        return false;
    }

    let mut distinct_fields = BTreeSet::new();
    for (r, c, kind) in [(r0, c0, LengthCheckKind::Maximum), (r1, c1, LengthCheckKind::Minimum), (r2, c2, LengthCheckKind::Exact)] {
        let rt = &program.files[r.file].length_unit.runtime_checks[r.index];
        let ct = &program.files[c.file].length_unit.compiled_templates[c.index];
        if rt.already_refactored
            || ct.already_refactored
            || !rt.tail_safe_for_refactor
            || !rt.policy.is_canonical_for(kind)
            || !ct.policy.is_canonical_for(kind)
            || rt.bound_field != ct.bound_field
        {
            return false;
        }
        if !distinct_fields.insert(rt.bound_field.as_str()) {
            return false;
        }
    }
    true
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for family in detect(program) {
        let Some((contract_file, contract_idx)) = family.contract else { continue };
        if family.proof.total_failures() == 0 {
            continue;
        }
        let Some(witness) = family.proof.shortest_witness.as_ref() else { continue };

        // Pick primary failing span: first failing runtime check, else first failing compiled template.
        let mut failing_locations: Vec<(FileId, crate::finding::Span, String)> = Vec::new();
        for kind in LengthCheckKind::ALL {
            let k = kind.index();
            if family.proof.runtime_failures[k] > 0
                && let Some(r) = family.runtime_checks[k]
            {
                let rt = &program.files[r.file].length_unit.runtime_checks[r.index];
                failing_locations.push((
                    r.file,
                    rt.span,
                    format!(
                        "runtime `{}` ({}) validator fails {}/4004 Unicode length decisions",
                        rt.bound_field,
                        kind.label(),
                        family.proof.runtime_failures[k]
                    ),
                ));
            }
            if family.proof.compiled_failures[k] > 0
                && let Some(c) = family.compiled_templates[k]
            {
                let ct = &program.files[c.file].length_unit.compiled_templates[c.index];
                failing_locations.push((
                    c.file,
                    ct.span,
                    format!(
                        "compiled `{}` ({}) template fails {}/4004 Unicode length decisions",
                        ct.bound_field,
                        kind.label(),
                        family.proof.compiled_failures[k]
                    ),
                ));
            }
        }

        let Some((primary_file, primary_span, _)) = failing_locations.first().cloned() else {
            continue;
        };

        let rt = family.proof.runtime_failures;
        let cp = family.proof.compiled_failures;
        let route_summary = if family.proof.has_compiled {
            format!("runtime max/min/exact: {}/{}/{}; compiled max/min/exact: {}/{}/{}", rt[0], rt[1], rt[2], cp[0], cp[1], cp[2])
        } else {
            format!("runtime max/min/exact: {}/{}/{}", rt[0], rt[1], rt[2])
        };

        let message = format!(
            "string length validation contradicts exported JSON Schema Unicode scalar length contract ({}/{} decisions wrong; {route_summary}; shortest witness: {})",
            family.proof.total_failures(),
            family.proof.total_decisions,
            witness.describe(),
        );

        let primary_path = &program.files[primary_file].path;
        let subject = format!("schema-length-unit-drift:{}:{}", witness.kind.label(), witness.bound);
        let mut finding = Finding::new(&RULE, primary_path, primary_span, MODULE_ANCHOR, &subject, message);
        finding.measure = family.proof.total_failures() as u32;

        for (file, span, note) in failing_locations.into_iter().skip(1) {
            finding.witness.push(Witness { path: program.files[file].path.clone(), span, note });
        }

        let contract = &program.files[contract_file].length_unit.contracts[contract_idx];
        finding.witness.push(Witness {
            path: program.files[contract_file].path.clone(),
            span: contract.span,
            note: "JSON Schema string processor exports RFC 8259 / JSON Schema 2020-12 `minLength`/`maxLength` (Unicode scalar values)"
                .to_string(),
        });

        out.push(finding);
    }
}

fn choose_sibling_leaf_path(
    program: &Program,
    pkg_dir: &str,
    checks_file: FileId,
    compile_file: FileId,
    reserved_paths: &BTreeSet<RepoPath>,
) -> Option<RepoPath> {
    let dir = workspace::parent(program.files[checks_file].path.as_str());
    let ext = choose_extension(program, &[checks_file, compile_file]);
    for suffix in 0..=16usize {
        let stem = if suffix == 0 { "length-check".to_string() } else { format!("length-check-{suffix}") };
        let rel = if dir.is_empty() { format!("{stem}.{ext}") } else { format!("{dir}/{stem}.{ext}") };
        let candidate = RepoPath::new(rel);
        if program.file(&candidate).is_some() || program.snapshot.text(&candidate).is_some() || reserved_paths.contains(&candidate) {
            continue;
        }
        if is_public_export_path(program, pkg_dir, &candidate) {
            continue;
        }
        if would_violate_layers(program, &[checks_file, compile_file], &candidate) {
            continue;
        }
        return Some(candidate);
    }
    None
}

fn choose_extension(program: &Program, files: &[FileId]) -> &'static str {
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

pub(crate) fn is_public_export_path(program: &Program, pkg_dir: &str, candidate: &RepoPath) -> bool {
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

fn would_violate_layers(program: &Program, callers: &[FileId], target: &RepoPath) -> bool {
    if program.layers.is_empty() {
        return false;
    }
    let Some(target_layer) = program.layers.iter().position(|l| l.contains(target)) else {
        return false;
    };
    callers.iter().any(|&f| program.layers.iter().position(|l| l.contains(&program.files[f].path)).is_some_and(|own| target_layer < own))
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
