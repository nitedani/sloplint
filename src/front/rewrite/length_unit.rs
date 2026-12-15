//! Multi-file behavior-preserving AST synthesizer and independent symbolic + `2,376`-trace
//! equivalence oracle for `schema-length-unit-drift`.
//!
//! Strictly refuses consolidation whenever any runtime check or compiled template contradicts the
//! Unicode scalar contract (`total_failures > 0`) or deviates from the canonical fast-path windows.
//! When all 3 runtime checks and all 3 compiled templates already enforce exact canonical Unicode
//! scalar bounds, extracts one private import-free sibling leaf (`length-check.ts`) exporting
//! `makeLengthCheck` and `countSource`, rewrites both consumers without changing bound-read timing,
//! error tails, or generated JS templates, and proves exact equivalence over all `2,376` traces
//! (`36` realizable `(U, P)` pairs × `11` limits × `3` guards × `2` routes).

use super::{RewriteCandidate, TextReplacement, apply_edits, contains_ident, header_insert_offset, newline, with_semantic};
use crate::front::generated_encoder::unwrap_ts;
use crate::front::length_unit::{
    contains_word, detect_length_hazard, extract_compiled_templates, extract_runtime_checks, parse_count_source_call,
};
use crate::front::local::LineIndex;
use crate::model::{
    FileId, GuardWindowTest, LENGTH_UNIT_TOTAL_TRACES, LengthTraceCounterexample, Program, RepoPath, UpperOp, compare_length_guard_traces,
};
use crate::plan::patch::Patch;
use crate::rules::length_unit::{LengthUnitFamily, detect, is_public_export_path};
use crate::workspace;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, BinaryOperator, CallExpression, Declaration, Expression, ImportDeclarationSpecifier, ImportOrExportKind,
    LogicalOperator, ModuleExportName, Statement, TSType, UnaryOperator,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Output of `synthesize_length_unit_plan`: consumer edits and the private import-free leaf module.
#[derive(Clone, Debug)]
pub struct LengthUnitPlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
}

/// Verified summary returned by the independent symbolic + `2,376`-trace equivalence oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLengthUnitEquivalence {
    pub guards: usize,
    pub total_traces: usize,
}

/// Detailed rejection reason returned by the independent symbolic + `2,376`-trace oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LengthUnitProofError {
    ParseFailed(String),
    NotSibling {
        leaf: String,
        caller: String,
    },
    PublicExportLeak {
        leaf: String,
    },
    LeafHazard {
        file: String,
    },
    LeafHasImports {
        file: String,
    },
    LeafHasExtraStatements {
        file: String,
    },
    OutsideHelperGrammar {
        file: String,
        reason: String,
    },
    CallerHazard {
        file: String,
    },
    MissingCallerImport {
        file: String,
        leaf: String,
    },
    UnnormalizedSpecifier {
        file: String,
        specifier: String,
    },
    NonFreshBinding {
        file: String,
        name: String,
    },
    OriginalBytesNotRecovered {
        file: String,
    },
    RuntimeCallMismatch {
        file: String,
        reason: String,
    },
    CompilerCallMismatch {
        file: String,
        reason: String,
    },
    GuardSetMismatch {
        reason: String,
    },
    TraceMismatch {
        changed_runtime_guards: usize,
        changed_templates: usize,
        result_diffs: usize,
        scan_only_diffs: usize,
        differing_traces: usize,
        total_traces: usize,
        shortest_counterexample: Option<LengthTraceCounterexample>,
    },
}

struct FileStyle {
    nl: &'static str,
    semi: &'static str,
    quote: char,
    indent: &'static str,
    ext_sample: String,
}

impl FileStyle {
    fn detect(text: &str, program: &Program, file: FileId, sibling: FileId) -> Self {
        let nl = newline(text);
        let semi = if text.lines().any(|l| {
            let t = l.trim();
            (t.starts_with("import ") || t.starts_with("export ") || t.starts_with("const ") || t.starts_with("return "))
                && t.ends_with(';')
        }) {
            ";"
        } else {
            ""
        };
        let quote = if text.contains("from '") && !text.contains("from \"") { '\'' } else { '"' };
        let indent = if text.lines().any(|l| l.starts_with('\t')) { "\t" } else { "  " };
        let ext_sample = program.files[file]
            .imports
            .iter()
            .find(|imp| imp.specifier.starts_with('.'))
            .or_else(|| program.files[sibling].imports.iter().find(|imp| imp.specifier.starts_with('.')))
            .map(|imp| imp.specifier.clone())
            .unwrap_or_default();
        Self { nl, semi, quote, indent, ext_sample }
    }
}

/// Synthesize one atomic, behavior-preserving, dual-oracle-verified 3-file refactor for a clean
/// repaired Unicode length family (`0` drift failures, all 3 canonical runtime + 3 compiled guards).
pub fn synthesize_length_unit_plan(program: &Program, family: &LengthUnitFamily) -> Option<LengthUnitPlan> {
    synthesize_length_unit_plan_checked(program, family).ok()
}

pub fn synthesize_length_unit_plan_checked(program: &Program, family: &LengthUnitFamily) -> Result<LengthUnitPlan, String> {
    if family.proof.total_failures() > 0 || !family.refactor_eligible {
        return Err("family not refactor-eligible".to_string());
    }
    let leaf_path = family.leaf_path.as_ref().ok_or("no leaf_path")?;
    let [Some(r_max), Some(r_min), Some(r_eq)] = family.runtime_checks else {
        return Err("missing runtime checks".to_string());
    };
    let [Some(c_max), Some(c_min), Some(c_eq)] = family.compiled_templates else {
        return Err("missing compiled templates".to_string());
    };

    let checks_file = r_max.file;
    let compile_file = c_max.file;
    if r_min.file != checks_file || r_eq.file != checks_file || c_min.file != compile_file || c_eq.file != compile_file {
        return Err("checks or templates span multiple files".to_string());
    }

    let checks_path = &program.files[checks_file].path;
    let compile_path = &program.files[compile_file].path;
    let checks_text = program.snapshot.text(checks_path).ok_or("no checks text")?;
    let compile_text = program.snapshot.text(compile_path).ok_or("no compile text")?;

    let rt_max = &program.files[checks_file].length_unit.runtime_checks[r_max.index];
    let rt_min = &program.files[checks_file].length_unit.runtime_checks[r_min.index];
    let rt_eq = &program.files[checks_file].length_unit.runtime_checks[r_eq.index];

    let checks_style = FileStyle::detect(checks_text, program, checks_file, compile_file);
    let compile_style = FileStyle::detect(compile_text, program, compile_file, checks_file);

    let leaf_text = render_leaf_helper(&rt_max.bound_field, &rt_min.bound_field, &rt_eq.bound_field, &checks_style);
    with_semantic(leaf_path, &leaf_text, |_, _| ()).ok_or("leaf parse failed")?;

    // Build edits for runtime checks file (`checks.ts`).
    let checks_spec = relative_specifier(checks_path, leaf_path, &checks_style.ext_sample);
    if checks_spec.contains("/./") || checks_spec.contains("//") {
        return Err("unnormalized checks import specifier".to_string());
    }
    let make_local = choose_fresh_binding(checks_text, "makeLengthCheck").ok_or("no fresh makeLengthCheck binding")?;
    let make_clause =
        if make_local == "makeLengthCheck" { "makeLengthCheck".to_string() } else { format!("makeLengthCheck as {make_local}") };
    let checks_import =
        format!("import {{ {make_clause} }} from {q}{checks_spec}{q}{semi}", q = checks_style.quote, semi = checks_style.semi);
    let (checks_ins_at, checks_ins_text) =
        compute_import_insert(checks_path, checks_text, &checks_import, checks_style.nl).ok_or("checks import insert failed")?;

    let mut checks_raw_edits: Vec<(u32, u32, String)> = vec![(checks_ins_at, checks_ins_at, checks_ins_text)];
    for rt in [rt_max, rt_min, rt_eq] {
        let tail_start = rt.tail_start_byte.ok_or("missing tail_start_byte")?;
        let recv = rt.helper_receiver.as_deref().ok_or("missing helper_receiver")?;
        let hfn = rt.helper_fn.as_deref().ok_or("missing helper_fn")?;
        let tail = checks_text.get(tail_start as usize..rt.expr_bytes.1 as usize).ok_or("invalid runtime tail span")?;
        let repl = format!(
            "{make_local}({}, {q}{}{q}, (text) => {recv}.{hfn}(text), ({}, {}, {}) => {{{tail})",
            rt.def_ident,
            rt.bound_field,
            rt.payload_param,
            rt.input_var,
            rt.len_var,
            q = checks_style.quote,
        );
        checks_raw_edits.push((rt.expr_bytes.0, rt.expr_bytes.1, repl));
    }
    let checks_coalesced = coalesce_edits(checks_raw_edits).ok_or("checks coalesce failed")?;
    let checks_borrowed: Vec<(u32, u32, &str)> = checks_coalesced.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    let checks_after = apply_edits(checks_text, &checks_borrowed).ok_or("checks apply_edits failed")?;
    if checks_after.as_str() == checks_text.as_ref() {
        return Err("checks unchanged".to_string());
    }
    with_semantic(checks_path, &checks_after, |_, _| ()).ok_or("checks after parse failed")?;

    // Build edits for compiled templates file (`compile.ts`).
    let compile_spec = relative_specifier(compile_path, leaf_path, &compile_style.ext_sample);
    if compile_spec.contains("/./") || compile_spec.contains("//") {
        return Err("unnormalized compile import specifier".to_string());
    }
    let count_local = choose_fresh_binding(compile_text, "countSource").ok_or("no fresh countSource binding")?;
    let count_clause = if count_local == "countSource" { "countSource".to_string() } else { format!("countSource as {count_local}") };
    let compile_import =
        format!("import {{ {count_clause} }} from {q}{compile_spec}{q}{semi}", q = compile_style.quote, semi = compile_style.semi);
    let (compile_ins_at, compile_ins_text) =
        compute_import_insert(compile_path, compile_text, &compile_import, compile_style.nl).ok_or("compile import insert failed")?;

    let ct_max = &program.files[compile_file].length_unit.compiled_templates[c_max.index];
    let ct_min = &program.files[compile_file].length_unit.compiled_templates[c_min.index];
    let ct_eq = &program.files[compile_file].length_unit.compiled_templates[c_eq.index];

    let mut compile_raw_edits: Vec<(u32, u32, String)> = vec![(compile_ins_at, compile_ins_at, compile_ins_text)];
    for ct in [ct_max, ct_min, ct_eq] {
        let tail = if ct.has_twice_arg { format!(", {}.{} * 2", ct.def_ident, ct.bound_field) } else { String::new() };
        let repl = format!(
            "{count_local}(`${{{}}}.length`, {}, {q}{}{q}{tail})",
            ct.accessor_var,
            ct.bound_var,
            ct.bound_field,
            q = compile_style.quote,
        );
        compile_raw_edits.push((ct.tpl_bytes.0, ct.tpl_bytes.1, repl));
    }
    let compile_coalesced = coalesce_edits(compile_raw_edits).ok_or("compile coalesce failed")?;
    let compile_borrowed: Vec<(u32, u32, &str)> = compile_coalesced.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    let compile_after = apply_edits(compile_text, &compile_borrowed).ok_or("compile apply_edits failed")?;
    if compile_after.as_str() == compile_text.as_ref() {
        return Err("compile unchanged".to_string());
    }
    with_semantic(compile_path, &compile_after, |_, _| ()).ok_or("compile after parse failed")?;

    // Independent symbolic + 2,376-trace equivalence proof directly on materialized bytes.
    verify_length_unit_equivalence(
        program,
        &family.package_dir,
        leaf_path,
        &leaf_text,
        checks_file,
        &checks_after,
        compile_file,
        &compile_after,
    )
    .map_err(|e| format!("oracle rejected: {e:?}"))?;

    let mut final_edits = Vec::with_capacity(checks_coalesced.len() + compile_coalesced.len());
    for (start, end, text) in checks_coalesced {
        final_edits.push(TextReplacement { file: checks_file, start, end, text });
    }
    for (start, end, text) in compile_coalesced {
        final_edits.push(TextReplacement { file: compile_file, start, end, text });
    }

    let step = format!("consolidate Unicode scalar length guards into private sibling `{}` (3 files)", leaf_path.as_str());
    let candidate =
        RewriteCandidate { strategy: "consolidate-length-unit", step, edits: final_edits, text: Some(leaf_text.clone()), cascading: false };
    Ok(LengthUnitPlan { candidate, created_file: (leaf_path.clone(), leaf_text) })
}

fn render_leaf_helper(max_key: &str, min_key: &str, exact_key: &str, style: &FileStyle) -> String {
    let nl = style.nl;
    let semi = style.semi;
    let q = style.quote;
    let i1 = style.indent;
    let i2 = format!("{i1}{i1}");

    format!(
        "type Bound = {q}{min_key}{q} | {q}{max_key}{q} | {q}{exact_key}{q}{semi}{nl}\
{nl}\
function edge(key: Bound) {{{nl}\
{i1}return key === {q}{max_key}{q} ? {q}>{q} : key === {q}{min_key}{q} ? {q}<{q} : {q}<={q}{semi}{nl}\
}}{nl}\
{nl}\
function needsCount<K extends Bound>(units: number, def: Record<K, number>, key: K): boolean {{{nl}\
{i1}const op = edge(key){semi}{nl}\
{i1}if (op === {q}>{q}) return units > def[key]{semi}{nl}\
{i1}return units >= def[key] && (op === {q}<{q} ? units < def[key] * 2 : units <= def[key] * 2){semi}{nl}\
}}{nl}\
{nl}\
export function countSource(units: string, bound: string, key: Bound, twice?: number): string {{{nl}\
{i1}const op = edge(key){semi}{nl}\
{i1}return op === {q}>{q} ? `${{units}} > ${{bound}}` : `${{units}} >= ${{bound}} && ${{units}} ${{op}} ${{twice}}`{semi}{nl}\
}}{nl}\
{nl}\
export function makeLengthCheck<K extends Bound, P extends {{ value: {{ length: number }} }}>({nl}\
{i1}def: Record<K, number>,{nl}\
{i1}key: K,{nl}\
{i1}count: (text: string) => number,{nl}\
{i1}finish: (payload: P, input: P[{q}value{q}], length: number) => void,{nl}\
): (payload: P) => void {{{nl}\
{i1}return (payload) => {{{nl}\
{i2}const input = payload.value{semi}{nl}\
{i2}const units = input.length{semi}{nl}\
{i2}const length = typeof input === {q}string{q} && needsCount(units, def, key) ? count(input) : units{semi}{nl}\
{i2}finish(payload, input, length){semi}{nl}\
{i1}}}{semi}{nl}\
}}{nl}"
    )
}

/// Re-verify every `consolidate-length-unit` refactor touched by a candidate or composed `Patch`.
/// Fails closed if the helper leaves the closed grammar, changes any runtime guard or emitted
/// template string, or disagrees on any of the `2,376` symbolic traces.
pub fn verify_composed_patch(program: &Program, patch: &Patch) -> bool {
    let mut created_files: BTreeMap<RepoPath, Arc<str>> = BTreeMap::new();
    let mut modified_files: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    for change in &patch.files {
        let Some(after) = &change.after else { continue };
        match program.file(&change.path) {
            Some(fid) => {
                modified_files.insert(fid, Arc::clone(after));
            }
            None => {
                created_files.insert(change.path.clone(), Arc::clone(after));
            }
        }
    }

    for family in detect(program) {
        let Some(leaf_path) = family.leaf_path.as_ref() else { continue };
        let leaf_created = created_files.get(leaf_path);
        let Some(r0) = family.runtime_checks[0] else { continue };
        let Some(c0) = family.compiled_templates[0] else { continue };
        let checks_file = r0.file;
        let compile_file = c0.file;

        let checks_after = modified_files.get(&checks_file).filter(|t| file_imports_target(&program.files[checks_file].path, t, leaf_path));
        let compile_after =
            modified_files.get(&compile_file).filter(|t| file_imports_target(&program.files[compile_file].path, t, leaf_path));

        if leaf_created.is_none() && checks_after.is_none() && compile_after.is_none() {
            continue;
        }
        if family.proof.total_failures() > 0 || !family.refactor_eligible {
            return false;
        }
        let (Some(leaf_text), Some(ca), Some(cpa)) = (leaf_created, checks_after, compile_after) else {
            return false;
        };

        if verify_length_unit_equivalence(program, &family.package_dir, leaf_path, leaf_text, checks_file, ca, compile_file, cpa).is_err() {
            return false;
        }
    }
    true
}

/// Completely independent symbolic + `2,376`-trace equivalence oracle operating directly on
/// materialized before/after bytes (reading neither edit records nor Judge results).
#[allow(clippy::too_many_arguments)]
pub fn verify_length_unit_equivalence(
    program: &Program,
    pkg_dir: &str,
    leaf_path: &RepoPath,
    leaf_text: &str,
    checks_file: FileId,
    checks_after: &str,
    compile_file: FileId,
    compile_after: &str,
) -> Result<VerifiedLengthUnitEquivalence, LengthUnitProofError> {
    let checks_path = &program.files[checks_file].path;
    let compile_path = &program.files[compile_file].path;
    if checks_file == compile_file || workspace::parent(checks_path.as_str()) != workspace::parent(leaf_path.as_str()) {
        return Err(LengthUnitProofError::NotSibling { leaf: leaf_path.as_str().to_string(), caller: checks_path.as_str().to_string() });
    }
    if workspace::parent(compile_path.as_str()) != workspace::parent(leaf_path.as_str()) {
        return Err(LengthUnitProofError::NotSibling { leaf: leaf_path.as_str().to_string(), caller: compile_path.as_str().to_string() });
    }
    if is_public_export_path(program, pkg_dir, leaf_path) {
        return Err(LengthUnitProofError::PublicExportLeak { leaf: leaf_path.as_str().to_string() });
    }

    let checks_before =
        program.snapshot.text(checks_path).ok_or_else(|| LengthUnitProofError::ParseFailed(checks_path.as_str().to_string()))?;
    let compile_before =
        program.snapshot.text(compile_path).ok_or_else(|| LengthUnitProofError::ParseFailed(compile_path.as_str().to_string()))?;

    let (run_tests, src_tests) = parse_and_verify_leaf(leaf_path, leaf_text)?;
    let prior = verify_runtime_caller(checks_path, checks_before, checks_after, leaf_path)?;
    let (rendered, changed_templates) = verify_compiler_caller(compile_path, compile_before, compile_after, leaf_path, &src_tests)?;

    if prior.len() != 3 || prior != rendered {
        return Err(LengthUnitProofError::GuardSetMismatch {
            reason: format!("runtime guards ({prior:?}) do not match compiler guards ({rendered:?})"),
        });
    }

    let summary = compare_length_guard_traces(&prior, &run_tests, &src_tests);
    debug_assert_eq!(summary.total_traces, LENGTH_UNIT_TOTAL_TRACES);
    if summary.differing_traces > 0 || summary.changed_runtime_guards > 0 || changed_templates > 0 {
        return Err(LengthUnitProofError::TraceMismatch {
            changed_runtime_guards: summary.changed_runtime_guards,
            changed_templates,
            result_diffs: summary.result_diffs,
            scan_only_diffs: summary.scan_only_diffs,
            differing_traces: summary.differing_traces,
            total_traces: summary.total_traces,
            shortest_counterexample: summary.shortest_counterexample,
        });
    }

    Ok(VerifiedLengthUnitEquivalence { guards: prior.len(), total_traces: summary.total_traces })
}

type GuardWindowMap = BTreeMap<String, GuardWindowTest>;

struct CountSourceCallInfo {
    span: (u32, u32),
    accessor: String,
    bound_var: String,
    key_lit: String,
    twice_info: Option<(String, String)>,
}

/// Independently parse `length-check.ts` against its closed grammar and extract symbolic runtime
/// (`needsCount`) and compiler (`countSource`) guard windows for each bound key.
fn parse_and_verify_leaf(leaf_path: &RepoPath, leaf_text: &str) -> Result<(GuardWindowMap, GuardWindowMap), LengthUnitProofError> {
    let res = with_semantic(leaf_path, leaf_text, |ast, semantic| {
        if detect_length_hazard(semantic) {
            return Err(LengthUnitProofError::LeafHazard { file: leaf_path.as_str().to_string() });
        }
        if semantic.nodes().iter().any(|n| matches!(n.kind(), AstKind::ImportExpression(_))) {
            return Err(LengthUnitProofError::LeafHasImports { file: leaf_path.as_str().to_string() });
        }

        let err =
            |reason: &str| LengthUnitProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), reason: reason.to_string() };

        for stmt in &ast.body {
            if matches!(stmt, Statement::ImportDeclaration(_) | Statement::ExportFromDeclaration(_) | Statement::ExportAllDeclaration(_)) {
                return Err(LengthUnitProofError::LeafHasImports { file: leaf_path.as_str().to_string() });
            }
        }
        if ast.body.len() != 5 {
            return Err(LengthUnitProofError::LeafHasExtraStatements { file: leaf_path.as_str().to_string() });
        }

        // 0: `type Bound = "<k1>" | "<k2>" | "<k3>";`
        let bound_keys = parse_bound_type_decl(&ast.body[0]).ok_or_else(|| err("expected 3-key string literal `type Bound`"))?;

        // 1: `function edge(key: Bound) { return key === "<kA>" ? "<opA>" : key === "<kB>" ? "<opB>" : "<opC>"; }`
        let edge_map = parse_edge_fn(&ast.body[1], &bound_keys).ok_or_else(|| err("`edge` violates closed selector grammar"))?;

        // 2: `function needsCount<K extends Bound>(units, def, key): boolean` -> `(factor_lt_half, factor_le_half)`
        let (factor_lt_half, factor_le_half) =
            parse_needs_count_fn(&ast.body[2]).ok_or_else(|| err("`needsCount` violates closed window grammar"))?;

        // 3: `export function countSource(units, bound, key, twice?): string` -> `open_lower`
        let open_lower = parse_count_source_fn(&ast.body[3]).ok_or_else(|| err("`countSource` violates closed template grammar"))?;

        // 4: `export function makeLengthCheck<K extends Bound, P extends ...>(def, key, count, finish)`
        verify_make_length_check_fn(&ast.body[4]).map_err(err)?;

        let mut run_tests = BTreeMap::new();
        let mut src_tests = BTreeMap::new();
        for key in &bound_keys {
            let op = *edge_map.get(key).ok_or_else(|| err("missing key in edge selector"))?;
            let run_t = match op {
                UpperOp::Gt => GuardWindowTest::canonical(UpperOp::Gt),
                UpperOp::Lt => GuardWindowTest { upper_op: UpperOp::Lt, factor_half: factor_lt_half, open_lower: false },
                UpperOp::Le => GuardWindowTest { upper_op: UpperOp::Le, factor_half: factor_le_half, open_lower: false },
            };
            let src_t = match op {
                UpperOp::Gt => GuardWindowTest::canonical(UpperOp::Gt),
                UpperOp::Lt => GuardWindowTest { upper_op: UpperOp::Lt, factor_half: 4, open_lower },
                UpperOp::Le => GuardWindowTest { upper_op: UpperOp::Le, factor_half: 4, open_lower },
            };
            run_tests.insert(key.clone(), run_t);
            src_tests.insert(key.clone(), src_t);
        }
        if run_tests.len() != 3 {
            return Err(err("expected 3 distinct bound keys"));
        }
        Ok((run_tests, src_tests))
    });
    res.ok_or_else(|| LengthUnitProofError::ParseFailed(leaf_path.as_str().to_string()))?
}

fn parse_bound_type_decl(stmt: &Statement<'_>) -> Option<Vec<String>> {
    let Statement::TSTypeAliasDeclaration(alias) = stmt else { return None };
    if alias.id.name.as_str() != "Bound" {
        return None;
    }
    let TSType::TSUnionType(union) = &alias.type_annotation else { return None };
    if union.types.len() != 3 {
        return None;
    }
    let mut keys = Vec::with_capacity(3);
    let mut seen = BTreeSet::new();
    for ty in &union.types {
        let TSType::TSLiteralType(lit) = ty else { return None };
        let oxc_ast::ast::TSLiteral::StringLiteral(s) = &lit.literal else { return None };
        let k = s.value.as_str()?.to_string();
        if !seen.insert(k.clone()) {
            return None;
        }
        keys.push(k);
    }
    Some(keys)
}

fn parse_edge_fn(stmt: &Statement<'_>, bound_keys: &[String]) -> Option<BTreeMap<String, UpperOp>> {
    let Statement::FunctionDeclaration(f) = stmt else { return None };
    if f.id.as_ref()?.name.as_str() != "edge" || f.params.items.len() != 1 {
        return None;
    }
    let key_param = f.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let body = f.body.as_ref()?;
    if body.statements.len() != 1 {
        return None;
    }
    let Statement::ReturnStatement(ret) = &body.statements[0] else { return None };
    let Expression::ConditionalExpression(c1) = unwrap_ts(ret.argument.as_ref()?) else { return None };
    let k1 = match_ident_strict_eq_str(&c1.test, key_param)?;
    let op1 = UpperOp::from_str_op(str_lit(&c1.consequent)?)?;

    let Expression::ConditionalExpression(c2) = unwrap_ts(&c1.alternate) else { return None };
    let k2 = match_ident_strict_eq_str(&c2.test, key_param)?;
    let op2 = UpperOp::from_str_op(str_lit(&c2.consequent)?)?;
    let op3 = UpperOp::from_str_op(str_lit(&c2.alternate)?)?;

    let mut map = BTreeMap::new();
    for k in bound_keys {
        let op = if k == k1 {
            op1
        } else if k == k2 {
            op2
        } else {
            op3
        };
        map.insert(k.clone(), op);
    }
    let ops: BTreeSet<UpperOp> = map.values().copied().collect();
    (ops.len() == 3).then_some(map)
}

fn parse_needs_count_fn(stmt: &Statement<'_>) -> Option<(u32, u32)> {
    let Statement::FunctionDeclaration(f) = stmt else { return None };
    if f.id.as_ref()?.name.as_str() != "needsCount" || f.params.items.len() != 3 {
        return None;
    }
    let units_p = f.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let def_p = f.params.items[1].pattern.get_binding_identifier()?.name.as_str();
    let key_p = f.params.items[2].pattern.get_binding_identifier()?.name.as_str();
    let body = f.body.as_ref()?;
    if body.statements.len() != 3 {
        return None;
    }

    // 0: `const op = edge(key);`
    let Statement::VariableDeclaration(vd) = &body.statements[0] else { return None };
    let op_var = vd.declarations.first()?.id.get_binding_identifier()?.name.as_str();
    let Expression::CallExpression(edge_call) = unwrap_ts(vd.declarations.first()?.init.as_ref()?) else { return None };
    if ident(&edge_call.callee) != Some("edge")
        || edge_call.arguments.len() != 1
        || edge_call.arguments[0].as_expression().and_then(ident) != Some(key_p)
    {
        return None;
    }

    // 1: `if (op === ">") return units > def[key];`
    let Statement::IfStatement(ifs) = &body.statements[1] else { return None };
    if match_ident_strict_eq_str(&ifs.test, op_var) != Some(">") || ifs.alternate.is_some() {
        return None;
    }
    let ret1_expr = match &ifs.consequent {
        Statement::ReturnStatement(r) => r.argument.as_ref()?,
        Statement::BlockStatement(b) if b.body.len() == 1 => match &b.body[0] {
            Statement::ReturnStatement(r) => r.argument.as_ref()?,
            _ => return None,
        },
        _ => return None,
    };
    let Expression::BinaryExpression(gt_bin) = unwrap_ts(ret1_expr) else { return None };
    if gt_bin.operator != BinaryOperator::GreaterThan
        || ident(&gt_bin.left) != Some(units_p)
        || !is_computed_idx(&gt_bin.right, def_p, key_p)
    {
        return None;
    }

    // 2: `return units >= def[key] && (op === "<" ? units < def[key] * <F1> : units <= def[key] * <F2>);`
    let Statement::ReturnStatement(ret2) = &body.statements[2] else { return None };
    let Expression::LogicalExpression(and_expr) = unwrap_ts(ret2.argument.as_ref()?) else { return None };
    if and_expr.operator != LogicalOperator::And {
        return None;
    }
    let Expression::BinaryExpression(ge_bin) = unwrap_ts(&and_expr.left) else { return None };
    if ge_bin.operator != BinaryOperator::GreaterEqualThan
        || ident(&ge_bin.left) != Some(units_p)
        || !is_computed_idx(&ge_bin.right, def_p, key_p)
    {
        return None;
    }
    let Expression::ConditionalExpression(cond) = unwrap_ts(&and_expr.right) else { return None };
    if match_ident_strict_eq_str(&cond.test, op_var) != Some("<") {
        return None;
    }
    let f_lt = parse_units_cmp_def_mul(&cond.consequent, units_p, BinaryOperator::LessThan, def_p, key_p)?;
    let f_le = parse_units_cmp_def_mul(&cond.alternate, units_p, BinaryOperator::LessEqualThan, def_p, key_p)?;
    let lt_half = (f_lt * 2.0).round() as u32;
    let le_half = (f_le * 2.0).round() as u32;
    if (f_lt * 2.0 - lt_half as f64).abs() > 1e-9 || (f_le * 2.0 - le_half as f64).abs() > 1e-9 || lt_half == 0 || le_half == 0 {
        return None;
    }
    Some((lt_half, le_half))
}

fn parse_units_cmp_def_mul(expr: &Expression<'_>, units_p: &str, op: BinaryOperator, def_p: &str, key_p: &str) -> Option<f64> {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return None };
    if bin.operator != op || ident(&bin.left) != Some(units_p) {
        return None;
    }
    let Expression::BinaryExpression(mul) = unwrap_ts(&bin.right) else { return None };
    if mul.operator != BinaryOperator::Multiplication {
        return None;
    }
    if is_computed_idx(&mul.left, def_p, key_p) {
        num_lit(&mul.right)
    } else if is_computed_idx(&mul.right, def_p, key_p) {
        num_lit(&mul.left)
    } else {
        None
    }
}

fn parse_count_source_fn(stmt: &Statement<'_>) -> Option<bool> {
    let Statement::ExportDeclaration(exp) = stmt else { return None };
    let Declaration::FunctionDeclaration(f) = &exp.declaration else { return None };
    if f.id.as_ref()?.name.as_str() != "countSource" || f.params.items.len() != 4 {
        return None;
    }
    let units_p = f.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let bound_p = f.params.items[1].pattern.get_binding_identifier()?.name.as_str();
    let key_p = f.params.items[2].pattern.get_binding_identifier()?.name.as_str();
    let twice_p = f.params.items[3].pattern.get_binding_identifier()?.name.as_str();
    let body = f.body.as_ref()?;
    if body.statements.len() != 2 {
        return None;
    }

    // 0: `const op = edge(key);`
    let Statement::VariableDeclaration(vd) = &body.statements[0] else { return None };
    let op_var = vd.declarations.first()?.id.get_binding_identifier()?.name.as_str();
    let Expression::CallExpression(edge_call) = unwrap_ts(vd.declarations.first()?.init.as_ref()?) else { return None };
    if ident(&edge_call.callee) != Some("edge")
        || edge_call.arguments.len() != 1
        || edge_call.arguments[0].as_expression().and_then(ident) != Some(key_p)
    {
        return None;
    }

    // 1: `return op === ">" ? `${units} > ${bound}` : `${units} (>=|>) ${bound} && ${units} ${op} ${twice}`;`
    let Statement::ReturnStatement(ret) = &body.statements[1] else { return None };
    let Expression::ConditionalExpression(cond) = unwrap_ts(ret.argument.as_ref()?) else { return None };
    if match_ident_strict_eq_str(&cond.test, op_var) != Some(">") {
        return None;
    }
    // Consequent: `${units} > ${bound}`
    let Expression::TemplateLiteral(t1) = unwrap_ts(&cond.consequent) else { return None };
    if t1.expressions.len() != 2
        || t1.quasis.len() != 3
        || !t1.quasis[0].value.raw.is_empty()
        || t1.quasis[1].value.raw.as_str() != " > "
        || !t1.quasis[2].value.raw.is_empty()
        || ident(&t1.expressions[0]) != Some(units_p)
        || ident(&t1.expressions[1]) != Some(bound_p)
    {
        return None;
    }

    // Alternate: `${units} >= ${bound} && ${units} ${op} ${twice}` (or `>` for mutated strict lower)
    let Expression::TemplateLiteral(t2) = unwrap_ts(&cond.alternate) else { return None };
    if t2.expressions.len() != 5 || t2.quasis.len() != 6 {
        return None;
    }
    if !t2.quasis[0].value.raw.is_empty()
        || t2.quasis[2].value.raw.as_str() != " && "
        || t2.quasis[3].value.raw.as_str() != " "
        || t2.quasis[4].value.raw.as_str() != " "
        || !t2.quasis[5].value.raw.is_empty()
        || ident(&t2.expressions[0]) != Some(units_p)
        || ident(&t2.expressions[1]) != Some(bound_p)
        || ident(&t2.expressions[2]) != Some(units_p)
        || ident(&t2.expressions[3]) != Some(op_var)
        || ident(&t2.expressions[4]) != Some(twice_p)
    {
        return None;
    }
    match t2.quasis[1].value.raw.as_str() {
        " >= " => Some(false),
        " > " => Some(true),
        _ => None,
    }
}

fn verify_make_length_check_fn(stmt: &Statement<'_>) -> Result<(), &'static str> {
    let Statement::ExportDeclaration(exp) = stmt else {
        return Err("statement 4 must export `makeLengthCheck`");
    };
    let Declaration::FunctionDeclaration(f) = &exp.declaration else {
        return Err("statement 4 must declare function `makeLengthCheck`");
    };
    if f.r#async || f.generator || f.id.as_ref().map(|i| i.name.as_str()) != Some("makeLengthCheck") || f.params.items.len() != 4 {
        return Err("`makeLengthCheck` must be synchronous with 4 parameters");
    }
    let def_p = f.params.items[0].pattern.get_binding_identifier().ok_or("bad def param")?.name.as_str();
    let key_p = f.params.items[1].pattern.get_binding_identifier().ok_or("bad key param")?.name.as_str();
    let count_p = f.params.items[2].pattern.get_binding_identifier().ok_or("bad count param")?.name.as_str();
    let finish_p = f.params.items[3].pattern.get_binding_identifier().ok_or("bad finish param")?.name.as_str();

    let body = f.body.as_ref().ok_or("`makeLengthCheck` has no body")?;
    if body.statements.len() != 1 {
        return Err("`makeLengthCheck` must only return the check closure");
    }
    let Statement::ReturnStatement(ret) = &body.statements[0] else {
        return Err("`makeLengthCheck` must return an arrow function");
    };
    let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(ret.argument.as_ref().ok_or("missing return")?) else {
        return Err("`makeLengthCheck` must return an arrow function");
    };
    if arrow.params.items.len() != 1 {
        return Err("returned check closure must take 1 parameter");
    }
    let payload_p = arrow.params.items[0].pattern.get_binding_identifier().ok_or("bad payload param")?.name.as_str();
    let ArrowFunctionBody::FunctionBody(inner) = &arrow.body else {
        return Err("returned check closure must have a block body");
    };
    if inner.statements.len() != 4 {
        return Err("returned check closure must have exactly 4 statements");
    }

    // 0: `const input = payload.value;`
    let input_v = match_const_static_member(&inner.statements[0], payload_p, "value").ok_or("statement 0 must read payload.value")?;
    // 1: `const units = input.length;`
    let units_v = match_const_static_member(&inner.statements[1], input_v, "length").ok_or("statement 1 must read input.length")?;
    // 2: `const length = typeof input === "string" && needsCount(units, def, key) ? count(input) : units;`
    let Statement::VariableDeclaration(vd2) = &inner.statements[2] else {
        return Err("statement 2 must declare length");
    };
    let len_v = vd2.declarations.first().and_then(|d| d.id.get_binding_identifier()).ok_or("missing len binding")?.name.as_str();
    let Expression::ConditionalExpression(cond) =
        unwrap_ts(vd2.declarations.first().and_then(|d| d.init.as_ref()).ok_or("missing len init")?)
    else {
        return Err("length must be conditional on typeof string && needsCount");
    };
    let Expression::LogicalExpression(and_expr) = unwrap_ts(&cond.test) else {
        return Err("length condition must be `typeof input === \"string\" && needsCount(...)`");
    };
    if and_expr.operator != LogicalOperator::And || !is_typeof_string_expr(&and_expr.left, input_v) {
        return Err("length condition must check typeof input === \"string\" first");
    }
    let Expression::CallExpression(nc_call) = unwrap_ts(&and_expr.right) else {
        return Err("length condition must call needsCount");
    };
    if ident(&nc_call.callee) != Some("needsCount")
        || nc_call.arguments.len() != 3
        || nc_call.arguments[0].as_expression().and_then(ident) != Some(units_v)
        || nc_call.arguments[1].as_expression().and_then(ident) != Some(def_p)
        || nc_call.arguments[2].as_expression().and_then(ident) != Some(key_p)
    {
        return Err("needsCount call arguments do not match (units, def, key)");
    }
    let Expression::CallExpression(cnt_call) = unwrap_ts(&cond.consequent) else {
        return Err("consequent must call count(input)");
    };
    if ident(&cnt_call.callee) != Some(count_p)
        || cnt_call.arguments.len() != 1
        || cnt_call.arguments[0].as_expression().and_then(ident) != Some(input_v)
    {
        return Err("consequent must call count(input)");
    }
    if ident(&cond.alternate) != Some(units_v) {
        return Err("alternate branch must return units without replacing fallback");
    }

    // 3: `finish(payload, input, length);`
    let Statement::ExpressionStatement(es3) = &inner.statements[3] else {
        return Err("statement 3 must call finish(payload, input, length)");
    };
    let Expression::CallExpression(fin_call) = unwrap_ts(&es3.expression) else {
        return Err("statement 3 must call finish");
    };
    if ident(&fin_call.callee) != Some(finish_p)
        || fin_call.arguments.len() != 3
        || fin_call.arguments[0].as_expression().and_then(ident) != Some(payload_p)
        || fin_call.arguments[1].as_expression().and_then(ident) != Some(input_v)
        || fin_call.arguments[2].as_expression().and_then(ident) != Some(len_v)
    {
        return Err("finish must be called with (payload, input, length)");
    }

    Ok(())
}

fn verify_runtime_caller(
    caller_path: &RepoPath,
    before_text: &str,
    after_text: &str,
    leaf_path: &RepoPath,
) -> Result<BTreeMap<String, GuardWindowTest>, LengthUnitProofError> {
    let orig_checks = with_semantic(caller_path, before_text, |_, semantic| {
        if detect_length_hazard(semantic) {
            return Err(LengthUnitProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let li = LineIndex::new(before_text);
        let mut list: Vec<_> = extract_runtime_checks(semantic, before_text, &li)
            .into_iter()
            .filter(|c| !c.already_refactored && !c.excluded && c.tail_safe_for_refactor && c.policy.is_canonical_for(c.kind))
            .collect();
        list.sort_by_key(|c| c.expr_bytes.0);
        Ok(list)
    })
    .ok_or_else(|| LengthUnitProofError::ParseFailed(caller_path.as_str().to_string()))??;

    if orig_checks.len() != 3 {
        return Err(LengthUnitProofError::RuntimeCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: format!("expected 3 canonical runtime checks before edit, found {}", orig_checks.len()),
        });
    }

    let (imp_span, local_name, new_calls) = with_semantic(caller_path, after_text, |ast, semantic| {
        if detect_length_hazard(semantic) {
            return Err(LengthUnitProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let (imp_span, local_name) = find_single_leaf_import(ast, caller_path, leaf_path, "makeLengthCheck")?;
        if contains_ident(before_text, &local_name) {
            return Err(LengthUnitProofError::NonFreshBinding { file: caller_path.as_str().to_string(), name: local_name });
        }

        let mut calls: Vec<(u32, u32)> = Vec::new();
        for node in semantic.nodes().iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            if ident(&call.callee) == Some(local_name.as_str()) {
                calls.push((call.span.start, call.span.end));
            }
        }
        calls.sort_by_key(|(s, _)| *s);
        Ok((imp_span, local_name, calls))
    })
    .ok_or_else(|| LengthUnitProofError::ParseFailed(caller_path.as_str().to_string()))??;

    if new_calls.len() != 3 {
        return Err(LengthUnitProofError::RuntimeCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: format!("expected 3 `{local_name}` calls after edit, found {}", new_calls.len()),
        });
    }

    let orig_spans: Vec<(u32, u32)> = orig_checks.iter().map(|c| c.expr_bytes).collect();
    let erased_before = erase_spans(before_text, &orig_spans)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() })?;
    let after_no_imp = remove_import_line(after_text, imp_span, caller_path)?;
    let adjusted_calls = adjust_spans_after_import_removal(after_text, imp_span, &new_calls)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() })?;
    let erased_after = erase_spans(&after_no_imp, &adjusted_calls)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() })?;
    if erased_before != erased_after {
        return Err(LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() });
    }

    let mut prior = BTreeMap::new();
    for (orig, &(call_s, call_e)) in orig_checks.iter().zip(new_calls.iter()) {
        let tail_start = orig.tail_start_byte.ok_or_else(|| LengthUnitProofError::RuntimeCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: "missing tail_start_byte".to_string(),
        })?;
        let recv = orig.helper_receiver.as_deref().ok_or_else(|| LengthUnitProofError::RuntimeCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: "missing helper_receiver".to_string(),
        })?;
        let hfn = orig.helper_fn.as_deref().ok_or_else(|| LengthUnitProofError::RuntimeCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: "missing helper_fn".to_string(),
        })?;
        let tail = before_text.get(tail_start as usize..orig.expr_bytes.1 as usize).ok_or_else(|| {
            LengthUnitProofError::RuntimeCallMismatch { file: caller_path.as_str().to_string(), reason: "bad tail span".to_string() }
        })?;
        if contains_word(tail, &orig.units_var)
            || contains_word(tail, "arguments")
            || contains_word(tail, "this")
            || contains_word(tail, "super")
            || contains_word(tail, "await")
            || contains_word(tail, "yield")
            || recv == "text"
        {
            return Err(LengthUnitProofError::RuntimeCallMismatch {
                file: caller_path.as_str().to_string(),
                reason: "unsafe tail identifier capture".to_string(),
            });
        }
        let actual_call = after_text.get(call_s as usize..call_e as usize).unwrap_or("");
        let expected_dq = format!(
            "{local_name}({}, \"{}\", (text) => {recv}.{hfn}(text), ({}, {}, {}) => {{{tail})",
            orig.def_ident, orig.bound_field, orig.payload_param, orig.input_var, orig.len_var
        );
        let expected_sq = format!(
            "{local_name}({}, '{}', (text) => {recv}.{hfn}(text), ({}, {}, {}) => {{{tail})",
            orig.def_ident, orig.bound_field, orig.payload_param, orig.input_var, orig.len_var
        );
        if actual_call != expected_dq && actual_call != expected_sq {
            return Err(LengthUnitProofError::RuntimeCallMismatch {
                file: caller_path.as_str().to_string(),
                reason: "rewritten call does not match original tail and lazy counter lookup".to_string(),
            });
        }
        let guard = GuardWindowTest::canonical(orig.kind.canonical_upper_op());
        if prior.insert(orig.bound_field.clone(), guard).is_some() {
            return Err(LengthUnitProofError::GuardSetMismatch {
                reason: format!("duplicate bound key `{}` in runtime checks", orig.bound_field),
            });
        }
    }

    Ok(prior)
}

fn verify_compiler_caller(
    caller_path: &RepoPath,
    before_text: &str,
    after_text: &str,
    leaf_path: &RepoPath,
    src_tests: &BTreeMap<String, GuardWindowTest>,
) -> Result<(BTreeMap<String, GuardWindowTest>, usize), LengthUnitProofError> {
    let orig_tpls = with_semantic(caller_path, before_text, |_, semantic| {
        if detect_length_hazard(semantic) {
            return Err(LengthUnitProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let li = LineIndex::new(before_text);
        let mut list: Vec<_> = extract_compiled_templates(semantic, before_text, &li)
            .into_iter()
            .filter(|c| !c.already_refactored && !c.excluded && c.policy.is_canonical_for(c.kind))
            .collect();
        list.sort_by_key(|c| c.tpl_bytes.0);
        Ok(list)
    })
    .ok_or_else(|| LengthUnitProofError::ParseFailed(caller_path.as_str().to_string()))??;

    if orig_tpls.len() != 3 {
        return Err(LengthUnitProofError::CompilerCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: format!("expected 3 canonical compiled templates before edit, found {}", orig_tpls.len()),
        });
    }

    let (imp_span, local_name, call_infos) = with_semantic(caller_path, after_text, |ast, semantic| {
        if detect_length_hazard(semantic) {
            return Err(LengthUnitProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let (imp_span, local_name) = find_single_leaf_import(ast, caller_path, leaf_path, "countSource")?;
        if contains_ident(before_text, &local_name) {
            return Err(LengthUnitProofError::NonFreshBinding { file: caller_path.as_str().to_string(), name: local_name });
        }

        let mut calls: Vec<CountSourceCallInfo> = Vec::new();
        for node in semantic.nodes().iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            if ident(&call.callee) != Some(local_name.as_str()) {
                continue;
            }
            let Some((accessor, bound_var, key_lit, has_twice)) = parse_count_source_call(call) else {
                return Err(LengthUnitProofError::CompilerCallMismatch {
                    file: caller_path.as_str().to_string(),
                    reason: format!("`{local_name}` call violates closed argument grammar"),
                });
            };
            let twice_info = if has_twice {
                let Some(pair) = parse_twice_arg(call) else {
                    return Err(LengthUnitProofError::CompilerCallMismatch {
                        file: caller_path.as_str().to_string(),
                        reason: "4th argument to countSource must be `<def>.<key> * 2`".to_string(),
                    });
                };
                Some(pair)
            } else {
                None
            };
            calls.push(CountSourceCallInfo { span: (call.span.start, call.span.end), accessor, bound_var, key_lit, twice_info });
        }
        calls.sort_by_key(|c| c.span.0);
        Ok((imp_span, local_name, calls))
    })
    .ok_or_else(|| LengthUnitProofError::ParseFailed(caller_path.as_str().to_string()))??;

    if call_infos.len() != 3 {
        return Err(LengthUnitProofError::CompilerCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: format!("expected 3 `{local_name}` calls after edit, found {}", call_infos.len()),
        });
    }

    let orig_spans: Vec<(u32, u32)> = orig_tpls.iter().map(|c| c.tpl_bytes).collect();
    let new_spans: Vec<(u32, u32)> = call_infos.iter().map(|c| c.span).collect();
    let erased_before = erase_spans(before_text, &orig_spans)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() })?;
    let after_no_imp = remove_import_line(after_text, imp_span, caller_path)?;
    let adjusted_calls = adjust_spans_after_import_removal(after_text, imp_span, &new_spans)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() })?;
    let erased_after = erase_spans(&after_no_imp, &adjusted_calls)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() })?;
    if erased_before != erased_after {
        return Err(LengthUnitProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() });
    }

    let mut rendered = BTreeMap::new();
    let mut changed_templates = 0usize;
    for (orig, info) in orig_tpls.iter().zip(call_infos.iter()) {
        let accessor = &info.accessor;
        let bound_var = &info.bound_var;
        let key_lit = &info.key_lit;
        let twice_info = &info.twice_info;
        let orig_raw = before_text.get(orig.tpl_bytes.0 as usize..orig.tpl_bytes.1 as usize).unwrap_or("");
        let Some(&src_t) = src_tests.get(key_lit) else {
            return Err(LengthUnitProofError::CompilerCallMismatch {
                file: caller_path.as_str().to_string(),
                reason: format!("unknown bound key `{key_lit}` in countSource call"),
            });
        };

        let u_text = format!("${{{accessor}}}.length");
        let b_text = format!("${{{bound_var}}}");
        let mut matched_op: Option<UpperOp> = None;

        for op in [UpperOp::Gt, UpperOp::Lt, UpperOp::Le] {
            if (op == UpperOp::Gt) != twice_info.is_none() {
                continue;
            }
            let expand = |edge: UpperOp, open: bool| -> Result<String, LengthUnitProofError> {
                if edge == UpperOp::Gt {
                    Ok(format!("`{u_text} > {b_text}`"))
                } else {
                    let (def_id, field) = twice_info.as_ref().ok_or_else(|| LengthUnitProofError::CompilerCallMismatch {
                        file: caller_path.as_str().to_string(),
                        reason: "missing twice bound argument".to_string(),
                    })?;
                    if field != key_lit {
                        return Err(LengthUnitProofError::CompilerCallMismatch {
                            file: caller_path.as_str().to_string(),
                            reason: format!("twice bound field `{field}` does not match key `{key_lit}`"),
                        });
                    }
                    let cmp = if open { ">" } else { ">=" };
                    Ok(format!("`{u_text} {cmp} {b_text} && {u_text} {} ${{{def_id}.{field} * 2}}`", edge.as_str()))
                }
            };
            if orig_raw == expand(op, false)? {
                matched_op = Some(op);
                let new_rendered = expand(src_t.upper_op, src_t.open_lower)?;
                if orig_raw != new_rendered {
                    changed_templates += 1;
                }
                break;
            }
        }

        let op = matched_op.ok_or_else(|| LengthUnitProofError::CompilerCallMismatch {
            file: caller_path.as_str().to_string(),
            reason: format!("original template `{orig_raw}` did not match symbolic expansion for `{key_lit}`"),
        })?;
        if rendered.insert(key_lit.clone(), GuardWindowTest::canonical(op)).is_some() {
            return Err(LengthUnitProofError::GuardSetMismatch {
                reason: format!("duplicate bound key `{key_lit}` in compiler templates"),
            });
        }
    }

    Ok((rendered, changed_templates))
}

fn parse_twice_arg(call: &CallExpression<'_>) -> Option<(String, String)> {
    let arg3 = call.arguments.get(3)?.as_expression()?;
    let Expression::BinaryExpression(mul) = unwrap_ts(arg3) else { return None };
    if mul.operator != BinaryOperator::Multiplication {
        return None;
    }
    let check_side = |lhs: &Expression<'_>, rhs: &Expression<'_>| -> Option<(String, String)> {
        if num_lit(rhs) != Some(2.0) {
            return None;
        }
        let Expression::StaticMemberExpression(m) = unwrap_ts(lhs) else { return None };
        let def_id = ident(&m.object)?;
        Some((def_id.to_string(), m.property.name.to_string()))
    };
    check_side(&mul.left, &mul.right).or_else(|| check_side(&mul.right, &mul.left))
}

fn find_single_leaf_import(
    ast: &oxc_ast::ast::Program<'_>,
    caller_path: &RepoPath,
    leaf_path: &RepoPath,
    expected_export: &str,
) -> Result<((u32, u32), String), LengthUnitProofError> {
    let mut found: Option<((u32, u32), String)> = None;
    for stmt in &ast.body {
        let Statement::ImportDeclaration(decl) = stmt else { continue };
        let Some(spec) = decl.source.value.as_str() else { continue };
        if !relative_specifier_points_to(caller_path, spec, leaf_path) {
            continue;
        }
        if spec.contains("/./") || spec.contains("//") {
            return Err(LengthUnitProofError::UnnormalizedSpecifier {
                file: caller_path.as_str().to_string(),
                specifier: spec.to_string(),
            });
        }
        if decl.import_kind == ImportOrExportKind::Type {
            return Err(LengthUnitProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        }
        let Some(specs) = decl.specifiers.as_ref() else {
            return Err(LengthUnitProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        };
        if specs.len() != 1 || found.is_some() {
            return Err(LengthUnitProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        }
        let ImportDeclarationSpecifier::ImportSpecifier(is) = &specs[0] else {
            return Err(LengthUnitProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        };
        if module_export_name(&is.imported).as_deref() != Some(expected_export) {
            return Err(LengthUnitProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        }
        found = Some(((decl.span.start, decl.span.end), is.local.name.to_string()));
    }
    found.ok_or_else(|| LengthUnitProofError::MissingCallerImport {
        file: caller_path.as_str().to_string(),
        leaf: leaf_path.as_str().to_string(),
    })
}

fn erase_spans(text: &str, spans: &[(u32, u32)]) -> Option<String> {
    let mut copy = text.to_owned();
    for &(start, end) in spans.iter().rev() {
        let s = start as usize;
        let e = end as usize;
        if s > e || e > copy.len() {
            return None;
        }
        copy.replace_range(s..e, "@@");
    }
    Some(copy)
}

fn remove_import_line(text: &str, imp_span: (u32, u32), path: &RepoPath) -> Result<String, LengthUnitProofError> {
    let (rm_s, rm_e) = import_removal_range(text, imp_span)
        .ok_or_else(|| LengthUnitProofError::OriginalBytesNotRecovered { file: path.as_str().to_string() })?;
    let mut out = String::with_capacity(text.len());
    out.push_str(&text[..rm_s]);
    out.push_str(&text[rm_e..]);
    Ok(out)
}

fn import_removal_range(text: &str, imp_span: (u32, u32)) -> Option<(usize, usize)> {
    let start = imp_span.0 as usize;
    let end = imp_span.1 as usize;
    if start > end || end > text.len() {
        return None;
    }
    let nl = newline(text);
    if start >= nl.len() && &text[start - nl.len()..start] == nl {
        Some((start - nl.len(), end))
    } else if text[end..].starts_with(nl) {
        Some((start, end + nl.len()))
    } else {
        Some((start, end))
    }
}

fn adjust_spans_after_import_removal(text: &str, imp_span: (u32, u32), spans: &[(u32, u32)]) -> Option<Vec<(u32, u32)>> {
    let (rm_s, rm_e) = import_removal_range(text, imp_span)?;
    let delta = (rm_e - rm_s) as u32;
    let mut out = Vec::with_capacity(spans.len());
    for &(s, e) in spans {
        if (s as usize) >= rm_e {
            out.push((s - delta, e - delta));
        } else if (e as usize) <= rm_s {
            out.push((s, e));
        } else {
            return None;
        }
    }
    Some(out)
}

fn file_imports_target(caller_path: &RepoPath, caller_after: &str, target_path: &RepoPath) -> bool {
    with_semantic(caller_path, caller_after, |ast, _| {
        ast.body.iter().any(|stmt| {
            let Statement::ImportDeclaration(decl) = stmt else { return false };
            if decl.import_kind == ImportOrExportKind::Type {
                return false;
            }
            decl.source.value.as_str().is_some_and(|spec| relative_specifier_points_to(caller_path, spec, target_path))
        })
    })
    .unwrap_or(false)
}

fn ident<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_ts(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn str_lit<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_ts(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn num_lit(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_ts(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        _ => None,
    }
}

fn match_ident_strict_eq_str<'a>(expr: &'a Expression<'a>, expected_ident: &str) -> Option<&'a str> {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return None };
    if bin.operator != BinaryOperator::StrictEquality {
        return None;
    }
    if ident(&bin.left) == Some(expected_ident) {
        str_lit(&bin.right)
    } else if ident(&bin.right) == Some(expected_ident) {
        str_lit(&bin.left)
    } else {
        None
    }
}

fn is_computed_idx(expr: &Expression<'_>, obj: &str, key: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::ComputedMemberExpression(m) => ident(&m.object) == Some(obj) && ident(&m.expression) == Some(key),
        _ => false,
    }
}

fn match_const_static_member<'a>(stmt: &'a Statement<'a>, obj: &str, prop: &str) -> Option<&'a str> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let var = decl.id.get_binding_identifier()?.name.as_str();
    let Expression::StaticMemberExpression(m) = unwrap_ts(decl.init.as_ref()?) else { return None };
    (ident(&m.object) == Some(obj) && m.property.name.as_str() == prop).then_some(var)
}

fn is_typeof_string_expr(expr: &Expression<'_>, input_v: &str) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return false };
    if bin.operator != BinaryOperator::StrictEquality {
        return false;
    }
    let check = |lhs: &Expression<'_>, rhs: &Expression<'_>| -> bool {
        matches!(unwrap_ts(lhs), Expression::UnaryExpression(u)
            if u.operator == UnaryOperator::Typeof && ident(&u.argument) == Some(input_v))
            && str_lit(rhs) == Some("string")
    };
    check(&bin.left, &bin.right) || check(&bin.right, &bin.left)
}

fn choose_fresh_binding(source: &str, base: &str) -> Option<String> {
    if !contains_ident(source, base) {
        return Some(base.to_string());
    }
    for suffix in 1..=16usize {
        let cand = format!("{base}{suffix}");
        if !contains_ident(source, &cand) {
            return Some(cand);
        }
    }
    None
}

pub(super) fn compute_import_insert(path: &RepoPath, text: &str, import_line: &str, nl: &str) -> Option<(u32, String)> {
    with_semantic(path, text, |ast, _| {
        let mut last_import_end: Option<u32> = None;
        for stmt in &ast.body {
            if let Statement::ImportDeclaration(decl) = stmt {
                last_import_end = Some(decl.span.end);
            }
        }
        if let Some(end) = last_import_end {
            (end, format!("{nl}{import_line}"))
        } else {
            let at = header_insert_offset(text) as u32;
            (at, format!("{import_line}{nl}"))
        }
    })
}

fn coalesce_edits(mut edits: Vec<(u32, u32, String)>) -> Option<Vec<(u32, u32, String)>> {
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out: Vec<(u32, u32, String)> = Vec::new();
    for (s, e, t) in edits {
        if s > e {
            return None;
        }
        if let Some((ps, pe, pt)) = out.last_mut() {
            if s < *pe {
                return None;
            }
            if s == *pe && (*ps == *pe || s == e || pt.is_empty() || t.is_empty()) {
                *pe = e;
                pt.push_str(&t);
                continue;
            }
        }
        out.push((s, e, t));
    }
    Some(out)
}

pub(super) fn relative_specifier(from: &RepoPath, to: &RepoPath, style: &str) -> String {
    let mut a: Vec<_> = from.as_str().split('/').collect();
    a.pop();
    let b: Vec<_> = to.as_str().split('/').collect();
    let same = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut path = if same == a.len() { "./".into() } else { "../".repeat(a.len() - same) };
    path.push_str(&b[same..].join("/"));
    if let Some((stem, ext)) = path.rsplit_once('.')
        && matches!(ext, "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs")
    {
        if style.ends_with(".ts") || style.ends_with(".tsx") || style.ends_with(".mts") || style.ends_with(".cts") {
            return path;
        }
        let suffix = if style.ends_with(".js") || style.ends_with(".mjs") || style.ends_with(".cjs") {
            match ext {
                "mts" | "mjs" => ".mjs",
                "cts" | "cjs" => ".cjs",
                _ => ".js",
            }
        } else {
            ""
        };
        return format!("{stem}{suffix}");
    }
    path
}

pub(super) fn relative_specifier_points_to(from_path: &RepoPath, specifier: &str, target_path: &RepoPath) -> bool {
    if !specifier.starts_with('.') {
        return false;
    }
    let from_dir = match from_path.as_str().rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    };
    let mut parts: Vec<&str> = if from_dir.is_empty() { Vec::new() } else { from_dir.split('/').collect() };
    for seg in specifier.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if parts.pop().is_none() {
                    return false;
                }
            }
            other => parts.push(other),
        }
    }
    let resolved = parts.join("/");
    let target = target_path.as_str();
    if resolved == target {
        return true;
    }
    strip_js_ts_ext(&resolved) == strip_js_ts_ext(target)
}

fn strip_js_ts_ext(path: &str) -> &str {
    for ext in [".tsx", ".mts", ".cts", ".ts", ".jsx", ".mjs", ".cjs", ".js"] {
        if let Some(s) = path.strip_suffix(ext) {
            return s;
        }
    }
    path
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}
