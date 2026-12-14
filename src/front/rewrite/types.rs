//! Semantic AST rewrite synthesis and `tsrs` semantic-diagnostic verification for S3:TightenTypes (+ N05).

use super::{
    RewriteCandidate, TextReplacement, apply_edits, contains_ident, fresh_ident, header_insert_offset, line_indent, line_start, newline,
    statement_deletion_bounds, valid_after_edits,
};
use crate::front::oracle::projects::{Answers, Request, with_projects};
use crate::front::typecheck;
use crate::model::{FileId, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, ClassElement, Expression, MethodDefinitionKind, PropertyKey, Statement, TSType, TSTypeName,
    TSTypeParameterDeclaration,
};
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{ContentEq, GetSpan, Span as OxcSpan};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use std::time::Instant;
use tsrs_ast::{Node as TsNode, SourceFile as TsSourceFile};
use tsrs_checker::{Checker as TsChecker, ObjectFlags, SignatureKind, Type as TsType, TypeFlags};
use tsrs_compiler::Context as TsContext;
use tsrs_core::P;

/// One reported S3 finding passed from `src/plan/types_fix.rs`.
#[derive(Clone, Debug)]
pub struct TypeFinding {
    pub index: usize,
    pub rule: &'static str,
    pub file: FileId,
    pub start: u32,
    pub end: u32,
    /// Optional witness locations `(file, start, end)`.
    pub witnesses: Vec<(FileId, u32, u32)>,
}

/// Repository assertion helper convention for synthesizing narrowing guards.
#[derive(Clone, Debug)]
pub struct AssertHint {
    pub name: String,
    pub import_specifier: Option<String>,
}

/// Whole-program semantic intent for one function in a file.
#[derive(Clone, Debug)]
pub struct FunctionHint {
    pub start: u32,
    pub end: u32,
    pub closed: bool,
    pub can_throw: bool,
    pub asserts: bool,
    pub returns_nullable: bool,
    pub param_inferred_types: Vec<Option<String>>,
    /// Closed call sites `(caller_file, call_start, call_end)` targeting this function.
    pub callsites: Vec<(FileId, u32, u32)>,
}

/// Enum value extracted from a `TSEnumDeclaration`.
#[derive(Clone, Debug, PartialEq)]
pub enum EnumLit {
    Str(String),
    Num(f64),
}

/// Enum member inventory for enum comparison/assignment fixes.
#[derive(Clone, Debug)]
pub struct EnumInfo {
    pub file: FileId,
    pub name: String,
    pub members: Vec<(String, EnumLit)>,
}

/// One candidate produced before `tsrs` semantic-diagnostic tournament filtering.
#[derive(Clone, Debug)]
pub struct TypeCandidate {
    /// Tournament group key (primary finding index, or `usize::MAX` for standalone N05).
    pub group: usize,
    pub aims: Vec<usize>,
    /// Lower rank is preferred when multiple tournament variants pass `tsrs`.
    pub rank: u8,
    pub needs_typecheck: bool,
    pub cand: RewriteCandidate,
    pub extra_check_files: Vec<FileId>,
}

/// Per-file plain-data context passed into `synthesize_file_type_fixes`.
pub struct FileTypeContext<'a> {
    pub file: FileId,
    pub path: &'a RepoPath,
    pub text: &'a str,
    pub is_root: bool,
    pub supports_object_has_own: bool,
    pub assert_hint: Option<&'a AssertHint>,
    pub functions: &'a [FunctionHint],
    pub findings: &'a [TypeFinding],
    pub enums: &'a [EnumInfo],
}

/// Parse one source file with semantic node table enabled.
fn parse_with_nodes<R>(path: &RepoPath, text: &str, f: impl for<'a> FnOnce(&oxc_ast::ast::Program<'a>, &Semantic<'a>) -> R) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

/// Extract all `TSEnumDeclaration` inventories across parsed program files.
pub fn collect_enum_inventory(program: &Program) -> Vec<EnumInfo> {
    let mut out = Vec::new();
    for (file, facts) in program.files.iter().enumerate() {
        if !facts.parsed {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let Some(mut found) = parse_with_nodes(&facts.path, text, |_, semantic| {
            let mut enums = Vec::new();
            for node in semantic.nodes().iter() {
                let AstKind::TSEnumDeclaration(decl) = node.kind() else { continue };
                let mut members = Vec::new();
                let mut next_num: Option<f64> = Some(0.0);
                for member in &decl.body.members {
                    let member_name = match &member.id {
                        oxc_ast::ast::TSEnumMemberName::Identifier(id) => id.name.as_str().to_string(),
                        oxc_ast::ast::TSEnumMemberName::String(s) | oxc_ast::ast::TSEnumMemberName::ComputedString(s) => {
                            s.value.as_str().unwrap_or_default().to_string()
                        }
                        oxc_ast::ast::TSEnumMemberName::ComputedTemplateString(_) => continue,
                    };
                    match &member.initializer {
                        Some(Expression::StringLiteral(s)) => {
                            if let Some(val) = s.value.as_str() {
                                members.push((member_name, EnumLit::Str(val.to_string())));
                            }
                            next_num = None;
                        }
                        Some(Expression::NumericLiteral(n)) => {
                            members.push((member_name, EnumLit::Num(n.value)));
                            next_num = Some(n.value + 1.0);
                        }
                        Some(Expression::UnaryExpression(u))
                            if u.operator == UnaryOperator::UnaryNegation && matches!(&u.argument, Expression::NumericLiteral(_)) =>
                        {
                            if let Expression::NumericLiteral(n) = &u.argument {
                                let v = -n.value;
                                members.push((member_name, EnumLit::Num(v)));
                                next_num = Some(v + 1.0);
                            }
                        }
                        None => {
                            if let Some(v) = next_num {
                                members.push((member_name, EnumLit::Num(v)));
                                next_num = Some(v + 1.0);
                            }
                        }
                        _ => {
                            next_num = None;
                        }
                    }
                }
                if !members.is_empty() {
                    enums.push(EnumInfo { file, name: decl.id.name.as_str().to_string(), members });
                }
            }
            enums
        }) else {
            continue;
        };
        out.append(&mut found);
    }
    out
}

/// Byte span inside a specific file `(file, start, end)`.
pub type FileSpan = (FileId, u32, u32);

/// Key identifying one parameter of one function `(file, fn_start, fn_end, param_idx)`.
pub type ParamKey = (FileId, u32, u32, usize);

/// Callsite type-inference request for one closed function's `any` parameter.
#[derive(Clone, Debug)]
pub struct ParamInferenceRequest {
    pub file: FileId,
    pub fn_start: u32,
    pub fn_end: u32,
    pub param_idx: usize,
    pub callsites: Vec<FileSpan>,
}

type SpanTypeList = Vec<((u32, u32), Option<String>)>;
type FileOverrides = BTreeMap<FileId, Arc<str>>;

/// Enrich closed functions that have `any` parameters with callsite argument types queried from `tsrs`.
pub fn infer_closed_param_types_with_oracle(program: &Program, requests: &[ParamInferenceRequest]) -> BTreeMap<ParamKey, String> {
    if requests.is_empty() {
        return BTreeMap::new();
    }
    // Collect per-caller argument spans `(caller_file, arg_start, arg_end)` via Oxc.
    let mut call_arg_spans: BTreeMap<ParamKey, Vec<FileSpan>> = BTreeMap::new();
    let mut caller_files_needed: BTreeSet<FileId> = BTreeSet::new();
    let mut by_caller: BTreeMap<FileId, Vec<(u32, u32, usize, ParamKey)>> = BTreeMap::new();
    for req in requests {
        let key = (req.file, req.fn_start, req.fn_end, req.param_idx);
        for &(caller_file, c_start, c_end) in &req.callsites {
            by_caller.entry(caller_file).or_default().push((c_start, c_end, req.param_idx, key));
        }
    }
    for (caller_file, entries) in by_caller {
        let facts = &program.files[caller_file];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        parse_with_nodes(&facts.path, text, |_, semantic| {
            for (c_start, c_end, param_idx, key) in entries {
                if let Some(node_id) = find_node_at(semantic, c_start, c_end, |k| matches!(k, AstKind::CallExpression(_)))
                    && let AstKind::CallExpression(call) = semantic.nodes().kind(node_id)
                {
                    if call.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_))) {
                        continue;
                    }
                    if let Some(arg) = call.arguments.get(param_idx).and_then(Argument::as_expression) {
                        let sp = arg.span();
                        call_arg_spans.entry(key).or_default().push((caller_file, sp.start, sp.end));
                        caller_files_needed.insert(caller_file);
                    }
                }
            }
        });
    }
    if caller_files_needed.is_empty() {
        return BTreeMap::new();
    }
    let query_files: Vec<FileId> = caller_files_needed.into_iter().collect();
    let mut per_file_spans: BTreeMap<FileId, BTreeSet<(u32, u32)>> = BTreeMap::new();
    for spans in call_arg_spans.values() {
        for &(f, s, e) in spans {
            per_file_spans.entry(f).or_default().insert((s, e));
        }
    }
    let snapshot_files = typecheck::sources(program);
    let empty_queries = BTreeMap::new();
    let req = Request {
        program,
        files: query_files,
        lint_only: false,
        disk_cache: false,
        checks: None,
        lint_files: None,
        queries: &empty_queries,
        snapshot_files,
    };
    let resolved: Mutex<BTreeMap<(FileId, u32, u32), Option<String>>> = Mutex::new(BTreeMap::new());
    let _ = with_projects(req, None, |tsrs, sources, _| {
        tsrs.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, s)| s).collect();
        let ctx = TsContext::default();
        let per_source: Vec<Mutex<SpanTypeList>> = sources.iter().map(|_| Mutex::default()).collect();
        let pooled = tsrs.for_each_checker_group(&ctx, &list, |checker, idx, sf| {
            let file_id = sources[idx].0;
            let Some(want) = per_file_spans.get(&file_id) else { return };
            let mut found = per_source[idx].lock().unwrap_or_else(|e| e.into_inner());
            for &(s, e) in want {
                let ty = find_ts_node_at(sf, s, e).and_then(|n| {
                    let t = checker.get_type_at_location(n);
                    ts_type_to_syntax(checker, t, 0)
                });
                found.push(((s, e), ty));
            }
        });
        if !pooled {
            return Err("checker pool unavailable".to_string());
        }
        let mut out = resolved.lock().unwrap_or_else(|e| e.into_inner());
        for ((file_id, _), items) in sources.iter().zip(per_source) {
            for ((s, e), ty) in items.into_inner().unwrap_or_else(|e| e.into_inner()) {
                out.insert((*file_id, s, e), ty);
            }
        }
        Ok(Answers::default())
    });
    let resolved = resolved.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut out = BTreeMap::new();
    for req in requests {
        let key = (req.file, req.fn_start, req.fn_end, req.param_idx);
        let Some(arg_spans) = call_arg_spans.get(&key) else { continue };
        if arg_spans.len() != req.callsites.len() || arg_spans.is_empty() {
            continue;
        }
        let callee_text = program.snapshot.text(&program.files[req.file].path).map_or("", AsRef::as_ref);
        let mut parts: BTreeSet<String> = BTreeSet::new();
        let mut ok = true;
        for &(f, s, e) in arg_spans {
            match resolved.get(&(f, s, e)).and_then(|o| o.as_deref()) {
                Some(t) if is_type_name_accessible(t, callee_text) => {
                    parts.insert(t.to_string());
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && !parts.is_empty() && parts.len() <= 4 {
            out.insert(key, parts.into_iter().collect::<Vec<_>>().join(" | "));
        }
    }
    out
}

/// Synthesize all S3 type-tightening candidates for one source file.
pub fn synthesize_file_type_fixes(ctx: &FileTypeContext<'_>) -> Vec<TypeCandidate> {
    if ctx.findings.is_empty() {
        return Vec::new();
    }
    parse_with_nodes(ctx.path, ctx.text, |_ast, semantic| {
        let mut out = Vec::new();
        let local_enums: BTreeMap<&str, &EnumInfo> = collect_accessible_enums(semantic, ctx);
        for finding in ctx.findings {
            match finding.rule {
                "type-assertion" | "unnecessary-type-assertion" => {
                    fix_type_assertion(ctx, semantic, finding, &mut out);
                }
                "non-null-assertion" => {
                    fix_non_null_assertion(ctx, semantic, finding, &mut out);
                }
                "double-cast" => {
                    fix_double_cast(ctx, semantic, finding, &mut out);
                }
                "any-type" => {
                    fix_any_type(ctx, semantic, finding, &mut out);
                }
                "unsafe-any-leak" | "unsafe-argument" => {
                    fix_unsafe_any_use(ctx, semantic, finding, &mut out);
                }
                "weak-boundary-type" => {
                    fix_weak_boundary_type(ctx, semantic, finding, &mut out);
                }
                "ts-ignore" => {
                    fix_ts_ignore(ctx, finding, &mut out);
                }
                "single-use-type-parameter" => {
                    fix_single_use_type_parameter(ctx, semantic, finding, &mut out);
                }
                "in-narrowing" => {
                    fix_in_narrowing(ctx, semantic, finding, &mut out);
                }
                "unnecessary-type-arguments" => {
                    fix_unnecessary_type_arguments(ctx, semantic, finding, &mut out);
                }
                "mutable-private-field" => {
                    fix_mutable_private_field(ctx, semantic, finding, &mut out);
                }
                "unsafe-type-assertion" => {
                    fix_unsafe_type_assertion(ctx, semantic, finding, &mut out);
                }
                "unvalidated-parse" => {
                    fix_unvalidated_parse(ctx, semantic, finding, &mut out);
                }
                "redundant-type-constituent" | "duplicate-type-constituent" => {
                    fix_redundant_or_duplicate_constituent(ctx, semantic, finding, &mut out);
                }
                "generated-empty-object-type" => {
                    fix_empty_object_type(ctx, semantic, finding, &mut out);
                }
                "reduce-initializer-cast" => {
                    fix_reduce_initializer_cast(ctx, semantic, finding, &mut out);
                }
                "non-null-asserted-chain-or-coalesce" => {
                    fix_non_null_chain_or_coalesce(ctx, semantic, finding, &mut out);
                }
                "cast-and-probe" => {
                    fix_cast_and_probe(ctx, semantic, finding, &mut out);
                }
                "unchecked-cast-helper" => {
                    fix_unchecked_cast_helper(ctx, semantic, finding, &mut out);
                }
                "unsafe-enum-comparison" | "unsafe-enum-assignment" => {
                    fix_unsafe_enum(ctx, semantic, finding, &local_enums, &mut out);
                }
                "useless-default-assignment" => {
                    fix_useless_default_assignment(ctx, semantic, finding, &mut out);
                }
                "incompatible-accessors" => {
                    fix_incompatible_accessors(ctx, semantic, finding, &mut out);
                }
                "mixed-enum" => {
                    fix_mixed_enum(ctx, semantic, finding, &mut out);
                }
                "unchecked-rejection-parameter" => {
                    fix_unchecked_rejection_parameter(ctx, semantic, finding, &mut out);
                }
                "return-this-type" => {
                    fix_return_this_type(ctx, semantic, finding, &mut out);
                }
                _ => {}
            }
        }
        out
    })
    .unwrap_or_default()
}

/// Synthesize multi-file fixes for `suppression-cluster` by stripping stale escapes or tightening
/// the root declaration once and clearing its downstream escapes.
pub fn synthesize_suppression_cluster(program: &Program, finding: &TypeFinding, all_s3_findings: &[TypeFinding]) -> Vec<TypeCandidate> {
    if finding.witnesses.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut by_file: BTreeMap<FileId, Vec<(u32, u32)>> = BTreeMap::new();
    for &(wf, ws, we) in &finding.witnesses {
        by_file.entry(wf).or_default().push((ws, we));
    }
    // Variant 1: Speculatively strip all witness escapes across files (if the root type already suffices).
    let mut edits = Vec::new();
    let mut aims = vec![finding.index];
    let mut extra_files = Vec::new();
    for (&wf, spans) in &by_file {
        let facts = &program.files[wf];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        extra_files.push(wf);
        let mut file_edits: Vec<(u32, u32, String)> = Vec::new();
        parse_with_nodes(&facts.path, text, |_, semantic| {
            for &(ws, we) in spans {
                let raw = text.get(ws as usize..we as usize).unwrap_or("");
                if raw.contains("@ts-ignore") || raw.contains("@ts-expect-error") {
                    let (ds, de) = comment_deletion_bounds(text, ws as usize, we as usize);
                    file_edits.push((ds as u32, de as u32, String::new()));
                } else if let Some(node_id) =
                    find_node_at(semantic, ws, we, |k| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)))
                    && let Some((es, ee, rep)) = unwrap_double_or_single_cast(semantic, text, node_id)
                {
                    file_edits.push((es, ee, rep));
                }
                for other in all_s3_findings {
                    if other.file == wf && other.start == ws && other.end == we && !aims.contains(&other.index) {
                        aims.push(other.index);
                    }
                }
            }
        });
        dedup_non_overlapping(&mut file_edits);
        let check: Vec<(u32, u32, &str)> = file_edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        if !check.is_empty() && valid_after_edits(&facts.path, text, &check) {
            for (s, e, t) in file_edits {
                edits.push(TextReplacement { file: wf, start: s, end: e, text: t });
            }
        }
    }
    if !edits.is_empty() {
        out.push(TypeCandidate {
            group: finding.index,
            aims: aims.clone(),
            rank: 0,
            needs_typecheck: true,
            cand: RewriteCandidate {
                strategy: "suppression-cluster-strip",
                step: format!("Strip {} obsolete type escapes across {} files", finding.witnesses.len(), by_file.len()),
                edits,
                text: None,
                cascading: true,
            },
            extra_check_files: extra_files.clone(),
        });
    }
    // Variant 2: If all witness escapes cast to one consistent target type T, tighten root declaration (: any / : unknown -> : T) + strip escapes.
    let mut cast_targets: BTreeSet<String> = BTreeSet::new();
    for (&wf, spans) in &by_file {
        let facts = &program.files[wf];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        parse_with_nodes(&facts.path, text, |_, semantic| {
            for &(ws, we) in spans {
                if let Some(node_id) =
                    find_node_at(semantic, ws, we, |k| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)))
                {
                    let ty_span = match semantic.nodes().kind(node_id) {
                        AstKind::TSAsExpression(e) => Some(e.type_annotation.span()),
                        AstKind::TSTypeAssertion(e) => Some(e.type_annotation.span()),
                        _ => None,
                    };
                    if let Some(sp) = ty_span {
                        let ty_text = text[sp.start as usize..sp.end as usize].trim();
                        if !matches!(ty_text, "any" | "unknown" | "never") {
                            cast_targets.insert(ty_text.to_string());
                        }
                    }
                }
            }
        });
    }
    if cast_targets.len() == 1 {
        let target_ty = cast_targets.into_iter().next().expect("checked len == 1");
        let root_facts = &program.files[finding.file];
        if let Some(root_text) = program.snapshot.text(&root_facts.path)
            && is_type_name_accessible(&target_ty, root_text)
        {
            let root_edit = parse_with_nodes(&root_facts.path, root_text, |_, semantic| {
                for node in semantic.nodes().iter() {
                    let sp = node.kind().span();
                    if sp.start < finding.start || sp.end > finding.end {
                        continue;
                    }
                    if matches!(node.kind(), AstKind::TSAnyKeyword(_) | AstKind::TSUnknownKeyword(_)) {
                        return Some((sp.start, sp.end, target_ty.clone()));
                    }
                }
                None
            })
            .flatten();
            if let Some((rs, re, rt)) = root_edit
                && valid_after_edits(&root_facts.path, root_text, &[(rs, re, rt.as_str())])
            {
                let mut combined_edits = vec![TextReplacement { file: finding.file, start: rs, end: re, text: rt }];
                for (&wf, spans) in &by_file {
                    let facts = &program.files[wf];
                    let Some(text) = program.snapshot.text(&facts.path) else { continue };
                    let mut file_edits: Vec<(u32, u32, String)> = Vec::new();
                    parse_with_nodes(&facts.path, text, |_, semantic| {
                        for &(ws, we) in spans {
                            let raw = text.get(ws as usize..we as usize).unwrap_or("");
                            if raw.contains("@ts-ignore") || raw.contains("@ts-expect-error") {
                                let (ds, de) = comment_deletion_bounds(text, ws as usize, we as usize);
                                file_edits.push((ds as u32, de as u32, String::new()));
                            } else if let Some(node_id) =
                                find_node_at(semantic, ws, we, |k| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)))
                                && let Some((es, ee, rep)) = unwrap_double_or_single_cast(semantic, text, node_id)
                            {
                                file_edits.push((es, ee, rep));
                            }
                        }
                    });
                    if wf == finding.file {
                        file_edits.retain(|(s, e, _)| *e <= rs || *s >= re);
                    }
                    dedup_non_overlapping(&mut file_edits);
                    let mut check: Vec<(u32, u32, &str)> = file_edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
                    if wf == finding.file {
                        check.push((rs, re, target_ty.as_str()));
                    }
                    if valid_after_edits(&facts.path, text, &check) {
                        for (s, e, t) in file_edits {
                            combined_edits.push(TextReplacement { file: wf, start: s, end: e, text: t });
                        }
                    }
                }
                if combined_edits.len() > 1 {
                    extra_files.push(finding.file);
                    out.push(TypeCandidate {
                        group: finding.index,
                        aims,
                        rank: 1,
                        needs_typecheck: true,
                        cand: RewriteCandidate {
                            strategy: "suppression-cluster-tighten-root",
                            step: format!("Tighten root declaration to `{target_ty}` and remove downstream type escapes"),
                            edits: combined_edits,
                            text: None,
                            cascading: true,
                        },
                        extra_check_files: extra_files,
                    });
                }
            }
        }
    }
    out
}

/// N05: Detect boolean guard helpers (`isFoo(x): boolean` / `hasOwnProperty(o, k): boolean`) and
/// upgrade their return type to TypeScript type predicates (`x is ...` / `k is keyof T`),
/// cascading downstream cast / `!` strips across guarded caller sites.
pub fn synthesize_type_predicate_helpers(program: &Program, all_s3_findings: &[TypeFinding]) -> Vec<TypeCandidate> {
    let mut out = Vec::new();
    let mut cast_findings_by_file: BTreeMap<FileId, Vec<&TypeFinding>> = BTreeMap::new();
    for f in all_s3_findings {
        if matches!(
            f.rule,
            "type-assertion" | "unnecessary-type-assertion" | "non-null-assertion" | "unsafe-type-assertion" | "double-cast"
        ) {
            cast_findings_by_file.entry(f.file).or_default().push(f);
        }
    }
    if cast_findings_by_file.is_empty() {
        return out;
    }

    // Collect every boolean guard helper candidate across the program.
    for (file, facts) in program.files.iter().enumerate() {
        if !facts.parsed || facts.kind != crate::model::FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let helpers = detect_guard_helpers_in_file(file, &facts.path, text);
        for helper in helpers {
            // Find candidate caller files: same file + any file importing this file.
            let mut search_files = vec![file];
            for (other, other_facts) in program.files.iter().enumerate() {
                if other != file && other_facts.parsed && program.imports.of(other).any(|(_, to, _)| to == file) {
                    search_files.push(other);
                }
            }
            let mut downstream_edits: Vec<TextReplacement> = Vec::new();
            let mut aims: Vec<usize> = Vec::new();
            let mut extra_check_files = vec![file];
            for &cf in &search_files {
                let Some(findings_in_file) = cast_findings_by_file.get(&cf) else { continue };
                let cfacts = &program.files[cf];
                let Some(ctext) = program.snapshot.text(&cfacts.path) else { continue };
                let Some(stripped) = find_guarded_casts_to_strip(&cfacts.path, ctext, &helper.name, findings_in_file) else {
                    continue;
                };
                if stripped.is_empty() {
                    continue;
                }
                let mut local_edits: Vec<(u32, u32, String)> = Vec::new();
                for (f_idx, s, e, rep) in stripped {
                    if cf == file && !(e <= helper.edit_start || s >= helper.edit_end) {
                        continue;
                    }
                    local_edits.push((s, e, rep));
                    if !aims.contains(&f_idx) {
                        aims.push(f_idx);
                    }
                }
                dedup_non_overlapping(&mut local_edits);
                let mut check: Vec<(u32, u32, &str)> = local_edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
                if cf == file {
                    check.push((helper.edit_start, helper.edit_end, helper.edit_text.as_str()));
                }
                if !local_edits.is_empty() && valid_after_edits(&cfacts.path, ctext, &check) {
                    extra_check_files.push(cf);
                    for (s, e, t) in local_edits {
                        downstream_edits.push(TextReplacement { file: cf, start: s, end: e, text: t });
                    }
                }
            }
            if aims.is_empty() {
                continue;
            }
            let mut all_edits =
                vec![TextReplacement { file, start: helper.edit_start, end: helper.edit_end, text: helper.edit_text.clone() }];
            all_edits.extend(downstream_edits);
            let group = aims[0];
            out.push(TypeCandidate {
                group,
                aims,
                rank: 0,
                needs_typecheck: true,
                cand: RewriteCandidate {
                    strategy: "synthesize-type-predicate",
                    step: format!("Upgrade `{}` to type predicate `{}` and strip guarded casts", helper.name, helper.predicate),
                    edits: all_edits,
                    text: Some(helper.predicate),
                    cascading: true,
                },
                extra_check_files,
            });
        }
    }
    out
}

/// Detected N05 boolean guard helper upgrade edit.
#[derive(Clone, Debug)]
pub struct GuardHelperUpgrade {
    pub file: FileId,
    pub name: String,
    pub predicate: String,
    pub edit_start: u32,
    pub edit_end: u32,
    pub edit_text: String,
}

/// Inspect one source file for boolean guard helpers that can be upgraded to TS type predicates.
pub fn detect_guard_helpers_in_file(file: FileId, path: &RepoPath, text: &str) -> Vec<GuardHelperUpgrade> {
    parse_with_nodes(path, text, |_, semantic| {
        let mut out = Vec::new();
        let declared_types: BTreeSet<String> = semantic
            .nodes()
            .iter()
            .filter_map(|n| match n.kind() {
                AstKind::TSInterfaceDeclaration(d) => Some(d.id.name.as_str().to_string()),
                AstKind::TSTypeAliasDeclaration(d) => Some(d.id.name.as_str().to_string()),
                AstKind::Class(c) => c.id.as_ref().map(|id| id.name.as_str().to_string()),
                _ => None,
            })
            .collect();

        for node in semantic.nodes().iter() {
            let (fn_name, type_params, params, return_type, body_expr, fn_header_span_end) = match node.kind() {
                AstKind::Function(f) if f.body.is_some() => {
                    let Some(id) = &f.id else { continue };
                    let body = f.body.as_ref().expect("checked");
                    let Some(expr) = single_return_expr(&body.statements) else { continue };
                    (id.name.as_str(), f.type_parameters.as_deref(), &f.params, f.return_type.as_deref(), expr, f.params.span.end)
                }
                AstKind::VariableDeclarator(d) => {
                    let Some(id) = d.id.get_binding_identifier() else { continue };
                    let Some(Expression::ArrowFunctionExpression(arrow)) = d.init.as_ref().map(Expression::without_parentheses) else {
                        continue;
                    };
                    let expr = match &arrow.body {
                        ArrowFunctionBody::FunctionBody(b) => match single_return_expr(&b.statements) {
                            Some(e) => e,
                            None => continue,
                        },
                        other => match other.as_expression() {
                            Some(e) => e,
                            None => continue,
                        },
                    };
                    (
                        id.name.as_str(),
                        arrow.type_parameters.as_deref(),
                        &arrow.params,
                        arrow.return_type.as_deref(),
                        expr,
                        arrow.params.span.end,
                    )
                }
                _ => continue,
            };

            // Skip functions that already return a type predicate or a non-boolean explicit return type.
            if let Some(rt) = return_type
                && !matches!(rt.type_annotation, TSType::TSBooleanKeyword(_))
            {
                continue;
            }

            // Pattern 1: `hasOwnProperty(obj, key)` -> `k is keyof T`
            if params.items.len() == 2
                && let (Some(obj_id), Some(key_id)) =
                    (params.items[0].pattern.get_binding_identifier(), params.items[1].pattern.get_binding_identifier())
                && is_has_own_property_expr(body_expr, obj_id.name.as_str(), key_id.name.as_str())
            {
                let key_name = key_id.name.as_str();
                if let Some(obj_ty) = params.items[0].type_annotation.as_deref() {
                    let obj_ty_text = text[obj_ty.type_annotation.span().start as usize..obj_ty.type_annotation.span().end as usize].trim();
                    let is_generic_obj = type_params.is_some_and(|tp| tp.params.iter().any(|p| p.name.name.as_str() == obj_ty_text));
                    if is_generic_obj {
                        let pred = format!("{key_name} is keyof {obj_ty_text}");
                        let (es, ee, et) = return_type_edit(return_type, fn_header_span_end, &pred);
                        if valid_after_edits(path, text, &[(es, ee, et.as_str())]) {
                            out.push(GuardHelperUpgrade {
                                file,
                                name: fn_name.to_string(),
                                predicate: pred,
                                edit_start: es,
                                edit_end: ee,
                                edit_text: et,
                            });
                            continue;
                        }
                    } else if type_params.is_none()
                        && matches!(obj_ty_text, "object" | "Record<string, unknown>" | "Record<PropertyKey, unknown>")
                    {
                        // Upgrade non-generic `(obj: object, key: PropertyKey): boolean` to `<T extends object>(obj: T, key: PropertyKey): key is keyof T`.
                        let t_name = fresh_ident(&declared_types, text, "T");
                        let key_ty_text = params.items[1]
                            .type_annotation
                            .as_deref()
                            .map(|a| text[a.type_annotation.span().start as usize..a.type_annotation.span().end as usize].trim())
                            .unwrap_or("PropertyKey");
                        let pred = format!("{key_name} is keyof {t_name}");
                        let sig_start = params.span.start;
                        let sig_end = return_type.map_or(fn_header_span_end, |rt| rt.span.end);
                        let new_sig = format!("<{t_name} extends object>({}: {t_name}, {key_name}: {key_ty_text}): {pred}", obj_id.name);
                        if valid_after_edits(path, text, &[(sig_start, sig_end, new_sig.as_str())]) {
                            out.push(GuardHelperUpgrade {
                                file,
                                name: fn_name.to_string(),
                                predicate: pred,
                                edit_start: sig_start,
                                edit_end: sig_end,
                                edit_text: new_sig,
                            });
                            continue;
                        }
                    }
                }
            }

            // Pattern 2: Single-parameter boolean guard `isFoo(x: unknown): boolean`.
            if params.items.len() == 1
                && let Some(param_id) = params.items[0].pattern.get_binding_identifier()
            {
                let pname = param_id.name.as_str();
                if let Some(inferred_target) = infer_predicate_target(body_expr, pname, fn_name, &declared_types, text) {
                    let pred = format!("{pname} is {inferred_target}");
                    let (es, ee, et) = return_type_edit(return_type, fn_header_span_end, &pred);
                    if valid_after_edits(path, text, &[(es, ee, et.as_str())]) {
                        out.push(GuardHelperUpgrade {
                            file,
                            name: fn_name.to_string(),
                            predicate: pred,
                            edit_start: es,
                            edit_end: ee,
                            edit_text: et,
                        });
                    }
                }
            }
        }
        out
    })
    .unwrap_or_default()
}

fn return_type_edit(return_type: Option<&oxc_ast::ast::TSTypeAnnotation<'_>>, params_end: u32, predicate: &str) -> (u32, u32, String) {
    match return_type {
        Some(rt) => (rt.type_annotation.span().start, rt.type_annotation.span().end, predicate.to_string()),
        None => (params_end, params_end, format!(": {predicate}")),
    }
}

fn single_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    if let [Statement::ReturnStatement(r)] = stmts { r.argument.as_ref() } else { None }
}

fn is_has_own_property_expr(expr: &Expression<'_>, obj: &str, key: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) if b.operator.is_in() => {
            matches!(b.left.get_inner_expression(), Expression::Identifier(k) if k.name == key)
                && matches!(b.right.get_inner_expression(), Expression::Identifier(o) if o.name == obj)
        }
        Expression::CallExpression(call) => {
            let Some(Expression::StaticMemberExpression(callee)) = Some(call.callee.get_inner_expression()) else {
                return false;
            };
            let is_object_has_own = callee.property.name == "hasOwn"
                && matches!(callee.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object");
            let is_proto_call = callee.property.name == "call"
                && matches!(
                    callee.object.get_inner_expression(),
                    Expression::StaticMemberExpression(m) if m.property.name == "hasOwnProperty"
                );
            if !(is_object_has_own || is_proto_call) || call.arguments.len() != 2 {
                return false;
            }
            let a0 = call.arguments[0].as_expression().map(Expression::get_inner_expression);
            let a1 = call.arguments[1].as_expression().map(Expression::get_inner_expression);
            matches!(a0, Some(Expression::Identifier(o)) if o.name == obj) && matches!(a1, Some(Expression::Identifier(k)) if k.name == key)
        }
        _ => false,
    }
}

fn infer_predicate_target(
    expr: &Expression<'_>,
    param: &str,
    fn_name: &str,
    declared_types: &BTreeSet<String>,
    text: &str,
) -> Option<String> {
    let mut terms = Vec::new();
    collect_and_terms(expr, &mut terms);
    if terms.is_empty() {
        return None;
    }
    let mut is_object = false;
    let mut is_non_null = false;
    let mut props: BTreeMap<String, String> = BTreeMap::new();
    for term in &terms {
        match term.get_inner_expression() {
            Expression::BinaryExpression(b) => {
                // `typeof x === 'string'` / `'string' === typeof x`
                if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                    && let Some((subject, ty_lit)) = extract_typeof_eq(&b.left, &b.right)
                {
                    if matches!(subject, Expression::Identifier(id) if id.name == param) {
                        match ty_lit {
                            "object" => is_object = true,
                            "string" | "number" | "boolean" | "bigint" | "symbol" => {
                                if terms.len() == 1 {
                                    return Some(ty_lit.to_string());
                                }
                            }
                            "function" if terms.len() == 1 => {
                                return Some("(...args: unknown[]) => unknown".to_string());
                            }
                            _ => {}
                        }
                    } else if let Expression::StaticMemberExpression(m) = subject
                        && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == param)
                        && matches!(ty_lit, "string" | "number" | "boolean" | "bigint" | "symbol")
                    {
                        props.insert(m.property.name.as_str().to_string(), ty_lit.to_string());
                    }
                }
                // `x !== null` / `x != null`
                if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) {
                    let is_null_check = (matches!(b.left.get_inner_expression(), Expression::Identifier(id) if id.name == param)
                        && matches!(b.right.get_inner_expression(), Expression::NullLiteral(_)))
                        || (matches!(b.right.get_inner_expression(), Expression::Identifier(id) if id.name == param)
                            && matches!(b.left.get_inner_expression(), Expression::NullLiteral(_)));
                    if is_null_check {
                        is_non_null = true;
                    }
                }
                // `'bar' in x`
                if b.operator.is_in()
                    && let Expression::StringLiteral(s) = b.left.get_inner_expression()
                    && matches!(b.right.get_inner_expression(), Expression::Identifier(id) if id.name == param)
                    && let Some(prop_name) = s.value.as_str()
                {
                    props.entry(prop_name.to_string()).or_insert_with(|| "unknown".to_string());
                }
                // `x instanceof Foo`
                if b.operator == BinaryOperator::Instanceof
                    && matches!(b.left.get_inner_expression(), Expression::Identifier(id) if id.name == param)
                    && terms.len() == 1
                {
                    let rhs_sp = b.right.span();
                    let rhs = text[rhs_sp.start as usize..rhs_sp.end as usize].trim();
                    if is_valid_type_ident(rhs) {
                        return Some(rhs.to_string());
                    }
                }
            }
            Expression::CallExpression(call) => {
                // `Array.isArray(x)`
                if terms.len() == 1
                    && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                    && m.property.name == "isArray"
                    && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Array")
                    && call.arguments.len() == 1
                    && matches!(call.arguments[0].as_expression().map(Expression::get_inner_expression), Some(Expression::Identifier(id)) if id.name == param)
                {
                    return Some("unknown[]".to_string());
                }
            }
            _ => {}
        }
    }
    if is_object && is_non_null {
        if props.is_empty() {
            return Some("Record<string, unknown>".to_string());
        }
        // Prefer declared type matching `isFoo` if present, else structural object shape.
        if let Some(stem) = fn_name.strip_prefix("is")
            && !stem.is_empty()
            && declared_types.contains(stem)
        {
            return Some(stem.to_string());
        }
        let fields: Vec<String> =
            props.into_iter().map(|(k, v)| if is_valid_js_ident(&k) { format!("{k}: {v}") } else { format!("'{k}': {v}") }).collect();
        return Some(format!("{{ {} }}", fields.join("; ")));
    }
    None
}

fn collect_and_terms<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    match expr.get_inner_expression() {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            collect_and_terms(&l.left, out);
            collect_and_terms(&l.right, out);
        }
        other => out.push(other),
    }
}

fn extract_typeof_eq<'a>(left: &'a Expression<'a>, right: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    let check = |a: &'a Expression<'a>, b: &'a Expression<'a>| {
        if let Expression::UnaryExpression(u) = a.get_inner_expression()
            && u.operator == UnaryOperator::Typeof
            && let Expression::StringLiteral(s) = b.get_inner_expression()
        {
            return Some((u.argument.get_inner_expression(), s.value.as_str()?));
        }
        None
    };
    check(left, right).or_else(|| check(right, left))
}

fn find_guarded_casts_to_strip(
    path: &RepoPath,
    text: &str,
    helper_name: &str,
    findings: &[&TypeFinding],
) -> Option<Vec<(usize, u32, u32, String)>> {
    parse_with_nodes(path, text, |_, semantic| {
        // Collect spans of blocks/statements guarded by `helper_name(...)`.
        let mut guarded_regions: Vec<OxcSpan> = Vec::new();
        for node in semantic.nodes().iter() {
            if let AstKind::IfStatement(if_stmt) = node.kind() {
                let test_text = &text[if_stmt.test.span().start as usize..if_stmt.test.span().end as usize];
                if contains_ident(test_text, helper_name) {
                    guarded_regions.push(if_stmt.consequent.span());
                    // Early-exit guard `if (!isFoo(x)) return/throw;` protects following siblings.
                    if test_text.trim_start().starts_with('!') && stmt_always_exits(&if_stmt.consequent) {
                        let parent = semantic.nodes().parent_kind(node.id());
                        let siblings = match parent {
                            AstKind::BlockStatement(b) => Some(&b.body),
                            AstKind::FunctionBody(b) => Some(&b.statements),
                            _ => None,
                        };
                        if let Some(stmts) = siblings
                            && let Some(last) = stmts.last()
                        {
                            guarded_regions.push(OxcSpan::new(if_stmt.span.end, last.span().end));
                        }
                    }
                }
            }
        }
        if guarded_regions.is_empty() {
            return Vec::new();
        }
        let mut edits = Vec::new();
        for f in findings {
            let in_guarded = guarded_regions.iter().any(|r| r.start <= f.start && f.end <= r.end);
            if !in_guarded {
                continue;
            }
            if let Some(node_id) = find_node_at(semantic, f.start, f.end, |k| {
                matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_) | AstKind::TSNonNullExpression(_))
            }) {
                let res = match semantic.nodes().kind(node_id) {
                    AstKind::TSNonNullExpression(nn) => unwrap_expr_for_parent(semantic, text, node_id, &nn.expression),
                    AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_) => unwrap_double_or_single_cast(semantic, text, node_id),
                    _ => None,
                };
                if let Some((es, ee, rep)) = res {
                    edits.push((f.index, es, ee, rep));
                }
            }
        }
        edits
    })
}

// ---------------------------------------------------------------------------
// Core S3 rule synthesizers (Rules 1-9)
// ---------------------------------------------------------------------------

/// Rules 1 & 2: `type-assertion` and `unnecessary-type-assertion`.
fn fix_type_assertion(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_) | AstKind::TSNonNullExpression(_))
    }) else {
        return;
    };
    match semantic.nodes().kind(node_id) {
        AstKind::TSNonNullExpression(nn) => {
            if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &nn.expression)
                && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
            {
                out.push(single_file_cand(
                    finding.index,
                    vec![finding.index],
                    0,
                    true,
                    "strip-unnecessary-non-null",
                    "Remove unnecessary `!` non-null assertion".to_string(),
                    ctx.file,
                    vec![(s, e, rep)],
                    false,
                ));
            }
        }
        AstKind::TSAsExpression(as_expr) => {
            if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &as_expr.expression)
                && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
            {
                out.push(single_file_cand(
                    finding.index,
                    vec![finding.index],
                    0,
                    true,
                    "strip-type-assertion",
                    "Remove redundant `as` type assertion".to_string(),
                    ctx.file,
                    vec![(s, e, rep)],
                    false,
                ));
            }
            emit_satisfies_variant(ctx, finding, as_expr.span, &as_expr.expression, &as_expr.type_annotation, out);
        }
        AstKind::TSTypeAssertion(ta) => {
            if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &ta.expression)
                && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
            {
                out.push(single_file_cand(
                    finding.index,
                    vec![finding.index],
                    0,
                    true,
                    "strip-type-assertion",
                    "Remove redundant angle-bracket type assertion".to_string(),
                    ctx.file,
                    vec![(s, e, rep)],
                    false,
                ));
            }
            emit_satisfies_variant(ctx, finding, ta.span, &ta.expression, &ta.type_annotation, out);
        }
        _ => {}
    }
}

fn emit_satisfies_variant(
    ctx: &FileTypeContext<'_>,
    finding: &TypeFinding,
    full_span: OxcSpan,
    expr: &Expression<'_>,
    ty: &TSType<'_>,
    out: &mut Vec<TypeCandidate>,
) {
    let is_literal_like = matches!(expr.without_parentheses(), Expression::ObjectExpression(_) | Expression::ArrayExpression(_));
    let disallowed_ty = matches!(ty, TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) | TSType::TSNeverKeyword(_))
        || matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(n) if n.name == "const"));
    if !is_literal_like || disallowed_ty {
        return;
    }
    let expr_text = &ctx.text[expr.span().start as usize..expr.span().end as usize];
    let ty_text = &ctx.text[ty.span().start as usize..ty.span().end as usize];
    let rep = format!("{expr_text} satisfies {ty_text}");
    if valid_after_edits(ctx.path, ctx.text, &[(full_span.start, full_span.end, rep.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            1,
            true,
            "assertion-to-satisfies",
            format!("Replace `as {ty_text}` with `satisfies {ty_text}`"),
            ctx.file,
            vec![(full_span.start, full_span.end, rep)],
            false,
        ));
    }
}

/// Rule 3: `non-null-assertion` (3-variant tournament: strip -> guard + dominated strips -> optional chain).
fn fix_non_null_assertion(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSNonNullExpression(_))) else {
        return;
    };
    let AstKind::TSNonNullExpression(nn) = semantic.nodes().kind(node_id) else { return };

    // Variant 1 (rank 0): Speculative oracle-proved strip `expr!` -> `expr`.
    if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &nn.expression)
        && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
    {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "strip-non-null",
            "Remove redundant `!` non-null assertion".to_string(),
            ctx.file,
            vec![(s, e, rep)],
            false,
        ));
    }

    // Variant 2 (rank 1): Narrowing guard (`assert(x != null)` or `if (x == null) throw ...`) + dominated strips.
    if is_pure_guardable_expr(&nn.expression)
        && !inside_short_circuit_rhs(semantic, node_id)
        && let Some((stmt_id, stmt_span, block_stmts)) = find_enclosing_block_statement(semantic, node_id)
    {
        let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);
        let expr_text = ctx.text[nn.expression.span().start as usize..nn.expression.span().end as usize].trim();
        let semi = if has_semicolons(ctx.text) { ";" } else { "" };
        let nl = newline(ctx.text);
        let indent = line_indent(ctx.text, stmt_span.start as usize);

        // Honor `blunder::behavior_kept`: only add throwing/asserting guard when function already throws/asserts (or module top-level).
        let mut guard_line: Option<(u8, String)> = None;
        let mut import_edit: Option<(u32, u32, String)> = None;
        let allow_throw = fn_hint.is_none_or(|f| f.can_throw || f.asserts);
        if allow_throw {
            if let Some(ah) = ctx.assert_hint {
                guard_line = Some((1, format!("{indent}{}({expr_text} != null){semi}{nl}", ah.name)));
                if !contains_ident(ctx.text, &ah.name)
                    && let Some(spec) = &ah.import_specifier
                {
                    let ins = header_insert_offset(ctx.text) as u32;
                    import_edit = Some((ins, ins, format!("import {{ {} }} from '{spec}'{semi}{nl}", ah.name)));
                }
            } else if fn_hint.is_some_and(|f| f.can_throw) {
                guard_line =
                    Some((1, format!("{indent}if ({expr_text} == null) throw new Error('Expected {expr_text} to be defined'){semi}{nl}")));
            }
        } else if fn_hint.is_some_and(|f| f.returns_nullable) {
            // Rank 3 so a 1-token optional chain (`obj?.prop`, rank 2) wins when valid.
            guard_line = Some((3, format!("{indent}if ({expr_text} == null) return undefined{semi}{nl}")));
        }

        if let Some((guard_rank, guard)) = guard_line {
            let (dom_edits, dom_aims) = collect_dominated_non_null_strips(ctx, semantic, &nn.expression, stmt_id, block_stmts);
            if !dom_edits.is_empty() {
                let insert_at = line_start(ctx.text, stmt_span.start as usize) as u32;
                let mut edits = Vec::new();
                if let Some(ie) = import_edit
                    && ie.1 <= insert_at
                {
                    edits.push(ie);
                }
                // Combine guard insertion + first edit when on the same statement span so tournament
                // edits stay structurally distinct from Variant 1 in `search::undominated`.
                let first_start = dom_edits[0].0;
                if insert_at <= first_start {
                    let prefix = &ctx.text[insert_at as usize..first_start as usize];
                    let combined = format!("{guard}{prefix}{}", dom_edits[0].2);
                    edits.push((insert_at, dom_edits[0].1, combined));
                    edits.extend(dom_edits.into_iter().skip(1));
                } else {
                    edits.push((insert_at, insert_at, guard));
                    edits.extend(dom_edits);
                }
                dedup_non_overlapping(&mut edits);
                let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
                if valid_after_edits(ctx.path, ctx.text, &check) {
                    let mut aims = dom_aims;
                    if !aims.contains(&finding.index) {
                        aims.push(finding.index);
                    }
                    out.push(single_file_cand(
                        finding.index,
                        aims,
                        guard_rank,
                        true,
                        "guard-and-strip-non-null",
                        format!("Guard `{expr_text}` against nullish values and strip `!`"),
                        ctx.file,
                        edits,
                        false,
                    ));
                }
            }
        }
    }

    // Variant 3 (rank 2): Safe optional chain `x!.prop` -> `x?.prop`, `x![k]` -> `x?.[k]`, `x!(...)` -> `x?.(...)`.
    let parent_id = semantic.nodes().parent_id(node_id);
    let inner_text = &ctx.text[nn.expression.span().start as usize..nn.expression.span().end as usize];
    let chain_edit = match semantic.nodes().kind(parent_id) {
        AstKind::StaticMemberExpression(m) if m.object.span() == nn.span && !m.optional => {
            let prop_text = m.property.name.as_str();
            Some((m.span.start, m.span.end, format!("{inner_text}?.{prop_text}")))
        }
        AstKind::ComputedMemberExpression(m) if m.object.span() == nn.span && !m.optional => {
            let idx_text = &ctx.text[m.expression.span().start as usize..m.expression.span().end as usize];
            Some((m.span.start, m.span.end, format!("{inner_text}?.[{idx_text}]")))
        }
        AstKind::CallExpression(c) if c.callee.span() == nn.span && !c.optional => {
            // Insert `?.` by replacing `!` (`nn.expression.span().end..nn.span.end`) with `?.`.
            Some((nn.expression.span().end, nn.span.end, "?.".to_string()))
        }
        _ => None,
    };
    if let Some((s, e, rep)) = chain_edit
        && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
    {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            2,
            true,
            "non-null-to-optional-chain",
            "Replace `!` assertion with optional chaining `?.`".to_string(),
            ctx.file,
            vec![(s, e, rep)],
            false,
        ));
    }
}

/// Rule 4: `double-cast` (`x as unknown as T` -> `x` or `x satisfies T` or `x as T`; `x as any` -> `x` or `x as unknown`).
fn fix_double_cast(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) =
        find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)))
    else {
        return;
    };
    let (outer_span, outer_expr, outer_ty) = match semantic.nodes().kind(node_id) {
        AstKind::TSAsExpression(e) => (e.span, &e.expression, &e.type_annotation),
        AstKind::TSTypeAssertion(e) => (e.span, &e.expression, &e.type_annotation),
        _ => return,
    };
    let inner_most = peel_casts(outer_expr);

    // Variant 1 (rank 0): Strip ALL casts (`x as unknown as T` -> `x`, `x as any` -> `x`).
    if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, inner_most)
        && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
    {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "strip-double-cast",
            "Remove obsolete double cast".to_string(),
            ctx.file,
            vec![(s, e, rep)],
            false,
        ));
    }

    // Variant 2 (rank 1): For `x as unknown as T` (where `T` != `any`/`unknown`), try `x satisfies T` on literals, else single cast `x as T`.
    if !matches!(outer_ty, TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_)) {
        let inner_text = &ctx.text[inner_most.span().start as usize..inner_most.span().end as usize];
        let ty_text = &ctx.text[outer_ty.span().start as usize..outer_ty.span().end as usize];
        if matches!(inner_most.without_parentheses(), Expression::ObjectExpression(_) | Expression::ArrayExpression(_)) {
            let rep = format!("{inner_text} satisfies {ty_text}");
            if valid_after_edits(ctx.path, ctx.text, &[(outer_span.start, outer_span.end, rep.as_str())]) {
                out.push(single_file_cand(
                    finding.index,
                    vec![finding.index],
                    1,
                    true,
                    "double-cast-to-satisfies",
                    format!("Replace double cast with `satisfies {ty_text}`"),
                    ctx.file,
                    vec![(outer_span.start, outer_span.end, rep)],
                    false,
                ));
            }
        }
        let single_cast = format!("{inner_text} as {ty_text}");
        if valid_after_edits(ctx.path, ctx.text, &[(outer_span.start, outer_span.end, single_cast.as_str())]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                2,
                true,
                "collapse-double-cast",
                format!("Collapse double cast to single `as {ty_text}`"),
                ctx.file,
                vec![(outer_span.start, outer_span.end, single_cast)],
                false,
            ));
        }
    } else if matches!(outer_ty, TSType::TSAnyKeyword(_)) {
        // `x as any` -> `x as unknown` fallback.
        let inner_text = &ctx.text[inner_most.span().start as usize..inner_most.span().end as usize];
        let rep = format!("{inner_text} as unknown");
        if valid_after_edits(ctx.path, ctx.text, &[(outer_span.start, outer_span.end, rep.as_str())]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                1,
                true,
                "as-any-to-unknown",
                "Replace `as any` with `as unknown`".to_string(),
                ctx.file,
                vec![(outer_span.start, outer_span.end, rep)],
                false,
            ));
        }
    }
}

/// Rule 5: `any-type` (callsite-inferred parameter types + drop redundant `: any` on local init/return + `unknown` fallback).
fn fix_any_type(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSAnyKeyword(_))) else {
        return;
    };
    let any_span = semantic.nodes().kind(node_id).span();
    let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);

    // Collect downstream `unsafe-any-leak` / `unsafe-argument` in the same enclosing function so a cascading fix clears them too.
    let mut aims = vec![finding.index];
    if let Some(fh) = fn_hint {
        for other in ctx.findings {
            if matches!(other.rule, "unsafe-any-leak" | "unsafe-argument")
                && other.start >= fh.start
                && other.end <= fh.end
                && !aims.contains(&other.index)
            {
                aims.push(other.index);
            }
        }
    }
    let extra_files: Vec<FileId> = fn_hint.map_or_else(Vec::new, |fh| fh.callsites.iter().map(|&(f, _, _)| f).collect());

    let parent_id = semantic.nodes().parent_id(node_id);
    let parent_kind = semantic.nodes().kind(parent_id);

    // Case A: Direct parameter annotation `param: any` inside a closed function -> callsite-driven inference!
    if let AstKind::TSTypeAnnotation(ann) = parent_kind {
        let gp_id = semantic.nodes().parent_id(parent_id);
        match semantic.nodes().kind(gp_id) {
            AstKind::FormalParameter(param) => {
                if let Some(fh) = fn_hint
                    && fh.closed
                    && let Some(p_idx) = param_index_in_enclosing_function(semantic, gp_id)
                    && let Some(Some(inferred)) = fh.param_inferred_types.get(p_idx)
                    && valid_after_edits(ctx.path, ctx.text, &[(any_span.start, any_span.end, inferred.as_str())])
                {
                    out.push(TypeCandidate {
                        group: finding.index,
                        aims: aims.clone(),
                        rank: 0,
                        needs_typecheck: true,
                        cand: RewriteCandidate {
                            strategy: "infer-param-from-callsites",
                            step: format!(
                                "Replace `{}: any` with callsite-inferred `{inferred}`",
                                param.pattern.get_binding_identifier().map_or("param", |b| b.name.as_str())
                            ),
                            edits: vec![TextReplacement {
                                file: ctx.file,
                                start: any_span.start,
                                end: any_span.end,
                                text: inferred.clone(),
                            }],
                            text: Some(inferred.clone()),
                            cascading: true,
                        },
                        extra_check_files: extra_files.clone(),
                    });
                }
            }
            // Case B: Local variable with initializer `const x: any = expr` -> drop `: any` so TS infers exact type!
            AstKind::VariableDeclarator(decl) if decl.init.is_some() => {
                if valid_after_edits(ctx.path, ctx.text, &[(ann.span.start, ann.span.end, "")]) {
                    out.push(TypeCandidate {
                        group: finding.index,
                        aims: aims.clone(),
                        rank: 0,
                        needs_typecheck: true,
                        cand: RewriteCandidate {
                            strategy: "drop-any-var-annotation",
                            step: "Remove redundant `: any` annotation so TypeScript infers the initializer type".to_string(),
                            edits: vec![TextReplacement { file: ctx.file, start: ann.span.start, end: ann.span.end, text: String::new() }],
                            text: None,
                            cascading: true,
                        },
                        extra_check_files: extra_files.clone(),
                    });
                }
            }
            // Case C: Closed function return type `function f(): any` -> drop `: any` so TS infers exact return type!
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)
                if fn_hint.is_some_and(|fh| fh.closed) && valid_after_edits(ctx.path, ctx.text, &[(ann.span.start, ann.span.end, "")]) =>
            {
                out.push(TypeCandidate {
                    group: finding.index,
                    aims: aims.clone(),
                    rank: 0,
                    needs_typecheck: true,
                    cand: RewriteCandidate {
                        strategy: "drop-any-return-annotation",
                        step: "Remove `: any` return annotation so TypeScript infers the return type".to_string(),
                        edits: vec![TextReplacement { file: ctx.file, start: ann.span.start, end: ann.span.end, text: String::new() }],
                        text: None,
                        cascading: true,
                    },
                    extra_check_files: extra_files.clone(),
                });
            }
            _ => {}
        }
    }

    // Fallback variant: replace `any` with `unknown`, proved by `tsrs`.
    if valid_after_edits(ctx.path, ctx.text, &[(any_span.start, any_span.end, "unknown")]) {
        out.push(TypeCandidate {
            group: finding.index,
            aims,
            rank: 1,
            needs_typecheck: true,
            cand: RewriteCandidate {
                strategy: "any-to-unknown",
                step: "Replace `any` with `unknown`".to_string(),
                edits: vec![TextReplacement { file: ctx.file, start: any_span.start, end: any_span.end, text: "unknown".to_string() }],
                text: None,
                cascading: true,
            },
            extra_check_files: extra_files,
        });
    }
}

/// Rules 6 & 7: `unsafe-any-leak` and `unsafe-argument` when not already cleared by an `any-type` finding.
fn fix_unsafe_any_use(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    // 1. If the finding is directly on an unannotated `VariableDeclarator` (e.g. `const data = JSON.parse(s)`), annotate `: unknown`.
    if let Some(decl_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::VariableDeclarator(_)))
        && let AstKind::VariableDeclarator(decl) = semantic.nodes().kind(decl_id)
        && decl.type_annotation.is_none()
        && let Some(ident) = decl.id.get_binding_identifier()
        && ident.span.start <= finding.start
        && finding.end <= decl.span.end
    {
        let ins = ident.span.end;
        if valid_after_edits(ctx.path, ctx.text, &[(ins, ins, ": unknown")]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "annotate-any-leak-unknown",
                format!("Annotate `{}` as `unknown` to stop `any` propagation", ident.name),
                ctx.file,
                vec![(ins, ins, ": unknown".to_string())],
                true,
            ));
        }
    }

    // 2. Trace an identifier reference at the finding span back to its local declaration (`: any` or unannotated param).
    if let Some(id_node) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::IdentifierReference(_)))
        && let AstKind::IdentifierReference(ident) = semantic.nodes().kind(id_node)
        && let Some(sym) = ident.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
    {
        let decl_node = semantic.scoping().symbol_declaration(sym);
        match semantic.nodes().kind(decl_node) {
            AstKind::FormalParameter(param) => {
                if let Some(ann) = &param.type_annotation
                    && matches!(ann.type_annotation, TSType::TSAnyKeyword(_))
                {
                    let sp = ann.type_annotation.span();
                    let fh = enclosing_function_hint(ctx.functions, param.span.start, param.span.end);
                    let target_ty = fh
                        .filter(|f| f.closed)
                        .and_then(|f| {
                            param_index_in_enclosing_function(semantic, decl_node).and_then(|i| f.param_inferred_types.get(i)?.clone())
                        })
                        .unwrap_or_else(|| "unknown".to_string());
                    if valid_after_edits(ctx.path, ctx.text, &[(sp.start, sp.end, target_ty.as_str())]) {
                        out.push(single_file_cand(
                            finding.index,
                            vec![finding.index],
                            1,
                            true,
                            "tighten-any-source-param",
                            format!("Tighten `{}` from `any` to `{target_ty}`", ident.name),
                            ctx.file,
                            vec![(sp.start, sp.end, target_ty)],
                            true,
                        ));
                    }
                }
            }
            AstKind::VariableDeclarator(decl) => {
                if let Some(ann) = &decl.type_annotation
                    && matches!(ann.type_annotation, TSType::TSAnyKeyword(_))
                {
                    let sp = ann.type_annotation.span();
                    if valid_after_edits(ctx.path, ctx.text, &[(sp.start, sp.end, "unknown")]) {
                        out.push(single_file_cand(
                            finding.index,
                            vec![finding.index],
                            1,
                            true,
                            "tighten-any-source-var",
                            format!("Tighten `{}` from `any` to `unknown`", ident.name),
                            ctx.file,
                            vec![(sp.start, sp.end, "unknown".to_string())],
                            true,
                        ));
                    }
                } else if decl.type_annotation.is_none()
                    && let Some(b) = decl.id.get_binding_identifier()
                {
                    let ins = b.span.end;
                    if valid_after_edits(ctx.path, ctx.text, &[(ins, ins, ": unknown")]) {
                        out.push(single_file_cand(
                            finding.index,
                            vec![finding.index],
                            1,
                            true,
                            "annotate-any-source-unknown",
                            format!("Annotate `{}` as `unknown`", b.name),
                            ctx.file,
                            vec![(ins, ins, ": unknown".to_string())],
                            true,
                        ));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Rule 8: `weak-boundary-type` (`{}`, `Object`, `Function`, `Record<string, any>`).
fn fix_weak_boundary_type(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::TSTypeLiteral(_) | AstKind::TSTypeReference(_) | AstKind::TSUnionType(_))
    }) else {
        return;
    };
    let Some((weak_span, kind)) = locate_weak_type_part(semantic.nodes().kind(node_id)) else {
        return;
    };
    let replacements: &[(&str, &str)] = match kind {
        "{}" => &[("Record<string, unknown>", "Replace `{}` with `Record<string, unknown>`"), ("unknown", "Replace `{}` with `unknown`")],
        "Object" => &[
            ("Record<string, unknown>", "Replace `Object` with `Record<string, unknown>`"),
            ("unknown", "Replace `Object` with `unknown`"),
        ],
        "Function" => &[
            ("(...args: unknown[]) => unknown", "Replace `Function` with `(...args: unknown[]) => unknown`"),
            ("(...args: never[]) => unknown", "Replace `Function` with `(...args: never[]) => unknown`"),
        ],
        "Record<string, any>" => &[("Record<string, unknown>", "Replace `Record<string, any>` with `Record<string, unknown>`")],
        _ => return,
    };
    for (rank, &(rep, step)) in replacements.iter().enumerate() {
        if valid_after_edits(ctx.path, ctx.text, &[(weak_span.start, weak_span.end, rep)]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                rank as u8,
                true,
                "tighten-weak-boundary-type",
                step.to_string(),
                ctx.file,
                vec![(weak_span.start, weak_span.end, rep.to_string())],
                true,
            ));
        }
    }
}

fn locate_weak_type_part(kind: AstKind<'_>) -> Option<(OxcSpan, &'static str)> {
    match kind {
        AstKind::TSTypeLiteral(lit) if lit.members.is_empty() => Some((lit.span, "{}")),
        AstKind::TSTypeReference(r) => weak_ref_part(r),
        AstKind::TSUnionType(u) => {
            for t in &u.types {
                match t {
                    TSType::TSTypeLiteral(lit) if lit.members.is_empty() => return Some((lit.span, "{}")),
                    TSType::TSTypeReference(r) => {
                        if let Some(found) = weak_ref_part(r) {
                            return Some(found);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        _ => None,
    }
}

fn weak_ref_part(r: &oxc_ast::ast::TSTypeReference<'_>) -> Option<(OxcSpan, &'static str)> {
    let TSTypeName::IdentifierReference(name) = &r.type_name else { return None };
    match name.name.as_str() {
        "Function" => Some((r.span, "Function")),
        "Object" => Some((r.span, "Object")),
        "Record" => {
            let args = r.type_arguments.as_ref().map(|a| a.params.as_slice());
            matches!(args, Some([TSType::TSStringKeyword(_), TSType::TSAnyKeyword(_)])).then_some((r.span, "Record<string, any>"))
        }
        _ => None,
    }
}

/// Rule 9: `ts-ignore` (Variant 1: delete stale directive; Variant 2: upgrade `@ts-ignore` -> `@ts-expect-error -- <reason>`).
fn fix_ts_ignore(ctx: &FileTypeContext<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let (start, end) = (finding.start as usize, finding.end as usize);
    let Some(comment_text) = ctx.text.get(start..end) else { return };

    // Variant 1 (rank 0): Speculatively delete the directive comment (proves it was stale via `tsrs`).
    let (ds, de) = comment_deletion_bounds(ctx.text, start, end);
    if valid_after_edits(ctx.path, ctx.text, &[(ds as u32, de as u32, "")]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "delete-stale-ts-ignore",
            "Delete stale TypeScript suppression comment".to_string(),
            ctx.file,
            vec![(ds as u32, de as u32, String::new())],
            false,
        ));
    }

    // Variant 2 (rank 1): Upgrade `@ts-ignore` -> `@ts-expect-error` (with a reason so `ts-ignore` clears!).
    if let Some(pos) = comment_text.find("@ts-ignore") {
        let before = &comment_text[..pos];
        let after = &comment_text[pos + "@ts-ignore".len()..];
        let upgraded = if comment_text.starts_with("/*") {
            let inner_after = after.strip_suffix("*/").unwrap_or(after);
            let reason = inner_after.trim_start_matches(|c: char| c.is_whitespace() || c == '-' || c == ':' || c == '*').trim();
            if reason.is_empty() {
                format!("{before}@ts-expect-error -- enforced by TypeScript */")
            } else {
                format!("{before}@ts-expect-error{after}")
            }
        } else {
            let reason = after.trim_start_matches(|c: char| c.is_whitespace() || c == '-' || c == ':' || c == '*').trim();
            if reason.is_empty() {
                format!("{before}@ts-expect-error -- enforced by TypeScript")
            } else {
                format!("{before}@ts-expect-error{after}")
            }
        };
        if valid_after_edits(ctx.path, ctx.text, &[(finding.start, finding.end, upgraded.as_str())]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                1,
                true,
                "upgrade-ts-ignore-to-expect-error",
                "Upgrade `@ts-ignore` to `@ts-expect-error`".to_string(),
                ctx.file,
                vec![(finding.start, finding.end, upgraded)],
                false,
            ));
        }
    } else if let Some(pos) = comment_text.find("@ts-expect-error") {
        // Bare `@ts-expect-error` with no reason: attach reason if next line truly has a TS error (else Variant 1 wins).
        let before = &comment_text[..pos];
        let upgraded = if comment_text.starts_with("/*") {
            format!("{before}@ts-expect-error -- enforced by TypeScript */")
        } else {
            format!("{before}@ts-expect-error -- enforced by TypeScript")
        };
        if valid_after_edits(ctx.path, ctx.text, &[(finding.start, finding.end, upgraded.as_str())]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                1,
                true,
                "annotate-ts-expect-error-reason",
                "Add reason to `@ts-expect-error` directive".to_string(),
                ctx.file,
                vec![(finding.start, finding.end, upgraded)],
                false,
            ));
        }
    }
}

/// Rule 10: `single-use-type-parameter`.
fn fix_single_use_type_parameter(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(tp_node) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSTypeParameter(_)))
        .or_else(|| find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSTypeParameter(_))))
    else {
        return;
    };
    let AstKind::TSTypeParameter(tp) = semantic.nodes().kind(tp_node) else { return };
    let tp_name = tp.name.name.as_str();
    let replacement = tp
        .constraint
        .as_ref()
        .map(|c| ctx.text[c.span().start as usize..c.span().end as usize].trim().to_string())
        .or_else(|| tp.default.as_ref().map(|d| ctx.text[d.span().start as usize..d.span().end as usize].trim().to_string()))
        .unwrap_or_else(|| "unknown".to_string());
    let needs_parens_in_array = replacement.contains('|') || replacement.contains('&') || replacement.contains("=>");

    let list_id = semantic.nodes().parent_id(tp_node);
    let AstKind::TSTypeParameterDeclaration(decl_list) = semantic.nodes().kind(list_id) else {
        return;
    };
    let owner_id = semantic.nodes().parent_id(list_id);
    let owner_span = semantic.nodes().kind(owner_id).span();

    let Some(tp_idx) = decl_list.params.iter().position(|p| p.span == tp.span) else { return };
    let mut edits: Vec<(u32, u32, String)> = Vec::new();
    // 1. Delete the type parameter (or entire `<T>` if sole parameter).
    let (del_s, del_e) = remove_from_type_param_list(decl_list, tp_idx);
    edits.push((del_s, del_e, String::new()));

    // 2. Substitute all references to `tp_name` inside `owner_span` outside `decl_list`.
    for node in semantic.nodes().iter() {
        let AstKind::TSTypeReference(tr) = node.kind() else { continue };
        let sp = tr.span;
        if sp.start < owner_span.start || sp.end > owner_span.end || (sp.start >= decl_list.span.start && sp.end <= decl_list.span.end) {
            continue;
        }
        if let TSTypeName::IdentifierReference(id) = &tr.type_name
            && id.name == tp_name
            && tr.type_arguments.is_none()
        {
            // Skip if shadowed by an inner generic with the same parameter name.
            if shadowed_by_inner_type_param(semantic, node.id(), owner_id, tp_name) {
                continue;
            }
            let parent_kind = semantic.nodes().parent_kind(node.id());
            let rep = if needs_parens_in_array && matches!(parent_kind, AstKind::TSArrayType(_) | AstKind::TSTypeOperator(_)) {
                format!("({replacement})")
            } else {
                replacement.clone()
            };
            edits.push((sp.start, sp.end, rep));
        }
    }

    dedup_non_overlapping(&mut edits);
    let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    if valid_after_edits(ctx.path, ctx.text, &check) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "inline-single-use-type-param",
            format!("Replace single-use type parameter `{tp_name}` with `{replacement}`"),
            ctx.file,
            edits,
            false,
        ));
    }
}

/// Rule 11: `in-narrowing` (`'prop' in obj` -> `obj.prop !== undefined` or `Object.hasOwn(obj, 'prop')`).
fn fix_in_narrowing(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::BinaryExpression(_))) else {
        return;
    };
    let AstKind::BinaryExpression(bin) = semantic.nodes().kind(node_id) else { return };
    if !bin.operator.is_in() {
        return;
    }
    let Expression::StringLiteral(prop_lit) = bin.left.get_inner_expression() else { return };
    let Some(prop) = prop_lit.value.as_str() else { return };
    let obj_span = bin.right.span();
    let obj_text = ctx.text[obj_span.start as usize..obj_span.end as usize].trim();
    let prop_access = if is_valid_js_ident(prop) { format!("{obj_text}.{prop}") } else { format!("{obj_text}['{prop}']") };

    // Handle negated `!('prop' in obj)` cleanly when directly wrapped in unary `!`.
    let (target_span, negated) = match negated_parent_span(semantic, node_id) {
        Some(neg_span) => (neg_span, true),
        None => (bin.span, false),
    };

    // Variant 1 (rank 0): `obj.prop !== undefined` (or `=== undefined` when negated).
    let op = if negated { "===" } else { "!==" };
    let v1 = format!("{prop_access} {op} undefined");
    if valid_after_edits(ctx.path, ctx.text, &[(target_span.start, target_span.end, v1.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "in-to-undefined-check",
            format!("Rewrite `'{prop}' in {obj_text}` to `{v1}`"),
            ctx.file,
            vec![(target_span.start, target_span.end, v1)],
            false,
        ));
    }

    // Variant 2 (rank 1): `Object.hasOwn(obj, 'prop')` when `tsrs` rejects property access on union.
    let prefix = if negated { "!" } else { "" };
    if ctx.supports_object_has_own {
        let v2 = format!("{prefix}Object.hasOwn({obj_text}, '{prop}')");
        if valid_after_edits(ctx.path, ctx.text, &[(target_span.start, target_span.end, v2.as_str())]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                1,
                true,
                "in-to-object-has-own",
                format!("Rewrite `'{prop}' in {obj_text}` to `{v2}`"),
                ctx.file,
                vec![(target_span.start, target_span.end, v2)],
                false,
            ));
        }
    }
    let v3 = format!("{prefix}Object.prototype.hasOwnProperty.call({obj_text}, '{prop}')");
    if valid_after_edits(ctx.path, ctx.text, &[(target_span.start, target_span.end, v3.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            2,
            true,
            "in-to-has-own-property",
            format!("Rewrite `'{prop}' in {obj_text}` to `{v3}`"),
            ctx.file,
            vec![(target_span.start, target_span.end, v3)],
            false,
        ));
    }
}

/// Rule 12: `unnecessary-type-arguments`.
fn fix_unnecessary_type_arguments(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(inst_id) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSTypeParameterInstantiation(_)))
        .or_else(|| find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSTypeParameterInstantiation(_))))
    else {
        return;
    };
    let AstKind::TSTypeParameterInstantiation(inst) = semantic.nodes().kind(inst_id) else {
        return;
    };
    let (del_s, del_e) = if finding.start == inst.span.start && finding.end == inst.span.end || inst.params.len() == 1 {
        (inst.span.start, inst.span.end)
    } else if let Some(idx) = inst.params.iter().position(|p| p.span().start <= finding.start && finding.end <= p.span().end) {
        if idx == 0 {
            (inst.span.start, inst.span.end)
        } else {
            // Strip from the comma after `params[idx - 1]` through the end of the last arg (trailing defaults).
            let prev_end = inst.params[idx - 1].span().end;
            let last_end = inst.params.last().expect("non-empty").span().end;
            (prev_end, last_end)
        }
    } else {
        (inst.span.start, inst.span.end)
    };
    if valid_after_edits(ctx.path, ctx.text, &[(del_s, del_e, "")]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "strip-unnecessary-type-arguments",
            "Remove redundant explicit type arguments".to_string(),
            ctx.file,
            vec![(del_s, del_e, String::new())],
            false,
        ));
    }
}

/// Rule 13: `mutable-private-field` (`private foo: T` -> `private readonly foo: T`, `#foo: T` -> `readonly #foo: T`).
fn fix_mutable_private_field(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::PropertyDefinition(_) | AstKind::FormalParameter(_))
    }) else {
        return;
    };
    let insert_at = match semantic.nodes().kind(node_id) {
        AstKind::PropertyDefinition(prop) if !prop.readonly => {
            let before = &ctx.text[prop.span.start as usize..prop.key.span().start as usize];
            if before.trim_end().ends_with('[') {
                before.rfind('[').map(|rel| prop.span.start + rel as u32)
            } else {
                Some(prop.key.span().start)
            }
        }
        AstKind::FormalParameter(param) if !param.readonly && param.accessibility.is_some() => Some(param.pattern.span().start),
        _ => None,
    };
    let Some(ins) = insert_at else { return };
    if valid_after_edits(ctx.path, ctx.text, &[(ins, ins, "readonly ")]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "add-readonly-private-field",
            "Mark never-reassigned private field `readonly`".to_string(),
            ctx.file,
            vec![(ins, ins, "readonly ".to_string())],
            false,
        ));
    }
}

// ---------------------------------------------------------------------------
// Remaining 20 S3 rule synthesizers (Rules 14-30)
// ---------------------------------------------------------------------------

/// Rule 14: `unsafe-type-assertion` (strip, `satisfies`, or runtime `typeof`/`instanceof`/`Array.isArray` guard).
fn fix_unsafe_type_assertion(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) =
        find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)))
    else {
        return;
    };
    let (full_span, expr, ty) = match semantic.nodes().kind(node_id) {
        AstKind::TSAsExpression(e) => (e.span, &e.expression, &e.type_annotation),
        AstKind::TSTypeAssertion(e) => (e.span, &e.expression, &e.type_annotation),
        _ => return,
    };
    // Variant 1 (rank 0): Speculative strip.
    if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, expr)
        && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
    {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "strip-unsafe-assertion",
            "Remove unsafe type assertion".to_string(),
            ctx.file,
            vec![(s, e, rep)],
            false,
        ));
    }
    // Variant 2 (rank 1): `satisfies T` on literals.
    emit_satisfies_variant(ctx, finding, full_span, expr, ty, out);

    // Variant 3 (rank 2): Insert runtime `typeof`/`instanceof`/`Array.isArray` guard before enclosing statement.
    let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);
    if fn_hint.is_none_or(|f| f.can_throw || f.asserts)
        && let Expression::Identifier(id) = expr.get_inner_expression()
        && !inside_short_circuit_rhs(semantic, node_id)
        && let Some((_, stmt_span, _)) = find_enclosing_block_statement(semantic, node_id)
        && let Some(check_cond) = runtime_check_for_type(id.name.as_str(), ty, ctx.text)
        && let Some((us, ue, urep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, expr)
    {
        let semi = if has_semicolons(ctx.text) { ";" } else { "" };
        let nl = newline(ctx.text);
        let indent = line_indent(ctx.text, stmt_span.start as usize);
        let ty_text = ctx.text[ty.span().start as usize..ty.span().end as usize].trim();
        let guard = match ctx.assert_hint {
            Some(ah) if contains_ident(ctx.text, &ah.name) => format!("{indent}{}({check_cond}){semi}{nl}", ah.name),
            _ => format!("{indent}if (!({check_cond})) throw new TypeError('Expected {ty_text}'){semi}{nl}"),
        };
        let insert_at = line_start(ctx.text, stmt_span.start as usize) as u32;
        if insert_at <= us {
            let prefix = &ctx.text[insert_at as usize..us as usize];
            let combined = format!("{guard}{prefix}{urep}");
            if valid_after_edits(ctx.path, ctx.text, &[(insert_at, ue, combined.as_str())]) {
                out.push(single_file_cand(
                    finding.index,
                    vec![finding.index],
                    2,
                    true,
                    "guard-unsafe-assertion",
                    format!("Validate `{}` as `{ty_text}` at runtime instead of casting", id.name),
                    ctx.file,
                    vec![(insert_at, ue, combined)],
                    false,
                ));
            }
        }
    }
}

/// Rule 15: `unvalidated-parse` (`JSON.parse(s) as T` -> `unknown` or runtime validator guard).
fn fix_unvalidated_parse(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) =
        find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_)))
    else {
        return;
    };
    let (expr, ty) = match semantic.nodes().kind(node_id) {
        AstKind::TSAsExpression(e) => (&e.expression, &e.type_annotation),
        AstKind::TSTypeAssertion(e) => (&e.expression, &e.type_annotation),
        _ => return,
    };
    let expr_text = ctx.text[expr.span().start as usize..expr.span().end as usize].trim();
    let ty_text = ctx.text[ty.span().start as usize..ty.span().end as usize].trim();
    let semi = if has_semicolons(ctx.text) { ";" } else { "" };
    let nl = newline(ctx.text);

    // Variant 1 (rank 0): If inside `const x = JSON.parse(s) as T`, replace with `const x: unknown = JSON.parse(s)` when callers narrow!
    let parent_id = semantic.nodes().parent_id(node_id);
    if let AstKind::VariableDeclarator(decl) = semantic.nodes().kind(parent_id)
        && let Some(ident) = decl.id.get_binding_identifier()
        && decl.type_annotation.is_none()
        && let Some((us, ue, urep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, expr)
    {
        let mut edits = vec![(ident.span.end, ident.span.end, ": unknown".to_string()), (us, ue, urep)];
        dedup_non_overlapping(&mut edits);
        let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        if valid_after_edits(ctx.path, ctx.text, &check) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "unvalidated-parse-to-unknown",
                format!("Type `{}` as `unknown` instead of casting parsed input", ident.name),
                ctx.file,
                edits,
                false,
            ));
        }

        // Variant 2 (rank 1): `const x: unknown = JSON.parse(s); if (!check) throw new TypeError(...)` (when function can throw).
        let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);
        if fn_hint.is_none_or(|f| f.can_throw || f.asserts)
            && let Some((_, stmt_span, _)) = find_enclosing_block_statement(semantic, node_id)
        {
            let indent = line_indent(ctx.text, stmt_span.start as usize);
            if let Some(cond) = runtime_check_for_type(ident.name.as_str(), ty, ctx.text) {
                let stmt_text = format!(
                    "const {}: unknown = {expr_text}{semi}{nl}{indent}if (!({cond})) throw new TypeError('Invalid {ty_text}'){semi}",
                    ident.name
                );
                if valid_after_edits(ctx.path, ctx.text, &[(stmt_span.start, stmt_span.end, stmt_text.as_str())]) {
                    out.push(single_file_cand(
                        finding.index,
                        vec![finding.index],
                        1,
                        true,
                        "unvalidated-parse-runtime-guard",
                        format!("Validate parsed `{}` as `{ty_text}` at runtime", ident.name),
                        ctx.file,
                        vec![(stmt_span.start, stmt_span.end, stmt_text)],
                        false,
                    ));
                }
            } else if let Some((helper_name, helper_code)) = synthesize_shape_validator_for_type(semantic, ctx.text, ty) {
                let insert_at = header_insert_offset(ctx.text) as u32;
                let stmt_text = format!(
                    "const {}: unknown = {expr_text}{semi}{nl}{indent}if (!{helper_name}({})) throw new TypeError('Invalid {ty_text}'){semi}",
                    ident.name, ident.name
                );
                let mut edits = vec![(insert_at, insert_at, format!("{nl}{helper_code}{nl}")), (stmt_span.start, stmt_span.end, stmt_text)];
                dedup_non_overlapping(&mut edits);
                let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
                if valid_after_edits(ctx.path, ctx.text, &check) {
                    out.push(single_file_cand(
                        finding.index,
                        vec![finding.index],
                        1,
                        true,
                        "unvalidated-parse-shape-guard",
                        format!("Validate parsed `{}` with `{helper_name}` type guard", ident.name),
                        ctx.file,
                        edits,
                        false,
                    ));
                }
            }
        }
    } else if let Some((us, ue, urep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, expr)
        && valid_after_edits(ctx.path, ctx.text, &[(us, ue, urep.as_str())])
    {
        // Bare expression `return JSON.parse(s) as T`: speculative strip when caller accepts it.
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "unvalidated-parse-strip",
            "Remove unchecked cast on parsed value".to_string(),
            ctx.file,
            vec![(us, ue, urep)],
            false,
        ));
    }
}

/// Rules 16 & 17: `redundant-type-constituent` and `duplicate-type-constituent`.
fn fix_redundant_or_duplicate_constituent(
    ctx: &FileTypeContext<'_>,
    semantic: &Semantic<'_>,
    finding: &TypeFinding,
    out: &mut Vec<TypeCandidate>,
) {
    let Some(container_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::TSUnionType(_) | AstKind::TSIntersectionType(_))
    }) else {
        return;
    };
    let (types, is_union): (&[TSType<'_>], bool) = match semantic.nodes().kind(container_id) {
        AstKind::TSUnionType(u) => (&u.types, true),
        AstKind::TSIntersectionType(i) => (&i.types, false),
        _ => return,
    };
    if types.len() < 2 {
        return;
    }
    // Case A: Finding points directly to one redundant/duplicate constituent.
    if let Some(idx) = types.iter().position(|t| t.span().start <= finding.start && finding.end <= t.span().end)
        && !(finding.start == semantic.nodes().kind(container_id).span().start
            && finding.end == semantic.nodes().kind(container_id).span().end)
    {
        let (del_s, del_e) =
            if idx == 0 { (types[0].span().start, types[1].span().start) } else { (types[idx - 1].span().end, types[idx].span().end) };
        if valid_after_edits(ctx.path, ctx.text, &[(del_s, del_e, "")]) {
            let dropped = ctx.text[types[idx].span().start as usize..types[idx].span().end as usize].trim();
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "remove-redundant-type-constituent",
                format!("Remove redundant type constituent `{dropped}`"),
                ctx.file,
                vec![(del_s, del_e, String::new())],
                false,
            ));
            return;
        }
    }
    // Case B: Finding spans the whole union/intersection -> simplify duplicates & absorbing/identity members.
    let mut kept: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for t in types {
        let raw = ctx.text[t.span().start as usize..t.span().end as usize].trim();
        let norm: String = raw.chars().filter(|c| !c.is_whitespace()).collect();
        if is_union && norm == "any" {
            kept = vec!["any".to_string()];
            break;
        }
        if is_union && norm == "unknown" {
            kept = vec!["unknown".to_string()];
            break;
        }
        if !is_union && norm == "never" {
            kept = vec!["never".to_string()];
            break;
        }
        if (is_union && norm == "never") || (!is_union && norm == "unknown") {
            continue;
        }
        if seen.insert(norm) {
            kept.push(raw.to_string());
        }
    }
    if kept.is_empty() {
        kept.push(if is_union { "never" } else { "unknown" }.to_string());
    }
    let sep = if is_union { " | " } else { " & " };
    let simplified = kept.join(sep);
    let container_span = semantic.nodes().kind(container_id).span();
    if valid_after_edits(ctx.path, ctx.text, &[(container_span.start, container_span.end, simplified.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "simplify-type-constituents",
            format!("Simplify type to `{simplified}`"),
            ctx.file,
            vec![(container_span.start, container_span.end, simplified)],
            false,
        ));
    }
}

/// Rule 18: `generated-empty-object-type` (`{}` or `Omit<...>` resolving to `{}` -> `Record<string, unknown>` / `object` / `unknown`).
fn fix_empty_object_type(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::TSTypeLiteral(_) | AstKind::TSTypeReference(_) | AstKind::TSMappedType(_))
    }) else {
        return;
    };
    let span = match semantic.nodes().kind(node_id) {
        AstKind::TSTypeLiteral(lit) if lit.members.is_empty() => lit.span,
        AstKind::TSTypeReference(r) => r.span,
        AstKind::TSMappedType(m) => m.span,
        _ => return,
    };
    let in_constraint = matches!(semantic.nodes().parent_kind(node_id), AstKind::TSTypeParameter(_));
    let choices: &[(&str, &str)] = if in_constraint {
        &[
            ("object", "Replace empty-object constraint with `object`"),
            ("Record<string, unknown>", "Replace empty-object type with `Record<string, unknown>`"),
        ]
    } else {
        &[
            ("Record<string, unknown>", "Replace generated empty-object type with `Record<string, unknown>`"),
            ("object", "Replace generated empty-object type with `object`"),
            ("unknown", "Replace generated empty-object type with `unknown`"),
        ]
    };
    for (rank, &(rep, step)) in choices.iter().enumerate() {
        if valid_after_edits(ctx.path, ctx.text, &[(span.start, span.end, rep)]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                rank as u8,
                true,
                "replace-empty-object-type",
                step.to_string(),
                ctx.file,
                vec![(span.start, span.end, rep.to_string())],
                false,
            ));
        }
    }
}

/// Rule 19: `reduce-initializer-cast` (`.reduce(fn, [] as T[])` -> `.reduce<T[]>(fn, [])`).
fn fix_reduce_initializer_cast(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(call_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::CallExpression(c) if matches!(
            c.callee.get_inner_expression(),
            Expression::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "reduce" | "reduceRight")
        ))
    }) else {
        return;
    };
    let AstKind::CallExpression(call) = semantic.nodes().kind(call_id) else { return };
    if call.type_arguments.is_some() || call.arguments.len() < 2 {
        return;
    }
    let Some(arg1) = call.arguments[1].as_expression() else { return };
    let (cast_span, init_expr, ty) = match arg1.without_parentheses() {
        Expression::TSAsExpression(e) => (arg1.span(), &e.expression, &e.type_annotation),
        Expression::TSTypeAssertion(e) => (arg1.span(), &e.expression, &e.type_annotation),
        _ => return,
    };
    let ty_text = ctx.text[ty.span().start as usize..ty.span().end as usize].trim();
    let init_text = ctx.text[init_expr.span().start as usize..init_expr.span().end as usize].trim();
    let insert_at = call.callee.span().end;
    let edits = vec![(insert_at, insert_at, format!("<{ty_text}>")), (cast_span.start, cast_span.end, init_text.to_string())];
    let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    if valid_after_edits(ctx.path, ctx.text, &check) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "reduce-cast-to-type-arg",
            format!("Move `.reduce` initializer cast to type argument `<{ty_text}>`"),
            ctx.file,
            edits,
            false,
        ));
    }
}

/// Rule 20: `non-null-asserted-chain-or-coalesce` (`a?.b!`, `(x ?? y)!`, `x! ?? y`).
fn fix_non_null_chain_or_coalesce(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(node_id) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSNonNullExpression(_))) else {
        return;
    };
    let AstKind::TSNonNullExpression(nn) = semantic.nodes().kind(node_id) else { return };

    // Case 1: `x! ?? y` (parent is `LogicalExpression(Coalesce)` with `nn` as left) -> drop `!`.
    if let AstKind::LogicalExpression(log) = semantic.nodes().parent_kind(node_id)
        && log.operator == LogicalOperator::Coalesce
        && log.left.without_parentheses().span() == nn.span
    {
        if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &nn.expression)
            && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
        {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "strip-non-null-before-coalesce",
                "Remove `!` before `??` so the fallback handles nullish values".to_string(),
                ctx.file,
                vec![(s, e, rep)],
                false,
            ));
        }
        return;
    }

    // Case 2: `(x ?? y)!` -> strip `!` to `x ?? y`.
    if let Expression::LogicalExpression(log) = nn.expression.without_parentheses()
        && log.operator == LogicalOperator::Coalesce
    {
        if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &nn.expression)
            && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
        {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "strip-non-null-on-coalesce",
                "Remove `!` on nullish coalescing expression".to_string(),
                ctx.file,
                vec![(s, e, rep)],
                false,
            ));
        }
        return;
    }

    // Case 3: `a?.b!` or `(a?.b)!` ->
    // Variant 1 (rank 0): drop both `?.` and `!` (`a.b`) if `tsrs` proves `a` non-null.
    let target_span = if matches!(semantic.nodes().parent_kind(node_id), AstKind::ChainExpression(_)) {
        semantic.nodes().parent_kind(node_id).span()
    } else {
        nn.span
    };
    let inner_text = ctx.text[nn.expression.span().start as usize..nn.expression.span().end as usize].trim();
    let stripped_parens = inner_text.strip_prefix('(').and_then(|s| s.strip_suffix(')')).unwrap_or(inner_text);
    let direct = stripped_parens.replace("?.[", "[").replace("?.(", "(").replace("?.", ".");
    if direct != stripped_parens && valid_after_edits(ctx.path, ctx.text, &[(target_span.start, target_span.end, direct.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "drop-optional-and-non-null",
            format!("Replace optional non-null chain with direct `{direct}`"),
            ctx.file,
            vec![(target_span.start, target_span.end, direct.clone())],
            false,
        ));
    }
    // Variant 2 (rank 1): strip `!` only -> `a?.b` (when downstream accepts `undefined`).
    if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node_id, &nn.expression)
        && valid_after_edits(ctx.path, ctx.text, &[(s, e, rep.as_str())])
    {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            1,
            true,
            "strip-non-null-on-chain",
            "Remove `!` from optional chain so `undefined` propagates safely".to_string(),
            ctx.file,
            vec![(s, e, rep)],
            false,
        ));
    }
    // Variant 3 (rank 2): guard root object before statement + use direct `a.b` when function can throw.
    let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);
    if fn_hint.is_none_or(|f| f.can_throw || f.asserts)
        && !inside_short_circuit_rhs(semantic, node_id)
        && let Some(root_ident) = chain_root_ident(&nn.expression)
        && let Some((_, stmt_span, _)) = find_enclosing_block_statement(semantic, node_id)
    {
        let semi = if has_semicolons(ctx.text) { ";" } else { "" };
        let nl = newline(ctx.text);
        let indent = line_indent(ctx.text, stmt_span.start as usize);
        let guard = match ctx.assert_hint {
            Some(ah) if contains_ident(ctx.text, &ah.name) => format!("{indent}{}({root_ident} != null){semi}{nl}", ah.name),
            _ => format!("{indent}if ({root_ident} == null) throw new Error('Expected {root_ident} to be defined'){semi}{nl}"),
        };
        let insert_at = line_start(ctx.text, stmt_span.start as usize) as u32;
        if insert_at <= target_span.start {
            let prefix = &ctx.text[insert_at as usize..target_span.start as usize];
            let combined = format!("{guard}{prefix}{direct}");
            if valid_after_edits(ctx.path, ctx.text, &[(insert_at, target_span.end, combined.as_str())]) {
                out.push(single_file_cand(
                    finding.index,
                    vec![finding.index],
                    2,
                    true,
                    "guard-non-null-chain",
                    format!("Guard `{root_ident}` before dereferencing `{direct}`"),
                    ctx.file,
                    vec![(insert_at, target_span.end, combined)],
                    false,
                ));
            }
        }
    }
}

/// Rule 21: `cast-and-probe` (consolidate repeated `(x as Record<string, unknown>).a/.b` via `isRecord` type guard).
fn fix_cast_and_probe(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    if finding.witnesses.is_empty() {
        return;
    }
    // Group probe witness spans by the cast subject identifier `x`.
    let mut by_ident: BTreeMap<String, Vec<(NodeId, OxcSpan, String)>> = BTreeMap::new();
    for &(_, ws, we) in &finding.witnesses {
        let Some(probe_id) =
            find_node_at(semantic, ws, we, |k| matches!(k, AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_)))
        else {
            continue;
        };
        let (obj_expr, suffix_start, full_end) = match semantic.nodes().kind(probe_id) {
            AstKind::StaticMemberExpression(m) => (&m.object, m.object.span().end, m.span.end),
            AstKind::ComputedMemberExpression(m) => (&m.object, m.object.span().end, m.span.end),
            _ => continue,
        };
        let cast_inner = match obj_expr.without_parentheses() {
            Expression::TSAsExpression(a) => &a.expression,
            Expression::TSTypeAssertion(a) => &a.expression,
            _ => continue,
        };
        let Expression::Identifier(id) = cast_inner.get_inner_expression() else { continue };
        let suffix = ctx.text[suffix_start as usize..full_end as usize].to_string();
        by_ident.entry(id.name.as_str().to_string()).or_default().push((probe_id, OxcSpan::new(ws, we), suffix));
    }
    // Pick the dominant subject identifier with >= 2 probes.
    let Some((subject, probes)) = by_ident.into_iter().max_by_key(|(_, list)| list.len()) else {
        return;
    };
    if probes.len() < 2 {
        return;
    }
    // Ensure all probes lie inside a common enclosing block statement so one guard dominates them.
    let first_probe = probes[0].0;
    let Some((_, first_stmt_span, block_stmts)) = find_enclosing_block_statement(semantic, first_probe) else {
        return;
    };
    let block_end = block_stmts.last().map_or(first_stmt_span.end, |s| s.span().end);
    let dominated: Vec<_> = probes.into_iter().filter(|(_, sp, _)| sp.start >= first_stmt_span.start && sp.end <= block_end).collect();
    if dominated.len() < 2 {
        return;
    }

    let semi = if has_semicolons(ctx.text) { ";" } else { "" };
    let nl = newline(ctx.text);
    let indent = line_indent(ctx.text, first_stmt_span.start as usize);
    let used = BTreeSet::new();
    let guard_fn_name = fresh_ident(&used, ctx.text, "isRecord");
    let guard_fn = format!(
        "{nl}function {guard_fn_name}(value: unknown): value is Record<string, unknown> {{{nl}  return typeof value === 'object' && value !== null{semi}{nl}}}{nl}"
    );
    let header_at = header_insert_offset(ctx.text) as u32;
    let stmt_line_start = line_start(ctx.text, first_stmt_span.start as usize) as u32;

    // Collect constituent `type-assertion` / `double-cast` finding indices overlapped by these probes.
    let mut aims = vec![finding.index];
    for (_, sp, _) in &dominated {
        for other in ctx.findings {
            if matches!(other.rule, "type-assertion" | "double-cast" | "unsafe-type-assertion")
                && other.start >= sp.start
                && other.end <= sp.end
                && !aims.contains(&other.index)
            {
                aims.push(other.index);
            }
        }
    }

    // Variant 1 (rank 0): When function can throw/assert, guard with `if (!isRecord(x)) throw ...` and rewrite probes directly to `x.prop`!
    let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);
    if fn_hint.is_none_or(|f| f.can_throw || f.asserts) {
        let mut edits = vec![
            (header_at, header_at, guard_fn.clone()),
            (
                stmt_line_start,
                stmt_line_start,
                format!("{indent}if (!{guard_fn_name}({subject})) throw new TypeError('Expected object record'){semi}{nl}"),
            ),
        ];
        for (_, sp, suffix) in &dominated {
            edits.push((sp.start, sp.end, format!("{subject}{suffix}")));
        }
        dedup_non_overlapping(&mut edits);
        let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        if valid_after_edits(ctx.path, ctx.text, &check) {
            out.push(single_file_cand(
                finding.index,
                aims.clone(),
                0,
                true,
                "cast-and-probe-type-guard",
                format!("Guard `{subject}` once with `{guard_fn_name}` and remove {} repeated casts", dominated.len()),
                ctx.file,
                edits,
                false,
            ));
        }
    }

    // Variant 2 (rank 1): Behavior-preserving local binding `const <subject>Record = isRecord(x) ? x : undefined` + optional access.
    let local_name = fresh_ident(&used, ctx.text, &format!("{subject}Record"));
    let mut edits = vec![
        (header_at, header_at, guard_fn),
        (
            stmt_line_start,
            stmt_line_start,
            format!("{indent}const {local_name} = {guard_fn_name}({subject}) ? {subject} : undefined{semi}{nl}"),
        ),
    ];
    for (_, sp, suffix) in &dominated {
        let opt_suffix = if let Some(rest) = suffix.strip_prefix('.') {
            format!("?.{rest}")
        } else if let Some(rest) = suffix.strip_prefix('[') {
            format!("?.[{rest}")
        } else {
            suffix.clone()
        };
        edits.push((sp.start, sp.end, format!("{local_name}{opt_suffix}")));
    }
    dedup_non_overlapping(&mut edits);
    let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    if valid_after_edits(ctx.path, ctx.text, &check) {
        out.push(single_file_cand(
            finding.index,
            aims,
            1,
            true,
            "cast-and-probe-narrowed-local",
            format!("Narrow `{subject}` once with `{guard_fn_name}` into `{local_name}`"),
            ctx.file,
            edits,
            false,
        ));
    }
}

/// Rule 23: `unchecked-cast-helper` (`(x: unknown) => x as T` -> `(x: T) => x` or validated helper).
fn fix_unchecked_cast_helper(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(fn_id) =
        find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)))
    else {
        return;
    };
    let (params, ret_expr) = match semantic.nodes().kind(fn_id) {
        AstKind::Function(f) => (&f.params, f.body.as_ref().and_then(|b| single_return_expr(&b.statements))),
        AstKind::ArrowFunctionExpression(a) => (
            &a.params,
            match &a.body {
                ArrowFunctionBody::FunctionBody(b) => single_return_expr(&b.statements),
                other => other.as_expression(),
            },
        ),
        _ => return,
    };
    let Some(Expression::TSAsExpression(cast)) = ret_expr.map(Expression::without_parentheses) else {
        return;
    };
    let inner = peel_casts(&cast.expression);
    let Expression::Identifier(id) = inner.get_inner_expression() else { return };
    let Some(param) = params.items.iter().find(|p| p.pattern.get_binding_identifier().is_some_and(|b| b.name == id.name)) else {
        return;
    };
    let ty_text = ctx.text[cast.type_annotation.span().start as usize..cast.type_annotation.span().end as usize].trim();
    let fn_hint = enclosing_function_hint(ctx.functions, finding.start, finding.end);
    let extra_files: Vec<FileId> = fn_hint.map_or_else(Vec::new, |fh| fh.callsites.iter().map(|&(f, _, _)| f).collect());

    // Variant 1 (rank 0): Tighten parameter type to `T` and strip `as T` (when callers already hold `T`).
    let param_edit = match &param.type_annotation {
        Some(ann) => (ann.type_annotation.span().start, ann.type_annotation.span().end, ty_text.to_string()),
        None => {
            let b = param.pattern.get_binding_identifier().expect("checked");
            // Unparenthesized single arrow param `x => x as T` needs parens `(x: T) => x`.
            let needs_parens = matches!(semantic.nodes().kind(fn_id), AstKind::ArrowFunctionExpression(_))
                && params.items.len() == 1
                && !ctx.text[params.span.start as usize..params.span.end as usize].trim_start().starts_with('(');
            if needs_parens {
                (b.span.start, b.span.end, format!("({}: {ty_text})", b.name))
            } else {
                (b.span.end, b.span.end, format!(": {ty_text}"))
            }
        }
    };
    let mut edits = vec![param_edit, (cast.span.start, cast.span.end, id.name.as_str().to_string())];
    dedup_non_overlapping(&mut edits);
    let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    if valid_after_edits(ctx.path, ctx.text, &check) {
        out.push(TypeCandidate {
            group: finding.index,
            aims: vec![finding.index],
            rank: 0,
            needs_typecheck: true,
            cand: RewriteCandidate {
                strategy: "unwrap-unchecked-cast-helper",
                step: format!("Type parameter `{}` as `{ty_text}` and remove unchecked cast", id.name),
                edits: edits.into_iter().map(|(start, end, text)| TextReplacement { file: ctx.file, start, end, text }).collect(),
                text: None,
                cascading: false,
            },
            extra_check_files: extra_files,
        });
    }
}

/// Rules 24 & 25: `unsafe-enum-comparison` and `unsafe-enum-assignment`.
fn fix_unsafe_enum(
    ctx: &FileTypeContext<'_>,
    semantic: &Semantic<'_>,
    finding: &TypeFinding,
    accessible_enums: &BTreeMap<&str, &EnumInfo>,
    out: &mut Vec<TypeCandidate>,
) {
    if accessible_enums.is_empty() {
        return;
    }
    // Find raw string or numeric literal inside/at the finding span.
    let Some((lit_span, lit_val, preferred_enum)) = find_enum_literal_and_hint(semantic, ctx.text, finding) else {
        return;
    };
    let mut candidates: Vec<(&str, &str)> = Vec::new();
    if let Some(pref) = preferred_enum
        && let Some(info) = accessible_enums.get(pref.as_str())
    {
        for (member, val) in &info.members {
            if val == &lit_val {
                candidates.push((info.name.as_str(), member.as_str()));
            }
        }
    }
    if candidates.is_empty() {
        for info in accessible_enums.values() {
            for (member, val) in &info.members {
                if val == &lit_val {
                    candidates.push((info.name.as_str(), member.as_str()));
                }
            }
        }
    }
    // Emit up to 3 candidates (ordered deterministically) and let `tsrs` prove the exact enum member match!
    for (rank, (enum_name, member_name)) in candidates.into_iter().take(3).enumerate() {
        let rep = format!("{enum_name}.{member_name}");
        if valid_after_edits(ctx.path, ctx.text, &[(lit_span.start, lit_span.end, rep.as_str())]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                rank as u8,
                true,
                "replace-literal-with-enum-member",
                format!("Use enum member `{rep}` instead of raw literal"),
                ctx.file,
                vec![(lit_span.start, lit_span.end, rep)],
                false,
            ));
        }
    }
}

/// Rule 26: `useless-default-assignment` (`param: T = def` -> `param: T`, `{ a = 1 }` -> `{ a }`).
fn fix_useless_default_assignment(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    // Case A: `FormalParameter` with `initializer` (`x: number = 5`).
    if let Some(node_id) =
        find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::FormalParameter(p) if p.initializer.is_some()))
        && let AstKind::FormalParameter(param) = semantic.nodes().kind(node_id)
        && let Some(init) = &param.initializer
    {
        let left_end = param.type_annotation.as_ref().map_or(param.pattern.span().end, |a| a.span.end);
        let right_end = init.span().end;
        if left_end < right_end && valid_after_edits(ctx.path, ctx.text, &[(left_end, right_end, "")]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "drop-useless-default-param",
                "Remove unreachable default parameter initializer".to_string(),
                ctx.file,
                vec![(left_end, right_end, String::new())],
                false,
            ));
            return;
        }
    }
    // Case B: Destructuring `AssignmentPattern` (`{ a = 1 } = obj`, `[x = 0] = arr`).
    if let Some(node_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::AssignmentPattern(_)))
        && let AstKind::AssignmentPattern(ap) = semantic.nodes().kind(node_id)
    {
        let left_end = ap.left.span().end;
        let right_end = ap.right.span().end;
        if left_end < right_end && valid_after_edits(ctx.path, ctx.text, &[(left_end, right_end, "")]) {
            out.push(single_file_cand(
                finding.index,
                vec![finding.index],
                0,
                true,
                "drop-useless-default-destructure",
                "Remove unreachable default assignment in destructuring".to_string(),
                ctx.file,
                vec![(left_end, right_end, String::new())],
                false,
            ));
        }
    }
}

/// Rule 27: `incompatible-accessors` (widen setter parameter type to match getter return type).
fn fix_incompatible_accessors(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(class_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::Class(_))) else {
        return;
    };
    let AstKind::Class(class) = semantic.nodes().kind(class_id) else { return };
    // Find the getter or setter matching the finding span.
    let target_name = class.body.body.iter().find_map(|el| {
        let ClassElement::MethodDefinition(m) = el else { return None };
        if matches!(m.kind, MethodDefinitionKind::Get | MethodDefinitionKind::Set)
            && m.span.start <= finding.start
            && finding.end <= m.span.end
        {
            property_key_name(&m.key)
        } else {
            None
        }
    });
    let Some(prop_name) = target_name else { return };

    let mut getter_ty: Option<String> = None;
    let mut setter_param_span: Option<(OxcSpan, String)> = None;
    for el in &class.body.body {
        let ClassElement::MethodDefinition(m) = el else { continue };
        if property_key_name(&m.key).as_deref() != Some(prop_name.as_str()) {
            continue;
        }
        if m.kind == MethodDefinitionKind::Get
            && let Some(rt) = &m.value.return_type
        {
            let sp = rt.type_annotation.span();
            getter_ty = Some(ctx.text[sp.start as usize..sp.end as usize].trim().to_string());
        } else if m.kind == MethodDefinitionKind::Set
            && let Some(p) = m.value.params.items.first()
            && let Some(ann) = &p.type_annotation
        {
            let sp = ann.type_annotation.span();
            setter_param_span = Some((sp, ctx.text[sp.start as usize..sp.end as usize].trim().to_string()));
        }
    }
    let (Some(g_ty), Some((s_span, s_ty))) = (getter_ty, setter_param_span) else {
        return;
    };
    if g_ty == s_ty {
        return;
    }
    // Variant 1 (rank 0): Match setter parameter directly to getter return type `G`.
    if valid_after_edits(ctx.path, ctx.text, &[(s_span.start, s_span.end, g_ty.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "match-setter-to-getter-type",
            format!("Update setter `{prop_name}` parameter type to `{g_ty}`"),
            ctx.file,
            vec![(s_span.start, s_span.end, g_ty.clone())],
            false,
        ));
    }
    // Variant 2 (rank 1): Widen setter parameter to `S | G`.
    let widened = format!("{s_ty} | {g_ty}");
    if valid_after_edits(ctx.path, ctx.text, &[(s_span.start, s_span.end, widened.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            1,
            true,
            "widen-setter-type",
            format!("Widen setter `{prop_name}` parameter type to `{widened}`"),
            ctx.file,
            vec![(s_span.start, s_span.end, widened)],
            false,
        ));
    }
}

/// Rule 28: `mixed-enum` (normalize heterogeneous closed enum to consistent string enum).
fn fix_mixed_enum(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    if ctx.is_root {
        return;
    }
    let Some(enum_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::TSEnumDeclaration(_))) else {
        return;
    };
    let AstKind::TSEnumDeclaration(decl) = semantic.nodes().kind(enum_id) else { return };
    if decl.declare {
        return;
    }
    let mut edits = Vec::new();
    let mut next_num = 0i64;
    for member in &decl.body.members {
        match &member.initializer {
            Some(Expression::StringLiteral(_)) => {}
            Some(Expression::NumericLiteral(n)) => {
                let sp = n.span;
                let s = if n.value.fract() == 0.0 { format!("'{}'", n.value as i64) } else { format!("'{}'", n.value) };
                edits.push((sp.start, sp.end, s));
                next_num = n.value as i64 + 1;
            }
            None => {
                let ins = member.id.span().end;
                edits.push((ins, ins, format!(" = '{next_num}'")));
                next_num += 1;
            }
            _ => return,
        }
    }
    if edits.is_empty() {
        return;
    }
    dedup_non_overlapping(&mut edits);
    let check: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
    if valid_after_edits(ctx.path, ctx.text, &check) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "normalize-mixed-enum",
            format!("Normalize mixed enum `{}` members to string literals", decl.id.name),
            ctx.file,
            edits,
            false,
        ));
    }
}

/// Rule 29: `unchecked-rejection-parameter` (`.catch((err) => ...)` -> `.catch((err: unknown) => ...)`).
fn fix_unchecked_rejection_parameter(
    ctx: &FileTypeContext<'_>,
    semantic: &Semantic<'_>,
    finding: &TypeFinding,
    out: &mut Vec<TypeCandidate>,
) {
    let Some(param_id) = find_node_at(semantic, finding.start, finding.end, |k| matches!(k, AstKind::FormalParameter(_)))
        .or_else(|| find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::FormalParameter(_))))
    else {
        return;
    };
    let AstKind::FormalParameter(param) = semantic.nodes().kind(param_id) else { return };
    let edit = if let Some(ann) = &param.type_annotation {
        (ann.type_annotation.span().start, ann.type_annotation.span().end, "unknown".to_string())
    } else {
        let p_span = param.pattern.span();
        let params_id = semantic.nodes().parent_id(param_id);
        let unparenthesized_arrow = match semantic.nodes().kind(params_id) {
            AstKind::FormalParameters(fps) => {
                fps.items.len() == 1 && !ctx.text[fps.span.start as usize..fps.span.end as usize].trim_start().starts_with('(')
            }
            _ => false,
        };
        if unparenthesized_arrow {
            let raw = &ctx.text[p_span.start as usize..p_span.end as usize];
            (p_span.start, p_span.end, format!("({raw}: unknown)"))
        } else {
            (p_span.end, p_span.end, ": unknown".to_string())
        }
    };
    if valid_after_edits(ctx.path, ctx.text, &[(edit.0, edit.1, edit.2.as_str())]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "annotate-rejection-unknown",
            "Annotate promise rejection parameter as `unknown`".to_string(),
            ctx.file,
            vec![edit],
            false,
        ));
    }
}

/// Rule 30: `return-this-type` (replace class name return type on fluent method returning `this` with `: this`).
fn fix_return_this_type(ctx: &FileTypeContext<'_>, semantic: &Semantic<'_>, finding: &TypeFinding, out: &mut Vec<TypeCandidate>) {
    let Some(class_id) = find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::Class(_))) else {
        return;
    };
    let AstKind::Class(class) = semantic.nodes().kind(class_id) else { return };
    let Some(class_name) = class.id.as_ref().map(|id| id.name.as_str()) else { return };

    // Locate the `TSTypeReference` naming `class_name` at/inside the finding span (or the enclosing method's return type).
    let target_span = find_node_at(semantic, finding.start, finding.end, |k| {
        matches!(k, AstKind::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == class_name))
    })
    .map(|id| semantic.nodes().kind(id).span())
    .or_else(|| {
        let method_id = find_enclosing_node(semantic, finding.start, finding.end, |k| matches!(k, AstKind::MethodDefinition(_)))?;
        let AstKind::MethodDefinition(m) = semantic.nodes().kind(method_id) else { return None };
        let rt = m.value.return_type.as_ref()?;
        match &rt.type_annotation {
            TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == class_name) => {
                Some(r.span)
            }
            _ => None,
        }
    });
    let Some(sp) = target_span else { return };
    if valid_after_edits(ctx.path, ctx.text, &[(sp.start, sp.end, "this")]) {
        out.push(single_file_cand(
            finding.index,
            vec![finding.index],
            0,
            true,
            "return-this-type",
            format!("Replace fluent return type `{class_name}` with polymorphic `this`"),
            ctx.file,
            vec![(sp.start, sp.end, "this".to_string())],
            false,
        ));
    }
}

// ---------------------------------------------------------------------------
// Batched `tsrs` Semantic Diagnostic Oracle & Tournament Verification
// ---------------------------------------------------------------------------

type DiagCounts = BTreeMap<(i32, String), usize>;
type FileDiags = BTreeMap<FileId, DiagCounts>;

/// Maximum individual `tsrs` fallback trials per `seeds()` call to stay well inside latency budgets.
const MAX_INDIVIDUAL_CHECKS: usize = 64;

/// Verify all `TypeCandidate`s against `tsrs` semantic + syntactic diagnostics in batched passes.
/// Returns surviving `(aims, RewriteCandidate)` pairs ordered deterministically by `(group, rank)`.
pub fn verify_candidates_with_typechecker(
    program: &Program,
    mut candidates: Vec<TypeCandidate>,
    deadline: Option<Instant>,
) -> Vec<(Vec<usize>, RewriteCandidate)> {
    if candidates.is_empty() {
        return Vec::new();
    }
    candidates.sort_by_key(|c| (c.group, c.rank, c.cand.strategy));

    // Precompute direct importers for every file so cross-file breaks are caught by `tsrs`.
    let mut importers: Vec<Vec<FileId>> = vec![Vec::new(); program.files.len()];
    for from in 0..program.files.len() {
        for (_, to, _) in program.imports.of(from) {
            if !importers[to].contains(&from) {
                importers[to].push(from);
            }
        }
    }

    let (need_check, immediate): (Vec<TypeCandidate>, Vec<TypeCandidate>) = candidates.into_iter().partition(|c| c.needs_typecheck);
    let mut proved: Vec<(usize, u8, Vec<usize>, RewriteCandidate)> =
        immediate.into_iter().map(|c| (c.group, c.rank, c.aims, c.cand)).collect();

    if need_check.is_empty() {
        proved.sort_by_key(|(g, r, _, _)| (*g, *r));
        return proved.into_iter().map(|(_, _, aims, cand)| (aims, cand)).collect();
    }

    // Collect all TypeScript/script files that could be impacted across all candidates.
    let mut all_check_files: BTreeSet<FileId> = BTreeSet::new();
    let mut cand_check_files: Vec<Vec<FileId>> = Vec::with_capacity(need_check.len());
    for c in &need_check {
        let mut set = BTreeSet::new();
        for ed in &c.cand.edits {
            if is_typecheckable_file(program, ed.file) {
                set.insert(ed.file);
                for &imp in &importers[ed.file] {
                    if is_typecheckable_file(program, imp) && set.len() < 16 {
                        set.insert(imp);
                    }
                }
            }
        }
        for &ef in &c.extra_check_files {
            if is_typecheckable_file(program, ef) {
                set.insert(ef);
            }
        }
        all_check_files.extend(&set);
        cand_check_files.push(set.into_iter().collect());
    }

    let check_list: Vec<FileId> = all_check_files.into_iter().collect();
    if check_list.is_empty() {
        return proved.into_iter().map(|(_, _, aims, cand)| (aims, cand)).collect();
    }

    let Some(baseline) = run_tsrs_diagnostics(program, &BTreeMap::new(), &check_list) else {
        return proved.into_iter().map(|(_, _, aims, cand)| (aims, cand)).collect();
    };

    let mut solved_groups: BTreeSet<usize> = BTreeSet::new();
    let mut individual_checks = 0usize;
    let max_rank = need_check.iter().map(|c| c.rank).max().unwrap_or(0);

    for rank in 0..=max_rank {
        if deadline.is_some_and(|d| Instant::now() >= d) {
            break;
        }
        // Gather candidates at this rank whose group isn't already solved — EXCEPT keep tournament
        // runner-up (`assertion-to-satisfies`) even when rank 0 succeeded so Judge can compare both.
        let indices: Vec<usize> = (0..need_check.len())
            .filter(|&i| {
                let c = &need_check[i];
                c.rank == rank && (!solved_groups.contains(&c.group) || c.cand.strategy == "assertion-to-satisfies")
            })
            .collect();
        if indices.is_empty() {
            continue;
        }

        // Pack non-overlapping candidates into disjoint batches and prove each batch in one `tsrs` call.
        let batches = pack_disjoint_candidates(&indices, &need_check, &cand_check_files);
        for batch in batches {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                break;
            }
            verify_batch_or_bisect(
                program,
                &baseline,
                &need_check,
                &cand_check_files,
                &batch,
                deadline,
                &mut individual_checks,
                &mut solved_groups,
                &mut proved,
            );
        }
    }

    proved.sort_by_key(|(g, r, _, _)| (*g, *r));
    proved.into_iter().map(|(_, _, aims, cand)| (aims, cand)).collect()
}

#[allow(clippy::too_many_arguments)]
fn verify_batch_or_bisect(
    program: &Program,
    baseline: &FileDiags,
    candidates: &[TypeCandidate],
    cand_check_files: &[Vec<FileId>],
    batch: &[usize],
    deadline: Option<Instant>,
    individual_checks: &mut usize,
    solved_groups: &mut BTreeSet<usize>,
    proved: &mut Vec<(usize, u8, Vec<usize>, RewriteCandidate)>,
) {
    if batch.is_empty() || deadline.is_some_and(|d| Instant::now() >= d) {
        return;
    }
    if batch.len() == 1 {
        if *individual_checks >= MAX_INDIVIDUAL_CHECKS {
            return;
        }
        *individual_checks += 1;
    }
    let Some((overrides, check_files)) = build_batch_overlay(program, candidates, cand_check_files, batch) else {
        if batch.len() > 1 {
            let mid = batch.len() / 2;
            verify_batch_or_bisect(
                program,
                baseline,
                candidates,
                cand_check_files,
                &batch[..mid],
                deadline,
                individual_checks,
                solved_groups,
                proved,
            );
            verify_batch_or_bisect(
                program,
                baseline,
                candidates,
                cand_check_files,
                &batch[mid..],
                deadline,
                individual_checks,
                solved_groups,
                proved,
            );
        }
        return;
    };
    let Some(after) = run_tsrs_diagnostics(program, &overrides, &check_files) else {
        if batch.len() > 1 {
            let mid = batch.len() / 2;
            verify_batch_or_bisect(
                program,
                baseline,
                candidates,
                cand_check_files,
                &batch[..mid],
                deadline,
                individual_checks,
                solved_groups,
                proved,
            );
            verify_batch_or_bisect(
                program,
                baseline,
                candidates,
                cand_check_files,
                &batch[mid..],
                deadline,
                individual_checks,
                solved_groups,
                proved,
            );
        }
        return;
    };

    // Per-file credit: any candidate whose checked files ALL have zero new TS diagnostics is proved immediately!
    let mut failed_by_file: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
    for &idx in batch {
        let ok = cand_check_files[idx].iter().all(|f| !has_new_diagnostics(baseline.get(f), after.get(f)));
        if ok {
            let c = &candidates[idx];
            solved_groups.insert(c.group);
            proved.push((c.group, c.rank, c.aims.clone(), c.cand.clone()));
        } else if batch.len() > 1 {
            let primary_file = candidates[idx].cand.edits[0].file;
            failed_by_file.entry(primary_file).or_default().push(idx);
        }
    }

    // Bisect only within files that actually had a new diagnostic!
    for failed in failed_by_file.into_values() {
        if failed.len() == 1 {
            // Re-verify solo only if another candidate in the same batch shared a file with it.
            let idx = failed[0];
            let primary_file = candidates[idx].cand.edits[0].file;
            let shared_file = batch.iter().filter(|&&o| o != idx).any(|&o| {
                candidates[o].cand.edits.iter().any(|e| e.file == primary_file)
                    || cand_check_files[o].iter().any(|f| cand_check_files[idx].contains(f))
            });
            if shared_file {
                verify_batch_or_bisect(
                    program,
                    baseline,
                    candidates,
                    cand_check_files,
                    &[idx],
                    deadline,
                    individual_checks,
                    solved_groups,
                    proved,
                );
            }
        } else {
            let mid = failed.len() / 2;
            verify_batch_or_bisect(
                program,
                baseline,
                candidates,
                cand_check_files,
                &failed[..mid],
                deadline,
                individual_checks,
                solved_groups,
                proved,
            );
            verify_batch_or_bisect(
                program,
                baseline,
                candidates,
                cand_check_files,
                &failed[mid..],
                deadline,
                individual_checks,
                solved_groups,
                proved,
            );
        }
    }
}

fn pack_disjoint_candidates(indices: &[usize], candidates: &[TypeCandidate], cand_check_files: &[Vec<FileId>]) -> Vec<Vec<usize>> {
    let mut remaining: Vec<usize> = indices.to_vec();
    let mut batches = Vec::new();
    while !remaining.is_empty() {
        let mut batch = Vec::new();
        let mut next = Vec::new();
        let mut used_spans: BTreeMap<FileId, Vec<(u32, u32)>> = BTreeMap::new();
        let mut multi_file_touched: BTreeSet<FileId> = BTreeSet::new();
        for idx in remaining {
            let c = &candidates[idx];
            let is_multi = c.cand.edits.iter().map(|e| e.file).collect::<BTreeSet<_>>().len() > 1;
            let conflicts = c.cand.edits.iter().any(|e| {
                multi_file_touched.contains(&e.file)
                    || used_spans
                        .get(&e.file)
                        .is_some_and(|spans| spans.iter().any(|&(s, en)| (e.start < en && s < e.end) || (e.start == s && e.end == en)))
            }) || (is_multi
                && cand_check_files[idx].iter().any(|f| used_spans.contains_key(f) || multi_file_touched.contains(f)));
            if conflicts {
                next.push(idx);
            } else {
                for e in &c.cand.edits {
                    used_spans.entry(e.file).or_default().push((e.start, e.end));
                    if is_multi {
                        multi_file_touched.insert(e.file);
                    }
                }
                if is_multi {
                    multi_file_touched.extend(&cand_check_files[idx]);
                }
                batch.push(idx);
            }
        }
        if batch.is_empty() {
            // Safety fallback: never spin if an empty-span collision prevented packing.
            batch.push(next.remove(0));
        }
        batches.push(batch);
        remaining = next;
    }
    batches
}

fn build_batch_overlay(
    program: &Program,
    candidates: &[TypeCandidate],
    cand_check_files: &[Vec<FileId>],
    batch: &[usize],
) -> Option<(FileOverrides, Vec<FileId>)> {
    let mut edits_by_file: BTreeMap<FileId, Vec<(u32, u32, &str)>> = BTreeMap::new();
    let mut check_set: BTreeSet<FileId> = BTreeSet::new();
    for &idx in batch {
        for e in &candidates[idx].cand.edits {
            edits_by_file.entry(e.file).or_default().push((e.start, e.end, e.text.as_str()));
        }
        check_set.extend(&cand_check_files[idx]);
    }
    let mut overrides = BTreeMap::new();
    for (file, file_edits) in edits_by_file {
        let src = program.snapshot.text(&program.files[file].path)?;
        let edited = apply_edits(src, &file_edits)?;
        overrides.insert(file, Arc::<str>::from(edited));
    }
    Some((overrides, check_set.into_iter().collect()))
}

fn has_new_diagnostics(before: Option<&DiagCounts>, after: Option<&DiagCounts>) -> bool {
    let Some(after) = after else { return true };
    for (key, &after_n) in after {
        let before_n = before.and_then(|b| b.get(key)).copied().unwrap_or(0);
        if after_n > before_n {
            return true;
        }
    }
    false
}

fn run_tsrs_diagnostics(program: &Program, overrides: &BTreeMap<FileId, Arc<str>>, check_files: &[FileId]) -> Option<FileDiags> {
    if check_files.is_empty() {
        return Some(BTreeMap::new());
    }
    let mut files_map = (*typecheck::sources(program)).clone();
    for (&fid, text) in overrides {
        files_map.insert(program.files[fid].path.as_str().to_owned(), Arc::clone(text));
    }
    let empty_queries = BTreeMap::new();
    let req = Request {
        program,
        files: check_files.to_vec(),
        lint_only: false,
        disk_cache: false,
        checks: None,
        lint_files: None,
        queries: &empty_queries,
        snapshot_files: Arc::new(files_map),
    };
    let out = Mutex::new(BTreeMap::new());
    with_projects(req, None, |tsrs, sources, _| {
        tsrs.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, s)| s).collect();
        let ctx = TsContext::default();
        let per_source: Vec<Mutex<DiagCounts>> = sources.iter().map(|_| Mutex::default()).collect();
        let pooled = tsrs.for_each_checker_group(&ctx, &list, |checker, idx, sf| {
            let mut counts = per_source[idx].lock().unwrap_or_else(|e| e.into_inner());
            for diag in tsrs
                .get_syntactic_diagnostics(&ctx, Some(sf))
                .into_iter()
                .chain(tsrs.get_semantic_diagnostics_with_checker(&ctx, checker, sf))
            {
                if diag.file() == Some(sf) {
                    *counts.entry((diag.code(), diag.message_text().to_owned())).or_default() += 1;
                }
            }
        });
        if !pooled {
            return Err("checker pool unavailable".to_string());
        }
        let mut map = out.lock().unwrap_or_else(|e| e.into_inner());
        for ((file_id, _), counts) in sources.iter().zip(per_source) {
            map.insert(*file_id, counts.into_inner().unwrap_or_else(|e| e.into_inner()));
        }
        Ok(Answers::default())
    })
    .ok()?;
    Some(out.into_inner().unwrap_or_else(|e| e.into_inner()))
}

fn is_typecheckable_file(program: &Program, file: FileId) -> bool {
    let path = program.files[file].path.as_str();
    program.files[file].parsed && [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| path.ends_with(ext))
}

fn find_ts_node_at(sf: P<TsSourceFile>, start: u32, end: u32) -> Option<P<TsNode>> {
    let mut best: Option<(u32, P<TsNode>)> = None;
    fn walk(sf: P<TsSourceFile>, node: P<TsNode>, start: u32, end: u32, best: &mut Option<(u32, P<TsNode>)>) {
        let n_end = node.end().source_offset().unwrap_or(0);
        let n_pos = node.pos().source_offset().unwrap_or(0);
        if n_end < start || n_pos > end {
            return;
        }
        let tok_pos = tsrs_scanner::get_token_pos_of_node(node, sf, false);
        if tok_pos <= start && end <= n_end {
            let len = n_end.saturating_sub(tok_pos);
            if best.as_ref().is_none_or(|(b, _)| len <= *b) {
                *best = Some((len, node));
            }
        }
        node.for_each_child(&mut |child| {
            walk(sf, child, start, end, best);
            false
        });
    }
    walk(sf, sf.as_node(), start, end, &mut best);
    best.map(|(_, n)| n)
}

fn ts_type_to_syntax(checker: &mut TsChecker, t: P<TsType>, depth: u8) -> Option<String> {
    if depth > 2 {
        return None;
    }
    let flags = t.flags();
    if flags.intersects(TypeFlags::Any | TypeFlags::Unknown | TypeFlags::Never) {
        return None;
    }
    if flags.intersects(TypeFlags::Union) {
        let mut parts = BTreeSet::new();
        for &member in t.types() {
            parts.insert(ts_type_to_syntax(checker, member, depth + 1)?);
        }
        if parts.is_empty() || parts.len() > 4 {
            return None;
        }
        return Some(parts.into_iter().collect::<Vec<_>>().join(" | "));
    }
    if flags.intersects(TypeFlags::StringLike) {
        return Some("string".to_string());
    }
    if flags.intersects(TypeFlags::NumberLike) {
        return Some("number".to_string());
    }
    if flags.intersects(TypeFlags::BooleanLike) {
        return Some("boolean".to_string());
    }
    if flags.intersects(TypeFlags::BigIntLike) {
        return Some("bigint".to_string());
    }
    if flags.intersects(TypeFlags::ESSymbolLike) {
        return Some("symbol".to_string());
    }
    if flags.intersects(TypeFlags::Null) {
        return Some("null".to_string());
    }
    if flags.intersects(TypeFlags::Undefined | TypeFlags::Void) {
        return Some("undefined".to_string());
    }
    if checker.is_array_type(t) {
        return Some("unknown[]".to_string());
    }
    if flags.intersects(TypeFlags::Object) {
        let sym_name = t.symbol().map(|s| s.name());
        if let Some(name) = sym_name {
            if matches!(name, "Date" | "RegExp" | "Error" | "URL") {
                return Some(name.to_string());
            }
            if is_valid_type_ident(name) && !name.starts_with("__") {
                let obj_flags = t.object_flags() | t.target().map_or(ObjectFlags::empty(), |target| target.object_flags());
                if obj_flags.intersects(ObjectFlags::Interface | ObjectFlags::Class) {
                    return Some(name.to_string());
                }
            }
        }
        if [SignatureKind::Call].into_iter().any(|k| !checker.get_signatures_of_type(t, k).is_empty()) {
            return Some("(...args: unknown[]) => unknown".to_string());
        }
        let obj_flags = t.object_flags() | t.target().map_or(ObjectFlags::empty(), |target| target.object_flags());
        if obj_flags.intersects(ObjectFlags::Anonymous | ObjectFlags::ObjectLiteral) {
            return Some("Record<string, unknown>".to_string());
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Shared AST / Scope / Precedence / Validation Helpers
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn single_file_cand(
    group: usize,
    aims: Vec<usize>,
    rank: u8,
    needs_typecheck: bool,
    strategy: &'static str,
    step: String,
    file: FileId,
    edits: Vec<(u32, u32, String)>,
    cascading: bool,
) -> TypeCandidate {
    TypeCandidate {
        group,
        aims,
        rank,
        needs_typecheck,
        cand: RewriteCandidate {
            strategy,
            step,
            edits: edits.into_iter().map(|(start, end, text)| TextReplacement { file, start, end, text }).collect(),
            text: None,
            cascading,
        },
        extra_check_files: Vec::new(),
    }
}

fn find_node_at(semantic: &Semantic<'_>, start: u32, end: u32, pred: impl Fn(AstKind<'_>) -> bool) -> Option<NodeId> {
    let mut best: Option<(u32, NodeId)> = None;
    for node in semantic.nodes().iter() {
        let kind = node.kind();
        if !pred(kind) {
            continue;
        }
        let sp = kind.span();
        if sp.start == start && sp.end == end {
            return Some(node.id());
        }
        if sp.start <= start && end <= sp.end {
            let len = sp.end - sp.start;
            if best.is_none_or(|(b, _)| len < b) {
                best = Some((len, node.id()));
            }
        }
    }
    best.map(|(_, id)| id)
}

fn find_enclosing_node(semantic: &Semantic<'_>, start: u32, end: u32, pred: impl Fn(AstKind<'_>) -> bool) -> Option<NodeId> {
    let mut best: Option<(u32, NodeId)> = None;
    for node in semantic.nodes().iter() {
        let kind = node.kind();
        if !pred(kind) {
            continue;
        }
        let sp = kind.span();
        if sp.start <= start && end <= sp.end {
            let len = sp.end - sp.start;
            if best.is_none_or(|(b, _)| len < b) {
                best = Some((len, node.id()));
            }
        }
    }
    best.map(|(_, id)| id)
}

fn peel_casts<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr.without_parentheses() {
            Expression::TSAsExpression(e) => expr = &e.expression,
            Expression::TSTypeAssertion(e) => expr = &e.expression,
            other => return other,
        }
    }
}

fn unwrap_double_or_single_cast(semantic: &Semantic<'_>, text: &str, node_id: NodeId) -> Option<(u32, u32, String)> {
    let inner = match semantic.nodes().kind(node_id) {
        AstKind::TSAsExpression(e) => peel_casts(&e.expression),
        AstKind::TSTypeAssertion(e) => peel_casts(&e.expression),
        _ => return None,
    };
    unwrap_expr_for_parent(semantic, text, node_id, inner)
}

/// Unwrap `outer_node` (`expr as T`, `<T>expr`, `expr!`) to `inner`, stripping redundant enclosing
/// parentheses like `(a as T).b -> a.b` while preserving parens where operator precedence requires them.
fn unwrap_expr_for_parent(semantic: &Semantic<'_>, text: &str, outer_node: NodeId, inner: &Expression<'_>) -> Option<(u32, u32, String)> {
    let inner_unwrapped = inner.without_parentheses();
    let inner_span = inner_unwrapped.span();
    let inner_text = text.get(inner_span.start as usize..inner_span.end as usize)?;

    let mut replace_node = outer_node;
    let mut parent_id = semantic.nodes().parent_id(outer_node);
    while matches!(semantic.nodes().kind(parent_id), AstKind::ParenthesizedExpression(_)) {
        replace_node = parent_id;
        parent_id = semantic.nodes().parent_id(parent_id);
    }
    let replace_span = semantic.nodes().kind(replace_node).span();
    let parent_kind = semantic.nodes().kind(parent_id);
    let rep = if needs_parens_for_parent(inner_unwrapped, parent_kind) { format!("({inner_text})") } else { inner_text.to_string() };
    Some((replace_span.start, replace_span.end, rep))
}

fn needs_parens_for_parent(inner: &Expression<'_>, parent: AstKind<'_>) -> bool {
    if matches!(inner, Expression::ObjectExpression(_))
        && matches!(parent, AstKind::ExpressionStatement(_) | AstKind::ArrowFunctionExpression(_))
    {
        return true;
    }
    if matches!(inner, Expression::NumericLiteral(_)) && matches!(parent, AstKind::StaticMemberExpression(_)) {
        return true;
    }
    let atomic = matches!(
        inner,
        Expression::Identifier(_)
            | Expression::ThisExpression(_)
            | Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::RegExpLiteral(_)
            | Expression::TemplateLiteral(_)
            | Expression::ArrayExpression(_)
            | Expression::ObjectExpression(_)
            | Expression::StaticMemberExpression(_)
            | Expression::ComputedMemberExpression(_)
            | Expression::CallExpression(_)
            | Expression::NewExpression(_)
            | Expression::ChainExpression(_)
    );
    if atomic {
        return false;
    }
    matches!(
        parent,
        AstKind::StaticMemberExpression(_)
            | AstKind::ComputedMemberExpression(_)
            | AstKind::CallExpression(_)
            | AstKind::NewExpression(_)
            | AstKind::UnaryExpression(_)
            | AstKind::AwaitExpression(_)
            | AstKind::UpdateExpression(_)
            | AstKind::TaggedTemplateExpression(_)
            | AstKind::TSNonNullExpression(_)
            | AstKind::ChainExpression(_)
            | AstKind::BinaryExpression(_)
            | AstKind::LogicalExpression(_)
    )
}

fn is_pure_guardable_expr(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(_) | Expression::ThisExpression(_) => true,
        Expression::StaticMemberExpression(m) => !m.optional && is_pure_guardable_expr(&m.object),
        _ => false,
    }
}

fn inside_short_circuit_rhs(semantic: &Semantic<'_>, node_id: NodeId) -> bool {
    let span = semantic.nodes().kind(node_id).span();
    let mut cur = node_id;
    loop {
        let parent = semantic.nodes().parent_id(cur);
        if parent == cur {
            return false;
        }
        let kind = semantic.nodes().kind(parent);
        match kind {
            AstKind::LogicalExpression(l) if l.right.span().contains_inclusive(span) => return true,
            AstKind::ConditionalExpression(c)
                if c.consequent.span().contains_inclusive(span) || c.alternate.span().contains_inclusive(span) =>
            {
                return true;
            }
            AstKind::BlockStatement(_) | AstKind::FunctionBody(_) | AstKind::Program(_) => return false,
            _ => cur = parent,
        }
    }
}

fn find_enclosing_block_statement<'a>(semantic: &'a Semantic<'a>, node_id: NodeId) -> Option<(NodeId, OxcSpan, &'a [Statement<'a>])> {
    let mut cur = node_id;
    loop {
        let parent = semantic.nodes().parent_id(cur);
        if parent == cur {
            return None;
        }
        match semantic.nodes().kind(parent) {
            AstKind::BlockStatement(b) => return Some((cur, semantic.nodes().kind(cur).span(), &b.body)),
            AstKind::FunctionBody(b) => return Some((cur, semantic.nodes().kind(cur).span(), &b.statements)),
            AstKind::Program(p) => return Some((cur, semantic.nodes().kind(cur).span(), &p.body)),
            _ => cur = parent,
        }
    }
}

fn collect_dominated_non_null_strips(
    ctx: &FileTypeContext<'_>,
    semantic: &Semantic<'_>,
    target_expr: &Expression<'_>,
    start_stmt_id: NodeId,
    block_stmts: &[Statement<'_>],
) -> (Vec<(u32, u32, String)>, Vec<usize>) {
    let start_stmt_span = semantic.nodes().kind(start_stmt_id).span();
    let Some(start_idx) = block_stmts.iter().position(|s| s.span() == start_stmt_span) else {
        return (Vec::new(), Vec::new());
    };
    let root_ident = expr_root_ident(target_expr);
    let mut end_offset = start_stmt_span.end;
    for stmt in &block_stmts[start_idx + 1..] {
        if let Some(name) = root_ident
            && stmt_reassigns_ident(ctx.text, stmt.span(), name)
        {
            break;
        }
        end_offset = stmt.span().end;
    }

    let mut edits = Vec::new();
    let mut aims = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::TSNonNullExpression(nn) = node.kind() else { continue };
        if nn.span.start < start_stmt_span.start || nn.span.end > end_offset {
            continue;
        }
        if !nn.expression.get_inner_expression().content_eq(target_expr.get_inner_expression()) {
            continue;
        }
        if let Some((s, e, rep)) = unwrap_expr_for_parent(semantic, ctx.text, node.id(), &nn.expression) {
            edits.push((s, e, rep));
            for f in ctx.findings {
                if f.rule == "non-null-assertion" && f.start == nn.span.start && f.end == nn.span.end {
                    aims.push(f.index);
                }
            }
        }
    }
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    (edits, aims)
}

fn expr_root_ident<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
        _ => None,
    }
}

fn stmt_reassigns_ident(text: &str, span: OxcSpan, name: &str) -> bool {
    let slice = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let pat = format!("{name} =");
    slice.contains(&pat) && !slice.contains(&format!("{name} =="))
}

fn enclosing_function_hint(functions: &[FunctionHint], start: u32, end: u32) -> Option<&FunctionHint> {
    functions.iter().filter(|f| f.start <= start && end <= f.end).min_by_key(|f| f.end - f.start)
}

fn param_index_in_enclosing_function(semantic: &Semantic<'_>, param_id: NodeId) -> Option<usize> {
    let parent = semantic.nodes().parent_id(param_id);
    let AstKind::FormalParameters(fps) = semantic.nodes().kind(parent) else { return None };
    let sp = semantic.nodes().kind(param_id).span();
    fps.items.iter().position(|p| p.span == sp)
}

fn comment_deletion_bounds(text: &str, start: usize, end: usize) -> (usize, usize) {
    let ls = line_start(text, start);
    let prefix_blank = text[ls..start].bytes().all(|b| b == b' ' || b == b'\t');
    let mut del_end = end.min(text.len());
    while del_end < text.len() && matches!(text.as_bytes()[del_end], b' ' | b'\t') {
        del_end += 1;
    }
    let at_eol = del_end == text.len() || matches!(text.as_bytes()[del_end], b'\n' | b'\r');
    if prefix_blank && at_eol {
        return statement_deletion_bounds(text, start, end);
    }
    if del_end < text.len() && text.as_bytes()[del_end] == b' ' {
        del_end += 1;
    }
    (start, del_end)
}

fn remove_from_type_param_list(list: &TSTypeParameterDeclaration<'_>, idx: usize) -> (u32, u32) {
    if list.params.len() == 1 {
        return (list.span.start, list.span.end);
    }
    if idx == 0 {
        (list.params[0].span.start, list.params[1].span.start)
    } else {
        (list.params[idx - 1].span.end, list.params[idx].span.end)
    }
}

fn shadowed_by_inner_type_param(semantic: &Semantic<'_>, node_id: NodeId, owner_id: NodeId, name: &str) -> bool {
    let mut cur = node_id;
    loop {
        let parent = semantic.nodes().parent_id(cur);
        if parent == cur || parent == owner_id {
            return false;
        }
        let tp = match semantic.nodes().kind(parent) {
            AstKind::Function(f) => f.type_parameters.as_deref(),
            AstKind::ArrowFunctionExpression(a) => a.type_parameters.as_deref(),
            AstKind::TSTypeAliasDeclaration(d) => d.type_parameters.as_deref(),
            AstKind::TSInterfaceDeclaration(d) => d.type_parameters.as_deref(),
            AstKind::Class(c) => c.type_parameters.as_deref(),
            _ => None,
        };
        if tp.is_some_and(|list| list.params.iter().any(|p| p.name.name == name)) {
            return true;
        }
        cur = parent;
    }
}

fn negated_parent_span(semantic: &Semantic<'_>, node_id: NodeId) -> Option<OxcSpan> {
    let mut cur = semantic.nodes().parent_id(node_id);
    while matches!(semantic.nodes().kind(cur), AstKind::ParenthesizedExpression(_)) {
        let next = semantic.nodes().parent_id(cur);
        if next == cur {
            return None;
        }
        cur = next;
    }
    match semantic.nodes().kind(cur) {
        AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => Some(u.span),
        _ => None,
    }
}

fn chain_root_ident<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.without_parentheses() {
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => expr_root_ident(&m.object),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => expr_root_ident(&m.object),
            oxc_ast::ast::ChainElement::CallExpression(call) => expr_root_ident(&call.callee),
            _ => None,
        },
        Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
        Expression::ComputedMemberExpression(m) => expr_root_ident(&m.object),
        Expression::CallExpression(call) => expr_root_ident(&call.callee),
        _ => None,
    }
}

fn runtime_check_for_type(var: &str, ty: &TSType<'_>, text: &str) -> Option<String> {
    match ty {
        TSType::TSStringKeyword(_) => Some(format!("typeof {var} === 'string'")),
        TSType::TSNumberKeyword(_) => Some(format!("typeof {var} === 'number'")),
        TSType::TSBooleanKeyword(_) => Some(format!("typeof {var} === 'boolean'")),
        TSType::TSBigIntKeyword(_) => Some(format!("typeof {var} === 'bigint'")),
        TSType::TSSymbolKeyword(_) => Some(format!("typeof {var} === 'symbol'")),
        TSType::TSArrayType(_) => Some(format!("Array.isArray({var})")),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
            match id.name.as_str() {
                "Array" | "ReadonlyArray" => Some(format!("Array.isArray({var})")),
                "Error" | "TypeError" | "RangeError" | "Date" | "RegExp" | "Map" | "Set" | "URL" | "Uint8Array" => {
                    Some(format!("{var} instanceof {}", id.name))
                }
                "Record" => {
                    let args = r.type_arguments.as_ref().map(|a| a.params.as_slice());
                    matches!(args, Some([TSType::TSStringKeyword(_), TSType::TSUnknownKeyword(_)]))
                        .then(|| format!("typeof {var} === 'object' && {var} !== null && !Array.isArray({var})"))
                }
                name if contains_ident(text, &format!("class {name}")) => Some(format!("{var} instanceof {name}")),
                _ => None,
            }
        }
        _ => None,
    }
}

fn synthesize_shape_validator_for_type(semantic: &Semantic<'_>, text: &str, ty: &TSType<'_>) -> Option<(String, String)> {
    let ty_text = text[ty.span().start as usize..ty.span().end as usize].trim();
    let (base_name, members): (String, Vec<(String, Option<&'static str>)>) = match ty {
        TSType::TSTypeLiteral(lit) => ("ParsedShape".to_string(), extract_sig_props(&lit.members)?),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
            let name = id.name.as_str();
            let found = semantic.nodes().iter().find_map(|n| match n.kind() {
                AstKind::TSInterfaceDeclaration(d) if d.id.name == name => extract_sig_props(&d.body.body),
                AstKind::TSTypeAliasDeclaration(d) if d.id.name == name => match &d.type_annotation {
                    TSType::TSTypeLiteral(lit) => extract_sig_props(&lit.members),
                    _ => None,
                },
                _ => None,
            })?;
            (name.to_string(), found)
        }
        _ => return None,
    };
    if members.is_empty() || members.len() > 8 {
        return None;
    }
    let used = BTreeSet::new();
    let fn_name = fresh_ident(&used, text, &format!("is{base_name}"));
    let mut clauses = vec!["typeof value === 'object'".to_string(), "value !== null".to_string()];
    for (prop, prim) in members {
        clauses.push(format!("'{prop}' in value"));
        if let Some(p) = prim {
            let access = if is_valid_js_ident(&prop) { format!("value.{prop}") } else { format!("value['{prop}']") };
            clauses.push(format!("typeof {access} === '{p}'"));
        }
    }
    let semi = if has_semicolons(text) { ";" } else { "" };
    let nl = newline(text);
    let code = format!("function {fn_name}(value: unknown): value is {ty_text} {{{nl}  return {}{semi}{nl}}}", clauses.join(" && "));
    Some((fn_name, code))
}

fn extract_sig_props(sigs: &[oxc_ast::ast::TSSignature<'_>]) -> Option<Vec<(String, Option<&'static str>)>> {
    let mut out = Vec::new();
    for sig in sigs {
        let oxc_ast::ast::TSSignature::TSPropertySignature(p) = sig else { return None };
        if p.optional {
            continue;
        }
        let name = property_key_name(&p.key)?;
        let prim = p.type_annotation.as_ref().and_then(|a| match &a.type_annotation {
            TSType::TSStringKeyword(_) => Some("string"),
            TSType::TSNumberKeyword(_) => Some("number"),
            TSType::TSBooleanKeyword(_) => Some("boolean"),
            TSType::TSBigIntKeyword(_) => Some("bigint"),
            _ => None,
        });
        out.push((name, prim));
    }
    Some(out)
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        _ => None,
    }
}

fn collect_accessible_enums<'a>(semantic: &Semantic<'_>, ctx: &'a FileTypeContext<'a>) -> BTreeMap<&'a str, &'a EnumInfo> {
    let mut local_names: BTreeSet<String> = BTreeSet::new();
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::TSEnumDeclaration(d) => {
                local_names.insert(d.id.name.as_str().to_string());
            }
            AstKind::ImportSpecifier(s) => {
                local_names.insert(s.local.name.as_str().to_string());
            }
            _ => {}
        }
    }
    let mut map = BTreeMap::new();
    for info in ctx.enums {
        if info.file == ctx.file || local_names.contains(&info.name) {
            map.insert(info.name.as_str(), info);
        }
    }
    map
}

fn find_enum_literal_and_hint(semantic: &Semantic<'_>, text: &str, finding: &TypeFinding) -> Option<(OxcSpan, EnumLit, Option<String>)> {
    // Locate a string/numeric literal inside or equal to the finding span.
    let mut lit_found: Option<(NodeId, OxcSpan, EnumLit)> = None;
    for node in semantic.nodes().iter() {
        let sp = node.kind().span();
        if sp.start < finding.start || sp.end > finding.end {
            continue;
        }
        match node.kind() {
            AstKind::StringLiteral(s) => {
                if let Some(v) = s.value.as_str() {
                    lit_found = Some((node.id(), sp, EnumLit::Str(v.to_string())));
                    break;
                }
            }
            AstKind::NumericLiteral(n) => {
                lit_found = Some((node.id(), sp, EnumLit::Num(n.value)));
                break;
            }
            _ => {}
        }
    }
    let (lit_node, lit_span, lit_val) = lit_found?;
    // Try to extract the enum type name from the sibling operand / variable / parameter annotation.
    let preferred = match semantic.nodes().parent_kind(lit_node) {
        AstKind::BinaryExpression(b) => {
            let other = if b.left.span() == lit_span { &b.right } else { &b.left };
            ident_declared_type_name(semantic, text, other)
        }
        AstKind::VariableDeclarator(d) => d.type_annotation.as_ref().and_then(|a| simple_type_name(&a.type_annotation)),
        AstKind::AssignmentExpression(a) => {
            if let oxc_ast::ast::AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left {
                symbol_declared_type_name(semantic, id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()))
            } else {
                None
            }
        }
        AstKind::ReturnStatement(_) => find_enclosing_node(semantic, lit_span.start, lit_span.end, |k| {
            matches!(k, AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
        })
        .and_then(|fn_id| match semantic.nodes().kind(fn_id) {
            AstKind::Function(f) => f.return_type.as_deref().and_then(|a| simple_type_name(&a.type_annotation)),
            AstKind::ArrowFunctionExpression(a) => a.return_type.as_deref().and_then(|r| simple_type_name(&r.type_annotation)),
            _ => None,
        }),
        _ => None,
    };
    Some((lit_span, lit_val, preferred))
}

fn ident_declared_type_name(semantic: &Semantic<'_>, _text: &str, expr: &Expression<'_>) -> Option<String> {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
    let sym = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id());
    symbol_declared_type_name(semantic, sym)
}

fn symbol_declared_type_name(semantic: &Semantic<'_>, sym: Option<SymbolId>) -> Option<String> {
    let decl = semantic.scoping().symbol_declaration(sym?);
    let ann = match semantic.nodes().kind(decl) {
        AstKind::FormalParameter(p) => p.type_annotation.as_deref()?,
        AstKind::VariableDeclarator(d) => d.type_annotation.as_deref()?,
        _ => return None,
    };
    simple_type_name(&ann.type_annotation)
}

fn simple_type_name(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSTypeReference(r) => match &r.type_name {
            TSTypeName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
            _ => None,
        },
        _ => None,
    }
}

fn stmt_always_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_always_exits),
        _ => false,
    }
}

fn dedup_non_overlapping(edits: &mut Vec<(u32, u32, String)>) {
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut kept: Vec<(u32, u32, String)> = Vec::with_capacity(edits.len());
    let mut cursor = 0u32;
    for (s, e, t) in edits.drain(..) {
        if s < cursor {
            continue;
        }
        if kept.last().is_some_and(|(ls, le, _)| *ls == s && *le == e) {
            continue;
        }
        cursor = e;
        kept.push((s, e, t));
    }
    *edits = kept;
}

fn has_semicolons(text: &str) -> bool {
    let mut with = 0usize;
    let mut without = 0usize;
    for line in text.lines().take(60) {
        let t = line.trim();
        if t.is_empty()
            || t.starts_with("//")
            || t.starts_with("/*")
            || t.starts_with('*')
            || t.ends_with('{')
            || t.ends_with('}')
            || t.ends_with(',')
        {
            continue;
        }
        if t.ends_with(';') {
            with += 1;
        } else {
            without += 1;
        }
    }
    with > without
}

fn is_valid_js_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_' || first == '$') && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

fn is_valid_type_ident(s: &str) -> bool {
    !s.is_empty() && s.split('.').all(is_valid_js_ident)
}

fn is_type_name_accessible(ty: &str, file_text: &str) -> bool {
    const BUILTINS: &[&str] = &[
        "string",
        "number",
        "boolean",
        "bigint",
        "symbol",
        "null",
        "undefined",
        "void",
        "never",
        "unknown",
        "object",
        "Record",
        "Array",
        "ReadonlyArray",
        "Map",
        "Set",
        "Promise",
        "Date",
        "RegExp",
        "Error",
        "URL",
        "PropertyKey",
    ];
    for token in ty.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$')) {
        if token.is_empty() || token.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            continue;
        }
        if !BUILTINS.contains(&token) && !contains_ident(file_text, token) {
            return false;
        }
    }
    true
}
