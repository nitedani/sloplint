//! Multi-file AST synthesizer and independent symbolic slot-destination equivalence prover
//! for `duplicate-constructor-projection`.
//!
//! Synthesizes one shared `export function create<ClassName>(...)` helper beside the resolved
//! class, adds direct named re-exports in any internal barrel files callers import through
//! (normalizing relative import paths cleanly), updates all caller imports and call sites while
//! preserving every caller's own default expressions, and independently proves ordered
//! argument-to-slot destination equivalence directly on the final rewritten bytes.

use super::{RewriteCandidate, TextReplacement, apply_edits, contains_ident, fresh_ident, newline, with_semantic};
use crate::model::{ConstructorCalleeOrigin, ConstructorClassFact, FileId, FileKind, Program, RepoPath, Resolution};
use crate::plan::patch::Patch;
use crate::rules::constructor_projection::{ConstructorProjectionFamily, ProjectionMember, detect};
use crate::workspace::join;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, BindingPattern, Declaration, Expression, Function, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName,
    ObjectPropertyKind, PropertyKey, Statement,
};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const JS_RESERVED: &[&str] = &[
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "import",
    "in",
    "instanceof",
    "let",
    "new",
    "null",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "static",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
    "arguments",
    "eval",
];

/// Detailed rejection reason returned by the independent symbolic slot-destination proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotProofError {
    ParseFailed(String),
    MissingHelper { file: String, helper: String },
    InvalidHelperSignature(String),
    InvalidHelperBody(String),
    WrongConstructorTarget { expected: String, actual: String },
    KeyOrderMismatch { index: usize, expected: String, actual: String },
    SlotDestinationMismatch { slot: String, expected_arg_index: usize, actual_arg_index: usize },
    MissingBarrelReexport { barrel: String, helper: String },
    UnnormalizedSpecifier { file: String, specifier: String },
    MissingCallerImport { file: String, helper: String },
    CallerCallCountMismatch { file: String, expected: usize, actual: usize },
    CallerArgumentMismatch { file: String, site: usize, arg_index: usize },
}

struct ParamSpec {
    name: String,
    ts_type: Option<String>,
    /// Original object key if this param feeds an object property, else `None` for trailing positional args.
    object_key: Option<String>,
}

/// Synthesize one atomic, symbolically verified multi-file `RewriteCandidate` for `family`.
pub fn synthesize_constructor_projection(program: &Program, family: &ConstructorProjectionFamily) -> Option<RewriteCandidate> {
    let decl_file = family.decl_file;
    let decl_path = &program.files[decl_file].path;
    let decl_text = program.snapshot.text(decl_path)?;
    let cls = program.files[decl_file].constructor_projection.classes.get(family.class_index)?;

    // Gather every file we will touch so the synthesized helper name is collision-free everywhere.
    let mut touched_files: BTreeSet<FileId> = BTreeSet::new();
    touched_files.insert(decl_file);
    for &(barrel, _) in &family.barrel_reexports {
        touched_files.insert(barrel);
    }
    for m in &family.members {
        touched_files.insert(m.file);
    }

    let base_helper = format!("create{}", capitalize_first(&family.class_name));
    let helper_name = pick_fresh_across_files(program, &touched_files, &base_helper)?;

    let is_ts = is_ts_source_path(decl_path);
    let exact_optional = is_exact_optional_property_types(program, decl_file);
    let params = build_param_specs(cls, &family.keys, family.extra_arity, &helper_name, is_ts, exact_optional);

    let mut raw_edits: BTreeMap<FileId, Vec<(u32, u32, String)>> = BTreeMap::new();

    // 1. Synthesize `export function create<ClassName>(...)` beside the class declaration.
    let helper_code = render_helper(decl_text, cls, &helper_name, &params, is_ts);
    let insert_at = after_statement_line_end(decl_text, cls.decl_span.1);
    let decl_nl = newline(decl_text);
    let needs_leading_nl = insert_at > 0 && !decl_text[..insert_at as usize].ends_with('\n');
    let mut decl_block = String::new();
    if needs_leading_nl {
        decl_block.push_str(decl_nl);
    }
    decl_block.push_str(decl_nl);
    decl_block.push_str(&helper_code);
    decl_block.push_str(decl_nl);
    raw_edits.entry(decl_file).or_default().push((insert_at, insert_at, decl_block));

    // 2. Add or extend direct named re-exports in every internal barrel along the import path.
    for &(barrel_file, next_file) in &family.barrel_reexports {
        let barrel_text = program.snapshot.text(&program.files[barrel_file].path)?;
        let edit = synthesize_barrel_reexport_edit(program, barrel_file, barrel_text, next_file, &helper_name)?;
        raw_edits.entry(barrel_file).or_default().push(edit);
    }

    // 3. Rewrite all caller sites and update each caller's import statement.
    let mut members_by_file: BTreeMap<FileId, Vec<&ProjectionMember>> = BTreeMap::new();
    for m in &family.members {
        members_by_file.entry(m.file).or_default().push(m);
    }

    for (caller_file, file_members) in &members_by_file {
        let caller_text = program.snapshot.text(&program.files[*caller_file].path)?;
        let caller_edits = raw_edits.entry(*caller_file).or_default();

        for m in file_members {
            let site = &program.files[*caller_file].constructor_projection.sites[m.site_index];
            let mut arg_texts = Vec::with_capacity(site.key_exprs.len() + site.extra_args.len());
            for &(s, e) in &site.key_exprs {
                let slice = caller_text.get(s as usize..e as usize)?.trim();
                if slice.is_empty() {
                    return None;
                }
                arg_texts.push(slice.to_string());
            }
            for &(s, e) in &site.extra_args {
                let slice = caller_text.get(s as usize..e as usize)?.trim();
                if slice.is_empty() {
                    return None;
                }
                arg_texts.push(slice.to_string());
            }
            let call_text = format!("{helper_name}({})", arg_texts.join(", "));
            caller_edits.push((site.new_span.0, site.new_span.1, call_text));
        }

        if *caller_file != decl_file {
            let import_edits = synthesize_caller_import_edits(program, *caller_file, caller_text, file_members, &helper_name)?;
            caller_edits.extend(import_edits);
        }
    }

    // 4. Apply all edits in memory, check clean Oxc parse, and collect final rewritten bytes.
    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    for (file, mut edits) in raw_edits {
        edits = coalesce_zero_width_edits(edits);
        let path = &program.files[file].path;
        let before = program.snapshot.text(path)?;
        let borrowed: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(before, &borrowed)?;
        if after.as_str() == before.as_ref() {
            return None;
        }
        with_semantic(path, &after, |_, _| ())?;
        after_texts.insert(file, Arc::from(after));
        for (start, end, text) in edits {
            final_edits.push(TextReplacement { file, start, end, text });
        }
    }

    if final_edits.is_empty() || after_texts.is_empty() {
        return None;
    }

    // 5. Independent symbolic ordered slot-destination equivalence proof on the final bytes.
    if verify_slot_destination_equivalence(program, family, &helper_name, &after_texts).is_err() {
        return None;
    }

    let distinct_files: BTreeSet<FileId> = family.members.iter().map(|m| m.file).collect();
    let step = format!("share `{helper_name}` across {} files while keeping each caller's defaults", distinct_files.len());
    Some(RewriteCandidate {
        strategy: "consolidate-constructor-projection",
        step,
        edits: final_edits,
        text: Some(helper_code),
        cascading: false,
    })
}

/// Re-verify every constructor-projection family touched by a composed endstate `Patch`.
/// Suppresses the composed selection if any slot mapping, evaluation order, or import path broke.
pub fn verify_composed_patch(program: &Program, patch: &Patch) -> bool {
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    for change in &patch.files {
        let Some(fid) = program.file(&change.path) else { continue };
        let Some(after) = &change.after else { continue };
        after_texts.insert(fid, Arc::clone(after));
    }
    if after_texts.is_empty() {
        return true;
    }

    for family in detect(program) {
        let touches_family =
            after_texts.contains_key(&family.decl_file) && family.members.iter().any(|m| after_texts.contains_key(&m.file));
        if !touches_family {
            continue;
        }
        let Some(helper_name) = discover_synthesized_helper_name(program, &family, &after_texts) else {
            return false;
        };
        if verify_slot_destination_equivalence(program, &family, &helper_name, &after_texts).is_err() {
            return false;
        }
    }
    true
}

/// Independent symbolic ordered slot-destination equivalence verifier.
///
/// Re-parses the final rewritten bytes of the declaring file, any internal barrels, and every
/// caller file from scratch using Oxc, symbolically inlines the helper at every rewritten call
/// site, and proves:
/// 1. Every caller evaluates the exact same ordered expressions `[E1, ..., Em, M1, ..., MT]` in
///    the exact same left-to-right order (including all `??` / `||` defaults),
/// 2. Symbolically inlining the helper delivers each symbolic value `Sym(r)` to the exact same
///    resolved class target `C`, exact same ordered object keys `[(k1, Sym(0)), ...]`, and exact
///    same trailing positional slots `[Sym(m), ...]`,
/// 3. All barrel re-exports are direct named re-exports with clean normalized relative specifiers.
pub fn verify_slot_destination_equivalence(
    program: &Program,
    family: &ConstructorProjectionFamily,
    helper_name: &str,
    after_texts: &BTreeMap<FileId, Arc<str>>,
) -> Result<(), SlotProofError> {
    let decl_file = family.decl_file;
    let decl_path = &program.files[decl_file].path;
    let decl_after =
        final_text(program, after_texts, decl_file).ok_or_else(|| SlotProofError::ParseFailed(decl_path.as_str().to_string()))?;

    // Step 1: Parse declaring file from final bytes and symbolically extract helper slot map.
    let (obj_dest, extra_dest) =
        parse_and_verify_helper(decl_path, decl_after, &family.class_name, helper_name, &family.keys, family.extra_arity)?;

    // Check exact ordered symbolic destination map:
    // Sym(0..m) -> keys[0..m], Sym(m..m+T) -> extra[0..T].
    for (idx, key) in family.keys.iter().enumerate() {
        if obj_dest[idx] != idx {
            return Err(SlotProofError::SlotDestinationMismatch {
                slot: key.clone(),
                expected_arg_index: idx,
                actual_arg_index: obj_dest[idx],
            });
        }
    }
    let m_len = family.keys.len();
    for (j, &actual_arg_index) in extra_dest.iter().enumerate().take(family.extra_arity) {
        let expected = m_len + j;
        if actual_arg_index != expected {
            return Err(SlotProofError::SlotDestinationMismatch {
                slot: format!("arg[{j}]"),
                expected_arg_index: expected,
                actual_arg_index,
            });
        }
    }

    // Step 2: Verify every internal barrel hop has a direct named value re-export with normalized path.
    let mut barrel_next: BTreeMap<FileId, FileId> = BTreeMap::new();
    for &(barrel_file, next_file) in &family.barrel_reexports {
        let barrel_path = &program.files[barrel_file].path;
        let barrel_after =
            final_text(program, after_texts, barrel_file).ok_or_else(|| SlotProofError::ParseFailed(barrel_path.as_str().to_string()))?;
        verify_barrel_named_reexport(program, barrel_file, barrel_after, next_file, helper_name)?;
        barrel_next.insert(barrel_file, next_file);
    }

    // Step 3: Verify every caller file's imports, call count, and exact ordered AST argument trees.
    let mut members_by_file: BTreeMap<FileId, Vec<&ProjectionMember>> = BTreeMap::new();
    for m in &family.members {
        members_by_file.entry(m.file).or_default().push(m);
    }

    for (caller_file, file_members) in members_by_file {
        let caller_path = &program.files[caller_file].path;
        let caller_before =
            program.snapshot.text(caller_path).ok_or_else(|| SlotProofError::ParseFailed(caller_path.as_str().to_string()))?;
        let caller_after =
            final_text(program, after_texts, caller_file).ok_or_else(|| SlotProofError::ParseFailed(caller_path.as_str().to_string()))?;

        // Extract exact canonical Oxc AST fingerprints of each original site's ordered expressions.
        let expected_sites = extract_original_expr_fingerprints(caller_path, caller_before, program, caller_file, &file_members)?;

        // Parse rewritten caller bytes and prove every call evaluates the exact same ordered ASTs
        // and calls the helper resolving cleanly to `(decl_file, helper_name)`.
        verify_caller_rewritten_bytes(
            program,
            caller_file,
            caller_after,
            decl_file,
            &barrel_next,
            helper_name,
            &expected_sites,
            &family.keys,
            family.extra_arity,
        )?;
    }

    Ok(())
}

fn parse_and_verify_helper(
    decl_path: &RepoPath,
    decl_after: &str,
    class_name: &str,
    helper_name: &str,
    expected_keys: &[String],
    extra_arity: usize,
) -> Result<(Vec<usize>, Vec<usize>), SlotProofError> {
    let parsed = with_semantic(decl_path, decl_after, |ast, semantic| {
        // Locate top-level class `class_name` SymbolId.
        let mut class_sym: Option<SymbolId> = None;
        let mut helper_fn: Option<&Function<'_>> = None;
        let mut named_value_exports: BTreeSet<String> = BTreeSet::new();

        for stmt in &ast.body {
            match stmt {
                Statement::ClassDeclaration(cls) => {
                    if let Some(id) = &cls.id
                        && id.name.as_str() == class_name
                    {
                        class_sym = id.symbol_id.get();
                    }
                }
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::ClassDeclaration(cls) => {
                        if let Some(id) = &cls.id
                            && id.name.as_str() == class_name
                        {
                            class_sym = id.symbol_id.get();
                        }
                    }
                    Declaration::FunctionDeclaration(f) => {
                        if let Some(id) = &f.id
                            && id.name.as_str() == helper_name
                        {
                            helper_fn = Some(f);
                            named_value_exports.insert(helper_name.to_string());
                        }
                    }
                    _ => {}
                },
                Statement::ExportDefaultDeclaration(exp) => {
                    if let oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(cls) = &exp.declaration
                        && let Some(id) = &cls.id
                        && id.name.as_str() == class_name
                    {
                        class_sym = id.symbol_id.get();
                    }
                }
                Statement::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && id.name.as_str() == helper_name
                    {
                        helper_fn = Some(f);
                    }
                }
                Statement::ExportNamedDeclaration(exp) if exp.export_kind != ImportOrExportKind::Type => {
                    for spec in &exp.specifiers {
                        if spec.export_kind != ImportOrExportKind::Type
                            && let Some(exported) = module_export_name(&spec.exported)
                        {
                            named_value_exports.insert(exported);
                        }
                    }
                }
                _ => {}
            }
        }

        let Some(class_sym) = class_sym else {
            return Err(SlotProofError::WrongConstructorTarget {
                expected: class_name.to_string(),
                actual: "<missing class declaration>".to_string(),
            });
        };
        let Some(func) = helper_fn else {
            return Err(SlotProofError::MissingHelper { file: decl_path.as_str().to_string(), helper: helper_name.to_string() });
        };
        if !named_value_exports.contains(helper_name) {
            return Err(SlotProofError::MissingHelper { file: decl_path.as_str().to_string(), helper: helper_name.to_string() });
        }

        let total_arity = expected_keys.len() + extra_arity;
        if func.r#async || func.generator || func.params.rest.is_some() || func.params.items.len() != total_arity {
            return Err(SlotProofError::InvalidHelperSignature(format!("expected plain {total_arity}-arg function `{helper_name}`")));
        }

        let mut param_syms: BTreeMap<SymbolId, usize> = BTreeMap::new();
        for (idx, param) in func.params.items.iter().enumerate() {
            if param.initializer.is_some() {
                return Err(SlotProofError::InvalidHelperSignature(format!("parameter {idx} of `{helper_name}` must not carry a default")));
            }
            let BindingPattern::BindingIdentifier(bid) = &param.pattern else {
                return Err(SlotProofError::InvalidHelperSignature(format!(
                    "parameter {idx} of `{helper_name}` must be a plain identifier"
                )));
            };
            let Some(sym) = bid.symbol_id.get() else {
                return Err(SlotProofError::InvalidHelperSignature(format!("unresolved parameter `{}`", bid.name)));
            };
            if param_syms.insert(sym, idx).is_some() {
                return Err(SlotProofError::InvalidHelperSignature(format!("duplicate parameter `{}`", bid.name)));
            }
        }

        let Some(body) = &func.body else {
            return Err(SlotProofError::InvalidHelperBody("helper has no body".to_string()));
        };
        let [Statement::ReturnStatement(ret)] = body.statements.as_slice() else {
            return Err(SlotProofError::InvalidHelperBody("helper body must be a single return statement".to_string()));
        };
        let Some(ret_arg) = ret.argument.as_ref() else {
            return Err(SlotProofError::InvalidHelperBody("helper return has no expression".to_string()));
        };
        let Expression::NewExpression(new_expr) = unwrap_parens_expr(ret_arg) else {
            return Err(SlotProofError::InvalidHelperBody("helper must return `new <Class>(...)`".to_string()));
        };
        if new_expr.type_arguments.is_some() {
            return Err(SlotProofError::InvalidHelperBody("helper `new` expression must not have type args".to_string()));
        }

        // Verify constructor target resolves to exact top-level class `class_name`.
        let Expression::Identifier(callee_id) = unwrap_parens_expr(&new_expr.callee) else {
            return Err(SlotProofError::WrongConstructorTarget {
                expected: class_name.to_string(),
                actual: "<non-identifier callee>".to_string(),
            });
        };
        let resolved_callee = callee_id.reference_id.get().and_then(|rid| semantic.scoping().get_reference(rid).symbol_id());
        if resolved_callee != Some(class_sym) {
            return Err(SlotProofError::WrongConstructorTarget { expected: class_name.to_string(), actual: callee_id.name.to_string() });
        }

        if new_expr.arguments.len() != 1 + extra_arity {
            return Err(SlotProofError::InvalidHelperBody("helper `new` argument count mismatch".to_string()));
        }

        // Verify object literal keys and extract which parameter index feeds each key.
        let Argument::ObjectExpression(obj) = &new_expr.arguments[0] else {
            return Err(SlotProofError::InvalidHelperBody("first argument to `new` must be an object literal".to_string()));
        };
        if obj.properties.len() != expected_keys.len() {
            return Err(SlotProofError::InvalidHelperBody("object property count mismatch".to_string()));
        }

        let mut obj_dest = Vec::with_capacity(expected_keys.len());
        for (idx, prop_kind) in obj.properties.iter().enumerate() {
            let ObjectPropertyKind::ObjectProperty(prop) = prop_kind else {
                return Err(SlotProofError::InvalidHelperBody("object literal must contain only plain data properties".to_string()));
            };
            let Some(key) = static_property_key(&prop.key) else {
                return Err(SlotProofError::InvalidHelperBody("non-static object key".to_string()));
            };
            if key != expected_keys[idx] {
                return Err(SlotProofError::KeyOrderMismatch { index: idx, expected: expected_keys[idx].clone(), actual: key });
            }
            let Expression::Identifier(val_id) = unwrap_parens_expr(&prop.value) else {
                return Err(SlotProofError::InvalidHelperBody(format!("value for key `{key}` must be a parameter identifier")));
            };
            let Some(val_sym) = val_id.reference_id.get().and_then(|rid| semantic.scoping().get_reference(rid).symbol_id()) else {
                return Err(SlotProofError::InvalidHelperBody(format!("unresolved value identifier `{}`", val_id.name)));
            };
            let Some(&param_idx) = param_syms.get(&val_sym) else {
                return Err(SlotProofError::InvalidHelperBody(format!("value `{}` is not a parameter of `{helper_name}`", val_id.name)));
            };
            obj_dest.push(param_idx);
        }

        // Verify trailing positional arguments and extract which parameter index feeds each slot.
        let mut extra_dest = Vec::with_capacity(extra_arity);
        for (j, arg) in new_expr.arguments.iter().skip(1).enumerate() {
            let Some(expr) = arg.as_expression() else {
                return Err(SlotProofError::InvalidHelperBody(format!("trailing arg {j} must not be a spread")));
            };
            let Expression::Identifier(arg_id) = unwrap_parens_expr(expr) else {
                return Err(SlotProofError::InvalidHelperBody(format!("trailing arg {j} must be a parameter identifier")));
            };
            let Some(arg_sym) = arg_id.reference_id.get().and_then(|rid| semantic.scoping().get_reference(rid).symbol_id()) else {
                return Err(SlotProofError::InvalidHelperBody(format!("unresolved trailing arg `{}`", arg_id.name)));
            };
            let Some(&param_idx) = param_syms.get(&arg_sym) else {
                return Err(SlotProofError::InvalidHelperBody(format!("trailing arg `{}` is not a parameter", arg_id.name)));
            };
            extra_dest.push(param_idx);
        }

        Ok((obj_dest, extra_dest))
    });

    parsed.ok_or_else(|| SlotProofError::ParseFailed(decl_path.as_str().to_string()))?
}

fn verify_barrel_named_reexport(
    program: &Program,
    barrel_file: FileId,
    barrel_after: &str,
    next_file: FileId,
    helper_name: &str,
) -> Result<(), SlotProofError> {
    let barrel_path = &program.files[barrel_file].path;
    let res = with_semantic(barrel_path, barrel_after, |ast, _| {
        for stmt in &ast.body {
            let Statement::ExportFromDeclaration(ef) = stmt else { continue };
            if ef.export_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec_str) = ef.source.value.as_str() else { continue };
            if spec_str.contains("/./") || spec_str.contains("//") {
                return Err(SlotProofError::UnnormalizedSpecifier {
                    file: barrel_path.as_str().to_string(),
                    specifier: spec_str.to_string(),
                });
            }
            let exports_helper = ef.specifiers.iter().any(|s| {
                s.export_kind != ImportOrExportKind::Type
                    && module_export_name(&s.local).as_deref() == Some(helper_name)
                    && module_export_name(&s.exported).as_deref() == Some(helper_name)
            });
            if exports_helper && specifier_points_to(program, barrel_file, spec_str, next_file) {
                return Ok(());
            }
        }
        Err(SlotProofError::MissingBarrelReexport { barrel: barrel_path.as_str().to_string(), helper: helper_name.to_string() })
    });
    res.ok_or_else(|| SlotProofError::ParseFailed(barrel_path.as_str().to_string()))?
}

fn extract_original_expr_fingerprints(
    caller_path: &RepoPath,
    caller_before: &str,
    program: &Program,
    caller_file: FileId,
    members: &[&ProjectionMember],
) -> Result<Vec<Vec<String>>, SlotProofError> {
    let target_spans: Vec<(u32, u32)> =
        members.iter().map(|m| program.files[caller_file].constructor_projection.sites[m.site_index].new_span).collect();

    let res = with_semantic(caller_path, caller_before, |_ast, semantic| {
        let mut by_span: BTreeMap<(u32, u32), Vec<String>> = BTreeMap::new();
        for node in semantic.nodes().iter() {
            let AstKind::NewExpression(ne) = node.kind() else { continue };
            let key = (ne.span.start, ne.span.end);
            if !target_spans.contains(&key) {
                continue;
            }
            let Some(Argument::ObjectExpression(obj)) = ne.arguments.first() else { continue };
            let mut fps = Vec::with_capacity(obj.properties.len() + ne.arguments.len().saturating_sub(1));
            for prop_kind in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(prop) = prop_kind else { continue };
                fps.push(expr_fingerprint(caller_before, &prop.value));
            }
            for arg in ne.arguments.iter().skip(1) {
                if let Some(expr) = arg.as_expression() {
                    fps.push(expr_fingerprint(caller_before, expr));
                }
            }
            by_span.insert(key, fps);
        }
        let mut ordered = Vec::with_capacity(target_spans.len());
        for sp in &target_spans {
            let Some(fps) = by_span.remove(sp) else {
                return Err(SlotProofError::ParseFailed(caller_path.as_str().to_string()));
            };
            ordered.push(fps);
        }
        Ok(ordered)
    });
    res.ok_or_else(|| SlotProofError::ParseFailed(caller_path.as_str().to_string()))?
}

#[allow(clippy::too_many_arguments)]
fn verify_caller_rewritten_bytes(
    program: &Program,
    caller_file: FileId,
    caller_after: &str,
    decl_file: FileId,
    barrel_next: &BTreeMap<FileId, FileId>,
    helper_name: &str,
    expected_sites: &[Vec<String>],
    expected_keys: &[String],
    extra_arity: usize,
) -> Result<(), SlotProofError> {
    let caller_path = &program.files[caller_file].path;
    let total_arity = expected_keys.len() + extra_arity;

    let res = with_semantic(caller_path, caller_after, |ast, semantic| {
        // Resolve the expected helper SymbolId inside `caller_after`.
        let helper_sym: SymbolId = if caller_file == decl_file {
            ast.body
                .iter()
                .find_map(|stmt| match stmt {
                    Statement::ExportDeclaration(e) => match &e.declaration {
                        Declaration::FunctionDeclaration(f) if f.id.as_ref().is_some_and(|id| id.name.as_str() == helper_name) => {
                            f.id.as_ref().and_then(|id| id.symbol_id.get())
                        }
                        _ => None,
                    },
                    Statement::FunctionDeclaration(f) if f.id.as_ref().is_some_and(|id| id.name.as_str() == helper_name) => {
                        f.id.as_ref().and_then(|id| id.symbol_id.get())
                    }
                    _ => None,
                })
                .ok_or_else(|| SlotProofError::MissingHelper { file: caller_path.as_str().to_string(), helper: helper_name.to_string() })?
        } else {
            let mut found_sym = None;
            for stmt in &ast.body {
                let Statement::ImportDeclaration(decl) = stmt else { continue };
                if decl.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                let Some(spec_str) = decl.source.value.as_str() else { continue };
                if spec_str.contains("/./") || spec_str.contains("//") {
                    return Err(SlotProofError::UnnormalizedSpecifier {
                        file: caller_path.as_str().to_string(),
                        specifier: spec_str.to_string(),
                    });
                }
                let Some(specs) = &decl.specifiers else { continue };
                for spec in specs {
                    let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else { continue };
                    if s.import_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    if module_export_name(&s.imported).as_deref() == Some(helper_name)
                        && import_reaches_decl(program, caller_file, spec_str, decl_file, barrel_next)
                    {
                        found_sym = s.local.symbol_id.get();
                        break;
                    }
                }
                if found_sym.is_some() {
                    break;
                }
            }
            found_sym.ok_or_else(|| SlotProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                helper: helper_name.to_string(),
            })?
        };

        // Collect all calls to `helper_sym` in source order.
        let mut calls: Vec<(u32, Vec<String>)> = Vec::new();
        for node in semantic.nodes().iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            let Expression::Identifier(callee) = unwrap_parens_expr(&call.callee) else { continue };
            let resolved = callee.reference_id.get().and_then(|rid| semantic.scoping().get_reference(rid).symbol_id());
            if resolved != Some(helper_sym) {
                continue;
            }
            if call.type_arguments.is_some() || call.arguments.len() != total_arity {
                return Err(SlotProofError::CallerArgumentMismatch {
                    file: caller_path.as_str().to_string(),
                    site: calls.len(),
                    arg_index: 0,
                });
            }
            let mut arg_fps = Vec::with_capacity(total_arity);
            for (arg_idx, arg) in call.arguments.iter().enumerate() {
                let Some(expr) = arg.as_expression() else {
                    return Err(SlotProofError::CallerArgumentMismatch {
                        file: caller_path.as_str().to_string(),
                        site: calls.len(),
                        arg_index: arg_idx,
                    });
                };
                arg_fps.push(expr_fingerprint(caller_after, expr));
            }
            calls.push((call.span.start, arg_fps));
        }

        calls.sort_by_key(|(start, _)| *start);
        if calls.len() != expected_sites.len() {
            return Err(SlotProofError::CallerCallCountMismatch {
                file: caller_path.as_str().to_string(),
                expected: expected_sites.len(),
                actual: calls.len(),
            });
        }

        for (site_idx, ((_, actual_args), expected_args)) in calls.iter().zip(expected_sites.iter()).enumerate() {
            if actual_args.len() != expected_args.len() {
                return Err(SlotProofError::CallerArgumentMismatch {
                    file: caller_path.as_str().to_string(),
                    site: site_idx,
                    arg_index: 0,
                });
            }
            for (arg_idx, (actual, expected)) in actual_args.iter().zip(expected_args.iter()).enumerate() {
                if actual != expected {
                    return Err(SlotProofError::CallerArgumentMismatch {
                        file: caller_path.as_str().to_string(),
                        site: site_idx,
                        arg_index: arg_idx,
                    });
                }
            }
        }

        Ok(())
    });

    res.ok_or_else(|| SlotProofError::ParseFailed(caller_path.as_str().to_string()))?
}

fn import_reaches_decl(
    program: &Program,
    from_file: FileId,
    specifier: &str,
    decl_file: FileId,
    barrel_next: &BTreeMap<FileId, FileId>,
) -> bool {
    if specifier_points_to(program, from_file, specifier, decl_file) {
        return true;
    }
    // Check if `specifier` points to a verified barrel whose chain reaches `decl_file`.
    for &barrel_file in barrel_next.keys() {
        if !specifier_points_to(program, from_file, specifier, barrel_file) {
            continue;
        }
        let mut cur = barrel_file;
        let mut seen = BTreeSet::new();
        while seen.insert(cur) {
            if cur == decl_file {
                return true;
            }
            let Some(&next) = barrel_next.get(&cur) else { break };
            cur = next;
        }
    }
    false
}

fn specifier_points_to(program: &Program, from_file: FileId, specifier: &str, target_file: FileId) -> bool {
    let from_path = &program.files[from_file].path;
    let target_path = &program.files[target_file].path;
    if relative_specifier_points_to(from_path, specifier, target_path) {
        return true;
    }
    for (idx, imp) in program.files[from_file].imports.iter().enumerate() {
        if imp.specifier == specifier
            && let Some(Resolution::File(path)) = program.resolutions[from_file].get(idx)
            && program.file(path) == Some(target_file)
        {
            return true;
        }
    }
    false
}

fn relative_specifier_points_to(from_path: &RepoPath, specifier: &str, target_path: &RepoPath) -> bool {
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
    let resolved_stem = strip_known_ext(&resolved);
    let target_stem = strip_known_ext(target);
    if resolved_stem == target_stem {
        return true;
    }
    // Also accept directory import `./dir` resolving to `./dir/index.{ts,tsx,js,...}`.
    if let Some(dir_stem) = target_stem.strip_suffix("/index")
        && resolved_stem == dir_stem
    {
        return true;
    }
    false
}

fn strip_known_ext(path: &str) -> &str {
    for ext in [".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

fn discover_synthesized_helper_name(
    program: &Program,
    family: &ConstructorProjectionFamily,
    after_texts: &BTreeMap<FileId, Arc<str>>,
) -> Option<String> {
    let decl_path = &program.files[family.decl_file].path;
    let before = program.snapshot.text(decl_path)?;
    let after = after_texts.get(&family.decl_file)?;

    let before_fns: BTreeSet<String> = with_semantic(decl_path, before, |ast, _| collect_exported_fn_names(&ast.body))?;
    let after_fns: Vec<String> = with_semantic(decl_path, after, |ast, _| {
        let mut out = Vec::new();
        for stmt in &ast.body {
            if let Statement::ExportDeclaration(e) = stmt
                && let Declaration::FunctionDeclaration(f) = &e.declaration
                && let Some(id) = &f.id
                && !before_fns.contains(id.name.as_str())
            {
                out.push(id.name.to_string());
            }
        }
        out
    })?;

    after_fns
        .into_iter()
        .find(|cand| parse_and_verify_helper(decl_path, after, &family.class_name, cand, &family.keys, family.extra_arity).is_ok())
}

fn collect_exported_fn_names(body: &[Statement<'_>]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for stmt in body {
        if let Statement::ExportDeclaration(e) = stmt
            && let Declaration::FunctionDeclaration(f) = &e.declaration
            && let Some(id) = &f.id
        {
            names.insert(id.name.to_string());
        }
    }
    names
}

/// Canonical structural AST fingerprint of an Oxc `Expression`, insensitive to whitespace/formatting
/// while sensitive to every operator, identifier, literal, property key, and evaluation order.
fn expr_fingerprint(text: &str, expr: &Expression<'_>) -> String {
    match unwrap_parens_expr(expr) {
        Expression::Identifier(id) => format!("Id({})", id.name),
        Expression::ThisExpression(_) => "This".to_string(),
        Expression::NullLiteral(_) => "Null".to_string(),
        Expression::BooleanLiteral(b) => format!("Bool({})", b.value),
        Expression::NumericLiteral(n) => format!("Num({})", n.raw.as_ref().map_or_else(|| n.value.to_string(), |r| r.to_string())),
        Expression::StringLiteral(s) => format!("Str({:?})", s.value.as_str().unwrap_or("")),
        Expression::TemplateLiteral(t) => {
            let mut s = String::from("Tpl(");
            for (idx, q) in t.quasis.iter().enumerate() {
                if idx > 0 {
                    s.push(',');
                }
                s.push_str(&format!("{:?}", q.value.raw.as_str()));
                if let Some(e) = t.expressions.get(idx) {
                    s.push(',');
                    s.push_str(&expr_fingerprint(text, e));
                }
            }
            s.push(')');
            s
        }
        Expression::StaticMemberExpression(m) => {
            format!("Member({},{})", expr_fingerprint(text, &m.object), m.property.name)
        }
        Expression::ComputedMemberExpression(m) => {
            format!("Index({},{})", expr_fingerprint(text, &m.object), expr_fingerprint(text, &m.expression))
        }
        Expression::ChainExpression(c) => {
            let sp = c.span;
            format!("Chain({})", normalize_ws(text.get(sp.start as usize..sp.end as usize).unwrap_or("")))
        }
        Expression::LogicalExpression(l) => {
            format!("Logic({:?},{},{})", l.operator, expr_fingerprint(text, &l.left), expr_fingerprint(text, &l.right))
        }
        Expression::BinaryExpression(b) => {
            format!("Bin({:?},{},{})", b.operator, expr_fingerprint(text, &b.left), expr_fingerprint(text, &b.right))
        }
        Expression::UnaryExpression(u) => {
            format!("Unary({:?},{})", u.operator, expr_fingerprint(text, &u.argument))
        }
        Expression::ConditionalExpression(c) => {
            format!(
                "Cond({},{},{})",
                expr_fingerprint(text, &c.test),
                expr_fingerprint(text, &c.consequent),
                expr_fingerprint(text, &c.alternate)
            )
        }
        Expression::CallExpression(c) => {
            let args: Vec<String> = c
                .arguments
                .iter()
                .map(|a| match a {
                    Argument::SpreadElement(sp) => format!("...{}", expr_fingerprint(text, &sp.argument)),
                    other => other.as_expression().map_or_else(String::new, |e| expr_fingerprint(text, e)),
                })
                .collect();
            format!("Call({};[{}])", expr_fingerprint(text, &c.callee), args.join(","))
        }
        Expression::NewExpression(ne) => {
            let args: Vec<String> = ne
                .arguments
                .iter()
                .map(|a| match a {
                    Argument::SpreadElement(sp) => format!("...{}", expr_fingerprint(text, &sp.argument)),
                    other => other.as_expression().map_or_else(String::new, |e| expr_fingerprint(text, e)),
                })
                .collect();
            format!("New({};[{}])", expr_fingerprint(text, &ne.callee), args.join(","))
        }
        Expression::AwaitExpression(a) => format!("Await({})", expr_fingerprint(text, &a.argument)),
        Expression::TSAsExpression(a) => {
            let tsp = a.type_annotation.span();
            let ttxt = normalize_ws(text.get(tsp.start as usize..tsp.end as usize).unwrap_or(""));
            format!("As({},{ttxt})", expr_fingerprint(text, &a.expression))
        }
        Expression::TSNonNullExpression(n) => format!("NonNull({})", expr_fingerprint(text, &n.expression)),
        other => {
            let sp = other.span();
            format!("Raw({})", normalize_ws(text.get(sp.start as usize..sp.end as usize).unwrap_or("")))
        }
    }
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn unwrap_parens_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

fn final_text<'a>(program: &'a Program, after_texts: &'a BTreeMap<FileId, Arc<str>>, file: FileId) -> Option<&'a str> {
    if let Some(after) = after_texts.get(&file) {
        Some(after.as_ref())
    } else {
        program.snapshot.text(&program.files[file].path).map(|s| s.as_ref())
    }
}

fn build_param_specs(
    cls: &ConstructorClassFact,
    keys: &[String],
    extra_arity: usize,
    helper_name: &str,
    is_ts: bool,
    exact_optional: bool,
) -> Vec<ParamSpec> {
    let mut used: BTreeSet<String> = JS_RESERVED.iter().map(|&s| s.to_string()).collect();
    used.insert(cls.name.clone());
    used.insert(helper_name.to_string());

    let param0 = cls.constructor_params.first();
    let mut specs = Vec::with_capacity(keys.len() + extra_arity);

    for (idx, key) in keys.iter().enumerate() {
        let base = if is_clean_js_ident(key) { key.clone() } else { sanitize_ident_base(key, idx) };
        let param_name = alloc_param_name(&base, &mut used);
        let ts_type = if is_ts { Some(infer_key_param_type(cls, param0, key, exact_optional)) } else { None };
        specs.push(ParamSpec { name: param_name, ts_type, object_key: Some(key.clone()) });
    }

    for j in 0..extra_arity {
        let ctor_param = cls.constructor_params.get(1 + j).filter(|p| !p.is_rest);
        let base = ctor_param
            .and_then(|p| p.name.as_deref())
            .filter(|n| is_clean_js_ident(n))
            .map_or_else(|| format!("arg{}", j + 1), str::to_owned);
        let param_name = alloc_param_name(&base, &mut used);
        let ts_type = if is_ts { Some(infer_extra_param_type(cls, ctor_param, 1 + j)) } else { None };
        specs.push(ParamSpec { name: param_name, ts_type, object_key: None });
    }

    specs
}

fn infer_key_param_type(
    cls: &ConstructorClassFact,
    param0: Option<&crate::model::ConstructorParamFact>,
    key: &str,
    exact_optional: bool,
) -> String {
    if let Some(p0) = param0 {
        if let Some(prop) = p0.inline_props.iter().find(|p| p.key == key) {
            if prop.optional && !exact_optional && !type_allows_undefined(&prop.type_text) {
                return format!("{} | undefined", parenthesize_union_member(&prop.type_text));
            }
            return prop.type_text.clone();
        }
        if let Some(t0) = p0.type_text.as_deref()
            && is_clean_js_ident(t0)
        {
            let qkey = quote_ts_key(key);
            return if p0.optional { format!("NonNullable<{t0}>[{qkey}]") } else { format!("{t0}[{qkey}]") };
        }
    }
    let qkey = quote_ts_key(key);
    format!("NonNullable<ConstructorParameters<typeof {}>[0]>[{qkey}]", cls.name)
}

fn infer_extra_param_type(cls: &ConstructorClassFact, param: Option<&crate::model::ConstructorParamFact>, param_index: usize) -> String {
    if let Some(p) = param
        && let Some(t) = p.type_text.as_deref()
    {
        if p.optional && !type_allows_undefined(t) {
            return format!("{} | undefined", parenthesize_union_member(t));
        }
        return t.to_string();
    }
    format!("ConstructorParameters<typeof {}>[{param_index}]", cls.name)
}

fn type_allows_undefined(ty: &str) -> bool {
    ty.split('|').any(|part| part.trim() == "undefined" || part.trim() == "any" || part.trim() == "unknown")
}

fn parenthesize_union_member(ty: &str) -> String {
    let trimmed = ty.trim();
    if trimmed.contains("=>") || trimmed.contains('&') { format!("({trimmed})") } else { trimmed.to_string() }
}

fn quote_ts_key(key: &str) -> String {
    format!("'{}'", key.replace('\\', "\\\\").replace('\'', "\\'"))
}

fn render_helper(decl_text: &str, cls: &ConstructorClassFact, helper_name: &str, params: &[ParamSpec], is_ts: bool) -> String {
    let nl = newline(decl_text);
    let semi = detect_statement_semicolon(decl_text, cls.decl_span);
    let indent = detect_indent(decl_text);

    let sig_params: Vec<String> = params
        .iter()
        .map(|p| match &p.ts_type {
            Some(ty) => format!("{}: {ty}", p.name),
            None => p.name.clone(),
        })
        .collect();

    let mut obj_entries = Vec::new();
    let mut extra_entries = Vec::new();
    for p in params {
        if let Some(key) = &p.object_key {
            if key == &p.name && is_clean_js_ident(key) {
                obj_entries.push(key.clone());
            } else if is_clean_js_ident(key) {
                obj_entries.push(format!("{key}: {}", p.name));
            } else {
                obj_entries.push(format!("{}: {}", quote_ts_key(key), p.name));
            }
        } else {
            extra_entries.push(p.name.clone());
        }
    }

    let obj_lit = format!("{{ {} }}", obj_entries.join(", "));
    let call_args = if extra_entries.is_empty() { obj_lit } else { format!("{obj_lit}, {}", extra_entries.join(", ")) };
    let ret_ann = if is_ts { format!(": {}", cls.name) } else { String::new() };
    format!(
        "export function {helper_name}({}){ret_ann} {{{nl}{indent}return new {}({call_args}){semi}{nl}}}",
        sig_params.join(", "),
        cls.name
    )
}

fn synthesize_barrel_reexport_edit(
    program: &Program,
    barrel_file: FileId,
    barrel_text: &str,
    next_file: FileId,
    helper_name: &str,
) -> Option<(u32, u32, String)> {
    let barrel_path = &program.files[barrel_file].path;

    // 1. Prefer extending an existing direct value `export { ... } from '<next_file>'` statement.
    let existing = with_semantic(barrel_path, barrel_text, |ast, _| {
        let mut last_export_end: Option<u32> = None;
        for stmt in &ast.body {
            match stmt {
                Statement::ExportFromDeclaration(ef) => {
                    last_export_end = Some(ef.span.end);
                    if ef.export_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let Some(spec_str) = ef.source.value.as_str() else { continue };
                    if !specifier_points_to(program, barrel_file, spec_str, next_file) {
                        continue;
                    }
                    let mut specs: Vec<String> =
                        ef.specifiers.iter().map(|s| barrel_text[s.span.start as usize..s.span.end as usize].trim().to_string()).collect();
                    if specs.iter().any(|s| s == helper_name) {
                        return Some(Ok((
                            ef.span.start,
                            ef.span.end,
                            barrel_text[ef.span.start as usize..ef.span.end as usize].to_string(),
                        )));
                    }
                    specs.push(helper_name.to_string());
                    let src_raw = &barrel_text[ef.source.span.start as usize..ef.source.span.end as usize];
                    let semi = if barrel_text[ef.span.start as usize..ef.span.end as usize].trim_end().ends_with(';') { ";" } else { "" };
                    return Some(Ok((ef.span.start, ef.span.end, format!("export {{ {} }} from {src_raw}{semi}", specs.join(", ")))));
                }
                Statement::ExportAllDeclaration(ea) => {
                    last_export_end = Some(ea.span.end);
                }
                Statement::ExportNamedDeclaration(en) => {
                    last_export_end = Some(en.span.end);
                }
                _ => {}
            }
        }
        Some(Err(last_export_end))
    })?;

    match existing? {
        Ok(edit) => Some(edit),
        Err(last_export_end) => {
            let nl = newline(barrel_text);
            let quote = detect_quote_style(program, barrel_file, barrel_text);
            let semi = detect_import_semicolon(program, barrel_file, barrel_text);
            let rel = normalized_relative_specifier(program, barrel_file, next_file);
            let line = format!("export {{ {helper_name} }} from {quote}{rel}{quote}{semi}");
            let insert_at = last_export_end.map_or(barrel_text.len() as u32, |end| after_statement_line_end(barrel_text, end));
            let needs_leading_nl = insert_at > 0 && !barrel_text[..insert_at as usize].ends_with('\n');
            let mut block = String::new();
            if needs_leading_nl {
                block.push_str(nl);
            }
            block.push_str(&line);
            block.push_str(nl);
            Some((insert_at, insert_at, block))
        }
    }
}

fn synthesize_caller_import_edits(
    program: &Program,
    caller_file: FileId,
    caller_text: &str,
    members: &[&ProjectionMember],
    helper_name: &str,
) -> Option<Vec<(u32, u32, String)>> {
    let caller_path = &program.files[caller_file].path;

    // Collect every rewritten `NewExpression` byte range and the imported `callee_local` names.
    let mut rewritten_new_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut target_import_indices: BTreeSet<usize> = BTreeSet::new();
    let mut target_locals: BTreeSet<String> = BTreeSet::new();
    for m in members {
        let site = &program.files[caller_file].constructor_projection.sites[m.site_index];
        rewritten_new_spans.insert(site.new_span);
        target_locals.insert(site.callee_local.clone());
        if let ConstructorCalleeOrigin::Imported { import_index, .. } = &site.callee_origin {
            target_import_indices.insert(*import_index);
        }
    }

    // Resolve the direct import target file(s) from the caller's existing import(s).
    let mut direct_targets: BTreeSet<FileId> = BTreeSet::new();
    for &imp_idx in &target_import_indices {
        if let Some(Resolution::File(path)) = program.resolutions[caller_file].get(imp_idx)
            && let Some(tid) = program.file(path)
        {
            direct_targets.insert(tid);
        }
    }
    if direct_targets.is_empty() {
        return None;
    }

    with_semantic(caller_path, caller_text, |ast, semantic| {
        let mut edits = Vec::new();
        let mut helper_added = false;

        // Collect callee IdentifierReference spans inside rewritten `NewExpression`s.
        let mut rewritten_callee_ref_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
        for node in semantic.nodes().iter() {
            if let AstKind::NewExpression(ne) = node.kind()
                && rewritten_new_spans.contains(&(ne.span.start, ne.span.end))
                && let Expression::Identifier(id) = &ne.callee
            {
                rewritten_callee_ref_spans.insert((id.span.start, id.span.end));
            }
        }

        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec_str) = decl.source.value.as_str() else { continue };
            let matches_target = direct_targets.iter().any(|&tid| specifier_points_to(program, caller_file, spec_str, tid));
            if !matches_target {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };

            let mut default_spec: Option<String> = None;
            let mut named_specs: Vec<String> = Vec::new();
            let mut has_namespace = false;
            let mut touched_this_decl = false;

            for spec in specs {
                match spec {
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        let local_name = s.local.name.as_str();
                        if target_locals.contains(local_name) {
                            touched_this_decl = true;
                            if symbol_has_other_uses(semantic, s.local.symbol_id.get(), &rewritten_callee_ref_spans) {
                                default_spec = Some(local_name.to_string());
                            }
                        } else {
                            default_spec = Some(local_name.to_string());
                        }
                    }
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        let local_name = s.local.name.as_str();
                        let raw = caller_text[s.span.start as usize..s.span.end as usize].trim().to_string();
                        if s.import_kind != ImportOrExportKind::Type && target_locals.contains(local_name) {
                            touched_this_decl = true;
                            if symbol_has_other_uses(semantic, s.local.symbol_id.get(), &rewritten_callee_ref_spans) {
                                named_specs.push(raw);
                            }
                        } else {
                            named_specs.push(raw);
                        }
                    }
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => {
                        has_namespace = true;
                    }
                }
            }

            if !touched_this_decl || has_namespace {
                continue;
            }

            if !helper_added {
                named_specs.push(helper_name.to_string());
                helper_added = true;
            }

            let src_raw = &caller_text[decl.source.span.start as usize..decl.source.span.end as usize];
            let semi = if caller_text[decl.span.start as usize..decl.span.end as usize].trim_end().ends_with(';') { ";" } else { "" };
            let replacement = match (default_spec, named_specs.is_empty()) {
                (Some(def), false) => format!("import {def}, {{ {} }} from {src_raw}{semi}", named_specs.join(", ")),
                (Some(def), true) => format!("import {def} from {src_raw}{semi}"),
                (None, false) => format!("import {{ {} }} from {src_raw}{semi}", named_specs.join(", ")),
                (None, true) => return None,
            };
            edits.push((decl.span.start, decl.span.end, replacement));
        }

        if helper_added { Some(edits) } else { None }
    })?
}

fn symbol_has_other_uses(
    semantic: &oxc_semantic::Semantic<'_>,
    sym: Option<SymbolId>,
    rewritten_callee_ref_spans: &BTreeSet<(u32, u32)>,
) -> bool {
    let Some(sym_id) = sym else { return true };
    let nodes = semantic.nodes();
    for reference in semantic.scoping().get_resolved_references(sym_id) {
        let sp = nodes.get_node(reference.node_id()).span();
        if !rewritten_callee_ref_spans.contains(&(sp.start, sp.end)) {
            return true;
        }
    }
    false
}

fn pick_fresh_across_files(program: &Program, files: &BTreeSet<FileId>, base: &str) -> Option<String> {
    let mut combined_text = String::new();
    for &f in files {
        let text = program.snapshot.text(&program.files[f].path)?;
        combined_text.push_str(text);
        combined_text.push('\n');
    }
    let empty = BTreeSet::new();
    Some(fresh_ident(&empty, &combined_text, base))
}

fn capitalize_first(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) => format!("{}{}", c.to_ascii_uppercase(), chars.as_str()),
        None => String::new(),
    }
}

fn is_clean_js_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$') && !JS_RESERVED.contains(&s)
}

fn sanitize_ident_base(key: &str, idx: usize) -> String {
    let mut out = String::new();
    let mut cap_next = false;
    for ch in key.chars() {
        if ch.is_ascii_alphanumeric() {
            if out.is_empty() && ch.is_ascii_digit() {
                out.push_str("opt");
            }
            if cap_next {
                out.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                out.push(ch);
            }
        } else {
            cap_next = !out.is_empty();
        }
    }
    if out.is_empty() || !is_clean_js_ident(&out) { format!("opt{}", idx + 1) } else { out }
}

fn alloc_param_name(base: &str, used: &mut BTreeSet<String>) -> String {
    if !used.contains(base) && !contains_ident("", base) {
        used.insert(base.to_string());
        return base.to_string();
    }
    for n in 2..=999 {
        let cand = format!("{base}{n}");
        if !used.contains(&cand) {
            used.insert(cand.clone());
            return cand;
        }
    }
    let fallback = format!("{base}_param");
    used.insert(fallback.clone());
    fallback
}

fn is_ts_source_path(path: &RepoPath) -> bool {
    let s = path.as_str();
    !s.ends_with(".d.ts") && [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| s.ends_with(ext))
}

fn is_exact_optional_property_types(program: &Program, file: FileId) -> bool {
    let pkg_dir = program.workspace.package_of(&program.files[file].path).map_or("", |p| p.dir.as_str());
    let Some(cfg_path) = join(pkg_dir, "tsconfig.json").map(RepoPath::new) else { return false };
    program.snapshot.configs.options.get(&cfg_path).and_then(|opts| opts.get("exactOptionalPropertyTypes").as_bool()).unwrap_or(false)
}

fn static_property_key(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        _ => None,
    }
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}

fn detect_statement_semicolon(text: &str, decl_span: (u32, u32)) -> &'static str {
    let slice = text.get(decl_span.0 as usize..decl_span.1 as usize).unwrap_or("");
    let mut with_semi = 0usize;
    let mut without_semi = 0usize;
    for line in slice.lines() {
        let t = line.trim();
        if t.starts_with("return ") || t.starts_with("this.") || t.starts_with("const ") {
            if t.ends_with(';') {
                with_semi += 1;
            } else {
                without_semi += 1;
            }
        }
    }
    if without_semi > with_semi { "" } else { ";" }
}

fn detect_indent(text: &str) -> &'static str {
    for line in text.lines() {
        if line.starts_with('\t') {
            return "\t";
        }
        if line.starts_with("    ") && !line.starts_with("     ") {
            return "    ";
        }
        if line.starts_with("  ") && !line.starts_with("   ") {
            return "  ";
        }
    }
    "  "
}

fn after_statement_line_end(text: &str, end: u32) -> u32 {
    let mut pos = (end as usize).min(text.len());
    let bytes = text.as_bytes();
    while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b';') {
        pos += 1;
    }
    if pos < bytes.len() && bytes[pos] == b'\r' {
        pos += 1;
    }
    if pos < bytes.len() && bytes[pos] == b'\n' {
        pos += 1;
    }
    pos as u32
}

fn coalesce_zero_width_edits(mut edits: Vec<(u32, u32, String)>) -> Vec<(u32, u32, String)> {
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut merged: Vec<(u32, u32, String)> = Vec::with_capacity(edits.len());
    for (s, e, text) in edits {
        if s == e
            && let Some(last) = merged.last_mut()
            && last.0 == s
            && last.1 == e
        {
            last.2.push_str(&text);
            continue;
        }
        merged.push((s, e, text));
    }
    merged
}

fn detect_quote_style(program: &Program, file: FileId, text: &str) -> char {
    for line in text.lines() {
        let trimmed = line.trim();
        if (trimmed.starts_with("import ") || trimmed.starts_with("export "))
            && let Some(idx) = trimmed.rfind("from ")
        {
            let rest = trimmed[idx + 5..].trim_start();
            if rest.starts_with('"') {
                return '"';
            }
            if rest.starts_with('\'') {
                return '\'';
            }
        }
    }
    let pkg_dir = program.workspace.package_of(&program.files[file].path).map(|p| p.dir.as_str());
    for (other_id, facts) in program.files.iter().enumerate() {
        if other_id == file || facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if program.workspace.package_of(&facts.path).map(|p| p.dir.as_str()) != pkg_dir {
            continue;
        }
        if let Some(other_text) = program.snapshot.text(&facts.path) {
            for line in other_text.lines() {
                let trimmed = line.trim();
                if (trimmed.starts_with("import ") || trimmed.starts_with("export "))
                    && let Some(idx) = trimmed.rfind("from ")
                {
                    let rest = trimmed[idx + 5..].trim_start();
                    if rest.starts_with('"') {
                        return '"';
                    }
                    if rest.starts_with('\'') {
                        return '\'';
                    }
                }
            }
        }
    }
    '\''
}

fn detect_import_semicolon(program: &Program, file: FileId, text: &str) -> &'static str {
    for line in text.lines() {
        let trimmed = line.trim();
        if (trimmed.starts_with("import ") || trimmed.starts_with("export ")) && trimmed.contains("from ") {
            return if trimmed.ends_with(';') { ";" } else { "" };
        }
    }
    let pkg_dir = program.workspace.package_of(&program.files[file].path).map(|p| p.dir.as_str());
    for (other_id, facts) in program.files.iter().enumerate() {
        if other_id == file || facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if program.workspace.package_of(&facts.path).map(|p| p.dir.as_str()) != pkg_dir {
            continue;
        }
        if let Some(other_text) = program.snapshot.text(&facts.path) {
            for line in other_text.lines() {
                let trimmed = line.trim();
                if (trimmed.starts_with("import ") || trimmed.starts_with("export ")) && trimmed.contains("from ") {
                    return if trimmed.ends_with(';') { ";" } else { "" };
                }
            }
        }
    }
    ";"
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExtStyle {
    Js,
    Ts,
    None,
}

fn detect_ext_style(program: &Program, from_file: FileId, to_file: FileId) -> ExtStyle {
    let check_file = |fid: FileId| -> Option<ExtStyle> {
        let mut js = 0usize;
        let mut ts = 0usize;
        let mut bare = 0usize;
        for imp in &program.files[fid].imports {
            if !imp.specifier.starts_with('.') {
                continue;
            }
            if imp.specifier.ends_with(".js") || imp.specifier.ends_with(".mjs") || imp.specifier.ends_with(".cjs") {
                js += 1;
            } else if imp.specifier.ends_with(".ts")
                || imp.specifier.ends_with(".tsx")
                || imp.specifier.ends_with(".mts")
                || imp.specifier.ends_with(".cts")
            {
                ts += 1;
            } else {
                bare += 1;
            }
        }
        if js + ts + bare == 0 {
            return None;
        }
        if js >= ts && js >= bare {
            Some(ExtStyle::Js)
        } else if ts >= bare {
            Some(ExtStyle::Ts)
        } else {
            Some(ExtStyle::None)
        }
    };

    if let Some(style) = check_file(from_file).or_else(|| check_file(to_file)) {
        return style;
    }
    let pkg_dir = program.workspace.package_of(&program.files[from_file].path).map(|p| p.dir.as_str());
    let mut js = 0usize;
    let mut ts = 0usize;
    let mut bare = 0usize;
    for facts in &program.files {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if program.workspace.package_of(&facts.path).map(|p| p.dir.as_str()) != pkg_dir {
            continue;
        }
        for imp in &facts.imports {
            if !imp.specifier.starts_with('.') {
                continue;
            }
            if imp.specifier.ends_with(".js") || imp.specifier.ends_with(".mjs") || imp.specifier.ends_with(".cjs") {
                js += 1;
            } else if imp.specifier.ends_with(".ts")
                || imp.specifier.ends_with(".tsx")
                || imp.specifier.ends_with(".mts")
                || imp.specifier.ends_with(".cts")
            {
                ts += 1;
            } else {
                bare += 1;
            }
        }
    }
    if js + ts + bare > 0 {
        return if js >= ts && js >= bare {
            ExtStyle::Js
        } else if ts >= bare {
            ExtStyle::Ts
        } else {
            ExtStyle::None
        };
    }
    if let Some(dir) = pkg_dir
        && let Some(cfg_path) = join(dir, "tsconfig.json").map(RepoPath::new)
        && let Some(opts) = program.snapshot.configs.options.get(&cfg_path)
        && let Some(mr) = opts.get("moduleResolution").as_str()
        && matches!(mr.to_ascii_lowercase().as_str(), "nodenext" | "node16")
    {
        return ExtStyle::Js;
    }
    ExtStyle::None
}

/// Compute a clean, normalized relative module specifier from `from_file` to `to_file`:
/// always starts with `./` or `../`, never emits `/./` or bare package paths.
fn normalized_relative_specifier(program: &Program, from_file: FileId, to_file: FileId) -> String {
    let style = detect_ext_style(program, from_file, to_file);
    let from = &program.files[from_file].path;
    let to = &program.files[to_file].path;
    let from_parts: Vec<&str> = from.as_str().split('/').filter(|s| !s.is_empty() && *s != ".").collect();
    let to_parts: Vec<&str> = to.as_str().split('/').filter(|s| !s.is_empty() && *s != ".").collect();
    let from_dir = &from_parts[..from_parts.len().saturating_sub(1)];
    let to_dir = &to_parts[..to_parts.len().saturating_sub(1)];
    let to_name = to_parts.last().copied().unwrap_or("");

    let mut common = 0usize;
    while common < from_dir.len() && common < to_dir.len() && from_dir[common] == to_dir[common] {
        common += 1;
    }
    let mut segs: Vec<&str> = vec![".."; from_dir.len() - common];
    segs.extend_from_slice(&to_dir[common..]);

    let final_name = match style {
        ExtStyle::Ts => to_name.to_string(),
        ExtStyle::Js => {
            if let Some((stem, ext)) = to_name.rsplit_once('.') {
                let suffix = match ext {
                    "mts" | "mjs" => ".mjs",
                    "cts" | "cjs" => ".cjs",
                    _ => ".js",
                };
                format!("{stem}{suffix}")
            } else {
                to_name.to_string()
            }
        }
        ExtStyle::None => strip_known_ext(to_name).to_string(),
    };

    if segs.is_empty() {
        format!("./{final_name}")
    } else if segs[0] == ".." {
        format!("{}/{final_name}", segs.join("/"))
    } else {
        format!("./{}/{final_name}", segs.join("/"))
    }
}
