//! Front-end Oxc AST extractor for `--study redaction` (Log Redaction Traversal Disagreement
//! Prover). Extracts object-redaction walkers, their own-property traversal / cloning / caching
//! semantics, and same-file or cross-file downstream log/formatter sinks as parser-free plain data.
//! Keeps all Oxc parser inspection strictly inside `src/front/`.

use crate::front::local::{LineIndex, callee_name, key_name};
use crate::model::{ExportSource, FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ForStatementLeft, Function, ImportDeclarationSpecifier, ObjectPropertyKind,
    PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const STRUCTURAL_STRING_ALLOWLIST: &[&str] = &[
    "",
    ".",
    ",",
    ":",
    "/",
    "-",
    "_",
    "[REDACTED]",
    "***",
    "****",
    "[MASKED]",
    "[CENSORED]",
    "[Circular]",
    "object",
    "string",
    "symbol",
    "number",
    "boolean",
    "function",
    "undefined",
    "util",
    "node:util",
    "nodejs.util.inspect.custom",
    "__proto__",
    "cause",
    "errors",
    "error",
    "suppressed",
    "log",
    "info",
    "warn",
    "debug",
    "stdout",
    "stderr",
    "utf8",
    "utf-8",
];

const CONSOLE_FORMAT_METHODS: &[&str] = &["log", "info", "warn", "error", "dir", "debug"];

const PREFILTER_TOKENS: &[&str] = &[
    "Object.keys",
    "Object.entries",
    "getOwnPropertyNames",
    "getOwnPropertySymbols",
    "Reflect.ownKeys",
    " in ",
    "inspect",
    "console.",
    "JSON.stringify",
    "Proxy",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactionSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FormatterKind {
    UtilInspect,
    ConsoleLog,
    StdoutInspect,
    JsonStringify,
}

impl FormatterKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::UtilInspect => "util.inspect",
            Self::ConsoleLog => "console.log",
            Self::StdoutInspect => "process.stdout.write(util.inspect(...))",
            Self::JsonStringify => "JSON.stringify",
        }
    }

    pub fn prints_enum_symbols(self) -> bool {
        !matches!(self, Self::JsonStringify)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormatterSinkIr {
    pub kind: FormatterKind,
    pub show_hidden: bool,
    pub depth: Option<usize>,
    pub site: RedactionSite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CopyStrategy {
    PreservesSymbols {
        identity_when_unchanged: bool,
        plain_preserves_enum_symbols: bool,
        non_plain_preserves_enum_symbols: bool,
        non_plain_preserves_non_enum_symbols: bool,
    },
    InPlaceMutation,
    FreshStringOnly {
        identity_when_unchanged: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisitedCacheKind {
    None,
    ContextKeyed,
    IdentityOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpaqueBlockerKind {
    CustomInspectHook,
    OpaqueProxy,
    UnresolvedInspectDepth,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueBlocker {
    pub kind: OpaqueBlockerKind,
    pub site: RedactionSite,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactorModel {
    pub walks_string_keys: bool,
    pub walks_enum_symbols: bool,
    pub filters_enum_symbols: bool,
    pub strips_symbols: bool,
    pub copy_strategy: CopyStrategy,
    pub omits_matched: bool,
    pub case_insensitive: bool,
    pub supports_dotted_paths: bool,
    pub visited_cache: VisitedCacheKind,
    pub traversal_op: String,
    pub clone_op: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactionPairIr {
    pub id_key: String,
    pub redactor_path: String,
    pub redactor_name: String,
    pub redactor_digest: String,
    pub sink_path: String,
    pub consumer_name: String,
    pub sink_digest: String,
    pub model: RedactorModel,
    pub primary_sink: FormatterSinkIr,
    pub has_json_sibling: bool,
    pub json_sibling_site: Option<RedactionSite>,
    pub redactor_decl_site: RedactionSite,
    pub traversal_site: RedactionSite,
    pub symbol_traversal_site: Option<RedactionSite>,
    pub clone_site: Option<RedactionSite>,
    pub policy_site: Option<RedactionSite>,
    pub opaque_blocker: Option<OpaqueBlocker>,
}

/// Extracts all paired object-redactor and downstream formatter-sink IR records from `program`.
pub fn extract_program(program: &Program) -> Vec<RedactionPairIr> {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    for (idx, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), idx);
    }

    // Pass 1: extract candidate redactors from every eligible source file.
    let mut redactors: Vec<RedactorDef> = Vec::new();
    for (idx, file) in program.files.iter().enumerate() {
        if !is_eligible_file(file.kind, file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !might_contain_redactor(text) {
            continue;
        }
        extract_file_redactors(idx, file.path.as_str(), text, &mut redactors);
    }

    if redactors.is_empty() {
        return Vec::new();
    }

    let mut by_file_export: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    let mut by_file_local: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    for (idx, r) in redactors.iter().enumerate() {
        by_file_local.entry((r.file_id, r.local_name.clone())).or_insert(idx);
        for exp in &r.exported_names {
            by_file_export.entry((r.file_id, exp.clone())).or_insert(idx);
        }
    }

    // Pass 2: link redactors to same-file and cross-file downstream formatter sinks.
    let mut pairs: Vec<RedactionPairIr> = Vec::new();
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();

    for (idx, file) in program.files.iter().enumerate() {
        if !is_eligible_file(file.kind, file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !might_contain_sink(text) {
            continue;
        }
        let file_id = idx;
        let imported_redactors = resolve_imported_redactors(program, file_id, &path_to_id, &by_file_export);
        let local_redactors: BTreeMap<String, usize> =
            redactors.iter().enumerate().filter(|(_, r)| r.file_id == file_id).map(|(i, r)| (r.local_name.clone(), i)).collect();

        if imported_redactors.is_empty() && local_redactors.is_empty() {
            continue;
        }

        extract_file_sinks(
            file_id,
            file.path.as_str(),
            text,
            &redactors,
            &imported_redactors,
            &local_redactors,
            &mut seen_keys,
            &mut pairs,
        );
    }

    pairs.sort_by(|a, b| a.id_key.cmp(&b.id_key));
    pairs
}

fn is_eligible_file(kind: FileKind, path: &str) -> bool {
    if kind != FileKind::Source {
        return false;
    }
    !path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn might_contain_redactor(text: &str) -> bool {
    PREFILTER_TOKENS[..6].iter().any(|tok| text.contains(tok))
}

fn might_contain_sink(text: &str) -> bool {
    text.contains("inspect") || text.contains("console.") || text.contains("JSON.stringify") || text.contains("Proxy")
}

// ---------------------------------------------------------------------------
// Pass 1: Redactor definition extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct RedactorDef {
    file_id: FileId,
    path: String,
    digest: String,
    local_name: String,
    exported_names: Vec<String>,
    decl_site: RedactionSite,
    traversal_site: RedactionSite,
    symbol_traversal_site: Option<RedactionSite>,
    clone_site: Option<RedactionSite>,
    policy_site: Option<RedactionSite>,
    opaque_blocker: Option<OpaqueBlocker>,
    model: RedactorModel,
}

#[derive(Debug, Default, Clone)]
struct RawUnitFacts {
    walks_string_keys: bool,
    string_traversal_kind: Option<&'static str>,
    traversal_span: Option<Span>,

    walks_enum_symbols: bool,
    filters_enum_symbols: bool,
    strips_symbols: bool,
    symbol_traversal_span: Option<Span>,

    returns_identity_when_unchanged: bool,
    uses_spread_copy: bool,
    spread_guarded_by_plain_proto: bool,
    uses_object_assign: bool,
    assign_guarded_by_plain_proto: bool,
    uses_descriptor_clone: bool,
    mutates_in_place: bool,
    builds_fresh_string_clone: bool,
    clone_span: Option<Span>,

    has_key_policy: bool,
    policy_span: Option<Span>,
    has_mask_literal_or_censor: bool,
    omits_matched: bool,
    case_insensitive: bool,
    supports_dotted_paths: bool,
    has_recursion_or_object_descent: bool,

    has_context_map_cache: bool,
    has_identity_cache: bool,

    called_local_fns: BTreeSet<String>,
    called_this_methods: BTreeSet<String>,
    opaque_blocker: Option<(OpaqueBlockerKind, Span, String)>,
}

impl RawUnitFacts {
    fn merge_from(&mut self, other: &RawUnitFacts) {
        self.walks_string_keys |= other.walks_string_keys;
        if self.string_traversal_kind.is_none() {
            self.string_traversal_kind = other.string_traversal_kind;
        }
        if self.traversal_span.is_none() {
            self.traversal_span = other.traversal_span;
        }
        self.walks_enum_symbols |= other.walks_enum_symbols;
        self.filters_enum_symbols |= other.filters_enum_symbols;
        self.strips_symbols |= other.strips_symbols;
        if self.symbol_traversal_span.is_none() {
            self.symbol_traversal_span = other.symbol_traversal_span;
        }
        self.returns_identity_when_unchanged |= other.returns_identity_when_unchanged;
        self.uses_spread_copy |= other.uses_spread_copy;
        self.spread_guarded_by_plain_proto |= other.spread_guarded_by_plain_proto;
        self.uses_object_assign |= other.uses_object_assign;
        self.assign_guarded_by_plain_proto |= other.assign_guarded_by_plain_proto;
        self.uses_descriptor_clone |= other.uses_descriptor_clone;
        self.mutates_in_place |= other.mutates_in_place;
        self.builds_fresh_string_clone |= other.builds_fresh_string_clone;
        if self.clone_span.is_none() {
            self.clone_span = other.clone_span;
        }
        self.has_key_policy |= other.has_key_policy;
        if self.policy_span.is_none() {
            self.policy_span = other.policy_span;
        }
        self.has_mask_literal_or_censor |= other.has_mask_literal_or_censor;
        self.omits_matched |= other.omits_matched;
        self.case_insensitive |= other.case_insensitive;
        self.supports_dotted_paths |= other.supports_dotted_paths;
        self.has_recursion_or_object_descent |= other.has_recursion_or_object_descent;
        self.has_context_map_cache |= other.has_context_map_cache;
        self.has_identity_cache |= other.has_identity_cache;
        if self.opaque_blocker.is_none() {
            self.opaque_blocker = other.opaque_blocker.clone();
        }
    }

    fn qualifies_as_redactor(&self) -> bool {
        let walks_any = self.walks_string_keys || self.walks_enum_symbols;
        let has_action = self.has_mask_literal_or_censor || self.omits_matched;
        walks_any && self.has_recursion_or_object_descent && self.has_key_policy && has_action
    }
}

struct TopLevelUnit {
    name: String,
    exported_names: Vec<String>,
    span: Span,
    facts: RawUnitFacts,
}

fn extract_file_redactors(file_id: FileId, path: &str, text: &str, out: &mut Vec<RedactorDef>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));

    let mut named_exports: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut default_export_ident: Option<String> = None;
    for stmt in &parsed.program.body {
        match stmt {
            Statement::ExportNamedDeclaration(decl) => {
                for spec in &decl.specifiers {
                    let local = spec.local.name().to_string();
                    let exported = spec.exported.name().to_string();
                    named_exports.entry(local).or_default().push(exported);
                }
            }
            Statement::ExportDefaultDeclaration(decl) => {
                if let ExportDefaultDeclarationKind::Identifier(id) = &decl.declaration {
                    default_export_ident = Some(id.name.to_string());
                }
            }
            _ => {}
        }
    }

    let mut units: Vec<TopLevelUnit> = Vec::new();
    let mut unit_idx_by_name: BTreeMap<String, usize> = BTreeMap::new();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    let name = id.name.to_string();
                    let mut exports = named_exports.get(&name).cloned().unwrap_or_default();
                    if default_export_ident.as_deref() == Some(name.as_str()) {
                        exports.push("default".to_string());
                    }
                    let facts = analyze_function_decl(f, &name);
                    unit_idx_by_name.insert(name.clone(), units.len());
                    units.push(TopLevelUnit { name, exported_names: exports, span: f.span, facts });
                }
            }
            Statement::VariableDeclaration(decl) => {
                collect_var_units(decl, false, &named_exports, default_export_ident.as_deref(), &mut units, &mut unit_idx_by_name);
            }
            Statement::ClassDeclaration(cls) => {
                if let Some(id) = &cls.id {
                    let name = id.name.to_string();
                    let mut exports = named_exports.get(&name).cloned().unwrap_or_default();
                    if default_export_ident.as_deref() == Some(name.as_str()) {
                        exports.push("default".to_string());
                    }
                    if let Some(unit) = analyze_class_as_redactor(cls, &name, exports) {
                        unit_idx_by_name.insert(name, units.len());
                        units.push(unit);
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let name = id.name.to_string();
                        let mut exports = named_exports.get(&name).cloned().unwrap_or_default();
                        if !exports.contains(&name) {
                            exports.push(name.clone());
                        }
                        let facts = analyze_function_decl(f, &name);
                        unit_idx_by_name.insert(name.clone(), units.len());
                        units.push(TopLevelUnit { name, exported_names: exports, span: f.span, facts });
                    }
                }
                Declaration::VariableDeclaration(vdecl) => {
                    collect_var_units(vdecl, true, &named_exports, default_export_ident.as_deref(), &mut units, &mut unit_idx_by_name);
                }
                Declaration::ClassDeclaration(cls) => {
                    if let Some(id) = &cls.id {
                        let name = id.name.to_string();
                        let mut exports = named_exports.get(&name).cloned().unwrap_or_default();
                        if !exports.contains(&name) {
                            exports.push(name.clone());
                        }
                        if let Some(unit) = analyze_class_as_redactor(cls, &name, exports) {
                            unit_idx_by_name.insert(name, units.len());
                            units.push(unit);
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    let facts = analyze_function_decl(f, &name);
                    unit_idx_by_name.insert(name.clone(), units.len());
                    units.push(TopLevelUnit { name, exported_names: vec!["default".to_string()], span: f.span, facts });
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    let name = cls.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    if let Some(unit) = analyze_class_as_redactor(cls, &name, vec!["default".to_string()]) {
                        unit_idx_by_name.insert(name, units.len());
                        units.push(unit);
                    }
                }
                _ => {
                    if let Some(expr) = exp.declaration.as_expression() {
                        match expr.get_inner_expression() {
                            Expression::ArrowFunctionExpression(arrow) => {
                                let facts = analyze_arrow(arrow, "default");
                                units.push(TopLevelUnit {
                                    name: "default".to_string(),
                                    exported_names: vec!["default".to_string()],
                                    span: arrow.span,
                                    facts,
                                });
                            }
                            Expression::FunctionExpression(f) => {
                                let name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                                let facts = analyze_function_decl(f, &name);
                                units.push(TopLevelUnit { name, exported_names: vec!["default".to_string()], span: f.span, facts });
                            }
                            _ => {}
                        }
                    }
                }
            },
            _ => {}
        }
    }

    // Merge same-file helper calls (up to 4 hops) so modular redactors that split `redactObject`
    // and `visitProperty` across top-level functions are recognized as one unit.
    let base_facts: Vec<RawUnitFacts> = units.iter().map(|u| u.facts.clone()).collect();
    let mut merged_facts: Vec<RawUnitFacts> = base_facts.clone();
    for (idx, unit) in units.iter().enumerate() {
        let mut visited_helpers: BTreeSet<usize> = BTreeSet::from([idx]);
        let mut frontier: Vec<String> = unit.facts.called_local_fns.iter().cloned().collect();
        for _ in 0..4 {
            let mut next_frontier = Vec::new();
            for callee in frontier {
                if let Some(&helper_idx) = unit_idx_by_name.get(&callee)
                    && !base_facts[helper_idx].qualifies_as_redactor()
                    && visited_helpers.insert(helper_idx)
                {
                    merged_facts[idx].merge_from(&base_facts[helper_idx]);
                    if base_facts[helper_idx].called_local_fns.contains(&units[helper_idx].name)
                        || base_facts[helper_idx].called_local_fns.contains(&unit.name)
                    {
                        merged_facts[idx].has_recursion_or_object_descent = true;
                    }
                    next_frontier.extend(base_facts[helper_idx].called_local_fns.iter().cloned());
                }
            }
            if next_frontier.is_empty() {
                break;
            }
            frontier = next_frontier;
        }
    }

    // Collect names of private partial helpers absorbed into an exported redactor so we do not duplicate.
    let mut absorbed_helpers: BTreeSet<String> = BTreeSet::new();
    for (idx, unit) in units.iter().enumerate() {
        if !unit.exported_names.is_empty() && merged_facts[idx].qualifies_as_redactor() {
            for callee in &unit.facts.called_local_fns {
                if let Some(&helper_idx) = unit_idx_by_name.get(callee)
                    && units[helper_idx].exported_names.is_empty()
                    && !base_facts[helper_idx].qualifies_as_redactor()
                {
                    absorbed_helpers.insert(callee.clone());
                }
            }
        }
    }

    for (idx, unit) in units.iter().enumerate() {
        if unit.exported_names.is_empty() && absorbed_helpers.contains(&unit.name) {
            continue;
        }
        let facts = &merged_facts[idx];
        if !facts.qualifies_as_redactor() {
            continue;
        }
        let model = build_redactor_model(facts);
        let decl_site = make_site(path, text, &lines, unit.span, "redactor declaration");
        let traversal_site = facts
            .traversal_span
            .map(|sp| make_site(path, text, &lines, sp, "object property traversal"))
            .unwrap_or_else(|| decl_site.clone());
        let symbol_traversal_site = facts.symbol_traversal_span.map(|sp| make_site(path, text, &lines, sp, "symbol property traversal"));
        let clone_site = facts.clone_span.map(|sp| make_site(path, text, &lines, sp, "output object construction"));
        let policy_site = facts.policy_span.map(|sp| make_site(path, text, &lines, sp, "key masking policy"));
        let opaque_blocker = facts.opaque_blocker.as_ref().map(|(kind, sp, detail)| OpaqueBlocker {
            kind: *kind,
            site: make_site(path, text, &lines, *sp, "opaque redactor construct"),
            detail: detail.clone(),
        });

        out.push(RedactorDef {
            file_id,
            path: path.to_string(),
            digest: digest.clone(),
            local_name: unit.name.clone(),
            exported_names: unit.exported_names.clone(),
            decl_site,
            traversal_site,
            symbol_traversal_site,
            clone_site,
            policy_site,
            opaque_blocker,
            model,
        });
    }
}

fn collect_var_units(
    decl: &VariableDeclaration<'_>,
    exported: bool,
    named_exports: &BTreeMap<String, Vec<String>>,
    default_export_ident: Option<&str>,
    units: &mut Vec<TopLevelUnit>,
    unit_idx_by_name: &mut BTreeMap<String, usize>,
) {
    for d in &decl.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.to_string();
        let mut exports = named_exports.get(&name).cloned().unwrap_or_default();
        if exported && !exports.contains(&name) {
            exports.push(name.clone());
        }
        if default_export_ident == Some(name.as_str()) && !exports.iter().any(|e| e == "default") {
            exports.push("default".to_string());
        }
        let facts = match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(arrow) => Some(analyze_arrow(arrow, &name)),
            Expression::FunctionExpression(f) => Some(analyze_function_decl(f, &name)),
            Expression::ClassExpression(cls) => {
                if let Some(u) = analyze_class_as_redactor(cls, &name, exports.clone()) {
                    unit_idx_by_name.insert(name.clone(), units.len());
                    units.push(u);
                }
                None
            }
            _ => None,
        };
        if let Some(facts) = facts {
            unit_idx_by_name.insert(name.clone(), units.len());
            units.push(TopLevelUnit { name, exported_names: exports, span: d.span, facts });
        }
    }
}

fn analyze_class_as_redactor(cls: &Class<'_>, class_name: &str, exported_names: Vec<String>) -> Option<TopLevelUnit> {
    let mut method_facts: BTreeMap<String, RawUnitFacts> = BTreeMap::new();
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(mname) = key_name(&m.key)
            && let Some(body) = &m.value.body
        {
            let params = extract_param_names(&m.value.params.items);
            let mut ctx = UnitScanCtx::new(mname.to_string(), params);
            ctx.scan_stmts(&body.statements);
            method_facts.insert(mname.to_string(), ctx.facts);
        }
    }
    let mut combined = RawUnitFacts::default();
    for f in method_facts.values() {
        combined.merge_from(f);
    }
    if combined.qualifies_as_redactor() {
        Some(TopLevelUnit { name: class_name.to_string(), exported_names, span: cls.span, facts: combined })
    } else {
        None
    }
}

fn analyze_function_decl(f: &Function<'_>, name: &str) -> RawUnitFacts {
    let params = extract_param_names(&f.params.items);
    let mut ctx = UnitScanCtx::new(name.to_string(), params);
    if let Some(body) = &f.body {
        ctx.scan_stmts(&body.statements);
    }
    ctx.facts
}

fn analyze_arrow(arrow: &oxc_ast::ast::ArrowFunctionExpression<'_>, name: &str) -> RawUnitFacts {
    let params = extract_param_names(&arrow.params.items);
    let mut ctx = UnitScanCtx::new(name.to_string(), params);
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(body) => ctx.scan_stmts(&body.statements),
        other => {
            if let Some(expr) = other.as_expression() {
                ctx.scan_expr(expr);
            }
        }
    }
    ctx.facts
}

fn extract_param_names(items: &[oxc_ast::ast::FormalParameter<'_>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in items {
        collect_binding_idents(&p.pattern, &mut out);
    }
    out
}

fn collect_binding_idents(pat: &BindingPattern<'_>, out: &mut BTreeSet<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            out.insert(id.name.to_string());
        }
        BindingPattern::AssignmentPattern(assign) => collect_binding_idents(&assign.left, out),
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_idents(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_idents(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in &arr.elements {
                if let Some(pat) = elem.as_binding_pattern() {
                    collect_binding_idents(pat, out);
                }
            }
            if let Some(rest) = &arr.rest {
                collect_binding_idents(&rest.argument, out);
            }
        }
    }
}

struct UnitScanCtx {
    root_name: String,
    facts: RawUnitFacts,
    /// Stack of active function parameter/alias sets (each nested closure adds its own frame).
    param_frames: Vec<BTreeSet<String>>,
    /// Identifiers assigned to fresh empty objects `{}` / `Object.create(...)` in current scope.
    fresh_obj_vars: BTreeSet<String>,
    /// Identifiers initialized with `new Map()` or `new WeakMap()`.
    map_vars: BTreeSet<String>,
    /// Identifiers initialized with nested maps (`visited.get(...)`).
    nested_map_vars: BTreeSet<String>,
    /// Identifiers known to be local nested helper functions.
    nested_fn_names: BTreeSet<String>,
    /// Nesting depth of `if` branches guarding `getPrototypeOf(...) === Object.prototype`.
    plain_proto_guard_depth: usize,
    /// Nesting depth of `if` branches checking a primitive/null guard (`typeof x !== 'object'`).
    primitive_guard_depth: usize,
    /// Whether we are currently inside an `if` branch (for detecting conditional unchanged return).
    cond_branch_depth: usize,
    /// Nesting depth of `for..of` over `Object.getOwnPropertySymbols(...)`.
    sym_loop_depth: usize,
}

impl UnitScanCtx {
    fn new(root_name: String, root_params: BTreeSet<String>) -> Self {
        Self {
            root_name,
            facts: RawUnitFacts::default(),
            param_frames: vec![root_params],
            fresh_obj_vars: BTreeSet::new(),
            map_vars: BTreeSet::new(),
            nested_map_vars: BTreeSet::new(),
            nested_fn_names: BTreeSet::new(),
            plain_proto_guard_depth: 0,
            primitive_guard_depth: 0,
            cond_branch_depth: 0,
            sym_loop_depth: 0,
        }
    }

    fn current_params(&self) -> Option<&BTreeSet<String>> {
        self.param_frames.last()
    }

    fn is_input_param(&self, ident: &str) -> bool {
        self.current_params().is_some_and(|set| set.contains(ident)) && !self.fresh_obj_vars.contains(ident)
    }

    fn add_param_alias(&mut self, alias: String) {
        if let Some(frame) = self.param_frames.last_mut() {
            frame.insert(alias);
        }
    }

    fn scan_stmts(&mut self, stmts: &[Statement<'_>]) {
        for stmt in stmts {
            self.scan_stmt(stmt);
        }
    }

    fn scan_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(b) => self.scan_stmts(&b.body),
            Statement::VariableDeclaration(decl) => self.scan_var_decl(decl),
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    self.nested_fn_names.insert(id.name.to_string());
                }
                let params = extract_param_names(&f.params.items);
                self.param_frames.push(params);
                if let Some(body) = &f.body {
                    self.scan_stmts(&body.statements);
                }
                self.param_frames.pop();
            }
            Statement::ExpressionStatement(es) => self.scan_expr(&es.expression),
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    let inner = arg.get_inner_expression();
                    if let Expression::Identifier(id) = inner {
                        let name = id.name.as_str();
                        if self.cond_branch_depth > 0 && self.primitive_guard_depth == 0 && self.is_input_param(name) {
                            self.facts.returns_identity_when_unchanged = true;
                            if self.facts.clone_span.is_none() {
                                self.facts.clone_span = Some(ret.span);
                            }
                        }
                    }
                    if let Expression::ConditionalExpression(cond) = inner {
                        let cons_is_param = matches!(cond.consequent.get_inner_expression(), Expression::Identifier(id) if self.is_input_param(id.name.as_str()));
                        let alt_is_param = matches!(cond.alternate.get_inner_expression(), Expression::Identifier(id) if self.is_input_param(id.name.as_str()));
                        if (cons_is_param || alt_is_param) && !is_primitive_or_null_guard(&cond.test) {
                            self.facts.returns_identity_when_unchanged = true;
                            if self.facts.clone_span.is_none() {
                                self.facts.clone_span = Some(ret.span);
                            }
                        }
                    }
                    if is_mask_string_expr(inner) {
                        self.facts.has_mask_literal_or_censor = true;
                    }
                    // Returning a censor/mask value (outer parameter, module const, or string literal)
                    // inside a conditional branch while not returning the traversed object parameter.
                    if self.cond_branch_depth > 0
                        && let Expression::Identifier(id) = inner
                        && (is_censor_param_name(id.name.as_str())
                            || (!self.is_input_param(id.name.as_str())
                                && !self.fresh_obj_vars.contains(id.name.as_str())
                                && !self.nested_fn_names.contains(id.name.as_str())
                                && !self.map_vars.contains(id.name.as_str())
                                && !self.nested_map_vars.contains(id.name.as_str())
                                && self.param_frames.first().is_some_and(|root| root.contains(id.name.as_str()))))
                    {
                        self.facts.has_mask_literal_or_censor = true;
                    }
                    self.scan_expr(arg);
                }
            }
            Statement::IfStatement(if_stmt) => {
                self.scan_expr(&if_stmt.test);
                let is_plain_guard = is_plain_proto_test(&if_stmt.test);
                let is_prim_guard = is_primitive_or_null_guard(&if_stmt.test);
                let is_key_guard = is_key_policy_test(&if_stmt.test)
                    || matches!(if_stmt.test.get_inner_expression(), Expression::CallExpression(c) if matches!(c.callee.get_inner_expression(), Expression::Identifier(id) if self.nested_fn_names.contains(id.name.as_str())));
                if is_key_guard {
                    self.facts.has_key_policy = true;
                    if self.facts.policy_span.is_none() {
                        self.facts.policy_span = Some(if_stmt.test.span());
                    }
                    // If the matched branch returns a value (e.g. a configured mask parameter or string)
                    // or executes `continue` (omitting the property), record the action.
                    if branch_omits_via_continue(&if_stmt.consequent) {
                        self.facts.omits_matched = true;
                    }
                    if branch_returns_non_object_mask(&if_stmt.consequent, self.current_params()) {
                        self.facts.has_mask_literal_or_censor = true;
                    }
                }
                if is_plain_guard {
                    self.plain_proto_guard_depth += 1;
                }
                if is_prim_guard {
                    self.primitive_guard_depth += 1;
                }
                self.cond_branch_depth += 1;
                self.scan_stmt(&if_stmt.consequent);
                self.cond_branch_depth -= 1;
                if is_prim_guard {
                    self.primitive_guard_depth -= 1;
                }
                if is_plain_guard {
                    self.plain_proto_guard_depth -= 1;
                }
                if let Some(alt) = &if_stmt.alternate {
                    self.cond_branch_depth += 1;
                    self.scan_stmt(alt);
                    self.cond_branch_depth -= 1;
                }
            }
            Statement::ForOfStatement(f) => {
                let over_syms = expr_contains_get_own_property_symbols(&f.right);
                self.scan_expr(&f.right);
                if over_syms {
                    self.sym_loop_depth += 1;
                }
                self.scan_stmt(&f.body);
                if over_syms {
                    self.sym_loop_depth -= 1;
                }
            }
            Statement::ForInStatement(f) => {
                self.facts.walks_string_keys = true;
                if self.facts.string_traversal_kind.is_none() {
                    self.facts.string_traversal_kind = Some("for..in");
                }
                if self.facts.traversal_span.is_none() {
                    self.facts.traversal_span = Some(f.span);
                }
                self.scan_expr(&f.right);
                self.scan_stmt(&f.body);
            }
            Statement::ForStatement(f) => {
                if let Some(init) = &f.init {
                    match init {
                        oxc_ast::ast::ForStatementInit::VariableDeclaration(d) => self.scan_var_decl(d),
                        other => {
                            if let Some(expr) = other.as_expression() {
                                self.scan_expr(expr);
                            }
                        }
                    }
                }
                if let Some(test) = &f.test {
                    self.scan_expr(test);
                }
                if let Some(update) = &f.update {
                    self.scan_expr(update);
                }
                self.scan_stmt(&f.body);
            }
            Statement::WhileStatement(w) => {
                self.scan_expr(&w.test);
                self.scan_stmt(&w.body);
            }
            Statement::DoWhileStatement(w) => {
                self.scan_stmt(&w.body);
                self.scan_expr(&w.test);
            }
            Statement::TryStatement(t) => {
                self.scan_stmts(&t.block.body);
                if let Some(h) = &t.handler {
                    self.scan_stmts(&h.body.body);
                }
                if let Some(fin) = &t.finalizer {
                    self.scan_stmts(&fin.body);
                }
            }
            Statement::SwitchStatement(s) => {
                self.scan_expr(&s.discriminant);
                for case in &s.cases {
                    if let Some(t) = &case.test {
                        self.scan_expr(t);
                    }
                    self.scan_stmts(&case.consequent);
                }
            }
            Statement::LabeledStatement(l) => self.scan_stmt(&l.body),
            _ => {}
        }
    }

    fn scan_var_decl(&mut self, decl: &VariableDeclaration<'_>) {
        for d in &decl.declarations {
            if let Some(init) = &d.init {
                let inner = init.get_inner_expression();
                if let BindingPattern::BindingIdentifier(id) = &d.id {
                    let vname = id.name.to_string();
                    match inner {
                        Expression::Identifier(src) if self.is_input_param(src.name.as_str()) => {
                            self.add_param_alias(vname.clone());
                        }
                        Expression::ObjectExpression(obj) if obj.properties.is_empty() => {
                            self.fresh_obj_vars.insert(vname.clone());
                            self.facts.builds_fresh_string_clone = true;
                            if self.facts.clone_span.is_none() {
                                self.facts.clone_span = Some(obj.span);
                            }
                        }
                        Expression::CallExpression(call) if is_object_create_empty(call) => {
                            self.fresh_obj_vars.insert(vname.clone());
                            self.facts.builds_fresh_string_clone = true;
                            if self.facts.clone_span.is_none() {
                                self.facts.clone_span = Some(call.span);
                            }
                        }
                        Expression::NewExpression(ne) => {
                            if let Some(ctor) = callee_name(&ne.callee)
                                && (ctor == "WeakMap" || ctor == "Map")
                            {
                                self.map_vars.insert(vname.clone());
                            }
                        }
                        Expression::CallExpression(call) => {
                            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                                && m.property.name.as_str() == "get"
                                && let Expression::Identifier(recv) = m.object.get_inner_expression()
                                && self.map_vars.contains(recv.name.as_str())
                            {
                                self.nested_map_vars.insert(vname.clone());
                            }
                        }
                        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {
                            self.nested_fn_names.insert(vname.clone());
                        }
                        _ => {}
                    }
                }
                self.scan_expr(init);
            }
        }
    }

    fn scan_expr(&mut self, expr: &Expression<'_>) {
        let inner = expr.get_inner_expression();
        match inner {
            Expression::ObjectExpression(obj) => {
                let mut has_spread = false;
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::SpreadProperty(sp) => {
                            has_spread = true;
                            self.scan_expr(&sp.argument);
                        }
                        ObjectPropertyKind::ObjectProperty(p) => {
                            if is_custom_inspect_property_key(&p.key) {
                                self.record_opaque(
                                    OpaqueBlockerKind::CustomInspectHook,
                                    p.span,
                                    "custom util.inspect hook overrides default property traversal",
                                );
                            }
                            self.scan_expr(&p.value);
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            if is_custom_inspect_property_key(&m.key) {
                                self.record_opaque(
                                    OpaqueBlockerKind::CustomInspectHook,
                                    m.span,
                                    "custom util.inspect hook overrides default property traversal",
                                );
                            }
                            if let Some(body) = &m.value.body {
                                self.scan_stmts(&body.statements);
                            }
                        }
                    }
                }
                if has_spread {
                    self.facts.uses_spread_copy = true;
                    if self.plain_proto_guard_depth > 0 {
                        self.facts.spread_guarded_by_plain_proto = true;
                    }
                    if self.facts.clone_span.is_none() {
                        self.facts.clone_span = Some(obj.span);
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    match elem {
                        oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) => self.scan_expr(&sp.argument),
                        oxc_ast::ast::ArrayExpressionElement::Elision(_) => {}
                        other => {
                            if let Some(e) = other.as_expression() {
                                self.scan_expr(e);
                            }
                        }
                    }
                }
            }
            Expression::CallExpression(call) => self.scan_call(call),
            Expression::NewExpression(ne) => {
                if callee_name(&ne.callee) == Some("Proxy") {
                    self.record_opaque(OpaqueBlockerKind::OpaqueProxy, ne.span, "Proxy trap intercepts ownKeys/get traversal dynamically");
                }
                self.scan_expr(&ne.callee);
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.scan_expr(e);
                    }
                }
            }
            Expression::AssignmentExpression(assign) => {
                match &assign.left {
                    AssignmentTarget::ComputedMemberExpression(cm) => {
                        if let Expression::Identifier(obj_id) = cm.object.get_inner_expression()
                            && self.is_input_param(obj_id.name.as_str())
                        {
                            self.facts.mutates_in_place = true;
                            if self.facts.clone_span.is_none() {
                                self.facts.clone_span = Some(assign.span);
                            }
                        }
                        if is_custom_inspect_expr(&cm.expression) {
                            self.record_opaque(
                                OpaqueBlockerKind::CustomInspectHook,
                                assign.span,
                                "custom util.inspect hook overrides default property traversal",
                            );
                        }
                        self.scan_expr(&cm.object);
                        self.scan_expr(&cm.expression);
                    }
                    AssignmentTarget::StaticMemberExpression(sm) => {
                        self.scan_expr(&sm.object);
                    }
                    _ => {}
                }
                if is_mask_string_expr(assign.right.get_inner_expression()) {
                    self.facts.has_mask_literal_or_censor = true;
                }
                if self.cond_branch_depth > 0
                    && let Expression::Identifier(id) = assign.right.get_inner_expression()
                    && is_censor_param_name(id.name.as_str())
                {
                    self.facts.has_mask_literal_or_censor = true;
                }
                self.scan_expr(&assign.right);
            }
            Expression::UnaryExpression(u) => {
                if u.operator == UnaryOperator::Delete {
                    match u.argument.get_inner_expression() {
                        Expression::ComputedMemberExpression(cm) => {
                            if self.sym_loop_depth > 0 {
                                self.facts.strips_symbols = true;
                                if self.facts.symbol_traversal_span.is_none() {
                                    self.facts.symbol_traversal_span = Some(u.span);
                                }
                            } else {
                                self.facts.omits_matched = true;
                            }
                            if let Expression::Identifier(obj_id) = cm.object.get_inner_expression()
                                && self.is_input_param(obj_id.name.as_str())
                            {
                                self.facts.mutates_in_place = true;
                                if self.facts.clone_span.is_none() {
                                    self.facts.clone_span = Some(u.span);
                                }
                            }
                        }
                        Expression::StaticMemberExpression(_) => {
                            self.facts.omits_matched = true;
                        }
                        _ => {}
                    }
                }
                self.scan_expr(&u.argument);
            }
            Expression::BinaryExpression(bin) => {
                if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                    && (is_typeof_object_expr(&bin.left) || is_typeof_object_expr(&bin.right))
                {
                    self.facts.has_recursion_or_object_descent = true;
                }
                self.scan_expr(&bin.left);
                self.scan_expr(&bin.right);
            }
            Expression::LogicalExpression(log) => {
                self.scan_expr(&log.left);
                self.scan_expr(&log.right);
            }
            Expression::ConditionalExpression(cond) => {
                if is_key_policy_test(&cond.test) {
                    self.facts.has_key_policy = true;
                    if self.facts.policy_span.is_none() {
                        self.facts.policy_span = Some(cond.test.span());
                    }
                    if is_mask_string_expr(cond.consequent.get_inner_expression())
                        || is_mask_string_expr(cond.alternate.get_inner_expression())
                    {
                        self.facts.has_mask_literal_or_censor = true;
                    }
                }
                self.scan_expr(&cond.test);
                self.cond_branch_depth += 1;
                self.scan_expr(&cond.consequent);
                self.scan_expr(&cond.alternate);
                self.cond_branch_depth -= 1;
            }
            Expression::SequenceExpression(seq) => {
                for e in &seq.expressions {
                    self.scan_expr(e);
                }
            }
            Expression::ChainExpression(chain) => match &chain.expression {
                ChainElement::CallExpression(call) => self.scan_call(call),
                ChainElement::StaticMemberExpression(m) => self.scan_expr(&m.object),
                ChainElement::ComputedMemberExpression(m) => {
                    self.scan_expr(&m.object);
                    self.scan_expr(&m.expression);
                }
                ChainElement::TSNonNullExpression(nn) => self.scan_expr(&nn.expression),
                ChainElement::PrivateFieldExpression(pf) => self.scan_expr(&pf.object),
            },
            Expression::StaticMemberExpression(m) => self.scan_expr(&m.object),
            Expression::ComputedMemberExpression(m) => {
                self.scan_expr(&m.object);
                self.scan_expr(&m.expression);
            }
            Expression::TemplateLiteral(tpl) => {
                if tpl.quasis.iter().any(|q| q.value.raw.contains('.')) && !tpl.expressions.is_empty() {
                    self.facts.supports_dotted_paths = true;
                }
                for e in &tpl.expressions {
                    self.scan_expr(e);
                }
            }
            Expression::ArrowFunctionExpression(arrow) => {
                let params = extract_param_names(&arrow.params.items);
                self.param_frames.push(params);
                match &arrow.body {
                    ArrowFunctionBody::FunctionBody(b) => self.scan_stmts(&b.statements),
                    other => {
                        if let Some(e) = other.as_expression() {
                            self.scan_expr(e);
                        }
                    }
                }
                self.param_frames.pop();
            }
            Expression::FunctionExpression(f) => {
                let params = extract_param_names(&f.params.items);
                self.param_frames.push(params);
                if let Some(body) = &f.body {
                    self.scan_stmts(&body.statements);
                }
                self.param_frames.pop();
            }
            Expression::AwaitExpression(a) => self.scan_expr(&a.argument),
            Expression::RegExpLiteral(re) if re.regex.flags.contains(oxc_ast::ast::RegExpFlags::I) => {
                self.facts.case_insensitive = true;
            }
            _ => {}
        }
    }

    fn scan_call(&mut self, call: &CallExpression<'_>) {
        let callee_inner = call.callee.get_inner_expression();
        match callee_inner {
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if name == self.root_name || self.nested_fn_names.contains(name) {
                    self.facts.has_recursion_or_object_descent = true;
                } else {
                    self.facts.called_local_fns.insert(name.to_string());
                }
                if self.sym_loop_depth > 0 && (name == self.root_name || self.nested_fn_names.contains(name)) {
                    self.facts.walks_enum_symbols = true;
                }
            }
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                let obj = m.object.get_inner_expression();
                if let Expression::Identifier(recv) = obj {
                    match (recv.name.as_str(), prop) {
                        ("Object", "keys") => {
                            self.facts.walks_string_keys = true;
                            if self.facts.string_traversal_kind.is_none() {
                                self.facts.string_traversal_kind = Some("Object.keys");
                            }
                            if self.facts.traversal_span.is_none() {
                                self.facts.traversal_span = Some(call.span);
                            }
                        }
                        ("Object", "entries") => {
                            self.facts.walks_string_keys = true;
                            if self.facts.string_traversal_kind.is_none() {
                                self.facts.string_traversal_kind = Some("Object.entries");
                            }
                            if self.facts.traversal_span.is_none() {
                                self.facts.traversal_span = Some(call.span);
                            }
                        }
                        ("Object", "getOwnPropertyNames") => {
                            self.facts.walks_string_keys = true;
                            if self.facts.string_traversal_kind.is_none() {
                                self.facts.string_traversal_kind = Some("Object.getOwnPropertyNames");
                            }
                            if self.facts.traversal_span.is_none() {
                                self.facts.traversal_span = Some(call.span);
                            }
                        }
                        ("Object", "getOwnPropertySymbols") => {
                            // Marked as symbol traversal; if a symbol loop only deletes symbols,
                            // `strips_symbols` is set separately.
                            self.facts.walks_enum_symbols = true;
                            if self.facts.symbol_traversal_span.is_none() {
                                self.facts.symbol_traversal_span = Some(call.span);
                            }
                        }
                        ("Reflect", "ownKeys") => {
                            self.facts.walks_string_keys = true;
                            self.facts.walks_enum_symbols = true;
                            if self.facts.string_traversal_kind.is_none() {
                                self.facts.string_traversal_kind = Some("Reflect.ownKeys");
                            }
                            if self.facts.traversal_span.is_none() {
                                self.facts.traversal_span = Some(call.span);
                            }
                            if self.facts.symbol_traversal_span.is_none() {
                                self.facts.symbol_traversal_span = Some(call.span);
                            }
                        }
                        ("Object", "assign") => {
                            if call.arguments.len() >= 2 {
                                self.facts.uses_object_assign = true;
                                if self.plain_proto_guard_depth > 0 {
                                    self.facts.assign_guarded_by_plain_proto = true;
                                }
                                if self.facts.clone_span.is_none() {
                                    self.facts.clone_span = Some(call.span);
                                }
                            }
                        }
                        ("Object", "getOwnPropertyDescriptors") => {
                            self.facts.uses_descriptor_clone = true;
                            if self.facts.clone_span.is_none() {
                                self.facts.clone_span = Some(call.span);
                            }
                        }
                        ("Object", "defineProperty") => {
                            if call.arguments.get(1).and_then(Argument::as_expression).is_some_and(is_custom_inspect_expr) {
                                self.record_opaque(
                                    OpaqueBlockerKind::CustomInspectHook,
                                    call.span,
                                    "Object.defineProperty attaches a custom util.inspect hook",
                                );
                            }
                        }
                        ("Reflect", "deleteProperty") => {
                            if self.sym_loop_depth > 0 {
                                self.facts.strips_symbols = true;
                            } else {
                                self.facts.omits_matched = true;
                            }
                        }
                        _ => {}
                    }
                    // Visited cache detection on Map / WeakMap
                    if prop == "get" && self.nested_map_vars.contains(recv.name.as_str()) {
                        self.facts.has_context_map_cache = true;
                    } else if prop == "get" && self.map_vars.contains(recv.name.as_str()) {
                        // If the argument is a context string (JSON.stringify / path), this is the outer map.
                        let arg_is_context = call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| {
                            matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name.as_str().contains("context") || id.name.as_str().contains("path"))
                        });
                        if arg_is_context {
                            self.facts.has_context_map_cache = true;
                        } else {
                            self.facts.has_identity_cache = true;
                        }
                    }
                } else if matches!(obj, Expression::ThisExpression(_)) {
                    self.facts.called_this_methods.insert(prop.to_string());
                    self.facts.has_recursion_or_object_descent = true;
                }

                // General method checks
                match prop {
                    "propertyIsEnumerable" => {
                        self.facts.filters_enum_symbols = true;
                    }
                    "toLowerCase" | "toUpperCase" => {
                        self.facts.case_insensitive = true;
                    }
                    "split" => {
                        if call.arguments.first().and_then(Argument::as_expression).is_some_and(
                            |e| matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some(".")),
                        ) {
                            self.facts.supports_dotted_paths = true;
                        }
                    }
                    "has" | "includes" | "test" | "some" => {
                        // Key policy lookups (Set.has, Array.includes, RegExp.test, dottedPaths.some)
                        if !self.map_vars.contains(receiver_ident_name(obj).unwrap_or(""))
                            && !self.nested_map_vars.contains(receiver_ident_name(obj).unwrap_or(""))
                            && receiver_ident_name(obj) != Some("ancestors")
                        {
                            self.facts.has_key_policy = true;
                            if self.facts.policy_span.is_none() {
                                self.facts.policy_span = Some(call.span);
                            }
                        }
                    }
                    "set" if !self.map_vars.contains(receiver_ident_name(obj).unwrap_or("")) => {}
                    _ => {}
                }
            }
            _ => {}
        }

        self.scan_expr(&call.callee);
        for arg in &call.arguments {
            if let Some(e) = arg.as_expression() {
                if is_mask_string_expr(e.get_inner_expression()) {
                    self.facts.has_mask_literal_or_censor = true;
                }
                self.scan_expr(e);
            }
        }
    }

    fn record_opaque(&mut self, kind: OpaqueBlockerKind, span: Span, detail: &str) {
        if self.facts.opaque_blocker.is_none() {
            self.facts.opaque_blocker = Some((kind, span, detail.to_string()));
        }
    }
}

fn build_redactor_model(f: &RawUnitFacts) -> RedactorModel {
    // If symbols are stripped via delete inside a getOwnPropertySymbols loop, they are not
    // walked-and-preserved; they are explicitly stripped.
    let walks_enum_symbols = f.walks_enum_symbols && !f.strips_symbols;

    let copy_strategy =
        if f.mutates_in_place && !f.uses_spread_copy && !f.uses_object_assign && !f.uses_descriptor_clone && !f.builds_fresh_string_clone {
            CopyStrategy::InPlaceMutation
        } else if f.uses_spread_copy || f.uses_object_assign || f.uses_descriptor_clone {
            let plain_preserves = f.uses_spread_copy || f.uses_object_assign || f.uses_descriptor_clone;
            let non_plain_preserves = f.uses_descriptor_clone
                || (f.uses_spread_copy && !f.spread_guarded_by_plain_proto)
                || (f.uses_object_assign && !f.assign_guarded_by_plain_proto);
            CopyStrategy::PreservesSymbols {
                identity_when_unchanged: f.returns_identity_when_unchanged,
                plain_preserves_enum_symbols: plain_preserves,
                non_plain_preserves_enum_symbols: non_plain_preserves,
                non_plain_preserves_non_enum_symbols: f.uses_descriptor_clone,
            }
        } else if f.builds_fresh_string_clone {
            CopyStrategy::FreshStringOnly { identity_when_unchanged: f.returns_identity_when_unchanged }
        } else {
            CopyStrategy::PreservesSymbols {
                identity_when_unchanged: true,
                plain_preserves_enum_symbols: true,
                non_plain_preserves_enum_symbols: true,
                non_plain_preserves_non_enum_symbols: false,
            }
        };

    let visited_cache = if f.has_context_map_cache {
        VisitedCacheKind::ContextKeyed
    } else if f.has_identity_cache {
        VisitedCacheKind::IdentityOnly
    } else {
        VisitedCacheKind::None
    };

    let base_trav = f.string_traversal_kind.unwrap_or("Object.keys");
    let traversal_op = if base_trav == "Reflect.ownKeys" {
        "Reflect.ownKeys".to_string()
    } else if walks_enum_symbols {
        if f.filters_enum_symbols {
            format!("{base_trav} + Object.getOwnPropertySymbols (enumerable)")
        } else {
            format!("{base_trav} + Object.getOwnPropertySymbols")
        }
    } else if f.strips_symbols {
        format!("{base_trav} + delete own symbols")
    } else {
        format!("{base_trav} (string keys only)")
    };

    let clone_op = match copy_strategy {
        CopyStrategy::InPlaceMutation => "in-place mutation".to_string(),
        CopyStrategy::FreshStringOnly { identity_when_unchanged: false } => "fresh string-only object clone".to_string(),
        CopyStrategy::FreshStringOnly { identity_when_unchanged: true } => {
            "fresh string-only clone + identity return when unchanged".to_string()
        }
        CopyStrategy::PreservesSymbols { identity_when_unchanged, .. } => {
            let mut parts = Vec::new();
            if f.uses_spread_copy {
                parts.push("{ ...obj }");
            }
            if f.uses_object_assign {
                parts.push("Object.assign");
            }
            if f.uses_descriptor_clone {
                parts.push("Object.getOwnPropertyDescriptors");
            }
            if identity_when_unchanged {
                parts.push("identity return when unchanged");
            }
            if parts.is_empty() { "preserves source object".to_string() } else { parts.join(" + ") }
        }
    };

    RedactorModel {
        walks_string_keys: f.walks_string_keys,
        walks_enum_symbols,
        filters_enum_symbols: f.filters_enum_symbols,
        strips_symbols: f.strips_symbols,
        copy_strategy,
        omits_matched: f.omits_matched && !f.has_mask_literal_or_censor,
        case_insensitive: f.case_insensitive,
        supports_dotted_paths: f.supports_dotted_paths,
        visited_cache,
        traversal_op,
        clone_op,
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Import resolution + Formatter sink extraction
// ---------------------------------------------------------------------------

/// Maps `(imported_specifier, exported_name)` -> `redactor_idx` for `file_id`, following re-exports.
fn resolve_imported_redactors(
    program: &Program,
    file_id: FileId,
    path_to_id: &BTreeMap<&str, FileId>,
    by_file_export: &BTreeMap<(FileId, String), usize>,
) -> BTreeMap<(String, String), usize> {
    let mut out = BTreeMap::new();
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
        if imp.type_only {
            continue;
        }
        let Resolution::File(target_path) = res else { continue };
        let Some(&target_id) = path_to_id.get(target_path.as_str()) else { continue };
        // Direct exports from target_id
        for ((fid, exp_name), &r_idx) in by_file_export {
            if *fid == target_id {
                out.insert((imp.specifier.clone(), exp_name.clone()), r_idx);
            }
        }
        // Re-exports (up to 3 hops) through barrel files
        let target_file = &program.files[target_id];
        for exp in &target_file.exports {
            if let Some(r_idx) = follow_reexport(program, target_id, &exp.name, path_to_id, by_file_export, 3) {
                out.entry((imp.specifier.clone(), exp.name.clone())).or_insert(r_idx);
            }
        }
    }
    out
}

fn follow_reexport(
    program: &Program,
    file_id: FileId,
    export_name: &str,
    path_to_id: &BTreeMap<&str, FileId>,
    by_file_export: &BTreeMap<(FileId, String), usize>,
    depth: usize,
) -> Option<usize> {
    if let Some(&idx) = by_file_export.get(&(file_id, export_name.to_string())) {
        return Some(idx);
    }
    if depth == 0 {
        return None;
    }
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for exp in &file.exports {
        if exp.name != export_name {
            continue;
        }
        if let ExportSource::Reexport { import, name } = &exp.source
            && let Some(Resolution::File(next_path)) = resolutions.get(*import)
            && let Some(&next_id) = path_to_id.get(next_path.as_str())
        {
            return follow_reexport(program, next_id, name.as_str(), path_to_id, by_file_export, depth - 1);
        }
    }
    for &star_import in &file.stars {
        if let Some(Resolution::File(next_path)) = resolutions.get(star_import)
            && let Some(&next_id) = path_to_id.get(next_path.as_str())
            && let Some(idx) = follow_reexport(program, next_id, export_name, path_to_id, by_file_export, depth - 1)
        {
            return Some(idx);
        }
    }
    None
}

struct SinkFileEnv {
    /// Local identifier -> redactor index (imported or declared in this file).
    redactor_bindings: BTreeMap<String, usize>,
    /// Namespace import -> map of exported_name -> redactor index.
    namespace_redactors: BTreeMap<String, BTreeMap<String, usize>>,
    /// Identifiers imported as `inspect` from `util` / `node:util`.
    inspect_fns: BTreeSet<String>,
    /// Identifiers imported as `util` namespace from `util` / `node:util`.
    util_namespaces: BTreeSet<String>,
    /// File-level custom inspect hook or Proxy blocker.
    file_custom_inspect: Option<OpaqueBlocker>,
}

#[derive(Debug, Default)]
struct ConsumerUnitScan {
    redactor_indices: BTreeSet<usize>,
    inspect_sinks: Vec<FormatterSinkIr>,
    json_sinks: Vec<FormatterSinkIr>,
    opaque_blocker: Option<OpaqueBlocker>,
}

#[allow(clippy::too_many_arguments)]
fn extract_file_sinks(
    _file_id: FileId,
    path: &str,
    text: &str,
    redactors: &[RedactorDef],
    imported_redactors: &BTreeMap<(String, String), usize>,
    local_redactors: &BTreeMap<String, usize>,
    seen_keys: &mut BTreeSet<String>,
    pairs: &mut Vec<RedactionPairIr>,
) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let sink_digest = format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()));

    let mut env = SinkFileEnv {
        redactor_bindings: local_redactors.clone(),
        namespace_redactors: BTreeMap::new(),
        inspect_fns: BTreeSet::new(),
        util_namespaces: BTreeSet::new(),
        file_custom_inspect: None,
    };

    // Read imports & require() bindings for util.inspect and redactors.
    for stmt in &parsed.program.body {
        if let Statement::ImportDeclaration(imp) = stmt {
            let Some(spec) = imp.source.value.as_str() else { continue };
            let is_util = spec == "util" || spec == "node:util";
            if let Some(specs) = &imp.specifiers {
                for s in specs {
                    match s {
                        ImportDeclarationSpecifier::ImportSpecifier(named) => {
                            let imported_name = named.imported.name().to_string();
                            let local_name = named.local.name.to_string();
                            if is_util && imported_name == "inspect" {
                                env.inspect_fns.insert(local_name.clone());
                            }
                            if let Some(&r_idx) = imported_redactors.get(&(spec.to_string(), imported_name)) {
                                env.redactor_bindings.insert(local_name, r_idx);
                            }
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                            let local_name = def.local.name.to_string();
                            if is_util {
                                env.util_namespaces.insert(local_name.clone());
                            }
                            if let Some(&r_idx) = imported_redactors.get(&(spec.to_string(), "default".to_string())) {
                                env.redactor_bindings.insert(local_name, r_idx);
                            }
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                            let local_name = ns.local.name.to_string();
                            if is_util {
                                env.util_namespaces.insert(local_name.clone());
                            }
                            let mut map = BTreeMap::new();
                            for ((sp, exp), &r_idx) in imported_redactors {
                                if sp == spec {
                                    map.insert(exp.clone(), r_idx);
                                }
                            }
                            if !map.is_empty() {
                                env.namespace_redactors.insert(local_name, map);
                            }
                        }
                    }
                }
            }
        } else if let Statement::VariableDeclaration(vdecl) = stmt {
            scan_require_bindings(vdecl, imported_redactors, &mut env);
        }
    }

    // Track module-level factory instantiations: `const r = createRedactor(...)`.
    for stmt in &parsed.program.body {
        if let Statement::VariableDeclaration(vdecl) = stmt {
            collect_factory_instances(vdecl, &mut env.redactor_bindings, &env.namespace_redactors);
        }
    }

    // Check file-level custom inspect symbol hooks (e.g. class/helper defining [util.inspect.custom]).
    env.file_custom_inspect = find_file_custom_inspect_hook(&parsed.program.body, path, text, &lines);

    // Scan each class, top-level function, and module-level statements as consumer units.
    let mut module_scan = ConsumerUnitScan::default();
    let mut module_redacted_vars: BTreeMap<String, usize> = BTreeMap::new();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ClassDeclaration(cls) => {
                let cname = cls.id.as_ref().map_or_else(|| "AnonymousClass".to_string(), |i| i.name.to_string());
                let scan = scan_class_consumer(cls, path, text, &lines, &env);
                emit_consumer_pairs(&cname, path, &sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::ClassDeclaration(cls) => {
                    let cname = cls.id.as_ref().map_or_else(|| "AnonymousClass".to_string(), |i| i.name.to_string());
                    let scan = scan_class_consumer(cls, path, text, &lines, &env);
                    emit_consumer_pairs(&cname, path, &sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        let fname = id.name.to_string();
                        if !local_redactors.contains_key(&fname) {
                            let scan = scan_fn_consumer(f, path, text, &lines, &env);
                            emit_consumer_pairs(&fname, path, &sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
                        }
                    }
                }
                Declaration::VariableDeclaration(vdecl) => {
                    scan_var_consumers(vdecl, path, text, &lines, &env, local_redactors, &sink_digest, redactors, seen_keys, pairs);
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    let cname = cls.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    let scan = scan_class_consumer(cls, path, text, &lines, &env);
                    emit_consumer_pairs(&cname, path, &sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
                }
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let fname = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    if !local_redactors.contains_key(&fname) {
                        let scan = scan_fn_consumer(f, path, text, &lines, &env);
                        emit_consumer_pairs(&fname, path, &sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
                    }
                }
                _ => {}
            },
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    let fname = id.name.to_string();
                    if !local_redactors.contains_key(&fname) {
                        let scan = scan_fn_consumer(f, path, text, &lines, &env);
                        emit_consumer_pairs(&fname, path, &sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
                    }
                }
            }
            Statement::VariableDeclaration(vdecl) => {
                scan_var_consumers(vdecl, path, text, &lines, &env, local_redactors, &sink_digest, redactors, seen_keys, pairs);
                let mut walker = SinkBodyWalker::new(path, text, &lines, &env, &mut module_redacted_vars, &mut module_scan);
                walker.scan_var_decl(vdecl);
            }
            other => {
                let mut walker = SinkBodyWalker::new(path, text, &lines, &env, &mut module_redacted_vars, &mut module_scan);
                walker.scan_stmt(other);
            }
        }
    }

    emit_consumer_pairs("<module>", path, &sink_digest, &module_scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
}

fn scan_require_bindings(vdecl: &VariableDeclaration<'_>, imported_redactors: &BTreeMap<(String, String), usize>, env: &mut SinkFileEnv) {
    for d in &vdecl.declarations {
        let Some(init) = &d.init else { continue };
        let Expression::CallExpression(call) = init.get_inner_expression() else { continue };
        if callee_name(&call.callee) != Some("require") {
            continue;
        }
        let Some(Expression::StringLiteral(spec_lit)) =
            call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression)
        else {
            continue;
        };
        let Some(spec) = spec_lit.value.as_str() else { continue };
        let is_util = spec == "util" || spec == "node:util";
        match &d.id {
            BindingPattern::BindingIdentifier(id) => {
                if is_util {
                    env.util_namespaces.insert(id.name.to_string());
                }
                if let Some(&r_idx) = imported_redactors.get(&(spec.to_string(), "default".to_string())) {
                    env.redactor_bindings.insert(id.name.to_string(), r_idx);
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    if let Some(kname) = key_name(&prop.key)
                        && let BindingPattern::BindingIdentifier(local) = &prop.value
                    {
                        if is_util && kname == "inspect" {
                            env.inspect_fns.insert(local.name.to_string());
                        }
                        if let Some(&r_idx) = imported_redactors.get(&(spec.to_string(), kname.to_string())) {
                            env.redactor_bindings.insert(local.name.to_string(), r_idx);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_factory_instances(
    vdecl: &VariableDeclaration<'_>,
    bindings: &mut BTreeMap<String, usize>,
    ns_redactors: &BTreeMap<String, BTreeMap<String, usize>>,
) {
    for d in &vdecl.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        if let Some(r_idx) = expr_redactor_call(init.get_inner_expression(), bindings, ns_redactors, &BTreeMap::new()) {
            bindings.insert(id.name.to_string(), r_idx);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_var_consumers(
    vdecl: &VariableDeclaration<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    env: &SinkFileEnv,
    local_redactors: &BTreeMap<String, usize>,
    sink_digest: &str,
    redactors: &[RedactorDef],
    seen_keys: &mut BTreeSet<String>,
    pairs: &mut Vec<RedactionPairIr>,
) {
    for d in &vdecl.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let name = id.name.to_string();
        if local_redactors.contains_key(&name) {
            continue;
        }
        let Some(init) = &d.init else { continue };
        match init.get_inner_expression() {
            Expression::ArrowFunctionExpression(arrow) => {
                let mut scan = ConsumerUnitScan::default();
                let mut vars = BTreeMap::new();
                let mut walker = SinkBodyWalker::new(path, text, lines, env, &mut vars, &mut scan);
                match &arrow.body {
                    ArrowFunctionBody::FunctionBody(b) => walker.scan_stmts(&b.statements),
                    other => {
                        if let Some(e) = other.as_expression() {
                            walker.scan_expr(e);
                        }
                    }
                }
                emit_consumer_pairs(&name, path, sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
            }
            Expression::FunctionExpression(f) => {
                let scan = scan_fn_consumer(f, path, text, lines, env);
                emit_consumer_pairs(&name, path, sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
            }
            Expression::ClassExpression(cls) => {
                let scan = scan_class_consumer(cls, path, text, lines, env);
                emit_consumer_pairs(&name, path, sink_digest, &scan, &env.file_custom_inspect, redactors, seen_keys, pairs);
            }
            _ => {}
        }
    }
}

fn scan_fn_consumer(f: &Function<'_>, path: &str, text: &str, lines: &LineIndex<'_>, env: &SinkFileEnv) -> ConsumerUnitScan {
    let mut scan = ConsumerUnitScan::default();
    let mut vars = BTreeMap::new();
    if let Some(body) = &f.body {
        let mut walker = SinkBodyWalker::new(path, text, lines, env, &mut vars, &mut scan);
        walker.scan_stmts(&body.statements);
    }
    scan
}

fn scan_class_consumer(cls: &Class<'_>, path: &str, text: &str, lines: &LineIndex<'_>, env: &SinkFileEnv) -> ConsumerUnitScan {
    let mut scan = ConsumerUnitScan::default();
    let mut this_redactors: BTreeMap<String, usize> = BTreeMap::new();

    // First pass over class body: find `this.redactor = createRedactor(...)` or field initializers
    // and wrapper methods `redact(v) { return this.redactor(v); }`.
    for elem in &cls.body.body {
        match elem {
            ClassElement::PropertyDefinition(prop) => {
                if let Some(pname) = key_name(&prop.key)
                    && let Some(val) = &prop.value
                    && let Some(r_idx) =
                        expr_redactor_call(val.get_inner_expression(), &env.redactor_bindings, &env.namespace_redactors, &this_redactors)
                {
                    this_redactors.insert(pname.to_string(), r_idx);
                    scan.redactor_indices.insert(r_idx);
                }
            }
            ClassElement::MethodDefinition(m) => {
                if let Some(body) = &m.value.body {
                    collect_this_redactor_assigns(&body.statements, &env.redactor_bindings, &env.namespace_redactors, &mut this_redactors);
                }
            }
            _ => {}
        }
    }

    // Second pass: detect wrapper methods returning `this.<redactor>(...)` or `redactor(...)`.
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(mname) = key_name(&m.key)
            && let Some(body) = &m.value.body
            && let Some(r_idx) =
                find_returned_redactor_in_stmts(&body.statements, &env.redactor_bindings, &env.namespace_redactors, &this_redactors)
        {
            this_redactors.insert(mname.to_string(), r_idx);
            scan.redactor_indices.insert(r_idx);
        }
    }

    for &r_idx in this_redactors.values() {
        scan.redactor_indices.insert(r_idx);
    }

    // Third pass: scan all class methods for formatter sinks. If the class itself initializes and
    // invokes a redactor on its message pipeline (`this.redact(message)`), any `util.inspect` /
    // `console.*` / `JSON.stringify` in its formatting methods consumes that redacted message.
    let class_has_redactor = !this_redactors.is_empty();
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            let mut vars = BTreeMap::new();
            let mut walker = SinkBodyWalker::new(path, text, lines, env, &mut vars, &mut scan);
            walker.this_redactors = this_redactors.clone();
            walker.class_redactor_context = class_has_redactor;
            walker.scan_stmts(&body.statements);
        }
    }

    scan
}

fn collect_this_redactor_assigns(
    stmts: &[Statement<'_>],
    bindings: &BTreeMap<String, usize>,
    ns_redactors: &BTreeMap<String, BTreeMap<String, usize>>,
    this_redactors: &mut BTreeMap<String, usize>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => collect_this_redactor_assigns(&b.body, bindings, ns_redactors, this_redactors),
            Statement::IfStatement(i) => {
                collect_this_redactor_assigns(std::slice::from_ref(&i.consequent), bindings, ns_redactors, this_redactors);
                if let Some(alt) = &i.alternate {
                    collect_this_redactor_assigns(std::slice::from_ref(alt), bindings, ns_redactors, this_redactors);
                }
            }
            Statement::TryStatement(t) => {
                collect_this_redactor_assigns(&t.block.body, bindings, ns_redactors, this_redactors);
                if let Some(h) = &t.handler {
                    collect_this_redactor_assigns(&h.body.body, bindings, ns_redactors, this_redactors);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
                    && let AssignmentTarget::StaticMemberExpression(sm) = &assign.left
                    && matches!(sm.object.get_inner_expression(), Expression::ThisExpression(_))
                    && let Some(r_idx) = expr_redactor_call(assign.right.get_inner_expression(), bindings, ns_redactors, this_redactors)
                {
                    this_redactors.insert(sm.property.name.to_string(), r_idx);
                }
            }
            _ => {}
        }
    }
}

fn find_returned_redactor_in_stmts(
    stmts: &[Statement<'_>],
    bindings: &BTreeMap<String, usize>,
    ns_redactors: &BTreeMap<String, BTreeMap<String, usize>>,
    this_redactors: &BTreeMap<String, usize>,
) -> Option<usize> {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some(r_idx) = expr_redactor_call(arg.get_inner_expression(), bindings, ns_redactors, this_redactors)
                {
                    return Some(r_idx);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(r) = find_returned_redactor_in_stmts(&b.body, bindings, ns_redactors, this_redactors) {
                    return Some(r);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(r) =
                    find_returned_redactor_in_stmts(std::slice::from_ref(&i.consequent), bindings, ns_redactors, this_redactors)
                {
                    return Some(r);
                }
                if let Some(alt) = &i.alternate
                    && let Some(r) = find_returned_redactor_in_stmts(std::slice::from_ref(alt), bindings, ns_redactors, this_redactors)
                {
                    return Some(r);
                }
            }
            _ => {}
        }
    }
    None
}

struct SinkBodyWalker<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    env: &'a SinkFileEnv,
    local_redactors: BTreeMap<String, usize>,
    this_redactors: BTreeMap<String, usize>,
    redacted_vars: &'a mut BTreeMap<String, usize>,
    scan: &'a mut ConsumerUnitScan,
    class_redactor_context: bool,
    inside_stdout_write: bool,
}

impl<'a> SinkBodyWalker<'a> {
    fn new(
        path: &'a str,
        text: &'a str,
        lines: &'a LineIndex<'a>,
        env: &'a SinkFileEnv,
        redacted_vars: &'a mut BTreeMap<String, usize>,
        scan: &'a mut ConsumerUnitScan,
    ) -> Self {
        Self {
            path,
            text,
            lines,
            env,
            local_redactors: env.redactor_bindings.clone(),
            this_redactors: BTreeMap::new(),
            redacted_vars,
            scan,
            class_redactor_context: false,
            inside_stdout_write: false,
        }
    }

    fn scan_stmts(&mut self, stmts: &[Statement<'_>]) {
        for stmt in stmts {
            self.scan_stmt(stmt);
        }
    }

    fn scan_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(b) => self.scan_stmts(&b.body),
            Statement::VariableDeclaration(vdecl) => self.scan_var_decl(vdecl),
            Statement::ExpressionStatement(es) => self.scan_expr(&es.expression),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.scan_expr(arg);
                }
            }
            Statement::IfStatement(i) => {
                self.scan_expr(&i.test);
                self.scan_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.scan_stmt(alt);
                }
            }
            Statement::ForOfStatement(f) => {
                if let Some(r_idx) = self.expr_redacted_source(&f.right)
                    && let ForStatementLeft::VariableDeclaration(vd) = &f.left
                    && let Some(d) = vd.declarations.first()
                    && let BindingPattern::BindingIdentifier(id) = &d.id
                {
                    self.redacted_vars.insert(id.name.to_string(), r_idx);
                }
                self.scan_expr(&f.right);
                self.scan_stmt(&f.body);
            }
            Statement::ForStatement(f) => {
                if let Some(oxc_ast::ast::ForStatementInit::VariableDeclaration(d)) = &f.init {
                    self.scan_var_decl(d);
                }
                if let Some(t) = &f.test {
                    self.scan_expr(t);
                }
                if let Some(u) = &f.update {
                    self.scan_expr(u);
                }
                self.scan_stmt(&f.body);
            }
            Statement::TryStatement(t) => {
                self.scan_stmts(&t.block.body);
                if let Some(h) = &t.handler {
                    self.scan_stmts(&h.body.body);
                }
                if let Some(fin) = &t.finalizer {
                    self.scan_stmts(&fin.body);
                }
            }
            Statement::SwitchStatement(s) => {
                self.scan_expr(&s.discriminant);
                for c in &s.cases {
                    self.scan_stmts(&c.consequent);
                }
            }
            _ => {}
        }
    }

    fn scan_var_decl(&mut self, vdecl: &VariableDeclaration<'_>) {
        for d in &vdecl.declarations {
            if let Some(init) = &d.init {
                if let BindingPattern::BindingIdentifier(id) = &d.id {
                    let vname = id.name.to_string();
                    if let Some(r_idx) = self.expr_redacted_source(init) {
                        self.redacted_vars.insert(vname.clone(), r_idx);
                        self.local_redactors.entry(vname).or_insert(r_idx);
                        self.scan.redactor_indices.insert(r_idx);
                    }
                }
                self.scan_expr(init);
            }
        }
    }

    fn scan_expr(&mut self, expr: &Expression<'_>) {
        let inner = expr.get_inner_expression();
        match inner {
            Expression::AssignmentExpression(assign) => {
                if let Some(r_idx) = self.expr_redacted_source(&assign.right)
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                {
                    self.redacted_vars.insert(id.name.to_string(), r_idx);
                    self.scan.redactor_indices.insert(r_idx);
                }
                self.scan_expr(&assign.right);
            }
            Expression::CallExpression(call) => self.scan_call(call),
            Expression::NewExpression(ne) => {
                if callee_name(&ne.callee) == Some("Proxy") && self.scan.opaque_blocker.is_none() {
                    self.scan.opaque_blocker = Some(OpaqueBlocker {
                        kind: OpaqueBlockerKind::OpaqueProxy,
                        site: make_site(self.path, self.text, self.lines, ne.span, "opaque Proxy wrapper"),
                        detail: "Proxy intercepts property reads during formatting".to_string(),
                    });
                }
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.scan_expr(e);
                    }
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::SpreadProperty(sp) => self.scan_expr(&sp.argument),
                        ObjectPropertyKind::ObjectProperty(p) => {
                            if is_custom_inspect_property_key(&p.key) && self.scan.opaque_blocker.is_none() {
                                self.scan.opaque_blocker = Some(OpaqueBlocker {
                                    kind: OpaqueBlockerKind::CustomInspectHook,
                                    site: make_site(self.path, self.text, self.lines, p.span, "custom inspect hook"),
                                    detail: "custom Symbol.for('nodejs.util.inspect.custom') hook overrides util.inspect traversal"
                                        .to_string(),
                                });
                            }
                            self.scan_expr(&p.value);
                        }
                        ObjectPropertyKind::MethodProperty(m) => {
                            if is_custom_inspect_property_key(&m.key) && self.scan.opaque_blocker.is_none() {
                                self.scan.opaque_blocker = Some(OpaqueBlocker {
                                    kind: OpaqueBlockerKind::CustomInspectHook,
                                    site: make_site(self.path, self.text, self.lines, m.span, "custom inspect hook"),
                                    detail: "custom Symbol.for('nodejs.util.inspect.custom') hook overrides util.inspect traversal"
                                        .to_string(),
                                });
                            }
                            if let Some(b) = &m.value.body {
                                self.scan_stmts(&b.statements);
                            }
                        }
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    if let Some(e) = elem.as_expression() {
                        self.scan_expr(e);
                    } else if let oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) = elem {
                        self.scan_expr(&sp.argument);
                    }
                }
            }
            Expression::ConditionalExpression(c) => {
                self.scan_expr(&c.test);
                self.scan_expr(&c.consequent);
                self.scan_expr(&c.alternate);
            }
            Expression::LogicalExpression(l) => {
                self.scan_expr(&l.left);
                self.scan_expr(&l.right);
            }
            Expression::BinaryExpression(b) => {
                self.scan_expr(&b.left);
                self.scan_expr(&b.right);
            }
            Expression::TemplateLiteral(t) => {
                for e in &t.expressions {
                    self.scan_expr(e);
                }
            }
            Expression::AwaitExpression(a) => self.scan_expr(&a.argument),
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => self.scan_stmts(&b.statements),
                other => {
                    if let Some(e) = other.as_expression() {
                        self.scan_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(b) = &f.body {
                    self.scan_stmts(&b.statements);
                }
            }
            Expression::ChainExpression(c) => {
                if let ChainElement::CallExpression(call) = &c.expression {
                    self.scan_call(call);
                }
            }
            _ => {}
        }
    }

    fn scan_call(&mut self, call: &CallExpression<'_>) {
        // Track stdout/stderr write wrapping util.inspect(...)
        let is_std_write = is_process_std_write(call);
        if is_std_write {
            self.inside_stdout_write = true;
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    self.scan_expr(e);
                }
            }
            self.inside_stdout_write = false;
            return;
        }

        // Check if this call is a formatter sink
        if let Some(sink_kind) = self.classify_formatter_call(call) {
            let mut matched_redactor = None;
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression()
                    && let Some(r_idx) = self.expr_redacted_source(e)
                {
                    matched_redactor = Some(r_idx);
                    break;
                }
            }
            if matched_redactor.is_none() && self.class_redactor_context {
                matched_redactor = self.this_redactors.values().next().copied();
            }

            if let Some(r_idx) = matched_redactor {
                self.scan.redactor_indices.insert(r_idx);
                let (show_hidden, depth, unresolved_depth) = parse_inspect_options(call, sink_kind);
                if unresolved_depth && self.scan.opaque_blocker.is_none() {
                    self.scan.opaque_blocker = Some(OpaqueBlocker {
                        kind: OpaqueBlockerKind::UnresolvedInspectDepth,
                        site: make_site(self.path, self.text, self.lines, call.span, "unresolved inspect depth"),
                        detail: "util.inspect depth option is computed dynamically and cannot be bounded statically".to_string(),
                    });
                }
                let effective_kind = if sink_kind == FormatterKind::UtilInspect && self.inside_stdout_write {
                    FormatterKind::StdoutInspect
                } else {
                    sink_kind
                };
                let site = make_site(self.path, self.text, self.lines, call.span, effective_kind.label());
                let sink_ir = FormatterSinkIr { kind: effective_kind, show_hidden, depth, site };
                if effective_kind == FormatterKind::JsonStringify {
                    self.scan.json_sinks.push(sink_ir);
                } else {
                    self.scan.inspect_sinks.push(sink_ir);
                }
            }
        }

        // Propagate redacted array iteration: `redactedMessages.forEach(m => ...)`
        if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
            && matches!(m.property.name.as_str(), "forEach" | "map")
            && let Some(r_idx) = self.expr_redacted_source(&m.object)
            && let Some(first_arg) = call.arguments.first().and_then(Argument::as_expression)
        {
            match first_arg.get_inner_expression() {
                Expression::ArrowFunctionExpression(a) => {
                    if let Some(p) = a.params.items.first()
                        && let BindingPattern::BindingIdentifier(id) = &p.pattern
                    {
                        self.redacted_vars.insert(id.name.to_string(), r_idx);
                    }
                }
                Expression::FunctionExpression(f) => {
                    if let Some(p) = f.params.items.first()
                        && let BindingPattern::BindingIdentifier(id) = &p.pattern
                    {
                        self.redacted_vars.insert(id.name.to_string(), r_idx);
                    }
                }
                _ => {}
            }
        }

        self.scan_expr(&call.callee);
        for arg in &call.arguments {
            if let Some(e) = arg.as_expression() {
                self.scan_expr(e);
            }
        }
    }

    fn classify_formatter_call(&self, call: &CallExpression<'_>) -> Option<FormatterKind> {
        match call.callee.get_inner_expression() {
            Expression::Identifier(id) if self.env.inspect_fns.contains(id.name.as_str()) => Some(FormatterKind::UtilInspect),
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                match m.object.get_inner_expression() {
                    Expression::Identifier(recv) => {
                        let r = recv.name.as_str();
                        if r == "console" && CONSOLE_FORMAT_METHODS.contains(&prop) {
                            Some(FormatterKind::ConsoleLog)
                        } else if r == "JSON" && prop == "stringify" {
                            Some(FormatterKind::JsonStringify)
                        } else if prop == "inspect" && (self.env.util_namespaces.contains(r) || r == "util") {
                            Some(FormatterKind::UtilInspect)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn expr_redacted_source(&self, expr: &Expression<'_>) -> Option<usize> {
        let inner = expr.get_inner_expression();
        if let Some(r_idx) = expr_redactor_call(inner, &self.local_redactors, &self.env.namespace_redactors, &self.this_redactors) {
            return Some(r_idx);
        }
        match inner {
            Expression::Identifier(id) => self.redacted_vars.get(id.name.as_str()).copied(),
            Expression::CallExpression(call) => {
                // e.g. `messages.map(m => this.redact(m))` or `resolveMessage(safe)`
                if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                    && matches!(m.property.name.as_str(), "map" | "filter" | "slice")
                {
                    if let Some(r) = self.expr_redacted_source(&m.object) {
                        return Some(r);
                    }
                    if let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
                        && let Some(r) =
                            callback_calls_redactor(cb, &self.local_redactors, &self.env.namespace_redactors, &self.this_redactors)
                    {
                        return Some(r);
                    }
                }
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression()
                        && let Some(r) = self.expr_redacted_source(e)
                    {
                        return Some(r);
                    }
                }
                None
            }
            Expression::NewExpression(ne) => {
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression()
                        && let Some(r) = self.expr_redacted_source(e)
                    {
                        return Some(r);
                    }
                }
                None
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::SpreadProperty(sp) => {
                            if let Some(r) = self.expr_redacted_source(&sp.argument) {
                                return Some(r);
                            }
                        }
                        ObjectPropertyKind::ObjectProperty(p) => {
                            if let Some(r) = self.expr_redacted_source(&p.value) {
                                return Some(r);
                            }
                        }
                        ObjectPropertyKind::MethodProperty(_) => {}
                    }
                }
                None
            }
            Expression::ArrayExpression(arr) => {
                for elem in &arr.elements {
                    if let Some(e) = elem.as_expression()
                        && let Some(r) = self.expr_redacted_source(e)
                    {
                        return Some(r);
                    }
                }
                None
            }
            Expression::ConditionalExpression(c) => {
                self.expr_redacted_source(&c.consequent).or_else(|| self.expr_redacted_source(&c.alternate))
            }
            Expression::LogicalExpression(l) => self.expr_redacted_source(&l.left).or_else(|| self.expr_redacted_source(&l.right)),
            Expression::AwaitExpression(a) => self.expr_redacted_source(&a.argument),
            Expression::StaticMemberExpression(m) => self.expr_redacted_source(&m.object),
            Expression::ComputedMemberExpression(m) => self.expr_redacted_source(&m.object),
            _ => None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_consumer_pairs(
    consumer_name: &str,
    sink_path: &str,
    sink_digest: &str,
    scan: &ConsumerUnitScan,
    file_custom_inspect: &Option<OpaqueBlocker>,
    redactors: &[RedactorDef],
    seen_keys: &mut BTreeSet<String>,
    pairs: &mut Vec<RedactionPairIr>,
) {
    if scan.redactor_indices.is_empty() || (scan.inspect_sinks.is_empty() && scan.json_sinks.is_empty()) {
        return;
    }

    let primary_sink = if let Some(ins) = scan
        .inspect_sinks
        .iter()
        .find(|s| matches!(s.kind, FormatterKind::UtilInspect | FormatterKind::StdoutInspect))
        .or_else(|| scan.inspect_sinks.first())
    {
        ins.clone()
    } else if let Some(js) = scan.json_sinks.first() {
        js.clone()
    } else {
        return;
    };
    let has_json_sibling = !scan.inspect_sinks.is_empty() && !scan.json_sinks.is_empty();
    let json_sibling_site = if has_json_sibling { scan.json_sinks.first().map(|s| s.site.clone()) } else { None };

    for &r_idx in &scan.redactor_indices {
        let r = &redactors[r_idx];
        let id_key = format!("{}::{}->{}::{}", r.path, r.local_name, sink_path, consumer_name);
        if !seen_keys.insert(id_key.clone()) {
            continue;
        }
        let opaque_blocker = r
            .opaque_blocker
            .clone()
            .or_else(|| scan.opaque_blocker.clone())
            .or_else(|| if primary_sink.kind.prints_enum_symbols() { file_custom_inspect.clone() } else { None });

        pairs.push(RedactionPairIr {
            id_key,
            redactor_path: r.path.clone(),
            redactor_name: r.local_name.clone(),
            redactor_digest: r.digest.clone(),
            sink_path: sink_path.to_string(),
            consumer_name: consumer_name.to_string(),
            sink_digest: sink_digest.to_string(),
            model: r.model.clone(),
            primary_sink: primary_sink.clone(),
            has_json_sibling,
            json_sibling_site: json_sibling_site.clone(),
            redactor_decl_site: r.decl_site.clone(),
            traversal_site: r.traversal_site.clone(),
            symbol_traversal_site: r.symbol_traversal_site.clone(),
            clone_site: r.clone_site.clone(),
            policy_site: r.policy_site.clone(),
            opaque_blocker,
        });
    }
}

// ---------------------------------------------------------------------------
// AST predicates & sanitized excerpt helpers
// ---------------------------------------------------------------------------

fn expr_redactor_call(
    expr: &Expression<'_>,
    bindings: &BTreeMap<String, usize>,
    ns_redactors: &BTreeMap<String, BTreeMap<String, usize>>,
    this_redactors: &BTreeMap<String, usize>,
) -> Option<usize> {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::Identifier(id) => bindings.get(id.name.as_str()).copied(),
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                match m.object.get_inner_expression() {
                    Expression::ThisExpression(_) => this_redactors.get(prop).copied(),
                    Expression::Identifier(ns) => {
                        ns_redactors.get(ns.name.as_str()).and_then(|map| map.get(prop).copied()).or_else(|| {
                            // `redactor.redact(val)` where `redactor` is an instance of a redactor class
                            bindings.get(ns.name.as_str()).copied()
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        Expression::NewExpression(ne) => match ne.callee.get_inner_expression() {
            Expression::Identifier(id) => bindings.get(id.name.as_str()).copied(),
            Expression::StaticMemberExpression(m) => {
                if let Expression::Identifier(ns) = m.object.get_inner_expression() {
                    ns_redactors.get(ns.name.as_str()).and_then(|map| map.get(m.property.name.as_str()).copied())
                } else {
                    None
                }
            }
            _ => None,
        },
        Expression::ConditionalExpression(c) => expr_redactor_call(&c.consequent, bindings, ns_redactors, this_redactors)
            .or_else(|| expr_redactor_call(&c.alternate, bindings, ns_redactors, this_redactors)),
        Expression::LogicalExpression(l) => expr_redactor_call(&l.left, bindings, ns_redactors, this_redactors)
            .or_else(|| expr_redactor_call(&l.right, bindings, ns_redactors, this_redactors)),
        _ => None,
    }
}

fn callback_calls_redactor(
    cb: &Expression<'_>,
    bindings: &BTreeMap<String, usize>,
    ns_redactors: &BTreeMap<String, BTreeMap<String, usize>>,
    this_redactors: &BTreeMap<String, usize>,
) -> Option<usize> {
    match cb.get_inner_expression() {
        Expression::Identifier(id) => bindings.get(id.name.as_str()).copied(),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => find_returned_redactor_in_stmts(&b.statements, bindings, ns_redactors, this_redactors),
            other => other.as_expression().and_then(|e| expr_redactor_call(e, bindings, ns_redactors, this_redactors)),
        },
        Expression::FunctionExpression(f) => {
            f.body.as_ref().and_then(|b| find_returned_redactor_in_stmts(&b.statements, bindings, ns_redactors, this_redactors))
        }
        _ => None,
    }
}

fn find_file_custom_inspect_hook(stmts: &[Statement<'_>], path: &str, text: &str, lines: &LineIndex<'_>) -> Option<OpaqueBlocker> {
    if !text.contains("inspect.custom") {
        return None;
    }
    for stmt in stmts {
        if let Some(sp) = find_custom_inspect_in_stmt(stmt) {
            return Some(OpaqueBlocker {
                kind: OpaqueBlockerKind::CustomInspectHook,
                site: make_site(path, text, lines, sp, "custom inspect hook"),
                detail: "custom Symbol.for('nodejs.util.inspect.custom') hook overrides default util.inspect traversal".to_string(),
            });
        }
    }
    None
}

fn find_custom_inspect_in_stmt(stmt: &Statement<'_>) -> Option<Span> {
    match stmt {
        Statement::ClassDeclaration(cls) => find_custom_inspect_in_class(cls),
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::ClassDeclaration(cls) => find_custom_inspect_in_class(cls),
            Declaration::VariableDeclaration(vd) => find_custom_inspect_in_vdecl(vd),
            Declaration::FunctionDeclaration(f) => f.body.as_ref()?.statements.iter().find_map(find_custom_inspect_in_stmt),
            _ => None,
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(cls) => find_custom_inspect_in_class(cls),
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                f.body.as_ref()?.statements.iter().find_map(find_custom_inspect_in_stmt)
            }
            _ => None,
        },
        Statement::FunctionDeclaration(f) => f.body.as_ref()?.statements.iter().find_map(find_custom_inspect_in_stmt),
        Statement::VariableDeclaration(vd) => find_custom_inspect_in_vdecl(vd),
        Statement::BlockStatement(b) => b.body.iter().find_map(find_custom_inspect_in_stmt),
        Statement::ExpressionStatement(es) => find_custom_inspect_in_expr(&es.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(find_custom_inspect_in_expr),
        Statement::IfStatement(i) => {
            find_custom_inspect_in_stmt(&i.consequent).or_else(|| i.alternate.as_ref().and_then(find_custom_inspect_in_stmt))
        }
        _ => None,
    }
}

fn find_custom_inspect_in_class(cls: &Class<'_>) -> Option<Span> {
    for elem in &cls.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                if is_custom_inspect_property_key(&m.key) {
                    return Some(m.span);
                }
                if let Some(b) = &m.value.body
                    && let Some(sp) = b.statements.iter().find_map(find_custom_inspect_in_stmt)
                {
                    return Some(sp);
                }
            }
            ClassElement::PropertyDefinition(p) if is_custom_inspect_property_key(&p.key) => {
                return Some(p.span);
            }
            _ => {}
        }
    }
    None
}

fn find_custom_inspect_in_vdecl(vd: &VariableDeclaration<'_>) -> Option<Span> {
    for d in &vd.declarations {
        if let Some(init) = &d.init
            && let Some(sp) = find_custom_inspect_in_expr(init)
        {
            return Some(sp);
        }
    }
    None
}

fn find_custom_inspect_in_expr(expr: &Expression<'_>) -> Option<Span> {
    match expr.get_inner_expression() {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if is_custom_inspect_property_key(&p.key) {
                            return Some(p.span);
                        }
                        if let Some(sp) = find_custom_inspect_in_expr(&p.value) {
                            return Some(sp);
                        }
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if is_custom_inspect_property_key(&m.key) {
                            return Some(m.span);
                        }
                        if let Some(b) = &m.value.body
                            && let Some(sp) = b.statements.iter().find_map(find_custom_inspect_in_stmt)
                        {
                            return Some(sp);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
            None
        }
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::ComputedMemberExpression(cm) = &a.left
                && is_custom_inspect_expr(&cm.expression)
            {
                return Some(a.span);
            }
            find_custom_inspect_in_expr(&a.right)
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && m.property.name.as_str() == "defineProperty"
                && call.arguments.get(1).and_then(Argument::as_expression).is_some_and(is_custom_inspect_expr)
            {
                return Some(call.span);
            }
            call.arguments.iter().filter_map(Argument::as_expression).find_map(find_custom_inspect_in_expr)
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().find_map(find_custom_inspect_in_stmt),
            other => other.as_expression().and_then(find_custom_inspect_in_expr),
        },
        Expression::FunctionExpression(f) => f.body.as_ref()?.statements.iter().find_map(find_custom_inspect_in_stmt),
        _ => None,
    }
}

fn parse_inspect_options(call: &CallExpression<'_>, kind: FormatterKind) -> (bool, Option<usize>, bool) {
    if kind == FormatterKind::JsonStringify {
        return (false, None, false);
    }
    let Some(opts_expr) = call.arguments.get(1).and_then(Argument::as_expression) else {
        // Default Node `util.inspect` depth is 2, `showHidden` is false.
        return (false, Some(2), false);
    };
    let Expression::ObjectExpression(obj) = opts_expr.get_inner_expression() else {
        // Named options object such as `this.inspectOptions`: default showHidden=false, depth>=2.
        return (false, Some(2), false);
    };
    let mut show_hidden = false;
    let mut depth = Some(2usize);
    let mut unresolved_depth = false;
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(k) = key_name(&p.key) else { continue };
        match k {
            "showHidden" => {
                if let Expression::BooleanLiteral(b) = p.value.get_inner_expression() {
                    show_hidden = b.value;
                }
            }
            "depth" => match p.value.get_inner_expression() {
                Expression::NullLiteral(_) => depth = None,
                Expression::Identifier(id) if id.name.as_str() == "Infinity" => depth = None,
                Expression::NumericLiteral(n) if n.value >= 0.0 => depth = Some(n.value as usize),
                Expression::LogicalExpression(log) => {
                    // e.g. `opts.depth ?? 5` -> default is known literal
                    if let Expression::NumericLiteral(n) = log.right.get_inner_expression()
                        && n.value >= 0.0
                    {
                        depth = Some(n.value as usize);
                    } else if matches!(log.right.get_inner_expression(), Expression::NullLiteral(_)) {
                        depth = None;
                    } else {
                        unresolved_depth = true;
                    }
                }
                _ => {
                    unresolved_depth = true;
                }
            },
            _ => {}
        }
    }
    (show_hidden, depth, unresolved_depth)
}

fn is_process_std_write(call: &CallExpression<'_>) -> bool {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    if m.property.name.as_str() != "write" {
        return false;
    }
    let Expression::StaticMemberExpression(inner) = m.object.get_inner_expression() else { return false };
    matches!(inner.property.name.as_str(), "stdout" | "stderr")
}

fn is_custom_inspect_property_key(key: &PropertyKey<'_>) -> bool {
    key.as_expression().is_some_and(is_custom_inspect_expr)
}

fn is_custom_inspect_expr(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) if m.property.name.as_str() == "custom" => match m.object.get_inner_expression() {
            Expression::Identifier(id) => id.name.as_str() == "inspect",
            Expression::StaticMemberExpression(inner) => inner.property.name.as_str() == "inspect",
            _ => false,
        },
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Symbol")
                && m.property.name.as_str() == "for"
            {
                return call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| {
                    matches!(e.get_inner_expression(), Expression::StringLiteral(s) if s.value.as_str() == Some("nodejs.util.inspect.custom"))
                });
            }
            false
        }
        Expression::Identifier(id) => {
            let low = id.name.as_str().to_ascii_lowercase();
            low.contains("custominspect") || low.contains("inspectcustom")
        }
        _ => false,
    }
}

fn is_object_create_empty(call: &CallExpression<'_>) -> bool {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return false };
    if !matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Object")
        || m.property.name.as_str() != "create"
    {
        return false;
    }
    call.arguments.len() == 1
}

fn is_plain_proto_test(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(bin) => expr_mentions_object_prototype(&bin.left) || expr_mentions_object_prototype(&bin.right),
        Expression::CallExpression(call) => callee_name(&call.callee).is_some_and(|n| n.to_ascii_lowercase().contains("plainobject")),
        _ => false,
    }
}

fn expr_mentions_object_prototype(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => {
            m.property.name.as_str() == "prototype"
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Object")
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
                m.property.name.as_str() == "getPrototypeOf"
            } else {
                false
            }
        }
        _ => false,
    }
}

fn is_primitive_or_null_guard(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::LogicalExpression(l) => is_primitive_or_null_guard(&l.left) || is_primitive_or_null_guard(&l.right),
        Expression::BinaryExpression(b) => {
            is_typeof_object_expr(&b.left)
                || is_typeof_object_expr(&b.right)
                || matches!(b.left.get_inner_expression(), Expression::NullLiteral(_))
                || matches!(b.right.get_inner_expression(), Expression::NullLiteral(_))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            matches!(u.argument.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "value" | "val" | "obj" | "object" | "current" | "input"))
        }
        _ => false,
    }
}

fn is_typeof_object_expr(expr: &Expression<'_>) -> bool {
    matches!(expr.get_inner_expression(), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof)
}

fn is_key_policy_test(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "has" | "includes" | "test" | "some"),
            Expression::Identifier(id) => {
                let low = id.name.as_str().to_ascii_lowercase();
                low.contains("redact")
                    || low.contains("mask")
                    || low.contains("secret")
                    || low.contains("match")
                    || low.contains("sensit")
                    || low.contains("filter")
                    || low.contains("policy")
                    || low.contains("deny")
                    || low.contains("strip")
            }
            _ => false,
        },
        Expression::BinaryExpression(bin) => {
            matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && (matches!(bin.left.get_inner_expression(), Expression::StringLiteral(_))
                    || matches!(bin.right.get_inner_expression(), Expression::StringLiteral(_)))
        }
        Expression::LogicalExpression(l) => is_key_policy_test(&l.left) || is_key_policy_test(&l.right),
        _ => false,
    }
}

fn branch_omits_via_continue(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(branch_omits_via_continue),
        _ => false,
    }
}

fn branch_returns_non_object_mask(stmt: &Statement<'_>, params: Option<&BTreeSet<String>>) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| {
            let e = a.get_inner_expression();
            is_mask_string_expr(e)
                || matches!(e, Expression::Identifier(id) if !params.is_some_and(|p| p.contains(id.name.as_str())) || is_censor_param_name(id.name.as_str()))
        }),
        Statement::BlockStatement(b) => b.body.iter().any(|s| branch_returns_non_object_mask(s, params)),
        _ => false,
    }
}

fn expr_contains_get_own_property_symbols(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
                && m.property.name.as_str() == "getOwnPropertySymbols"
            {
                return true;
            }
            call.arguments.iter().filter_map(Argument::as_expression).any(expr_contains_get_own_property_symbols)
                || expr_contains_get_own_property_symbols(&call.callee)
        }
        _ => false,
    }
}

fn is_mask_string_expr(expr: &Expression<'_>) -> bool {
    let Expression::StringLiteral(s) = expr else { return false };
    let Some(v) = s.value.as_str() else { return false };
    let low = v.to_ascii_lowercase();
    v.contains('*')
        || v.contains('•')
        || low.contains("redact")
        || low.contains("mask")
        || low.contains("censor")
        || low.contains("hidden")
        || low.contains("omitted")
        || low.contains("scrub")
}

fn is_censor_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low.contains("censor") || low.contains("mask") || low.contains("redact") || low.contains("replace") || low.contains("placeholder")
}

fn receiver_ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: &str) -> RedactionSite {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    RedactionSite { path: path.to_string(), line: loc.line, column: loc.column, label: label.to_string(), excerpt: sanitize_excerpt(raw) }
}

/// Renders a compact single-line excerpt while scrubbing non-structural string literals so no
/// user-repo secret literal can ever escape into text, JSON, or HTML reports.
fn sanitize_excerpt(raw: &str) -> String {
    let first_line = raw.lines().next().unwrap_or("").trim();
    let scrubbed = scrub_string_literals(first_line);
    let mut out = String::new();
    for ch in scrubbed.chars().take(120) {
        out.push(ch);
    }
    if scrubbed.chars().count() > 120 {
        out.push_str("...");
    }
    out
}

fn scrub_string_literals(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\'' || b == b'"' || b == b'`' {
            let quote = b;
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() {
                if bytes[j] == b'\\' && j + 1 < bytes.len() {
                    j += 2;
                    continue;
                }
                if bytes[j] == quote {
                    break;
                }
                j += 1;
            }
            if j < bytes.len() {
                let inner = &src[start..j];
                if STRUCTURAL_STRING_ALLOWLIST.contains(&inner) {
                    out.push(quote as char);
                    out.push_str(inner);
                    out.push(quote as char);
                } else {
                    out.push(quote as char);
                    out.push_str("...");
                    out.push(quote as char);
                }
                i = j + 1;
                continue;
            }
        }
        // Copy UTF-8 character safely
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}
