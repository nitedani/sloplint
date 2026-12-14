//! Front-end Oxc AST extractor for `--study publication`: extracts async queue-take
//! vs publication-barrier protocols (shared pending work list drained before `await`,
//! post-await registry publication, optional in-flight barrier promise, caller gates,
//! primary lookup, and fallback transport + second lookup) as parser-free plain data.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, Function, LogicalOperator, MethodDefinitionKind, PropertyKey, Statement,
    UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "__tests__"];

const REGISTRY_WRITE_METHODS: &[&str] = &["set", "register", "add", "put", "define", "insert", "store", "upsert"];
const REGISTRY_READ_METHODS: &[&str] = &["get", "getById", "getByUrl", "find", "lookup", "resolve", "has", "read", "fetch"];
const QUEUE_CLEAR_METHODS: &[&str] = &["splice", "clear"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicationSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BatchWaitKind {
    /// `await Promise.all(...)` / `await Promise.allSettled(...)` followed by registry writes.
    AllSettledBeforePublish,
    /// `for (const item of batch) { await ...; publish(item) }` sequential per-item prepare+publish.
    PerItemSequential,
}

impl BatchWaitKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::AllSettledBeforePublish => "Promise.all batch wait before registry publish",
            Self::PerItemSequential => "per-item sequential await and registry publish",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallerGateKind {
    /// `if (obj.queue.length)` / `if (obj.queue.length > 0)` / `if (obj.queue.size > 0)` / queue-only helper.
    QueueLengthOnly,
    /// `if (obj.queue.length || obj.barrierField)` or helper checking both queue and barrier.
    QueueOrBarrier { barrier_field: String },
    /// Unconditional `await obj.drain()` before primary lookup.
    UnconditionalAwait,
}

impl CallerGateKind {
    pub fn label(&self) -> String {
        match self {
            Self::QueueLengthOnly => "queue length only (skips drain when queue is already drained)".to_string(),
            Self::QueueOrBarrier { barrier_field } => format!("queue length OR in-flight barrier ({barrier_field})"),
            Self::UnconditionalAwait => "unconditional await on drain method".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FallbackRouteKind {
    /// Missed primary lookup leads to an async transport/fetch step followed by a second registry lookup.
    AsyncTransportWithSecondLookup {
        transport_site: PublicationSite,
        fallback_lookup_site: PublicationSite,
        fallback_lookup_method: String,
        wrapper_site: Option<PublicationSite>,
    },
    /// Missed primary lookup leads directly to an original-resource fallback without a second registry lookup.
    DirectFallbackWithoutSecondLookup { fallback_site: PublicationSite },
    /// No fallback route (intentional best-effort cache read).
    None,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicationProtocolIr {
    pub key: String,
    pub coordinator_name: String,
    pub coordinator_path: String,
    pub queue_field: String,
    pub drain_method: String,
    pub registry_name: String,
    pub batch_wait: BatchWaitKind,
    pub callee_barrier_field: Option<String>,
    pub callee_publishes_barrier: bool,
    pub callee_joins_inflight: bool,
    pub callee_chains_batches: bool,
    pub caller_name: String,
    pub caller_path: String,
    pub caller_gate: CallerGateKind,
    pub primary_lookup_method: String,
    pub later_unconditional_wait: bool,
    pub fallback_route: FallbackRouteKind,
    pub drain_site: PublicationSite,
    pub publish_site: PublicationSite,
    pub barrier_site: Option<PublicationSite>,
    pub caller_gate_site: PublicationSite,
    pub primary_lookup_site: PublicationSite,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PublicationProgramIr {
    pub protocols: Vec<PublicationProtocolIr>,
}

// ---------------------------------------------------------------------------
// Internal Extraction Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum RegistryRef {
    Field(String),
    Getter(String),
    ModuleVar(String),
}

impl RegistryRef {
    fn display_name(&self) -> String {
        match self {
            Self::Field(f) => format!("this.{f}"),
            Self::Getter(g) => format!("this.{g}()"),
            Self::ModuleVar(v) => v.clone(),
        }
    }
}

#[derive(Debug, Clone)]
struct ExtractedCoordinator {
    file_id: FileId,
    path: String,
    digest: String,
    owner_name: String,
    super_class: Option<String>,
    is_module_level: bool,
    queue_field: String,
    drain_method: String,
    registry: RegistryRef,
    batch_wait: BatchWaitKind,
    callee_barrier_field: Option<String>,
    callee_publishes_barrier: bool,
    callee_joins_inflight: bool,
    callee_chains_batches: bool,
    drain_site: PublicationSite,
    publish_site: PublicationSite,
    barrier_site: Option<PublicationSite>,
    lookup_methods: BTreeMap<String, PublicationSite>,
    pending_predicates: BTreeMap<String, PendingPredicate>,
    unknown_reason: Option<String>,
}

#[derive(Debug, Clone)]
enum PendingPredicate {
    QueueOnly,
    QueueOrBarrier(String),
}

#[derive(Debug, Clone)]
struct LookupWrapper {
    path: String,
    digest: String,
    class_name: String,
    super_class: Option<String>,
    method_name: String,
    calls_lookup: String,
    site: PublicationSite,
}

#[derive(Debug, Clone)]
struct FallbackMethodInfo {
    file_id: FileId,
    path: String,
    digest: String,
    class_name: Option<String>,
    method_name: String,
    has_async_transport: bool,
    transport_site: Option<PublicationSite>,
    post_await_calls: Vec<PostAwaitCall>,
    fallback_calls: Vec<String>,
    site: PublicationSite,
}

#[derive(Debug, Clone)]
struct PostAwaitCall {
    method_name: String,
    site: PublicationSite,
}

#[derive(Debug, Clone)]
struct CallerCandidate {
    file_id: FileId,
    path: String,
    digest: String,
    class_name: Option<String>,
    super_class: Option<String>,
    caller_name: String,
    receiver_is_local_new: bool,
    queue_field: Option<String>,
    drain_method: String,
    gate: CallerGateKind,
    gate_site: PublicationSite,
    primary_lookup_method: Option<String>,
    primary_lookup_site: Option<PublicationSite>,
    later_unconditional_wait: bool,
    inline_transport_site: Option<PublicationSite>,
    inline_post_await_calls: Vec<PostAwaitCall>,
    fallback_targets: Vec<FallbackTarget>,
    fallback_direct_site: Option<PublicationSite>,
    has_best_effort_only: bool,
}

#[derive(Debug, Clone)]
enum FallbackTarget {
    SuperMethod(String),
    ThisMethod(String),
    MemberCall { method: String },
    DirectCall(String),
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Extracts all async queue-take vs publication-barrier protocols from `program` deterministically.
pub fn extract_program(program: &Program) -> PublicationProgramIr {
    let mut source_files: Vec<(FileId, &str, &str)> = Vec::new();
    let mut text_by_id: BTreeMap<FileId, (&str, &str)> = BTreeMap::new();
    for (id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        source_files.push((id, file.path.as_str(), text));
        text_by_id.insert(id, (file.path.as_str(), text));
    }

    // Pass 1: Extract coordinators (queue drain + post-await registry publish).
    let mut coordinators: Vec<ExtractedCoordinator> = Vec::new();
    for &(fid, path, text) in &source_files {
        if !looks_like_coordinator_candidate(text) {
            continue;
        }
        coordinators.extend(extract_file_coordinators(fid, path, text));
    }
    if coordinators.is_empty() {
        return PublicationProgramIr::default();
    }

    // Build import adjacency (both directions) so we can verify cross-file connectivity.
    let mut forward_imports: BTreeMap<FileId, BTreeSet<FileId>> = BTreeMap::new();
    let mut reverse_imports: BTreeMap<FileId, BTreeSet<FileId>> = BTreeMap::new();
    for &(fid, _, _) in &source_files {
        for (_, target, _) in program.imports.of(fid) {
            forward_imports.entry(fid).or_default().insert(target);
            reverse_imports.entry(target).or_default().insert(fid);
        }
    }

    let drain_names: BTreeSet<String> = coordinators.iter().map(|c| c.drain_method.clone()).collect();
    let lookup_names: BTreeSet<String> = coordinators.iter().flat_map(|c| c.lookup_methods.keys().cloned()).collect();
    let coord_class_names: BTreeSet<String> = coordinators.iter().filter(|c| !c.is_module_level).map(|c| c.owner_name.clone()).collect();

    // Pass 2: Extract subclasses/lookup wrappers, fallback methods, and callers across all source files.
    let mut wrappers: Vec<LookupWrapper> = Vec::new();
    let mut fallback_methods: Vec<FallbackMethodInfo> = Vec::new();
    let mut callers: Vec<CallerCandidate> = Vec::new();

    for &(fid, path, text) in &source_files {
        let may_have_wrapper =
            lookup_names.iter().any(|n| text.contains(n.as_str())) || coord_class_names.iter().any(|n| text.contains(n.as_str()));
        let may_have_caller = drain_names.iter().any(|n| text.contains(n.as_str()));
        let may_have_fallback = text.contains("await");
        if !may_have_wrapper && !may_have_caller && !may_have_fallback {
            continue;
        }
        extract_file_participants(
            fid,
            path,
            text,
            &coordinators,
            &drain_names,
            &lookup_names,
            &mut wrappers,
            &mut fallback_methods,
            &mut callers,
        );
    }

    // Also resolve transitive lookup wrappers (e.g. a subclass adding a lookup method directly
    // reading the inherited registry, or wrapping a base lookup method).
    let mut protocols = Vec::new();

    for caller in &callers {
        if caller.receiver_is_local_new {
            continue;
        }

        let matched_coords = match_coordinators_for_caller(caller, &coordinators, &forward_imports, &reverse_imports);
        if matched_coords.is_empty() {
            continue;
        }

        if matched_coords.len() > 1 {
            // Multiple unrelated coordinators match with no import/inheritance disambiguation -> Unknown.
            let coord = &coordinators[matched_coords[0]];
            if let Some(proto) = build_ambiguous_unknown_protocol(coord, caller, &matched_coords, &coordinators) {
                protocols.push(proto);
            }
            continue;
        }

        let coord = &coordinators[matched_coords[0]];

        // Verify caller primary lookup exists (or fallback route if unknown_reason on coordinator).
        let Some(primary_lookup_method) = caller.primary_lookup_method.as_ref() else {
            continue;
        };
        let Some(primary_lookup_site) = caller.primary_lookup_site.as_ref() else {
            continue;
        };
        if !is_coordinator_lookup(coord, primary_lookup_method, &wrappers) {
            continue;
        }

        // Resolve fallback route from missed primary lookup.
        let (fallback_route, extra_digests) = resolve_fallback_route(caller, coord, &wrappers, &fallback_methods);

        // Require an actual route from a missed lookup to fallback (skip best-effort cache reads),
        // unless the coordinator already surfaced an explicit Unknown reason.
        if matches!(fallback_route, FallbackRouteKind::None) && coord.unknown_reason.is_none() {
            continue;
        }

        let mut digests = BTreeMap::new();
        digests.insert(coord.path.clone(), coord.digest.clone());
        digests.insert(caller.path.clone(), caller.digest.clone());
        for (p, d) in extra_digests {
            digests.insert(p, d);
        }

        // Upgrade QueueLengthOnly / QueueOrBarrier if caller called a `hasPending()` predicate helper.
        let effective_gate = resolve_caller_gate(&caller.gate, coord);

        let key = format!("{}::{}::{}::{}", coord.owner_name, coord.drain_method, caller.caller_name, primary_lookup_method);

        protocols.push(PublicationProtocolIr {
            key,
            coordinator_name: coord.owner_name.clone(),
            coordinator_path: coord.path.clone(),
            queue_field: coord.queue_field.clone(),
            drain_method: coord.drain_method.clone(),
            registry_name: coord.registry.display_name(),
            batch_wait: coord.batch_wait,
            callee_barrier_field: coord.callee_barrier_field.clone(),
            callee_publishes_barrier: coord.callee_publishes_barrier,
            callee_joins_inflight: coord.callee_joins_inflight,
            callee_chains_batches: coord.callee_chains_batches,
            caller_name: caller.caller_name.clone(),
            caller_path: caller.path.clone(),
            caller_gate: effective_gate,
            primary_lookup_method: primary_lookup_method.clone(),
            later_unconditional_wait: caller.later_unconditional_wait,
            fallback_route,
            drain_site: coord.drain_site.clone(),
            publish_site: coord.publish_site.clone(),
            barrier_site: coord.barrier_site.clone(),
            caller_gate_site: caller.gate_site.clone(),
            primary_lookup_site: primary_lookup_site.clone(),
            source_digests: digests.into_iter().collect(),
            unknown_reason: coord.unknown_reason.clone(),
        });
    }

    // If a coordinator had an explicit Unknown reason (e.g. dynamic computed queue property)
    // and no caller matched because the queue field was dynamic, still emit its Unknown record.
    for coord in &coordinators {
        if coord.unknown_reason.is_some()
            && !protocols.iter().any(|p| p.coordinator_path == coord.path && p.drain_method == coord.drain_method)
        {
            let key = format!("{}::{}", coord.owner_name, coord.drain_method);
            protocols.push(PublicationProtocolIr {
                key,
                coordinator_name: coord.owner_name.clone(),
                coordinator_path: coord.path.clone(),
                queue_field: coord.queue_field.clone(),
                drain_method: coord.drain_method.clone(),
                registry_name: coord.registry.display_name(),
                batch_wait: coord.batch_wait,
                callee_barrier_field: coord.callee_barrier_field.clone(),
                callee_publishes_barrier: coord.callee_publishes_barrier,
                callee_joins_inflight: coord.callee_joins_inflight,
                callee_chains_batches: coord.callee_chains_batches,
                caller_name: coord.owner_name.clone(),
                caller_path: coord.path.clone(),
                caller_gate: CallerGateKind::QueueLengthOnly,
                primary_lookup_method: coord.lookup_methods.keys().next().cloned().unwrap_or_else(|| "lookup".to_string()),
                later_unconditional_wait: false,
                fallback_route: FallbackRouteKind::None,
                drain_site: coord.drain_site.clone(),
                publish_site: coord.publish_site.clone(),
                barrier_site: coord.barrier_site.clone(),
                caller_gate_site: coord.drain_site.clone(),
                primary_lookup_site: coord.publish_site.clone(),
                source_digests: vec![(coord.path.clone(), coord.digest.clone())],
                unknown_reason: coord.unknown_reason.clone(),
            });
        }
    }

    protocols.sort_by(|a, b| {
        a.coordinator_path
            .cmp(&b.coordinator_path)
            .then_with(|| a.drain_site.line.cmp(&b.drain_site.line))
            .then_with(|| a.caller_path.cmp(&b.caller_path))
            .then_with(|| a.caller_gate_site.line.cmp(&b.caller_gate_site.line))
            .then_with(|| a.key.cmp(&b.key))
    });
    protocols.dedup_by(|a, b| {
        a.coordinator_path == b.coordinator_path
            && a.drain_method == b.drain_method
            && a.caller_path == b.caller_path
            && a.caller_name == b.caller_name
            && a.caller_gate_site.line == b.caller_gate_site.line
    });

    PublicationProgramIr { protocols }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_coordinator_candidate(text: &str) -> bool {
    text.contains("await")
        && (text.contains("= []")
            || text.contains("=[]")
            || text.contains(".length = 0")
            || text.contains(".length=0")
            || text.contains(".splice(")
            || text.contains(".clear()")
            || text.contains("new Set("))
}

fn digest_text(text: &str) -> String {
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

// ---------------------------------------------------------------------------
// Pass 1: Coordinator Extraction
// ---------------------------------------------------------------------------

struct MethodView<'a> {
    name: String,
    is_async: bool,
    params: Vec<String>,
    stmts: &'a [Statement<'a>],
    span: Span,
}

fn extract_file_coordinators(fid: FileId, path: &str, text: &str) -> Vec<ExtractedCoordinator> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let digest = digest_text(text);
    let mut out = Vec::new();

    for stmt in &parsed.program.body {
        match stmt {
            Statement::ClassDeclaration(c) => {
                extract_class_coordinators(fid, path, text, &lines, &digest, c, &mut out);
            }
            Statement::ExportDeclaration(e) => {
                if let Declaration::ClassDeclaration(c) = &e.declaration {
                    extract_class_coordinators(fid, path, text, &lines, &digest, c, &mut out);
                }
            }
            Statement::ExportDefaultDeclaration(e) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &e.declaration {
                    extract_class_coordinators(fid, path, text, &lines, &digest, c, &mut out);
                }
            }
            _ => {}
        }
    }

    // Also inspect module-level coordinator pattern (module-level queue variable + async drain + registry).
    extract_module_coordinators(fid, path, text, &lines, &digest, &parsed.program.body, &mut out);

    out
}

fn extract_class_coordinators(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    class: &Class<'_>,
    out: &mut Vec<ExtractedCoordinator>,
) {
    let class_name = class.id.as_ref().map_or_else(|| "AnonymousClass".to_string(), |id| id.name.as_str().to_string());
    let super_class = class.heritage.as_ref().and_then(|h| expr_ident_name(&h.expression));

    let mut methods: Vec<MethodView<'_>> = Vec::new();
    let mut getter_fields: BTreeMap<String, String> = BTreeMap::new();
    for el in &class.body.body {
        if let ClassElement::MethodDefinition(m) = el
            && matches!(m.kind, MethodDefinitionKind::Method | MethodDefinitionKind::Get)
            && let Some(name) = property_key_name(&m.key)
            && let Some(body) = m.value.body.as_deref()
        {
            if let Some(field) = simple_this_field_return(&body.statements) {
                getter_fields.insert(name.clone(), field);
            }
            methods.push(MethodView {
                name,
                is_async: m.value.r#async,
                params: extract_param_names(&m.value.params),
                stmts: body.statements.as_slice(),
                span: m.span,
            });
        }
    }

    for method in &methods {
        if !method.is_async {
            continue;
        }
        let Some(drain_analysis) = analyze_drain_method(method, &methods, false) else {
            continue;
        };

        let registry_underlying_field = match &drain_analysis.registry {
            RegistryRef::Getter(g) => getter_fields.get(g).cloned(),
            RegistryRef::Field(f) => Some(f.clone()),
            RegistryRef::ModuleVar(_) => None,
        };

        let mut lookup_methods = BTreeMap::new();
        let mut pending_predicates = BTreeMap::new();
        for other in &methods {
            if other.name == method.name {
                continue;
            }
            if method_reads_registry(other.stmts, &drain_analysis.registry, registry_underlying_field.as_deref(), false) {
                lookup_methods
                    .insert(other.name.clone(), make_site(path, text, lines, other.span, &format!("registry lookup `{}`", other.name)));
            }
            if let Some(pred) =
                classify_pending_predicate(other.stmts, &drain_analysis.queue_field, drain_analysis.barrier_field.as_deref(), false)
            {
                pending_predicates.insert(other.name.clone(), pred);
            }
        }
        // Second pass: methods calling a known lookup method on `this` directly (e.g. `getMock` -> `getByUrl`).
        let direct_lookups: BTreeSet<String> = lookup_methods.keys().cloned().collect();
        for other in &methods {
            if other.name == method.name || lookup_methods.contains_key(&other.name) {
                continue;
            }
            if stmts_call_this_method(other.stmts, &direct_lookups).is_some() {
                lookup_methods
                    .insert(other.name.clone(), make_site(path, text, lines, other.span, &format!("lookup wrapper `{}`", other.name)));
            }
        }

        let drain_site = make_site(path, text, lines, drain_analysis.drain_span, &format!("queue drain in `{class_name}.{}`", method.name));
        let publish_site = make_site(
            path,
            text,
            lines,
            drain_analysis.publish_span,
            &format!("post-await registry write to `{}`", drain_analysis.registry.display_name()),
        );
        let barrier_site = drain_analysis.barrier_span.map(|sp| {
            let label = match &drain_analysis.barrier_field {
                Some(bf) => format!("in-flight barrier `{bf}`"),
                None => "in-flight barrier".to_string(),
            };
            make_site(path, text, lines, sp, &label)
        });

        out.push(ExtractedCoordinator {
            file_id: fid,
            path: path.to_string(),
            digest: digest.to_string(),
            owner_name: class_name.clone(),
            super_class: super_class.clone(),
            is_module_level: false,
            queue_field: drain_analysis.queue_field,
            drain_method: method.name.clone(),
            registry: drain_analysis.registry,
            batch_wait: drain_analysis.batch_wait,
            callee_barrier_field: drain_analysis.barrier_field,
            callee_publishes_barrier: drain_analysis.publishes_barrier,
            callee_joins_inflight: drain_analysis.joins_inflight,
            callee_chains_batches: drain_analysis.chains_batches,
            drain_site,
            publish_site,
            barrier_site,
            lookup_methods,
            pending_predicates,
            unknown_reason: drain_analysis.unknown_reason,
        });
    }
}

fn extract_module_coordinators(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    body: &[Statement<'_>],
    out: &mut Vec<ExtractedCoordinator>,
) {
    let mut fns: Vec<MethodView<'_>> = Vec::new();
    for stmt in body {
        collect_top_level_fns(stmt, &mut fns);
    }
    if fns.is_empty() {
        return;
    }

    for func in &fns {
        if !func.is_async {
            continue;
        }
        let Some(drain_analysis) = analyze_drain_method(func, &fns, true) else {
            continue;
        };

        let mut lookup_methods = BTreeMap::new();
        let mut pending_predicates = BTreeMap::new();
        for other in &fns {
            if other.name == func.name {
                continue;
            }
            if method_reads_registry(other.stmts, &drain_analysis.registry, None, true) {
                lookup_methods
                    .insert(other.name.clone(), make_site(path, text, lines, other.span, &format!("registry lookup `{}`", other.name)));
            }
            if let Some(pred) =
                classify_pending_predicate(other.stmts, &drain_analysis.queue_field, drain_analysis.barrier_field.as_deref(), true)
            {
                pending_predicates.insert(other.name.clone(), pred);
            }
        }

        let drain_site = make_site(path, text, lines, drain_analysis.drain_span, &format!("queue drain in `{}`", func.name));
        let publish_site = make_site(
            path,
            text,
            lines,
            drain_analysis.publish_span,
            &format!("post-await registry write to `{}`", drain_analysis.registry.display_name()),
        );
        let barrier_site = drain_analysis.barrier_span.map(|sp| make_site(path, text, lines, sp, "in-flight barrier"));

        out.push(ExtractedCoordinator {
            file_id: fid,
            path: path.to_string(),
            digest: digest.to_string(),
            owner_name: path.to_string(),
            super_class: None,
            is_module_level: true,
            queue_field: drain_analysis.queue_field,
            drain_method: func.name.clone(),
            registry: drain_analysis.registry,
            batch_wait: drain_analysis.batch_wait,
            callee_barrier_field: drain_analysis.barrier_field,
            callee_publishes_barrier: drain_analysis.publishes_barrier,
            callee_joins_inflight: drain_analysis.joins_inflight,
            callee_chains_batches: drain_analysis.chains_batches,
            drain_site,
            publish_site,
            barrier_site,
            lookup_methods,
            pending_predicates,
            unknown_reason: drain_analysis.unknown_reason,
        });
    }
}

struct DrainAnalysis {
    queue_field: String,
    drain_span: Span,
    registry: RegistryRef,
    publish_span: Span,
    batch_wait: BatchWaitKind,
    barrier_field: Option<String>,
    barrier_span: Option<Span>,
    publishes_barrier: bool,
    joins_inflight: bool,
    chains_batches: bool,
    unknown_reason: Option<String>,
}

struct QueueDrainFound {
    queue_field: String,
    batch_var: String,
    span: Span,
    dynamic_computed: bool,
}

fn analyze_drain_method(method: &MethodView<'_>, all_methods: &[MethodView<'_>], module_level: bool) -> Option<DrainAnalysis> {
    let drain = find_queue_drain_in_stmts(method.stmts, module_level)?;

    if drain.dynamic_computed {
        return Some(DrainAnalysis {
            queue_field: drain.queue_field,
            drain_span: drain.span,
            registry: RegistryRef::Field("dynamic".to_string()),
            publish_span: drain.span,
            batch_wait: BatchWaitKind::AllSettledBeforePublish,
            barrier_field: None,
            barrier_span: None,
            publishes_barrier: false,
            joins_inflight: false,
            chains_batches: false,
            unknown_reason: Some("unresolved task isolation: dynamic computed queue property".to_string()),
        });
    }

    // Analyze prepare + publish either directly in `method.stmts` or in a helper called with `batch_var`.
    let prep = find_prepare_and_publish(method.stmts, &drain.batch_var, &drain.queue_field, &method.name, all_methods, module_level, 0)?;

    // Analyze callee-side publication barrier on `method.stmts`.
    let barrier = analyze_callee_barrier(method.stmts, &drain.queue_field, &prep, all_methods, module_level);

    let mut unknown_reason = prep.unknown_reason;
    if unknown_reason.is_none() && prep.reentrant_call {
        unknown_reason = Some(format!("reentrant factory cycle: preparation re-enters `{}`", method.name));
    }

    Some(DrainAnalysis {
        queue_field: drain.queue_field,
        drain_span: drain.span,
        registry: prep.registry,
        publish_span: prep.publish_span,
        batch_wait: prep.batch_wait,
        barrier_field: barrier.field,
        barrier_span: barrier.span,
        publishes_barrier: barrier.publishes,
        joins_inflight: barrier.joins_inflight,
        chains_batches: barrier.chains_batches,
        unknown_reason,
    })
}

fn find_queue_drain_in_stmts(stmts: &[Statement<'_>], module_level: bool) -> Option<QueueDrainFound> {
    // Track local snapshots `const batch = this.queue` / `[...this.queue]` / `Array.from(this.queue)`.
    let mut snapshots: BTreeMap<String, (String, Span)> = BTreeMap::new();

    for stmt in stmts {
        // Check direct single-statement splice drain: `const batch = this.queue.splice(0)`.
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                let init = unwrap_expr(init);
                if let Some((q, dyn_comp)) = match_splice_drain(init, module_level) {
                    return Some(QueueDrainFound {
                        queue_field: q,
                        batch_var: id.name.as_str().to_string(),
                        span: d.span,
                        dynamic_computed: dyn_comp,
                    });
                }
                if let Some((q, dyn_comp)) = match_queue_snapshot(init, module_level) {
                    if dyn_comp {
                        return Some(QueueDrainFound {
                            queue_field: q,
                            batch_var: id.name.as_str().to_string(),
                            span: d.span,
                            dynamic_computed: true,
                        });
                    }
                    snapshots.insert(q, (id.name.as_str().to_string(), d.span));
                }
            }
        }

        // Check clearing of a previously snapshotted queue: `this.queue = []`, `this.queue.length = 0`, `this.queue.clear()`.
        if let Some((cleared_q, clear_span, dyn_comp)) = match_queue_clear_stmt(stmt, module_level) {
            if dyn_comp {
                return Some(QueueDrainFound {
                    queue_field: cleared_q,
                    batch_var: String::new(),
                    span: clear_span,
                    dynamic_computed: true,
                });
            }
            if let Some((batch_var, snap_span)) = snapshots.get(&cleared_q) {
                return Some(QueueDrainFound {
                    queue_field: cleared_q,
                    batch_var: batch_var.clone(),
                    span: Span::new(snap_span.start, clear_span.end),
                    dynamic_computed: false,
                });
            }
        }

        // Recurse into `if (...) { ... }`, `try { ... }`, or block statements.
        match stmt {
            Statement::IfStatement(ifs) => {
                if let Some(found) = find_queue_drain_in_stmt(&ifs.consequent, module_level) {
                    return Some(found);
                }
                if let Some(alt) = &ifs.alternate
                    && let Some(found) = find_queue_drain_in_stmt(alt, module_level)
                {
                    return Some(found);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_queue_drain_in_stmts(&b.body, module_level) {
                    return Some(found);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(found) = find_queue_drain_in_stmts(&t.block.body, module_level) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_queue_drain_in_stmt(stmt: &Statement<'_>, module_level: bool) -> Option<QueueDrainFound> {
    match stmt {
        Statement::BlockStatement(b) => find_queue_drain_in_stmts(&b.body, module_level),
        other => find_queue_drain_in_stmts(std::slice::from_ref(other), module_level),
    }
}

fn match_splice_drain(expr: &Expression<'_>, module_level: bool) -> Option<(String, bool)> {
    let Expression::CallExpression(call) = expr else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
    if m.property.name.as_str() != "splice" {
        return None;
    }
    let first_zero = call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_num_lit(e, 0.0));
    if !first_zero {
        return None;
    }
    extract_queue_target(&m.object, module_level)
}

fn match_queue_snapshot(expr: &Expression<'_>, module_level: bool) -> Option<(String, bool)> {
    match expr {
        // `this.queue` or `queue`
        Expression::StaticMemberExpression(_) | Expression::ComputedMemberExpression(_) | Expression::Identifier(_) => {
            extract_queue_target(expr, module_level)
        }
        // `[...this.queue]`
        Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
            if let Some(oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp)) = arr.elements.first() {
                extract_queue_target(unwrap_expr(&sp.argument), module_level)
            } else {
                None
            }
        }
        // `this.queue.slice()` or `Array.from(this.queue)`
        Expression::CallExpression(call) => match unwrap_expr(&call.callee) {
            Expression::StaticMemberExpression(m) if m.property.name.as_str() == "slice" => extract_queue_target(&m.object, module_level),
            Expression::StaticMemberExpression(m)
                if m.property.name.as_str() == "from"
                    && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Array") =>
            {
                call.arguments.first().and_then(Argument::as_expression).and_then(|e| extract_queue_target(unwrap_expr(e), module_level))
            }
            _ => None,
        },
        _ => None,
    }
}

fn match_queue_clear_stmt(stmt: &Statement<'_>, module_level: bool) -> Option<(String, Span, bool)> {
    let Statement::ExpressionStatement(es) = stmt else { return None };
    match unwrap_expr(&es.expression) {
        // `this.queue = []` or `this.queue = new Set()` or `this.queue.length = 0`
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            let rhs = unwrap_expr(&a.right);
            if is_empty_collection_expr(rhs)
                && let Some((q, dyn_comp)) = extract_queue_assign_target(&a.left, module_level)
            {
                return Some((q, es.span, dyn_comp));
            }
            if is_num_lit(rhs, 0.0)
                && let AssignmentTarget::StaticMemberExpression(m) = &a.left
                && m.property.name.as_str() == "length"
                && let Some((q, dyn_comp)) = extract_queue_target(&m.object, module_level)
            {
                return Some((q, es.span, dyn_comp));
            }
            None
        }
        // `this.queue.clear()` or `this.queue.splice(0)`
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
            if !QUEUE_CLEAR_METHODS.contains(&m.property.name.as_str()) {
                return None;
            }
            if m.property.name.as_str() == "splice"
                && !call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_num_lit(e, 0.0))
            {
                return None;
            }
            let (q, dyn_comp) = extract_queue_target(&m.object, module_level)?;
            Some((q, es.span, dyn_comp))
        }
        _ => None,
    }
}

fn extract_queue_target(expr: &Expression<'_>, module_level: bool) -> Option<(String, bool)> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some((m.property.name.as_str().to_string(), false))
        }
        Expression::ComputedMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            if let Expression::StringLiteral(s) = unwrap_expr(&m.expression)
                && let Some(val) = s.value.as_str()
            {
                Some((val.to_string(), false))
            } else {
                Some(("<computed>".to_string(), true))
            }
        }
        Expression::Identifier(id) if module_level => Some((id.name.as_str().to_string(), false)),
        _ => None,
    }
}

fn extract_queue_assign_target(target: &AssignmentTarget<'_>, module_level: bool) -> Option<(String, bool)> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some((m.property.name.as_str().to_string(), false))
        }
        AssignmentTarget::ComputedMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            if let Expression::StringLiteral(s) = unwrap_expr(&m.expression)
                && let Some(val) = s.value.as_str()
            {
                Some((val.to_string(), false))
            } else {
                Some(("<computed>".to_string(), true))
            }
        }
        AssignmentTarget::AssignmentTargetIdentifier(id) if module_level => Some((id.name.as_str().to_string(), false)),
        _ => None,
    }
}

fn is_empty_collection_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrayExpression(arr) => arr.elements.is_empty(),
        Expression::NewExpression(n) => {
            matches!(unwrap_expr(&n.callee), Expression::Identifier(id) if matches!(id.name.as_str(), "Set" | "Array"))
                && n.arguments.is_empty()
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Prepare + Post-Await Registry Publish Analysis
// ---------------------------------------------------------------------------

struct PreparePublishFound {
    registry: RegistryRef,
    publish_span: Span,
    batch_wait: BatchWaitKind,
    helper_method: Option<String>,
    helper_prev_param_awaited: bool,
    reentrant_call: bool,
    unknown_reason: Option<String>,
}

fn find_prepare_and_publish(
    stmts: &[Statement<'_>],
    batch_var: &str,
    queue_field: &str,
    drain_name: &str,
    all_methods: &[MethodView<'_>],
    module_level: bool,
    depth: usize,
) -> Option<PreparePublishFound> {
    if depth > 2 {
        return None;
    }

    // Direct search in `stmts`: track local aliases of `this.getRegistry()` or `this.registry`,
    // see when an `await` occurs (either `Promise.all` or inside a `for..of` loop over `batch_var`),
    // and locate a registry write AFTER the `await`.
    if let Some(direct) = scan_block_for_await_then_publish(stmts, batch_var, queue_field, drain_name, module_level) {
        return Some(direct);
    }

    // Check async IIFE assigned to a local or barrier field: `const p = (async () => { ... })()`.
    for stmt in stmts {
        if let Some(iife_stmts) = find_async_iife_in_stmt(stmt)
            && let Some(direct) = scan_block_for_await_then_publish(iife_stmts, batch_var, queue_field, drain_name, module_level)
        {
            return Some(direct);
        }
    }

    // Check helper calls passing `batch_var`: `this._loadBatch(batch, this.inFlight)` or `_loadBatch(batch)`.
    for helper_call in collect_helper_calls_with_arg(stmts, batch_var, module_level) {
        if let Some(helper) = all_methods.iter().find(|m| m.name == helper_call.name && m.name != drain_name) {
            let batch_param = helper.params.get(helper_call.arg_index).map(String::as_str).unwrap_or(batch_var);
            if let Some(mut res) =
                find_prepare_and_publish(helper.stmts, batch_param, queue_field, drain_name, all_methods, module_level, depth + 1)
            {
                let prev_awaited = helper_call
                    .extra_this_field_args
                    .iter()
                    .any(|&(idx, _)| helper.params.get(idx).is_some_and(|pname| stmts_await_ident(helper.stmts, pname)));
                res.helper_method = Some(helper.name.clone());
                res.helper_prev_param_awaited = prev_awaited;
                return Some(res);
            }
        }
    }

    None
}

struct BlockScanState {
    seen_await: bool,
    batch_wait: BatchWaitKind,
    reg_aliases: BTreeMap<String, RegistryRef>,
    found_publish: Option<(RegistryRef, Span)>,
    reentrant_call: bool,
    unknown_reason: Option<String>,
}

fn scan_block_for_await_then_publish(
    stmts: &[Statement<'_>],
    batch_var: &str,
    queue_field: &str,
    drain_name: &str,
    module_level: bool,
) -> Option<PreparePublishFound> {
    let mut state = BlockScanState {
        seen_await: false,
        batch_wait: BatchWaitKind::AllSettledBeforePublish,
        reg_aliases: BTreeMap::new(),
        found_publish: None,
        reentrant_call: false,
        unknown_reason: None,
    };

    scan_stmts_for_publish(stmts, batch_var, queue_field, drain_name, module_level, false, &mut state);

    let (registry, publish_span) = state.found_publish?;
    Some(PreparePublishFound {
        registry,
        publish_span,
        batch_wait: state.batch_wait,
        helper_method: None,
        helper_prev_param_awaited: false,
        reentrant_call: state.reentrant_call,
        unknown_reason: state.unknown_reason,
    })
}

fn scan_stmts_for_publish(
    stmts: &[Statement<'_>],
    batch_var: &str,
    queue_field: &str,
    drain_name: &str,
    module_level: bool,
    inside_batch_loop: bool,
    state: &mut BlockScanState,
) {
    for stmt in stmts {
        // Track `const registry = this.getRegistry()` or `const registry = this.registry`.
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && let Some(r) = extract_registry_ref_expr(init, queue_field, module_level)
                {
                    state.reg_aliases.insert(id.name.as_str().to_string(), r);
                }
            }
        }

        // Detect reentrant call back to `drain_name` inside prepare/publish body.
        if stmt_calls_method_or_fn(stmt, drain_name, module_level) {
            state.reentrant_call = true;
        }

        // Detect `try { ... await ... } catch (e) { <non-rethrowing> }` -> unknown rejection recovery.
        if let Statement::TryStatement(t) = stmt {
            let block_has_await = stmts_have_await(&t.block.body);
            scan_stmts_for_publish(&t.block.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
            if let Some(handler) = &t.handler
                && block_has_await
                && !stmts_always_throw(&handler.body.body)
            {
                state.unknown_reason =
                    Some("unknown rejection recovery: catch block around async batch preparation does not rethrow".to_string());
            }
            if let Some(fin) = &t.finalizer {
                scan_stmts_for_publish(&fin.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
            }
            continue;
        }

        // Detect `.catch(...)` attached to an awaited preparation expression.
        if stmt_has_awaited_dot_catch(stmt) {
            state.unknown_reason =
                Some("unknown rejection recovery: `.catch(...)` handles rejection inside async batch preparation".to_string());
        }

        // Detect await expressions (Promise.all / Promise.allSettled / general await).
        if stmt_has_promise_all_await(stmt) {
            state.seen_await = true;
            state.batch_wait = BatchWaitKind::AllSettledBeforePublish;
        } else if stmt_has_direct_await(stmt) {
            state.seen_await = true;
            if inside_batch_loop {
                state.batch_wait = BatchWaitKind::PerItemSequential;
            }
        }

        // Check if this statement writes to a registry AFTER seeing an await.
        if state.seen_await
            && state.found_publish.is_none()
            && let Some((reg, span)) = match_registry_write_stmt(stmt, &state.reg_aliases, queue_field, module_level)
        {
            state.found_publish = Some((reg, span));
        }

        // Recurse into compound statements.
        match stmt {
            Statement::BlockStatement(b) => {
                scan_stmts_for_publish(&b.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
            }
            Statement::IfStatement(ifs) => {
                scan_stmt_for_publish(&ifs.consequent, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
                if let Some(alt) = &ifs.alternate {
                    scan_stmt_for_publish(alt, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
                }
            }
            Statement::ForOfStatement(fo) => {
                let is_batch = !batch_var.is_empty() && expr_mentions_ident(&fo.right, batch_var);
                scan_stmt_for_publish(&fo.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop || is_batch, state);
            }
            Statement::ForStatement(f) => {
                scan_stmt_for_publish(&f.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
            }
            Statement::WhileStatement(w) => {
                scan_stmt_for_publish(&w.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
            }
            _ => {}
        }
    }
}

fn scan_stmt_for_publish(
    stmt: &Statement<'_>,
    batch_var: &str,
    queue_field: &str,
    drain_name: &str,
    module_level: bool,
    inside_batch_loop: bool,
    state: &mut BlockScanState,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            scan_stmts_for_publish(&b.body, batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
        }
        other => {
            scan_stmts_for_publish(std::slice::from_ref(other), batch_var, queue_field, drain_name, module_level, inside_batch_loop, state);
        }
    }
}

fn extract_registry_ref_expr(expr: &Expression<'_>, queue_field: &str, module_level: bool) -> Option<RegistryRef> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            let name = m.property.name.as_str();
            if name != queue_field { Some(RegistryRef::Field(name.to_string())) } else { None }
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                && call.arguments.is_empty()
            {
                Some(RegistryRef::Getter(m.property.name.as_str().to_string()))
            } else {
                None
            }
        }
        Expression::Identifier(id) if module_level && id.name.as_str() != queue_field => {
            Some(RegistryRef::ModuleVar(id.name.as_str().to_string()))
        }
        _ => None,
    }
}

fn match_registry_write_stmt(
    stmt: &Statement<'_>,
    aliases: &BTreeMap<String, RegistryRef>,
    queue_field: &str,
    module_level: bool,
) -> Option<(RegistryRef, Span)> {
    let expr = match stmt {
        Statement::ExpressionStatement(es) => unwrap_expr(&es.expression),
        _ => return None,
    };
    let expr = match expr {
        Expression::AwaitExpression(aw) => unwrap_expr(&aw.argument),
        other => other,
    };
    match expr {
        Expression::CallExpression(call) => {
            let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return None };
            let op = m.property.name.as_str();
            if !REGISTRY_WRITE_METHODS.contains(&op) {
                return None;
            }
            let obj = unwrap_expr(&m.object);
            if let Expression::Identifier(id) = obj
                && let Some(aliased) = aliases.get(id.name.as_str())
            {
                return Some((aliased.clone(), call.span));
            }
            let reg = extract_registry_ref_expr(obj, queue_field, module_level)?;
            Some((reg, call.span))
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            if let AssignmentTarget::ComputedMemberExpression(m) = &a.left {
                let obj = unwrap_expr(&m.object);
                if let Expression::Identifier(id) = obj
                    && let Some(aliased) = aliases.get(id.name.as_str())
                {
                    return Some((aliased.clone(), a.span));
                }
                let reg = extract_registry_ref_expr(obj, queue_field, module_level)?;
                return Some((reg, a.span));
            }
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Callee-Side Publication Barrier Analysis
// ---------------------------------------------------------------------------

struct BarrierAnalysis {
    field: Option<String>,
    span: Option<Span>,
    publishes: bool,
    joins_inflight: bool,
    chains_batches: bool,
}

fn analyze_callee_barrier(
    stmts: &[Statement<'_>],
    queue_field: &str,
    prep: &PreparePublishFound,
    _all_methods: &[MethodView<'_>],
    module_level: bool,
) -> BarrierAnalysis {
    // 1. Find any field `this.B = <promise>` (or module `B = <promise>`) assigned in `stmts`
    //    where `<promise>` is not `undefined`/`null` and `B != queue_field`.
    let mut barrier_assign: Option<(String, Span, String)> = None; // (field, span, local_promise_var_or_empty)
    find_barrier_assignment(stmts, queue_field, module_level, &mut barrier_assign);

    let Some((field, span, promise_var)) = barrier_assign else {
        return BarrierAnalysis { field: None, span: None, publishes: false, joins_inflight: false, chains_batches: false };
    };

    // 2. Check whether `field` is cleared ONLY in `.finally(...)` or a `try {} finally {}` block.
    let cleared_in_finally = stmts_clear_field_in_finally(stmts, &field, module_level);
    let cleared_before_publish = !cleared_in_finally && stmts_clear_field_anywhere(stmts, &field, module_level);
    let publishes = cleared_in_finally && !cleared_before_publish;

    // 3. Check whether `await this.<field>` (or `await <field>`) runs even when queue is empty!
    //    Specifically: walk top-level `stmts` in order:
    //    - If we see `await this.<field>` (directly or in `if (this.<field>) await this.<field>` / `while (this.<field>) await this.<field>`)
    //      BEFORE any early `if (!this.<queue>.length) return` -> `joins_inflight = true`!
    //    - Or if there is NO early `if (!this.<queue>.length) return` and top-level `stmts` ends with `await this.<field>` -> `joins_inflight = true`!
    let joins_inflight = publishes && callee_awaits_barrier_on_empty_queue(stmts, queue_field, &field, module_level);

    // 4. Check whether a second batch chains onto a previous in-flight barrier:
    //    - Either `if (this.<field>) await this.<field>` / `while (this.<field>) await this.<field>` appears BEFORE assigning `this.<field> = ...`,
    //    - OR `this.<field>` is passed into the async helper (`prep.helper_prev_param_awaited == true`),
    //    - OR `prev = this.<field>` is awaited inside an async IIFE/chain before overwriting!
    let chains_batches = publishes
        && (prep.helper_prev_param_awaited
            || awaits_barrier_before_assign(stmts, &field, module_level)
            || (!promise_var.is_empty() && stmts_pass_field_to_helper_or_chain(stmts, &field, &promise_var, module_level)));

    BarrierAnalysis { field: Some(field), span: Some(span), publishes, joins_inflight, chains_batches }
}

fn find_barrier_assignment(stmts: &[Statement<'_>], queue_field: &str, module_level: bool, out: &mut Option<(String, Span, String)>) {
    if out.is_some() {
        return;
    }
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
            && a.operator == AssignmentOperator::Assign
            && !is_nullish_lit(&a.right)
            && !is_empty_collection_expr(&a.right)
            && let Some((field, false)) = extract_queue_assign_target(&a.left, module_level)
            && field != queue_field
            && looks_like_promise_rhs(&a.right)
        {
            let var_name = expr_ident_name(&a.right).unwrap_or_default();
            *out = Some((field, es.span, var_name));
            return;
        }
        match stmt {
            Statement::BlockStatement(b) => find_barrier_assignment(&b.body, queue_field, module_level, out),
            Statement::IfStatement(ifs) => {
                find_barrier_assignment_stmt(&ifs.consequent, queue_field, module_level, out);
                if let Some(alt) = &ifs.alternate {
                    find_barrier_assignment_stmt(alt, queue_field, module_level, out);
                }
            }
            Statement::TryStatement(t) => find_barrier_assignment(&t.block.body, queue_field, module_level, out),
            _ => {}
        }
    }
}

fn find_barrier_assignment_stmt(stmt: &Statement<'_>, queue_field: &str, module_level: bool, out: &mut Option<(String, Span, String)>) {
    match stmt {
        Statement::BlockStatement(b) => find_barrier_assignment(&b.body, queue_field, module_level, out),
        other => find_barrier_assignment(std::slice::from_ref(other), queue_field, module_level, out),
    }
}

fn looks_like_promise_rhs(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(_) | Expression::CallExpression(_) | Expression::NewExpression(_))
}

fn stmts_clear_field_in_finally(stmts: &[Statement<'_>], field: &str, module_level: bool) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::TryStatement(t) => {
                if let Some(fin) = &t.finalizer
                    && stmts_clear_field_anywhere(&fin.body, field, module_level)
                {
                    return true;
                }
                if stmts_clear_field_in_finally(&t.block.body, field, module_level) {
                    return true;
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init
                        && expr_has_finally_clearing_field(init, field, module_level)
                    {
                        return true;
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if expr_has_finally_clearing_field(&es.expression, field, module_level) {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_clear_field_in_finally(&b.body, field, module_level) {
                    return true;
                }
            }
            Statement::IfStatement(ifs)
                if stmt_clears_field_in_finally(&ifs.consequent, field, module_level)
                    || ifs.alternate.as_ref().is_some_and(|a| stmt_clears_field_in_finally(a, field, module_level)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmt_clears_field_in_finally(stmt: &Statement<'_>, field: &str, module_level: bool) -> bool {
    match stmt {
        Statement::BlockStatement(b) => stmts_clear_field_in_finally(&b.body, field, module_level),
        other => stmts_clear_field_in_finally(std::slice::from_ref(other), field, module_level),
    }
}

fn expr_has_finally_clearing_field(expr: &Expression<'_>, field: &str, module_level: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && m.property.name.as_str() == "finally"
            {
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression()
                        && callback_clears_field(ae, field, module_level)
                    {
                        return true;
                    }
                }
            }
            expr_has_finally_clearing_field(&call.callee, field, module_level)
                || call
                    .arguments
                    .iter()
                    .filter_map(Argument::as_expression)
                    .any(|e| expr_has_finally_clearing_field(e, field, module_level))
        }
        Expression::AssignmentExpression(a) => expr_has_finally_clearing_field(&a.right, field, module_level),
        Expression::AwaitExpression(aw) => expr_has_finally_clearing_field(&aw.argument, field, module_level),
        _ => false,
    }
}

fn callback_clears_field(expr: &Expression<'_>, field: &str, module_level: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => stmts_clear_field_anywhere(&b.statements, field, module_level),
            other => other.as_expression().is_some_and(|e| expr_clears_field(e, field, module_level)),
        },
        Expression::FunctionExpression(f) => {
            f.body.as_deref().is_some_and(|b| stmts_clear_field_anywhere(&b.statements, field, module_level))
        }
        _ => false,
    }
}

fn stmts_clear_field_anywhere(stmts: &[Statement<'_>], field: &str, module_level: bool) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if expr_clears_field(&es.expression, field, module_level) {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_clear_field_anywhere(&b.body, field, module_level) {
                    return true;
                }
            }
            Statement::IfStatement(ifs) => {
                let in_cons = match &ifs.consequent {
                    Statement::BlockStatement(b) => stmts_clear_field_anywhere(&b.body, field, module_level),
                    other => stmts_clear_field_anywhere(std::slice::from_ref(other), field, module_level),
                };
                if in_cons {
                    return true;
                }
                if let Some(alt) = &ifs.alternate {
                    let in_alt = match alt {
                        Statement::BlockStatement(b) => stmts_clear_field_anywhere(&b.body, field, module_level),
                        other => stmts_clear_field_anywhere(std::slice::from_ref(other), field, module_level),
                    };
                    if in_alt {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_clears_field(expr: &Expression<'_>, field: &str, module_level: bool) -> bool {
    if let Expression::AssignmentExpression(a) = unwrap_expr(expr)
        && a.operator == AssignmentOperator::Assign
        && is_nullish_lit(&a.right)
        && let Some((f, false)) = extract_queue_assign_target(&a.left, module_level)
    {
        return f == field;
    }
    false
}

fn callee_awaits_barrier_on_empty_queue(stmts: &[Statement<'_>], queue_field: &str, barrier_field: &str, module_level: bool) -> bool {
    for stmt in stmts {
        // Early return on empty queue BEFORE awaiting barrier -> does NOT join in-flight!
        if is_empty_queue_early_return(stmt, queue_field, module_level) {
            return false;
        }
        // Unconditional `await this.B` or `if (this.B) await this.B` or `while (this.B) await this.B`
        // or `if (this.B) return this.B`!
        if stmt_awaits_or_returns_barrier(stmt, barrier_field, module_level) {
            return true;
        }
    }
    false
}

fn is_empty_queue_early_return(stmt: &Statement<'_>, queue_field: &str, module_level: bool) -> bool {
    let Statement::IfStatement(ifs) = stmt else { return false };
    let cond_checks_empty = expr_checks_queue_empty(&ifs.test, queue_field, module_level);
    let cons_returns = stmt_is_simple_return(&ifs.consequent);
    cond_checks_empty && cons_returns
}

fn expr_checks_queue_empty(expr: &Expression<'_>, queue_field: &str, module_level: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            expr_is_queue_length_or_size(&u.argument, queue_field, module_level)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (expr_is_queue_length_or_size(&b.left, queue_field, module_level) && is_num_lit(&b.right, 0.0))
                || (expr_is_queue_length_or_size(&b.right, queue_field, module_level) && is_num_lit(&b.left, 0.0))
        }
        _ => false,
    }
}

fn expr_is_queue_length_or_size(expr: &Expression<'_>, queue_field: &str, module_level: bool) -> bool {
    if let Expression::StaticMemberExpression(m) = unwrap_expr(expr)
        && matches!(m.property.name.as_str(), "length" | "size")
        && let Some((q, false)) = extract_queue_target(&m.object, module_level)
    {
        return q == queue_field;
    }
    false
}

fn stmt_is_simple_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.len() == 1 && matches!(b.body[0], Statement::ReturnStatement(_)),
        _ => false,
    }
}

fn stmt_awaits_or_returns_barrier(stmt: &Statement<'_>, barrier_field: &str, module_level: bool) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => {
            matches!(unwrap_expr(&es.expression), Expression::AwaitExpression(aw) if expr_is_target_field(&aw.argument, barrier_field, module_level))
        }
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|arg| {
            expr_is_target_field(arg, barrier_field, module_level)
                || matches!(unwrap_expr(arg), Expression::AwaitExpression(aw) if expr_is_target_field(&aw.argument, barrier_field, module_level))
        }),
        Statement::IfStatement(ifs) => {
            expr_mentions_target_field(&ifs.test, barrier_field, module_level)
                && stmt_block_awaits_or_returns_barrier(&ifs.consequent, barrier_field, module_level)
        }
        Statement::WhileStatement(w) => {
            expr_mentions_target_field(&w.test, barrier_field, module_level)
                && stmt_block_awaits_or_returns_barrier(&w.body, barrier_field, module_level)
        }
        Statement::TryStatement(t) => t.block.body.iter().any(|s| stmt_awaits_or_returns_barrier(s, barrier_field, module_level)),
        _ => false,
    }
}

fn stmt_block_awaits_or_returns_barrier(stmt: &Statement<'_>, barrier_field: &str, module_level: bool) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_awaits_or_returns_barrier(s, barrier_field, module_level)),
        other => stmt_awaits_or_returns_barrier(other, barrier_field, module_level),
    }
}

fn awaits_barrier_before_assign(stmts: &[Statement<'_>], barrier_field: &str, module_level: bool) -> bool {
    for stmt in stmts {
        if stmt_awaits_or_returns_barrier(stmt, barrier_field, module_level) {
            return true;
        }
        let mut assigned = None;
        find_barrier_assignment(std::slice::from_ref(stmt), "", module_level, &mut assigned);
        if assigned.is_some_and(|(f, _, _)| f == barrier_field) {
            return false;
        }
    }
    false
}

fn stmts_pass_field_to_helper_or_chain(stmts: &[Statement<'_>], field: &str, _promise_var: &str, module_level: bool) -> bool {
    // Check if an async IIFE or `.then(...)` awaits a captured previous `this.<field>` reference.
    let mut prev_aliases: BTreeSet<String> = BTreeSet::new();
    for stmt in stmts {
        collect_field_aliases(stmt, field, module_level, &mut prev_aliases);
        if let Some(iife) = find_async_iife_in_stmt(stmt)
            && prev_aliases.iter().any(|alias| stmts_await_ident(iife, alias))
        {
            return true;
        }
    }
    false
}

fn collect_field_aliases(stmt: &Statement<'_>, field: &str, module_level: bool, aliases: &mut BTreeSet<String>) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && expr_is_target_field(init, field, module_level)
                {
                    aliases.insert(id.name.as_str().to_string());
                }
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_field_aliases(s, field, module_level, aliases);
            }
        }
        Statement::IfStatement(ifs) => {
            collect_field_aliases(&ifs.consequent, field, module_level, aliases);
            if let Some(alt) = &ifs.alternate {
                collect_field_aliases(alt, field, module_level, aliases);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Callers, Lookup Wrappers, and Fallback Methods
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn extract_file_participants(
    fid: FileId,
    path: &str,
    text: &str,
    coordinators: &[ExtractedCoordinator],
    drain_names: &BTreeSet<String>,
    lookup_names: &BTreeSet<String>,
    wrappers: &mut Vec<LookupWrapper>,
    fallback_methods: &mut Vec<FallbackMethodInfo>,
    callers: &mut Vec<CallerCandidate>,
) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let digest = digest_text(text);

    for stmt in &parsed.program.body {
        // Class declarations (named, exported, default).
        if let Some(class) = extract_class_from_stmt(stmt) {
            let class_name = class.id.as_ref().map_or_else(|| "AnonymousClass".to_string(), |id| id.name.as_str().to_string());
            let super_class = class.heritage.as_ref().and_then(|h| expr_ident_name(&h.expression));

            for el in &class.body.body {
                let ClassElement::MethodDefinition(m) = el else { continue };
                if !matches!(m.kind, MethodDefinitionKind::Method) {
                    continue;
                }
                let Some(method_name) = property_key_name(&m.key) else { continue };
                let Some(body) = m.value.body.as_deref() else { continue };
                let stmts = body.statements.as_slice();

                // 1. Lookup wrapper? (e.g. `wrapDynamicImport` calling `this.getById(...)`)
                if let Some(called_lookup) = stmts_call_this_method(stmts, lookup_names) {
                    wrappers.push(LookupWrapper {
                        path: path.to_string(),
                        digest: digest.clone(),
                        class_name: class_name.clone(),
                        super_class: super_class.clone(),
                        method_name: method_name.clone(),
                        calls_lookup: called_lookup,
                        site: make_site(path, text, &lines, m.span, &format!("fallback lookup wrapper `{class_name}.{method_name}`")),
                    });
                }

                // 2. Fallback route method? (e.g. `ModuleRunner.fetchModule` awaiting transport then calling fallback lookup)
                if let Some(fb) =
                    extract_fallback_method_info(fid, path, text, &lines, &digest, Some(class_name.clone()), &method_name, stmts, m.span)
                {
                    fallback_methods.push(fb);
                }

                // 3. Caller / reader method gating + awaiting a coordinator's drain method?
                if m.value.r#async {
                    extract_callers_from_stmts(
                        fid,
                        path,
                        text,
                        &lines,
                        &digest,
                        Some(class_name.clone()),
                        super_class.clone(),
                        &format!("{class_name}.{method_name}"),
                        stmts,
                        coordinators,
                        drain_names,
                        callers,
                    );
                }
            }
        }

        // Top-level / exported functions and arrow functions.
        let mut top_fns = Vec::new();
        collect_top_level_fns(stmt, &mut top_fns);
        for func in top_fns {
            if let Some(fb) = extract_fallback_method_info(fid, path, text, &lines, &digest, None, &func.name, func.stmts, func.span) {
                fallback_methods.push(fb);
            }
            if func.is_async {
                extract_callers_from_stmts(
                    fid,
                    path,
                    text,
                    &lines,
                    &digest,
                    None,
                    None,
                    &func.name,
                    func.stmts,
                    coordinators,
                    drain_names,
                    callers,
                );
            }
            // Also check nested async methods/callbacks returned from factory functions (e.g. `createRunner() { return { async fetchModule() { ... } } }`).
            extract_nested_async_callers(fid, path, text, &lines, &digest, &func.name, func.stmts, coordinators, drain_names, callers);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_nested_async_callers(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    enclosing: &str,
    stmts: &[Statement<'_>],
    coordinators: &[ExtractedCoordinator],
    drain_names: &BTreeSet<String>,
    callers: &mut Vec<CallerCandidate>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_expr_for_nested_async(fid, path, text, lines, digest, enclosing, arg, coordinators, drain_names, callers);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        let name = match &d.id {
                            BindingPattern::BindingIdentifier(id) => format!("{enclosing}.{}", id.name.as_str()),
                            _ => enclosing.to_string(),
                        };
                        scan_expr_for_nested_async(fid, path, text, lines, digest, &name, init, coordinators, drain_names, callers);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                scan_expr_for_nested_async(fid, path, text, lines, digest, enclosing, &es.expression, coordinators, drain_names, callers);
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = f.body.as_deref() {
                    let fname = f.id.as_ref().map_or_else(|| enclosing.to_string(), |id| format!("{enclosing}.{}", id.name.as_str()));
                    if f.r#async {
                        extract_callers_from_stmts(
                            fid,
                            path,
                            text,
                            lines,
                            digest,
                            None,
                            None,
                            &fname,
                            &body.statements,
                            coordinators,
                            drain_names,
                            callers,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_expr_for_nested_async(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    enclosing: &str,
    expr: &Expression<'_>,
    coordinators: &[ExtractedCoordinator],
    drain_names: &BTreeSet<String>,
    callers: &mut Vec<CallerCandidate>,
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            if a.r#async
                && let ArrowFunctionBody::FunctionBody(b) = &a.body
            {
                extract_callers_from_stmts(
                    fid,
                    path,
                    text,
                    lines,
                    digest,
                    None,
                    None,
                    enclosing,
                    &b.statements,
                    coordinators,
                    drain_names,
                    callers,
                );
            }
        }
        Expression::FunctionExpression(f) => {
            if f.r#async
                && let Some(b) = f.body.as_deref()
            {
                extract_callers_from_stmts(
                    fid,
                    path,
                    text,
                    lines,
                    digest,
                    None,
                    None,
                    enclosing,
                    &b.statements,
                    coordinators,
                    drain_names,
                    callers,
                );
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) = prop {
                    let pname = property_key_name(&p.key).unwrap_or_else(|| "method".to_string());
                    let full = format!("{enclosing}.{pname}");
                    scan_expr_for_nested_async(fid, path, text, lines, digest, &full, &p.value, coordinators, drain_names, callers);
                }
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_expr_for_nested_async(fid, path, text, lines, digest, enclosing, ae, coordinators, drain_names, callers);
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_expr_for_nested_async(fid, path, text, lines, digest, enclosing, ae, coordinators, drain_names, callers);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_fallback_method_info(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    class_name: Option<String>,
    method_name: &str,
    stmts: &[Statement<'_>],
    span: Span,
) -> Option<FallbackMethodInfo> {
    let mut transport_site: Option<PublicationSite> = None;
    let mut post_await_calls = Vec::new();
    let mut fallback_calls = Vec::new();
    let mut seen_await = false;

    scan_fallback_stmts(stmts, path, text, lines, &mut seen_await, &mut transport_site, &mut post_await_calls, &mut fallback_calls);

    if !seen_await && fallback_calls.is_empty() {
        return None;
    }

    Some(FallbackMethodInfo {
        file_id: fid,
        path: path.to_string(),
        digest: digest.to_string(),
        class_name,
        method_name: method_name.to_string(),
        has_async_transport: seen_await,
        transport_site,
        post_await_calls,
        fallback_calls,
        site: make_site(path, text, lines, span, &format!("fallback route `{method_name}`")),
    })
}

#[allow(clippy::too_many_arguments)]
fn scan_fallback_stmts(
    stmts: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex,
    seen_await: &mut bool,
    transport_site: &mut Option<PublicationSite>,
    post_await_calls: &mut Vec<PostAwaitCall>,
    fallback_calls: &mut Vec<String>,
) {
    for stmt in stmts {
        if let Some(aw_span) = first_await_span_in_stmt(stmt) {
            if !*seen_await {
                *seen_await = true;
                *transport_site = Some(make_site(path, text, lines, aw_span, "async fallback transport"));
            } else {
                collect_member_calls_in_stmt(stmt, path, text, lines, post_await_calls);
            }
        } else if *seen_await {
            collect_member_calls_in_stmt(stmt, path, text, lines, post_await_calls);
        }
        collect_called_names_in_stmt(stmt, fallback_calls);

        match stmt {
            Statement::BlockStatement(b) => {
                scan_fallback_stmts(&b.body, path, text, lines, seen_await, transport_site, post_await_calls, fallback_calls);
            }
            Statement::IfStatement(ifs) => {
                scan_fallback_stmt(&ifs.consequent, path, text, lines, seen_await, transport_site, post_await_calls, fallback_calls);
                if let Some(alt) = &ifs.alternate {
                    scan_fallback_stmt(alt, path, text, lines, seen_await, transport_site, post_await_calls, fallback_calls);
                }
            }
            Statement::TryStatement(t) => {
                scan_fallback_stmts(&t.block.body, path, text, lines, seen_await, transport_site, post_await_calls, fallback_calls);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_fallback_stmt(
    stmt: &Statement<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex,
    seen_await: &mut bool,
    transport_site: &mut Option<PublicationSite>,
    post_await_calls: &mut Vec<PostAwaitCall>,
    fallback_calls: &mut Vec<String>,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            scan_fallback_stmts(&b.body, path, text, lines, seen_await, transport_site, post_await_calls, fallback_calls);
        }
        other => {
            scan_fallback_stmts(
                std::slice::from_ref(other),
                path,
                text,
                lines,
                seen_await,
                transport_site,
                post_await_calls,
                fallback_calls,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_callers_from_stmts(
    fid: FileId,
    path: &str,
    text: &str,
    lines: &LineIndex,
    digest: &str,
    class_name: Option<String>,
    super_class: Option<String>,
    caller_name: &str,
    stmts: &[Statement<'_>],
    coordinators: &[ExtractedCoordinator],
    drain_names: &BTreeSet<String>,
    callers: &mut Vec<CallerCandidate>,
) {
    // Collect local receiver aliases (`const m = this.mocker`, `const m = new Coordinator()`).
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut local_new_vars: BTreeSet<String> = BTreeSet::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    let init = unwrap_expr(init);
                    if matches!(init, Expression::NewExpression(_)) {
                        local_new_vars.insert(id.name.as_str().to_string());
                    } else if let Some(chain) = normalize_expr_chain(init, &aliases) {
                        aliases.insert(id.name.as_str().to_string(), chain);
                    }
                }
            }
        }
    }

    // Find statement index containing the gate + `await <recv>.<drain_method>()`.
    let mut gate_found: Option<(usize, String, String, Option<String>, CallerGateKind, Span)> = None;
    for (idx, stmt) in stmts.iter().enumerate() {
        if let Some(g) = match_caller_gate_stmt(stmt, drain_names, &aliases) {
            gate_found = Some((idx, g.receiver, g.drain_method, g.queue_field, g.gate, g.span));
            break;
        }
    }

    let Some((gate_idx, receiver_key, drain_method, queue_field, gate, gate_span)) = gate_found else {
        for stmt in stmts {
            if let Statement::TryStatement(t) = stmt {
                extract_callers_from_stmts(
                    fid,
                    path,
                    text,
                    lines,
                    digest,
                    class_name.clone(),
                    super_class.clone(),
                    caller_name,
                    &t.block.body,
                    coordinators,
                    drain_names,
                    callers,
                );
            }
        }
        return;
    };

    let receiver_is_local_new = local_new_vars.contains(&receiver_key);

    // Inspect statements AFTER `gate_idx` for:
    // 1. Primary lookup `<recv>.<lookup>(...)`
    // 2. Later unconditional wait (`await <recv>.<barrier>` or `await <recv>.<drain>()`)
    // 3. Fallback route (inline async transport + second lookup, or super/this/member/direct call)
    let after_gate = &stmts[gate_idx + 1..];
    let candidate_lookups: BTreeSet<String> =
        coordinators.iter().filter(|c| c.drain_method == drain_method).flat_map(|c| c.lookup_methods.keys().cloned()).collect();
    let candidate_barriers: BTreeSet<String> =
        coordinators.iter().filter(|c| c.drain_method == drain_method).filter_map(|c| c.callee_barrier_field.clone()).collect();

    let mut primary_lookup: Option<(String, Span, usize)> = None;
    for (rel_idx, stmt) in after_gate.iter().enumerate() {
        if let Some((mname, sp)) = find_primary_lookup_in_stmt(stmt, &receiver_key, &candidate_lookups, &aliases) {
            primary_lookup = Some((mname, sp, rel_idx));
            break;
        }
    }

    let Some((primary_lookup_method, primary_lookup_span, lookup_rel_idx)) = primary_lookup else {
        return;
    };

    // Check statements after primary lookup (plus the missed branch of the lookup statement itself)
    // for a later unconditional wait and fallback routes.
    let mut later_unconditional_wait = false;
    let mut inline_transport_site: Option<PublicationSite> = None;
    let mut inline_post_await_calls = Vec::new();
    let mut fallback_targets = Vec::new();
    let mut fallback_direct_site: Option<PublicationSite> = None;
    let mut seen_inline_await = false;

    // Check missed branch inside `after_gate[lookup_rel_idx]` (e.g., `if (!mock) { ... }`).
    let lookup_stmt = &after_gate[lookup_rel_idx];
    if let Some(missed_stmts) = extract_missed_branch_from_lookup_stmt(lookup_stmt) {
        analyze_fallback_slice(
            missed_stmts,
            path,
            text,
            lines,
            &receiver_key,
            &drain_method,
            &candidate_barriers,
            &aliases,
            &mut later_unconditional_wait,
            &mut seen_inline_await,
            &mut inline_transport_site,
            &mut inline_post_await_calls,
            &mut fallback_targets,
            &mut fallback_direct_site,
        );
    }

    // Check all subsequent statements after `lookup_rel_idx` (when hit branch returned early: `if (mock) return mock; <fallback>`).
    let rest_after_lookup = &after_gate[lookup_rel_idx + 1..];
    analyze_fallback_slice(
        rest_after_lookup,
        path,
        text,
        lines,
        &receiver_key,
        &drain_method,
        &candidate_barriers,
        &aliases,
        &mut later_unconditional_wait,
        &mut seen_inline_await,
        &mut inline_transport_site,
        &mut inline_post_await_calls,
        &mut fallback_targets,
        &mut fallback_direct_site,
    );

    let has_best_effort_only = fallback_targets.is_empty() && inline_transport_site.is_none() && fallback_direct_site.is_none();

    callers.push(CallerCandidate {
        file_id: fid,
        path: path.to_string(),
        digest: digest.to_string(),
        class_name,
        super_class,
        caller_name: caller_name.to_string(),
        receiver_is_local_new,
        queue_field,
        drain_method,
        gate,
        gate_site: make_site(path, text, lines, gate_span, &format!("caller gate in `{caller_name}`")),
        primary_lookup_method: Some(primary_lookup_method.clone()),
        primary_lookup_site: Some(make_site(path, text, lines, primary_lookup_span, &format!("primary lookup `{primary_lookup_method}`"))),
        later_unconditional_wait,
        inline_transport_site,
        inline_post_await_calls,
        fallback_targets,
        fallback_direct_site,
        has_best_effort_only,
    });
}

struct MatchedGate {
    receiver: String,
    drain_method: String,
    queue_field: Option<String>,
    gate: CallerGateKind,
    span: Span,
}

fn match_caller_gate_stmt(stmt: &Statement<'_>, drain_names: &BTreeSet<String>, aliases: &BTreeMap<String, String>) -> Option<MatchedGate> {
    match stmt {
        // `if (<cond>) { await <recv>.<drain>() }`
        Statement::IfStatement(ifs) => {
            let (recv, drain_method) = find_awaited_drain_call_in_stmt(&ifs.consequent, drain_names, aliases)?;
            let (queue_field, barrier_field) = analyze_gate_condition(&ifs.test, &recv, aliases);
            let gate = match barrier_field {
                Some(bf) => CallerGateKind::QueueOrBarrier { barrier_field: bf },
                None if queue_field.is_some() => CallerGateKind::QueueLengthOnly,
                None => {
                    // Check if condition calls a predicate method `recv.hasPending()`.
                    let pred_name = match_predicate_call(&ifs.test, &recv, aliases)?;
                    CallerGateKind::QueueOrBarrier { barrier_field: format!("__pred:{pred_name}") }
                }
            };
            Some(MatchedGate { receiver: recv, drain_method, queue_field, gate, span: ifs.span })
        }
        // Unconditional `await <recv>.<drain>()`
        Statement::ExpressionStatement(es) => {
            let (recv, drain_method) = match_awaited_drain_expr(&es.expression, drain_names, aliases)?;
            Some(MatchedGate { receiver: recv, drain_method, queue_field: None, gate: CallerGateKind::UnconditionalAwait, span: es.span })
        }
        _ => None,
    }
}

fn find_awaited_drain_call_in_stmt(
    stmt: &Statement<'_>,
    drain_names: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<(String, String)> {
    match stmt {
        Statement::ExpressionStatement(es) => match_awaited_drain_expr(&es.expression, drain_names, aliases),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                if let Some(found) = find_awaited_drain_call_in_stmt(s, drain_names, aliases) {
                    return Some(found);
                }
            }
            None
        }
        _ => None,
    }
}

fn match_awaited_drain_expr(
    expr: &Expression<'_>,
    drain_names: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<(String, String)> {
    let Expression::AwaitExpression(aw) = unwrap_expr(expr) else { return None };
    let Expression::CallExpression(call) = unwrap_expr(&aw.argument) else { return None };
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            let name = m.property.name.as_str();
            if !drain_names.contains(name) {
                return None;
            }
            let recv = normalize_expr_chain(&m.object, aliases)?;
            Some((recv, name.to_string()))
        }
        Expression::Identifier(id) if drain_names.contains(id.name.as_str()) => {
            Some(("__module".to_string(), id.name.as_str().to_string()))
        }
        _ => None,
    }
}

fn analyze_gate_condition(expr: &Expression<'_>, recv: &str, aliases: &BTreeMap<String, String>) -> (Option<String>, Option<String>) {
    let mut queue_field = None;
    let mut barrier_field = None;
    collect_gate_terms(expr, recv, aliases, &mut queue_field, &mut barrier_field);
    (queue_field, barrier_field)
}

fn collect_gate_terms(
    expr: &Expression<'_>,
    recv: &str,
    aliases: &BTreeMap<String, String>,
    queue_field: &mut Option<String>,
    barrier_field: &mut Option<String>,
) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            collect_gate_terms(&l.left, recv, aliases, queue_field, barrier_field);
            collect_gate_terms(&l.right, recv, aliases, queue_field, barrier_field);
        }
        Expression::BinaryExpression(b) => {
            // `recv.queue.length > 0` or `recv.barrier !== undefined` or `recv.barrier != null`
            if let Some(q) = match_recv_queue_len(&b.left, recv, aliases).or_else(|| match_recv_queue_len(&b.right, recv, aliases)) {
                *queue_field = Some(q);
                return;
            }
            if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) {
                if is_nullish_lit(&b.right)
                    && let Some(bf) = match_recv_field(&b.left, recv, aliases)
                {
                    *barrier_field = Some(bf);
                } else if is_nullish_lit(&b.left)
                    && let Some(bf) = match_recv_field(&b.right, recv, aliases)
                {
                    *barrier_field = Some(bf);
                }
            }
        }
        Expression::CallExpression(call) if matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == "Boolean") => {
            if let Some(arg) = call.arguments.first().and_then(Argument::as_expression) {
                collect_gate_terms(arg, recv, aliases, queue_field, barrier_field);
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            // `!!recv.barrier`
            if let Expression::UnaryExpression(inner) = unwrap_expr(&u.argument)
                && inner.operator == UnaryOperator::LogicalNot
            {
                collect_gate_terms(&inner.argument, recv, aliases, queue_field, barrier_field);
            }
        }
        other => {
            if let Some(q) = match_recv_queue_len(other, recv, aliases) {
                *queue_field = Some(q);
            } else if let Some(bf) = match_recv_field(other, recv, aliases) {
                *barrier_field = Some(bf);
            }
        }
    }
}

fn match_recv_queue_len(expr: &Expression<'_>, recv: &str, aliases: &BTreeMap<String, String>) -> Option<String> {
    let Expression::StaticMemberExpression(m) = unwrap_expr(expr) else { return None };
    if !matches!(m.property.name.as_str(), "length" | "size") {
        return None;
    }
    if recv == "__module" {
        return expr_ident_name(&m.object);
    }
    // Check `recv.<queue>` directly, or local alias `q` where `q` aliases `recv.<queue>` or `<obj>.<queue>` where `<obj>` matches `recv` suffix!
    if let Some(chain) = normalize_expr_chain(&m.object, aliases) {
        if let Some(rest) = chain.strip_prefix(&format!("{recv}."))
            && !rest.contains('.')
        {
            return Some(rest.to_string());
        }
        // Also support `const m = this.mocker` or `mocker.queue.length` paired with `this.mocker.resolveMocks()`:
        // if `recv` ends with `.mocker` and `chain` is `mocker.<queue>`.
        if let Some((prefix, prop)) = chain.rsplit_once('.')
            && (recv == prefix || recv.ends_with(&format!(".{prefix}")))
        {
            return Some(prop.to_string());
        }
    }
    None
}

fn match_recv_field(expr: &Expression<'_>, recv: &str, aliases: &BTreeMap<String, String>) -> Option<String> {
    if recv == "__module" {
        return expr_ident_name(expr);
    }
    let chain = normalize_expr_chain(expr, aliases)?;
    if let Some(rest) = chain.strip_prefix(&format!("{recv}."))
        && !rest.contains('.')
    {
        return Some(rest.to_string());
    }
    if let Some((prefix, prop)) = chain.rsplit_once('.')
        && (recv == prefix || recv.ends_with(&format!(".{prefix}")))
    {
        return Some(prop.to_string());
    }
    None
}

fn match_predicate_call(expr: &Expression<'_>, recv: &str, aliases: &BTreeMap<String, String>) -> Option<String> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    if !call.arguments.is_empty() {
        return None;
    }
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            let obj = normalize_expr_chain(&m.object, aliases)?;
            if obj == recv || recv.ends_with(&format!(".{obj}")) { Some(m.property.name.as_str().to_string()) } else { None }
        }
        Expression::Identifier(id) if recv == "__module" => Some(id.name.as_str().to_string()),
        _ => None,
    }
}

fn find_primary_lookup_in_stmt(
    stmt: &Statement<'_>,
    recv: &str,
    candidate_lookups: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<(String, Span)> {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init
                    && let Some(found) = find_lookup_call_in_expr(init, recv, candidate_lookups, aliases)
                {
                    return Some(found);
                }
            }
            None
        }
        Statement::ExpressionStatement(es) => find_lookup_call_in_expr(&es.expression, recv, candidate_lookups, aliases),
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| find_lookup_call_in_expr(e, recv, candidate_lookups, aliases)),
        Statement::IfStatement(ifs) => find_lookup_call_in_expr(&ifs.test, recv, candidate_lookups, aliases)
            .or_else(|| find_primary_lookup_in_stmt(&ifs.consequent, recv, candidate_lookups, aliases))
            .or_else(|| ifs.alternate.as_ref().and_then(|a| find_primary_lookup_in_stmt(a, recv, candidate_lookups, aliases))),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                if let Some(found) = find_primary_lookup_in_stmt(s, recv, candidate_lookups, aliases) {
                    return Some(found);
                }
            }
            None
        }
        _ => None,
    }
}

fn find_lookup_call_in_expr(
    expr: &Expression<'_>,
    recv: &str,
    candidate_lookups: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<(String, Span)> {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => find_lookup_call_in_expr(&aw.argument, recv, candidate_lookups, aliases),
        Expression::CallExpression(call) => match unwrap_expr(&call.callee) {
            Expression::StaticMemberExpression(m) => {
                let mname = m.property.name.as_str();
                if candidate_lookups.contains(mname)
                    && let Some(obj) = normalize_expr_chain(&m.object, aliases)
                    && (obj == recv || recv.ends_with(&format!(".{obj}")))
                {
                    return Some((mname.to_string(), call.span));
                }
                None
            }
            Expression::Identifier(id) if recv == "__module" && candidate_lookups.contains(id.name.as_str()) => {
                Some((id.name.as_str().to_string(), call.span))
            }
            _ => None,
        },
        Expression::LogicalExpression(l) => find_lookup_call_in_expr(&l.left, recv, candidate_lookups, aliases)
            .or_else(|| find_lookup_call_in_expr(&l.right, recv, candidate_lookups, aliases)),
        _ => None,
    }
}

fn extract_missed_branch_from_lookup_stmt<'a>(stmt: &'a Statement<'a>) -> Option<&'a [Statement<'a>]> {
    if let Statement::IfStatement(ifs) = stmt {
        if let Some(alt) = &ifs.alternate
            && let Statement::BlockStatement(b) = alt
        {
            return Some(&b.body);
        }
        if let Statement::BlockStatement(b) = &ifs.consequent {
            return Some(&b.body);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn analyze_fallback_slice(
    stmts: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex,
    recv: &str,
    drain_method: &str,
    candidate_barriers: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
    later_unconditional_wait: &mut bool,
    seen_inline_await: &mut bool,
    inline_transport_site: &mut Option<PublicationSite>,
    inline_post_await_calls: &mut Vec<PostAwaitCall>,
    fallback_targets: &mut Vec<FallbackTarget>,
    fallback_direct_site: &mut Option<PublicationSite>,
) {
    for stmt in stmts {
        // Check for a later unconditional wait on barrier or drain before fallback decision.
        if stmt_is_later_barrier_wait(stmt, recv, drain_method, candidate_barriers, aliases) {
            *later_unconditional_wait = true;
        }

        // Check for `super.<m>(...)`, `this.<m>(...)`, `<obj>.<m>(...)`, or `<fn>(...)` fallback calls.
        collect_fallback_targets_in_stmt(stmt, path, text, lines, fallback_targets, fallback_direct_site);

        // Check for inline async transport followed by a second lookup.
        if let Some(aw_span) = first_await_span_in_stmt(stmt) {
            if !*seen_inline_await {
                *seen_inline_await = true;
                *inline_transport_site = Some(make_site(path, text, lines, aw_span, "async fallback transport"));
            } else {
                collect_member_calls_in_stmt(stmt, path, text, lines, inline_post_await_calls);
            }
        } else if *seen_inline_await {
            collect_member_calls_in_stmt(stmt, path, text, lines, inline_post_await_calls);
        }
    }
}

fn stmt_is_later_barrier_wait(
    stmt: &Statement<'_>,
    recv: &str,
    drain_method: &str,
    candidate_barriers: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> bool {
    let Statement::ExpressionStatement(es) = stmt else { return false };
    let Expression::AwaitExpression(aw) = unwrap_expr(&es.expression) else { return false };
    match unwrap_expr(&aw.argument) {
        Expression::StaticMemberExpression(m) => {
            candidate_barriers.contains(m.property.name.as_str())
                && normalize_expr_chain(&m.object, aliases).is_some_and(|o| o == recv || recv.ends_with(&format!(".{o}")))
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                m.property.name.as_str() == drain_method
                    && normalize_expr_chain(&m.object, aliases).is_some_and(|o| o == recv || recv.ends_with(&format!(".{o}")))
            } else {
                false
            }
        }
        Expression::Identifier(id) if recv == "__module" => candidate_barriers.contains(id.name.as_str()),
        _ => false,
    }
}

fn collect_fallback_targets_in_stmt(
    stmt: &Statement<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex,
    targets: &mut Vec<FallbackTarget>,
    direct_site: &mut Option<PublicationSite>,
) {
    match stmt {
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_fallback_targets_in_expr(arg, path, text, lines, targets, direct_site);
            }
        }
        Statement::ExpressionStatement(es) => {
            collect_fallback_targets_in_expr(&es.expression, path, text, lines, targets, direct_site);
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    collect_fallback_targets_in_expr(init, path, text, lines, targets, direct_site);
                }
            }
        }
        Statement::IfStatement(ifs) => {
            collect_fallback_targets_in_stmt(&ifs.consequent, path, text, lines, targets, direct_site);
            if let Some(alt) = &ifs.alternate {
                collect_fallback_targets_in_stmt(alt, path, text, lines, targets, direct_site);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_fallback_targets_in_stmt(s, path, text, lines, targets, direct_site);
            }
        }
        _ => {}
    }
}

fn collect_fallback_targets_in_expr(
    expr: &Expression<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex,
    targets: &mut Vec<FallbackTarget>,
    direct_site: &mut Option<PublicationSite>,
) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => {
            collect_fallback_targets_in_expr(&aw.argument, path, text, lines, targets, direct_site);
        }
        Expression::CallExpression(call) => {
            if direct_site.is_none() {
                *direct_site = Some(make_site(path, text, lines, call.span, "fallback route call"));
            }
            match unwrap_expr(&call.callee) {
                Expression::StaticMemberExpression(m) => {
                    let method = m.property.name.as_str().to_string();
                    match unwrap_expr(&m.object) {
                        Expression::Super(_) => targets.push(FallbackTarget::SuperMethod(method)),
                        Expression::ThisExpression(_) => targets.push(FallbackTarget::ThisMethod(method)),
                        _ => targets.push(FallbackTarget::MemberCall { method }),
                    }
                }
                Expression::Identifier(id) => {
                    targets.push(FallbackTarget::DirectCall(id.name.as_str().to_string()));
                }
                _ => {}
            }
        }
        Expression::ImportExpression(imp) if direct_site.is_none() => {
            *direct_site = Some(make_site(path, text, lines, imp.span, "dynamic fallback import"));
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Cross-File Linking & Fallback Resolution
// ---------------------------------------------------------------------------

fn match_coordinators_for_caller(
    caller: &CallerCandidate,
    coordinators: &[ExtractedCoordinator],
    forward_imports: &BTreeMap<FileId, BTreeSet<FileId>>,
    reverse_imports: &BTreeMap<FileId, BTreeSet<FileId>>,
) -> Vec<usize> {
    let mut exact: Vec<usize> = Vec::new();
    for (idx, coord) in coordinators.iter().enumerate() {
        if coord.drain_method != caller.drain_method {
            continue;
        }
        if let Some(cq) = &caller.queue_field
            && cq != &coord.queue_field
        {
            continue;
        }
        exact.push(idx);
    }
    if exact.len() <= 1 {
        return exact;
    }

    // Prefer coordinators in the same file.
    let same_file: Vec<usize> = exact.iter().copied().filter(|&i| coordinators[i].file_id == caller.file_id).collect();
    if !same_file.is_empty() {
        return same_file;
    }

    // Prefer coordinators reachable in the import graph (within 3 hops).
    let reachable = reachable_files(caller.file_id, forward_imports, reverse_imports, 3);
    let connected: Vec<usize> = exact.iter().copied().filter(|&i| reachable.contains(&coordinators[i].file_id)).collect();
    if !connected.is_empty() {
        return connected;
    }

    // Multiple unrelated coordinators match with no import connection -> return all so caller flags Unknown!
    exact
}

fn reachable_files(
    start: FileId,
    forward: &BTreeMap<FileId, BTreeSet<FileId>>,
    reverse: &BTreeMap<FileId, BTreeSet<FileId>>,
    max_hops: usize,
) -> BTreeSet<FileId> {
    let mut visited = BTreeSet::new();
    let mut frontier = BTreeSet::new();
    visited.insert(start);
    frontier.insert(start);
    for _ in 0..max_hops {
        let mut next = BTreeSet::new();
        for fid in &frontier {
            if let Some(f) = forward.get(fid) {
                for &n in f {
                    if visited.insert(n) {
                        next.insert(n);
                    }
                }
            }
            if let Some(r) = reverse.get(fid) {
                for &n in r {
                    if visited.insert(n) {
                        next.insert(n);
                    }
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    visited
}

fn is_coordinator_lookup(coord: &ExtractedCoordinator, method_name: &str, wrappers: &[LookupWrapper]) -> bool {
    if coord.lookup_methods.contains_key(method_name) {
        return true;
    }
    wrappers.iter().any(|w| {
        w.method_name == method_name
            && coord.lookup_methods.contains_key(&w.calls_lookup)
            && (w.class_name == coord.owner_name || w.super_class.as_deref() == Some(coord.owner_name.as_str()))
    })
}

fn resolve_caller_gate(gate: &CallerGateKind, coord: &ExtractedCoordinator) -> CallerGateKind {
    if let CallerGateKind::QueueOrBarrier { barrier_field } = gate
        && let Some(pred_name) = barrier_field.strip_prefix("__pred:")
    {
        return match coord.pending_predicates.get(pred_name) {
            Some(PendingPredicate::QueueOnly) => CallerGateKind::QueueLengthOnly,
            Some(PendingPredicate::QueueOrBarrier(bf)) => CallerGateKind::QueueOrBarrier { barrier_field: bf.clone() },
            None => CallerGateKind::QueueLengthOnly,
        };
    }
    gate.clone()
}

fn resolve_fallback_route(
    caller: &CallerCandidate,
    coord: &ExtractedCoordinator,
    wrappers: &[LookupWrapper],
    fallback_methods: &[FallbackMethodInfo],
) -> (FallbackRouteKind, Vec<(String, String)>) {
    let mut extra_digests: Vec<(String, String)> = Vec::new();

    // 1. Inline async transport followed by a second lookup in the caller itself.
    if let Some(transport_site) = &caller.inline_transport_site
        && let Some(m) = match_post_await_lookup(&caller.inline_post_await_calls, coord, wrappers)
    {
        if let Some(wd) = m.wrapper_digest {
            extra_digests.push(wd);
        }
        return (
            FallbackRouteKind::AsyncTransportWithSecondLookup {
                transport_site: transport_site.clone(),
                fallback_lookup_site: m.lookup_site,
                fallback_lookup_method: m.lookup_method,
                wrapper_site: m.wrapper_site,
            },
            extra_digests,
        );
    }

    // 2. Delegated fallback route via `super.<m>`, `this.<m>`, `<obj>.<m>`, or `<fn>` (up to 2 hops).
    for target in &caller.fallback_targets {
        if let Some(fb) = find_fallback_method(target, caller, fallback_methods) {
            extra_digests.push((fb.path.clone(), fb.digest.clone()));
            if fb.has_async_transport
                && let Some(transport_site) = &fb.transport_site
                && let Some(m) = match_post_await_lookup(&fb.post_await_calls, coord, wrappers)
            {
                if let Some(wd) = m.wrapper_digest {
                    extra_digests.push(wd);
                }
                return (
                    FallbackRouteKind::AsyncTransportWithSecondLookup {
                        transport_site: transport_site.clone(),
                        fallback_lookup_site: m.lookup_site,
                        fallback_lookup_method: m.lookup_method,
                        wrapper_site: m.wrapper_site,
                    },
                    extra_digests,
                );
            }
            // One more hop inside `fb.fallback_calls`.
            for next_name in &fb.fallback_calls {
                if let Some(fb2) = fallback_methods.iter().find(|m| m.method_name == *next_name && m.path != caller.path)
                    && fb2.has_async_transport
                    && let Some(transport_site) = &fb2.transport_site
                    && let Some(m) = match_post_await_lookup(&fb2.post_await_calls, coord, wrappers)
                {
                    extra_digests.push((fb2.path.clone(), fb2.digest.clone()));
                    if let Some(wd) = m.wrapper_digest {
                        extra_digests.push(wd);
                    }
                    return (
                        FallbackRouteKind::AsyncTransportWithSecondLookup {
                            transport_site: transport_site.clone(),
                            fallback_lookup_site: m.lookup_site,
                            fallback_lookup_method: m.lookup_method,
                            wrapper_site: m.wrapper_site,
                        },
                        extra_digests,
                    );
                }
            }
            if fb.has_async_transport {
                return (
                    FallbackRouteKind::DirectFallbackWithoutSecondLookup {
                        fallback_site: fb.transport_site.clone().unwrap_or_else(|| fb.site.clone()),
                    },
                    extra_digests,
                );
            }
        }
    }

    // 3. Inline async transport or direct fallback call without a second lookup.
    if let Some(transport_site) = &caller.inline_transport_site {
        return (FallbackRouteKind::DirectFallbackWithoutSecondLookup { fallback_site: transport_site.clone() }, extra_digests);
    }
    if !caller.has_best_effort_only
        && let Some(direct_site) = &caller.fallback_direct_site
    {
        return (FallbackRouteKind::DirectFallbackWithoutSecondLookup { fallback_site: direct_site.clone() }, extra_digests);
    }

    (FallbackRouteKind::None, extra_digests)
}

fn find_fallback_method<'a>(
    target: &FallbackTarget,
    caller: &CallerCandidate,
    methods: &'a [FallbackMethodInfo],
) -> Option<&'a FallbackMethodInfo> {
    match target {
        FallbackTarget::SuperMethod(m) => {
            if let Some(sc) = &caller.super_class {
                methods.iter().find(|f| f.class_name.as_deref() == Some(sc.as_str()) && f.method_name == *m)
            } else {
                methods.iter().find(|f| f.method_name == *m && f.file_id != caller.file_id)
            }
        }
        FallbackTarget::ThisMethod(m) => methods.iter().find(|f| f.class_name == caller.class_name && f.method_name == *m).or_else(|| {
            caller.super_class.as_deref().and_then(|sc| methods.iter().find(|f| f.class_name.as_deref() == Some(sc) && f.method_name == *m))
        }),
        FallbackTarget::MemberCall { method } | FallbackTarget::DirectCall(method) => {
            methods.iter().find(|f| f.method_name == *method && f.has_async_transport)
        }
    }
}

struct PostAwaitLookupMatch {
    lookup_site: PublicationSite,
    lookup_method: String,
    wrapper_site: Option<PublicationSite>,
    wrapper_digest: Option<(String, String)>,
}

fn match_post_await_lookup(
    calls: &[PostAwaitCall],
    coord: &ExtractedCoordinator,
    wrappers: &[LookupWrapper],
) -> Option<PostAwaitLookupMatch> {
    for call in calls {
        // Direct call to a lookup method on the coordinator (e.g. `this.mocker.getById(id)`).
        if coord.lookup_methods.contains_key(&call.method_name) {
            return Some(PostAwaitLookupMatch {
                lookup_site: call.site.clone(),
                lookup_method: call.method_name.clone(),
                wrapper_site: None,
                wrapper_digest: None,
            });
        }
        // Call to a wrapper method (e.g. `this.mocker.wrapDynamicImport(...)` calling `this.getById(...)`).
        if let Some(w) = wrappers.iter().find(|w| {
            w.method_name == call.method_name
                && coord.lookup_methods.contains_key(&w.calls_lookup)
                && (w.class_name == coord.owner_name
                    || w.super_class.as_deref() == Some(coord.owner_name.as_str())
                    || coord.super_class.as_deref() == Some(w.class_name.as_str()))
        }) {
            return Some(PostAwaitLookupMatch {
                lookup_site: call.site.clone(),
                lookup_method: format!("{} -> {}", w.method_name, w.calls_lookup),
                wrapper_site: Some(w.site.clone()),
                wrapper_digest: Some((w.path.clone(), w.digest.clone())),
            });
        }
    }
    None
}

fn build_ambiguous_unknown_protocol(
    coord: &ExtractedCoordinator,
    caller: &CallerCandidate,
    matched: &[usize],
    coordinators: &[ExtractedCoordinator],
) -> Option<PublicationProtocolIr> {
    let names: Vec<String> = matched.iter().map(|&i| format!("{} ({})", coordinators[i].owner_name, coordinators[i].path)).collect();
    let mut digests = BTreeMap::new();
    digests.insert(coord.path.clone(), coord.digest.clone());
    digests.insert(caller.path.clone(), caller.digest.clone());
    let key = format!("{}::{}::{}::ambiguous", coord.owner_name, coord.drain_method, caller.caller_name);
    Some(PublicationProtocolIr {
        key,
        coordinator_name: coord.owner_name.clone(),
        coordinator_path: coord.path.clone(),
        queue_field: coord.queue_field.clone(),
        drain_method: coord.drain_method.clone(),
        registry_name: coord.registry.display_name(),
        batch_wait: coord.batch_wait,
        callee_barrier_field: coord.callee_barrier_field.clone(),
        callee_publishes_barrier: coord.callee_publishes_barrier,
        callee_joins_inflight: coord.callee_joins_inflight,
        callee_chains_batches: coord.callee_chains_batches,
        caller_name: caller.caller_name.clone(),
        caller_path: caller.path.clone(),
        caller_gate: caller.gate.clone(),
        primary_lookup_method: caller.primary_lookup_method.clone().unwrap_or_else(|| "lookup".to_string()),
        later_unconditional_wait: caller.later_unconditional_wait,
        fallback_route: FallbackRouteKind::None,
        drain_site: coord.drain_site.clone(),
        publish_site: coord.publish_site.clone(),
        barrier_site: coord.barrier_site.clone(),
        caller_gate_site: caller.gate_site.clone(),
        primary_lookup_site: caller.primary_lookup_site.clone().unwrap_or_else(|| caller.gate_site.clone()),
        source_digests: digests.into_iter().collect(),
        unknown_reason: Some(format!(
            "ambiguous worker ownership: caller matches multiple unconnected coordinators ({})",
            names.join(", ")
        )),
    })
}

// ---------------------------------------------------------------------------
// AST Helper Utilities
// ---------------------------------------------------------------------------

struct HelperCall {
    name: String,
    arg_index: usize,
    extra_this_field_args: Vec<(usize, String)>,
}

fn collect_helper_calls_with_arg(stmts: &[Statement<'_>], batch_var: &str, module_level: bool) -> Vec<HelperCall> {
    let mut out = Vec::new();
    for stmt in stmts {
        collect_helper_calls_stmt(stmt, batch_var, module_level, &mut out);
    }
    out
}

fn collect_helper_calls_stmt(stmt: &Statement<'_>, batch_var: &str, module_level: bool, out: &mut Vec<HelperCall>) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    collect_helper_calls_expr(init, batch_var, module_level, out);
                }
            }
        }
        Statement::ExpressionStatement(es) => collect_helper_calls_expr(&es.expression, batch_var, module_level, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_helper_calls_expr(arg, batch_var, module_level, out);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_helper_calls_stmt(s, batch_var, module_level, out);
            }
        }
        Statement::IfStatement(ifs) => {
            collect_helper_calls_stmt(&ifs.consequent, batch_var, module_level, out);
            if let Some(alt) = &ifs.alternate {
                collect_helper_calls_stmt(alt, batch_var, module_level, out);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_helper_calls_stmt(s, batch_var, module_level, out);
            }
        }
        _ => {}
    }
}

fn collect_helper_calls_expr(expr: &Expression<'_>, batch_var: &str, module_level: bool, out: &mut Vec<HelperCall>) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => collect_helper_calls_expr(&aw.argument, batch_var, module_level, out),
        Expression::AssignmentExpression(a) => collect_helper_calls_expr(&a.right, batch_var, module_level, out),
        Expression::CallExpression(call) => {
            // Check callee itself (e.g. `this._loadBatch(batch, this.inFlight).finally(...)`).
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                    record_helper_call(m.property.name.as_str(), call, batch_var, module_level, out);
                } else {
                    collect_helper_calls_expr(&m.object, batch_var, module_level, out);
                }
            } else if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && module_level
            {
                record_helper_call(id.name.as_str(), call, batch_var, module_level, out);
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    collect_helper_calls_expr(ae, batch_var, module_level, out);
                }
            }
        }
        _ => {}
    }
}

fn record_helper_call(name: &str, call: &CallExpression<'_>, batch_var: &str, module_level: bool, out: &mut Vec<HelperCall>) {
    let mut arg_index = None;
    let mut extra_this_field_args = Vec::new();
    for (idx, arg) in call.arguments.iter().enumerate() {
        let Some(ae) = arg.as_expression() else { continue };
        if expr_ident_name(ae).as_deref() == Some(batch_var) {
            arg_index = Some(idx);
        } else if let Some((f, false)) = extract_queue_target(ae, module_level) {
            extra_this_field_args.push((idx, f));
        }
    }
    if let Some(idx) = arg_index {
        out.push(HelperCall { name: name.to_string(), arg_index: idx, extra_this_field_args });
    }
}

fn find_async_iife_in_stmt<'a>(stmt: &'a Statement<'a>) -> Option<&'a [Statement<'a>]> {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init
                    && let Some(s) = find_async_iife_in_expr(init)
                {
                    return Some(s);
                }
            }
            None
        }
        Statement::ExpressionStatement(es) => find_async_iife_in_expr(&es.expression),
        Statement::BlockStatement(b) => b.body.iter().find_map(find_async_iife_in_stmt),
        Statement::IfStatement(ifs) => {
            find_async_iife_in_stmt(&ifs.consequent).or_else(|| ifs.alternate.as_ref().and_then(find_async_iife_in_stmt))
        }
        Statement::TryStatement(t) => t.block.body.iter().find_map(find_async_iife_in_stmt),
        _ => None,
    }
}

fn find_async_iife_in_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a [Statement<'a>]> {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(a) => find_async_iife_in_expr(&a.right),
        Expression::AwaitExpression(aw) => find_async_iife_in_expr(&aw.argument),
        Expression::CallExpression(call) => {
            match unwrap_expr(&call.callee) {
                Expression::ArrowFunctionExpression(a) if a.r#async => {
                    if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                        return Some(b.statements.as_slice());
                    }
                }
                Expression::FunctionExpression(f) if f.r#async => {
                    if let Some(b) = f.body.as_deref() {
                        return Some(b.statements.as_slice());
                    }
                }
                Expression::StaticMemberExpression(m) => return find_async_iife_in_expr(&m.object),
                _ => {}
            }
            None
        }
        _ => None,
    }
}

fn simple_this_field_return(stmts: &[Statement<'_>]) -> Option<String> {
    for stmt in stmts {
        if let Statement::ReturnStatement(r) = stmt
            && let Some(arg) = &r.argument
            && let Expression::StaticMemberExpression(m) = unwrap_expr(arg)
            && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
        {
            return Some(m.property.name.as_str().to_string());
        }
    }
    None
}

fn method_reads_registry(stmts: &[Statement<'_>], registry: &RegistryRef, underlying_field: Option<&str>, module_level: bool) -> bool {
    let mut aliases: BTreeSet<String> = BTreeSet::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(v) = stmt {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && expr_matches_registry(init, registry, underlying_field, module_level)
                {
                    aliases.insert(id.name.as_str().to_string());
                }
            }
        }
        if stmt_reads_registry(stmt, registry, underlying_field, &aliases, module_level) {
            return true;
        }
    }
    false
}

fn expr_matches_registry(expr: &Expression<'_>, registry: &RegistryRef, underlying_field: Option<&str>, module_level: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            let prop = m.property.name.as_str();
            matches!(registry, RegistryRef::Field(f) if f == prop) || underlying_field == Some(prop)
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
            {
                matches!(registry, RegistryRef::Getter(g) if g == m.property.name.as_str())
            } else {
                false
            }
        }
        Expression::Identifier(id) if module_level => matches!(registry, RegistryRef::ModuleVar(v) if v == id.name.as_str()),
        _ => false,
    }
}

fn stmt_reads_registry(
    stmt: &Statement<'_>,
    registry: &RegistryRef,
    underlying_field: Option<&str>,
    aliases: &BTreeSet<String>,
    module_level: bool,
) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => {
            r.argument.as_ref().is_some_and(|e| expr_reads_registry(e, registry, underlying_field, aliases, module_level))
        }
        Statement::VariableDeclaration(v) => v
            .declarations
            .iter()
            .filter_map(|d| d.init.as_ref())
            .any(|e| expr_reads_registry(e, registry, underlying_field, aliases, module_level)),
        Statement::ExpressionStatement(es) => expr_reads_registry(&es.expression, registry, underlying_field, aliases, module_level),
        Statement::IfStatement(ifs) => {
            expr_reads_registry(&ifs.test, registry, underlying_field, aliases, module_level)
                || stmt_reads_registry(&ifs.consequent, registry, underlying_field, aliases, module_level)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_reads_registry(a, registry, underlying_field, aliases, module_level))
        }
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_reads_registry(s, registry, underlying_field, aliases, module_level)),
        _ => false,
    }
}

fn expr_reads_registry(
    expr: &Expression<'_>,
    registry: &RegistryRef,
    underlying_field: Option<&str>,
    aliases: &BTreeSet<String>,
    module_level: bool,
) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && REGISTRY_READ_METHODS.contains(&m.property.name.as_str())
            {
                let obj = unwrap_expr(&m.object);
                if matches!(obj, Expression::Identifier(id) if aliases.contains(id.name.as_str()))
                    || expr_matches_registry(obj, registry, underlying_field, module_level)
                {
                    return true;
                }
            }
            false
        }
        Expression::ComputedMemberExpression(m) => {
            let obj = unwrap_expr(&m.object);
            matches!(obj, Expression::Identifier(id) if aliases.contains(id.name.as_str()))
                || expr_matches_registry(obj, registry, underlying_field, module_level)
        }
        Expression::LogicalExpression(l) => {
            expr_reads_registry(&l.left, registry, underlying_field, aliases, module_level)
                || expr_reads_registry(&l.right, registry, underlying_field, aliases, module_level)
        }
        Expression::ConditionalExpression(c) => {
            expr_reads_registry(&c.consequent, registry, underlying_field, aliases, module_level)
                || expr_reads_registry(&c.alternate, registry, underlying_field, aliases, module_level)
        }
        _ => false,
    }
}

fn classify_pending_predicate(
    stmts: &[Statement<'_>],
    queue_field: &str,
    barrier_field: Option<&str>,
    module_level: bool,
) -> Option<PendingPredicate> {
    for stmt in stmts {
        if let Statement::ReturnStatement(r) = stmt
            && let Some(arg) = &r.argument
        {
            let recv = if module_level { "__module" } else { "this" };
            let (q, b) = analyze_gate_condition(arg, recv, &BTreeMap::new());
            if q.as_deref() == Some(queue_field) {
                return match b {
                    Some(bf) => Some(PendingPredicate::QueueOrBarrier(bf)),
                    None => {
                        if let Some(bf) = barrier_field
                            && expr_mentions_target_field(arg, bf, module_level)
                        {
                            Some(PendingPredicate::QueueOrBarrier(bf.to_string()))
                        } else {
                            Some(PendingPredicate::QueueOnly)
                        }
                    }
                };
            }
        }
    }
    None
}

fn stmts_call_this_method(stmts: &[Statement<'_>], target_methods: &BTreeSet<String>) -> Option<String> {
    for stmt in stmts {
        if let Some(found) = stmt_calls_this_method(stmt, target_methods) {
            return Some(found);
        }
    }
    None
}

fn stmt_calls_this_method(stmt: &Statement<'_>, target_methods: &BTreeSet<String>) -> Option<String> {
    match stmt {
        Statement::VariableDeclaration(v) => {
            v.declarations.iter().filter_map(|d| d.init.as_ref()).find_map(|e| expr_calls_this_method(e, target_methods))
        }
        Statement::ExpressionStatement(es) => expr_calls_this_method(&es.expression, target_methods),
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| expr_calls_this_method(e, target_methods)),
        Statement::BlockStatement(b) => stmts_call_this_method(&b.body, target_methods),
        Statement::IfStatement(ifs) => expr_calls_this_method(&ifs.test, target_methods)
            .or_else(|| stmt_calls_this_method(&ifs.consequent, target_methods))
            .or_else(|| ifs.alternate.as_ref().and_then(|a| stmt_calls_this_method(a, target_methods))),
        Statement::TryStatement(t) => stmts_call_this_method(&t.block.body, target_methods),
        _ => None,
    }
}

fn expr_calls_this_method(expr: &Expression<'_>, target_methods: &BTreeSet<String>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => expr_calls_this_method(&aw.argument, target_methods),
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                && target_methods.contains(m.property.name.as_str())
            {
                return Some(m.property.name.as_str().to_string());
            }
            call.arguments.iter().filter_map(Argument::as_expression).find_map(|e| expr_calls_this_method(e, target_methods))
        }
        Expression::LogicalExpression(l) => {
            expr_calls_this_method(&l.left, target_methods).or_else(|| expr_calls_this_method(&l.right, target_methods))
        }
        _ => None,
    }
}

fn stmts_await_ident(stmts: &[Statement<'_>], name: &str) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if expr_awaits_ident(&es.expression, name) {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_await_ident(&b.body, name) {
                    return true;
                }
            }
            Statement::IfStatement(ifs) => {
                if stmt_awaits_ident(&ifs.consequent, name) || ifs.alternate.as_ref().is_some_and(|a| stmt_awaits_ident(a, name)) {
                    return true;
                }
            }
            Statement::TryStatement(t) if stmts_await_ident(&t.block.body, name) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmt_awaits_ident(stmt: &Statement<'_>, name: &str) -> bool {
    match stmt {
        Statement::BlockStatement(b) => stmts_await_ident(&b.body, name),
        other => stmts_await_ident(std::slice::from_ref(other), name),
    }
}

fn expr_awaits_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::AwaitExpression(aw) if expr_ident_name(&aw.argument).as_deref() == Some(name))
}

fn stmts_have_await(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_has_direct_await)
}

fn stmt_has_direct_await(stmt: &Statement<'_>) -> bool {
    first_await_span_in_stmt(stmt).is_some()
}

fn stmt_has_promise_all_await(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::VariableDeclaration(v) => v.declarations.iter().filter_map(|d| d.init.as_ref()).any(expr_is_promise_all_await),
        Statement::ExpressionStatement(es) => expr_is_promise_all_await(&es.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_is_promise_all_await),
        _ => false,
    }
}

fn expr_is_promise_all_await(expr: &Expression<'_>) -> bool {
    let Expression::AwaitExpression(aw) = unwrap_expr(expr) else { return false };
    let Expression::CallExpression(call) = unwrap_expr(&aw.argument) else { return false };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) else { return false };
    matches!(unwrap_expr(&m.object), Expression::Identifier(id) if id.name.as_str() == "Promise")
        && matches!(m.property.name.as_str(), "all" | "allSettled")
}

fn stmt_has_awaited_dot_catch(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::VariableDeclaration(v) => v.declarations.iter().filter_map(|d| d.init.as_ref()).any(expr_has_awaited_dot_catch),
        Statement::ExpressionStatement(es) => expr_has_awaited_dot_catch(&es.expression),
        _ => false,
    }
}

fn expr_has_awaited_dot_catch(expr: &Expression<'_>) -> bool {
    let Expression::AwaitExpression(aw) = unwrap_expr(expr) else { return false };
    let Expression::CallExpression(call) = unwrap_expr(&aw.argument) else { return false };
    matches!(unwrap_expr(&call.callee), Expression::StaticMemberExpression(m) if m.property.name.as_str() == "catch")
}

fn stmts_always_throw(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|s| matches!(s, Statement::ThrowStatement(_)))
}

fn stmt_calls_method_or_fn(stmt: &Statement<'_>, name: &str, module_level: bool) -> bool {
    match stmt {
        Statement::VariableDeclaration(v) => {
            v.declarations.iter().filter_map(|d| d.init.as_ref()).any(|e| expr_calls_name(e, name, module_level))
        }
        Statement::ExpressionStatement(es) => expr_calls_name(&es.expression, name, module_level),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_calls_name(e, name, module_level)),
        _ => false,
    }
}

fn expr_calls_name(expr: &Expression<'_>, name: &str, module_level: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => expr_calls_name(&aw.argument, name, module_level),
        Expression::CallExpression(call) => {
            let direct = match unwrap_expr(&call.callee) {
                Expression::StaticMemberExpression(m) => {
                    matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) && m.property.name.as_str() == name
                }
                Expression::Identifier(id) if module_level => id.name.as_str() == name,
                _ => false,
            };
            direct
                || expr_calls_name(&call.callee, name, module_level)
                || call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_calls_name(e, name, module_level))
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.iter().any(|s| stmt_calls_method_or_fn(s, name, module_level)),
            other => other.as_expression().is_some_and(|e| expr_calls_name(e, name, module_level)),
        },
        Expression::FunctionExpression(f) => {
            f.body.as_deref().is_some_and(|b| b.statements.iter().any(|s| stmt_calls_method_or_fn(s, name, module_level)))
        }
        _ => false,
    }
}

fn first_await_span_in_stmt(stmt: &Statement<'_>) -> Option<Span> {
    match stmt {
        Statement::VariableDeclaration(v) => v.declarations.iter().filter_map(|d| d.init.as_ref()).find_map(first_await_span_in_expr),
        Statement::ExpressionStatement(es) => first_await_span_in_expr(&es.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(first_await_span_in_expr),
        _ => None,
    }
}

fn first_await_span_in_expr(expr: &Expression<'_>) -> Option<Span> {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => Some(aw.span),
        Expression::AssignmentExpression(a) => first_await_span_in_expr(&a.right),
        Expression::LogicalExpression(l) => first_await_span_in_expr(&l.left).or_else(|| first_await_span_in_expr(&l.right)),
        Expression::ConditionalExpression(c) => first_await_span_in_expr(&c.test)
            .or_else(|| first_await_span_in_expr(&c.consequent))
            .or_else(|| first_await_span_in_expr(&c.alternate)),
        Expression::CallExpression(call) => first_await_span_in_expr(&call.callee)
            .or_else(|| call.arguments.iter().filter_map(Argument::as_expression).find_map(first_await_span_in_expr)),
        _ => None,
    }
}

fn collect_member_calls_in_stmt(stmt: &Statement<'_>, path: &str, text: &str, lines: &LineIndex, out: &mut Vec<PostAwaitCall>) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    collect_member_calls_in_expr(init, path, text, lines, out);
                }
            }
        }
        Statement::ExpressionStatement(es) => collect_member_calls_in_expr(&es.expression, path, text, lines, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_member_calls_in_expr(arg, path, text, lines, out);
            }
        }
        Statement::IfStatement(ifs) => collect_member_calls_in_expr(&ifs.test, path, text, lines, out),
        _ => {}
    }
}

fn collect_member_calls_in_expr(expr: &Expression<'_>, path: &str, text: &str, lines: &LineIndex, out: &mut Vec<PostAwaitCall>) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => collect_member_calls_in_expr(&aw.argument, path, text, lines, out),
        Expression::CallExpression(call) => {
            match unwrap_expr(&call.callee) {
                Expression::StaticMemberExpression(m) => {
                    let mname = m.property.name.as_str().to_string();
                    out.push(PostAwaitCall {
                        method_name: mname.clone(),
                        site: make_site(path, text, lines, call.span, &format!("post-await fallback lookup `{mname}`")),
                    });
                }
                Expression::Identifier(id) => {
                    let mname = id.name.as_str().to_string();
                    out.push(PostAwaitCall {
                        method_name: mname.clone(),
                        site: make_site(path, text, lines, call.span, &format!("post-await fallback lookup `{mname}`")),
                    });
                }
                _ => {}
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    collect_member_calls_in_expr(ae, path, text, lines, out);
                }
            }
        }
        Expression::LogicalExpression(l) => {
            collect_member_calls_in_expr(&l.left, path, text, lines, out);
            collect_member_calls_in_expr(&l.right, path, text, lines, out);
        }
        _ => {}
    }
}

fn collect_called_names_in_stmt(stmt: &Statement<'_>, out: &mut Vec<String>) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    collect_called_names_in_expr(init, out);
                }
            }
        }
        Statement::ExpressionStatement(es) => collect_called_names_in_expr(&es.expression, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_called_names_in_expr(arg, out);
            }
        }
        _ => {}
    }
}

fn collect_called_names_in_expr(expr: &Expression<'_>, out: &mut Vec<String>) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(aw) => collect_called_names_in_expr(&aw.argument, out),
        Expression::CallExpression(call) => {
            match unwrap_expr(&call.callee) {
                Expression::StaticMemberExpression(m) => out.push(m.property.name.as_str().to_string()),
                Expression::Identifier(id) => out.push(id.name.as_str().to_string()),
                _ => {}
            }
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    collect_called_names_in_expr(ae, out);
                }
            }
        }
        _ => {}
    }
}

fn extract_class_from_stmt<'a>(stmt: &'a Statement<'a>) -> Option<&'a Class<'a>> {
    match stmt {
        Statement::ClassDeclaration(c) => Some(c),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::ClassDeclaration(c) => Some(c),
            _ => None,
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(c) => Some(c),
            _ => None,
        },
        _ => None,
    }
}

fn collect_top_level_fns<'a>(stmt: &'a Statement<'a>, out: &mut Vec<MethodView<'a>>) {
    match stmt {
        Statement::FunctionDeclaration(f) => push_fn(f, out),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => push_fn(f, out),
            Declaration::VariableDeclaration(v) => push_var_fns(v, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => {
            if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &e.declaration {
                push_fn(f, out);
            }
        }
        Statement::VariableDeclaration(v) => push_var_fns(v, out),
        _ => {}
    }
}

fn push_fn<'a>(f: &'a Function<'a>, out: &mut Vec<MethodView<'a>>) {
    let Some(body) = f.body.as_deref() else { return };
    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
    out.push(MethodView {
        name,
        is_async: f.r#async,
        params: extract_param_names(&f.params),
        stmts: body.statements.as_slice(),
        span: f.span,
    });
}

fn push_var_fns<'a>(v: &'a VariableDeclaration<'a>, out: &mut Vec<MethodView<'a>>) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                    out.push(MethodView {
                        name: id.name.as_str().to_string(),
                        is_async: a.r#async,
                        params: extract_param_names(&a.params),
                        stmts: body.statements.as_slice(),
                        span: d.span,
                    });
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = f.body.as_deref() {
                    out.push(MethodView {
                        name: id.name.as_str().to_string(),
                        is_async: f.r#async,
                        params: extract_param_names(&f.params),
                        stmts: body.statements.as_slice(),
                        span: d.span,
                    });
                }
            }
            _ => {}
        }
    }
}

fn normalize_expr_chain(expr: &Expression<'_>, aliases: &BTreeMap<String, String>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::ThisExpression(_) => Some("this".to_string()),
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            Some(aliases.get(name).cloned().unwrap_or_else(|| name.to_string()))
        }
        Expression::StaticMemberExpression(m) => {
            let base = normalize_expr_chain(&m.object, aliases)?;
            Some(format!("{base}.{}", m.property.name.as_str()))
        }
        _ => None,
    }
}

fn expr_is_target_field(expr: &Expression<'_>, field: &str, module_level: bool) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            m.property.name.as_str() == field
        }
        Expression::Identifier(id) if module_level => id.name.as_str() == field,
        _ => false,
    }
}

fn expr_mentions_target_field(expr: &Expression<'_>, field: &str, module_level: bool) -> bool {
    if expr_is_target_field(expr, field, module_level) {
        return true;
    }
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            expr_mentions_target_field(&b.left, field, module_level) || expr_mentions_target_field(&b.right, field, module_level)
        }
        Expression::LogicalExpression(l) => {
            expr_mentions_target_field(&l.left, field, module_level) || expr_mentions_target_field(&l.right, field, module_level)
        }
        Expression::UnaryExpression(u) => expr_mentions_target_field(&u.argument, field, module_level),
        Expression::CallExpression(call) => {
            call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_mentions_target_field(e, field, module_level))
        }
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == name,
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
        Expression::CallExpression(call) => {
            expr_mentions_ident(&call.callee, name)
                || call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_mentions_ident(e, name))
        }
        _ => false,
    }
}

fn expr_ident_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }
}

fn extract_param_names(params: &oxc_ast::ast::FormalParameters<'_>) -> Vec<String> {
    params
        .items
        .iter()
        .filter_map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
            BindingPattern::AssignmentPattern(ap) => match &ap.left {
                BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::ChainExpression(c) => match &c.expression {
                oxc_ast::ast::ChainElement::CallExpression(_) | oxc_ast::ast::ChainElement::StaticMemberExpression(_) => return expr,
                _ => return expr,
            },
            _ => return expr,
        }
    }
}

fn is_num_lit(expr: &Expression<'_>, val: f64) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if (n.value - val).abs() < f64::EPSILON)
}

fn is_nullish_lit(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn make_site(path: &str, text: &str, lines: &LineIndex, span: Span, label: &str) -> PublicationSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let excerpt = trim_excerpt(raw, 260);
    PublicationSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.to_string(), excerpt }
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let trimmed = raw.trim();
    if trimmed.chars().count() <= max_chars {
        return trimmed.to_string();
    }
    let mut out: String = trimmed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}
