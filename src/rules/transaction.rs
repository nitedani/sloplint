//! SQL Transaction Membership Prover (`transaction-id-lost`).
//!
//! Proves when a transaction-scoped session/adapter binds a transaction token from
//! `beginTransaction`/`transaction` (and passes it to `commit`/`rollback`), yet its
//! query-preparation or execution method forwards a caller parameter directly into a
//! prepared query or driver command without falling back to `this.<txField>`, while
//! a caller omits that argument or passes `undefined` so writes silently auto-commit
//! outside the active transaction.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{
    CallArgState, ExportSource, FileId, FileKind, PreparedQueryFact, PreparedTxSlot, Program, QuerySinkKind, ReceiverHint, SessionCallFact,
    TxClassFact, TxForwardExpr, TxRewriteSite, Uses,
};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "transaction-id-lost",
    summary: "A transaction-scoped session method forwards a caller parameter into the driver command without falling back to `this.<txField>`, so callers omitting it silently auto-commit outside the transaction",
    help: "fall back to the session's bound transaction token (`param ?? this.<txField>`) when preparing or executing queries",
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

/// How the active transaction token is lost at the proven call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LossKind {
    /// Caller omitted the argument (`param_index` beyond argument list).
    OmittedArg { param_index: usize, param_name: String },
    /// Caller explicitly passed `undefined` (or `void 0`).
    ExplicitUndefined { param_index: usize, param_name: String },
    /// Session method itself passed literal `undefined` instead of `this.<txField>`.
    SinkLiteralUndefined,
    /// Caller passed a non-ID string literal into a statement-name parameter that overwrites `this.<txField>`.
    RoleCollisionLiteral { param_name: String, literal: String },
}

/// A proven SQL transaction-ID loss shared by the lint rule and the `RepairTransactionId` planner solver.
#[derive(Clone, Debug)]
pub struct TransactionIdLoss {
    pub session_file: FileId,
    pub session_class: String,
    pub session_method: String,
    pub tx_field: String,
    pub sink_span: Span,
    pub anchor: String,
    pub driver_sink: String,
    pub driver_file: FileId,
    pub driver_span: Span,
    pub begin_method: String,
    pub begin_span: Span,
    pub caller_file: FileId,
    pub caller_span: Span,
    pub loss_kind: LossKind,
    /// Rewrite metadata when a fallback (`param ?? this.<txField>` or `this.<txField>`) repairs the loss.
    pub rewrite: Option<TxRewriteSite>,
}

struct TransactionalSession<'a> {
    file: FileId,
    class: &'a TxClassFact,
    tx_field: String,
    begin_method: String,
    begin_span: Span,
    ancestors: BTreeSet<String>,
}

struct MatchedCaller {
    file: FileId,
    span: Span,
    kind: CallerWitnessKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CallerWitnessKind {
    Omitted,
    ExplicitUndefined,
    RoleCollisionLiteral { wrapper_param: String, literal: String },
    AnyCall,
}

/// Prove all SQL transaction-ID loss sites across `program`.
pub fn detect(program: &Program) -> Vec<TransactionIdLoss> {
    let sessions = collect_transactional_sessions(program);
    if sessions.is_empty() {
        return Vec::new();
    }

    let mut best_by_site: BTreeMap<(FileId, u32, u32, String), TransactionIdLoss> = BTreeMap::new();

    for sess in &sessions {
        for qm in &sess.class.query_methods {
            if is_lifecycle_method(&qm.method_name) {
                continue;
            }
            for sink in &qm.sinks {
                let Some((driver_sink, driver_file, driver_span)) =
                    resolve_tx_driver_sink(program, sess.file, &sink.kind, &sink.forwarding, sink.span, &sess.tx_field)
                else {
                    continue;
                };

                match &sink.forwarding {
                    TxForwardExpr::ThisField(_) => {}
                    TxForwardExpr::BareParam { param_index, param_name, rewrite } => {
                        let callers = find_session_callers(program, sess, &qm.method_name, qm.total_params, Some(*param_index));
                        let Some(culprit) = pick_omission_or_undef_caller(program, &callers) else {
                            continue;
                        };
                        let loss_kind = match culprit.kind {
                            CallerWitnessKind::Omitted => {
                                LossKind::OmittedArg { param_index: *param_index, param_name: param_name.clone() }
                            }
                            CallerWitnessKind::ExplicitUndefined => {
                                LossKind::ExplicitUndefined { param_index: *param_index, param_name: param_name.clone() }
                            }
                            _ => continue,
                        };
                        let key = (sess.file, sink.span.start, sink.span.end, sess.tx_field.clone());
                        best_by_site.entry(key).or_insert_with(|| TransactionIdLoss {
                            session_file: sess.file,
                            session_class: sess.class.name.clone(),
                            session_method: qm.method_name.clone(),
                            tx_field: sess.tx_field.clone(),
                            sink_span: sink.span,
                            anchor: qm.anchor.clone(),
                            driver_sink,
                            driver_file,
                            driver_span,
                            begin_method: sess.begin_method.clone(),
                            begin_span: sess.begin_span,
                            caller_file: culprit.file,
                            caller_span: culprit.span,
                            loss_kind,
                            rewrite: Some(rewrite.clone()),
                        });
                    }
                    TxForwardExpr::LiteralUndefined { rewrite } => {
                        let callers = find_session_callers(program, sess, &qm.method_name, qm.total_params, None);
                        let Some(culprit) = pick_any_caller(program, &callers) else {
                            continue;
                        };
                        let key = (sess.file, sink.span.start, sink.span.end, sess.tx_field.clone());
                        best_by_site.entry(key).or_insert_with(|| TransactionIdLoss {
                            session_file: sess.file,
                            session_class: sess.class.name.clone(),
                            session_method: qm.method_name.clone(),
                            tx_field: sess.tx_field.clone(),
                            sink_span: sink.span,
                            anchor: qm.anchor.clone(),
                            driver_sink,
                            driver_file,
                            driver_span,
                            begin_method: sess.begin_method.clone(),
                            begin_span: sess.begin_span,
                            caller_file: culprit.file,
                            caller_span: culprit.span,
                            loss_kind: LossKind::SinkLiteralUndefined,
                            rewrite: Some(rewrite.clone()),
                        });
                    }
                    TxForwardExpr::ParamWithFallback { param_index, param_name, fallback_field } => {
                        if fallback_field != &sess.tx_field {
                            continue;
                        }
                        // Fallback handles omission/`undefined` cleanly (`0` FPs on Drizzle `6aea59b3`).
                        // Check only for provable non-ID string literals passed into a statement-name role parameter.
                        let callers = find_session_callers(program, sess, &qm.method_name, qm.total_params, Some(*param_index));
                        let Some((culprit, lit, role_param)) = pick_role_collision_caller(program, &callers, param_name) else {
                            continue;
                        };
                        let key = (sess.file, sink.span.start, sink.span.end, sess.tx_field.clone());
                        best_by_site.entry(key).or_insert_with(|| TransactionIdLoss {
                            session_file: sess.file,
                            session_class: sess.class.name.clone(),
                            session_method: qm.method_name.clone(),
                            tx_field: sess.tx_field.clone(),
                            sink_span: sink.span,
                            anchor: qm.anchor.clone(),
                            driver_sink,
                            driver_file,
                            driver_span,
                            begin_method: sess.begin_method.clone(),
                            begin_span: sess.begin_span,
                            caller_file: culprit.file,
                            caller_span: culprit.span,
                            loss_kind: LossKind::RoleCollisionLiteral { param_name: role_param, literal: lit },
                            rewrite: None,
                        });
                    }
                }
            }
        }
    }

    best_by_site.into_values().collect()
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for loss in detect(program) {
        let session_path = &program.files[loss.session_file].path;
        let caller_path = &program.files[loss.caller_file].path;
        let caller_line = loss.caller_span.line;
        let tx_expr = format!("this.{}", loss.tx_field);

        let (message, subject_suffix, caller_note) = match &loss.loss_kind {
            LossKind::OmittedArg { param_index, param_name } => (
                format!(
                    "`{}.{}` forwards `{param_name}` to `{}` without falling back to `{tx_expr}`, so caller `{}:{caller_line}` omitting argument {} drops the active transaction ID",
                    loss.session_class,
                    loss.session_method,
                    loss.driver_sink,
                    caller_path.as_str(),
                    param_index + 1,
                ),
                param_name.clone(),
                format!("caller omits argument {} of `{}`", param_index + 1, loss.session_method),
            ),
            LossKind::ExplicitUndefined { param_index, param_name } => (
                format!(
                    "`{}.{}` forwards `{param_name}` to `{}` without falling back to `{tx_expr}`, so caller `{}:{caller_line}` passing `undefined` drops the active transaction ID",
                    loss.session_class,
                    loss.session_method,
                    loss.driver_sink,
                    caller_path.as_str(),
                ),
                param_name.clone(),
                format!("caller passes `undefined` as argument {} of `{}`", param_index + 1, loss.session_method),
            ),
            LossKind::SinkLiteralUndefined => (
                format!(
                    "`{}.{}` passes `undefined` to `{}` instead of `{tx_expr}`, so queries from `{}:{caller_line}` drop the active transaction ID",
                    loss.session_class,
                    loss.session_method,
                    loss.driver_sink,
                    caller_path.as_str(),
                ),
                "undefined".to_string(),
                format!("caller invokes `{}` here", loss.session_method),
            ),
            LossKind::RoleCollisionLiteral { param_name, literal } => (
                format!(
                    "`{}.{}` forwards statement-name parameter `{param_name}` to `{}` as `{}`, so literal `{literal:?}` from `{}:{caller_line}` overrides `{tx_expr}`",
                    loss.session_class,
                    loss.session_method,
                    loss.driver_sink,
                    loss.tx_field,
                    caller_path.as_str(),
                ),
                format!("{param_name}::literal"),
                format!("caller passes statement-name literal `{literal:?}` here"),
            ),
        };

        let subject = format!("{}::{}::{}", loss.anchor, loss.tx_field, subject_suffix);
        let mut finding = Finding::new(&RULE, session_path, loss.sink_span, &loss.anchor, &subject, message);
        finding.witness.push(Witness { path: caller_path.clone(), span: loss.caller_span, note: caller_note });
        if loss.driver_file != loss.session_file || loss.driver_span != loss.sink_span {
            finding.witness.push(Witness {
                path: program.files[loss.driver_file].path.clone(),
                span: loss.driver_span,
                note: format!("driver command `{}` consumes this slot as transaction ID", loss.driver_sink),
            });
        }
        finding.witness.push(Witness {
            path: session_path.clone(),
            span: loss.begin_span,
            note: format!("`{}` binds `{tx_expr}` for transaction-scoped sessions", loss.begin_method),
        });
        out.push(finding);
    }
}

fn collect_transactional_sessions(program: &Program) -> Vec<TransactionalSession<'_>> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<(FileId, String, String)> = BTreeSet::new();

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source {
            continue;
        }
        for cls in &file.transaction.classes {
            if cls.begin_spawns.is_empty() {
                continue;
            }
            for spawn in &cls.begin_spawns {
                let tx_field = if let Some(arg_idx) = spawn.target_ctor_arg {
                    let Some(cf) = cls.ctor_fields.iter().find(|f| f.ctor_param_index == arg_idx) else {
                        continue;
                    };
                    cf.field_name.clone()
                } else if let Some(f) = &spawn.target_field {
                    f.clone()
                } else {
                    continue;
                };

                let has_terminal = spawn.has_commit_or_rollback || cls.terminal_fields.iter().any(|f| f == &tx_field);
                if !has_terminal {
                    continue;
                }
                if !seen.insert((file_id, cls.name.clone(), tx_field.clone())) {
                    continue;
                }

                let ancestors = collect_ancestors(program, cls);
                out.push(TransactionalSession {
                    file: file_id,
                    class: cls,
                    tx_field,
                    begin_method: spawn.method_name.clone(),
                    begin_span: spawn.span,
                    ancestors,
                });
            }
        }
    }
    out
}

fn collect_ancestors(program: &Program, cls: &TxClassFact) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    set.insert(cls.name.clone());
    for iface in &cls.implements {
        set.insert(iface.clone());
    }
    let mut cur = cls.superclass.clone();
    for _ in 0..8 {
        let Some(parent_name) = cur.take() else { break };
        if !set.insert(parent_name.clone()) {
            break;
        }
        if let Some(parent_cls) = find_class_by_name(program, &parent_name) {
            for iface in &parent_cls.implements {
                set.insert(iface.clone());
            }
            cur = parent_cls.superclass.clone();
        }
    }
    set
}

fn find_class_by_name<'a>(program: &'a Program, name: &str) -> Option<&'a TxClassFact> {
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        if let Some(cls) = file.transaction.classes.iter().find(|c| c.name == name) {
            return Some(cls);
        }
    }
    None
}

fn is_subclass_of(program: &Program, candidate: &str, target: &str) -> bool {
    let mut cur = Some(candidate.to_string());
    let mut seen = BTreeSet::new();
    for _ in 0..8 {
        let Some(name) = cur.take() else { break };
        if name == target {
            return true;
        }
        if !seen.insert(name.clone()) {
            break;
        }
        if let Some(cls) = find_class_by_name(program, &name) {
            if cls.implements.iter().any(|i| i == target) {
                return true;
            }
            cur = cls.superclass.clone();
        }
    }
    false
}

fn resolve_tx_driver_sink(
    program: &Program,
    session_file: FileId,
    kind: &QuerySinkKind,
    forwarding: &TxForwardExpr,
    sink_span: Span,
    session_tx_field: &str,
) -> Option<(String, FileId, Span)> {
    match kind {
        QuerySinkKind::PreparedCtor { class_name, import, arg_index } => {
            let (prep_file, prep) = resolve_prepared_class(program, session_file, class_name, import.as_ref())?;
            let slot = prep.tx_slots.iter().find(|s| s.ctor_param_index == *arg_index && slot_is_tx_id(s, session_tx_field))?;
            Some((slot.driver_sink.clone(), prep_file, slot.span))
        }
        QuerySinkKind::DirectDriver { driver_sink, command_prop } => {
            let matched = match command_prop {
                Some(prop) => names_match_tx(prop, session_tx_field),
                None => match forwarding {
                    TxForwardExpr::BareParam { param_name, .. } | TxForwardExpr::ParamWithFallback { param_name, .. } => {
                        names_match_tx(param_name, session_tx_field)
                    }
                    TxForwardExpr::ThisField(field) => names_match_tx(field, session_tx_field),
                    TxForwardExpr::LiteralUndefined { .. } => false,
                },
            };
            matched.then(|| (driver_sink.clone(), session_file, sink_span))
        }
    }
}

fn slot_is_tx_id(slot: &PreparedTxSlot, session_tx_field: &str) -> bool {
    match &slot.command_prop {
        Some(prop) => names_match_tx(prop, session_tx_field),
        None => names_match_tx(&slot.ctor_param_name, session_tx_field),
    }
}

fn resolve_prepared_class<'a>(
    program: &'a Program,
    from_file: FileId,
    class_name: &str,
    import: Option<&(usize, String)>,
) -> Option<(FileId, &'a PreparedQueryFact)> {
    if let Some((imp_idx, exported)) = import {
        let (target_file, real_name) = resolve_export(program, from_file, *imp_idx, exported)?;
        let prep = program.files[target_file].transaction.prepared_classes.iter().find(|p| p.class_name == real_name)?;
        return Some((target_file, prep));
    }
    let prep = program.files[from_file].transaction.prepared_classes.iter().find(|p| p.class_name == class_name)?;
    Some((from_file, prep))
}

fn resolve_export(program: &Program, from_file: FileId, import_idx: usize, export_name: &str) -> Option<(FileId, String)> {
    let mut cur_file = program.imports.target(from_file, import_idx)?;
    let mut cur_name = export_name.to_string();
    let mut visited = BTreeSet::new();

    for _ in 0..8 {
        if !visited.insert((cur_file, cur_name.clone())) {
            return None;
        }
        let facts = &program.files[cur_file];
        if let Some(exp) = facts.exports.iter().find(|e| !e.type_only && e.name == cur_name) {
            match &exp.source {
                ExportSource::Local { .. } => return Some((cur_file, cur_name)),
                ExportSource::Reexport { import, name } => {
                    cur_file = program.imports.target(cur_file, *import)?;
                    cur_name = name.clone();
                    continue;
                }
                ExportSource::Namespace { .. } => return None,
            }
        }
        let mut next = None;
        for &star_import in &facts.stars {
            let Some(target) = program.imports.target(cur_file, star_import) else { continue };
            if program.files[target].exports.iter().any(|e| !e.type_only && e.name == cur_name) || !program.files[target].stars.is_empty() {
                next = Some(target);
                break;
            }
        }
        cur_file = next?;
    }
    None
}

fn find_session_callers(
    program: &Program,
    sess: &TransactionalSession<'_>,
    method_name: &str,
    total_params: usize,
    param_index: Option<usize>,
) -> Vec<MatchedCaller> {
    let mut out = Vec::new();
    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source {
            continue;
        }
        for call in &file.transaction.method_calls {
            if !call_matches_session(program, sess, file_id, call, method_name, total_params) {
                continue;
            }
            let Some(pidx) = param_index else {
                out.push(MatchedCaller { file: file_id, span: call.span, kind: CallerWitnessKind::AnyCall });
                continue;
            };
            match call.args.get(pidx) {
                None => out.push(MatchedCaller { file: file_id, span: call.span, kind: CallerWitnessKind::Omitted }),
                Some(CallArgState::ExplicitUndefined) => {
                    out.push(MatchedCaller { file: file_id, span: call.span, kind: CallerWitnessKind::ExplicitUndefined });
                }
                Some(CallArgState::StringLiteral(lit)) if !lit.is_empty() => {
                    out.push(MatchedCaller {
                        file: file_id,
                        span: call.span,
                        kind: CallerWitnessKind::RoleCollisionLiteral { wrapper_param: String::new(), literal: lit.clone() },
                    });
                }
                Some(CallArgState::ForwardedParam { param_index: wrap_idx, param_name: wrap_name }) => {
                    if let Some(wrap_method) = &call.enclosing_method {
                        let mut visited = BTreeSet::new();
                        trace_wrapper_callers(
                            program,
                            file_id,
                            call.enclosing_class.as_deref(),
                            wrap_method,
                            *wrap_idx,
                            wrap_name,
                            0,
                            &mut visited,
                            &mut out,
                        );
                    }
                }
                Some(CallArgState::StringLiteral(_) | CallArgState::ThisField(_) | CallArgState::Other) => {}
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn trace_wrapper_callers(
    program: &Program,
    wrap_file: FileId,
    wrap_class: Option<&str>,
    wrap_method: &str,
    wrap_param_index: usize,
    wrap_param_name: &str,
    depth: usize,
    visited: &mut BTreeSet<(FileId, Option<String>, String, usize)>,
    out: &mut Vec<MatchedCaller>,
) {
    if depth >= 4 || !visited.insert((wrap_file, wrap_class.map(str::to_string), wrap_method.to_string(), wrap_param_index)) {
        return;
    }
    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source {
            continue;
        }
        for call in &file.transaction.method_calls {
            if call.has_spread || call.method_name != wrap_method {
                continue;
            }
            let receiver_ok = match (&call.receiver, wrap_class) {
                (ReceiverHint::This { enclosing_class }, Some(wc)) => {
                    enclosing_class.as_deref().is_some_and(|ec| ec == wc || is_subclass_of(program, ec, wc))
                }
                (ReceiverHint::Typed(ty) | ReceiverHint::NewInstance(ty), Some(wc)) => ty == wc || is_subclass_of(program, ty, wc),
                (ReceiverHint::Untyped { .. }, Some(_)) => file_id == wrap_file,
                _ => false,
            };
            if !receiver_ok {
                continue;
            }
            match call.args.get(wrap_param_index) {
                None => out.push(MatchedCaller { file: file_id, span: call.span, kind: CallerWitnessKind::Omitted }),
                Some(CallArgState::ExplicitUndefined) => {
                    out.push(MatchedCaller { file: file_id, span: call.span, kind: CallerWitnessKind::ExplicitUndefined });
                }
                Some(CallArgState::StringLiteral(lit)) if !lit.is_empty() => {
                    out.push(MatchedCaller {
                        file: file_id,
                        span: call.span,
                        kind: CallerWitnessKind::RoleCollisionLiteral { wrapper_param: wrap_param_name.to_string(), literal: lit.clone() },
                    });
                }
                Some(CallArgState::ForwardedParam { param_index: next_idx, param_name: next_name }) => {
                    if let Some(next_method) = &call.enclosing_method {
                        trace_wrapper_callers(
                            program,
                            file_id,
                            call.enclosing_class.as_deref(),
                            next_method,
                            *next_idx,
                            next_name,
                            depth + 1,
                            visited,
                            out,
                        );
                    }
                }
                Some(CallArgState::StringLiteral(_) | CallArgState::ThisField(_) | CallArgState::Other) => {}
            }
        }
    }
}

fn call_matches_session(
    program: &Program,
    sess: &TransactionalSession<'_>,
    call_file: FileId,
    call: &SessionCallFact,
    method_name: &str,
    total_params: usize,
) -> bool {
    if call.has_spread || call.method_name != method_name || call.args.len() > total_params {
        return false;
    }
    match &call.receiver {
        ReceiverHint::This { enclosing_class } => enclosing_class
            .as_deref()
            .is_some_and(|ec| ec == sess.class.name || sess.ancestors.contains(ec) || is_subclass_of(program, ec, &sess.class.name)),
        ReceiverHint::Typed(ty) | ReceiverHint::NewInstance(ty) => {
            ty == &sess.class.name || sess.ancestors.contains(ty) || is_subclass_of(program, ty, &sess.class.name)
        }
        ReceiverHint::Untyped { name } => {
            if call_file == sess.file {
                return true;
            }
            if !same_package_or_dir(program, sess.file, call_file) {
                return false;
            }
            // Reject if caller file defines an unrelated class that owns a method with the same name.
            let local_unrelated = program.files[call_file].transaction.classes.iter().any(|c| {
                c.name != sess.class.name
                    && !sess.ancestors.contains(&c.name)
                    && c.query_methods.iter().any(|m| m.method_name == method_name)
            });
            if local_unrelated {
                return false;
            }
            file_links_to_session(program, call_file, sess.file, &sess.ancestors)
                || is_specific_prepare_method(method_name)
                || is_session_var_name(name)
        }
    }
}

fn file_links_to_session(program: &Program, call_file: FileId, sess_file: FileId, ancestors: &BTreeSet<String>) -> bool {
    let call_facts = &program.files[call_file];
    for idx in 0..call_facts.imports.len() {
        if program.imports.target(call_file, idx) == Some(sess_file) {
            return true;
        }
    }
    // Check shared base-session import (e.g. both `session.ts` and `insert.ts` import `PgSession`).
    let sess_facts = &program.files[sess_file];
    let sess_targets: BTreeSet<FileId> = (0..sess_facts.imports.len()).filter_map(|i| program.imports.target(sess_file, i)).collect();
    for (idx, imp) in call_facts.imports.iter().enumerate() {
        if let Some(t) = program.imports.target(call_file, idx)
            && sess_targets.contains(&t)
        {
            return true;
        }
        if let Uses::Names(names) = &imp.uses
            && names.iter().any(|n| ancestors.contains(&n.name))
        {
            return true;
        }
    }
    false
}

fn pick_omission_or_undef_caller<'a>(program: &Program, callers: &'a [MatchedCaller]) -> Option<&'a MatchedCaller> {
    callers.iter().filter(|c| matches!(c.kind, CallerWitnessKind::Omitted | CallerWitnessKind::ExplicitUndefined)).min_by_key(|c| {
        let rank = if c.kind == CallerWitnessKind::Omitted { 0u8 } else { 1u8 };
        (rank, program.files[c.file].path.as_str(), c.span.start)
    })
}

fn pick_any_caller<'a>(program: &Program, callers: &'a [MatchedCaller]) -> Option<&'a MatchedCaller> {
    callers.iter().min_by_key(|c| (program.files[c.file].path.as_str(), c.span.start))
}

fn pick_role_collision_caller<'a>(
    program: &Program,
    callers: &'a [MatchedCaller],
    session_param_name: &str,
) -> Option<(&'a MatchedCaller, String, String)> {
    let session_is_name = is_statement_name_param(session_param_name);
    let mut best: Option<(&'a MatchedCaller, String, String)> = None;
    for c in callers {
        let CallerWitnessKind::RoleCollisionLiteral { wrapper_param, literal } = &c.kind else {
            continue;
        };
        let role_param = if !wrapper_param.is_empty() && is_statement_name_param(wrapper_param) {
            wrapper_param.clone()
        } else if session_is_name {
            session_param_name.to_string()
        } else {
            continue;
        };
        if best.as_ref().is_none_or(|(prev, _, _)| {
            (program.files[c.file].path.as_str(), c.span.start) < (program.files[prev.file].path.as_str(), prev.span.start)
        }) {
            best = Some((c, literal.clone(), role_param));
        }
    }
    best
}

fn same_package_or_dir(program: &Program, a: FileId, b: FileId) -> bool {
    let pa = &program.files[a].path;
    let pb = &program.files[b].path;
    match (program.workspace.package_of(pa), program.workspace.package_of(pb)) {
        (Some(pkg_a), Some(pkg_b)) => pkg_a.dir == pkg_b.dir,
        (None, None) => {
            let dir_a = pa.as_str().rsplit_once('/').map_or("", |(d, _)| d);
            let dir_b = pb.as_str().rsplit_once('/').map_or("", |(d, _)| d);
            dir_a == dir_b
                || dir_a.is_empty()
                || dir_b.is_empty()
                || dir_a.starts_with(&format!("{dir_b}/"))
                || dir_b.starts_with(&format!("{dir_a}/"))
        }
        _ => false,
    }
}

fn names_match_tx(candidate: &str, session_tx_field: &str) -> bool {
    let strip = |s: &str| s.trim_start_matches('#').to_ascii_lowercase();
    let cand = strip(candidate);
    let field = strip(session_tx_field);
    if cand == field {
        return true;
    }
    matches!(
        cand.as_str(),
        "transactionid"
            | "transaction_id"
            | "txid"
            | "tx_id"
            | "txnid"
            | "txn_id"
            | "txtoken"
            | "tx_token"
            | "transactiontoken"
            | "transaction_token"
            | "txntoken"
            | "txn_token"
            | "txhandle"
            | "transactionhandle"
    )
}

fn is_statement_name_param(name: &str) -> bool {
    matches!(name.to_ascii_lowercase().as_str(), "name" | "stmtname" | "statementname" | "queryname" | "preparedname")
}

fn is_lifecycle_method(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower == "transaction"
        || lower == "begin"
        || lower == "commit"
        || lower == "rollback"
        || lower.contains("begintrans")
        || lower.contains("committrans")
        || lower.contains("rollbacktrans")
}

fn is_specific_prepare_method(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("preparequery") || lower.contains("preparestmt") || lower.contains("preparestatement")
}

fn is_session_var_name(name: &str) -> bool {
    let lower = name.trim_start_matches('#').to_ascii_lowercase();
    matches!(lower.as_str(), "session" | "txsession" | "dbsession" | "adapter" | "conn" | "connection" | "tx" | "db")
}
