//! A new export that one other module alone imports: the code lives in one module and serves
//! another, which is where it belongs. An export built on the module's private declarations, a
//! constant joining the module's table of constants, and one half of an `encode`/`decode` pair
//! belong where they are.

use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "misplaced-export",
    summary: "A new export of an existing module that the module does not use itself and exactly one other module imports",
    help: "move it into the module that uses it",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Delta(run),
    rewitness: None,
};
use crate::model::{DeclKind, ExportSource, FileFacts, FileKind, RefTarget, TopDecl};
use std::collections::BTreeSet;

/// Name prefixes whose two halves of one format live side by side.
const PAIRS: &[(&str, &str)] =
    &[("encode", "decode"), ("serialize", "deserialize"), ("pack", "unpack"), ("read", "write"), ("parse", "format")];

fn run(places: &Correspondence, out: &mut Vec<Finding>) {
    let (head, base) = (places.after(), places.before());
    for (file, facts) in head.files.iter().enumerate() {
        let Some(before) = base.file(&facts.path).map(|f| &base.files[f]) else { continue };
        if facts.kind != FileKind::Source || head.roots.contains(&file) || facts.path.file_name().starts_with("index.") {
            continue;
        }
        for (index, export) in facts.exports.iter().enumerate() {
            let fresh = !before.exports.iter().any(|e| e.name == export.name);
            if !fresh || export.type_only || !matches!(export.source, ExportSource::Local { used_locally: false }) {
                continue;
            }
            if uses_private(facts, index) || is_table(facts) || joins_constants(facts, index) || counterpart(facts, &export.name) {
                continue;
            }
            let Some(referrers) = head.referrers.get(&(file, index)) else { continue };
            let importers: BTreeSet<usize> = referrers.iter().map(|r| r.file).collect();
            let [importer] = importers.into_iter().collect::<Vec<_>>()[..] else { continue };
            if referrers.iter().any(|r| r.interface) || head.files[importer].kind != FileKind::Source {
                continue;
            }
            let other = &head.files[importer].path;
            let message = format!("`{}` is new here, unused here, and only `{other}` imports it", export.name);
            let mut finding = Finding::new(&RULE, &facts.path, export.span, &export.anchor, &export.name, message);
            finding.witness.push(Witness { path: other.clone(), span: referrers[0].span, note: "its one importer".to_string() });
            out.push(finding);
        }
    }
}

/// Export `index` reads, directly or through other declarations of its file, one the file does not export.
fn uses_private(facts: &FileFacts, index: usize) -> bool {
    let Some(start) = facts.decls.iter().position(|d| d.exports.contains(&index)) else { return false };
    let mut seen = BTreeSet::from([start]);
    let mut stack = vec![start];
    while let Some(decl) = stack.pop() {
        for target in facts.decls[decl].refs.iter().filter_map(|r| match r.target {
            RefTarget::Local(target) => Some(target),
            RefTarget::Import { .. } => None,
        }) {
            let private = facts.decls[target].exports.is_empty() && facts.decls[target].kind != DeclKind::Statement;
            if private {
                return true;
            }
            if seen.insert(target) {
                stack.push(target);
            }
        }
    }
    false
}

/// Most of what the module declares and exports are constants, types and enums: a table its importers share.
fn is_table(facts: &FileFacts) -> bool {
    let exported: Vec<&TopDecl> = facts.decls.iter().filter(|d| !d.exports.is_empty()).collect();
    exported.iter().filter(|d| is_constant(d) || matches!(d.kind, DeclKind::Type | DeclKind::Enum)).count() * 2 > exported.len()
}

/// Export `index` is a constant beside two or more constants the module already exports: one more
/// entry of its table, `PRESENCE_LANE` beside `CONTROL_LANE` and `DEMAND_LANE`.
fn joins_constants(facts: &FileFacts, index: usize) -> bool {
    let constants: Vec<&TopDecl> = facts.decls.iter().filter(|d| !d.exports.is_empty() && is_constant(d)).collect();
    constants.iter().any(|d| d.exports.contains(&index)) && constants.len() >= 3
}

/// `const` data, not a function or a class held in a `const`.
fn is_constant(decl: &TopDecl) -> bool {
    decl.kind == DeclKind::Const && decl.function.is_none() && decl.type_decl.is_none()
}

/// The module also exports the other half of `name`'s pair: `decodeRelays` beside `encodeRelays`.
fn counterpart(facts: &FileFacts, name: &str) -> bool {
    let other = |from: &str, to: &str| {
        let rest = name.strip_prefix(from)?;
        rest.chars().next().is_none_or(|c| c.is_uppercase() || c == '_').then(|| format!("{to}{rest}"))
    };
    PAIRS.iter().flat_map(|(a, b)| [other(a, b), other(b, a)]).flatten().any(|pair| facts.exports.iter().any(|e| e.name == pair))
}
