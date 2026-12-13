//! Share plain, structural record types, including anonymous annotations.
//! A matching set of member names alone is insufficient. Verify the complete
//! modifiers and primitive field types at each site before choosing an owner.

use super::rewrites::{bytes, rewrite, source};
use super::{At, decl_at};
use crate::finding::Span;
use crate::model::{FileId, Program};
use crate::plan::Edit;
use crate::plan::patch::imports::{header, relative};
use crate::plan::syntax::{pair, tokens};
use std::collections::{BTreeMap, BTreeSet};

type Fields<'s> = BTreeMap<&'s str, (bool, bool, Vec<&'s str>)>;

#[derive(PartialEq, Eq)]
enum Shape<'s> {
    Record(Fields<'s>),
    LiteralUnion(BTreeSet<&'s str>),
}

struct Site<'s> {
    file: FileId,
    span: Span,
    name: Option<&'s str>,
    body: &'s str,
    shape: Shape<'s>,
}

fn record(p: &Program, file: FileId, span: Span) -> Option<Site<'_>> {
    let src = source(p, file)?;
    let t = tokens(src, bytes(span));
    let (name, open) = match t.first()?.text {
        "{" => (None, 0),
        "interface" => (Some(t.get(1)?.text), 2),
        "type" if t.get(2)?.text == "=" => (Some(t[1].text), 3),
        _ => return None,
    };
    if let Some(name) = name {
        let d = decl_at(p, file, span)?;
        if p.decl(d).names.as_slice() != [name] || p.decls_of(file).any(|s| s != d && p.decl(s).names.iter().any(|n| n == name)) {
            return None;
        }
    }
    if let Some(union) = p.files[file].unions.iter().find(|u| u.span == span) {
        let shape = Shape::LiteralUnion(union.members.iter().map(String::as_str).collect());
        return Some(Site { file, span, name, shape, body: &src[bytes(span)] });
    }
    if t.get(open)?.text != "{" {
        return None;
    }
    let end = pair(&t, open)?;
    if t[end + 1..].iter().any(|v| v.text != ";") {
        return None;
    }
    let body = &src[t[open].start..t[end].end];
    let mut fields = Fields::new();
    let mut i = open + 1;
    while i < end {
        let readonly = t[i].text == "readonly";
        i += usize::from(readonly);
        let key = t.get(i)?.text;
        i += 1;
        let optional = t.get(i)?.text == "?";
        i += usize::from(optional);
        if t.get(i)?.text != ":" {
            return None;
        }
        i += 1;
        let start = i;
        while i < end {
            if matches!(t[i].text, "," | ";")
                || (i > start
                    && src[t[i - 1].end..t[i].start].contains('\n')
                    && (t[i].text == "readonly" || matches!(t[i + 1].text, ":" | "?")))
            {
                break;
            }
            let ty = t[i].text;
            if !matches!(
                ty,
                "boolean"
                    | "string"
                    | "number"
                    | "bigint"
                    | "unknown"
                    | "never"
                    | "true"
                    | "false"
                    | "null"
                    | "undefined"
                    | "|"
                    | "["
                    | "]"
                    | "readonly"
            ) && !ty.starts_with(['\'', '"'])
                && ty.parse::<i64>().is_err()
            {
                return None;
            }
            i += 1;
        }
        let ty = t[start..i].iter().map(|tok| tok.text).collect::<Vec<_>>();
        if ty.is_empty() || fields.insert(key, (readonly, optional, ty)).is_some() {
            return None;
        }
        if matches!(t[i].text, "," | ";") {
            i += 1;
        }
    }
    (!fields.is_empty()).then_some(Site { file, span, name, body, shape: Shape::Record(fields) })
}

impl At<'_, '_> {
    pub(super) fn share_record(&self, home: FileId, sites: &[(FileId, Span, Option<String>)]) -> Option<Vec<Edit>> {
        let p = self.program;
        let sites: Vec<_> = sites.iter().map(|&(file, s, _)| record(p, file, s)).collect::<Option<_>>()?;
        let owner = sites.iter().find(|s| s.file == home)?;
        if sites.iter().any(|s| s.shape != owner.shape) {
            return None;
        }
        let files: BTreeSet<_> = sites.iter().map(|s| s.file).collect();
        let mut used = BTreeSet::new();
        for &f in &files {
            let text = source(p, f)?;
            used.extend(tokens(text, 0..text.len()).into_iter().map(|t| t.text));
        }
        let first = match &owner.shape {
            Shape::Record(fields) => *fields.keys().find(|name| name.chars().all(|c| c.is_alphabetic()))?,
            Shape::LiteralUnion(_) => owner.name?,
        };
        let mut chars = first.chars();
        let mut alias = if let Some(name) = owner.name {
            name.to_string()
        } else {
            format!("Shared{}{}Fields", chars.next()?.to_uppercase(), chars.as_str())
        };
        if used.contains(alias.as_str()) {
            alias = format!("Shared{alias}");
        }
        while used.contains(alias.as_str()) {
            alias.push('_');
        }
        let src = source(p, home)?;
        let mut edits = Vec::new();
        let name = owner.name.unwrap_or(&alias);
        let public = files.len() > 1;
        if owner.name.is_none() {
            let export = if public { "export " } else { "" };
            let at = header(src);
            let nl = if src.contains("\r\n") { "\r\n" } else { "\n" };
            edits.push(rewrite(home, src, at..at, format!("{export}type {name} = {}{nl}{nl}", owner.body)));
        } else if public && p.decl(decl_at(p, home, owner.span)?).exports.is_empty() {
            let at = owner.span.start as usize;
            edits.push(rewrite(home, src, at..at, "export "));
        }
        for &f in files.iter().filter(|&&f| f != home) {
            let src = source(p, f)?;
            let at = header(src);
            let style = p.files[f].imports.iter().find(|i| i.specifier.starts_with('.')).map_or(".js", |i| i.specifier.as_str());
            let spec = relative(&p.files[f].path, &p.files[home].path, style);
            let binding = if name == alias { alias.clone() } else { format!("{name} as {alias}") };
            let nl = if src.contains("\r\n") { "\r\n" } else { "\n" };
            edits.push(rewrite(f, src, at..at, format!("import type {{ {binding} }} from '{spec}'{nl}")));
        }
        for s in &sites {
            if std::ptr::eq(s, owner) && s.name.is_some() {
                continue;
            }
            let src = source(p, s.file)?;
            let new = if s.file == home { name } else { &alias };
            let replacement = match s.name {
                Some(old) => format!("type {old} = {new}"),
                None => new.to_string(),
            };
            edits.push(rewrite(s.file, src, bytes(s.span), replacement));
        }
        Some(edits)
    }
}
