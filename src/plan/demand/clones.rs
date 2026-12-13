//! The clone index identifies similar statements, including ones whose
//! literals differ. Sharing a function needs equality of the whole definition.

use super::rewrites::{bytes, rewrite, source};
use super::{At, decl_at};
use crate::finding::Span;
use crate::model::{DeclId, DeclKind, FileId, Init, Program};
use crate::plan::Edit;
use crate::plan::patch::imports::{header, relative};
use crate::plan::syntax::{Token, pair, parameters, tokens};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn inert(p: &Program, file: FileId) -> bool {
    let facts = &p.files[file];
    facts.imports.iter().all(|i| i.type_only) && facts.decls.iter().all(|d| d.init == Init::Inert)
}

/// Restrict renaming to one lexical scope. Preserve the spelling of
/// properties, literals, template text and newlines. More complicated
/// expressions fall back to comparing the original source.
fn local_uses(t: &[Token], locals: &BTreeMap<&str, usize>, edits: &mut Vec<(usize, usize, usize)>) -> Option<()> {
    for (i, &token) in t.iter().enumerate() {
        let prev = i.checked_sub(1).map(|p| t[p].text);
        match token.text {
            "{" | "}" | "=>" | "eval" | "function" | "class" | "var" | "let" | "with" => return None,
            "/" if prev.is_none_or(|v| v != ")" && !locals.contains_key(v) && v.parse::<f64>().is_err()) => return None,
            s if s.starts_with('`') => {
                if s.contains('\\') {
                    return None;
                }
                let mut tail = s;
                while let Some((_, rest)) = tail.split_once("${") {
                    let (expr, next) = rest.split_once('}')?;
                    if expr.contains(['{', '`', '\\']) {
                        return None;
                    }
                    let mut children = tokens(expr, 0..expr.len());
                    let at = token.end - rest.len();
                    for c in &mut children {
                        c.start += at;
                        c.end += at;
                    }
                    local_uses(&children, locals, edits)?;
                    tail = next;
                }
            }
            s if !matches!(prev, Some("." | "?.")) => {
                if let Some(&slot) = locals.get(s) {
                    edits.push((token.start, token.end, slot));
                }
            }
            _ => {}
        }
    }
    Some(())
}

fn definition(p: &Program, id: DeclId) -> Option<String> {
    let d = p.decl(id);
    let file = p.symbols.decls[id].0;
    let facts = &p.files[file];
    let fun = &facts.functions[d.function?];
    if d.names.len() != 1
        || !d.refs.is_empty()
        || fun.used_as_value
        || !fun.top_level
        || p.roots.contains(&file)
        || d.exports.iter().any(|&i| facts.exports[i].name != d.names[0] || !d.span.contains(facts.exports[i].span))
    {
        return None;
    }
    let text = source(p, file)?;
    let t = tokens(text, bytes(d.span));
    let first = usize::from(t.first()?.text == "export");
    let name = match d.kind {
        DeclKind::Function if t.get(first + usize::from(fun.is_async))?.text == "function" => first + usize::from(fun.is_async) + 1,
        DeclKind::Const if t.get(first)?.text == "const" => first + 1,
        _ => return None,
    };
    if t.get(name)?.text != d.names[0] || t.iter().any(|s| matches!(s.text, "eval" | "import" | "require" | "__filename" | "__dirname")) {
        return None;
    }
    let range = t[first].start..t.last()?.end;
    if text[range.clone()].contains('\0') {
        return None;
    }
    let mut edits = vec![(t[name].start, t[name].end, 0)];
    let body = pair(&t, parameters(&t)?)? + 1;
    if let Some(open) = (body..t.len()).find(|&i| t[i].text == "{")
        && let Some(flow) = facts.flows.get(d.function?)?.as_ref()
        && !flow.opaque
        && flow.locals.iter().all(|l| !l.captured)
    {
        let block = &t[open + 1..pair(&t, open)?];
        let mut locals = BTreeMap::new();
        for w in block.windows(3).filter(|w| w[0].text == "const" && w[2].text == "=") {
            if flow.locals.iter().any(|l| l.name.is_some_and(|atom| facts.atoms[atom as usize] == w[1].text)) {
                locals.insert(w[1].text, locals.len() + 1);
            }
        }
        // Parameters are already compared byte for byte. Include them here
        // only as known operands of division.
        for name in fun.params.iter().filter_map(|a| a.name.as_deref()) {
            locals.insert(name, locals.len() + 1);
        }
        if local_uses(block, &locals, &mut edits).is_none() {
            edits.truncate(1);
        }
    }
    let mut body = text[range.clone()].to_owned();
    for (start, end, slot) in edits.into_iter().rev() {
        body.replace_range(start - range.start..end - range.start, &format!("\0{slot}\0"));
    }
    Some(body)
}

impl At<'_, '_> {
    pub(super) fn merge(&self, home: FileId, sites: &[(FileId, Span, Option<String>)]) -> Option<Vec<Edit>> {
        let p = self.program;
        let origin = sites.iter().find(|s| s.0 == home)?;
        let owner = decl_at(p, home, origin.1)?;
        let original = p.decl(owner);
        let canonical = definition(p, owner)?;
        let name = original.names.first()?;
        let mut out = Vec::new();
        let src = source(p, home)?;
        if original.exports.is_empty() && sites.iter().any(|s| s.0 != home) {
            let at = original.span.start as usize;
            out.push(rewrite(home, src, at..at, "export "));
        }
        let mut done = BTreeSet::from([owner]);
        for &(file, s, _) in sites {
            let d = decl_at(p, file, s)?;
            if !done.insert(d) {
                continue;
            }
            let decl = p.decl(d);
            let alias = decl.names.first()?;
            let text = source(p, file)?;
            let fun = &p.files[file].functions[decl.function?];
            let keep = &p.files[home].functions[original.function?];
            if definition(p, d)? != canonical
                || !fun.elements.iter().map(|e| (e.hash, &e.locals)).eq(keep.elements.iter().map(|e| (e.hash, &e.locals)))
            {
                return None;
            }
            let replacement = if file == home {
                if original.span.start > decl.span.start
                    || p.files[file].decls.iter().any(|other| other.span.start < decl.span.start && other.init == Init::Effect)
                {
                    return None;
                }
                let export = if decl.exports.is_empty() { "" } else { "export " };
                format!("{export}const {alias} = {name}")
            } else {
                if !inert(p, home) {
                    return None;
                }
                let style = p.files[file].imports.iter().find(|i| i.specifier.starts_with('.')).map_or(".js", |i| i.specifier.as_str());
                let spec = relative(&p.files[file].path, &p.files[home].path, style);
                let binding = if name == alias { name.to_owned() } else { format!("{name} as {alias}") };
                let at = header(text);
                let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
                out.push(rewrite(file, text, at..at, format!("import {{ {binding} }} from '{spec}'{nl}")));
                if decl.exports.is_empty() { String::new() } else { format!("export {{ {alias} }}") }
            };
            out.push(rewrite(file, text, bytes(decl.span), replacement));
        }
        (done.len() > 1).then_some(out)
    }
}
