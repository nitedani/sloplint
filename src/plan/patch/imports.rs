use super::{Blocker, Compiler, FileId, ModuleId, RepoPath, range};
use crate::model::{ImportKind, Init, Resolution};
use crate::plan::syntax::{list, tokens};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

pub(in crate::plan) fn header(text: &str) -> usize {
    let n = text.strip_prefix('\u{feff}').map_or(0, |_| 3);
    let mut at = n;
    for line in text[n..].split_inclusive('\n') {
        let s = line.trim().trim_end_matches(';');
        if !(s.starts_with("#!")
            || matches!(s, "'use client'" | "\"use client\"" | "'use server'" | "\"use server\"" | "'use strict'" | "\"use strict\""))
        {
            break;
        }
        at += line.len();
    }
    at
}

pub(super) fn directives(text: &str) -> &str {
    let s = &text[..header(text)];
    s.strip_prefix('\u{feff}')
        .unwrap_or(s)
        .trim_start_matches('\n')
        .split_once("#!")
        .and_then(|(_, s)| s.split_once('\n'))
        .map_or(s, |(_, directives)| directives)
        .trim()
}

pub(in crate::plan) fn relative(from: &RepoPath, to: &RepoPath, style: &str) -> String {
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

/// Remove a complete local export binding, including its alias and type
/// modifier. Taking a following comma only makes adjacent removals disjoint.
pub(super) fn export_item(source: &str, span: crate::finding::Span) -> Option<Range<usize>> {
    let t = tokens(source, 0..source.len());
    let open = t.iter().rposition(|x| x.text == "{" && x.start < span.start as usize)?;
    let items = list(&t, open)?;
    let item = items.iter().find(|r| !r.is_empty() && t[r.start].start <= span.start as usize && t[r.end - 1].end >= span.end as usize)?;
    let end = if t[item.end].text == "," { t[item.end].end } else { t[item.end - 1].end };
    let start = t[item.start].start;
    if items.len() == 1 {
        let i = open.checked_sub(1)?;
        let keyword = if t[i].text == "type" { i.checked_sub(1)? } else { i };
        let close = crate::plan::syntax::pair(&t, open)?;
        let next = t.get(close + 1);
        if t[keyword].text == "export" && next.is_none_or(|x| x.text != "from") {
            let from = t[keyword].start;
            let to = next.filter(|x| x.text == ";").map_or(t[close].end, |x| x.end);
            if !source[from..to].contains('/') {
                return Some(from..to);
            }
        }
    }
    Some(start..end)
}

#[derive(Clone, Debug)]
pub(super) struct Binding {
    pub name: String,
    pub local: String,
    pub type_only: bool,
    pub item: Range<usize>,
}

pub(super) struct Statement {
    pub bindings: Vec<Binding>,
    pub span: Range<usize>,
}

pub(super) type Routes = BTreeMap<(FileId, usize), BTreeSet<String>>;

impl Compiler<'_> {
    pub(super) fn statement(&self, file: FileId, index: usize) -> Result<Statement, Blocker> {
        let facts = &self.base.files[file];
        let source = self.source(file)?;
        let import = &facts.imports[index];
        let kind = match import.kind {
            ImportKind::Static => "import",
            ImportKind::ReExport => "export",
            _ => return Err(Blocker::Unsupported(format!("non-static import in {}", facts.path))),
        };
        let r = range(import.span);
        let start = facts.decls.iter().filter(|d| d.span.end <= import.span.start).map(|d| d.span.end as usize).max().unwrap_or(0);
        let t = tokens(source, start..r.start);
        let fail = || Blocker::Unsupported(format!("unresolved import list in {} at line {}", facts.path, import.span.line));
        let first = t.iter().rposition(|x| x.text == kind).ok_or_else(fail)?;
        let mut i = first + 1 + usize::from(import.type_only);
        let mut bindings = Vec::new();
        if let Some(x) = t.get(i).filter(|x| !matches!(x.text, "{" | "*" | "from")) {
            bindings.push(Binding { name: "default".into(), local: x.text.into(), type_only: import.type_only, item: x.start..x.end });
            i += 1;
            if t.get(i).is_some_and(|x| x.text == ",") {
                i += 1;
            }
        }
        if t.get(i).is_some_and(|x| x.text == "*") {
            let last = t.iter().rposition(|x| x.text == "from").ok_or_else(fail)? - 1;
            bindings.push(Binding {
                name: "*".into(),
                local: t[last].text.into(),
                type_only: import.type_only,
                item: t[i].start..t[last].end,
            });
        } else if t.get(i).is_some_and(|x| x.text == "{") {
            for item in list(&t, i).ok_or_else(fail)? {
                if item.is_empty() {
                    return Err(fail());
                }
                let type_only = t[item.start].text == "type" && item.len() > 1 && t[item.start + 1].text != "as";
                let name = t[item.start + usize::from(type_only)].text;
                let local = t[item.end - 1].text;
                bindings.push(Binding {
                    name: name.into(),
                    local: local.into(),
                    type_only: type_only || import.type_only,
                    item: t[item.start].start..t[item.end - 1].end,
                });
            }
        }
        let tail = &source[r.end..];
        if tail.trim_start().starts_with("with {") || tail.trim_start().starts_with("assert {") {
            return Err(fail());
        }
        let end = if tail.starts_with(';') { r.end + 1 } else { r.end };
        Ok(Statement { bindings, span: t[first].start..end })
    }

    pub(super) fn spec(&self, user: ModuleId, target: ModuleId) -> String {
        let from = self.path(user);
        let style = self
            .base
            .files
            .get(user)
            .and_then(|f| f.imports.iter().find(|i| i.specifier.starts_with('.')))
            .map_or(".js", |i| i.specifier.as_str());
        relative(from, self.path(target), style)
    }

    pub(super) fn add_import(&mut self, user: ModuleId, spec: &str, name: &str, local: &str, type_only: bool, export: bool) {
        let kind = if export { "export" } else { "import" };
        let ty = if type_only { " type" } else { "" };
        let item = match name {
            "*" => format!("* as {local}"),
            "default" if !export => local.to_string(),
            _ if name == local => format!("{{ {name} }}"),
            _ => format!("{{ {name} as {local} }}"),
        };
        self.imports.entry(user).or_default().insert(format!("{kind}{ty} {item} from '{spec}'"));
    }

    fn effects(&self, file: FileId, index: usize) -> bool {
        let Resolution::File(path) = &self.base.resolutions[file][index] else { return true };
        let Some(target) = self.base.file(path) else { return true };
        let mut stack = vec![target];
        let mut visited = BTreeSet::from([file]);
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            let facts = &self.base.files[id];
            if facts.decls.iter().any(|d| d.init == Init::Effect)
                || facts.imports.iter().enumerate().any(|(i, imp)| {
                    !imp.type_only
                        && matches!(self.base.resolutions[id][i], Resolution::External(_) | Resolution::Asset | Resolution::Unresolved)
                })
            {
                return true;
            }
            stack.extend(self.base.runtime_edges[id].iter().map(|e| e.to));
        }
        false
    }

    pub(super) fn cut(&mut self, file: FileId, index: usize, names: &BTreeSet<String>) -> Result<(), Blocker> {
        let statement = self.statement(file, index)?;
        let imp = &self.base.files[file].imports[index];
        let text = self.source(file)?;
        let kept: Vec<_> = statement.bindings.iter().filter(|b| !names.is_empty() && !names.contains(&b.name)).collect();
        if kept.is_empty() {
            let runs = !imp.type_only && statement.bindings.iter().any(|b| !b.type_only);
            let keep = (runs || statement.bindings.is_empty()) && self.effects(file, index);
            let replacement = if keep { format!("import {}", &text[range(imp.span)]) } else { String::new() };
            return self.replace(file, statement.span, replacement);
        }
        // Edit only the discarded list items. Two independent redirections
        // of a longer list can be composed without replacing each other's text.
        if kept.iter().all(|b| b.type_only) && statement.bindings.iter().any(|b| !b.type_only) && self.effects(file, index) {
            let at = statement.span.start;
            self.replace(file, at..at, format!("import {}{}", &text[range(imp.span)], super::newline(text)))?;
        }
        for b in &statement.bindings {
            if !names.contains(&b.name) {
                continue;
            }
            let mut r = b.item.clone();
            let rest = &text[r.end..statement.span.end];
            if rest.trim_start().starts_with(',') {
                r.end += rest.len() - rest.trim_start().len() + 1;
            }
            self.replace(file, r, "")?;
        }
        Ok(())
    }
}
