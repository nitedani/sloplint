//! Changes whose site list comes from the demand pass.

use super::{At, alone_in_statement, decl_at};
use crate::finding::Span;
use crate::front::local::LineIndex;
use crate::model::{ArgShape, FileId, FunctionId, Program};
use crate::plan::Edit;
use crate::plan::syntax::{Token, drop_item, list, pair, parameters, span, tokens};
use std::collections::BTreeMap;
use std::ops::Range;

pub(super) fn source(p: &Program, f: FileId) -> Option<&str> {
    Some(p.snapshot.text(&p.files[f].path)?)
}
pub(super) fn bytes(s: Span) -> Range<usize> {
    s.start as usize..s.end as usize
}

pub(super) fn rewrite(file: FileId, text: &str, r: Range<usize>, value: impl Into<String>) -> Edit {
    Edit::Rewrite { file, span: span(text, r), text: value.into() }
}

fn rewrite_with(file: FileId, lines: &LineIndex<'_>, r: Range<usize>, value: impl Into<String>) -> Edit {
    Edit::Rewrite { file, span: lines.span(r.start as u32, r.end as u32), text: value.into() }
}

pub(super) fn unlist(text: &str, s: Span) -> Option<Span> {
    let t = tokens(text, 0..text.len());
    let open = t.iter().rposition(|x| x.text == "{" && x.start < s.start as usize)?;
    let item = list(&t, open)?
        .into_iter()
        .find(|r| !r.is_empty() && t[r.start].start <= s.start as usize && t[r.end - 1].end >= s.end as usize)?;
    Some(span(text, drop_item(&t, item)))
}

fn remove_argument(text: &str, t: &[Token], item: Range<usize>) -> Range<usize> {
    let mut r = drop_item(t, item);
    if text[..r.end].ends_with(',') {
        r.end += text[r.end..].chars().take_while(|c| matches!(c, ' ' | '\t')).count();
    }
    r
}

fn written<'a>(text: &'a str, t: &[Token], parameter: &Range<usize>, end: usize) -> Option<&'a str> {
    let colon = (parameter.start..end).find(|&i| t[i].text == ":")?;
    (colon + 1 < end).then(|| &text[t[colon + 1].start..t[end - 1].end])
}

fn when_omitted(ty: &str) -> String {
    if ty.contains("=>") || ty.contains('?') { format!("({ty}) | undefined") } else { format!("{ty} | undefined") }
}

fn body_start(t: &[Token], close: usize) -> Option<usize> {
    let mut i = close + 1;
    while i < t.len() {
        if t[i].text == "{" {
            let end = pair(t, i)?;
            if end + 1 == t.len() || t.get(end + 1).is_some_and(|x| x.text == ";") {
                return Some(i);
            }
            i = end;
        }
        i += 1;
    }
    None
}

fn insert_local(t: &[Token], close: usize, local: &str, text: &str, file: FileId) -> Option<Edit> {
    if let Some(body) = body_start(t, close) {
        let mut start = t[body].end;
        let mut i = body + 1;
        while t.get(i)?.text.starts_with(['\'', '"']) {
            let quoted = t[i];
            i += 1;
            if t.get(i)?.text == ";" {
                start = t[i].end;
                i += 1;
            } else if text[quoted.end..t.get(i)?.start].contains('\n') {
                start = quoted.end;
            } else {
                return None;
            }
        }
        let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
        return Some(rewrite(file, text, start..start, format!("{nl}  {local};")));
    }
    let expression = t[close + 1..].iter().find(|x| x.text == "=>")?.end..t.last()?.end;
    Some(rewrite(file, text, expression.clone(), format!(" {{ {local}; return {} }}", text[expression].trim())))
}

fn field(text: &str, t: &[Token], from: usize, to: usize, name: &str) -> Option<Range<usize>> {
    let i = (from..to).find(|&i| t[i].text == name && t.get(i + 1).is_some_and(|x| matches!(x.text, "?" | ":")))?;
    let mut j = i + 1;
    while j < to {
        if matches!(t[j].text, "," | ";") {
            j += 1;
            break;
        }
        if t[j].text == "}"
            || (j > i + 1 && text[t[j - 1].end..t[j].start].contains('\n') && t.get(j + 1).is_some_and(|x| matches!(x.text, "?" | ":")))
        {
            break;
        }
        if matches!(t[j].text, "{" | "(" | "[" | "<") {
            j = pair(t, j)?;
        }
        j += 1;
    }
    let start = if i > 0 && t[i - 1].text == "readonly" { t[i - 1].start } else { t[i].start };
    Some(start..t[j - 1].end)
}

impl At<'_, '_> {
    pub(super) fn cut_export(&self, index: usize, import: usize) -> Option<Edit> {
        if let Some(import) = alone_in_statement(self.program, self.file, index, import) {
            return Some(Edit::CutImport { file: self.file, import });
        }
        let text = source(self.program, self.file)?;
        Some(Edit::Rewrite { file: self.file, span: unlist(text, self.finding.span)?, text: String::new() })
    }

    pub(super) fn signature(&self, id: FunctionId, position: usize) -> Option<Vec<Edit>> {
        let p = self.program;
        let f = p.function(id);
        let text = source(p, self.file)?;
        let t = tokens(text, bytes(f.span));
        let open = parameters(&t)?;
        let close = pair(&t, open)?;
        let params = list(&t, open)?;
        let r = params.get(position)?.clone();
        let name = f.params[position].name.as_deref()?;
        if !p.frontier.closed[id]
            || f.used_as_value
            || f.params.iter().any(|a| a.rest)
            || t.iter().any(|x| matches!(x.text, "arguments" | "eval" | "yield"))
            || t[..open].iter().any(|x| x.text == "*")
            || t[r.start].text != name
        {
            return None;
        }
        let default = r.clone().find(|&i| t[i].text == "=");
        let mut edits = Vec::new();
        if self.finding.rule.name() == "dead-default" {
            if f.params[..position].iter().any(|p| p.optional) {
                return None;
            }
            let eq = default?;
            let ty = if f.params[position].type_text.is_none() {
                match t[eq + 1].text {
                    "true" | "false" => ": boolean",
                    s if s.starts_with(['\'', '"']) => ": string",
                    s if s.parse::<f64>().is_ok() => ": number",
                    _ => return None,
                }
            } else {
                ""
            };
            return Some(vec![rewrite(self.file, text, t[eq - 1].end..t[r.end - 1].end, ty)]);
        }
        if t[r.end..close].iter().any(|x| x.text == name) || f.returns.as_ref().is_some_and(|s| s.contains(name)) {
            return None;
        }
        let mut value = None;
        let mut line_cache: BTreeMap<FileId, LineIndex<'_>> = BTreeMap::new();
        for &(caller, site) in &p.demand.callers[id] {
            let file = p.calls.functions[caller].0;
            let call = &p.function(caller).calls[site];
            if call.spreads {
                return None;
            }
            let Some(shape) = call.shapes.get(position) else { continue };
            match shape {
                ArgShape::Literal(v) if self.finding.rule.name() == "constant-parameter" => value = Some(v.as_str()),
                ArgShape::Undefined => {}
                _ => return None,
            }
            let src = source(p, file)?;
            let args = tokens(src, bytes(call.span));
            let arg = list(&args, parameters(&args)?)?.get(position)?.clone();
            let expr = src[args[arg.start].start..args[arg.end - 1].end].trim();
            if !matches!(expr, "undefined" | "void 0") && Some(expr) != value {
                return None;
            }
            let lines = line_cache.entry(file).or_insert_with(|| LineIndex::new(src));
            edits.push(rewrite_with(file, lines, remove_argument(src, &args, arg), ""));
        }
        let rhs = value.or_else(|| default.map(|eq| &text[t[eq + 1].start..t[r.end - 1].end])).unwrap_or("undefined");
        let ty = written(text, &t, &r, default.unwrap_or(r.end))
            .map_or_else(String::new, |ty| if rhs == "undefined" { format!(": {}", when_omitted(ty)) } else { format!(": {ty}") });
        let mut local = format!("const {name}{ty} = {rhs}");
        if value.is_none()
            && let Some(eq) = default
        {
            // Moving a default into the body also moves it past all later
            // initializers. Lower that suffix together, in parameter order.
            // A plain optional input would change the function's arity.
            let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
            let index = p.calls.functions[id].1;
            let facts = &p.files[self.file];
            let flow = facts.flows.get(index)?.as_ref()?;
            if flow.opaque {
                return None;
            }
            let shadows = |from: usize, to: usize| {
                t[from..to].iter().any(|x| {
                    flow.locals
                        .iter()
                        .skip(usize::from(flow.params) + 1)
                        .any(|l| l.name.is_some_and(|atom| facts.atoms[atom as usize] == x.text))
                })
            };
            if shadows(eq + 1, r.end) {
                return None;
            }
            let suffix = &params[position + 1..];
            if suffix.iter().any(|tail| tail.clone().any(|i| t[i].text == "=")) {
                let mut input = "remaining".to_string();
                while text.contains(&input) {
                    input.push('_');
                }
                let mut types = Vec::new();
                let mut bindings = Vec::new();
                for (i, tail) in params.iter().enumerate().skip(position + 1) {
                    let param = f.params.get(i)?.name.as_deref()?;
                    let assign = tail.clone().find(|&j| t[j].text == "=")?;
                    if t[tail.start].text != param || f.returns.as_ref().is_some_and(|s| s.contains(param)) || shadows(assign + 1, tail.end)
                    {
                        return None;
                    }
                    let ty = written(text, &t, tail, assign)?;
                    let rhs = &text[t[assign + 1].start..t[tail.end - 1].end];
                    types.push(format!("{param}?: {}", when_omitted(ty)));
                    bindings.push(format!("{param} = {rhs}"));
                }
                let start = t[suffix.first()?.start].start;
                if text[start..t[close].start].contains("/*") || text[start..t[close].start].contains("//") {
                    return None;
                }
                edits.push(rewrite(self.file, text, start..t[close].start, format!("...{input}: [{}]", types.join(", "))));
                local.push_str(&format!(";{nl}  const [{}] = {input}", bindings.join(", ")));
            }
        }
        edits.insert(0, rewrite(self.file, text, remove_argument(text, &t, r), ""));
        let body_uses_name = t[close + 1..].iter().any(|tok| tok.text == name);
        if body_uses_name || rhs != "undefined" || local.contains(';') {
            edits.push(insert_local(&t, close, &local, text, self.file)?);
        }
        Some(edits)
    }

    pub(super) fn property(&self) -> Option<Vec<Edit>> {
        let p = self.program;
        let f = self.file;
        let facts = &p.files[f];
        let text = source(p, f)?;
        let s = self.finding.span;
        if let Some(id) = p.function_at(&facts.path, s) {
            let fun = p.function(id);
            let t = tokens(text, bytes(fun.span));
            let open = parameters(&t)?;
            let close = pair(&t, open)?;
            let params = list(&t, open)?;
            for (position, param) in fun.params.iter().enumerate() {
                let r = params.get(position)?.clone();
                if let Some(member) = param.members.iter().find(|m| m.span == s) {
                    let name = &member.name;
                    let group = list(&t, r.start)?;
                    if group.iter().any(|g| t[g.start].text == "...") {
                        return None;
                    }
                    let item = group.into_iter().find(|g| t[g.start].text == name)?;
                    let local = if t[item.start + 1].text == ":" { item.start + 2 } else { item.start };
                    let rhs = if t[local + 1].text == "=" { &text[t[local + 2].start..t[item.end - 1].end] } else { "undefined" };
                    let mut out = vec![rewrite(f, text, drop_item(&t, item), "")];
                    let after = pair(&t, r.start)? + 1;
                    if let Some(field) = field(text, &t, after, r.end, name) {
                        out.push(rewrite(f, text, field, ""));
                    } else if let Some(ty) = param.type_text.as_ref() {
                        let (i, decl) = facts.types.iter().enumerate().find(|(_, d)| &d.name == ty)?;
                        if !p.frontier.closed_types.contains(&(f, i)) {
                            return None;
                        }
                        let field = decl.fields.iter().find(|a| &a.name == name)?;
                        out.push(rewrite(f, text, bytes(field.span), ""));
                    }
                    let local_name = t[local].text;
                    let body_uses_local = t[close + 1..].iter().any(|tok| tok.text == local_name);
                    if body_uses_local || rhs != "undefined" {
                        out.push(insert_local(&t, close, &format!("const {local_name} = {rhs}"), text, f)?);
                    }
                    return Some(out);
                }
                if let Some(bag) = facts.seams.deps_bags.iter().find(|b| b.span == s && Some(&b.param) == param.name.as_ref()) {
                    let mut out = Vec::new();
                    for w in t.windows(4).filter(|w| w[0].text == bag.param && matches!(w[1].text, "." | "?.") && w[2].text == bag.member) {
                        let edit = match w[3].text {
                            "??" | "||" => rewrite(f, text, w[0].start..w[3].end, ""),
                            _ => rewrite(f, text, w[0].start..w[2].end, "undefined"),
                        };
                        out.push(edit);
                    }
                    if let Some(r) = field(text, &t, r.start, r.end, &bag.member) {
                        out.push(rewrite(f, text, r, ""));
                    } else if let Some(ty) = facts.types.iter().find(|t| Some(&t.name) == param.type_text.as_ref())
                        && let Some(field) = ty.fields.iter().find(|x| x.name == bag.member)
                        && facts.functions.iter().flat_map(|f| &f.params).filter(|a| a.type_text == param.type_text).count() == 1
                    {
                        out.push(rewrite(f, text, bytes(field.span), ""));
                    }
                    return Some(out);
                }
            }
        }
        let ty = facts.types.iter().find(|t| t.fields.iter().any(|a| a.span == s))?;
        let name = &ty.fields.iter().find(|a| a.span == s)?.name;
        let mut edits = vec![rewrite(f, text, bytes(s), "")];
        let write = self.finding.rule.name() == "write-only-field";
        for (file, facts) in p.files.iter().enumerate() {
            if !(if write { &facts.names.written } else { &facts.names.read }).contains(name) {
                continue;
            }
            let src = source(p, file)?;
            let mut file_lines: Option<LineIndex<'_>> = None;
            let t = tokens(src, 0..src.len());
            for i in 1..t.len() - 1 {
                if t[i].text != name || file == f && bytes(s).contains(&t[i].start) {
                    continue;
                }
                // Name-based demand alone does not establish receiver identity.
                // Only change sites assigned to this closed type. An unrelated
                // object can have the same spelling, even within the same file.
                let local_type = if file == f {
                    ty.name.as_str()
                } else {
                    let owner = decl_at(p, f, ty.span)?;
                    let refs: Vec<_> = facts
                        .imports
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| super::declared(p, file, *index, &ty.name) == Some(owner))
                        .collect();
                    if refs.len() != 1 {
                        return None;
                    }
                    ty.name.as_str()
                };
                let fun = facts
                    .functions
                    .iter()
                    .filter(|fun| bytes(fun.span).contains(&t[i].start))
                    .min_by_key(|fun| fun.span.end - fun.span.start);
                let typed_receiver = || {
                    i >= 2
                        && (i < 3 || !matches!(t[i - 3].text, "." | "?."))
                        && fun.is_some_and(|fun| {
                            fun.params
                                .iter()
                                .any(|a| a.name.as_deref() == Some(t[i - 2].text) && a.type_text.as_deref() == Some(local_type))
                        })
                };
                if !write && matches!(t[i - 1].text, "." | "?.") && typed_receiver() && matches!(t[i + 1].text, "??" | "||") {
                    let lines = file_lines.get_or_insert_with(|| LineIndex::new(src));
                    edits.push(rewrite_with(file, lines, t[i - 2].start..t[i + 1].end, ""));
                } else if write && matches!(t[i - 1].text, "{" | ",") && t[i + 1].text == ":" {
                    let typed_result = fun
                        .and_then(|fun| fun.returns.as_deref())
                        .is_some_and(|ty| ty == local_type || ty.strip_suffix("[]") == Some(local_type));
                    let typed_object = t[..i].iter().rposition(|tok| tok.text == "{").is_some_and(|start| {
                        start >= 3 && t[start - 3].text == ":" && t[start - 2].text == local_type && t[start - 1].text == "="
                    });
                    if !typed_result && !typed_object {
                        return None;
                    }
                    let mut end = i + 2;
                    while end < t.len() && !matches!(t[end].text, "," | "}") {
                        if matches!(t[end].text, "(" | "[" | "{") {
                            end = pair(&t, end)?;
                        }
                        end += 1;
                    }
                    let rhs = &src[t[i + 2].start..t[end - 1].end];
                    let lines = file_lines.get_or_insert_with(|| LineIndex::new(src));
                    if end > i + 3 || rhs.starts_with('`') {
                        edits.push(rewrite_with(file, lines, t[i].start..t[end - 1].end, format!("...(({rhs}), {{}})")));
                    } else {
                        edits.push(rewrite_with(file, lines, drop_item(&t, i..end), ""));
                    }
                } else if write && t[i - 1].text == "." && typed_receiver() && t[i + 1].text == "=" {
                    let lines = file_lines.get_or_insert_with(|| LineIndex::new(src));
                    edits.push(rewrite_with(file, lines, t[i - 2].start..t[i + 1].end, ""));
                } else {
                    return None;
                }
            }
        }
        (edits.len() > 1).then_some(edits)
    }
}
