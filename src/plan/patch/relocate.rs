use super::imports::{Routes, relative};
use super::{Blocker, Compiler, DeclId, Edit, FileId, FileOp, ModuleId, RepoPath, newline, range};
use crate::model::{DeclKind, ImportKind, Init, Liveness, MachineKind, RefTarget, Resolution, SlotDomain, Uses};
use crate::plan::{
    demand::declared,
    syntax::{pair, parameters, tokens},
};
use std::collections::BTreeSet;

impl Compiler<'_> {
    fn home(&self, d: DeclId) -> ModuleId {
        self.homes.get(&d).copied().unwrap_or(self.base.symbols.decls[d].0)
    }

    pub(super) fn relocate(&mut self, edits: &[Edit]) -> Result<(), Blocker> {
        let p = self.base;
        let mut deleted = BTreeSet::new();
        let mut retarget = BTreeSet::new();
        let mut inverted = BTreeSet::new();
        let mut cuts = Routes::new();
        for e in edits {
            match e {
                Edit::Delete { decls } => deleted.extend(decls.iter().copied()),
                Edit::Retarget { importer, via, decls } => retarget.extend(decls.iter().map(|d| (*importer, *via, *d))),
                Edit::Invert { user, target } => {
                    inverted.insert((*user, *target));
                }
                Edit::CutImport { file, import } => {
                    cuts.entry((*file, *import)).or_default();
                }
                Edit::Move { decls, from, to } => {
                    for &d in decls {
                        let file = p.symbols.decls[d].0;
                        if self.home(d) != *from && self.home(d) != *to {
                            return Err(Blocker::Overlap(p.files[file].path.clone()));
                        }
                        let decl = p.decl(d);
                        for sibling in
                            p.decls_of(file).filter(|&s| s == d || (decl.kind == DeclKind::Function && p.decl(s).names == decl.names))
                        {
                            self.homes.insert(sibling, *to);
                        }
                        if *to >= p.files.len() && !self.paths.contains_key(to) {
                            let old = p.files[file].path.as_str();
                            let (stem, ext) = old.rsplit_once('.').unwrap();
                            let name = decl.names.first().ok_or_else(|| Blocker::Unsupported(format!("no binding in {old}")))?;
                            self.paths.insert(*to, RepoPath::new(format!("{stem}.{name}.{ext}")));
                        }
                    }
                }
                _ => {}
            }
        }
        let mut remove: BTreeSet<_> = deleted.iter().map(|d| p.symbols.decls[*d].0).chain(cuts.keys().map(|(f, _)| *f)).collect();
        remove.retain(|&f| {
            p.liveness[f] == Liveness::Dead
                && p.decls_of(f).all(|d| deleted.contains(&d))
                && (0..p.files[f].imports.len()).all(|i| cuts.contains_key(&(f, i)))
        });
        for f in remove {
            self.source(f)?;
            self.removed.insert(f);
            self.ops.push(FileOp::Remove(self.path(f).clone()));
        }
        for &d in &deleted {
            let f = p.symbols.decls[d].0;
            if self.removed.contains(&f) {
                continue;
            }
            if self.homes.contains_key(&d) {
                return Err(Blocker::Overlap(self.path(f).clone()));
            }
            let decl = p.decl(d);
            let text = self.source(f)?;
            let mut r = range(decl.span);
            // A semicolon written as an ASI guard on the next line belongs to that
            // line for editing purposes, even when the parser includes it here.
            if let Some(prior) = text[r.clone()].strip_suffix(';')
                && prior.trim_end().len() != prior.len()
                && prior[prior.trim_end().len()..].contains('\n')
            {
                r.end = r.start + prior.trim_end().len();
            }
            let replacement = if decl.init == Init::Effect {
                let t = tokens(text, r.clone());
                let Some(i) = t.iter().position(|x| x.text == "=").filter(|_| decl.names.len() == 1 && decl.kind == DeclKind::Const) else {
                    return Err(Blocker::Unsupported(format!("initializer effects in {}", self.path(f))));
                };
                format!(";({});", text[t[i].end..r.end].trim().trim_end_matches(';').trim_end())
            } else {
                String::new()
            };
            self.replace(f, r, replacement)?;
        }
        let mut exposed = BTreeSet::new();
        let mut touched: BTreeSet<_> = self.homes.keys().chain(&deleted).copied().collect();
        for &d in self.homes.keys() {
            touched.extend(&p.symbols.users[d]);
        }
        // A re-export, JSX tag, or type-only use may have no owning value
        // declaration. Route each binding using the import itself as the anchor.
        for &(importer, via, target) in &retarget {
            if importer >= p.files.len() {
                continue;
            }
            for (i, imp) in p.files[importer].imports.iter().enumerate() {
                if p.imports.target(importer, i) != Some(via) {
                    continue;
                }
                let statement = self.statement(importer, i)?;
                for binding in statement.bindings {
                    if declared(p, importer, i, &binding.name) != Some(target) {
                        continue;
                    }
                    let dest = self.home(target);
                    let top = p.decl(target);
                    let home = p.symbols.decls[target].0;
                    let original = top
                        .exports
                        .iter()
                        .map(|e| &p.files[home].exports[*e].name)
                        .find(|n| **n == binding.name)
                        .or_else(|| top.exports.first().map(|e| &p.files[home].exports[*e].name))
                        .ok_or_else(|| Blocker::Source(self.path(home).clone()))?;
                    cuts.entry((importer, i)).or_default().insert(binding.name.clone());
                    if dest == importer {
                        if !top.names.contains(&binding.local) {
                            return Err(Blocker::Collision(self.path(importer).clone()));
                        }
                        continue;
                    }
                    let spec = relative(self.path(importer), self.path(dest), &imp.specifier);
                    self.add_import(importer, &spec, original, &binding.local, binding.type_only, imp.kind == ImportKind::ReExport);
                }
            }
        }
        for &(user, target) in &inverted {
            self.invert(user, target)?;
            touched.insert(user);
        }
        for &d in &touched {
            let f = p.symbols.decls[d].0;
            if self.removed.contains(&f) {
                continue;
            }
            let dest = self.home(d);
            let decl = p.decl(d);
            for slot in &decl.refs {
                match &slot.target {
                    RefTarget::Local(i) if !deleted.contains(&d) => {
                        let target = p.decls_of(f).start + i;
                        let to = self.home(target);
                        if to == dest {
                            continue;
                        }
                        let names = &p.decl(target).names;
                        if names.len() != 1 {
                            return Err(Blocker::Unsupported(format!("ambiguous binding in {}", self.path(f))));
                        }
                        if p.decl(target).exports.is_empty() {
                            exposed.insert(target);
                        }
                        let spec = self.spec(dest, to);
                        self.add_import(dest, &spec, &names[0], &names[0], !slot.value, false);
                    }
                    RefTarget::Import { import, name } => {
                        let imp = &p.files[f].imports[*import];
                        let via = p.imports.target(f, *import);
                        let target = declared(p, f, *import, name);
                        let redirected =
                            target.is_some_and(|t| self.homes.contains_key(&t) || via.is_some_and(|v| retarget.contains(&(dest, v, t))));
                        let gone = deleted.contains(&d) || target.is_some_and(|t| inverted.contains(&(d, t)));
                        if !gone && !redirected && dest == f {
                            continue;
                        }
                        let statement = self.statement(f, *import)?;
                        let binding = statement
                            .bindings
                            .iter()
                            .find(|b| &b.name == name)
                            .ok_or_else(|| Blocker::Unsupported(format!("unresolved binding {name} in {}", self.path(f))))?;
                        let retained = p.decls_of(f).any(|s| {
                            self.home(s) == f
                                && !deleted.contains(&s)
                                && !target.is_some_and(|t| inverted.contains(&(s, t)))
                                && p.decl(s).refs.iter().any(|r| r.target == slot.target)
                        });
                        if !retained || redirected {
                            cuts.entry((f, *import)).or_default().insert(name.clone());
                        }
                        if gone {
                            continue;
                        }
                        let mut imported = name.as_str();
                        let spec = if let Some(t) = target.filter(|_| redirected) {
                            let to = self.home(t);
                            let original = p.symbols.decls[t].0;
                            let top = p.decl(t);
                            imported = top
                                .exports
                                .iter()
                                .map(|i| &p.files[original].exports[*i].name)
                                .find(|n| *n == name)
                                .or_else(|| top.names.first())
                                .ok_or_else(|| Blocker::Source(self.path(original).clone()))?;
                            if to == dest {
                                if !top.names.contains(&binding.local) {
                                    return Err(Blocker::Collision(self.path(dest).clone()));
                                }
                                continue;
                            }
                            relative(self.path(dest), self.path(to), &imp.specifier)
                        } else if let Resolution::File(to) = &p.resolutions[f][*import] {
                            relative(self.path(dest), to, &imp.specifier)
                        } else if imp.specifier.starts_with('.') {
                            return Err(Blocker::Unsupported(format!("relative asset {} in {}", imp.specifier, self.path(f))));
                        } else {
                            imp.specifier.clone()
                        };
                        self.add_import(dest, &spec, imported, &binding.local, binding.type_only || !slot.value, false);
                    }
                    _ => {}
                }
            }
        }
        for &d in exposed.difference(&self.homes.keys().copied().collect()) {
            let f = p.symbols.decls[d].0;
            if p.roots.contains(&f) {
                return Err(Blocker::Open(format!("exposes a private binding at {}", self.path(f))));
            }
            let at = p.decl(d).span.start as usize;
            self.replace(f, at..at, "export ")?;
        }
        for (d, dest) in self.homes.clone() {
            let f = p.symbols.decls[d].0;
            if f == dest {
                continue;
            }
            let decl = p.decl(d);
            let path = &p.files[f].path;
            if p.workspace.package_of(path).map(|p| &p.dir) != p.workspace.package_of(self.path(dest)).map(|p| &p.dir) {
                return Err(Blocker::Open(format!("crosses package boundary at {path}")));
            }
            if dest < p.files.len()
                && p.decls_of(dest).any(|other| self.home(other) == dest && p.decl(other).names.iter().any(|n| decl.names.contains(n)))
            {
                return Err(Blocker::Collision(self.path(dest).clone()));
            }
            let source = self.source(f)?;
            let mut r = range(decl.span);
            let code = &source[r.clone()];
            if code.starts_with('@')
                || code.contains("import.meta")
                || code.contains("__dirname")
                || code.contains("__filename")
                || p.files[f].imports.iter().any(|i| decl.span.contains(i.span) && i.specifier.starts_with('.'))
            {
                return Err(Blocker::Unsupported(format!("location-dependent declaration at {path}:{}", decl.span.line)));
            }
            let mut prefix = String::new();
            if exposed.contains(&d) && !code.starts_with("export ") {
                prefix.push_str("export ");
            }
            let mut facade = Vec::new();
            for &i in &decl.exports {
                let export = &p.files[f].exports[i];
                let named = decl.names.first().ok_or_else(|| Blocker::Source(path.clone()))?;
                let listed = !decl.span.contains(export.span);
                if listed {
                    if !prefix.starts_with("export ") {
                        prefix.push_str("export ");
                    }
                    let spec = self.spec(f, dest);
                    self.add_import(f, &spec, named, named, export.type_only, false);
                } else if p.roots.contains(&f)
                    || p.symbols.file_uses.iter().flatten().any(|u| u.target == Some(d))
                    || p.files.iter().enumerate().any(|(user, facts)| {
                        facts.imports.iter().enumerate().any(|(index, imp)| {
                            p.imports.target(user, index) == Some(f)
                                && (matches!(imp.uses, Uses::All { .. })
                                    || imp.kind == ImportKind::ReExport
                                    || matches!(&imp.uses, Uses::Names(names) if names.iter().any(|n| n.name == export.name)
                                        && !cuts.get(&(user,index)).is_some_and(|s| s.contains(&export.name))))
                        })
                    })
                {
                    let ty = if export.type_only { " type" } else { "" };
                    let spec = self.spec(f, dest);
                    facade.push(format!("export{ty} {{ {} }} from '{spec}'", export.name));
                }
            }
            r.start = comments(source, r.start);
            let chunk = format!("{}{prefix}{code}", &source[r.start..decl.span.start as usize]);
            self.additions.entry(dest).or_default().push(chunk);
            self.replace(f, r, facade.join(newline(source)))?;
        }
        for (&(file, import), names) in &cuts {
            if self.removed.contains(&file) {
                continue;
            }
            let imp = &p.files[file].imports[import];
            if names.is_empty()
                && imp.kind == ImportKind::Static
                && !matches!(imp.uses, Uses::Nothing)
                && p.files[file]
                    .decls
                    .iter()
                    .any(|d| d.refs.iter().any(|r| matches!(r.target,RefTarget::Import{import:i,..} if i==import) && r.value))
            {
                return Err(Blocker::Unsupported(format!("live import of {} at {}", imp.specifier, self.path(file))));
            }
            self.cut(file, import, names)?;
        }
        Ok(())
    }

    fn invert(&mut self, user: DeclId, target: DeclId) -> Result<(), Blocker> {
        let p = self.base;
        let (file, _) = p.symbols.decls[user];
        let target_file = p.symbols.decls[target].0;
        let top = p.decl(user);
        let fail = || Blocker::Open(format!("open callers or observed parameters at {}:{}", p.files[file].path, top.span.line));
        let id = p.functions_of(file).start + top.function.ok_or_else(fail)?;
        let func = p.function(id);
        if !p.frontier.closed[id]
            || func.used_as_value
            || func.class.is_some()
            || func.params.iter().any(|p| p.rest)
            || p.demand.callers[id].is_empty()
        {
            return Err(fail());
        }
        let (index, imported) = top
            .refs
            .iter()
            .find_map(|r| match &r.target {
                RefTarget::Import { import, name } if declared(p, file, *import, name) == Some(target) => Some((*import, name)),
                _ => None,
            })
            .ok_or_else(fail)?;
        let binding = self.statement(file, index)?.bindings.into_iter().find(|b| b.name == *imported).ok_or_else(fail)?;
        let text = self.source(file)?;
        let t = tokens(text, range(func.span));
        if t.iter().any(|x| x.text == "arguments") {
            return Err(fail());
        }
        let param = parameters(&t).ok_or_else(fail)?;
        let comma = if func.params.is_empty() { "" } else { ", " };
        let ty = if self.path(file).as_str().ends_with("ts") || self.path(file).as_str().ends_with("tsx") {
            format!(": typeof import('{}').{imported}", self.spec(file, target_file))
        } else {
            String::new()
        };
        let at = t[param].end;
        self.replace(file, at..at, format!("{}{ty}{comma}", binding.local))?;
        for &(caller, site) in &p.demand.callers[id] {
            let f = p.calls.functions[caller].0;
            let call = &p.function(caller).calls[site];
            if call.spreads {
                return Err(fail());
            }
            let args = tokens(self.source(f)?, range(call.span));
            let open = parameters(&args).ok_or_else(fail)?;
            if args[..open].iter().any(|t| matches!(t.text, "." | "?.")) {
                return Err(fail());
            }
            let name = if f == target_file {
                p.decl(target).names.first().ok_or_else(fail)?.clone()
            } else if caller == id {
                binding.local.clone()
            } else {
                let spec = self.spec(f, target_file);
                let mut local = binding.local.clone();
                let source = self.source(f)?;
                while source.contains(&local) {
                    local.push_str("Dependency");
                }
                self.add_import(f, &spec, imported, &local, false, false);
                local
            };
            let comma = if pair(&args, open) == Some(open + 1) { "" } else { ", " };
            let at = args[open].end;
            self.replace(f, at..at, format!("{name}{comma}"))?;
        }
        Ok(())
    }
}

fn comments(text: &str, mut start: usize) -> usize {
    loop {
        let prior = &text[..start];
        let tail = prior.trim_end();
        if prior[tail.len()..].matches('\n').count() > 1 {
            break;
        }
        let line = tail.rfind('\n').map_or(0, |i| i + 1);
        let from = if tail[line..].trim_start().starts_with("//") {
            line
        } else if tail.ends_with("*/")
            && let Some(i) = tail.rfind("/*")
        {
            i
        } else {
            break;
        };
        if tail[from..].contains("@license")
            || tail[from..].contains("@copyright")
            || tail[from..].contains("@ts-check")
            || tail[from..].starts_with("///")
        {
            break;
        }
        start = from;
    }
    start
}

impl Compiler<'_> {
    pub(super) fn unite(&mut self, file: FileId, index: usize, slots: &[u16]) -> Result<(), Blocker> {
        let p = self.base;
        let facts = &p.files[file];
        let machine = &facts.machines[index];
        let text = self.source(file)?;
        let fail = || Blocker::Unsupported(format!("unmapped state update in {} for {}", facts.path, machine.name));
        let group = machine.groups(p, file).into_iter().find(|g| g.slots == slots).ok_or_else(fail)?;
        let cubes = group.union(machine).ok_or_else(fail)?;
        let members: Vec<_> = slots.iter().map(|&i| &machine.slots[usize::from(i)]).collect();
        let nl = newline(text);
        let mut arms = Vec::new();
        for cube in cubes {
            let mut arm = group.variant(machine, &cube);
            let mut missing = Vec::new();
            for (s, value) in members.iter().zip(&cube) {
                if s.domain == SlotDomain::Nullable && *value == Some(0) && !arm.contains(&format!("{}?:", s.name)) {
                    missing.push(if machine.kind == MachineKind::ObjectType {
                        format!("{}?: never", s.name)
                    } else {
                        format!("{}: null", s.name)
                    });
                }
            }
            if !missing.is_empty() {
                let original = arm.strip_prefix('{').and_then(|a| a.strip_suffix('}')).ok_or_else(fail)?.trim();
                if !original.is_empty() {
                    missing.insert(0, original.into());
                }
                arm = format!("{{ {} }}", missing.join("; "));
            }
            arms.push(arm);
        }
        let union = arms.join(&format!("{nl}  | "));
        if machine.kind == MachineKind::ObjectType {
            let ty = facts.types.iter().find(|t| t.name == machine.name && t.span.contains(machine.span)).ok_or_else(fail)?;
            if !ty.extends.is_empty() || ty.fields.len() != ty.members.len() {
                return Err(fail());
            }
            let extra: Vec<_> = ty
                .fields
                .iter()
                .filter(|f| !members.iter().any(|s| s.name == f.name))
                .map(|f| text[range(f.span)].trim_end_matches([',', ';']))
                .collect();
            let union = if extra.is_empty() { union } else { format!("{{ {} }} & ({union})", extra.join("; ")) };
            let r = range(ty.span);
            if text[r.clone()].split_once('{').is_some_and(|(header, _)| header.contains('<')) {
                return Err(fail());
            }
            return self.replace(file, r, format!("type {} ={nl}  | {union}", ty.name));
        }
        if !matches!(machine.kind, MachineKind::Module | MachineKind::Closure) {
            return Err(fail());
        }
        let mut name = String::from("state");
        while text.contains(&name) {
            name.push_str("Value");
        }
        let ty = format!(
            "{}State",
            machine.name.chars().next().map(char::to_uppercase).into_iter().flatten().collect::<String>()
                + machine.name.get(1..).unwrap_or_default()
        );
        let scope = if machine.kind == MachineKind::Module { 0..text.len() } else { range(machine.span) };
        let t = tokens(text, scope);
        let mut found = BTreeSet::new();
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        let mut i = 0;
        while i < t.len() {
            let x = t[i];
            if !members.iter().any(|s| s.name == x.text) {
                i += 1;
                continue;
            }
            let prev = i.checked_sub(1).map(|k| t[k].text);
            let next = t.get(i + 1).map(|x| x.text);
            if matches!(prev, Some("." | "?.")) {
                i += 1;
                continue;
            }
            let decl = matches!(prev, Some("let" | "var"));
            if decl || next == Some("=") {
                let eq = (i + 1..t.len()).find(|&j| t[j].text == "=").ok_or_else(fail)?;
                let start = if decl { t[i - 1].start } else { x.start };
                let mut end = eq + 1;
                while end + 1 < t.len() && !matches!(t[end + 1].text, ";" | "}") && !text[t[end].end..t[end + 1].start].contains('\n') {
                    end += 1;
                }
                let rhs = &text[t[eq + 1].start..t[end].end];
                if rhs.contains(['(', '[', '{']) || members.iter().any(|s| s.name == rhs) {
                    return Err(fail());
                }
                if decl {
                    found.insert(x.text);
                }
                let last = if t.get(end + 1).is_some_and(|x| x.text == ";") { end + 1 } else { end };
                writes.push((start..t[last].end, decl, format!("{}: {rhs}", x.text)));
                i = last + 1;
            } else {
                let shorthand = matches!(prev, Some("{" | ",")) && matches!(next, Some("}" | ","));
                let key = if shorthand { format!("{}: ", x.text) } else { String::new() };
                reads.push((x.start..x.end, format!("{key}{name}.{}", x.text)));
                i += 1;
            }
        }
        if found.len() != members.len() || !writes.len().is_multiple_of(members.len()) {
            return Err(fail());
        }
        for (i, batch) in writes.chunks(members.len()).enumerate() {
            if !batch.iter().all(|w| w.1 == (i == 0))
                || !batch.windows(2).all(|w| text[w[0].0.end..w[1].0.start].trim().is_empty())
                || !members.iter().all(|s| batch.iter().any(|w| w.2.starts_with(&format!("{}:", s.name))))
            {
                return Err(fail());
            }
            let values = batch.iter().map(|w| w.2.as_str()).collect::<Vec<_>>().join(", ");
            let left = if i == 0 { format!("type {ty} ={nl}  | {union}{nl}let {name}: {ty}") } else { name.clone() };
            self.replace(file, batch[0].0.start..batch.last().unwrap().0.end, format!("{left} = {{ {values} }}"))?;
        }
        for (r, value) in reads {
            self.replace(file, r, value)?;
        }
        Ok(())
    }
}
