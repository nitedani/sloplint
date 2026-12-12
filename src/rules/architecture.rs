use crate::config::Config;
use crate::git::DiffScope;
use crate::ir::{Confidence, Diagnostic, Severity, Workspace};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

pub fn run(
    ws: &Workspace,
    cfg: &Config,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    if cfg.rule_enabled("module-cycle") {
        check_cycles(ws, diff, out);
    }
    if cfg.rule_enabled("tangle") {
        check_tangles(ws, diff, out);
    }
    if cfg.rule_enabled("field-leak") {
        check_field_leaks(ws, cfg, diff, out);
    }
    if cfg.rule_enabled("shallow-module") {
        check_shallow_modules(ws, cfg, diff, out);
    }
}

/// Tarjan strongly connected components over runtime (non-type-only) import edges.
fn check_cycles(ws: &Workspace, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    let nodes: Vec<&String> = ws.files.keys().collect();
    let idx_of: HashMap<&str, usize> = nodes
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); nodes.len()];
    for (u_name, edges) in &ws.runtime_edges {
        let Some(&u) = idx_of.get(u_name.as_str()) else {
            continue;
        };
        for (v_name, line) in edges {
            if let Some(&v) = idx_of.get(v_name.as_str())
                && u != v
            {
                adj[u].push((v, *line));
            }
        }
    }

    let mut state = Tarjan::new(nodes.len());
    for i in 0..nodes.len() {
        if state.index[i].is_none() {
            state.dfs(i, &adj);
        }
    }

    for mut scc in state.sccs {
        if scc.len() < 2 {
            continue;
        }
        scc.sort_unstable();
        let members: Vec<&str> = scc.iter().map(|&i| nodes[i].as_str()).collect();

        // In diff mode, only report cycles where a changed file added/edited an edge in the cycle.
        if let Some(d) = diff {
            let touched = scc.iter().any(|&u| {
                let u_file = nodes[u].as_str();
                d.touches_file(u_file)
                    && adj[u]
                        .iter()
                        .any(|&(v, line)| scc.contains(&v) && d.touches_line(u_file, line))
            });
            if !touched {
                continue;
            }
        }

        // Report on the first member (or first changed member in diff mode) with an edge into the cycle.
        let report_u = diff
            .and_then(|d| {
                scc.iter()
                    .copied()
                    .find(|&u| d.touches_file(nodes[u].as_str()))
            })
            .unwrap_or(scc[0]);
        let report_file = nodes[report_u].as_str();
        let line = adj[report_u]
            .iter()
            .find(|(v, _)| scc.contains(v))
            .map(|(_, l)| *l)
            .unwrap_or(1);

        let chain = members.join(" -> ");
        let fp = Diagnostic::make_fingerprint("module-cycle", report_file, &chain);
        out.push(Diagnostic {
            rule: "module-cycle",
            severity: Severity::Error,
            confidence: Confidence::High,
            file: report_file.to_string(),
            line,
            col: 1,
            message: format!("circular runtime import cycle ({} modules): {chain}", members.len()),
            help: "establish a one-way dependency hierarchy by extracting shared types/contracts into a lower leaf module or moving coordination upward".into(),
            notes: members.iter().map(|m| format!("cycle member: {m}")).collect(),
            fingerprint: fp,
        });
    }
}

struct Tarjan {
    cur: usize,
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
}

impl Tarjan {
    fn new(n: usize) -> Self {
        Self {
            cur: 0,
            index: vec![None; n],
            low: vec![0; n],
            on_stack: vec![false; n],
            stack: Vec::new(),
            sccs: Vec::new(),
        }
    }

    fn dfs(&mut self, v: usize, adj: &[Vec<(usize, usize)>]) {
        self.index[v] = Some(self.cur);
        self.low[v] = self.cur;
        self.cur += 1;
        self.stack.push(v);
        self.on_stack[v] = true;

        for &(w, _) in &adj[v] {
            if self.index[w].is_none() {
                self.dfs(w, adj);
                self.low[v] = self.low[v].min(self.low[w]);
            } else if self.on_stack[w] {
                self.low[v] = self.low[v].min(self.index[w].unwrap());
            }
        }

        if self.low[v] == self.index[v].unwrap() {
            let mut comp = Vec::new();
            while let Some(w) = self.stack.pop() {
                self.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            self.sccs.push(comp);
        }
    }
}

/// Detects directory-level parent/child mutual dependencies without a direct single-file cycle.
fn check_tangles(ws: &Workspace, diff: Option<&DiffScope>, out: &mut Vec<Diagnostic>) {
    // Map (dir_a, dir_b) -> first (file, line) edge.
    let mut dir_edges: BTreeMap<(String, String), (String, usize)> = BTreeMap::new();
    for (src, edges) in &ws.runtime_edges {
        if ws.files[src].is_test {
            continue;
        }
        let d_src = dir_of(src);
        for (dst, line) in edges {
            if ws.files.get(dst).is_some_and(|f| f.is_test) {
                continue;
            }
            let d_dst = dir_of(dst);
            if d_src != d_dst && !d_src.is_empty() && !d_dst.is_empty() {
                dir_edges
                    .entry((d_src.clone(), d_dst))
                    .or_insert_with(|| (src.clone(), *line));
            }
        }
    }

    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    for ((a, b), (file_ab, line_ab)) in &dir_edges {
        if let Some((file_ba, line_ba)) = dir_edges.get(&(b.clone(), a.clone())) {
            let pair = if a < b {
                (a.clone(), b.clone())
            } else {
                (b.clone(), a.clone())
            };
            if !seen.insert(pair.clone()) {
                continue;
            }
            // Only flag parent<->child tangles (one is a prefix of the other).
            let is_parent_child = a.starts_with(&format!("{b}/")) || b.starts_with(&format!("{a}/"));
            if !is_parent_child {
                continue;
            }
            if let Some(d) = diff
                && !d.touches_file(file_ab)
                && !d.touches_file(file_ba)
            {
                continue;
            }
            let (rep_file, rep_line) = if diff.is_some_and(|d| d.touches_file(file_ba)) {
                (file_ba, *line_ba)
            } else {
                (file_ab, *line_ab)
            };
            let fp = Diagnostic::make_fingerprint("tangle", &pair.0, &pair.1);
            out.push(Diagnostic {
                rule: "tangle",
                severity: Severity::Warn,
                confidence: Confidence::Medium,
                file: rep_file.clone(),
                line: rep_line,
                col: 1,
                message: format!("mutual directory dependency (tangle) between `{}` and `{}`", pair.0, pair.1),
                help: "a child module should not reach back into its parent; let the parent coordinate both or pass callbacks/data down".into(),
                notes: vec![
                    format!("{file_ab}:{line_ab} imports `{b}`"),
                    format!("{file_ba}:{line_ba} imports `{a}`"),
                ],
                fingerprint: fp,
            });
        }
    }
}

/// Detects private-convention `_field` accessed directly across >= N external modules.
fn check_field_leaks(
    ws: &Workspace,
    cfg: &Config,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    // field_name -> BTreeMap<file, Vec<line>>
    let mut accesses: BTreeMap<String, BTreeMap<String, Vec<usize>>> = BTreeMap::new();
    for (rel, f) in &ws.files {
        if f.is_test {
            continue;
        }
        for acc in &f.field_accesses {
            if acc.is_private_like {
                accesses
                    .entry(acc.field.clone())
                    .or_default()
                    .entry(rel.clone())
                    .or_default()
                    .push(acc.line);
            }
        }
    }

    for (field, by_file) in accesses {
        if by_file.len() < cfg.field_leak_min_modules {
            continue;
        }
        if let Some(d) = diff {
            let touched = by_file
                .iter()
                .any(|(f, lines)| d.touches_file(f) && lines.iter().any(|&l| d.touches_line(f, l)));
            if !touched {
                continue;
            }
        }
        let (rep_file, rep_lines) = diff
            .and_then(|d| {
                by_file
                    .iter()
                    .find(|(f, lines)| d.touches_file(f) && lines.iter().any(|&l| d.touches_line(f, l)))
            })
            .or_else(|| by_file.iter().next())
            .unwrap();
        let line = rep_lines[0];
        let notes: Vec<String> = by_file
            .iter()
            .take(5)
            .map(|(f, ls)| format!("{f}:{} accesses `.{field}`", ls[0]))
            .collect();
        let fp = Diagnostic::make_fingerprint("field-leak", rep_file, &field);
        out.push(Diagnostic {
            rule: "field-leak",
            severity: Severity::Warn,
            confidence: Confidence::Medium,
            file: rep_file.clone(),
            line,
            col: 1,
            message: format!(
                "internal field `.{field}` is read directly across {} modules",
                by_file.len()
            ),
            help: "hide internal representation behind a narrow method on the owning module/class".into(),
            notes,
            fingerprint: fp,
        });
    }
}

/// Flags internal modules that export many tiny pass-through functions instead of a deep interface.
fn check_shallow_modules(
    ws: &Workspace,
    cfg: &Config,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    for (rel, f) in &ws.files {
        if f.is_test || f.is_entry {
            continue;
        }
        if let Some(d) = diff
            && !d.touches_file(rel)
        {
            continue;
        }
        let exported_fns: Vec<&crate::ir::FnDecl> = f
            .functions
            .iter()
            .filter(|func| func.is_exported && !func.is_test)
            .collect();
        if exported_fns.len() < cfg.shallow_min_exports {
            continue;
        }
        let total_lines: usize = exported_fns.iter().map(|fn_| fn_.body_lines).sum();
        let avg_lines = total_lines / exported_fns.len();
        if avg_lines <= cfg.shallow_max_avg_lines {
            let line = exported_fns[0].line;
            let fp = Diagnostic::make_fingerprint("shallow-module", rel, "exports");
            out.push(Diagnostic {
                rule: "shallow-module",
                severity: Severity::Warn,
                confidence: Confidence::Medium,
                file: rel.clone(),
                line,
                col: 1,
                message: format!(
                    "shallow module: {} exported functions averaging {} lines each",
                    exported_fns.len(),
                    avg_lines
                ),
                help: "consolidate fragmented micro-helpers behind 1-3 deeper entrypoints (Ousterhout deep-module principle)".into(),
                notes: Vec::new(),
                fingerprint: fp,
            });
        }
    }
}

fn dir_of(rel: &str) -> String {
    Path::new(rel)
        .parent()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default()
}
