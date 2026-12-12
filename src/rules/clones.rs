use crate::config::Config;
use crate::git::DiffScope;
use crate::ir::{Confidence, Diagnostic, Severity, Workspace};
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

const LOGIC_KEYWORDS: &[&str] = &[
    "if", "for", "while", "match", "switch", "return", "try", "catch", "except", "fn", "def",
    "function", "func", "let", "const", "var",
];

fn has_executable_logic(toks: &[crate::ir::NormToken]) -> bool {
    let kw_hits = toks
        .iter()
        .filter(|t| LOGIC_KEYWORDS.contains(&t.sym.as_str()))
        .count();
    let assign_or_stmt = toks
        .iter()
        .filter(|t| matches!(t.sym.as_str(), "=" | "+=" | "-=" | "return" | "if" | "for" | "while"))
        .count();
    kw_hits >= 2 && assign_or_stmt >= 2
}

/// Fast structural clone detection over normalized AST token streams (similar to `deslop-js` semantic mode).
/// Blinds identifiers (`$ID`) and literals (`$LIT`) to catch AI copy-paste "parallel-universe helpers".
pub fn run(
    ws: &Workspace,
    cfg: &Config,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    if !cfg.rule_enabled("duplicate-blocks") {
        return;
    }
    let window = cfg.clone_min_tokens.max(20);
    let min_lines = cfg.clone_min_lines.max(4);

    let files: Vec<&str> = ws
        .files
        .iter()
        .filter(|(_, f)| !f.is_test && f.tokens.len() >= window)
        .map(|(k, _)| k.as_str())
        .collect();

    let buckets = build_buckets(ws, &files, window);
    let mut reported_ranges: Vec<(usize, usize, usize, usize, usize, usize)> = Vec::new();

    for occs in buckets.values() {
        if occs.len() < 2 || occs.len() > 24 {
            continue;
        }
        check_bucket(
            ws,
            &files,
            occs,
            window,
            min_lines,
            diff,
            &mut reported_ranges,
            out,
        );
    }
}

fn build_buckets(ws: &Workspace, files: &[&str], window: usize) -> HashMap<u64, Vec<(usize, usize)>> {
    let mut buckets: HashMap<u64, Vec<(usize, usize)>> = HashMap::new();
    for (fi, &rel) in files.iter().enumerate() {
        let toks = &ws.files[rel].tokens;
        let mut i = 0usize;
        while i + window <= toks.len() {
            let slice = &toks[i..i + window];
            if has_executable_logic(slice) {
                buckets.entry(hash_slice(slice)).or_default().push((fi, i));
            }
            i += 4;
        }
    }
    buckets
}

#[allow(clippy::too_many_arguments)]
fn check_bucket(
    ws: &Workspace,
    files: &[&str],
    occs: &[(usize, usize)],
    window: usize,
    min_lines: usize,
    diff: Option<&DiffScope>,
    reported: &mut Vec<(usize, usize, usize, usize, usize, usize)>,
    out: &mut Vec<Diagnostic>,
) {
    for a_idx in 0..occs.len() {
        let (fa, ia) = occs[a_idx];
        let ta = &ws.files[files[fa]].tokens;
        for &(fb, ib) in &occs[a_idx + 1..] {
            if fa == fb && ib < ia + window {
                continue;
            }
            let tb = &ws.files[files[fb]].tokens;
            if !slices_eq(&ta[ia..ia + window], &tb[ib..ib + window]) {
                continue;
            }
            let (sa, ea, sb, eb) = extend_match(fa == fb, ta, ia, tb, ib, window);
            if !has_executable_logic(&ta[sa..ea]) {
                continue;
            }
            let (la1, la2) = (ta[sa].line, ta[ea - 1].line);
            let (lb1, lb2) = (tb[sb].line, tb[eb - 1].line);
            if la2.saturating_sub(la1) + 1 < min_lines || lb2.saturating_sub(lb1) + 1 < min_lines {
                continue;
            }
            // Skip overlapping reports on the same file pair.
            if reported.iter().any(|&(rfa, rla1, rla2, rfb, rlb1, rlb2)| {
                rfa == fa && rfb == fb && la1 <= rla2 && la2 >= rla1 && lb1 <= rlb2 && lb2 >= rlb1
            }) {
                continue;
            }
            reported.push((fa, la1, la2, fb, lb1, lb2));
            emit_clone(files[fa], la1, la2, files[fb], lb1, lb2, ea - sa, diff, out);
        }
    }
}

fn extend_match(
    same_file: bool,
    ta: &[crate::ir::NormToken],
    ia: usize,
    tb: &[crate::ir::NormToken],
    ib: usize,
    window: usize,
) -> (usize, usize, usize, usize) {
    let (mut sa, mut sb) = (ia, ib);
    while sa > 0 && sb > 0 && ta[sa - 1].sym == tb[sb - 1].sym {
        if same_file && sb - 1 < sa - 1 + window {
            break;
        }
        sa -= 1;
        sb -= 1;
    }
    let (mut ea, mut eb) = (ia + window, ib + window);
    while ea < ta.len() && eb < tb.len() && ta[ea].sym == tb[eb].sym {
        if same_file && sb < ea + 1 {
            break;
        }
        ea += 1;
        eb += 1;
    }
    (sa, ea, sb, eb)
}

#[allow(clippy::too_many_arguments)]
fn emit_clone(
    file_a: &str,
    la1: usize,
    la2: usize,
    file_b: &str,
    lb1: usize,
    lb2: usize,
    tok_count: usize,
    diff: Option<&DiffScope>,
    out: &mut Vec<Diagnostic>,
) {
    let (rep_file, rep_start, rep_end, other_file, other_start, other_end) = if let Some(d) = diff {
        let a_hit = d.touches_span(file_a, la1, la2);
        let b_hit = d.touches_span(file_b, lb1, lb2);
        if !a_hit && !b_hit {
            return;
        }
        if b_hit && !a_hit {
            (file_b, lb1, lb2, file_a, la1, la2)
        } else {
            (file_a, la1, la2, file_b, lb1, lb2)
        }
    } else {
        (file_a, la1, la2, file_b, lb1, lb2)
    };

    let fp = Diagnostic::make_fingerprint(
        "duplicate-blocks",
        rep_file,
        &format!("{other_file}:{other_start}:{tok_count}"),
    );
    out.push(Diagnostic {
        rule: "duplicate-blocks",
        severity: Severity::Error,
        confidence: Confidence::High,
        file: rep_file.to_string(),
        line: rep_start,
        col: 1,
        message: format!(
            "duplicated code block ({} lines, {} tokens) mirrors `{other_file}:{other_start}-{other_end}`",
            rep_end.saturating_sub(rep_start) + 1,
            tok_count
        ),
        help: "extract or extend a single shared helper instead of duplicating logic across parallel implementations".into(),
        notes: vec![format!("duplicate counterpart: {other_file}:{other_start}-{other_end}")],
        fingerprint: fp,
    });
}

fn hash_slice(toks: &[crate::ir::NormToken]) -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    for t in toks {
        t.sym.hash(&mut h);
    }
    h.finish()
}

fn slices_eq(a: &[crate::ir::NormToken], b: &[crate::ir::NormToken]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.sym == y.sym)
}
