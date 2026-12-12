use crate::ir::{Diagnostic, Severity, Workspace};
use serde_json::json;

pub fn render_text(diags: &[Diagnostic], ws: &Workspace) -> String {
    if diags.is_empty() {
        return format!("sloplint: 0 issues across {} files\n", ws.files.len());
    }
    let mut out = String::new();
    let mut errors = 0usize;
    let mut warns = 0usize;

    for d in diags {
        let sev = match d.severity {
            Severity::Error => {
                errors += 1;
                "error"
            }
            Severity::Warn => {
                warns += 1;
                "warning"
            }
        };
        out.push_str(&format!("{sev}[{}]: {}\n", d.rule, d.message));
        out.push_str(&format!("  --> {}:{}:{}\n", d.file, d.line, d.col));
        if let Some(file) = ws.files.get(&d.file)
            && let Some(src_line) = file.line_text(d.line)
        {
            out.push_str(&format!("  {:>4} | {}\n", d.line, src_line));
        }
        for note in &d.notes {
            out.push_str(&format!("   = note: {note}\n"));
        }
        out.push_str(&format!("   = help: {}\n\n", d.help));
    }
    out.push_str(&format!(
        "sloplint: {errors} error(s), {warns} warning(s) across {} files\n",
        ws.files.len()
    ));
    out
}

pub fn render_json(diags: &[Diagnostic], ws: &Workspace) -> String {
    let errors = diags.iter().filter(|d| d.severity == Severity::Error).count();
    let warnings = diags.len() - errors;
    let payload = json!({
        "files_scanned": ws.files.len(),
        "errors": errors,
        "warnings": warnings,
        "diagnostics": diags,
    });
    serde_json::to_string_pretty(&payload).unwrap_or_else(|_| "{}".into()) + "\n"
}

pub fn render_sarif(diags: &[Diagnostic]) -> String {
    let results: Vec<serde_json::Value> = diags
        .iter()
        .map(|d| {
            json!({
                "ruleId": d.rule,
                "level": match d.severity {
                    Severity::Error => "error",
                    Severity::Warn => "warning",
                },
                "message": { "text": format!("{} ({})", d.message, d.help) },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": d.file },
                        "region": { "startLine": d.line, "startColumn": d.col }
                    }
                }]
            })
        })
        .collect();
    let sarif = json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "sloplint",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/nitedani/sloplint"
                }
            },
            "results": results
        }]
    });
    serde_json::to_string_pretty(&sarif).unwrap_or_else(|_| "{}".into()) + "\n"
}
