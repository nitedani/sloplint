mod config;
mod format;
mod git;
mod ir;
mod lang;
mod rules;

use clap::{Parser, ValueEnum};
use config::{Config, load_allowlist, write_allowlist};
use git::DiffScope;
use ir::Severity;
use std::collections::HashSet;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum OutputFormat {
    Text,
    Json,
    Sarif,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
enum FailOn {
    Error,
    Warn,
    None,
}

#[derive(Debug, Parser)]
#[command(
    name = "sloplint",
    version,
    about = "Fast multi-language anti-slop structural linter for PRs and workspaces"
)]
struct Cli {
    /// Directory to scan (defaults to current directory)
    #[arg(default_value = ".")]
    path: PathBuf,

    /// Only report issues introduced in git diff against `<base>` (e.g. `origin/main` or `main..HEAD`)
    #[arg(long, alias = "base")]
    diff: Option<String>,

    /// Output format
    #[arg(long, value_enum, default_value_t = OutputFormat::Text)]
    format: OutputFormat,

    /// Minimum severity that causes a non-zero exit code
    #[arg(long, value_enum, default_value_t = FailOn::Error)]
    fail_on: FailOn,

    /// Shorthand for `--fail-on warn`
    #[arg(long)]
    strict: bool,

    /// Comma-separated rule IDs to ignore (repeatable)
    #[arg(long, value_delimiter = ',')]
    ignore: Vec<String>,

    /// Comma-separated rule IDs to run exclusively (repeatable)
    #[arg(long, value_delimiter = ',')]
    only: Vec<String>,

    /// Comma-separated languages to include: ts, js, py, rs, go
    #[arg(long, value_delimiter = ',')]
    lang: Vec<String>,

    /// Path to an allowlist file of muted fingerprints
    #[arg(long)]
    allow: Option<PathBuf>,

    /// Write current finding fingerprints into an allowlist file and exit 0
    #[arg(long)]
    update_allow: Option<PathBuf>,

    /// Print all built-in rules and exit
    #[arg(long)]
    list_rules: bool,
}

fn main() -> ExitCode {
    let cli = Cli::parse();

    if cli.list_rules {
        for r in rules::ALL_RULES {
            let sev = match r.default_severity {
                Severity::Error => "error",
                Severity::Warn => "warn ",
            };
            println!("{:<18} [{sev}] ({:<13}) {}", r.id, r.source, r.summary);
        }
        return ExitCode::SUCCESS;
    }

    let mut cfg = match Config::load(&cli.path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("sloplint: {e}");
            return ExitCode::from(2);
        }
    };
    for r in cli.ignore {
        if !r.is_empty() {
            cfg.ignore_rules.insert(r);
        }
    }
    for r in cli.only {
        if !r.is_empty() {
            cfg.only_rules.insert(r);
        }
    }

    let lang_filter: Option<HashSet<String>> = if cli.lang.is_empty() {
        None
    } else {
        Some(
            cli.lang
                .iter()
                .map(|l| match l.to_ascii_lowercase().as_str() {
                    "typescript" | "tsx" | "ts" => "ts".into(),
                    "javascript" | "jsx" | "js" => "js".into(),
                    "python" | "py" => "py".into(),
                    "rust" | "rs" => "rs".into(),
                    "golang" | "go" => "go".into(),
                    other => other.into(),
                })
                .collect(),
        )
    };

    let diff_scope = match cli.diff.as_deref() {
        Some(base) => match DiffScope::from_git(&cli.path, base) {
            Ok(s) => Some(s),
            Err(e) => {
                eprintln!("sloplint: {e}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let default_allow = cli.path.join(".sloplint.allow");
    let allow_path = cli.allow.as_deref().or_else(|| {
        if default_allow.is_file() {
            Some(default_allow.as_path())
        } else {
            None
        }
    });
    let allow = match allow_path {
        Some(p) => match load_allowlist(p) {
            Ok(a) => a,
            Err(e) => {
                eprintln!("sloplint: {e}");
                return ExitCode::from(2);
            }
        },
        None => HashSet::new(),
    };

    let ws = match lang::parse_workspace(&cli.path, &cfg, lang_filter.as_ref()) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("sloplint: {e}");
            return ExitCode::from(2);
        }
    };

    let diags = rules::run_all(&ws, &cfg, diff_scope.as_ref(), &allow);

    if let Some(target) = &cli.update_allow {
        let mut all_fps: Vec<String> = allow.into_iter().collect();
        all_fps.extend(diags.iter().map(|d| d.fingerprint.clone()));
        if let Err(e) = write_allowlist(target, &all_fps) {
            eprintln!("sloplint: {e}");
            return ExitCode::from(2);
        }
        println!("sloplint: wrote {} fingerprints to {}", all_fps.len(), target.display());
        return ExitCode::SUCCESS;
    }

    let rendered = match cli.format {
        OutputFormat::Text => format::render_text(&diags, &ws),
        OutputFormat::Json => format::render_json(&diags, &ws),
        OutputFormat::Sarif => format::render_sarif(&diags),
    };
    print!("{rendered}");

    let effective_fail = if cli.strict { FailOn::Warn } else { cli.fail_on };
    let failed = match effective_fail {
        FailOn::None => false,
        FailOn::Error => diags.iter().any(|d| d.severity == Severity::Error),
        FailOn::Warn => !diags.is_empty(),
    };
    if failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
