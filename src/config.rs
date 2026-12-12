use serde::Deserialize;
use std::collections::HashSet;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Deserialize)]
#[serde(default)]
pub struct Config {
    pub ignore_rules: HashSet<String>,
    pub only_rules: HashSet<String>,
    pub exclude_paths: Vec<String>,
    pub max_cognitive_warn: usize,
    pub max_cognitive_error: usize,
    pub max_nesting_warn: usize,
    pub max_nesting_error: usize,
    pub max_fn_lines: usize,
    pub clone_min_tokens: usize,
    pub clone_min_lines: usize,
    pub field_leak_min_modules: usize,
    pub shallow_min_exports: usize,
    pub shallow_max_avg_lines: usize,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            ignore_rules: HashSet::new(),
            only_rules: HashSet::new(),
            exclude_paths: vec![
                "node_modules".into(),
                "dist".into(),
                "build".into(),
                "target".into(),
                "vendor".into(),
                ".git".into(),
                ".next".into(),
                "coverage".into(),
                "fixtures".into(),
                "__fixtures__".into(),
            ],
            max_cognitive_warn: 25,
            max_cognitive_error: 40,
            max_nesting_warn: 4,
            max_nesting_error: 6,
            max_fn_lines: 180,
            clone_min_tokens: 70,
            clone_min_lines: 7,
            field_leak_min_modules: 2,
            shallow_min_exports: 6,
            shallow_max_avg_lines: 4,
        }
    }
}

impl Config {
    pub fn load(root: &Path) -> Result<Self, String> {
        let cfg_path = root.join(".sloplint.toml");
        if !cfg_path.is_file() {
            return Ok(Self::default());
        }
        let raw = fs::read_to_string(&cfg_path)
            .map_err(|e| format!("failed to read {}: {e}", cfg_path.display()))?;
        toml::from_str(&raw).map_err(|e| format!("invalid {}: {e}", cfg_path.display()))
    }

    pub fn rule_enabled(&self, rule: &str) -> bool {
        if self.ignore_rules.contains(rule) {
            return false;
        }
        self.only_rules.is_empty() || self.only_rules.contains(rule)
    }

    pub fn is_excluded(&self, rel_path: &str) -> bool {
        let norm = rel_path.replace('\\', "/");
        for pat in &self.exclude_paths {
            let p = pat.trim_matches('/');
            if p.is_empty() {
                continue;
            }
            if norm == p
                || norm.starts_with(&format!("{p}/"))
                || norm.contains(&format!("/{p}/"))
                || norm.ends_with(&format!("/{p}"))
            {
                return true;
            }
        }
        // Skip generated / minified artifacts by convention.
        norm.ends_with(".min.js")
            || norm.ends_with(".d.ts")
            || norm.ends_with(".generated.ts")
            || norm.ends_with(".pb.go")
    }
}

pub fn load_allowlist(path: &Path) -> Result<HashSet<String>, String> {
    if !path.is_file() {
        return Ok(HashSet::new());
    }
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read allowlist {}: {e}", path.display()))?;
    Ok(raw
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_string)
        .collect())
}

pub fn write_allowlist(path: &Path, fingerprints: &[String]) -> Result<(), String> {
    let mut sorted: Vec<&str> = fingerprints.iter().map(String::as_str).collect();
    sorted.sort_unstable();
    sorted.dedup();
    let mut out = String::from("# sloplint allowlist (one finding fingerprint per line)\n");
    for fp in sorted {
        out.push_str(fp);
        out.push('\n');
    }
    fs::write(path, out).map_err(|e| format!("failed to write allowlist {}: {e}", path.display()))
}
