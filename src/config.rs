//! The policy a run applies: `.sloplint.toml`, the allowlist and the rule filters, all validated.
//! In diff mode both files come from the base, so a PR cannot lower its own bar.

use crate::finding::{Level, RuleId};
use crate::front::PARSE_ERROR;
use crate::rules::Rule;
use crate::model::{Profile, RepoPath};
use crate::snapshot::Snapshot;
use globset::{Glob, GlobSet, GlobSetBuilder};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const CONFIG_FILE: &str = ".sloplint.toml";
pub const ALLOW_FILE: &str = ".sloplint.allow";

const BUILT_IN_EXCLUDES: &[&str] = &[
    "**/node_modules/**",
    "**/dist/**",
    "**/build/**",
    "**/out/**",
    "**/target/**",
    "**/coverage/**",
    "**/.next/**",
    "**/.nuxt/**",
    "**/.output/**",
    "**/.svelte-kit/**",
    "**/.turbo/**",
    "**/.vercel/**",
    "**/.cache/**",
    "**/storybook-static/**",
    "**/*.min.js",
];

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct ConfigFile {
    #[serde(default)]
    strict: bool,
    #[serde(default)]
    exclude: Vec<String>,
    #[serde(default)]
    rules: BTreeMap<String, RuleSetting>,
    #[serde(default)]
    roots: RootsConfig,
}

/// `"warn"`, or `{ level = "warn", max = 20 }` for a rule with a limit.
#[derive(Deserialize)]
#[serde(untagged)]
enum RuleSetting {
    Level(Level),
    Table(RuleTable),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RuleTable {
    level: Option<Level>,
    max: Option<u32>,
}

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct RootsConfig {
    /// Globs of files something outside the repository loads, all of whose exports count as used.
    #[serde(default)]
    entries: Vec<String>,
}

/// The rule filters given on the command line.
pub struct Filters<'a> {
    /// `--strict`.
    pub strict: bool,
    pub only: &'a [String],
    pub ignore: &'a [String],
    pub allow: Option<&'a Path>,
}

pub struct Policy {
    exclude: GlobSet,
    levels: BTreeMap<RuleId, Level>,
    max: BTreeMap<RuleId, u32>,
    only: BTreeSet<RuleId>,
    ignore: BTreeSet<RuleId>,
    /// `--strict` or `strict = true`: fail on warnings and tighten the limits that have a strict value.
    pub strict: bool,
    pub entries: GlobSet,
    pub allow: BTreeSet<String>,
    /// A hash of everything above, so a report says which policy produced it.
    pub digest: u64,
}

impl Policy {
    pub fn load(snapshot: &Snapshot, filters: &Filters) -> Result<Policy, String> {
        let config_text = snapshot.text(&RepoPath::new(CONFIG_FILE)).map_or("", |t| t);
        let config: ConfigFile = toml::from_str(config_text).map_err(|e| format!("invalid {CONFIG_FILE}: {e}"))?;
        let mut levels = BTreeMap::new();
        let mut max = BTreeMap::new();
        for (id, setting) in &config.rules {
            let rule = RuleId::parse(id).ok_or_else(|| format!("{CONFIG_FILE}: `{id}` is not a sloplint rule"))?;
            let (level, limit) = match setting {
                RuleSetting::Level(level) => (Some(*level), None),
                RuleSetting::Table(table) => (table.level, table.max),
            };
            if level == Some(Level::Off) && is_parse_error(rule) {
                return Err(format!("{CONFIG_FILE}: `{id}` cannot be turned off"));
            }
            if limit.is_some() && rule.rule().max.is_none() {
                return Err(format!("{CONFIG_FILE}: `{id}` takes no `max`"));
            }
            levels.extend(level.map(|l| (rule, l)));
            max.extend(limit.map(|m| (rule, m)));
        }
        let mut exclude = GlobSetBuilder::new();
        for pattern in BUILT_IN_EXCLUDES.iter().copied().chain(config.exclude.iter().map(String::as_str)) {
            exclude.add(Glob::new(pattern).map_err(|e| format!("{CONFIG_FILE}: bad exclude `{pattern}`: {e}"))?);
        }
        let exclude = exclude.build().map_err(|e| format!("{CONFIG_FILE}: {e}"))?;
        let mut entries = GlobSetBuilder::new();
        for pattern in &config.roots.entries {
            entries.add(Glob::new(pattern).map_err(|e| format!("{CONFIG_FILE}: bad root entry `{pattern}`: {e}"))?);
        }
        let entries = entries.build().map_err(|e| format!("{CONFIG_FILE}: {e}"))?;
        let only = rule_set(filters.only, "--only")?;
        let ignore = rule_set(filters.ignore, "--ignore")?;
        if ignore.iter().any(|r| is_parse_error(*r)) {
            return Err(format!("`{}` cannot be ignored", PARSE_ERROR.id));
        }
        let allow_text = match filters.allow {
            Some(path) => std::fs::read_to_string(path).map_err(|e| format!("cannot read allowlist {}: {e}", path.display()))?,
            None => snapshot.text(&RepoPath::new(ALLOW_FILE)).map_or_else(String::new, |t| t.to_string()),
        };
        let allow = allow_text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(String::from)
            .collect();
        let mut digest = xxhash_rust::xxh3::Xxh3::new();
        let strict = filters.strict || config.strict;
        for part in [config_text, &allow_text, &filters.only.join(","), &filters.ignore.join(","), &strict.to_string()] {
            digest.update(part.as_bytes());
            digest.update(&[0]);
        }
        Ok(Policy {
            exclude,
            levels,
            max,
            only,
            ignore,
            strict,
            entries,
            allow,
            digest: digest.digest(),
        })
    }

    /// The level of `rule` in a package of `profile`.
    pub fn level(&self, rule: RuleId, profile: Profile) -> Level {
        let filtered = (!self.only.is_empty() && !self.only.contains(&rule)) || self.ignore.contains(&rule);
        if filtered && !is_parse_error(rule) {
            return Level::Off;
        }
        self.levels.get(&rule).copied().unwrap_or(rule.rule().default[profile as usize])
    }

    /// The limit of a rule that has one: the config's `max`, else the rule's default.
    pub fn max(&self, rule: &'static Rule) -> u32 {
        let default = rule.max.expect("only rules with a limit ask for it");
        self.max.get(&RuleId::of(rule)).copied().unwrap_or(default)
    }

    pub fn is_excluded(&self, path: &RepoPath) -> bool {
        self.exclude.is_match(path.as_str())
    }
}

fn is_parse_error(rule: RuleId) -> bool {
    std::ptr::eq(rule.rule(), &PARSE_ERROR)
}

fn rule_set(ids: &[String], flag: &str) -> Result<BTreeSet<RuleId>, String> {
    ids.iter()
        .filter(|id| !id.is_empty())
        .map(|id| RuleId::parse(id).ok_or_else(|| format!("{flag}: `{id}` is not a sloplint rule")))
        .collect()
}

/// Writes exactly `keys`, sorted, so entries for fixed findings disappear.
pub fn write_allowlist(path: &Path, keys: &BTreeSet<String>) -> Result<(), String> {
    let mut out = String::from("# sloplint allowlist: one finding key per line\n");
    for key in keys {
        out.push_str(key);
        out.push('\n');
    }
    std::fs::write(path, out).map_err(|e| format!("cannot write allowlist {}: {e}", path.display()))
}
