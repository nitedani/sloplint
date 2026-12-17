//! The policy a run applies: `.slopzero.toml`, the allowlist and the rule filters, all validated.
//! In diff mode both files come from the base, so a PR cannot lower its own bar.

use crate::finding::RuleId;
use crate::front::PARSE_ERROR;
use crate::model::{Profile, RepoPath};
use crate::rules::{Priority, Rule};
use crate::snapshot::Snapshot;
use globset::{Glob, GlobSet, GlobSetBuilder};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Duration;

pub const CONFIG_FILE: &str = ".slopzero.toml";
pub const ALLOW_FILE: &str = ".slopzero.allow";

const BUILT_IN_EXCLUDES: &[&str] = &[
    "**/node_modules/**",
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

/// Output directories excluded only at repository root or directly under a `package.json`
/// directory, never when nested inside source trees like `src/node/vite/plugins/build/`.
const PACKAGE_OUTPUT_DIRS: &[&str] = &["dist", "build", "out"];

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct ConfigFile {
    #[serde(default)]
    strict: bool,
    fail_on: Option<FailOn>,
    budget: Option<String>,
    #[serde(default)]
    exclude: Vec<String>,
    #[serde(default)]
    rules: BTreeMap<String, RuleSetting>,
    #[serde(default)]
    roots: RootsConfig,
    /// `[[package]]` tables, applied in order to the files their `path` matches.
    #[serde(default, rename = "package")]
    packages: Vec<PackageConfig>,
    /// `[[layer]]` tables, from the top layer down.
    #[serde(default, rename = "layer")]
    layers: Vec<LayerConfig>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LayerConfig {
    name: String,
    paths: Vec<String>,
}

/// A `[[layer]]`: a layer may import the layers listed after it, never one listed before it.
#[derive(Clone)]
pub struct Layer {
    pub name: String,
    paths: GlobSet,
}

impl Layer {
    pub fn contains(&self, path: &RepoPath) -> bool {
        self.paths.is_match(path.as_str())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PackageConfig {
    path: String,
    profile: Option<Profile>,
    #[serde(default)]
    rules: BTreeMap<String, RuleSetting>,
}

/// The lowest priority that makes the exit code 1, or `none`.
#[derive(Clone, Copy, Debug, PartialEq, Deserialize, clap::ValueEnum)]
#[serde(rename_all = "lowercase")]
pub enum FailOn {
    #[serde(alias = "error")]
    #[value(alias = "error")]
    P1,
    P2,
    P3,
    #[serde(alias = "warn")]
    #[value(alias = "warn")]
    P4,
    None,
}

impl FailOn {
    pub fn threshold(self) -> Option<Priority> {
        match self {
            FailOn::P1 => Some(Priority::P1),
            FailOn::P2 => Some(Priority::P2),
            FailOn::P3 => Some(Priority::P3),
            FailOn::P4 => Some(Priority::P4),
            FailOn::None => None,
        }
    }
}

/// `"off"`, `"on"`, `"p2"`, or `{ priority = "p2", max = 20 }` for a rule with a limit.
#[derive(Deserialize)]
#[serde(untagged)]
enum RuleSetting {
    Switch(Switch),
    Priority(Priority),
    Table(RuleTable),
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Switch {
    Off,
    On,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RuleTable {
    priority: Option<Priority>,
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

/// A `[rules]` table, validated.
#[derive(Default)]
struct RuleSettings {
    /// `None` for a rule turned off.
    priorities: BTreeMap<RuleId, Option<Priority>>,
    max: BTreeMap<RuleId, u32>,
}

/// A `[[package]]` table, compiled.
struct PackagePolicy {
    /// The `path` glob, and everything under it.
    path: GlobSet,
    profile: Option<Profile>,
    rules: RuleSettings,
}

pub struct Policy {
    exclude: GlobSet,
    rules: RuleSettings,
    packages: Vec<PackagePolicy>,
    only: BTreeSet<RuleId>,
    ignore: BTreeSet<RuleId>,
    /// `--strict` or `strict = true`: fail on every priority and tighten the limits that have a strict value.
    pub strict: bool,
    pub fail_on: Option<FailOn>,
    /// Optional `budget` from `.slopzero.toml`; `Some(None)` means `budget = "none"`.
    pub budget: Option<Option<Duration>>,
    pub entries: GlobSet,
    pub layers: Vec<Layer>,
    pub allow: BTreeSet<String>,
    /// A hash of everything above, so a report says which policy produced it.
    pub digest: u64,
}

impl Policy {
    pub fn load(snapshot: &Snapshot, filters: &Filters) -> Result<Policy, String> {
        if let Some(reason) = snapshot.control_error(&RepoPath::new(CONFIG_FILE)) {
            return Err(format!("invalid {CONFIG_FILE}: {reason}"));
        }
        if let Some(reason) = snapshot.control_error(&RepoPath::new(ALLOW_FILE)).filter(|_| filters.allow.is_none()) {
            return Err(format!("invalid {ALLOW_FILE}: {reason}"));
        }
        let config_text = snapshot.text(&RepoPath::new(CONFIG_FILE)).map_or("", |t| t);
        let config: ConfigFile = toml::from_str(config_text).map_err(|e| format!("invalid {CONFIG_FILE}: {e}"))?;
        let budget = config
            .budget
            .as_deref()
            .map(|raw| crate::plan::budget::parse_budget(raw).map_err(|e| format!("invalid {CONFIG_FILE}: budget: {e}")))
            .transpose()?;
        let rules = rule_settings(&config.rules, "[rules]")?;
        let mut packages = Vec::new();
        for (i, package) in config.packages.into_iter().enumerate() {
            let at = format!("[[package]] {}", i + 1);
            let rules = rule_settings(&package.rules, &at)?;
            let path = glob_set(&[package.path.clone(), format!("{}/**", package.path)], &format!("{at} path"))?;
            packages.push(PackagePolicy { path, profile: package.profile, rules });
        }
        let mut layers: Vec<Layer> = Vec::new();
        for (i, layer) in config.layers.into_iter().enumerate() {
            let at = format!("[[layer]] {}", i + 1);
            if layer.paths.is_empty() || layers.iter().any(|l| l.name == layer.name) {
                return Err(format!("{CONFIG_FILE} {at}: a layer needs a unique `name` and at least one path"));
            }
            let globs: Vec<String> = layer.paths.iter().flat_map(|p| [p.clone(), format!("{p}/**")]).collect();
            layers.push(Layer { name: layer.name, paths: glob_set(&globs, &format!("{at} paths"))? });
        }
        let mut package_output_excludes = Vec::new();
        for dir in PACKAGE_OUTPUT_DIRS {
            package_output_excludes.push(format!("{dir}/**"));
        }
        for path in snapshot.paths() {
            if path.file_name() == "package.json"
                && let Some((parent, _)) = path.as_str().rsplit_once('/')
            {
                for dir in PACKAGE_OUTPUT_DIRS {
                    package_output_excludes.push(format!("{parent}/{dir}/**"));
                }
            }
        }
        let excludes: Vec<String> =
            BUILT_IN_EXCLUDES.iter().map(|p| p.to_string()).chain(package_output_excludes).chain(config.exclude).collect();
        let exclude = glob_set(&excludes, "exclude")?;
        let entries = glob_set(&config.roots.entries, "[roots] entries")?;
        let only = rule_set(filters.only, "--only")?;
        let ignore = rule_set(filters.ignore, "--ignore")?;
        if ignore.iter().any(|r| is_parse_error(*r)) {
            return Err(format!("`{}` cannot be ignored", PARSE_ERROR.id));
        }
        let allow_text = match filters.allow {
            Some(path) => std::fs::read_to_string(path).map_err(|e| format!("cannot read allowlist {}: {e}", path.display()))?,
            None => snapshot.text(&RepoPath::new(ALLOW_FILE)).map_or_else(String::new, |t| t.to_string()),
        };
        let allow = allow_text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).map(String::from).collect();
        let mut only_names: Vec<&str> = only.iter().map(|r| r.name()).collect();
        only_names.sort_unstable();
        let mut ignore_names: Vec<&str> = ignore.iter().map(|r| r.name()).collect();
        ignore_names.sort_unstable();
        let only_key = only_names.join(",");
        let ignore_key = ignore_names.join(",");
        let mut digest = xxhash_rust::xxh3::Xxh3::new();
        let strict = filters.strict || config.strict;
        for part in [config_text, &allow_text, &only_key, &ignore_key, &strict.to_string()] {
            digest.update(part.as_bytes());
            digest.update(&[0]);
        }
        let fail_on = config.fail_on;
        Ok(Policy { exclude, rules, packages, only, ignore, strict, fail_on, budget, entries, layers, allow, digest: digest.digest() })
    }

    /// The priority of `rule` at `path`, in a package of `profile` unless a `[[package]]` says
    /// otherwise; `None` where the rule is off.
    pub fn priority(&self, rule: RuleId, path: &RepoPath, profile: Profile) -> Option<Priority> {
        let filtered = (!self.only.is_empty() && !self.only.contains(&rule)) || self.ignore.contains(&rule);
        if filtered && !is_parse_error(rule) {
            return None;
        }
        let configured = self.packages_of(path).rev().find_map(|p| p.rules.priorities.get(&rule));
        if let Some(priority) = configured.or(self.rules.priorities.get(&rule)) {
            return *priority;
        }
        let profile = self.packages_of(path).rev().find_map(|p| p.profile).unwrap_or(profile);
        let rule = rule.rule();
        rule.profile.is_none_or(|only| only == profile).then_some(rule.priority)
    }

    /// The limit of a rule that has one at `path`: the config's `max`, else the rule's default.
    pub fn max(&self, rule: &'static Rule, path: &RepoPath) -> u32 {
        let default = rule.max.expect("only rules with a limit ask for it");
        let rule = RuleId::of(rule);
        let configured = self.packages_of(path).rev().find_map(|p| p.rules.max.get(&rule));
        configured.or(self.rules.max.get(&rule)).copied().unwrap_or(default)
    }

    /// The local checks consult only strictness and the limits effective at their file.
    pub(crate) fn limits(&self, path: &RepoPath) -> BTreeMap<RuleId, u32> {
        let mut limits = self.rules.max.clone();
        for package in self.packages_of(path) {
            limits.extend(&package.rules.max);
        }
        limits
    }

    fn packages_of(&self, path: &RepoPath) -> impl DoubleEndedIterator<Item = &PackagePolicy> {
        self.packages.iter().filter(|p| p.path.is_match(path.as_str()))
    }

    pub fn is_excluded(&self, path: &RepoPath) -> bool {
        self.exclude.is_match(path.as_str())
    }

    /// Only cap the auto-fix combined patch by `pr-oversized` when the caller explicitly asked
    /// for `pr-oversized` via `--only`; normal whole-repo runs include every compatible verified
    /// fix in the final patch.
    pub fn enforce_pr_size_on_plan(&self) -> bool {
        self.only.contains(&RuleId::of(&crate::rules::pr_oversized::RULE))
    }
}

fn is_parse_error(rule: RuleId) -> bool {
    std::ptr::eq(rule.rule(), &PARSE_ERROR)
}

/// A `[rules]` table: each rule's priority and limit.
fn rule_settings(rules: &BTreeMap<String, RuleSetting>, at: &str) -> Result<RuleSettings, String> {
    let mut settings = RuleSettings::default();
    for (id, setting) in rules {
        let rule = RuleId::parse(id).ok_or_else(|| format!("{CONFIG_FILE} {at}: `{id}` is not a slopzero rule"))?;
        let (priority, limit) = match setting {
            RuleSetting::Switch(Switch::Off) => (Some(None), None),
            RuleSetting::Switch(Switch::On) => (Some(Some(rule.rule().priority)), None),
            RuleSetting::Priority(priority) => (Some(Some(*priority)), None),
            RuleSetting::Table(table) => (table.priority.map(Some), table.max),
        };
        if priority == Some(None) && is_parse_error(rule) {
            return Err(format!("{CONFIG_FILE} {at}: `{id}` cannot be turned off"));
        }
        if limit.is_some() && rule.rule().max.is_none() {
            return Err(format!("{CONFIG_FILE} {at}: `{id}` takes no `max`"));
        }
        settings.priorities.extend(priority.map(|p| (rule, p)));
        settings.max.extend(limit.map(|m| (rule, m)));
    }
    Ok(settings)
}

fn glob_set(patterns: &[String], at: &str) -> Result<GlobSet, String> {
    let mut set = GlobSetBuilder::new();
    for pattern in patterns {
        set.add(Glob::new(pattern).map_err(|e| format!("{CONFIG_FILE} {at}: bad glob `{pattern}`: {e}"))?);
    }
    set.build().map_err(|e| format!("{CONFIG_FILE} {at}: {e}"))
}

fn rule_set(ids: &[String], flag: &str) -> Result<BTreeSet<RuleId>, String> {
    ids.iter()
        .filter(|id| !id.is_empty())
        .map(|id| RuleId::parse(id).ok_or_else(|| format!("{flag}: `{id}` is not a slopzero rule")))
        .collect()
}

/// Writes exactly `keys`, sorted, so entries for fixed findings disappear.
pub fn write_allowlist(path: &Path, keys: &BTreeSet<String>) -> Result<(), String> {
    let mut out = String::from("# slopzero allowlist: one finding key per line\n");
    for key in keys {
        out.push_str(key);
        out.push('\n');
    }
    std::fs::write(path, out).map_err(|e| format!("cannot write allowlist {}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::{Filters, Policy};
    use crate::finding::RuleId;
    use crate::model::{Profile, RepoPath};
    use crate::rules::Priority;
    use crate::snapshot::Snapshot;

    fn policy(config: &str) -> Result<Policy, String> {
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        Policy::load(&Snapshot::from_texts(&[(".slopzero.toml", config)]), &filters)
    }

    fn priority(policy: &Policy, rule: &str, path: &str) -> Option<Priority> {
        policy.priority(RuleId::parse(rule).unwrap(), &RepoPath::new(path), Profile::App)
    }

    #[test]
    fn packages_apply_in_order() {
        let policy = policy(
            r#"
[rules]
"silent-guard" = "p3"

[[package]]
path = "packages/lib"
profile = "library"

[[package]]
path = "packages/lib/legacy/**"
rules = { "silent-guard" = "off" }

[[package]]
path = "packages/**"
rules = { "long-comment" = { max = 5 } }

[[package]]
path = "packages/lib/legacy/keep.ts"
rules = { "silent-guard" = { priority = "p1" } }

[[package]]
path = "apps/web"
rules = { "monkey-patch" = "on" }
"#,
        )
        .unwrap();
        assert_eq!(priority(&policy, "monkey-patch", "src/a.ts"), None);
        assert_eq!(priority(&policy, "monkey-patch", "packages/lib/src/a.ts"), Some(Priority::P2));
        assert_eq!(priority(&policy, "monkey-patch", "apps/web/a.ts"), Some(Priority::P2));
        assert_eq!(priority(&policy, "silent-guard", "src/a.ts"), Some(Priority::P3));
        assert_eq!(priority(&policy, "silent-guard", "packages/lib/legacy/a.ts"), None);
        assert_eq!(priority(&policy, "silent-guard", "packages/lib/legacy/keep.ts"), Some(Priority::P1));
        let long_comment = RuleId::parse("long-comment").unwrap().rule();
        assert_eq!(policy.max(long_comment, &RepoPath::new("packages/lib/src/a.ts")), 5);
        assert_eq!(policy.max(long_comment, &RepoPath::new("src/a.ts")), long_comment.max.unwrap());
    }

    #[test]
    fn invalid_config_and_packages_are_rejected() {
        for config in [
            "[policy]\nno_console_log = true\n",
            "[[package]]\nprofile = \"app\"\n",
            "[[package]]\npath = \"a\"\nprofile = \"service\"\n",
            "[[package]]\npath = \"a\"\ntypo = 1\n",
            "[[package]]\npath = \"a\"\nrules = { \"no-such-rule\" = \"p2\" }\n",
            "[rules]\n\"silent-guard\" = \"warn\"\n",
            "[rules]\n\"silent-guard\" = \"error\"\n",
            "[rules]\n\"silent-guard\" = { level = \"p2\" }\n",
            "[rules]\n\"silent-guard\" = \"P5\"\n",
            "budget = \"abc\"\n",
            "[[package]]\npath = \"a\"\npolicy = { no_console_log = true }\n",
            "[[package]]\npath = \"[\"\n",
            "[[layer]]\nname = \"ui\"\npaths = []\n",
            "[[layer]]\nname = \"ui\"\npaths = [\"a\"]\n[[layer]]\nname = \"ui\"\npaths = [\"b\"]\n",
            "[[layer]]\nname = \"ui\"\npaths = [\"[\"]\n",
            "[[layer]]\npaths = [\"a\"]\n",
        ] {
            assert!(policy(config).is_err(), "{config}");
        }
    }

    #[test]
    fn config_accepts_fail_on_aliases_budget_and_canonical_digest() {
        let p_err = policy("fail_on = \"error\"\nbudget = \"60s\"\n").unwrap();
        assert_eq!(p_err.fail_on, Some(super::FailOn::P1));
        assert_eq!(p_err.budget, Some(Some(std::time::Duration::from_secs(60))));

        let p_warn = policy("fail_on = \"warn\"\nbudget = \"none\"\n").unwrap();
        assert_eq!(p_warn.fail_on, Some(super::FailOn::P4));
        assert_eq!(p_warn.budget, Some(None));

        let snap = Snapshot::from_texts(&[]);
        let a = Policy::load(
            &snap,
            &Filters { strict: false, only: &["loose-equality".into(), "floating-promise".into()], ignore: &[], allow: None },
        )
        .unwrap();
        let b = Policy::load(
            &snap,
            &Filters { strict: false, only: &["floating-promise".into(), "loose-equality".into()], ignore: &[], allow: None },
        )
        .unwrap();
        assert_eq!(a.digest, b.digest);
    }

    #[test]
    fn nested_source_build_directories_are_not_excluded() {
        let snap = Snapshot::from_texts(&[
            ("package.json", r#"{ "name": "root", "private": true }"#),
            ("packages/vike/package.json", r#"{ "name": "vike" }"#),
        ]);
        let p = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        assert!(!p.is_excluded(&RepoPath::new("packages/vike/src/node/vite/plugins/build/pluginBuildApp.ts")));
        assert!(!p.is_excluded(&RepoPath::new("src/build/index.ts")));
        assert!(!p.is_excluded(&RepoPath::new("src/out/format.ts")));
        assert!(p.is_excluded(&RepoPath::new("dist/index.js")));
        assert!(p.is_excluded(&RepoPath::new("build/index.js")));
        assert!(p.is_excluded(&RepoPath::new("packages/vike/dist/index.js")));
        assert!(p.is_excluded(&RepoPath::new("packages/vike/build/index.js")));
        assert!(p.is_excluded(&RepoPath::new("packages/vike/out/index.js")));
    }
}
