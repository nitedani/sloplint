//! The policy a run applies: `.zeroslop.toml`, the allowlist and the rule filters, all validated.
//! In diff mode both files come from the base, so a PR cannot lower its own bar.

use crate::finding::{Level, RuleId};
use crate::front::PARSE_ERROR;
use crate::model::{Profile, RepoPath};
use crate::rules::Rule;
use crate::snapshot::Snapshot;
use globset::{Glob, GlobSet, GlobSetBuilder};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const CONFIG_FILE: &str = ".zeroslop.toml";
pub const ALLOW_FILE: &str = ".zeroslop.allow";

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
    #[serde(default)]
    policy: PolicyTable,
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
    #[serde(default)]
    policy: PolicyTable,
}

/// A repository's conventions; each one turns on an opt-in rule.
#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct PolicyTable {
    unit_specs: Option<UnitSpecs>,
    no_raw_sql: Option<bool>,
    no_private_hash: Option<bool>,
    require_assert_usage: Option<bool>,
    global_state: Option<GlobalState>,
    module_state_allowed: Option<Vec<String>>,
    async_style: Option<AsyncStyle>,
    no_reexport_only: Option<Vec<String>>,
    no_console_log: Option<bool>,
    no_arbitrary_px: Option<bool>,
    strict_types: Option<bool>,
    strict_nullish_style: Option<bool>,
}

#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum UnitSpecs {
    Restricted,
}

#[derive(Deserialize, Clone, Copy)]
enum GlobalState {
    #[serde(rename = "getGlobalObject")]
    GetGlobalObject,
}

#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "kebab-case")]
enum AsyncStyle {
    AwaitOnly,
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

/// The `[policy]` that applies to one file: the root table, then every `[[package]]` matching it.
#[derive(Clone, Default)]
pub struct Conventions {
    unit_specs: Option<UnitSpecs>,
    no_raw_sql: Option<bool>,
    no_private_hash: Option<bool>,
    require_assert_usage: Option<bool>,
    global_state: Option<GlobalState>,
    module_state_allowed: Option<GlobSet>,
    async_style: Option<AsyncStyle>,
    no_reexport_only: Option<GlobSet>,
    no_console_log: Option<bool>,
    no_arbitrary_px: Option<bool>,
    strict_types: Option<bool>,
    strict_nullish_style: Option<bool>,
}

/// Whether a file's conventions turn an opt-in rule on.
type TurnsOn = fn(&Conventions) -> bool;

/// Each opt-in rule, and when its convention applies.
const POLICY_RULES: &[(&str, TurnsOn)] = &[
    ("boolean-coercion-trap", |c| c.strict_types == Some(true)),
    ("console-log", |c| c.no_console_log == Some(true)),
    ("module-state", |c| c.global_state.is_some()),
    ("non-instance-assignment", |c| c.strict_types == Some(true)),
    ("nullish-default-opportunity", |c| c.strict_nullish_style == Some(true)),
    ("optional-chain-opportunity", |c| c.strict_nullish_style == Some(true)),
    ("plain-error-throw", |c| c.require_assert_usage == Some(true)),
    ("private-hash", |c| c.no_private_hash == Some(true)),
    ("raw-sql", |c| c.no_raw_sql == Some(true)),
    ("reexport-only-module", |c| c.no_reexport_only.is_some()),
    ("tailwind-arbitrary-px", |c| c.no_arbitrary_px == Some(true)),
    ("then-chain", |c| c.async_style.is_some()),
    ("unchecked-rejection-parameter", |c| c.strict_types == Some(true)),
    ("unit-spec-policy", |c| c.unit_specs.is_some()),
    ("unsafe-any-leak", |c| c.strict_types == Some(true)),
    ("unsafe-argument", |c| c.strict_types == Some(true)),
];

impl Conventions {
    fn compile(table: PolicyTable, at: &str) -> Result<Self, String> {
        Ok(Conventions {
            unit_specs: table.unit_specs,
            no_raw_sql: table.no_raw_sql,
            no_private_hash: table.no_private_hash,
            require_assert_usage: table.require_assert_usage,
            global_state: table.global_state,
            module_state_allowed: table.module_state_allowed.map(|g| glob_set(&g, &format!("{at}.module_state_allowed"))).transpose()?,
            async_style: table.async_style,
            no_reexport_only: table.no_reexport_only.map(|g| glob_set(&g, &format!("{at}.no_reexport_only"))).transpose()?,
            no_console_log: table.no_console_log,
            no_arbitrary_px: table.no_arbitrary_px,
            strict_types: table.strict_types,
            strict_nullish_style: table.strict_nullish_style,
        })
    }

    /// `other`'s settings over these.
    fn then(self, other: &Conventions) -> Self {
        Conventions {
            unit_specs: other.unit_specs.or(self.unit_specs),
            no_raw_sql: other.no_raw_sql.or(self.no_raw_sql),
            no_private_hash: other.no_private_hash.or(self.no_private_hash),
            require_assert_usage: other.require_assert_usage.or(self.require_assert_usage),
            global_state: other.global_state.or(self.global_state),
            module_state_allowed: other.module_state_allowed.clone().or(self.module_state_allowed),
            async_style: other.async_style.or(self.async_style),
            no_reexport_only: other.no_reexport_only.clone().or(self.no_reexport_only),
            no_console_log: other.no_console_log.or(self.no_console_log),
            no_arbitrary_px: other.no_arbitrary_px.or(self.no_arbitrary_px),
            strict_types: other.strict_types.or(self.strict_types),
            strict_nullish_style: other.strict_nullish_style.or(self.strict_nullish_style),
        }
    }

    fn enables(&self, rule: RuleId) -> bool {
        POLICY_RULES.iter().any(|(id, on)| *id == rule.name() && on(self))
    }

    /// `module_state_allowed`: where module-level state may live.
    pub fn allows_module_state(&self, path: &RepoPath) -> bool {
        self.module_state_allowed.as_ref().is_some_and(|g| g.is_match(path.as_str()))
    }

    /// `no_reexport_only`: files that must declare something of their own.
    pub fn forbids_reexport_only(&self, path: &RepoPath) -> bool {
        self.no_reexport_only.as_ref().is_some_and(|g| g.is_match(path.as_str()))
    }
}

/// A `[rules]` table, validated.
#[derive(Default)]
struct RuleSettings {
    levels: BTreeMap<RuleId, Level>,
    max: BTreeMap<RuleId, u32>,
}

/// A `[[package]]` table, compiled.
struct PackagePolicy {
    /// The `path` glob, and everything under it.
    path: GlobSet,
    profile: Option<Profile>,
    rules: RuleSettings,
    conventions: Conventions,
}

pub struct Policy {
    exclude: GlobSet,
    rules: RuleSettings,
    conventions: Conventions,
    packages: Vec<PackagePolicy>,
    only: BTreeSet<RuleId>,
    ignore: BTreeSet<RuleId>,
    /// `--strict` or `strict = true`: fail on warnings and tighten the limits that have a strict value.
    pub strict: bool,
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
        let rules = rule_settings(&config.rules, "[rules]")?;
        let conventions = Conventions::compile(config.policy, "[policy]")?;
        let mut packages = Vec::new();
        for (i, package) in config.packages.into_iter().enumerate() {
            let at = format!("[[package]] {}", i + 1);
            let rules = rule_settings(&package.rules, &at)?;
            let path = glob_set(&[package.path.clone(), format!("{}/**", package.path)], &format!("{at} path"))?;
            let conventions = Conventions::compile(package.policy, &at)?;
            packages.push(PackagePolicy { path, profile: package.profile, rules, conventions });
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
        let excludes: Vec<String> = BUILT_IN_EXCLUDES.iter().map(|p| p.to_string()).chain(config.exclude).collect();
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
        let mut digest = xxhash_rust::xxh3::Xxh3::new();
        let strict = filters.strict || config.strict;
        for part in [config_text, &allow_text, &filters.only.join(","), &filters.ignore.join(","), &strict.to_string()] {
            digest.update(part.as_bytes());
            digest.update(&[0]);
        }
        Ok(Policy { exclude, rules, conventions, packages, only, ignore, strict, entries, layers, allow, digest: digest.digest() })
    }

    /// The level of `rule` at `path`, in a package of `profile` unless a `[[package]]` says otherwise.
    pub fn level(&self, rule: RuleId, path: &RepoPath, profile: Profile) -> Level {
        let filtered = (!self.only.is_empty() && !self.only.contains(&rule)) || self.ignore.contains(&rule);
        if filtered && !is_parse_error(rule) {
            return Level::Off;
        }
        let configured = self.packages_of(path).rev().find_map(|p| p.rules.levels.get(&rule));
        if let Some(level) = configured.or(self.rules.levels.get(&rule)) {
            return *level;
        }
        if self.conventions(path).enables(rule) {
            return Level::Error;
        }
        let profile = self.packages_of(path).rev().find_map(|p| p.profile).unwrap_or(profile);
        rule.rule().default[profile as usize]
    }

    /// The limit of a rule that has one at `path`: the config's `max`, else the rule's default.
    pub fn max(&self, rule: &'static Rule, path: &RepoPath) -> u32 {
        let default = rule.max.expect("only rules with a limit ask for it");
        let rule = RuleId::of(rule);
        let configured = self.packages_of(path).rev().find_map(|p| p.rules.max.get(&rule));
        configured.or(self.rules.max.get(&rule)).copied().unwrap_or(default)
    }

    /// The `[policy]` that applies at `path`.
    pub fn conventions(&self, path: &RepoPath) -> Conventions {
        self.packages_of(path).fold(self.conventions.clone(), |c, p| c.then(&p.conventions))
    }

    fn packages_of(&self, path: &RepoPath) -> impl DoubleEndedIterator<Item = &PackagePolicy> {
        self.packages.iter().filter(|p| p.path.is_match(path.as_str()))
    }

    pub fn is_excluded(&self, path: &RepoPath) -> bool {
        self.exclude.is_match(path.as_str())
    }
}

fn is_parse_error(rule: RuleId) -> bool {
    std::ptr::eq(rule.rule(), &PARSE_ERROR)
}

/// A `[rules]` table: each rule's level and limit.
fn rule_settings(rules: &BTreeMap<String, RuleSetting>, at: &str) -> Result<RuleSettings, String> {
    let mut settings = RuleSettings::default();
    for (id, setting) in rules {
        let rule = RuleId::parse(id).ok_or_else(|| format!("{CONFIG_FILE} {at}: `{id}` is not a zeroslop rule"))?;
        let (level, limit) = match setting {
            RuleSetting::Level(level) => (Some(*level), None),
            RuleSetting::Table(table) => (table.level, table.max),
        };
        if level == Some(Level::Off) && is_parse_error(rule) {
            return Err(format!("{CONFIG_FILE} {at}: `{id}` cannot be turned off"));
        }
        if limit.is_some() && rule.rule().max.is_none() {
            return Err(format!("{CONFIG_FILE} {at}: `{id}` takes no `max`"));
        }
        settings.levels.extend(level.map(|l| (rule, l)));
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
        .map(|id| RuleId::parse(id).ok_or_else(|| format!("{flag}: `{id}` is not a zeroslop rule")))
        .collect()
}

/// Writes exactly `keys`, sorted, so entries for fixed findings disappear.
pub fn write_allowlist(path: &Path, keys: &BTreeSet<String>) -> Result<(), String> {
    let mut out = String::from("# zeroslop allowlist: one finding key per line\n");
    for key in keys {
        out.push_str(key);
        out.push('\n');
    }
    std::fs::write(path, out).map_err(|e| format!("cannot write allowlist {}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::{Filters, Policy};
    use crate::finding::{Level, RuleId};
    use crate::model::{Profile, RepoPath};
    use crate::snapshot::Snapshot;

    fn policy(config: &str) -> Result<Policy, String> {
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        Policy::load(&Snapshot::from_texts(&[(".zeroslop.toml", config)]), &filters)
    }

    fn level(policy: &Policy, rule: &str, path: &str) -> Level {
        policy.level(RuleId::parse(rule).unwrap(), &RepoPath::new(path), Profile::App)
    }

    #[test]
    fn packages_apply_in_order() {
        let policy = policy(
            r#"
[rules]
"silent-guard" = "warn"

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
rules = { "silent-guard" = "error" }
"#,
        )
        .unwrap();
        assert_eq!(level(&policy, "monkey-patch", "src/a.ts"), Level::Off);
        assert_eq!(level(&policy, "monkey-patch", "packages/lib/src/a.ts"), Level::Error);
        assert_eq!(level(&policy, "silent-guard", "packages/lib/src/a.ts"), Level::Warn);
        assert_eq!(level(&policy, "silent-guard", "packages/lib/legacy/a.ts"), Level::Off);
        assert_eq!(level(&policy, "silent-guard", "packages/lib/legacy/keep.ts"), Level::Error);
        let long_comment = RuleId::parse("long-comment").unwrap().rule();
        assert_eq!(policy.max(long_comment, &RepoPath::new("packages/lib/src/a.ts")), 5);
        assert_eq!(policy.max(long_comment, &RepoPath::new("src/a.ts")), long_comment.max.unwrap());
    }

    #[test]
    fn policy_turns_on_its_rules_as_errors() {
        let config = policy(
            r#"
[rules]
"then-chain" = "warn"

[policy]
no_console_log = true
async_style = "await-only"
no_reexport_only = ["**/index.ts"]

[[package]]
path = "scripts"
policy = { no_console_log = false }
"#,
        )
        .unwrap();
        for (rule, expected) in
            [("console-log", Level::Error), ("then-chain", Level::Warn), ("reexport-only-module", Level::Error), ("raw-sql", Level::Off)]
        {
            assert_eq!(level(&config, rule, "src/a.ts"), expected, "{rule}");
        }
        assert_eq!(level(&config, "console-log", "scripts/release.ts"), Level::Off);
        assert!(config.conventions(&RepoPath::new("src/index.ts")).forbids_reexport_only(&RepoPath::new("src/index.ts")));
        assert_eq!(level(&policy("").unwrap(), "console-log", "src/a.ts"), Level::Off);
    }

    #[test]
    fn every_opt_in_rule_has_a_policy_key() {
        let keyed: Vec<&str> = super::POLICY_RULES.iter().map(|(id, _)| *id).collect();
        let opt_in: Vec<&str> = crate::rules::RULES.iter().filter(|r| r.default == [Level::Off; 2]).map(|r| r.id).collect();
        assert_eq!(keyed, opt_in);
    }

    #[test]
    fn invalid_policy_and_packages_are_rejected() {
        for config in [
            "[policy]\nno_console_log = \"yes\"\n",
            "[policy]\nasync_style = \"any\"\n",
            "[policy]\nunit_specs = \"free\"\n",
            "[policy]\ntypo = true\n",
            "[policy]\nno_reexport_only = [\"[\"]\n",
            "[[package]]\nprofile = \"app\"\n",
            "[[package]]\npath = \"a\"\nprofile = \"service\"\n",
            "[[package]]\npath = \"a\"\ntypo = 1\n",
            "[[package]]\npath = \"a\"\nrules = { \"no-such-rule\" = \"warn\" }\n",
            "[[package]]\npath = \"a\"\npolicy = { typo = true }\n",
            "[[package]]\npath = \"[\"\n",
            "[[layer]]\nname = \"ui\"\npaths = []\n",
            "[[layer]]\nname = \"ui\"\npaths = [\"a\"]\n[[layer]]\nname = \"ui\"\npaths = [\"b\"]\n",
            "[[layer]]\nname = \"ui\"\npaths = [\"[\"]\n",
            "[[layer]]\npaths = [\"a\"]\n",
        ] {
            assert!(policy(config).is_err(), "{config}");
        }
    }
}
