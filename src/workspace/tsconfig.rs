//! Compiler options shared by package discovery, revision comparisons and rewrite checks.

use super::{RepoPath, Snapshot, Value, join, parent, parse_jsonc};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct Options {
    values: BTreeMap<String, Value>,
    pub incomplete: bool,
}

impl Options {
    pub fn get(&self, name: &str) -> &Value {
        self.values.get(name).unwrap_or(&Value::Null)
    }

    fn extend(&mut self, base: Option<&Self>) {
        // An unavailable parent can override earlier settings. Later explicit settings still hold.
        if base.is_none_or(|b| b.incomplete) {
            self.values.clear();
            self.incomplete = true;
        }
        if let Some(base) = base {
            self.values.extend(base.values.clone());
        }
    }
}

struct Config {
    bases: Vec<Option<RepoPath>>,
    options: BTreeMap<String, Value>,
}

impl Config {
    fn parse(path: &RepoPath, text: &str) -> Result<Self, String> {
        let config = parse_jsonc(text)?;
        let dir = parent(path.as_str());
        let target = |name: &str| {
            let name = name.strip_prefix("./").or_else(|| name.starts_with("../").then_some(name))?;
            let file = join(dir, name)?;
            Some(RepoPath::new(if file.ends_with(".json") { file } else { format!("{file}.json") }))
        };
        let bases = match &config["extends"] {
            Value::String(name) => vec![target(name)],
            Value::Array(names) => names.iter().map(|name| name.as_str().and_then(target)).collect(),
            Value::Null => Vec::new(),
            _ => return Err("expected a base config or a list of base configs in extends".to_string()),
        };
        let mut options = BTreeMap::new();
        for (name, value) in config["compilerOptions"].as_object().into_iter().flatten() {
            // Paths are relative to the file which declares them.
            let value = match name.as_str() {
                "rootDir" | "outDir" => value.as_str().and_then(|p| join(dir, p)).map_or(Value::Null, Value::String),
                _ => value.clone(),
            };
            options.insert(name.clone(), value);
        }
        Ok(Self { bases, options })
    }
}

#[derive(Default)]
pub struct Configs {
    pub options: BTreeMap<RepoPath, Options>,
    pub errors: Vec<(RepoPath, String)>,
}

pub fn is_root(path: &RepoPath) -> bool {
    let name = path.file_name();
    name.starts_with("tsconfig") && name.ends_with(".json")
}

/// Resolve once per snapshot, merging later bases over earlier ones.
pub fn resolve(snapshot: &mut Snapshot) -> Result<Configs, String> {
    let mut errors = Vec::new();
    let mut resolved = BTreeMap::new();
    let mut active = BTreeSet::new();
    enum Step {
        Visit(RepoPath),
        Merge(RepoPath, RepoPath, Config),
    }
    let roots: Vec<_> = snapshot.paths().iter().chain(snapshot.links().keys()).filter(|path| is_root(path)).cloned().collect();
    for root in roots {
        let mut stack = vec![Step::Visit(root)];
        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(path) => {
                    if resolved.contains_key(&path) {
                        continue;
                    }
                    let Some(source) = snapshot.real_path(&path) else {
                        errors.push((path, "cycle in tsconfig symlinks".to_string()));
                        continue;
                    };
                    let Some(text) = snapshot.config_text(&source)? else { continue };
                    if !active.insert(source.clone()) {
                        errors.push((path, "cycle in tsconfig extends".to_string()));
                        continue;
                    }
                    match Config::parse(&path, text) {
                        Ok(config) => {
                            let bases = config.bases.clone();
                            stack.push(Step::Merge(path, source, config));
                            stack.extend(bases.into_iter().rev().flatten().map(Step::Visit));
                        }
                        Err(error) => {
                            active.remove(&source);
                            errors.push((path.clone(), error));
                            resolved.insert(path, Options { incomplete: true, ..Default::default() });
                        }
                    }
                }
                Step::Merge(path, source, config) => {
                    active.remove(&source);
                    let mut options = Options::default();
                    for base in config.bases {
                        options.extend(base.as_ref().and_then(|p| resolved.get(p)));
                    }
                    options.values.extend(config.options);
                    resolved.insert(path, options);
                }
            }
        }
    }
    Ok(Configs { options: resolved, errors })
}
