//! The files something outside the program loads: a package's consumers, a framework, a tool,
//! a script, an HTML page. Their exports are the program's interface.

use crate::config::Policy;
use crate::front::{Entry, Resolver};
use crate::model::{DeclKind, FileFacts, FileId, FileKind, RepoPath};
use crate::snapshot::Snapshot;
use crate::workspace::{self, Package, Workspace};
use globset::{Glob, GlobBuilder, GlobSet, GlobSetBuilder};
use serde_json::Value;
use std::collections::BTreeSet;

/// A framework's file conventions, active in packages that depend on it.
struct Convention {
    dependencies: &'static [&'static str],
    /// Relative to the package directory.
    files: &'static [&'static str],
}

const CONVENTIONS: &[Convention] = &[
    Convention { dependencies: &["vike", "vike-react", "vike-vue", "vike-solid"], files: &["**/+*"] },
    Convention { dependencies: &["telefunc"], files: &["**/*.telefunc.*"] },
    Convention {
        dependencies: &["next"],
        files: &[
            "app/**/{page,layout,template,head,loading,error,global-error,not-found,forbidden,unauthorized,default,route,opengraph-image,twitter-image,icon,apple-icon,sitemap,robots,manifest}.*",
            "src/app/**/{page,layout,template,head,loading,error,global-error,not-found,forbidden,unauthorized,default,route,opengraph-image,twitter-image,icon,apple-icon,sitemap,robots,manifest}.*",
            "pages/**",
            "src/pages/**",
            "{middleware,proxy,instrumentation,instrumentation-client}.*",
            "src/{middleware,proxy,instrumentation,instrumentation-client}.*",
        ],
    },
    Convention {
        dependencies: &["rakkasjs"],
        files: &["src/routes/**", "src/entry-*", "src/common-hooks.*", "src/client.*", "src/server.*"],
    },
    Convention { dependencies: &["@nestjs/core"], files: &["src/main.*"] },
    Convention { dependencies: &["vitest", "jest", "@playwright/test"], files: &["**/*{setup,Setup,teardown,Teardown}*"] },
];

/// Frameworks whose file conventions slopzero does not model: a package that uses one has
/// entries nothing here can see.
const UNMODELED_FRAMEWORKS: &[&str] = &[
    "@remix-run/dev",
    "@react-router/dev",
    "astro",
    "@sveltejs/kit",
    "nuxt",
    "@solidjs/start",
    "@tanstack/react-start",
    "@tanstack/start",
    "waku",
    "gatsby",
    "expo",
    "react-native",
    "electron",
    "@docusaurus/core",
    "vitepress",
    "@redwoodjs/core",
    "wrangler",
    "@builder.io/qwik-city",
    "@analogjs/platform",
];

/// Decorators that make a Nest class something the framework instantiates by reflection.
const NEST_DECORATORS: &[&str] = &["Module", "Controller", "Injectable", "Resolver", "Catch", "WebSocketGateway"];

/// Directories of scripts run by hand or by CI, each its own entry.
const SCRIPT_DIRS: &[&str] = &["scripts", "bin"];

/// Entry files a package that names none is likely run from.
const FALLBACK_ENTRIES: &str = "{,src/}{index,main,server,app,cli}.{ts,tsx,mts,cts,js,jsx,mjs,cjs}";

/// Files that slopzero cannot read but that import TypeScript modules.
const OPAQUE_EXTENSIONS: &[&str] = &[".vue", ".svelte", ".astro", ".mdx"];

pub struct Roots {
    pub files: BTreeSet<FileId>,
    /// Per file: something slopzero cannot read may import it, so being unreachable proves nothing.
    pub open: Vec<bool>,
    /// Per file: its package holds templates (`OPAQUE_EXTENSIONS`) that may import its exports.
    pub templated: Vec<bool>,
}

struct Builder<'a> {
    files: &'a [FileFacts],
    roots: BTreeSet<FileId>,
}

impl Builder<'_> {
    fn add_path(&mut self, path: &RepoPath) {
        if let Ok(file) = self.files.binary_search_by(|f| f.path.cmp(path)) {
            self.roots.insert(file);
        }
    }

    fn add_where(&mut self, root: impl Fn(&FileFacts) -> bool) {
        self.roots.extend((0..self.files.len()).filter(|f| root(&self.files[*f])));
    }
}

/// Fails on a `files` glob in a `package.json` that does not parse.
pub fn find(
    snapshot: &Snapshot,
    workspace: &Workspace,
    resolver: &Resolver,
    files: &[FileFacts],
    policy: &Policy,
) -> Result<Roots, String> {
    let mut roots = Builder { files, roots: BTreeSet::new() };
    roots.add_where(|facts| {
        matches!(facts.kind, FileKind::Config | FileKind::Declaration | FileKind::Generated)
            || facts.decls.iter().any(|d| d.kind == DeclKind::Namespace && d.names.is_empty())
            || facts.path.as_str().split('/').rev().skip(1).any(|dir| dir.starts_with('.') || SCRIPT_DIRS.contains(&dir))
            || policy.entries.is_match(facts.path.as_str())
    });
    // Packages, by directory, whose files something unreadable may import; `None` holds the files under no package.
    let mut open: BTreeSet<Option<&str>> = BTreeSet::from([None]);
    let root_package = workspace.packages.iter().find(|p| p.dir.is_empty());
    for package in &workspace.packages {
        for entry in resolver.entries(package) {
            match entry {
                Entry::File(path) => roots.add_path(&path),
                Entry::Prefix(prefix) => roots.add_where(|f| f.path.as_str().starts_with(&prefix)),
            }
        }
        // The runtime loads the target of whichever condition of an `imports` entry it matches
        // (`workerd`, `browser`, `node`, `default`), so each of them is an entry.
        for target in condition_targets(&package.manifest["imports"]) {
            if let Some(path) = resolver.source_of(package, target) {
                roots.add_path(&path);
            }
        }
        // npm publishes each file or glob `files` names, so a consumer can import it.
        for listed in package.manifest["files"].as_array().into_iter().flatten().filter_map(|f| f.as_str()) {
            let trimmed = listed.trim_start_matches("./");
            if trimmed.starts_with('!') || trimmed.is_empty() {
                continue;
            }
            if trimmed.contains('*') || trimmed.contains('?') {
                let glob = package_glob(package, trimmed).map_err(|e| {
                    let manifest =
                        if package.dir.is_empty() { "package.json".to_string() } else { format!("{}/package.json", package.dir) };
                    format!("invalid {manifest}: `files` lists `{listed}`, which is not a glob: {}", e.kind())
                })?;
                let glob = glob.compile_matcher();
                roots.add_where(|f| glob.is_match(f.path.as_str()));
            } else if let Some(path) = workspace::join(&package.dir, trimmed).map(RepoPath::new).filter(workspace::is_source) {
                roots.add_path(&path);
            }
        }
        for script in package.manifest["scripts"].as_object().into_iter().flat_map(|s| s.values()) {
            for token in script.as_str().unwrap_or_default().split(|c: char| c.is_whitespace() || "&|;'\"`=".contains(c)) {
                let is_rel_path = token.starts_with("./") || token.starts_with("../");
                if (workspace::is_source(&RepoPath::new(token)) || is_rel_path)
                    && let Some(path) = resolver.source_of(package, token)
                {
                    roots.add_path(&path);
                }
            }
        }
        let depends = |name: &str| package.dependency(name).or_else(|| root_package?.dependency(name)).is_some();
        for convention in CONVENTIONS.iter().filter(|c| c.dependencies.iter().any(|d| depends(d))) {
            let globs = package_globs(package, convention.files);
            roots.add_where(|f| globs.is_match(f.path.as_str()));
        }
        if UNMODELED_FRAMEWORKS.iter().any(|f| depends(f)) {
            open.insert(Some(package.dir.as_str()));
        }
        if depends("@nestjs/core") {
            let nest = |f: &FileFacts| f.exports.iter().any(|e| e.decorators.iter().any(|d| NEST_DECORATORS.contains(&d.as_str())));
            roots.add_where(|f| f.path.is_under(&package.dir) && nest(f));
        }
    }
    for facts in files.iter().filter(|f| !f.config_paths.is_empty()) {
        let Some(package) = workspace.package_of(&facts.path) else { continue };
        let config_dir = workspace::parent(facts.path.as_str());
        for literal in &facts.config_paths {
            for base in [config_dir, package.dir.as_str()] {
                let found = workspace::join(base, literal).and_then(|path| {
                    let in_package = if package.dir.is_empty() { path.as_str() } else { path.strip_prefix(&format!("{}/", package.dir))? };
                    resolver.source_of(package, in_package)
                });
                if let Some(path) = found {
                    roots.add_path(&path);
                }
            }
        }
    }
    for (path, text) in snapshot.texts().filter(|(p, _)| p.file_name() == "index.html") {
        for src in module_scripts(text) {
            if let Some(script) = workspace::join(workspace::parent(path.as_str()), src.trim_start_matches('/')) {
                roots.add_path(&RepoPath::new(script));
            }
        }
    }
    for facts in files {
        for dir in &facts.open_imports {
            let importer_dir = workspace::parent(facts.path.as_str());
            match dir.as_deref().filter(|d| d.starts_with('.')).and_then(|d| workspace::join(importer_dir, d)) {
                Some(under) => roots.add_where(|f| f.path.is_under(&under)),
                None => {
                    open.insert(workspace.package_of(&facts.path).map(|p| p.dir.as_str()));
                }
            }
        }
    }
    let templated: BTreeSet<Option<&str>> = snapshot
        .paths()
        .iter()
        .filter(|p| OPAQUE_EXTENSIONS.iter().any(|e| p.as_str().ends_with(e)))
        .map(|p| workspace.package_of(p).map(|p| p.dir.as_str()))
        .collect();
    open.extend(&templated);
    // A package with no known entry runs in ways nothing declares.
    for package in &workspace.packages {
        let owned = |f: &FileFacts| workspace.package_of(&f.path).is_some_and(|p| p.dir == package.dir);
        let has_entry = |roots: &Builder| roots.roots.iter().any(|f| owned(&files[*f]) && files[*f].kind == FileKind::Source);
        if !has_entry(&roots) {
            let globs = package_globs(package, &[FALLBACK_ENTRIES]);
            roots.add_where(|f| owned(f) && globs.is_match(f.path.as_str()));
        }
        if !has_entry(&roots) {
            open.insert(Some(package.dir.as_str()));
        }
    }
    let package = |f: &FileFacts| workspace.package_of(&f.path).map(|p| p.dir.as_str());
    let open = files.iter().map(|f| open.contains(&package(f))).collect();
    let templated = files.iter().map(|f| templated.contains(&package(f))).collect();
    Ok(Roots { files: roots.roots, open, templated })
}

/// The file targets of a `package.json` `imports` or `exports` map, under every condition however nested.
fn condition_targets(value: &Value) -> Vec<&str> {
    match value {
        Value::String(target) if target.starts_with("./") => vec![target.as_str()],
        Value::Array(items) => items.iter().flat_map(condition_targets).collect(),
        Value::Object(map) => map.values().flat_map(condition_targets).collect(),
        _ => Vec::new(),
    }
}

fn package_globs(package: &Package, patterns: &[&str]) -> GlobSet {
    let mut set = GlobSetBuilder::new();
    for pattern in patterns {
        set.add(package_glob(package, pattern).expect("convention globs are valid"));
    }
    set.build().expect("a set of valid globs builds")
}

/// `pattern`, relative to the package's directory.
fn package_glob(package: &Package, pattern: &str) -> Result<Glob, globset::Error> {
    let full = if package.dir.is_empty() { pattern.to_string() } else { format!("{}/{pattern}", package.dir) };
    GlobBuilder::new(&full).literal_separator(true).build()
}

/// The `src` of every `<script type="module">` in an HTML page.
fn module_scripts(html: &str) -> Vec<&str> {
    let mut sources = Vec::new();
    for tag in html.split("<script").skip(1) {
        let tag = tag.split_once('>').map_or(tag, |(attributes, _)| attributes);
        if !tag.contains("module") {
            continue;
        }
        let Some(rest) = tag.split_once("src=").map(|(_, r)| r) else { continue };
        let quote = rest.chars().next().filter(|c| *c == '"' || *c == '\'');
        let value = match quote {
            Some(q) => rest[1..].split(q).next(),
            None => rest.split_whitespace().next(),
        };
        if let Some(value) = value.map(|v| v.split(['?', '#']).next().unwrap_or(v)).filter(|v| !v.contains("://")) {
            sources.push(value);
        }
    }
    sources
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    fn analyze(files: &str) -> Result<(), String> {
        let manifest = format!(r#"{{ "name": "lib", "version": "1.0.0", "files": ["{files}"] }}"#);
        let snapshot = Snapshot::from_texts(&[("package.json", manifest.as_str()), ("src/a.ts", "export const a = 1\n")]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).map(|_| ())
    }

    #[test]
    fn a_files_glob_that_does_not_parse_is_a_manifest_error() {
        let error = analyze("src/[*.ts").unwrap_err();
        assert_eq!(error, "invalid package.json: `files` lists `src/[*.ts`, which is not a glob: unclosed character class; missing ']'");
        assert_eq!(analyze("src/[.ts"), Ok(()), "a path without a wildcard is a file name");
    }
}
