//! Resolve workspace sources in the snapshot and installed implementations on their own file system.

use crate::model::{RepoPath, Resolution};
use crate::snapshot::Snapshot;
use crate::workspace::{self, Package, Workspace};
use oxc_resolver::{FileMetadata, FileSystem, ResolveError, ResolveOptions, ResolverGeneric, TsconfigDiscovery};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Package conditions travel down the whole import chain. A CJS edge changes the loader, not the host.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Runtime {
    Node,
    Browser,
}

impl Runtime {
    pub fn of(path: &str) -> &'static [Self] {
        let stem = path.rsplit_once('.').map_or(path, |(stem, _)| stem);
        if stem.ends_with(".client") || stem.ends_with("-client") || stem.ends_with(".browser") {
            &[Self::Browser]
        } else if stem.ends_with(".server") || stem.ends_with("-server") || stem.ends_with(".node") {
            &[Self::Node]
        } else {
            &[Self::Node, Self::Browser]
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Edge {
    Import,
    Require,
    Dynamic,
    SideEffect,
    Type,
}

impl Edge {
    pub fn of(import: &crate::model::Import) -> Option<Self> {
        use crate::model::{ImportKind, Uses};
        Some(match import.kind {
            ImportKind::Mock => return None,
            _ if import.type_only || matches!(import.uses, Uses::All { type_only: true }) => Self::Type,
            ImportKind::Require => Self::Require,
            ImportKind::Dynamic => Self::Dynamic,
            ImportKind::Static if matches!(import.uses, Uses::Nothing) => Self::SideEffect,
            ImportKind::Static | ImportKind::ReExport => Self::Import,
        })
    }
}

/// Keep resolver caches separate for mutually exclusive sets of package conditions.
#[derive(Default)]
pub struct Disk {
    root: Option<PathBuf>,
    resolvers: BTreeMap<(Runtime, Edge), oxc_resolver::Resolver>,
    pub versions: BTreeMap<PathBuf, String>,
    pub manifests: BTreeMap<PathBuf, PathBuf>,
    pub builtins: BTreeSet<String>,
}

impl Disk {
    pub fn new(snapshot: &Snapshot) -> Self {
        // A checkout's install does not describe any of its historical revisions.
        let root = snapshot.root.clone().filter(|_| snapshot.rev.is_none());
        Self { root, ..Self::default() }
    }

    pub fn resolve(&mut self, importer: &Path, specifier: &str, runtime: Runtime, edge: Edge) -> Option<PathBuf> {
        let root = self.root.as_deref()?;
        let resolver = self.resolvers.entry((runtime, edge)).or_insert_with(|| {
            let browser = runtime == Runtime::Browser;
            let host = if browser { "browser" } else { "node" };
            let (conditions, fields, extensions) = match edge {
                Edge::Require => (vec![host, "require"], vec!["main"], vec![".js", ".cjs", ".cts", ".ts", ".json"]),
                Edge::Type => (vec![host, "types", "import"], vec!["types", "typings"], vec![".d.ts", ".d.mts", ".d.cts"]),
                _ => (vec![host, "import"], vec!["module", "main"], vec![".js", ".mjs", ".cjs", ".jsx", ".ts", ".mts", ".tsx", ".json"]),
            };
            let strings = |values: Vec<&str>| values.into_iter().map(String::from).collect();
            let mut main_fields: Vec<_> = strings(fields);
            if browser && edge != Edge::Type {
                main_fields.insert(0, "browser".into());
            }
            oxc_resolver::Resolver::new(ResolveOptions {
                condition_names: strings(conditions),
                main_fields,
                alias_fields: if browser { vec![vec!["browser".into()]] } else { Vec::new() },
                extensions: strings(extensions),
                builtin_modules: true,
                ..ResolveOptions::default()
            })
        });
        let resolution = match resolver.resolve(importer.parent()?, specifier) {
            Ok(r) => r,
            Err(ResolveError::Builtin { .. }) => {
                self.builtins.insert(specifier.into());
                return None;
            }
            Err(_) => return None,
        };
        // The resolver follows symlinks, including pnpm's backing store. Neither a
        // parent directory's install nor an arbitrary source file is a dependency.
        let relative = resolution.path().strip_prefix(root).ok()?;
        if !relative.iter().any(|part| part == "node_modules") {
            return None;
        }
        if let Some(package) = resolution.package_json() {
            let path = resolution.path().to_path_buf();
            self.manifests.insert(path.clone(), package.realpath().to_path_buf());
            if let Some(version) = package.version() {
                self.versions.insert(path, version.into());
            }
        }
        let path = resolution.into_path_buf();
        let declaration = path.file_stem()?.to_str()?.ends_with(".d");
        let code = matches!(path.extension()?.to_str()?, "js" | "cjs" | "mjs" | "jsx" | "ts" | "tsx" | "mts" | "cts");
        (code && declaration == (edge == Edge::Type)).then_some(path)
    }
}

const BUILT_DIRS: &[&str] = &["dist", "build", "lib", "out"];
const BUILT_EXTENSIONS: &[&str] = &[".d.ts", ".d.mts", ".d.cts", ".js", ".mjs", ".cjs", ".jsx"];
const SOURCE_EXTENSIONS: &[&str] = &[".ts", ".tsx", ".mts", ".cts", ".js", ".jsx"];
fn conditions(runtime: Runtime, edge: Edge) -> [&'static str; 3] {
    let host = if runtime == Runtime::Browser { "browser" } else { "node" };
    match edge {
        Edge::Require => [host, "require", "default"],
        Edge::Type => ["types", "import", "default"],
        _ => [host, "import", "default"],
    }
}
const LOCAL_PROTOCOLS: &[&str] = &["workspace:", "link:", "file:", "portal:"];

/// The snapshot as a file system rooted at `/`: every path exists, manifests can be read, and a
/// path through a symlink is the path it points to.
#[derive(Default)]
struct Files {
    files: BTreeMap<String, Option<Arc<str>>>,
    dirs: BTreeSet<String>,
    links: BTreeMap<String, String>,
}

impl Files {
    fn new(snapshot: &Snapshot) -> Self {
        let mut files = Files::default();
        files.dirs.insert("/".to_string());
        for path in snapshot.paths() {
            let mut dir = workspace::parent(path.as_str());
            while !dir.is_empty() && files.dirs.insert(format!("/{dir}")) {
                dir = workspace::parent(dir);
            }
            files.files.insert(format!("/{path}"), snapshot.text(path).cloned());
        }
        files.links = snapshot.links().iter().map(|(from, to)| (format!("/{from}"), format!("/{to}"))).collect();
        files
    }

    /// `path` with each symlink in it, a parent directory's included, replaced by its target;
    /// `None` when the links go round in a loop.
    fn real(&self, path: &str) -> Option<String> {
        let mut path = path.to_string();
        let mut followed = BTreeSet::new();
        'follow: loop {
            let ends = path.match_indices('/').skip(1).map(|(i, _)| i).chain([path.len()]);
            for end in ends {
                if let Some(target) = self.links.get(&path[..end]) {
                    if !followed.insert(path[..end].to_string()) {
                        return None;
                    }
                    path = format!("{}{}", target.trim_end_matches('/'), &path[end..]);
                    continue 'follow;
                }
            }
            return Some(path);
        }
    }

    /// The file or directory at `path`, through symlinks: its real path, and whether it is a file.
    fn find(&self, path: &str) -> Option<(String, bool)> {
        let path = if self.links.is_empty() { path.to_string() } else { self.real(path)? };
        let file = self.files.contains_key(&path);
        (file || self.dirs.contains(&path)).then_some((path, file))
    }

    fn metadata(&self, path: &Path) -> io::Result<FileMetadata> {
        let path = path.to_str().ok_or(io::ErrorKind::NotFound)?;
        match self.find(path) {
            Some((_, file)) => Ok(FileMetadata::new(file, !file, false)),
            None => Err(io::ErrorKind::NotFound.into()),
        }
    }
}

struct SnapshotFs(Arc<Files>);

impl FileSystem for SnapshotFs {
    fn new() -> Self {
        SnapshotFs(Arc::default())
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.read_to_string(path).map(String::into_bytes)
    }

    fn read_to_string(&self, path: &Path) -> io::Result<String> {
        match path.to_str().and_then(|p| self.0.find(p)).and_then(|(p, _)| self.0.files.get(&p)) {
            Some(Some(text)) => Ok(text.to_string()),
            Some(None) => Err(io::Error::new(io::ErrorKind::Unsupported, "slopzero does not read this file")),
            None => Err(io::ErrorKind::NotFound.into()),
        }
    }

    fn metadata(&self, path: &Path) -> io::Result<FileMetadata> {
        self.0.metadata(path)
    }

    fn symlink_metadata(&self, path: &Path) -> io::Result<FileMetadata> {
        self.0.metadata(path)
    }

    fn read_link(&self, _: &Path) -> Result<PathBuf, ResolveError> {
        Err(io::Error::from(io::ErrorKind::InvalidInput).into())
    }

    fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        self.0.metadata(path).map(|_| path.to_path_buf())
    }
}

/// A file a package manifest makes public, or a pattern of them.
pub enum Entry {
    File(RepoPath),
    /// An `exports` subpath pattern (`./icons/*`): every file whose path starts with this.
    Prefix(String),
}

pub struct Resolver {
    resolvers: BTreeMap<(Runtime, Edge), ResolverGeneric<SnapshotFs>>,
    files: Arc<Files>,
    /// Every package, sorted by directory.
    packages: Vec<Package>,
    members: BTreeMap<String, Package>,
}

impl Resolver {
    pub fn new(snapshot: &Snapshot, workspace: &Workspace) -> Self {
        let files = Arc::new(Files::new(snapshot));
        let alias = |from: &str, to: &[&str]| (from.to_string(), to.iter().map(|s| s.to_string()).collect());
        let options = ResolveOptions {
            tsconfig: Some(TsconfigDiscovery::Auto),
            extension_alias: vec![
                alias(".js", &[".ts", ".tsx", ".js"]),
                alias(".jsx", &[".tsx", ".jsx"]),
                alias(".mjs", &[".mts", ".mjs"]),
                alias(".cjs", &[".cts", ".cjs"]),
            ],
            extensions: [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".json"].map(String::from).to_vec(),

            builtin_modules: true,
            symlinks: false,
            ..ResolveOptions::default()
        };
        let members = workspace.packages.iter().filter(|p| p.member).filter_map(|p| Some((p.name.clone()?, p.clone()))).collect();
        let mut resolvers = BTreeMap::new();
        for host in [Runtime::Node, Runtime::Browser] {
            for edge in [Edge::Import, Edge::Require, Edge::Type] {
                let mut options = options.clone();
                options.condition_names = conditions(host, edge).map(String::from).to_vec();
                options.main_fields = match edge {
                    Edge::Type => vec!["types".into(), "typings".into()],
                    Edge::Require => vec!["main".into()],
                    _ => vec!["module".into(), "main".into()],
                };
                resolvers.insert((host, edge), ResolverGeneric::new_with_file_system(SnapshotFs(files.clone()), options));
            }
        }
        Resolver { resolvers, files, packages: workspace.packages.clone(), members }
    }

    /// Node built-ins, then TypeScript's own resolution (relative, tsconfig `paths`, package
    /// `imports`), then workspace packages by name through their manifest, then other packages.
    pub fn resolve(&self, from: &RepoPath, specifier: &str) -> Resolution {
        let host = Runtime::of(from.as_str())[0];
        let edge = if from.as_str().ends_with(".cts") || from.as_str().ends_with(".cjs") { Edge::Require } else { Edge::Import };
        self.resolve_edge(from, specifier, host, edge)
    }

    pub fn resolve_import(&self, from: &RepoPath, import: &crate::model::Import) -> Resolution {
        let Some(edge) = Edge::of(import) else { return self.resolve(from, &import.specifier) };
        let host = Runtime::of(from.as_str())[0];
        self.resolve_edge(from, &import.specifier, host, edge)
    }

    pub fn resolve_edge(&self, from: &RepoPath, specifier: &str, host: Runtime, edge: Edge) -> Resolution {
        let edge = match edge {
            Edge::Dynamic | Edge::SideEffect => Edge::Import,
            other => other,
        };
        match self.resolvers[&(host, edge)].resolve_file(format!("/{from}"), specifier) {
            Ok(found) => return self.classify(found.path()),
            Err(ResolveError::Builtin { .. }) => return Resolution::Builtin,
            Err(_) => {}
        }
        if specifier.starts_with('.') {
            return self.built_relative(from, specifier).map_or(Resolution::Unresolved, Resolution::File);
        }
        if specifier.contains(':') {
            return Resolution::External(specifier.to_string());
        }
        let Some((name, subpath)) = package_name(specifier) else { return Resolution::Unresolved };
        match self.members.get(name) {
            Some(package) if self.links(from, name, package) => {
                self.entry(package, &subpath, host, edge).map_or(Resolution::Unresolved, Resolution::File)
            }
            _ => Resolution::External(name.to_string()),
        }
    }

    /// A relative import of a build output, as a root-level shim (`require('./dist/x.js')`) has:
    /// the source it is built from.
    fn built_relative(&self, from: &RepoPath, specifier: &str) -> Option<RepoPath> {
        let package = self.packages.iter().filter(|p| from.is_under(&p.dir)).max_by_key(|p| p.dir.len())?;
        let path = workspace::join(workspace::parent(from.as_str()), specifier)?;
        let in_package = if package.dir.is_empty() { path.as_str() } else { path.strip_prefix(&format!("{}/", package.dir))? };
        self.source_of(package, in_package)
    }

    /// Whether the importer gets the workspace package `name`: it asks for a local copy, for any
    /// version, for that package's version, or does not list the name and gets the hoisted link.
    fn links(&self, from: &RepoPath, name: &str, package: &Package) -> bool {
        let importer = self.packages.iter().filter(|p| from.is_under(&p.dir)).max_by_key(|p| p.dir.len());
        let Some(range) = importer.and_then(|p| p.dependency(name)) else { return true };
        LOCAL_PROTOCOLS.iter().any(|p| range.starts_with(p))
            || range == "*"
            || package.manifest["version"].as_str().is_some_and(|v| range.contains(v))
    }

    /// A found file, by its real path when it was found through a symlink.
    fn classify(&self, path: &Path) -> Resolution {
        let path = path.to_string_lossy();
        let real = self.files.find(&path).map_or(path.to_string(), |(real, _)| real);
        let path = RepoPath::new(real.trim_start_matches('/'));
        if workspace::is_source(&path) { Resolution::File(path) } else { Resolution::Asset }
    }

    fn exists(&self, path: &str) -> bool {
        self.files.find(&format!("/{path}")).is_some_and(|(_, file)| file)
    }

    /// Every file a manifest names as an entry: `exports`, `main`, `module`, `types`, `browser`, `bin`.
    pub fn entries(&self, package: &Package) -> Vec<Entry> {
        let manifest = &package.manifest;
        let mut targets = Vec::new();
        for field in ["exports", "main", "module", "types", "typings", "browser", "bin"] {
            strings(&manifest[field], &mut targets);
        }
        let mut entries = Vec::new();
        for target in targets {
            match target.split_once('*') {
                Some((prefix, _)) => {
                    let Some(path) = workspace::join(&package.dir, prefix) else { continue };
                    let stems = match prefix.ends_with('/') {
                        true => self
                            .source_stems(package, &format!("{path}/"))
                            .into_iter()
                            .map(|s| format!("{}/", s.trim_end_matches('/')))
                            .collect(),
                        false => self.source_stems(package, &path),
                    };
                    entries.extend(stems.into_iter().map(Entry::Prefix));
                }
                None => entries.extend(self.source_of(package, &target).map(Entry::File)),
            }
        }
        entries
    }

    /// The source file behind a workspace package's entry for `subpath` (`.` or `./button`).
    fn entry(&self, package: &Package, subpath: &str, host: Runtime, edge: Edge) -> Option<RepoPath> {
        let exports = &package.manifest["exports"];
        let targets = if !exports.is_null() {
            export_targets(exports, subpath, &conditions(host, edge))
        } else if subpath == "." {
            let fields: &[&str] = match edge {
                Edge::Type => &["types", "typings"],
                Edge::Require => &["main"],
                _ => &["module", "main", "types", "typings"],
            };
            let fields = fields.iter().filter_map(|f| package.manifest[*f].as_str());
            fields.map(String::from).chain(["index".to_string()]).collect()
        } else {
            vec![subpath.to_string()]
        };
        targets.iter().find_map(|t| self.source_of(package, t))
    }

    /// The source a target is built from: the build directory swapped for the source directory
    /// and the built extension for a source one. Failing that, the target itself when it is a
    /// source file, then the target with a source extension.
    pub fn source_of(&self, package: &Package, target: &str) -> Option<RepoPath> {
        let path = workspace::join(&package.dir, target)?;
        let mut stems = self.source_stems(package, &path);
        let own_stem = stems.remove(0);
        let with_extensions = |stem: &str| {
            let files = SOURCE_EXTENSIONS.iter().map(move |e| format!("{stem}{e}"));
            files.chain(SOURCE_EXTENSIONS.iter().map(move |e| format!("{stem}/index{e}"))).collect::<Vec<_>>()
        };
        let swapped = stems.iter().flat_map(|stem| with_extensions(stem));
        let itself = std::iter::once(path.clone()).filter(|p| workspace::is_source(&RepoPath::new(p.as_str())));
        let candidates = swapped.chain(itself).chain(with_extensions(&own_stem));
        candidates.into_iter().find(|c| self.exists(c)).map(RepoPath::new)
    }

    /// `path` without a built extension, and the same with the build directory swapped for the source one.
    fn source_stems(&self, package: &Package, path: &str) -> Vec<String> {
        let stem = BUILT_EXTENSIONS.iter().find_map(|e| path.strip_suffix(e)).unwrap_or(path);
        let mut stems = vec![stem.to_string()];
        let in_package = if package.dir.is_empty() {
            stem
        } else {
            match stem.strip_prefix(&format!("{}/", package.dir)) {
                Some(rest) => rest,
                None => return stems,
            }
        };
        let source_dir = package.root_dir.clone().unwrap_or_else(|| {
            let src = workspace::join(&package.dir, "src").unwrap_or_default();
            if self.files.dirs.contains(&format!("/{src}")) { src } else { package.dir.clone() }
        });
        let out_dir = package.out_dir.as_deref().and_then(|out| {
            let relative = if package.dir.is_empty() { out } else { out.strip_prefix(&format!("{}/", package.dir))? };
            in_package.strip_prefix(&format!("{relative}/"))
        });
        let built = out_dir.or_else(|| {
            let (first, rest) = in_package.split_once('/')?;
            BUILT_DIRS.contains(&first).then(|| match rest.split_once('/') {
                Some((flavor, inner)) if workspace::BUILT_FLAVORS.contains(&flavor) => inner,
                _ => rest,
            })
        });
        if let Some(inner) = built {
            stems.extend(workspace::join(&source_dir, inner));
            if source_dir != package.dir {
                stems.extend(workspace::join(&package.dir, inner));
            }
        }
        stems
    }
}

/// `@scope/name/sub` → (`@scope/name`, `./sub`); `None` for anything that is not a package name.
fn package_name(specifier: &str) -> Option<(&str, String)> {
    let end = if specifier.starts_with('@') {
        let slash = specifier.find('/').filter(|i| *i > 1)?;
        specifier[slash + 1..].find('/').map_or(specifier.len(), |i| slash + 1 + i)
    } else {
        specifier.find('/').unwrap_or(specifier.len())
    };
    let name = &specifier[..end];
    let first = name.trim_start_matches('@').chars().next()?;
    if !(first.is_ascii_alphanumeric()) || name.ends_with('/') {
        return None;
    }
    let subpath = match &specifier[end..] {
        "" => ".".to_string(),
        rest => format!(".{rest}"),
    };
    Some((name, subpath))
}

/// Every target `exports` gives for `subpath`, in condition order; a `*` pattern is expanded.
fn export_targets(exports: &Value, subpath: &str, conditions: &[&str]) -> Vec<String> {
    let map = match exports {
        Value::Object(map) if map.keys().any(|k| k.starts_with('.')) => map,
        _ if subpath == "." => return condition_targets(exports, conditions),
        _ => return Vec::new(),
    };
    if let Some(value) = map.get(subpath) {
        return condition_targets(value, conditions);
    }
    let best = map
        .iter()
        .filter_map(|(key, value)| {
            let (prefix, suffix) = key.split_once('*')?;
            let star = subpath.strip_prefix(prefix)?.strip_suffix(suffix)?;
            Some((prefix.len(), star, value))
        })
        .max_by_key(|(len, ..)| *len);
    best.map_or_else(Vec::new, |(_, star, value)| condition_targets(value, conditions).into_iter().map(|t| t.replace('*', star)).collect())
}

/// Every string in a manifest field, in document order.
fn strings(value: &Value, out: &mut Vec<String>) {
    match value {
        Value::String(s) => out.push(s.clone()),
        Value::Array(items) => items.iter().for_each(|v| strings(v, out)),
        Value::Object(map) => map.values().for_each(|v| strings(v, out)),
        _ => {}
    }
}

fn condition_targets(value: &Value, conditions: &[&str]) -> Vec<String> {
    match value {
        Value::String(s) => vec![s.clone()],
        Value::Array(items) => items.iter().flat_map(|item| condition_targets(item, conditions)).collect(),
        // The condition set is unordered. The manifest chooses the first eligible branch.
        Value::Object(map) => {
            for (key, item) in map {
                if conditions.contains(&key.as_str()) {
                    let targets = condition_targets(item, conditions);
                    if item.is_null() || !targets.is_empty() {
                        return targets;
                    }
                }
            }
            Vec::new()
        }
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn resolver(files: &[(&str, &str)]) -> Resolver {
        let snapshot = Snapshot::from_texts(files);
        Resolver::new(&snapshot, &Workspace::discover(&snapshot))
    }

    fn file(path: &str) -> Resolution {
        Resolution::File(RepoPath::new(path))
    }

    fn resolve(r: &Resolver, from: &str, specifier: &str) -> Resolution {
        r.resolve(&RepoPath::new(from), specifier)
    }

    #[test]
    fn manifest_order_selects_each_loader_before_the_default() {
        let r = resolver(&[
            ("package.json", r#"{"workspaces":["packages/*"]}"#),
            ("app.ts", ""),
            (
                "packages/dual/package.json",
                r#"{"name":"dual","exports":{"import":{"browser":"./web.js","default":"./esm.js"},"require":"./cjs.js","node":"./unused.js"}}"#,
            ),
            ("packages/dual/web.ts", ""),
            ("packages/dual/esm.ts", ""),
            ("packages/dual/cjs.ts", ""),
            ("packages/dual/unused.ts", ""),
        ]);
        for (host, edge, name) in
            [(Runtime::Browser, Edge::Import, "web"), (Runtime::Node, Edge::Dynamic, "esm"), (Runtime::Node, Edge::Require, "cjs")]
        {
            assert_eq!(r.resolve_edge(&RepoPath::new("app.ts"), "dual", host, edge), file(&format!("packages/dual/{name}.ts")));
        }
    }

    #[test]
    fn resolves_relative_aliases_and_extension_swaps() {
        let r = resolver(&[
            ("tsconfig.base.json", r#"{ "compilerOptions": { "baseUrl": ".", "paths": { "@/*": ["src/*"], "~lib/*": ["src/lib/*"] } } }"#),
            ("tsconfig.json", "{ // app\n \"extends\": \"./tsconfig.base.json\" }"),
            ("package.json", r##"{ "name": "app", "imports": { "#lib/*": "./src/lib/*.ts" } }"##),
            ("src/lib/a.ts", ""),
            ("src/b.tsx", ""),
            ("src/c.ts", ""),
            ("src/c/index.ts", ""),
            ("src/d/index.ts", ""),
            ("src/data.json", "{}"),
            ("src/main.ts", ""),
        ]);
        for (specifier, expected) in [
            ("@/lib/a", file("src/lib/a.ts")),
            ("~lib/a", file("src/lib/a.ts")),
            ("#lib/a", file("src/lib/a.ts")),
            ("./b.js", file("src/b.tsx")),
            ("./c", file("src/c.ts")),
            ("./d", file("src/d/index.ts")),
            ("./data.json", Resolution::Asset),
            ("node:fs", Resolution::Builtin),
            ("path", Resolution::Builtin),
            ("react", Resolution::External("react".into())),
            ("@tanstack/react-query/devtools", Resolution::External("@tanstack/react-query".into())),
            ("virtual:routes", Resolution::External("virtual:routes".into())),
            ("./missing", Resolution::Unresolved),
            ("@/missing", Resolution::Unresolved),
        ] {
            assert_eq!(resolve(&r, "src/main.ts", specifier), expected, "{specifier}");
        }
    }

    #[test]
    fn a_file_wins_over_a_directory_index_on_every_run() {
        for _ in 0..20 {
            let r = resolver(&[("src/c/index.ts", ""), ("src/c.ts", ""), ("src/main.ts", "")]);
            assert_eq!(resolve(&r, "src/main.ts", "./c"), file("src/c.ts"));
        }
    }

    #[test]
    fn resolves_workspace_packages_without_node_modules() {
        let r = resolver(&[
            ("pnpm-workspace.yaml", "packages:\n  - packages/*\n"),
            ("packages/ui/package.json", r#"{ "name": "@acme/ui", "exports": { ".": "./dist/index.js", "./*": "./dist/*.js" } }"#),
            ("packages/ui/src/index.ts", ""),
            ("packages/ui/src/button.tsx", ""),
            ("packages/app/package.json", r#"{ "name": "@acme/app", "private": true }"#),
            ("packages/app/src/main.ts", ""),
        ]);
        assert_eq!(resolve(&r, "packages/app/src/main.ts", "@acme/ui"), file("packages/ui/src/index.ts"));
        assert_eq!(resolve(&r, "packages/app/src/main.ts", "@acme/ui/button"), file("packages/ui/src/button.tsx"));
        assert_eq!(resolve(&r, "packages/ui/src/index.ts", "@acme/ui/button"), file("packages/ui/src/button.tsx"));
        assert_eq!(resolve(&r, "packages/app/src/main.ts", "@acme/ui/missing"), Resolution::Unresolved);
    }

    /// Example packages named after their framework must not capture imports of the framework.
    #[test]
    fn a_registry_dependency_wins_over_a_workspace_package_of_the_same_name() {
        let r = resolver(&[
            ("pnpm-workspace.yaml", "packages:\n  - examples/*\n  - packages/*\n"),
            (
                "examples/react/package.json",
                r#"{ "name": "react", "version": "0.0.0", "dependencies": { "react": "^19.0.0", "lib": "workspace:*" } }"#,
            ),
            ("examples/react/src/main.tsx", ""),
            (
                "packages/lib/package.json",
                r#"{ "name": "lib", "version": "1.2.0", "main": "src/index.ts", "devDependencies": { "react": "^19.0.0" } }"#,
            ),
            ("packages/lib/src/index.ts", ""),
            ("packages/other/package.json", r#"{ "name": "other", "dependencies": { "lib": "^1.2.0" } }"#),
            ("packages/other/index.ts", ""),
        ]);
        assert_eq!(resolve(&r, "examples/react/src/main.tsx", "react"), Resolution::External("react".into()));
        assert_eq!(resolve(&r, "packages/lib/src/index.ts", "react"), Resolution::External("react".into()));
        assert_eq!(resolve(&r, "examples/react/src/main.tsx", "lib"), file("packages/lib/src/index.ts"));
        assert_eq!(resolve(&r, "packages/other/index.ts", "lib"), file("packages/lib/src/index.ts"));
    }

    #[test]
    fn an_uninstalled_tsconfig_base_keeps_relative_imports() {
        let r = resolver(&[
            ("tsconfig.json", r#"{ "extends": "@tsconfig/node20/tsconfig.json", "compilerOptions": { "paths": { "@/*": ["./src/*"] } } }"#),
            ("src/a.ts", ""),
            ("src/main.ts", ""),
        ]);
        assert_eq!(resolve(&r, "src/main.ts", "./a"), file("src/a.ts"));
        assert_eq!(resolve(&r, "src/main.ts", "@/a"), file("src/a.ts"));
    }

    /// The manifest shapes of the owner's packages.
    #[test]
    fn maps_real_manifest_shapes_to_sources() {
        let r = resolver(&[
            ("package.json", r#"{ "workspaces": ["packages/*"] }"#),
            (
                "packages/vike-react/package.json",
                r#"{ "name": "vike-react", "exports": { "./config": "./dist/config.js", "./__internal/integration/onRenderHtml": "./dist/integration/onRenderHtml.js" } }"#,
            ),
            ("packages/vike-react/src/config.ts", ""),
            ("packages/vike-react/src/integration/onRenderHtml.tsx", ""),
            (
                "packages/zqs/package.json",
                r#"{ "name": "zustand-querystring", "exports": { ".": { "types": "./dist/index.d.ts", "import": "./dist/index.mjs", "require": "./dist/index.js" } } }"#,
            ),
            ("packages/zqs/src/index.ts", ""),
            ("packages/auth/package.json", r#"{ "name": "@app/auth", "private": true, "exports": { ".": "./index.ts" } }"#),
            ("packages/auth/index.ts", ""),
            ("packages/logging/package.json", r#"{ "name": "@nitedani/logging-core", "main": "lib/esm/index.js" }"#),
            ("packages/logging/src/index.ts", ""),
            ("packages/built/package.json", r#"{ "name": "built", "main": "out/index.js" }"#),
            ("packages/built/tsconfig.json", r#"{ "compilerOptions": { "outDir": "out", "rootDir": "lib" } }"#),
            ("packages/built/lib/index.ts", ""),
            ("main.ts", ""),
        ]);
        for (specifier, expected) in [
            ("vike-react/config", "packages/vike-react/src/config.ts"),
            ("vike-react/__internal/integration/onRenderHtml", "packages/vike-react/src/integration/onRenderHtml.tsx"),
            ("zustand-querystring", "packages/zqs/src/index.ts"),
            ("@app/auth", "packages/auth/index.ts"),
            ("@nitedani/logging-core", "packages/logging/src/index.ts"),
            ("built", "packages/built/lib/index.ts"),
        ] {
            assert_eq!(resolve(&r, "main.ts", specifier), file(expected), "{specifier}");
        }
        assert_eq!(resolve(&r, "main.ts", "vike-react"), Resolution::Unresolved, "no `.` export");
    }

    #[test]
    fn a_relative_import_of_a_build_output_reaches_its_source() {
        let r = resolver(&[
            ("packages/vike-react/package.json", r#"{ "name": "vike-react" }"#),
            ("packages/vike-react/RenderErrorPage.js", ""),
            ("packages/vike-react/src/components/RenderErrorPage.tsx", ""),
            ("packages/vike-react/src/server.ts", ""),
        ]);
        let shim = "packages/vike-react/RenderErrorPage.js";
        let source = file("packages/vike-react/src/components/RenderErrorPage.tsx");
        assert_eq!(resolve(&r, shim, "./dist/components/RenderErrorPage.js"), source);
        assert_eq!(resolve(&r, shim, "./build/server.js"), file("packages/vike-react/src/server.ts"));
        assert_eq!(resolve(&r, shim, "./lib/esm/server.js"), file("packages/vike-react/src/server.ts"));
        assert_eq!(resolve(&r, shim, "./dist/missing.js"), Resolution::Unresolved);
    }
}
