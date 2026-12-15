use std::path::Path;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-env=SLOPZERO_TARGET={}", std::env::var("TARGET").unwrap());
    let version = std::env::var("CARGO_PKG_VERSION").unwrap();
    let version = match commit() {
        Some(sha) => format!("{version} ({sha})"),
        None => version,
    };
    println!("cargo:rustc-env=SLOPZERO_VERSION={version}");
}

/// The short hash of the commit the crate is built from, when it is built from its own git
/// checkout; a published crate has none, and may sit inside someone else's repository.
fn commit() -> Option<String> {
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR").ok()?;
    let top = git(&["rev-parse", "--show-toplevel"])?;
    if Path::new(&top).canonicalize().ok()? != Path::new(&manifest_dir).canonicalize().ok()? {
        return None;
    }
    let git_dir = git(&["rev-parse", "--git-dir"])?;
    let common_dir = git(&["rev-parse", "--git-common-dir"])?;
    let mut watched = vec![Path::new(&git_dir).join("HEAD"), Path::new(&common_dir).join("packed-refs")];
    if let Some(branch) = git(&["symbolic-ref", "-q", "HEAD"]) {
        let ref_path = Path::new(&common_dir).join(&branch);
        if ref_path.exists() {
            watched.push(ref_path);
        } else if let Some(parent) = ref_path.parent() {
            // Packed branches have no loose ref file yet; watch the directory so creating it retriggers build.rs.
            watched.push(parent.to_path_buf());
        }
    }
    for path in watched.iter().filter(|p| p.exists()) {
        println!("cargo:rerun-if-changed={}", path.display());
    }
    git(&["rev-parse", "--short", "HEAD"])
}

fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git").args(args).output().ok()?;
    let text = String::from_utf8(out.stdout).ok()?;
    out.status.success().then(|| text.trim().to_string()).filter(|t| !t.is_empty())
}
