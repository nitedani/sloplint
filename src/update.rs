//! Updating to the latest GitHub release: `--update`, and a detached check at most hourly on start.
//! Downloads go through `curl` and `tar`, and the archive must match the release's `SHA256SUMS`.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::time::Duration;

const REPO: &str = "nitedani/slopzero";
const CHECK_INTERVAL: Duration = Duration::from_secs(3600);
const CI_VARS: [&str; 6] = ["CI", "GITHUB_ACTIONS", "BUILDKITE", "GITLAB_CI", "CIRCLECI", "JENKINS_URL"];
const EXE: &str = if cfg!(windows) { "slopzero.exe" } else { "slopzero" };

/// Starts `slopzero --update --quiet` detached when a check is due, without waiting for it.
pub fn maybe_spawn_background() {
    let (Ok(exe), Some(cache)) = (env::current_exe(), cache_dir(env_var)) else { return };
    let stamp = cache.join("last-update-check");
    let since_last = fs::metadata(&stamp).and_then(|m| m.modified()).ok().and_then(|t| t.elapsed().ok());
    if !due(env_var, &exe, since_last) || fs::create_dir_all(&cache).and_then(|()| fs::write(&stamp, "")).is_err() {
        return;
    }
    let mut command = Command::new(exe);
    command.args(["--update", "--quiet"]).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    // Its own process group, so Ctrl-C on the lint doesn't kill a download halfway.
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut command, 0);
    // A check that cannot start only waits for the next one.
    let _ = command.spawn();
}

/// Replaces the binary with the latest release when it is newer; `quiet` prints nothing.
pub fn run(quiet: bool) -> Result<(), String> {
    let current = env!("CARGO_PKG_VERSION");
    let api = curl(
        &format!("https://api.github.com/repos/{REPO}/releases/latest"),
        &["--max-time", "10", "-H", "Accept: application/vnd.github+json"],
    )?;
    let release: serde_json::Value = serde_json::from_slice(&api).map_err(|e| format!("unreadable release from GitHub: {e}"))?;
    let tag = release["tag_name"].as_str().ok_or("the latest release has no tag")?;
    let latest = parse_version(tag).ok_or_else(|| format!("the latest release {tag} is not a stable version"))?;
    if parse_version(current).is_none_or(|current| latest <= current) {
        if !quiet {
            println!("slopzero {current} is up to date");
        }
        return Ok(());
    }
    let version = tag.trim_start_matches('v');

    let exe = env::current_exe().map_err(|e| format!("cannot locate the running binary: {e}"))?;
    let cache = cache_dir(env_var).ok_or("cannot find the cache directory: HOME, or LOCALAPPDATA on Windows, is not set")?;
    let install = install_target(&exe, &cache);
    let dir = install.binary.parent().ok_or("the binary has no directory")?;
    let scratch = Scratch(dir.join(format!(".slopzero-update-{}", process::id())));
    fs::create_dir_all(&scratch.0).map_err(|e| format!("cannot write to {}: {e}", dir.display()))?;

    let archive = archive_name(&release_target(env!("SLOPZERO_TARGET")));
    let download = format!("https://github.com/{REPO}/releases/download/{tag}");
    let sums = curl(&format!("{download}/SHA256SUMS"), &["--max-time", "60"])?;
    let bytes = curl(&format!("{download}/{archive}"), &["--max-time", "300"])?;
    verify(&String::from_utf8_lossy(&sums), &archive, &bytes)?;
    let archive_path = scratch.0.join(&archive);
    fs::write(&archive_path, &bytes).map_err(|e| format!("cannot write {}: {e}", archive_path.display()))?;
    let unpack = Command::new("tar")
        .arg(if cfg!(windows) { "-xf" } else { "-xzf" })
        .arg(&archive_path)
        .arg("-C")
        .arg(&scratch.0)
        .status()
        .map_err(|e| format!("cannot run tar: {e}"))?;
    let binary = scratch.0.join(EXE);
    if !unpack.success() || !binary.is_file() {
        return Err(format!("{archive} holds no {EXE}"));
    }
    #[cfg(unix)]
    fs::set_permissions(&binary, std::os::unix::fs::PermissionsExt::from_mode(0o755)).map_err(|e| e.to_string())?;
    let probe = Command::new(&binary).arg("--version").output().map_err(|e| format!("cannot run the downloaded binary: {e}"))?;
    let printed = String::from_utf8_lossy(&probe.stdout);
    // A build from a git checkout adds its commit: `slopzero 0.1.0 (c737f2f)`.
    let printed = printed.trim().split(" (").next().unwrap_or("");
    if printed != format!("slopzero {version}") {
        return Err(format!("the downloaded binary is not slopzero {version}"));
    }

    replace(&binary, &install.binary).map_err(|e| format!("cannot replace {}: {e}", install.binary.display()))?;
    if let Some(file) = &install.version_file {
        fs::write(file, version).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    }
    if !quiet {
        println!("updated slopzero {current} -> {version}");
    }
    Ok(())
}

/// Removes the download directory on every exit path.
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Where the new binary goes, and the file that names its version when the npm launcher picks it.
#[derive(Debug, PartialEq)]
struct Install {
    binary: PathBuf,
    version_file: Option<PathBuf>,
}

/// A binary npm installed stays as is, since `node_modules` may link into a shared store; the
/// update goes to the cache, where the launcher finds it. Any other binary is replaced in place.
fn install_target(exe: &Path, cache: &Path) -> Install {
    if exe.starts_with(cache) || exe.components().any(|c| c.as_os_str() == "node_modules") {
        let bin = cache.join("bin");
        return Install { binary: bin.join(EXE), version_file: Some(bin.join("version")) };
    }
    Install { binary: exe.to_path_buf(), version_file: None }
}

fn due(var: impl Fn(&str) -> Option<String>, exe: &Path, since_last: Option<Duration>) -> bool {
    let opted_out = var("SLOPZERO_NO_UPDATE").is_some_and(|v| v == "1" || v == "true");
    let in_ci = CI_VARS.iter().any(|name| var(name).is_some());
    let dev_build = exe.components().any(|c| c.as_os_str() == "target");
    !opted_out && !in_ci && !dev_build && since_last.is_none_or(|age| age >= CHECK_INTERVAL)
}

fn env_var(name: &str) -> Option<String> {
    env::var(name).ok().filter(|v| !v.is_empty())
}

fn cache_dir(var: impl Fn(&str) -> Option<String>) -> Option<PathBuf> {
    let base = if cfg!(windows) {
        var("LOCALAPPDATA").map(PathBuf::from)
    } else {
        var("XDG_CACHE_HOME").map(PathBuf::from).or_else(|| var("HOME").map(|home| Path::new(&home).join(".cache")))
    };
    base.map(|base| base.join("slopzero"))
}

/// `1.2.3` or `v1.2.3`; a pre-release is never an update.
fn parse_version(text: &str) -> Option<(u64, u64, u64)> {
    let core = text.strip_prefix('v').unwrap_or(text).split('+').next()?;
    let mut parts = core.split('.').map(|part| part.parse::<u64>().ok());
    let version = (parts.next()??, parts.next()??, parts.next()??);
    parts.next().is_none().then_some(version)
}

/// The release built for this target; a glibc Linux build takes the static musl one, which runs anywhere.
fn release_target(target: &str) -> String {
    target.replace("-linux-gnu", "-linux-musl")
}

fn archive_name(target: &str) -> String {
    if target.contains("windows") { format!("slopzero-{target}.zip") } else { format!("slopzero-{target}.tar.gz") }
}

fn verify(sums: &str, archive: &str, bytes: &[u8]) -> Result<(), String> {
    let expected = sums
        .lines()
        .find_map(|line| {
            let (hash, file) = line.split_once(' ')?;
            (file.trim_start_matches([' ', '*']) == archive).then_some(hash)
        })
        .ok_or_else(|| format!("SHA256SUMS lists no {archive}"))?;
    let actual = sha256_hex(bytes);
    if !expected.eq_ignore_ascii_case(&actual) {
        return Err(format!("{archive} has SHA-256 {actual}, but SHA256SUMS says {expected}"));
    }
    Ok(())
}

/// Windows cannot overwrite a running executable, but it can rename one out of the way.
fn replace(new: &Path, target: &Path) -> std::io::Result<()> {
    if cfg!(windows) && target.exists() {
        let old = target.with_extension("old");
        let _ = fs::remove_file(&old);
        fs::rename(target, &old)?;
    }
    fs::rename(new, target)
}

fn curl(url: &str, args: &[&str]) -> Result<Vec<u8>, String> {
    let out = Command::new("curl")
        .args(["-fsSL", "--connect-timeout", "10", "-H", "User-Agent: slopzero"])
        .args(args)
        .arg(url)
        .output()
        .map_err(|e| format!("cannot run curl: {e}"))?;
    if !out.status.success() {
        return Err(format!("cannot download {url}: {}", String::from_utf8_lossy(&out.stderr).trim()));
    }
    Ok(out.stdout)
}

/// SHA-256 per FIPS 180-4.
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
        0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
        0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
        0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
        0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
        0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut message = data.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&(data.len() as u64 * 8).to_be_bytes());
    for block in message.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (word, bytes) in w.iter_mut().zip(block.as_chunks::<4>().0) {
            *word = u32::from_be_bytes(*bytes);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for (k, w) in K.iter().zip(w) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = hh.wrapping_add(s1).wrapping_add((e & f) ^ (!e & g)).wrapping_add(*k).wrapping_add(w);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (hh, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (state, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *state = state.wrapping_add(add);
        }
    }
    h.iter().map(|word| format!("{word:08x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn env(pairs: &'static [(&'static str, &'static str)]) -> impl Fn(&str) -> Option<String> {
        move |name| pairs.iter().find(|(n, _)| *n == name).map(|(_, v)| v.to_string())
    }

    #[test]
    fn sha256_matches_the_nist_vectors() {
        assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        let two_blocks = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
        assert_eq!(sha256_hex(two_blocks), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    }

    #[test]
    fn versions_compare_numerically_and_skip_pre_releases() {
        assert_eq!(parse_version("v0.10.0"), Some((0, 10, 0)));
        assert_eq!(parse_version("1.2.3+build.5"), Some((1, 2, 3)));
        assert!(parse_version("v0.10.0") > parse_version("0.9.12"));
        for text in ["1.2.3-rc.1", "1.2", "1.2.3.4", "slopzero@1.2.3", ""] {
            assert_eq!(parse_version(text), None, "{text}");
        }
    }

    #[test]
    fn checksums_must_list_the_archive_and_match_it() {
        let archive = "slopzero-x86_64-unknown-linux-musl.tar.gz";
        let sums = format!(
            "{}  slopzero-aarch64-apple-darwin.tar.gz\nba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad *{archive}\n",
            "0".repeat(64)
        );
        assert_eq!(verify(&sums, archive, b"abc"), Ok(()));
        assert!(verify(&sums, archive, b"abd").unwrap_err().contains("but SHA256SUMS says ba7816bf"));
        assert!(verify(&sums, "slopzero-x86_64-pc-windows-msvc.zip", b"abc").unwrap_err().contains("lists no"));
        assert!(verify(&sums, "slopzero-x86_64-unknown-linux-musl.tar", b"abc").is_err());
    }

    #[test]
    fn a_glibc_build_downloads_the_musl_release() {
        assert_eq!(archive_name(&release_target("x86_64-unknown-linux-gnu")), "slopzero-x86_64-unknown-linux-musl.tar.gz");
        assert_eq!(archive_name(&release_target("aarch64-unknown-linux-gnu")), "slopzero-aarch64-unknown-linux-musl.tar.gz");
        assert_eq!(archive_name(&release_target("aarch64-apple-darwin")), "slopzero-aarch64-apple-darwin.tar.gz");
        assert_eq!(archive_name(&release_target("x86_64-pc-windows-msvc")), "slopzero-x86_64-pc-windows-msvc.zip");
    }

    #[test]
    fn background_checks_skip_ci_opt_outs_dev_builds_and_recent_checks() {
        let installed = Path::new("/home/u/.local/bin/slopzero");
        assert!(due(env(&[]), installed, None));
        assert!(due(env(&[]), installed, Some(CHECK_INTERVAL)));
        assert!(!due(env(&[]), installed, Some(Duration::from_secs(60))));
        assert!(!due(env(&[("GITHUB_ACTIONS", "true")]), installed, None));
        assert!(!due(env(&[("JENKINS_URL", "http://ci")]), installed, None));
        assert!(!due(env(&[("SLOPZERO_NO_UPDATE", "1")]), installed, None));
        assert!(!due(env(&[("SLOPZERO_NO_UPDATE", "true")]), installed, None));
        assert!(!due(env(&[]), Path::new("/src/slopzero/target/release/slopzero"), None));
    }

    #[test]
    fn the_cache_follows_xdg_then_home() {
        if cfg!(windows) {
            assert_eq!(
                cache_dir(env(&[("LOCALAPPDATA", r"C:\Users\u\AppData\Local")])),
                Some(PathBuf::from(r"C:\Users\u\AppData\Local\slopzero"))
            );
        } else {
            assert_eq!(cache_dir(env(&[("XDG_CACHE_HOME", "/x"), ("HOME", "/h")])), Some(PathBuf::from("/x/slopzero")));
            assert_eq!(cache_dir(env(&[("HOME", "/h")])), Some(PathBuf::from("/h/.cache/slopzero")));
            assert_eq!(cache_dir(env(&[])), None);
        }
    }

    #[test]
    fn npm_installs_update_into_the_cache_and_others_in_place() {
        let cache = Path::new("/h/.cache/slopzero");
        let cached = Install { binary: cache.join("bin").join(EXE), version_file: Some(cache.join("bin/version")) };
        let npm = Path::new("/p/node_modules/.pnpm/slopzero-linux-x64@0.0.1/node_modules/slopzero-linux-x64/bin/slopzero");
        assert_eq!(install_target(npm, cache), cached);
        assert_eq!(install_target(&cached.binary, cache), cached);
        let standalone = Path::new("/h/.local/bin/slopzero");
        assert_eq!(install_target(standalone, cache), Install { binary: standalone.to_path_buf(), version_file: None });
    }
}
