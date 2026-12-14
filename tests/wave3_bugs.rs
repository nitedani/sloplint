//! Astra Wave 3 (Stream W3-C): registry, corpus coverage, and edge-case precision tests for
//! `unquoted-json-template-interpolation`, `url-extension-check-with-query`, and
//! `socket-once-listener-leak`.

mod support;

use std::path::Path;
use support::{json, rules, slopzero, write};

const WAVE3_BUG_RULES: &[&str] = &["unquoted-json-template-interpolation", "url-extension-check-with-query", "socket-once-listener-leak"];

fn check_only(rule: &str, filename: &str, source: &str) -> Vec<String> {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), filename, source);
    rules(&json(td.path(), &["--only", rule, "--fail-on", "none"]).1)
}

#[test]
fn all_wave3_rules_registered_with_at_least_two_tp_and_fp_corpus_cases() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let listed = String::from_utf8(slopzero(&corpus, &["--list-rules"]).stdout).unwrap();
    for id in WAVE3_BUG_RULES {
        assert!(listed.lines().any(|l| l.split_whitespace().next() == Some(id)), "`{id}` is not registered");
        for side in ["tp", "fp"] {
            let cases = std::fs::read_dir(corpus.join(id).join(side)).map_or(0, Iterator::count);
            assert!(cases >= 2, "`{id}` needs at least 2 {side}/ corpus cases, found {cases}");
        }
    }
}

#[test]
fn unquoted_json_template_interpolation_edges() {
    let r = "unquoted-json-template-interpolation";

    // TP: object, multiline object, array, array of objects, local dynamic var
    assert_eq!(
        check_only(
            r,
            "src/api.ts",
            r#"
export function badResponses(url: string, msg: string, actor: string) {
  const a = `{"error":"${url}"}`
  const b = `{
    "message": "${msg}",
    "code": 400
  }`
  const c = `["${actor}", "ok"]`
  const d = `[{"id": "${actor}"}]`
  const detail = msg.trim()
  const e = `{"detail": "Failed: ${detail}"}`
  return [a, b, c, d, e]
}
"#
        ),
        vec![r, r, r, r, r]
    );

    // FP: JSON.stringify outside quotes, sanitizers, safe primitives/unions, non-JSON templates
    assert!(
        check_only(
            r,
            "src/safe.ts",
            r#"
type Mode = 'fast' | 'slow'
enum Level {
  Info = 'info',
  Warn = 'warn',
}
declare function escapeJson(s: string): string
declare function gql(strings: TemplateStringsArray, ...vals: string[]): string

export function safeResponses(
  url: string,
  msg: string,
  items: string[],
  rawNum: string,
  mode: Mode,
  level: Level,
  flag: boolean,
) {
  const a = `{"error":${JSON.stringify(url)},"code":400}`
  const b = `{"url":"${encodeURIComponent(url)}"}`
  const c = `{"msg":"${escapeJson(msg)}"}`
  const safeVar = escapeJson(msg)
  const d = `{"msg":"${safeVar}"}`
  const e = `{"msg":"${msg.replace(/\\/g, '\\\\').replace(/"/g, '\\"')}"}`
  const f = `{"n":"${Number(rawNum)}","ts":"${Date.now()}","len":"${items.length}","t":"${typeof url}","ok":"${flag}","m":"${mode}","l":"${level}"}`
  const css = `[data-url="${url}"]`
  const query = gql`{"user": "${url}"}`
  const plain = `hello "${msg}"`
  return [a, b, c, d, e, f, css, query, plain]
}
"#
        )
        .is_empty()
    );

    // FP: skipped in test, fixture, snapshot, and codegen files
    for path in ["src/api.test.ts", "src/fixtures/json.ts", "src/__snapshots__/snap.ts", "src/codegen/emit.ts"] {
        assert!(
            check_only(
                r,
                path,
                r#"
export function build(url: string) {
  return `{"error":"${url}"}`
}
"#
            )
            .is_empty(),
            "should skip {path}"
        );
    }
}

#[test]
fn url_extension_check_with_query_edges() {
    let r = "url-extension-check-with-query";

    // TP: req/request/ctx/event.url, originalUrl, href, named URL params, extname, destructured, optional chain
    assert_eq!(
        check_only(
            r,
            "src/router.ts",
            r#"
import path, { extname } from 'node:path'

export function checkAll(
  req: { url: string; originalUrl: string },
  request: { url?: string },
  ctx: { url: string },
  event: { url: string },
  url: string,
  requestUrl: string,
  href: string,
) {
  const { url: destructured } = req
  return [
    req.url.endsWith('.md'),
    request.url?.endsWith('.js'),
    ctx.url.toLowerCase().endsWith('.css'),
    event.url.endsWith('.html'),
    req.originalUrl.endsWith('.json'),
    path.extname(req.url),
    extname(url),
    requestUrl.endsWith('.tsx'),
    href.endsWith('.wasm'),
    destructured.endsWith('.svg'),
  ]
}
"#
        ),
        vec![r; 9]
    );

    // FP: .pathname, stripped query/hash, local fs paths, enclosing guard, non-extension suffix, URL object type, tests
    assert!(
        check_only(
            r,
            "src/safe-router.ts",
            r#"
import path, { extname } from 'node:path'

export function checkSafe(
  req: { url: string },
  url: string,
  parsedUrl: URL,
  filePath: string,
  filename: string,
  file: string,
  id: string,
  p: string,
) {
  const pathname = new URL(req.url, 'http://localhost').pathname
  const splitClean = req.url.split('?')[0] ?? ''
  const replacedClean = req.url.replace(/[?#].*$/, '')
  let mutated = req.url
  const q = mutated.indexOf('?')
  if (q !== -1) {
    mutated = mutated.slice(0, q)
  }
  const guarded = !url.includes('?') && url.endsWith('.md')
  let blockGuarded = false
  if (!url.includes('?')) {
    blockGuarded = url.endsWith('.js')
  }
  return [
    pathname.endsWith('.md'),
    parsedUrl.pathname.endsWith('.js'),
    splitClean.endsWith('.css'),
    replacedClean.endsWith('.html'),
    mutated.endsWith('.png'),
    path.extname(pathname),
    extname(filePath),
    filename.endsWith('.ts'),
    file.endsWith('.json'),
    id.endsWith('.tsx'),
    p.endsWith('.js'),
    req.url.endsWith('/api'),
    req.url.endsWith('.tooLongExtension'),
    guarded,
    blockGuarded,
  ]
}

export function earlyReturnGuarded(reqUrl: string) {
  if (reqUrl.includes('?')) return false
  return reqUrl.endsWith('.md')
}

export function elseBranchGuarded(reqUrl: string) {
  if (reqUrl.includes('?')) {
    return false
  } else {
    return reqUrl.endsWith('.md')
  }
}
"#
        )
        .is_empty()
    );

    // TP: positive query guard in consequent does NOT mean query is absent
    assert_eq!(
        check_only(
            r,
            "src/wrong-guard.ts",
            r#"
export function wrongGuard(url: string) {
  if (url.includes('?')) {
    return url.endsWith('.md')
  }
  return false
}
"#
        ),
        vec![r]
    );

    assert!(
        check_only(
            r,
            "src/router.test.ts",
            r#"
export function check(req: { url: string }) {
  return req.url.endsWith('.md')
}
"#
        )
        .is_empty()
    );
}

#[test]
fn socket_once_listener_leak_edges() {
    let r = "socket-once-listener-leak";

    // TP: req.socket.once, res.socket.once, optional chain, bare socket/netSocket/rawSocket, mismatched event cleanup
    assert_eq!(
        check_only(
            r,
            "src/server.ts",
            r#"
interface Sock {
  once(ev: string, fn: (...args: unknown[]) => void): void
  off(ev: string, fn: (...args: unknown[]) => void): void
  removeListener(ev: string, fn: (...args: unknown[]) => void): void
}

export function leaks(req: { socket?: Sock }, res: { socket: Sock }, socket: Sock, netSocket: Sock, rawSocket: Sock, cb: () => void) {
  req.socket?.once('close', cb)
  res.socket.once('error', cb)
  socket.once('end', cb)
  netSocket.once('finish', cb)
  rawSocket.once('close', cb)
}

export function wrongEventCleanup(req: { socket: Sock }, onClose: () => void, onError: () => void) {
  req.socket.once('close', onClose)
  req.socket.off('error', onError)
}
"#
        ),
        vec![r, r, r, r, r, r]
    );

    // FP: cleaned up with off / removeListener / removeAllListeners, finally, outer Promise cleanup, returned teardown,
    //     generic EventEmitter, server.on('connection'), fresh net.connect, non-lifecycle events, test files
    assert!(
        check_only(
            r,
            "src/safe-server.ts",
            r#"
import net from 'node:net'

interface Sock {
  once(ev: string, fn: (...args: unknown[]) => void): void
  off(ev: string, fn: (...args: unknown[]) => void): void
  removeListener(ev: string, fn: (...args: unknown[]) => void): void
  removeAllListeners(ev?: string): void
}

interface Emitter {
  once(ev: string, fn: () => void): void
}

export async function cleanedInFinally(req: { socket: Sock }, run: () => Promise<void>) {
  const onClose = () => {}
  req.socket.once('close', onClose)
  try {
    await run()
  } finally {
    req.socket.off('close', onClose)
  }
}

export async function cleanedOutsidePromise(res: { socket: Sock; once(ev: string, cb: () => void): void }) {
  const onErr = () => {}
  try {
    await new Promise<void>((resolve) => {
      res.socket.once('error', onErr)
      res.once('finish', resolve)
    })
  } finally {
    res.socket.removeListener('error', onErr)
  }
}

export function cleanedViaAlias(req: { socket: Sock }, cb: () => void) {
  const s = req.socket
  req.socket.once('close', cb)
  s.removeAllListeners()
}

export function returnedCleanup(socket: Sock, cb: () => void) {
  socket.once('close', cb)
  return () => socket.off('close', cb)
}

export function genericAndPerConnection(emitter: Emitter, server: { on(ev: string, cb: (s: Sock) => void): void }, cb: () => void) {
  emitter.once('close', cb)
  server.on('connection', (socket) => {
    socket.once('close', cb)
  })
}

export function freshClientDial(cb: () => void) {
  const socket = net.connect(8080)
  socket.once('error', cb)
  return socket
}

export function bareConnectAndUpgradeClose(server: { on(ev: string, cb: (r: unknown, s: Sock) => void): void }, cb: () => void) {
  const socket = connect(8080, '127.0.0.1')
  socket.once('error', cb)
  server.on('upgrade', (_req, sock) => {
    sock.once('finish', cb)
    sock.end('HTTP/1.1 400 Bad Request\r\n\r\n')
  })
}

export function nonLifecycleEvent(socket: Sock, cb: () => void) {
  socket.once('data', cb)
}
"#
        )
        .is_empty()
    );

    assert!(
        check_only(
            r,
            "src/server.test.ts",
            r#"
export function f(req: { socket: { once(e: string, cb: () => void): void } }, cb: () => void) {
  req.socket.once('close', cb)
}
"#
        )
        .is_empty()
    );
}
