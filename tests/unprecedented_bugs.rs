//! Unprecedented Wave (Stream U2): registry, corpus coverage, and edge-case precision tests for
//! `test-order-state-leak`, `url-dot-segment-route-collapse`, and `dual-package-instanceof`.

mod support;

use std::path::Path;
use support::{json, rules, slopzero, write};

const UNPRECEDENTED_RULES: &[&str] = &["test-order-state-leak", "url-dot-segment-route-collapse", "dual-package-instanceof"];

fn check_only(rule: &str, filename: &str, source: &str) -> Vec<String> {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), filename, source);
    rules(&json(td.path(), &["--only", rule, "--fail-on", "none"]).1)
}

#[test]
fn all_three_rules_registered_with_at_least_two_tp_and_fp_corpus_cases() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let listed = String::from_utf8(slopzero(&corpus, &["--list-rules"]).stdout).unwrap();
    for id in UNPRECEDENTED_RULES {
        assert!(listed.lines().any(|l| l.split_whitespace().next() == Some(id)), "`{id}` is not registered");
        for side in ["tp", "fp"] {
            let cases = std::fs::read_dir(corpus.join(id).join(side)).map_or(0, Iterator::count);
            assert!(cases >= 2, "`{id}` needs at least 2 {side}/ corpus cases, found {cases}");
        }
    }
}

#[test]
fn test_order_state_leak_edges() {
    let r = "test-order-state-leak";

    // TP: globalThis / Date.now / imported singleton mutated in test without restore
    assert_eq!(
        check_only(
            r,
            "globals.test.ts",
            r#"
import { config } from './config'
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }

it('mutates globals and singleton', () => {
  globalThis.featureFlag = true
  Date.now = () => 1234
  config.retries = 9
  expect(Date.now()).toBe(1234)
})
"#
        ),
        vec![r, r, r]
    );

    // TP: Telefunc broadcastAdapter.ts one-way sticky latch in production helper file
    assert_eq!(
        check_only(
            r,
            "broadcastAdapter.ts",
            r#"
let adapter: (() => void) | undefined
let installed = false

export function setBroadcastAdapter(next: (() => void) | undefined) {
  adapter = next
  installed = true
}

export function getBroadcastAdapter() {
  return installed ? adapter : undefined
}
"#
        ),
        vec![r]
    );

    // TP: `finally` restores target A but sets a second shared flag B without resetting it
    assert_eq!(
        check_only(
            r,
            "finally-second-flag.test.ts",
            r#"
declare function describe(name: string, fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }

describe('adapter', () => {
  let installed = false

  it('leaks second flag in finally', () => {
    const prev = process.env.MODE
    process.env.MODE = 'tmp'
    try {
      expect(process.env.MODE).toBe('tmp')
    } finally {
      process.env.MODE = prev
      installed = true
    }
  })

  it('reads installed', () => {
    expect(installed).toBe(false)
  })
})
"#
        ),
        vec![r]
    );

    // TP: `afterEach` sets a dirty global flag without clearing it
    assert_eq!(
        check_only(
            r,
            "after-each-dirty.test.ts",
            r#"
declare function describe(name: string, fn: () => void): void
declare function afterEach(fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }

describe('suite', () => {
  afterEach(() => {
    globalThis.teardownDirty = true
  })

  it('first', () => {
    expect(1).toBe(1)
  })
})
"#
        ),
        vec![r]
    );

    // FP: `afterEach` calls `vi.unstubAllEnvs()` and `vi.unstubAllGlobals()`
    assert!(
        check_only(
            r,
            "unstub-hooks.test.ts",
            r#"
declare function describe(name: string, fn: () => void): void
declare function afterEach(fn: () => void): void
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare const vi: { unstubAllEnvs(): void; unstubAllGlobals(): void }

describe('env and globals', () => {
  afterEach(() => {
    vi.unstubAllEnvs()
    vi.unstubAllGlobals()
  })

  it('sets env and global', () => {
    process.env.API_URL = 'https://test.local'
    globalThis.customFlag = true
    Date.now = () => 0
    expect(Date.now()).toBe(0)
  })
})
"#
        )
        .is_empty()
    );

    // FP: single-test file mutating module-level `let` (test_count < 2)
    assert!(
        check_only(
            r,
            "single-test.test.ts",
            r#"
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }

let count = 0

it('single test', () => {
  count += 1
  expect(count).toBe(1)
})
"#
        )
        .is_empty()
    );

    // FP: resettable sticky latch with explicit `uninstall` resetting `installed = false`
    assert!(
        check_only(
            r,
            "resettableAdapter.ts",
            r#"
let adapter: (() => void) | undefined
let installed = false

export function installAdapter(next: () => void) {
  adapter = next
  installed = true
}

export function uninstallAdapter() {
  adapter = undefined
  installed = false
}

export function isInstalled() {
  return installed && adapter !== undefined
}
"#
        )
        .is_empty()
    );
}

#[test]
fn url_dot_segment_route_collapse_edges() {
    let r = "url-dot-segment-route-collapse";

    // TP: OpenAgent-style route builder helper passed to `history.pushState`
    assert_eq!(
        check_only(
            r,
            "route.ts",
            r#"
function formatLogsRoute(segment: string): string {
  return `/logs/${segment}`
}

export function navigateToLog(segment: string): void {
  history.pushState(null, '', formatLogsRoute(segment))
}
"#
        ),
        vec![r]
    );

    // TP: string concatenation into `window.location.assign` and `location.href`
    assert_eq!(
        check_only(
            r,
            "nav.ts",
            r#"
export function go(slug: string): void {
  window.location.assign('/docs/' + slug)
}

export function redirect(id: string): void {
  location.href = `/users/${id}/settings`
}
"#
        ),
        vec![r, r]
    );

    // TP: `fetch` with trailing path segment or segment-named parameter
    assert_eq!(
        check_only(
            r,
            "api.ts",
            r#"
export function loadSettings(id: string): Promise<Response> {
  return fetch(`/users/${id}/settings`)
}

export function loadLog(segment: string): Promise<Response> {
  return fetch(`/logs/${segment}`)
}
"#
        ),
        vec![r, r]
    );

    // FP: numeric types, `Number(...)`, `String(n)`, literal unions, enums, and query params
    assert!(
        check_only(
            r,
            "safe.ts",
            r#"
enum Tab { Overview = 'overview', Logs = 'logs' }
type Mode = 'fast' | 'full'

export function safeRoutes(baseUrl: string, id: number, mode: Mode, query: string, raw: string) {
  const n = Number(raw)
  const u1 = new URL(`${baseUrl}/items/${id}`, 'https://example.com')
  const u2 = new URL(`/items/${String(id)}/${n}/${Tab.Logs}/${mode}?q=${raw}#${query}`, 'https://example.com')
  return [u1, u2]
}
"#
        )
        .is_empty()
    );

    // FP: regex allowlist validation before navigation
    assert!(
        check_only(
            r,
            "validated.ts",
            r#"
export function openSlug(slug: string, navigate: (to: string) => void): void {
  if (!/^[a-z0-9-]+$/.test(slug)) {
    throw new Error('invalid slug')
  }
  navigate(`/posts/${slug}`)
}
"#
        )
        .is_empty()
    );

    // FP: `array.push(...)` must NOT be confused with `router.push(...)`
    assert!(
        check_only(
            r,
            "array-push.ts",
            r#"
export function collect(items: string[], slug: string): void {
  items.push(`/posts/${slug}`)
}
"#
        )
        .is_empty()
    );

    // FP: static prefix at index 0 (`${baseUrl}/items`)
    assert!(
        check_only(
            r,
            "prefix.ts",
            r#"
export function loadItems(baseUrl: string): Promise<Response> {
  return fetch(`${baseUrl}/items`)
}
"#
        )
        .is_empty()
    );
}

#[test]
fn dual_package_instanceof_edges() {
    let r = "dual-package-instanceof";

    // TP: scoped third-party package and namespace import
    assert_eq!(
        check_only(
            r,
            "trpc-zod.ts",
            r#"
import { TRPCError } from '@trpc/server'
import * as z from 'zod'

export function handle(err: unknown): string {
  if (err instanceof TRPCError) return 'trpc'
  if (err instanceof z.ZodError) return 'zod'
  return 'unknown'
}
"#
        ),
        vec![r, r]
    );

    // TP: CommonJS `require('axios')`
    assert_eq!(
        check_only(
            r,
            "cjs.js",
            r#"
const { AxiosError } = require('axios')

export function isAxios(err) {
  return err instanceof AxiosError
}
"#
        ),
        vec![r]
    );

    // FP: relative imports, path aliases, Node builtins, and standard Web/JS globals
    assert!(
        check_only(
            r,
            "local-and-builtins.ts",
            r#"
import { LocalError } from './errors'
import { AliasError } from '@/errors'
import { TildeError } from '~/errors'
import { SubpathError } from '#errors'
import { Readable } from 'node:stream'
import { EventEmitter } from 'events'

export function check(x: unknown): boolean {
  return (
    x instanceof LocalError ||
    x instanceof AliasError ||
    x instanceof TildeError ||
    x instanceof SubpathError ||
    x instanceof Readable ||
    x instanceof EventEmitter ||
    x instanceof Error ||
    x instanceof Date ||
    x instanceof URL ||
    x instanceof Response ||
    x instanceof Uint8Array
  )
}
"#
        )
        .is_empty()
    );

    // FP: `||` structural/brand fallback and De Morgan `&&` negated fallback
    assert!(
        check_only(
            r,
            "guarded.ts",
            r#"
import { ZodError } from 'zod'
import { GraphQLError } from 'graphql'

export function isZod(err: unknown): boolean {
  return err instanceof ZodError || (typeof err === 'object' && err !== null && (err as { name?: string }).name === 'ZodError')
}

export function notGraphQL(err: unknown): boolean {
  return !(err instanceof GraphQLError) && !(typeof err === 'object' && err !== null && 'locations' in err)
}
"#
        )
        .is_empty()
    );

    // FP: sequential type guard returning true with fallback check on next statement
    assert!(
        check_only(
            r,
            "seq-guard.ts",
            r#"
import { RunnableDevEnvironment } from 'vite'

export function isRunnable(env: unknown): boolean {
  if (env instanceof RunnableDevEnvironment) return true
  return typeof env === 'object' && env !== null && 'runner' in env
}
"#
        )
        .is_empty()
    );

    // FP: test file is skipped
    assert!(
        check_only(
            r,
            "zod.test.ts",
            r#"
import { ZodError } from 'zod'
declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }

it('checks error', () => {
  const err: unknown = null
  expect(err instanceof ZodError).toBe(false)
})
"#
        )
        .is_empty()
    );
}
