//! Astra Wave 2 (Stream A2): registry, corpus coverage, and edge-case precision tests for
//! `html-nested-interactive-hydration` and `ssr-nondeterministic-render`.

mod support;

use std::path::Path;
use support::{json, rules, slopzero, write};

const ASTRA_WAVE2_RULES: &[&str] = &["html-nested-interactive-hydration", "ssr-nondeterministic-render"];

fn check_only(rule: &str, filename: &str, source: &str) -> Vec<String> {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), filename, source);
    rules(&json(td.path(), &["--only", rule, "--fail-on", "none"]).1)
}

#[test]
fn both_rules_registered_with_at_least_two_tp_and_fp_corpus_cases() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let listed = String::from_utf8(slopzero(&corpus, &["--list-rules"]).stdout).unwrap();
    for id in ASTRA_WAVE2_RULES {
        assert!(listed.lines().any(|l| l.split_whitespace().next() == Some(id)), "`{id}` is not registered");
        for side in ["tp", "fp"] {
            let cases = std::fs::read_dir(corpus.join(id).join(side)).map_or(0, Iterator::count);
            assert!(cases >= 2, "`{id}` needs at least 2 {side}/ corpus cases, found {cases}");
        }
    }
}

#[test]
fn html_nested_interactive_hydration_edges() {
    let r = "html-nested-interactive-hydration";

    // TP: nested button inside button, a inside a, form inside form
    assert_eq!(
        check_only(
            r,
            "a.tsx",
            r#"
export function Bad() {
  return (
    <div>
      <button><span><button>Inner</button></span></button>
      <a href="/a"><span><a href="/b">Inner link</a></span></a>
      <form><div><form><input /></form></div></form>
    </div>
  )
}
"#
        ),
        vec![r, r, r]
    );

    // TP: block elements inside <p>, emitting once per offending block (not cascading into nested blocks)
    assert_eq!(
        check_only(
            r,
            "p-blocks.tsx",
            r#"
export function Blocks() {
  return (
    <div>
      <p><div><section>Nested</section></div></p>
      <p><p>Inner p</p></p>
      <p><ul><li>Item</li></ul></p>
      <p><h2>Heading</h2></p>
    </div>
  )
}
"#
        ),
        vec![r, r, r, r]
    );

    // TP: direct <tr> inside <table> (literal, fragment, conditional, map)
    assert_eq!(
        check_only(
            r,
            "tables.tsx",
            r#"
export function Tables({ show, rows }: { show: boolean; rows: string[] }) {
  return (
    <div>
      <table><tr><td>A</td></tr></table>
      <table><><tr><td>B</td></tr></></table>
      <table>{show && <tr><td>C</td></tr>}</table>
      <table>{rows.map((x) => <tr key={x}><td>{x}</td></tr>)}</table>
    </div>
  )
}
"#
        ),
        vec![r, r, r, r]
    );

    // TP: same-file 1-hop component composition (<button><Counter /></button>, <p><Card /></p>, <table><Row /></table>)
    assert_eq!(
        check_only(
            r,
            "composition.tsx",
            r#"
const Counter = () => <button type="button">Count</button>
function Card() { return <section>Card</section> }
function Row() { return <tr><td>Cell</td></tr> }

export function App() {
  return (
    <div>
      <button><Counter /></button>
      <p><Card /></p>
      <table><Row /></table>
    </div>
  )
}
"#
        ),
        vec![r, r, r]
    );

    // TP: same-file wrapper component rendering children inside <button>
    assert_eq!(
        check_only(
            r,
            "wrapper.tsx",
            r#"
function ActionButton({ children }: { children: JSX.Element }) {
  return <button type="button">{children}</button>
}

export function Page() {
  return <ActionButton><a href="/go">Go</a></ActionButton>
}
"#
        ),
        vec![r]
    );

    // FP: JSX inside props/callbacks, portals, <svg><a>, custom table body wrapper, test files
    assert!(
        check_only(
            r,
            "safe.tsx",
            r##"
import { createPortal } from 'react-dom'

declare function Dialog(props: { trigger: JSX.Element; children: JSX.Element }): JSX.Element
declare function DialogPortal(props: { children: JSX.Element }): JSX.Element
declare function TableBody(props: { children: JSX.Element }): JSX.Element

export function Safe({ host, open }: { host: HTMLElement; open: (el: JSX.Element) => void }) {
  return (
    <div>
      <button onClick={() => open(<button>Confirm</button>)}>Delete</button>
      <button popover={<a href="/help">Help</a>}>Info</button>
      <Dialog trigger={<button>Open</button>}><button>Close</button></Dialog>
      <button>{createPortal(<button>Inside portal</button>, host)}</button>
      <button><DialogPortal><button>Portal child</button></DialogPortal></button>
      <button><svg><a href="#x"><a href="#y" /></a></svg></button>
      <table><TableBody><tr><td>Wrapped</td></tr></TableBody></table>
      <table><thead><tr><th>H</th></tr></thead><tbody><tr><td>D</td></tr></tbody><tfoot><tr><td>F</td></tr></tfoot></table>
    </div>
  )
}
"##
        )
        .is_empty()
    );

    // TP: nested bug INSIDE a portal is still caught on its own
    assert_eq!(
        check_only(
            r,
            "portal-inner-bug.tsx",
            r#"
import { createPortal } from 'react-dom'

export function PortalBug({ host }: { host: HTMLElement }) {
  return <button>{createPortal(<button><button>Bad</button></button>, host)}</button>
}
"#
        ),
        vec![r]
    );

    // FP: portalized overlay content resets outer HTML ancestors (e.g. Radix/Base-UI TooltipContent inside <p>)
    assert!(
        check_only(
            r,
            "overlay-portal.tsx",
            r#"
import { Tooltip, TooltipContent, TooltipTrigger } from './tooltip'

export function Limits() {
  return (
    <p>
      <Tooltip>
        <TooltipTrigger>Show</TooltipTrigger>
        <TooltipContent>
          <table><tbody><tr><td>Row</td></tr></tbody></table>
        </TooltipContent>
      </Tooltip>
    </p>
  )
}
"#
        )
        .is_empty()
    );

    // TP: nested bug INSIDE a portalized overlay component is still caught
    assert_eq!(
        check_only(
            r,
            "overlay-portal-inner-bug.tsx",
            r#"
import { TooltipContent } from './tooltip'

export function BadOverlay() {
  return <p><TooltipContent><button><button>Bad</button></button></TooltipContent></p>
}
"#
        ),
        vec![r]
    );

    // FP: skipped in test files
    assert!(
        check_only(
            r,
            "nesting.test.tsx",
            r#"
export function Fixture() {
  return <button><button>Test</button></button>
}
"#
        )
        .is_empty()
    );
}

#[test]
fn ssr_nondeterministic_render_edges() {
    let r = "ssr-nondeterministic-render";

    // TP: Math.random() / crypto.randomUUID() in JSX, key, useState, useMemo, memo/forwardRef
    assert_eq!(
        check_only(
            r,
            "random.tsx",
            r#"
import { forwardRef, memo, useMemo, useState } from 'react'

export function A({ items }: { items: string[] }) {
  const [seed] = useState(Math.random())
  const [lazyId] = useState(() => crypto.randomUUID())
  const id = useMemo(() => crypto.randomUUID(), [])
  return (
    <div id={id} data-seed={seed} data-lazy={lazyId}>
      {items.map((x) => <span key={Math.random()}>{x}</span>)}
    </div>
  )
}

export const B = memo(() => <div data-id={crypto.randomUUID()}>Hi</div>)
export const C = forwardRef<HTMLDivElement>((_, ref) => <div ref={ref}>{Math.random()}</div>)
"#
        ),
        vec![r, r, r, r, r, r]
    );

    // TP: Date.now() and zero-arg new Date() formatting rendered directly or via local binding
    assert_eq!(
        check_only(
            r,
            "clock.tsx",
            r#"
export function Clock() {
  const now = new Date()
  const ts = Date.now()
  return (
    <div>
      <span>{ts}</span>
      <time>{now.toLocaleString()}</time>
      <time>{new Date().toLocaleDateString()}</time>
      <time>{new Date().getTime()}</time>
    </div>
  )
}
"#
        ),
        vec![r, r, r, r]
    );

    // TP: 'use client' still SSRs on server before hydration
    assert_eq!(
        check_only(
            r,
            "client-component.tsx",
            r#"
'use client'
export function ClientBanner() {
  return <div id={crypto.randomUUID()}>{Date.now()}</div>
}
"#
        ),
        vec![r, r]
    );

    // FP: effects, layout effects, useCallback, event handlers, timers, promises, local helpers
    assert!(
        check_only(
            r,
            "handlers.tsx",
            r#"
import { useCallback, useEffect, useLayoutEffect, useState } from 'react'

export function Interactive({ fetchData }: { fetchData: () => Promise<void> }) {
  const [val, setVal] = useState('')
  useEffect(() => {
    setVal(crypto.randomUUID())
    const t = setInterval(() => setVal(String(Date.now())), 1000)
    return () => clearInterval(t)
  }, [])
  useLayoutEffect(() => {
    setVal(new Date().toLocaleTimeString())
  }, [])
  const onPress = useCallback(() => {
    setVal(String(Math.random()))
  }, [])
  function helper() {
    return crypto.randomUUID()
  }
  const onLoad = () => {
    fetchData().then(() => setVal(helper()))
  }
  return (
    <button onClick={onPress} onDoubleClick={() => setVal(String(Date.now()))} onFocus={onLoad}>
      {val}
    </button>
  )
}
"#
        )
        .is_empty()
    );

    // FP: new Date(fixedArg), new Date().getFullYear(), unused Date.now(), non-JSX helper, mounted guard, suppressHydrationWarning
    assert!(
        check_only(
            r,
            "safe-clock.tsx",
            r#"
import { useEffect, useState } from 'react'

export function computeNonce() {
  return `${Date.now()}-${Math.random()}`
}

export function Footer({ publishedAt, track }: { publishedAt: string; track: (t: number) => void }) {
  const startTime = Date.now()
  track(startTime)
  const [mounted, setMounted] = useState(false)
  useEffect(() => {
    setMounted(true)
  }, [])
  return (
    <footer>
      <span>{new Date(publishedAt).toLocaleDateString()}</span>
      <span>{new Date().getFullYear()}</span>
      <time suppressHydrationWarning>{new Date().toLocaleTimeString()}</time>
      {mounted && <span>{Date.now()}</span>}
    </footer>
  )
}

export function EarlyReturnClock() {
  const [mounted, setMounted] = useState(false)
  useEffect(() => {
    setMounted(true)
  }, [])
  if (!mounted) return null
  return <time>{new Date().toLocaleTimeString()}</time>
}
"#
        )
        .is_empty()
    );

    // FP: skipped in test files
    assert!(
        check_only(
            r,
            "render.test.tsx",
            r#"
export function TestComp() {
  return <div id={crypto.randomUUID()}>{Date.now()}</div>
}
"#
        )
        .is_empty()
    );
}
