"""Offline interaction regression test. Run with Python Playwright, Chrome and a built slopzero binary.

    python3 tests/html_report.py target/debug/slopzero
"""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

from playwright.sync_api import sync_playwright


def report(binary, root):
    (root / "package.json").write_text('{"name":"app","private":true,"main":"main.ts","type":"module"}')
    (root / "main.ts").write_text("import { used } from './other'\nexport function main() { return used() }\n")
    (root / "other.ts").write_bytes(
        "export function used() { return '😀' }\r\nexport function unused(x: number) { return x * 2 }\r\nexport const other = 42".encode()
    )
    html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root)
    path = root / "report.html"
    path.write_bytes(html)
    return path.as_uri()


def check(page, url):
    page.set_default_timeout(5000)
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("request", lambda req: None if req.url.startswith("file:") else errors.append(req.url))
    page.goto(url)
    assert not page.locator("#plan details[open], .changes").count()
    data = page.evaluate("JSON.parse(document.getElementById('slopzero-data').textContent)")
    plan = data["plan"]
    move = plan["groups"][0][0]["move"]
    root = f"#m-{move}"
    patch = next(p for p in plan["patches"] if p["id"] == plan["endstate"]["patchId"])
    exact = "".join(f["header"] + "".join(f["hunks"]) for f in patch["files"])

    page.goto(url + root)
    page.locator(root + " .unified").first.wait_for()
    assert page.locator(root).evaluate("n => n.open && n === document.activeElement")
    page.locator(root).get_by_role("button", name="Before / After").click()
    page.locator(root + " .split").first.wait_for()
    page.locator(root + " > summary").focus()
    page.keyboard.press("Enter")
    assert not page.locator(root).evaluate("n => n.open")
    page.keyboard.press("Enter")
    page.locator('nav a[href="#diffs"]').focus()
    page.keyboard.press("Enter")
    page.locator("#diffs .changes").first.wait_for()
    assert page.locator("#diffs > .combined > .patch").count() == 1
    assert page.locator("main article").count() == 0
    page.go_back()
    page.wait_for_function("id => document.activeElement.id === id", arg=root[1:])
    page.go_forward()
    page.locator("#diffs .changes").first.wait_for()
    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => window.copied = text}
    })""")
    page.locator("#diffs").get_by_role("button", name="Copy full patch").click()
    assert page.evaluate("window.copied") == exact

    page.set_viewport_size({"width": 320, "height": 568})
    page.goto(url)
    page.locator('nav a[href="#diffs"]').click()
    page.locator("#diffs .unified").first.wait_for()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    page.evaluate("Object.defineProperty(navigator, 'clipboard', {value: undefined})")
    page.locator("#diffs").get_by_role("button", name="Copy full patch").click()
    assert page.locator("textarea").evaluate("n => n.selectionStart === 0 && n.selectionEnd === n.value.length")
    page.keyboard.press("Escape")
    assert not errors, errors


def single_change(page, binary, root):
    (root / "main.ts").write_text(
        "export function names(groups: string[][]) {\n  return groups.map(g => g).flat()\n}\n"
    )
    path = root / "single.html"
    path.write_bytes(subprocess.check_output(
        [binary, "--format", "html", "--only", "redundant-array-pass", "--fail-on", "none", "."], cwd=root
    ))
    url = path.as_uri()
    page.goto(url)
    assert not page.locator("aside").is_visible()
    assert page.locator("main article").count() == 1
    assert page.locator(".patch").count() == 0
    page.locator(".action > summary").focus()
    page.keyboard.press("Enter")
    page.locator(".unified").wait_for()
    text = page.locator("main").inner_text()
    assert text.count("redundant-array-pass") == text.count("main.ts") == 1, text
    assert text.count("groups.map(g => g).flat()") == text.count("groups.flatMap(g => g)") == 1, text
    assert "export function names" not in text
    page.get_by_role("button", name="Show context").click()
    assert page.locator("main").inner_text().count("export function names") == 1
    page.locator(".action > summary").click()
    page.wait_for_selector(".patch", state="detached")
    for fragment in ("#m-0", "#diffs", "#plan"):
        page.goto(url + fragment)
        page.locator(".unified").wait_for()
        assert page.locator("main .patch").count() == 1
        assert page.locator("main .excerpt").count() == 0


def shared_evidence(page, binary, root):
    (root / "main.ts").write_text("""
        function dispatch(job: () => void) { job() }
        async function save() { await fetch('/save') }
        export function run() { dispatch(save); dispatch(save) }
    """)
    path = root / "proof.html"
    path.write_bytes(subprocess.check_output(
        [binary, "--format", "html", "--only", "misused-promise,dropped-callback-promise",
         "--fail-on", "none", "."], cwd=root
    ))
    page.goto(path.as_uri())
    findings = page.evaluate("JSON.parse(document.getElementById('slopzero-data').textContent).findings")
    assert len(findings) == 4
    cards = page.locator("#problems article")
    # Same line, distinct calls. Each call has a single reading with both rule IDs.
    assert cards.count() == 2, page.locator("main").inner_text()
    page.evaluate("Object.defineProperty(navigator,'clipboard',{value:{writeText: async t => window.proof = t}})")
    cards.first.get_by_role("button", name="Copy finding for agent").click()
    text = page.evaluate("window.proof")
    assert text.count("misused-promise") == text.count("dropped-callback-promise") == text.count("Failure") == 1
    secondary = next(f for f in findings if f["rule"] == "dropped-callback-promise")
    page.goto(path.as_uri() + "#f-" + str(secondary["index"]))
    page.wait_for_function("document.activeElement?.classList.contains('finding')")
    page.locator("#options > summary").click()
    page.locator("#rule").select_option("dropped-callback-promise")
    page.wait_for_function("document.querySelector('.finding .meta code').textContent === 'dropped-callback-promise'")
    assert cards.count() == 2
    assert cards.first.locator(".badge").first.inner_text() == "P2"


def fit_frame(page, frame):
    root = frame.locator("html")
    height = root.evaluate("""async root => {
        await document.fonts.ready;
        await new Promise(requestAnimationFrame);
        return root.offsetHeight;
    }""")
    page.locator("iframe").evaluate("(el,h) => el.height = h", height)
    size = root.evaluate("""async root => {
        await new Promise(requestAnimationFrame);
        return [root.scrollWidth - innerWidth, root.scrollHeight - innerHeight, scrollY];
    }""")
    assert size == [0, 0, 0], (page.viewport_size, height, size)


def embedded_review(page, binary, root):
    # The host owns the address bar. An opaque iframe may deny storage and clipboard access.
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    with (root / "other.ts").open("a") as source:
        for i in range(5):
            source.write(f"\nexport const spare{i} = {i}\n")
    html = subprocess.check_output(
        [binary, "--format", "html", "--only", "unused-export", "--fail-on", "none", "."], cwd=root
    ).decode()
    html = html.replace("</head>", "<style>html {padding:8px}</style></head>")
    page.goto("about:blank")
    page.set_content("""
        <style>
          body {margin:0}
          iframe {width:100%;border:0;display:block}
          button {position:absolute;top:8px;right:8px;width:36px;height:36px}
        </style>
        <iframe height="640" sandbox="allow-scripts"></iframe>
        <button aria-label="Open full screen">⛶</button>
    """)
    page.locator("iframe").evaluate("(frame, source) => frame.srcdoc = source", html)
    frame = page.frame_locator("iframe")
    frame.locator("html.embedded").wait_for()
    assert frame.locator("#hero").count() == 0
    assert frame.locator(".compact-btn").count() == 0
    for width in (320, 360, 390, 728, 1440):
        page.set_viewport_size({"width":width, "height":680})
        fit_frame(page, frame)
        assert frame.locator("#sections").evaluate("""nav => {
            const links = [...nav.querySelectorAll('a')];
            if (!links.length) return false;
            for (const a of links) {
                const kids = [...a.children].map(c => c.getBoundingClientRect());
                if (kids.length !== 2 || kids[1].width <= 0 || kids[0].right > kids[1].left - 0.5) return false;
            }
            return true;
        }"""), f"embedded nav tab label overlaps count at width {width}"
        assert frame.locator(".issue").count() == 5
        assert not frame.locator("main article, main .patch").count()
        assert frame.locator(".position").inner_text() == "1–5 / 7"
        page.mouse.move(width // 2, 160)
        page.mouse.wheel(0, 100)
        fit_frame(page, frame)
        host = page.get_by_role("button", name="Open full screen").bounding_box()
        assert frame.locator("#appearance, #theme").count() == 0
        for scheme in ("light", "dark"):
            page.emulate_media(color_scheme=scheme)
            assert frame.locator("html").evaluate(
                "(n, scheme) => matchMedia('(prefers-color-scheme: ' + scheme + ')').matches", scheme
            )
        menu = "#summary"
        trigger = frame.locator(menu + " summary")
        bounds = trigger.bounding_box()
        assert bounds["x"] + bounds["width"] <= host["x"] - 4, (width, bounds, host)
        trigger.click()
        fit_frame(page, frame)
        panel = frame.locator(menu + " .panel")
        panel.wait_for()
        assert panel.evaluate("""p => {
            const r = p.getBoundingClientRect();
            return r.left >= 0 && r.right <= innerWidth && r.bottom <= innerHeight &&
                p.scrollWidth <= p.clientWidth && document.documentElement.scrollWidth <= innerWidth;
        }"""), (width, menu, panel.bounding_box())
        page.keyboard.press("Escape")
        assert trigger.evaluate("el => el === document.activeElement && !el.parentNode.open")
        frame.locator(".issue").first.click()
        fit_frame(page, frame)
        assert frame.get_by_role("button", name="Previous finding").is_disabled()
        frame.get_by_role("button", name="Next finding").click()
        fit_frame(page, frame)
        assert frame.locator(".position").inner_text() == "2 / 7"
        assert frame.locator(".position").evaluate("n => n.clientHeight <= 21")
        assert frame.locator("main article").count() == 1
        page.keyboard.press("ArrowLeft")
        assert frame.locator(".position").inner_text() == "1 / 7"
        page.keyboard.press("Escape")
        assert frame.locator(".issue").first.evaluate("n => n === document.activeElement")
        frame.get_by_role("button", name="Next page").click()
        fit_frame(page, frame)
        assert frame.locator(".position").inner_text() == "6–7 / 7"
        frame.locator(".issue").last.click()
        assert frame.get_by_role("button", name="Next finding").is_disabled()
        frame.get_by_role("button", name="All findings").click()
        assert frame.locator(".issue").last.evaluate("n => n === document.activeElement")
        frame.get_by_role("button", name="Previous page").click()
    page.set_viewport_size({"width":360, "height":680})
    frame.get_by_role("button", name="Show all").click()
    assert frame.locator(".issue").count() == 7
    frame.get_by_role("button", name="Use pages").click()
    frame.get_by_role("button", name="Search and filter").click()
    frame.locator("#q").fill("spare3")
    assert frame.locator(".issue").count() == 1
    frame.locator(".issue").first.click()
    assert not frame.locator(".pager").count()
    frame.locator(".reader-bar .back").click()
    assert frame.locator("#q").input_value() == "spare3"
    frame.locator("#q").fill("")
    frame.locator("#q").press("Escape")
    assert not frame.locator("#q").is_visible()
    frame.locator(".issue").first.click()
    frame.get_by_role("button", name="Copy finding for agent").first.click()
    field = frame.locator("textarea")
    field.wait_for()
    context = field.input_value()
    assert "other.ts:" in context and "unused-export" in context and "export " in context, context
    assert "Run details" not in context and "slopzero:" not in context
    frame.get_by_role("button", name="Close", exact=True).click()
    frame.locator(".reader-bar .back").click()
    frame.locator('a[href="#diffs"]').click()
    frame.locator("#diffs .unified").first.wait_for()
    assert frame.locator("#diffs > .combined > .patch").count() == 1
    frame.locator("#diffs .patch-edit-selection > summary").click()
    frame.locator("#diffs .move-inspect > summary").first.click()
    frame.locator("#diffs .move-inspect .patch").first.wait_for()
    frame.locator("#summary summary").first.click()
    panel = frame.locator("#summary .panel").inner_text()
    assert panel.count("Files analyzed") == 1 and "slopzero:" not in panel
    assert page.url == "about:blank" and not errors, errors


def assert_nav_no_overlap(page, label):
    ok = page.locator("#sections").evaluate("""nav => {
        const links = [...nav.querySelectorAll(':scope > a')].filter(a => a.offsetParent !== null);
        if (links.length < 2) return {ok: false, reason: 'expected >= 2 visible nav tabs', count: links.length};
        for (const a of links) {
            const kids = [...a.children].map(c => c.getBoundingClientRect());
            if (kids.length !== 2) return {ok: false, reason: 'missing count badge', text: a.innerText};
            if (kids[1].width <= 0) return {ok: false, reason: 'hidden count badge', text: a.innerText};
            if (kids[0].right > kids[1].left - 0.5) {
                return {ok: false, reason: 'overlap', text: a.innerText, labelRight: kids[0].right, countLeft: kids[1].left};
            }
        }
        return {ok: document.documentElement.scrollWidth <= innerWidth, scrollWidth: document.documentElement.scrollWidth, innerWidth};
    }""")
    assert ok["ok"], (label, ok)


def diff_studio(page, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"studio","private":true,"main":"main.ts","type":"module"}')
    long_line = "export const veryLongMinified = '" + ("a" * 420) + "'\n"
    (root / "main.ts").write_text(
        "import { used } from './other'\n"
        "import { keep } from './extra'\n"
        "function dispatch(job: () => void) { job() }\n"
        "async function save() { await fetch('/save') }\n"
        "export function main(groups: string[][], a: unknown, b: unknown) {\n"
        "  dispatch(save)\n"
        "  if (a == b) return groups.map(g => g).flat()\n"
        "  return [used(), keep()]\n"
        "}\n"
    )
    (root / "other.ts").write_text(
        "// Leading comment\n"
        "export interface UserRecord { id: number; tag: string }\n"
        "export function used(): string { return '</script><img src=x>' }\n"
        "export function unusedAlpha(x: number): UserRecord { return { id: x + 1, tag: 'ok' } }\n"
        "export const unusedBeta = 42\n"
        + long_line
    )
    (root / "extra.ts").write_text(
        "export function keep(): number { return 7 }\n"
        "export function deadHelper(items: Array<string>) { return items.length + 99 }\n"
    )
    subprocess.check_call(["git", "init", "-q"], cwd=root)
    subprocess.check_call(["git", "add", "."], cwd=root)
    subprocess.check_call(
        ["git", "-c", "user.name=test", "-c", "user.email=test@example.com", "commit", "-q", "-m", "init"],
        cwd=root,
    )

    html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root)
    report_path = root / "studio.html"
    report_path.write_bytes(html)
    url = report_path.as_uri()
    page.goto(url)

    raw_before = page.locator("#slopzero-data").text_content()
    data = page.evaluate("JSON.parse(document.getElementById('slopzero-data').textContent)")
    included_count = len(data["plan"]["endstate"]["included"])
    assert included_count >= 3, f"expected >= 3 included refactors, got {included_count}"

    # 1. Navbar tab counter overlap across desktop, tablet, phone, and 5-digit counts in light & dark mode.
    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 820, "height": 1080}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            assert_nav_no_overlap(page, (scheme, vp, "real"))
    page.evaluate("""() => {
        const totals = [...document.querySelectorAll('#sections > a .total')];
        const fake = ['18030', '2200', '180 files'];
        totals.forEach((n, i) => { n.textContent = fake[i] ?? '99999'; });
    }""")
    for vp in ({"width": 1440, "height": 900}, {"width": 820, "height": 1080}, {"width": 390, "height": 844}):
        page.set_viewport_size(vp)
        assert_nav_no_overlap(page, ("5-digit", vp))

    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(url)

    # 2. Priority filter strip (no redundant total on All) & In patch / Has proposed change filters.
    strip = page.locator("#problems .filter-strip")
    strip.wait_for()
    all_cards = page.locator("#problems article.finding").count()
    assert all_cards >= 4, all_cards
    assert strip.locator('.pill[data-priority="all"] .pill-count').count() == 0
    priorities_present = page.evaluate("""() =>
        [...document.querySelectorAll('#problems .filter-strip .pill[data-priority]')].map(b => b.dataset.priority)
    """)
    assert "all" in priorities_present and "P1" in priorities_present and "P2" in priorities_present, priorities_present

    strip.locator('.pill[data-priority="P1"]').click()
    assert strip.locator('.pill[data-priority="P1"]').get_attribute("aria-pressed") == "true"
    p1_badges = page.locator("#problems article.finding .meta .badge").all_inner_texts()
    assert p1_badges and all(b == "P1" for b in p1_badges), p1_badges

    strip.locator('.pill[data-priority="P2"]').click()
    assert strip.locator('.pill[data-priority="P2"]').get_attribute("aria-pressed") == "true"
    p2_badges = page.locator("#problems article.finding .meta .badge").all_inner_texts()
    assert p2_badges and all(b == "P2" for b in p2_badges), p2_badges

    strip.locator('.pill[data-priority="all"]').click()
    assert page.locator("#problems article.finding").count() == all_cards

    page.locator("#options > summary").click()
    page.locator("#fix").select_option("in-patch")
    in_patch_cards = page.locator("#problems article.finding").count()
    assert 0 < in_patch_cards < all_cards, (in_patch_cards, all_cards)
    page.locator("#fix").select_option("proposed")
    proposed_cards = page.locator("#problems article.finding").count()
    assert in_patch_cards <= proposed_cards < all_cards, (in_patch_cards, proposed_cards, all_cards)
    page.locator("#fix").select_option("")
    page.locator("#options > summary").click()
    assert page.locator("#problems article.finding").count() == all_cards

    # 3. Unified Patch view (#plan alias + #diffs) with syntax highlighting (Unified + Split).
    page.goto(url + "#plan")
    page.locator("#diffs .unified").first.wait_for()
    assert page.locator('nav a[href="#diffs"]').get_attribute("aria-current") == "page"
    for cls in (".tok-kw", ".tok-str", ".tok-num", ".tok-type", ".tok-fn", ".tok-cmt"):
        assert page.locator("#diffs .unified " + cls).count() > 0, f"missing {cls} in unified diff"
    # Long >400-char line skips tokenizing gracefully; XSS payload never executes or injects DOM.
    assert page.evaluate("""() => {
        const codes = [...document.querySelectorAll('#diffs .unified code')];
        const longCode = codes.find(c => c.textContent.includes('veryLongMinified'));
        return Boolean(longCode && longCode.querySelectorAll('span[class^="tok-"]').length === 0);
    }"""), "long minified line should skip syntax highlighting"
    assert page.locator('img[src="x"]').count() == 0

    page.locator("#diffs .patch-bar").get_by_role("button", name="Before / After").click()
    page.locator("#diffs .split").first.wait_for()
    assert page.locator("#diffs .split .tok-kw").count() > 0
    assert page.locator("#diffs .split .tok-fn").count() > 0
    page.locator("#diffs .patch-bar").get_by_role("button", name="Unified").click()
    page.locator("#diffs .unified").first.wait_for()

    # 4. Collapsed-by-default Edit selection disclosure, honest Preview state, Restore, Copy & Download .patch.
    edit_disclosure = page.locator("#diffs .patch-edit-selection")
    assert not edit_disclosure.evaluate("d => d.open"), "Edit selection must start collapsed even when <= 6 moves"
    assert page.locator("#diffs .patch-preview-bar").is_hidden()
    summary = page.locator("#diffs .patch-summary")
    assert f"{data['plan']['endstate']['findings_cured']} findings resolved" in summary.inner_text()

    edit_disclosure.locator("> summary").click()
    assert edit_disclosure.evaluate("d => d.open")
    checkboxes = edit_disclosure.locator('input[type="checkbox"]')
    assert checkboxes.count() == included_count

    checkboxes.first.uncheck()
    preview_bar = page.locator("#diffs .patch-preview-bar")
    preview_bar.wait_for()
    assert "Preview · selection changed" in preview_bar.inner_text()
    assert "Restore verified patch" in preview_bar.inner_text()

    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => { window.selectedPatch = text; }}
    })""")
    copy_btn = page.locator('#diffs button[data-action="copy-patch"]')
    copy_btn.click()
    page.wait_for_function("() => typeof window.selectedPatch === 'string' && window.selectedPatch.length > 0")
    assert "Copied!" in copy_btn.inner_text()
    selected_patch = page.evaluate("window.selectedPatch")
    assert selected_patch.startswith("--- a/") and "\n+++ b/" in selected_patch, selected_patch[:200]

    # Verify the subset unified patch applies cleanly with `git apply --check`.
    subset_file = root / "subset.patch"
    subset_file.write_text(selected_patch)
    subprocess.check_call(["git", "apply", "--check", str(subset_file)], cwd=root)

    # Verify Download patch produces a valid Blob download named slopzero-fixes.patch.
    with page.expect_download() as dl_info:
        page.locator('#diffs button[data-action="download-patch"]').click()
    download = dl_info.value
    assert download.suggested_filename == "slopzero-fixes.patch"
    dl_path = root / "downloaded.patch"
    download.save_as(str(dl_path))
    assert dl_path.read_text() == selected_patch

    # Toggle None -> empty state + disabled export buttons -> Restore verified patch.
    edit_disclosure.get_by_role("button", name="Deselect all refactors").click()
    assert "No refactors selected." in page.locator("#diffs").inner_text()
    assert copy_btn.is_disabled()
    assert page.locator('#diffs button[data-action="download-patch"]').is_disabled()

    page.locator('#diffs button[data-action="restore-verified"]').click()
    assert preview_bar.is_hidden()
    assert not copy_btn.is_disabled()

    # #slopzero-data stays 1:1 untouched.
    assert page.locator("#slopzero-data").text_content() == raw_before

    # Clean empty state when a repo has 0 refactors.
    empty_dir = root / "zero_refactors"
    empty_dir.mkdir()
    (empty_dir / "package.json").write_text('{"name":"empty","private":true,"main":"index.ts","type":"module"}')
    (empty_dir / "index.ts").write_text("export function ok(x: number) { return x + 1 }\n")
    empty_html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=empty_dir)
    empty_path = empty_dir / "report.html"
    empty_path.write_bytes(empty_html)
    page.goto(empty_path.as_uri() + "#diffs")
    assert page.locator("#diffs .patch-edit-selection").count() == 0
    assert not errors, errors


def assert_first_screen_budget(page, label, max_finding_top, max_excerpt_top):
    metrics = page.evaluate("""async () => {
        await document.fonts.ready;
        await new Promise(requestAnimationFrame);
        const finding = document.querySelector('#problems article.finding');
        const excerpt = document.querySelector('#problems article.finding .excerpt');
        return {
            findingTop: finding ? Math.round(finding.getBoundingClientRect().top + window.scrollY) : null,
            excerptTop: excerpt ? Math.round(excerpt.getBoundingClientRect().top + window.scrollY) : null,
            scrollWidth: document.documentElement.scrollWidth,
            innerWidth: window.innerWidth,
        };
    }""")
    assert metrics["scrollWidth"] <= metrics["innerWidth"], (label, metrics)
    assert metrics["findingTop"] is not None and metrics["findingTop"] <= max_finding_top, (label, metrics, max_finding_top)
    assert metrics["excerptTop"] is not None and metrics["excerptTop"] <= max_excerpt_top, (label, metrics, max_excerpt_top)
    return metrics


def flagship_ux_and_compact(page, browser, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"flagship","private":true,"main":"main.ts","type":"module"}')
    (root / "get.ts").write_text("export function get(x: any) { return x.user }\n")
    (root / "read.ts").write_text(
        "import { get } from './get'\n"
        "export function read(x: any) { return get(x)!.name }\n"
    )
    extra_exports = "\n".join(
        f"export function unusedFn{i}(items: string[][], a: unknown, b: unknown) {{\n"
        f"  if (a == b) return items.map(x => x).flat()\n"
        f"  return items.map(x => x.join(',')).join('; {i}')\n"
        f"}}"
        for i in range(18)
    )
    (root / "helpers.ts").write_text(
        "export function keepValue() { return 42 }\n" + extra_exports + "\n"
    )
    (root / "main.ts").write_text(
        "import { read } from './read'\n"
        "import { keepValue } from './helpers'\n"
        "export function main() {\n"
        "  read({ user: { name: 'Ada' } })\n"
        "  try { read({}) } catch {}\n"
        "  return keepValue()\n"
        "}\n"
    )

    html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root)
    report_path = root / "flagship.html"
    report_path.write_bytes(html)
    url = report_path.as_uri()
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(url)

    # 1. Hero-free "Less Is More" first screen: Health lives in Run details, first excerpt meets viewport budget.
    assert page.locator("#hero").count() == 0
    data = page.evaluate("JSON.parse(document.getElementById('slopzero-data').textContent)")
    expected_health = str(data["summary"]["health"])
    page.locator("#summary > details > summary").click()
    assert f"{expected_health} / 100" in page.locator("#summary .panel").inner_text()
    page.keyboard.press("Escape")

    assert_first_screen_budget(page, "flagship-desktop-1440", 320, 400)
    page.set_viewport_size({"width": 390, "height": 844})
    assert_first_screen_budget(page, "flagship-mobile-390", 340, 450)

    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 820, "height": 1080}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            assert_nav_no_overlap(page, ("flagship-nav", scheme, vp))

    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")

    # Clickable P1 pill in filter-strip filters Findings.
    p1_pill = page.locator('#problems .filter-strip .pill[data-priority="P1"]')
    p1_pill.click()
    assert p1_pill.get_attribute("aria-pressed") == "true"
    p1_badges = page.locator("#problems article.finding .meta .badge").all_inner_texts()
    assert p1_badges and all(b == "P1" for b in p1_badges), p1_badges

    # 2. 1-Glance Horizontal Causal Trace Breadcrumb on cross-file P1 null-deref finding.
    strip = page.locator("#problems .trace-strip").first
    strip.wait_for()
    crumbs = strip.locator(".trace-crumb")
    crumb_count = crumbs.count()
    assert crumb_count >= 3, crumb_count
    assert strip.locator(".trace-arrow").count() == crumb_count - 1
    strip_text = strip.inner_text()
    assert "main.ts:" in strip_text and "get.ts:" in strip_text and "read.ts:" in strip_text, strip_text
    assert crumbs.nth(crumb_count - 1).get_attribute("aria-current") == "step"
    assert crumbs.first.evaluate("el => getComputedStyle(el).userSelect") == "text"

    # Clicking step 0 jumps directly to Step 1 and moves active highlight.
    crumbs.first.click()
    assert crumbs.first.get_attribute("aria-current") == "step"
    assert crumbs.nth(crumb_count - 1).get_attribute("aria-current") is None
    trace_box = page.locator("#problems .trace").first
    assert f"Step 1 of {crumb_count}" in trace_box.inner_text()
    assert "main.ts" in trace_box.locator(".paired .location").first.inner_text()

    # Keyboard ArrowRight advances step and moves breadcrumb highlight.
    trace_box.focus()
    page.keyboard.press("ArrowRight")
    assert crumbs.nth(1).get_attribute("aria-current") == "step"
    assert f"Step 2 of {crumb_count}" in trace_box.inner_text()

    # Phone viewport stacks trace breadcrumb vertically with zero horizontal overflow.
    page.set_viewport_size({"width": 390, "height": 844})
    assert strip.evaluate("el => getComputedStyle(el).flexDirection") == "column"
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")

    page.set_viewport_size({"width": 1440, "height": 900})
    page.locator('#problems .filter-strip .pill[data-priority="all"]').click()

    # Unified Patch tab & sticky file headers.
    page.locator('nav a[href="#diffs"]').click()
    page.locator("#diffs .file-head").first.wait_for()
    assert page.locator("#diffs .file-head").first.evaluate("el => getComputedStyle(el).position") == "sticky"
    diffs_files_orig = page.locator("#diffs .file").count()
    assert diffs_files_orig >= 1

    page.locator('nav a[href="#problems"]').click()
    page.locator("#problems article.finding").first.wait_for()

    # 3. Compact HTML Export (inside More menu) & DecompressionStream('gzip') Round-Trip.
    orig_findings_count = page.locator("#problems article.finding").count()
    orig_raw_data = page.locator("#slopzero-data").text_content()
    page.locator("#summary > details > summary").click()
    with page.expect_download() as dl_info:
        page.locator('button[data-action="download-compact-html"]').click()
    dl = dl_info.value
    assert dl.suggested_filename == "slopzero-report-compact.html"
    compact_path = root / "flagship-compact.html"
    dl.save_as(str(compact_path))

    compact_text = compact_path.read_text(encoding="utf-8")
    assert 'type="application/gzip+base64" id="slopzero-data-gz"' in compact_text
    assert 'type="application/gzip+base64" id="slopzero-view-gz"' in compact_text
    assert 'id="slopzero-data"' not in compact_text
    assert 'id="slopzero-view"' not in compact_text
    assert len(compact_path.read_bytes()) < len(report_path.read_bytes()), (
        len(compact_path.read_bytes()),
        len(report_path.read_bytes()),
    )
    # Default report's #slopzero-data stays 1:1 untouched.
    assert page.locator("#slopzero-data").text_content() == orig_raw_data

    # Open compact HTML directly in Playwright Chrome and verify identical rendering with 0 errors.
    page.goto(compact_path.as_uri())
    page.locator("#problems article.finding").first.wait_for()
    assert page.locator("#problems article.finding").count() == orig_findings_count
    assert page.locator("#problems .trace-strip .trace-crumb").count() == crumb_count
    # Pristine snapshot ensures no duplicate icons on reboot.
    assert page.locator("#search .icon").count() == 1
    assert page.locator("#summary > details > summary .icon").count() == 1
    page.locator('nav a[href="#diffs"]').click()
    page.locator("#diffs .unified").first.wait_for()
    assert page.locator("#diffs .file").count() == diffs_files_orig
    assert page.locator("#diffs .unified .tok-kw").count() > 0
    assert not errors, errors

    # 4. Corrupt compact HTML shows clean fallback error banner.
    bad_path = root / "corrupt-compact.html"
    start = compact_text.index('id="slopzero-data-gz">') + len('id="slopzero-data-gz">')
    end = compact_text.index("</script>", start)
    bad_path.write_text(compact_text[:start] + "not-valid-base64!!!" + compact_text[end:], encoding="utf-8")
    bad_page = browser.new_page(offline=True)
    try:
        bad_page.goto(bad_path.as_uri())
        banner = bad_page.locator(".boot-error[role='alert']")
        banner.wait_for()
        assert "Could not decode compact report" in banner.inner_text()
    finally:
        bad_page.close()


def regression_test_generator(page, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"repro","private":true,"main":"checkout.ts","type":"module"}')
    (root / "customer.ts").write_text(
        "export function country(user: any) {\n"
        "  return user.billing!.code\n"
        "}\n"
        "export const deadCode = 123\n"
    )
    (root / "checkout.ts").write_text(
        "import { country } from './customer'\n"
        "export function checkout() {\n"
        "  country({ billing: { code: 'US' } })\n"
        "  return country({})\n"
        "}\n"
    )

    html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root)
    report_path = root / "repro.html"
    report_path.write_bytes(html)
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(report_path.as_uri())

    raw_before = page.locator("#slopzero-data").text_content()
    cards = page.locator("#problems article.finding")
    assert cards.count() >= 2, cards.count()

    # The P1 null-deref card with callable witness renders Copy regression test + Preview test.
    p1_card = cards.filter(has_text="null-deref-on-feasible-path").first
    copy_btn = p1_card.get_by_role("button", name="Copy regression test")
    preview_btn = p1_card.get_by_role("button", name="Preview test")
    copy_btn.wait_for()
    preview_btn.wait_for()
    assert preview_btn.get_attribute("aria-expanded") == "false"
    assert p1_card.locator(".repro-preview").is_hidden()

    # Findings lacking a callable witness MUST NOT render the regression test buttons.
    non_witness_cards = page.locator('#problems article.finding:not(:has-text("null-deref-on-feasible-path"))')
    assert non_witness_cards.count() >= 1
    assert non_witness_cards.locator('button[data-action="copy-repro"]').count() == 0
    assert non_witness_cards.locator('button[data-action="preview-repro"]').count() == 0

    # Clicking Preview test reveals syntax-highlighted TS with import, failing call, and safe baseline.
    preview_btn.click()
    hide_btn = p1_card.get_by_role("button", name="Hide test")
    hide_btn.wait_for()
    assert hide_btn.get_attribute("aria-expanded") == "true"
    code_region = p1_card.locator(".repro-code")
    code_region.wait_for()
    assert code_region.locator(".tok-kw").count() > 0
    assert code_region.locator(".tok-str").count() > 0
    assert code_region.locator(".tok-cmt").count() > 0
    preview_text = code_region.inner_text()
    assert "import { describe, it, expect } from 'vitest';" in preview_text, preview_text
    assert "import { country } from './customer';" in preview_text, preview_text
    assert "country({})" in preview_text, preview_text
    assert "country({ billing: { code: 'US' } })" in preview_text, preview_text

    # Clicking Copy regression test writes the runnable Vitest test to clipboard with Copied feedback.
    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => { window.reproCopied = text; }}
    })""")
    copy_btn.click()
    page.wait_for_function("() => typeof window.reproCopied === 'string' && window.reproCopied.length > 0")
    assert "Copied!" in copy_btn.inner_text()
    copied_vitest = page.evaluate("window.reproCopied")
    assert "import { describe, it, expect } from 'vitest';" in copied_vitest, copied_vitest
    assert "import { country } from './customer';" in copied_vitest, copied_vitest
    assert "country({})" in copied_vitest, copied_vitest
    assert "country({ billing: { code: 'US' } })" in copied_vitest, copied_vitest

    # Switching runner to node:test updates preview and copied output.
    p1_card.locator('.repro-runner button[data-runner="node"]').click()
    node_preview = code_region.inner_text()
    assert "import { describe, it } from 'node:test';" in node_preview, node_preview
    assert "assert.doesNotThrow(() => country({}))" in node_preview, node_preview
    assert "assert.doesNotThrow(() => country({ billing: { code: 'US' } }))" in node_preview, node_preview
    copy_btn.click()
    page.wait_for_function("() => window.reproCopied.includes('node:test')")

    # Zero overlap and zero horizontal overflow across desktop, tablet, and phone in light & dark modes.
    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 820, "height": 1080}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            ok = p1_card.locator(".repro").evaluate("""root => {
                const btns = [...root.querySelectorAll('.repro-controls button')].map(b => b.getBoundingClientRect());
                if (btns.length !== 2) return {ok: false, reason: 'expected 2 controls'};
                const [a, b] = btns;
                const xOverlap = Math.min(a.right, b.right) - Math.max(a.left, b.left);
                const yOverlap = Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top);
                if (xOverlap > 1 && yOverlap > 1) return {ok: false, reason: 'controls overlap'};
                return {ok: document.documentElement.scrollWidth <= innerWidth, scrollWidth: document.documentElement.scrollWidth, innerWidth};
            }""")
            assert ok["ok"], (scheme, vp, ok)

    # Collapsing Preview test hides the snippet cleanly; #slopzero-data stays 1:1 untouched.
    hide_btn.click()
    assert preview_btn.get_attribute("aria-expanded") == "false"
    assert p1_card.locator(".repro-preview").is_hidden()
    assert page.locator("#slopzero-data").text_content() == raw_before
    assert not errors, errors


def assert_arch_svg_no_overlap(svg, label):
    ok = svg.evaluate("""el => {
        const boxes = [...el.querySelectorAll('.arch-node .arch-node-box')].map(n => ({
            id: n.parentElement?.dataset.nodeId ?? '',
            r: n.getBoundingClientRect(),
        }));
        if (boxes.length < 2) return {ok: false, reason: 'expected >= 2 nodes', count: boxes.length};
        for (let i = 0; i < boxes.length; i++) {
            const a = boxes[i].r;
            if (a.width <= 0 || a.height <= 0) return {ok: false, reason: 'empty node box', id: boxes[i].id};
            for (let j = i + 1; j < boxes.length; j++) {
                const b = boxes[j].r;
                const xOverlap = Math.min(a.right, b.right) - Math.max(a.left, b.left);
                const yOverlap = Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top);
                if (xOverlap > 0.5 && yOverlap > 0.5) {
                    return {ok: false, reason: 'node overlap', a: boxes[i].id, b: boxes[j].id, xOverlap, yOverlap};
                }
            }
        }
        const edges = el.querySelectorAll('.arch-edge .arch-edge-line').length;
        const heads = el.querySelectorAll('.arch-edge .arch-edge-head').length;
        if (edges < 2 || heads !== edges) return {ok: false, reason: 'missing directed edges', edges, heads};
        return {
            ok: document.documentElement.scrollWidth <= innerWidth,
            scrollWidth: document.documentElement.scrollWidth,
            innerWidth,
            nodes: boxes.length,
            edges,
        };
    }""")
    assert ok["ok"], (label, ok)


def arch_map_and_simulator(page, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"cycle-sim","private":true,"main":"main.ts","type":"module"}')
    (root / "orders.ts").write_text(
        "import { taxRate } from './pricing'\n"
        "export const CURRENCY = 'USD'\n"
        "export function orderTotal(price: number) { return price * (1 + taxRate()) }\n"
        "export const deadOrderHelper = 99\n"
    )
    (root / "pricing.ts").write_text(
        "import { CURRENCY } from './orders'\n"
        "export function taxRate() { return CURRENCY === 'USD' ? 0.08 : 0.2 }\n"
        "export function formatList(xs: string[][]) { return xs.map(x => x).flat() }\n"
    )
    (root / "main.ts").write_text(
        "import { orderTotal } from './orders'\n"
        "import { formatList } from './pricing'\n"
        "export function run(xs: string[][]) { return [orderTotal(10), formatList(xs)] }\n"
    )

    html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root)
    report_path = root / "cycle-map.html"
    report_path.write_bytes(html)
    url = report_path.as_uri()
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(url)

    raw_before = page.locator("#slopzero-data").text_content()
    data = page.evaluate("JSON.parse(document.getElementById('slopzero-data').textContent)")
    break_cycle_idx = next(i for i, m in enumerate(data["moves"]) if m["kind"] == "break-cycle")
    orig_health = data["summary"]["health"]
    assert orig_health is not None and orig_health < 100, orig_health

    # 1. Compact cycle-ring SVG renders directly on the module-cycle finding card.
    cycle_card = page.locator("#problems article.finding").filter(has_text="module-cycle").first
    finding_svg = cycle_card.locator(".arch-map-svg")
    finding_svg.wait_for()
    assert finding_svg.locator(".arch-node").count() == 2
    assert finding_svg.locator(".arch-edge").count() == 2

    # Hovering a node highlights connected edges; mouseleave clears it.
    first_node = finding_svg.locator(".arch-node").first
    first_node.dispatch_event("mouseenter")
    assert finding_svg.evaluate("el => el.classList.contains('arch-map-hovering')")
    assert finding_svg.locator(".arch-edge.arch-active").count() == 2
    first_node.dispatch_event("mouseleave")
    assert not finding_svg.evaluate("el => el.classList.contains('arch-map-hovering')")

    # Zero overlapping node bounding boxes & zero overflow across light/dark and desktop/mobile.
    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 820, "height": 1080}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            assert_arch_svg_no_overlap(finding_svg, ("finding-cycle", scheme, vp))

    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")

    # 2. Clicking an SVG node navigates cleanly without JS errors.
    pricing_node = finding_svg.locator('.arch-node[data-node-id="pricing.ts"]')
    pricing_node.click()
    page.wait_for_function("() => location.hash.startsWith('#f-')")
    assert page.locator(page.evaluate("location.hash")).inner_text().find("pricing.ts") >= 0

    # 3. Full Cycle & Architecture Map panel in Targets view.
    page.goto(url + "#targets")
    overview_svg = page.locator("#targets .arch-map-overview .arch-map-svg")
    overview_svg.wait_for()
    assert_arch_svg_no_overlap(overview_svg, "targets-overview")
    overview_svg.locator('.arch-node[data-node-id="orders.ts"]').click()
    page.wait_for_function("() => location.hash.startsWith('#f-')")

    # 4. Live Cycle impact in unified Patch view: shows affected cycle only when selected move breaks it.
    page.locator('nav a[href="#diffs"]').click()
    summary = page.locator("#diffs .patch-summary")
    summary.wait_for()
    sim_all = summary.inner_text()
    assert "cycles: 2 → 0" in sim_all, sim_all
    assert f"Health {orig_health} → 100" in sim_all, sim_all
    assert "findings resolved" in sim_all, sim_all
    assert summary.get_attribute("data-sim-cycles-after") == "0"
    assert summary.get_attribute("data-sim-health") == "100"

    preview_card = page.locator("#diffs .diffs-cycle-slot .arch-map").first
    preview_card.wait_for()
    assert preview_card.get_attribute("data-cycle-state") == "broken"
    assert "Cycle broken" in preview_card.inner_text()
    assert_arch_svg_no_overlap(preview_card.locator(".arch-map-svg"), "diffs-cycle-broken")

    # Open Edit selection & uncheck break-cycle: unrelated cycle diagram hides & Preview banner appears!
    page.locator("#diffs .patch-edit-selection > summary").click()
    break_cb = page.locator(f'#diffs .patch-edit-selection input[type="checkbox"][data-move="{break_cycle_idx}"]')
    break_cb.uncheck()
    sim_unchecked = summary.inner_text()
    assert "cycles: 2 → 2" not in sim_unchecked, sim_unchecked
    assert summary.get_attribute("data-sim-cycles-after") == "2"
    assert summary.get_attribute("data-sim-health") == str(orig_health)
    assert page.locator("#diffs .diffs-cycle-slot").is_hidden()
    assert page.locator("#diffs .diffs-cycle-slot .arch-map").count() == 0
    assert "Preview · selection changed" in page.locator("#diffs .patch-preview-bar").inner_text()

    # Restore verified patch: cycles returns to 2 -> 0, health returns to 100, affected cycle preview returns!
    page.locator('#diffs button[data-action="restore-verified"]').click()
    assert "cycles: 2 → 0" in summary.inner_text()
    assert summary.get_attribute("data-sim-cycles-after") == "0"
    assert summary.get_attribute("data-sim-health") == "100"
    assert page.locator("#diffs .diffs-cycle-slot .arch-map").first.get_attribute("data-cycle-state") == "broken"

    # Mobile check on Patch affected cycle preview.
    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            assert_arch_svg_no_overlap(page.locator("#diffs .diffs-cycle-slot .arch-map-svg").first, ("diffs-sim", scheme, vp))

    # #slopzero-data stays 1:1 untouched.
    assert page.locator("#slopzero-data").text_content() == raw_before

    # 5. Giant 20-module SCC caps displayed SVG nodes cleanly at 16 with a +5 more pill and 0 overlaps.
    big_dir = root / "giant_scc"
    big_dir.mkdir()
    (big_dir / "package.json").write_text('{"name":"giant-scc","private":true,"main":"m00.ts","type":"module"}')
    for i in range(20):
        nxt = (i + 1) % 20
        (big_dir / f"m{i:02d}.ts").write_text(
            f"import {{ fn{nxt:02d} }} from './m{nxt:02d}'\n"
            f"export function fn{i:02d}(n: number): number {{ return n > 0 ? fn{nxt:02d}(n - 1) + 1 : 0 }}\n"
        )
    big_html = subprocess.check_output([binary, "--format", "html", "--only", "module-cycle", "--fail-on", "none", "."], cwd=big_dir)
    big_path = big_dir / "giant.html"
    big_path.write_bytes(big_html)
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(big_path.as_uri())
    giant_svg = page.locator("#problems .arch-map-svg").first
    giant_svg.wait_for()
    assert giant_svg.locator(".arch-node").count() == 16
    more_pill = giant_svg.locator('.arch-node[data-node-id="__more__"]')
    assert more_pill.locator(".arch-node-label").text_content().strip() == "+5 more"
    assert_arch_svg_no_overlap(giant_svg, "giant-20-scc-desktop")
    more_pill.click()
    assert page.locator("#problems .arch-overflow .arch-overflow-chip").count() == 5
    page.set_viewport_size({"width": 390, "height": 844})
    assert_arch_svg_no_overlap(giant_svg, "giant-20-scc-mobile")
    assert not errors, errors


def constant_sensitivity_dial(page, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"dial-demo","private":true,"type":"module"}')
    src = root / "src"
    src.mkdir()
    (src / "quota-bar.ts").write_text(
        "const NEAR_BAND = 5;\n"
        "export function quotaTone(used: number, expected: number): 'ok' | 'near' | 'over' {\n"
        "  if (used <= expected) return 'ok';\n"
        "  if (used - expected <= NEAR_BAND) return 'near';\n"
        "  return 'over';\n"
        "}\n"
    )
    (src / "quota-bar.test.ts").write_text(
        "import { describe, it, expect } from 'vitest';\n"
        "import { quotaTone } from './quota-bar';\n"
        "describe('quotaTone', () => {\n"
        "  it('checks quota tones', () => {\n"
        "    expect(quotaTone(0, 50)).toBe('ok');\n"
        "    expect(quotaTone(40, 40)).toBe('ok');\n"
        "    expect(quotaTone(43, 43)).toBe('ok');\n"
        "    expect(quotaTone(44, 43)).toBe('near');\n"
        "    expect(quotaTone(46, 43)).toBe('near');\n"
        "    expect(quotaTone(60, 43)).toBe('over');\n"
        "    expect(quotaTone(95, 50)).toBe('over');\n"
        "  });\n"
        "});\n"
    )

    html = subprocess.check_output(
        [binary, "--format", "html", "--only", "under-tested-threshold-constant", "--fail-on", "none", "."],
        cwd=root,
    )
    report_path = root / "dial.html"
    report_path.write_bytes(html)
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(report_path.as_uri())

    dial_card = page.locator("#problems .dial-card").first
    dial_card.wait_for()
    assert "Constant sensitivity dial" in dial_card.locator(".dial-title").inner_text()
    assert "NEAR_BAND = 5" in dial_card.locator(".dial-value").inner_text()

    badge = dial_card.locator(".dial-badge")
    assert badge.inner_text().strip() == "All 7 tests pass"
    assert badge.get_attribute("data-dial-state") == "safe"

    slider = dial_card.locator('input.dial-range[type="range"]')
    assert slider.get_attribute("min") == "1"
    assert slider.get_attribute("max") == "18"
    assert slider.input_value() == "5"

    # Drag inside the untested slack band (3): all 7 tests still pass while behavior flips.
    slider.fill("3")
    slider.dispatch_event("input")
    assert dial_card.locator(".dial-value").inner_text().strip() == "NEAR_BAND = 3"
    assert badge.inner_text().strip() == "All 7 tests pass"
    assert badge.get_attribute("data-dial-state") == "safe"
    readout_3 = dial_card.locator(".dial-readout").inner_text()
    assert "'near'" in readout_3 and "'over'" in readout_3, readout_3

    # Drag below lo (2) and above hi (17): badge flips to failing boundary state.
    slider.fill("2")
    slider.dispatch_event("input")
    assert badge.inner_text().strip() == "Test fails"
    assert badge.get_attribute("data-dial-state") == "fail"

    slider.fill("17")
    slider.dispatch_event("input")
    assert badge.inner_text().strip() == "Test fails"
    assert badge.get_attribute("data-dial-state") == "fail"

    # Copy pinning test button copies the synthesized expect(...) assertions cleanly.
    page.evaluate("""Object.defineProperty(navigator, 'clipboard', {
        configurable: true, value: {writeText: async text => { window.dialCopied = text; }}
    })""")
    copy_btn = dial_card.get_by_role("button", name="Copy pinning test")
    copy_btn.click()
    page.wait_for_function("() => typeof window.dialCopied === 'string' && window.dialCopied.length > 0")
    assert "Copied!" in copy_btn.inner_text()
    copied = page.evaluate("window.dialCopied")
    assert "expect(quotaTone(48, 43)).toBe('near');" in copied, copied
    assert "expect(quotaTone(49, 43)).toBe('over');" in copied, copied

    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            overflow = page.evaluate("document.documentElement.scrollWidth <= innerWidth")
            assert overflow, (scheme, vp)
    assert not errors, errors


def study_laboratory(page, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"study-lab","private":true,"type":"module"}')
    (root / "index.ts").write_text("export function ok(x: number) { return x + 1 }\n")

    # 1. Verify real compact study HTML boots cleanly with 0 cases and 0 console errors.
    compact_html = subprocess.check_output(
        [binary, "--study", "all", "--format", "html", "--compact", "."],
        cwd=root,
    )
    compact_path = root / "study-empty-compact.html"
    compact_path.write_bytes(compact_html)
    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(compact_path.as_uri())
    page.locator("#results .study-lab").wait_for()
    assert "0 cases" in page.locator("#results .study-header").inner_text()

    # 2. Inject a synthetic StudyReport containing all 3 interactive kinds into the real HTML shell.
    shell_html = subprocess.check_output(
        [binary, "--study", "all", "--format", "html", "."],
        cwd=root,
    ).decode("utf-8")
    synthetic_report = {
        "version": 1,
        "study": "all",
        "repo": "study-lab",
        "head": "a9a16dc0c",
        "base": "c04c5e243",
        "analysis_ms": 18,
        "study_ms": 9,
        "cases": [
            {
                "study": "consumers",
                "id": "vike-render-overload",
                "title": "Overload reorder breaks Parameters<typeof render>[0]",
                "headline": "A two-line wrapper stops compiling even though base and head are mutually assignable.",
                "status": "witness",
                "scope": "source declarations",
                "assumptions": ["strict compiler options"],
                "source_digests": [["src/abort.ts", "sha256:1111"]],
                "sites": [
                    {
                        "path": "src/abort.ts",
                        "line": 87,
                        "column": 1,
                        "label": "reordered overload",
                        "excerpt": "export function render(url: `/${string}`): AbortRender",
                    }
                ],
                "summary_metrics": [
                    ["Mutual assignability", "yes"],
                    ["Direct calls unchanged", "8/8"],
                    ["Broken wrapper", "TS2322"],
                ],
                "input": "Parameters<typeof render>[0] = 404",
                "observations": [
                    "TypeScript resolves Parameters<typeof fn> from the last overload signature.",
                ],
                "alternatives": [
                    {
                        "id": "alt-wrapper",
                        "label": "Wrap this function",
                        "summary": "Fails on head with TS2322",
                        "outcome": ["base: OK", "head: TS2322"],
                        "code": "import { render } from 'vite-plugin-ssr/abort'\nconst status: Parameters<typeof render>[0] = 404",
                        "highlight": "TS2322 on 404",
                        "breaks": True,
                    },
                    {
                        "id": "alt-direct",
                        "label": "Call directly",
                        "summary": "Compiles cleanly on both base and head",
                        "outcome": ["base: OK", "head: OK"],
                        "code": "import { render } from 'vite-plugin-ssr/abort'\nrender(404)",
                        "highlight": "All 8 direct calls stay green",
                        "breaks": False,
                    },
                ],
                "interactive": {
                    "kind": "consumers",
                    "base_label": "Base declaration",
                    "head_label": "Head declaration",
                    "base_code": "export function render(url: `/${string}`): Error\nexport function render(statusCode: 401 | 404): Error",
                    "head_code": "export function render(statusCode: 401 | 404): Error\nexport function render(url: `/${string}`): Error",
                    "scenarios": [
                        {
                            "id": "direct",
                            "label": "Direct call",
                            "consumer_code": "import { render } from 'vite-plugin-ssr/abort'\nrender(404)",
                            "base_status": "OK",
                            "head_status": "OK",
                            "base_ok": True,
                            "head_ok": True,
                            "note": "Direct calls match all overloads.",
                        },
                        {
                            "id": "wrapper",
                            "label": "Wrapper",
                            "default": True,
                            "consumer_code": "import { render } from 'vite-plugin-ssr/abort'\nconst status: Parameters<typeof render>[0] = 404",
                            "base_status": "OK",
                            "head_status": "TS2322",
                            "base_ok": True,
                            "head_ok": False,
                            "diagnostic": "Type '404' is not assignable to type '`/${string}`'.",
                            "note": "Parameters<T> selects the last overload.",
                        },
                    ],
                },
                "coverage": "exhaustive up to depth 3",
                "unknown_reason": None,
            },
            {
                "study": "chunks",
                "id": "jsonl-tailer-utf8",
                "title": "Per-chunk UTF-8 decode corrupts JSON line",
                "headline": "Your JSON parsed cleanly 256 times and silently changed what the user typed in 240 of them.",
                "status": "witness",
                "scope": "append-only · full reads",
                "assumptions": ["Valid UTF-8 JSON line"],
                "source_digests": [["src/jsonl-tail.ts", "sha256:2222"]],
                "sites": [
                    {
                        "path": "src/jsonl-tail.ts",
                        "line": 68,
                        "column": 18,
                        "label": "per-chunk decode",
                        "excerpt": "buf.toString('utf8')",
                    }
                ],
                "summary_metrics": [
                    ["Partitions", "256"],
                    ["Parsed JSON", "256"],
                    ["Changed", "240"],
                ],
                "input": "\"é💡\"\n",
                "observations": ["Cuts after bytes 2, 4, 5, 6 change the parsed string."],
                "alternatives": [],
                "interactive": {
                    "kind": "chunks",
                    "bytes": [34, 195, 169, 240, 159, 146, 161, 34, 10],
                    "default_cuts": [2],
                    "bad_cuts": [2, 4, 5, 6],
                    "expect_json": True,
                },
                "coverage": "exhaustive over all 256 partitions",
                "unknown_reason": None,
            },
            {
                "study": "restart",
                "id": "registry-direct-write",
                "title": "Crash mid-save erases existing project on next Save",
                "headline": "243 of 243 partial direct writes reopen [] and permanently lose /a after the next Save.",
                "status": "exhaustive_within_scope",
                "scope": "one writer · process exit",
                "assumptions": ["Direct writeFile without temp+rename"],
                "source_digests": [["src/registry.ts", "sha256:3333"]],
                "sites": [
                    {
                        "path": "src/registry.ts",
                        "line": 362,
                        "column": 5,
                        "label": "catch-to-empty reader",
                        "excerpt": "catch { return { projects: [] } }",
                    }
                ],
                "summary_metrics": [
                    ["Payload bytes", "243"],
                    ["Data-loss prefixes", "243 / 243"],
                ],
                "input": "addProject('/b') then addProject('/c')",
                "observations": ["Atomic temp + rename preserves /a across all partial temp writes."],
                "alternatives": [],
                "interactive": {
                    "kind": "restart",
                    "total_bytes": 243,
                    "modes": [
                        {
                            "id": "direct",
                            "label": "Direct write",
                            "default": True,
                            "cuts": [
                                {
                                    "bytes": 0,
                                    "label": "0 bytes (truncated)",
                                    "disk": "",
                                    "reopen": "[]",
                                    "after_next_save": "[\"/c\"]",
                                    "lost": ["/a"],
                                    "status": "loss",
                                },
                                {
                                    "bytes": 1,
                                    "label": "1 byte (opening brace)",
                                    "disk": "{",
                                    "reopen": "[]",
                                    "after_next_save": "[\"/c\"]",
                                    "lost": ["/a"],
                                    "status": "loss",
                                },
                                {
                                    "bytes": 243,
                                    "label": "243 bytes (complete)",
                                    "disk": "{\"projects\":[\"/a\",\"/b\"]}",
                                    "reopen": "[\"/a\",\"/b\"]",
                                    "after_next_save": "[\"/a\",\"/b\",\"/c\"]",
                                    "lost": [],
                                    "status": "ok",
                                },
                            ],
                        },
                        {
                            "id": "atomic",
                            "label": "Atomic temp + rename",
                            "cuts": [
                                {
                                    "bytes": 1,
                                    "label": "1 temp byte (before rename)",
                                    "disk": "{\"projects\":[\"/a\"]}",
                                    "temp_disk": "{",
                                    "reopen": "[\"/a\"]",
                                    "after_next_save": "[\"/a\",\"/c\"]",
                                    "lost": [],
                                    "status": "preserved",
                                },
                                {
                                    "bytes": 243,
                                    "label": "After atomic rename",
                                    "disk": "{\"projects\":[\"/a\",\"/b\"]}",
                                    "reopen": "[\"/a\",\"/b\"]",
                                    "after_next_save": "[\"/a\",\"/b\",\"/c\"]",
                                    "lost": [],
                                    "status": "ok",
                                },
                            ],
                        },
                    ],
                },
                "coverage": "all 244 byte prefixes",
                "unknown_reason": None,
            },
        ],
    }

    marker = '<script type="application/json" id="slopzero-data">'
    start = shell_html.index(marker) + len(marker)
    end = shell_html.index("</script>", start)
    encoded = json.dumps(synthetic_report).replace("<", "\\u003c")
    synth_path = root / "study-synthetic.html"
    synth_path.write_text(shell_html[:start] + encoded + shell_html[end:], encoding="utf-8")

    page.goto(synth_path.as_uri())
    page.locator("#results .study-card").first.wait_for()
    assert page.locator("#results .study-card").count() == 3

    # Consumers: verify syntax highlight + Direct call vs Wrapper toggle + alternatives switcher.
    cons = page.locator('.study-card[data-study-kind="consumers"]')
    assert cons.locator(".study-code .tok-kw").count() > 0
    assert "TS2322" in cons.locator(".study-diag-head").inner_text()
    cons.locator('.study-scenario-btn[data-scenario-id="direct"]').click()
    assert "OK" in cons.locator(".study-diag-head").inner_text()
    assert "render(404)" in cons.locator(".study-consumer-code").inner_text()
    cons.locator('.study-scenario-btn[data-scenario-id="wrapper"]').click()
    assert "TS2322" in cons.locator(".study-diag-head").inner_text()

    cons.locator('.study-alt-btn[data-alt-id="alt-direct"]').click()
    assert cons.locator('.study-alt-btn[data-alt-id="alt-direct"]').get_attribute("aria-pressed") == "true"
    assert "Compiles cleanly" in cons.locator(".study-alt-panel").inner_text()

    # Chunks: click byte gaps to toggle splits and verify live JSON valid + decoded vs single-read output.
    chunks = page.locator('.study-card[data-study-kind="chunks"]')
    gap2 = chunks.locator('.study-gap[data-cut="2"]')
    gap4 = chunks.locator('.study-gap[data-cut="4"]')
    assert gap2.get_attribute("aria-pressed") == "true"
    assert chunks.locator(".study-chunk-json").get_attribute("data-json-valid") == "true"
    assert chunks.locator(".study-chunk-diff").get_attribute("data-changed") == "true"
    assert "\ufffd" in chunks.locator(".study-chunk-split-out").inner_text()

    gap2.click()
    assert gap2.get_attribute("aria-pressed") == "false"
    assert chunks.locator(".study-chunk-diff").get_attribute("data-changed") == "false"
    assert chunks.locator(".study-chunk-split-out").inner_text() == chunks.locator(".study-chunk-single-out").inner_text()

    gap4.click()
    assert gap4.get_attribute("aria-pressed") == "true"
    assert chunks.locator(".study-chunk-json").get_attribute("data-json-valid") == "true"
    assert chunks.locator(".study-chunk-diff").get_attribute("data-changed") == "true"
    assert "\ufffd" in chunks.locator(".study-chunk-split-out").inner_text()

    # Restart: drag/click crash cuts and toggle Direct Write vs Atomic Temp+Rename.
    restart = page.locator('.study-card[data-study-kind="restart"]')
    assert "/a" in restart.locator(".study-restart-lost").inner_text()
    slider = restart.locator("input.study-restart-slider")
    slider.fill("2")
    slider.dispatch_event("input")
    assert '["/a","/b"]' in restart.locator(".study-restart-reopen").inner_text()
    assert "No records lost" in restart.locator(".study-restart-lost").inner_text()

    restart.locator('.study-cut-btn[data-cut-index="1"]').click()
    assert restart.locator(".study-restart-disk").inner_text().strip() == "{"
    assert "[]" in restart.locator(".study-restart-reopen").inner_text()
    assert "/a" in restart.locator(".study-restart-lost").inner_text()

    restart.locator('.study-mode-btn[data-mode-id="atomic"]').click()
    assert '["/a"]' in restart.locator(".study-restart-reopen").inner_text()
    assert '["/a","/c"]' in restart.locator(".study-restart-next").inner_text()
    assert "No records lost" in restart.locator(".study-restart-lost").inner_text()

    # Zero horizontal overflow across light/dark and desktop/mobile.
    for scheme in ("light", "dark"):
        page.emulate_media(color_scheme=scheme)
        for vp in ({"width": 1440, "height": 900}, {"width": 820, "height": 1080}, {"width": 390, "height": 844}, {"width": 320, "height": 568}):
            page.set_viewport_size(vp)
            assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"), (scheme, vp)
    assert not errors, errors


def twin_key_counting_and_alternatives(page, binary, root):
    errors = []
    page.on("pageerror", lambda error: errors.append("pageerror: " + str(error)))
    page.on("console", lambda msg: errors.append("console: " + msg.text) if msg.type == "error" else None)
    page.on("request", lambda req: None if req.url.startswith(("file:", "blob:", "data:")) else errors.append("net: " + req.url))

    (root / "package.json").write_text('{"name":"twins-ui","private":true,"main":"src/main.ts","type":"module"}')
    (root / "src").mkdir()
    (root / "src" / "main.ts").write_text("import { used } from './other'\nexport function main() { return used() }\n")
    (root / "src" / "other.ts").write_text(
        "export function used() { return 1 }\n"
        "export function unused(x: unknown): [\n"
        "  any,\n"
        "  any,\n"
        "] {\n"
        "  return [x, x]\n"
        "}\n"
    )
    shell_html = subprocess.check_output([binary, "--format", "html", "--fail-on", "none", "."], cwd=root).decode("utf-8")

    # Mutate embedded JSON to exercise exact twin-key occurrence counting (1, 1, 2, 1),
    # partial budget badge, Alternatives disclosure, and unrelated cycle suppression.
    marker = '<script type="application/json" id="slopzero-data">'
    start = shell_html.index(marker) + len(marker)
    end = shell_html.index("</script>", start)
    data = json.loads(shell_html[start:end])

    any_rows = [f for f in data["findings"] if f["rule"] == "any-type"]
    assert len(any_rows) == 2 and any_rows[0]["key"] == any_rows[1]["key"], any_rows
    twin_key = any_rows[0]["key"]
    idx0, idx1 = any_rows[0]["index"], any_rows[1]["index"]

    # Add an unrelated module-cycle finding so we can assert it NEVER renders above unrelated diffs.
    cycle_idx = len(data["findings"])
    data["findings"].append({
        "index": cycle_idx,
        "rule": "module-cycle",
        "priority": "P2",
        "lane": "shape",
        "target": None,
        "category": "architecture",
        "rank": 50.0,
        "status": "new",
        "key": "module-cycle:src/cycA.ts#<module>:deadbeef",
        "measure": 2,
        "base_measure": None,
        "path": "src/cycA.ts",
        "span": {"line": 1, "column": 1, "start": 0, "end": 10},
        "message": "Import cycle across 2 files: src/cycA.ts, src/cycB.ts",
        "help": "break the cycle",
        "witness": [
            {"path": "src/cycA.ts", "span": {"line": 1, "column": 1, "start": 0, "end": 10}, "note": "imports src/cycB.ts"},
            {"path": "src/cycB.ts", "span": {"line": 1, "column": 1, "start": 0, "end": 10}, "note": "imports src/cycA.ts"},
        ],
        "links": [],
        "impact": 20,
    })

    # Construct 3 included moves clearing twin0 ([idx0]), twin1 ([idx1]), and twin0 again ([idx0]),
    # plus 1 alternative non-included move with an exclusion reason.
    patch_file = {
        "path": "src/other.ts",
        "oldPath": "src/other.ts",
        "header": "--- a/src/other.ts\n+++ b/src/other.ts\n",
        "hunks": ["@@ -3,2 +3,2 @@\n-  const a: any = 1\n+  const a: number = 1\n"],
    }
    patch_file_b = {
        "path": "src/other.ts",
        "oldPath": "src/other.ts",
        "header": "--- a/src/other.ts\n+++ b/src/other.ts\n",
        "hunks": ["@@ -4,1 +4,1 @@\n-  const b: any = 2\n+  const b: number = 2\n"],
    }
    patch_file_alt = {
        "path": "src/other.ts",
        "oldPath": "src/other.ts",
        "header": "--- a/src/other.ts\n+++ b/src/other.ts\n",
        "hunks": ["@@ -3,2 +3,2 @@\n-  any,\n+  unknown,\n"],
    }
    data["plan"]["patches"] = [
        {"id": "p-a", "files": [patch_file]},
        {"id": "p-b", "files": [patch_file_b]},
        {"id": "p-c", "files": [patch_file]},
        {"id": "p-alt", "files": [patch_file_alt]},
        {"id": "p-end", "files": [patch_file, patch_file_b]},
    ]
    base_payoff = {
        "cleared": {"P1": 0, "P2": 1, "P3": 0, "P4": 0},
        "targets_cleared": 0,
        "cyclic_files": 0,
        "states_cut": 0,
        "carried": 0,
        "touched": 0,
        "cost": {"inverted": 0, "newly_exported": 0, "callers": 0, "files_edited": 1, "decls_moved": 0, "lines_moved": 0},
    }
    def mk_move(pid, step, indices):
        return {
            "kind": "tighten-types",
            "path": "src/other.ts",
            "outcome": "1 finding cleared",
            "patchId": pid,
            "certificateId": "cert-" + pid,
            "aims": [twin_key],
            "steps": [{"text": step, "at": None}],
            "edits": [],
            "text": None,
            "value": 10,
            "leverage": 1,
            "roi": 10,
            "score": {"band": 1, "value": 10, "expense": 1, "source": "verified"},
            "proof": {"kind": "order_kept"},
            "explanation": "1 file changed",
            "postcondition": "verified",
            "payoff": base_payoff,
            "clears": [twin_key for _ in indices],
            "clearsIndices": indices,
            "carries": [],
            "touches": [],
        }

    data["moves"] = [
        mk_move("p-a", "Tighten first twin any on line 3", [idx0]),
        mk_move("p-b", "Tighten second twin any on line 4", [idx1]),
        mk_move("p-c", "Alternate pass clearing line 3 again", [idx0]),
        mk_move("p-alt", "Alternative non-selected rewrite", [idx0]),
    ]
    data["plan"]["dag"] = {
        "nodes": [
            {"id": 0, "move": 0, "conflicts": [], "requires": [], "unlocks": [], "requiresAny": [], "benefitsAfter": []},
            {"id": 1, "move": 1, "conflicts": [], "requires": [], "unlocks": [], "requiresAny": [], "benefitsAfter": []},
            {"id": 2, "move": 2, "conflicts": [], "requires": [], "unlocks": [], "requiresAny": [], "benefitsAfter": []},
            {"id": 3, "move": 3, "conflicts": [0], "requires": [], "unlocks": [], "requiresAny": [], "benefitsAfter": []},
        ],
        "roots": [0, 1, 2, 3],
        "waves": [[0, 1, 2]],
        "unplayed": 0,
    }
    data["plan"]["constraints"] = [
        {"node": 0, "requiresAny": [], "benefitsAfter": [], "conflicts": []},
        {"node": 1, "requiresAny": [], "benefitsAfter": [], "conflicts": []},
        {"node": 2, "requiresAny": [], "benefitsAfter": [], "conflicts": []},
        {"node": 3, "requiresAny": [], "benefitsAfter": [], "conflicts": [0]},
    ]
    data["plan"]["forbidden"] = []
    data["plan"]["groups"] = [[
        {"move": 0, "parent": None, "relation": "primary"},
        {"move": 1, "parent": None, "relation": "primary"},
        {"move": 2, "parent": None, "relation": "primary"},
        {"move": 3, "parent": 0, "relation": "orinstead", "delta": "1 more file edited", "steps": ["Alternative step"]},
    ]]
    data["plan"]["endstate"] = {
        "included": [0, 1, 2],
        "patchId": "p-end",
        "filesChanged": 1,
        "excluded": [{"node": 3, "reason": "Excluded because move #1 already clears this finding"}],
        "cyclic_files_before": 2,
        "cyclic_files_after": 2,
        "findings_cured": 2,
        "states_cut": 0,
        "zero_regressions": True,
        "greedy": False,
    }
    data["plan"]["budget"] = {
        "limit_ms": 20000,
        "analysis_ms": 800,
        "planning_ms": 1200,
        "complete": False,
        "rounds": 1,
        "judge_runs": 10,
        "fixes": {"found": 1021, "checked": 29, "rejected": 83, "not_reached": 909},
    }

    # Extend #slopzero-view rows with one row for the added cycle finding so unpack() matches indices.
    vmarker = '<script type="application/json" id="slopzero-view">'
    vstart = shell_html.index(vmarker) + len(vmarker)
    vend = shell_html.index("</script>", vstart)
    view_obj = json.loads(shell_html[vstart:vend])
    view_obj["rows"].append(["import { b } from './cycB'", [0, 6], [], []])

    encoded_data = json.dumps(data).replace("<", "\\u003c")
    encoded_view = json.dumps(view_obj).replace("<", "\\u003c")
    mutated = shell_html[:start] + encoded_data + shell_html[end:vstart] + encoded_view + shell_html[vend:]
    twin_path = root / "twins.html"
    twin_path.write_text(mutated, encoding="utf-8")

    page.set_viewport_size({"width": 1440, "height": 900})
    page.emulate_media(color_scheme="light")
    page.goto(twin_path.as_uri())

    # 1. Partial budget badge shows crisp "112 / 1,021 checked" with accessible label, never "partial budget".
    checked_pill = page.locator("header .checked-status")
    checked_pill.wait_for()
    assert "112" in checked_pill.inner_text() and "checked" in checked_pill.inner_text(), checked_pill.inner_text()
    assert checked_pill.get_attribute("aria-label") == "Fix candidates checked"
    assert "partial budget" not in page.locator("body").inner_text().lower()

    # Check first-screen layout budget on non-trace report at desktop & mobile.
    assert_first_screen_budget(page, "twins-desktop-1440", 320, 400)
    page.set_viewport_size({"width": 390, "height": 844})
    assert_first_screen_budget(page, "twins-mobile-390", 340, 450)
    page.set_viewport_size({"width": 1440, "height": 900})

    # 2. Patch view: unrelated cycle diagram is NOT shown, full verified selection reads findings_cured = 2.
    page.locator('nav a[href="#diffs"]').click()
    summary = page.locator("#diffs .patch-summary")
    summary.wait_for()
    assert summary.get_attribute("data-sim-findings") == "2"
    assert "2 findings resolved" in summary.inner_text()
    assert "cycles: 2 → 2" not in summary.inner_text()
    assert page.locator("#diffs .diffs-cycle-slot").is_hidden()
    assert page.locator("#diffs .diffs-cycle-slot .arch-map").count() == 0

    # 3. Twin-key occurrence counting: select {0} -> 1, {1} -> 1, {0,1} -> 2, {0,2} -> 1!
    edit_sel = page.locator("#diffs .patch-edit-selection")
    assert not edit_sel.evaluate("d => d.open")
    edit_sel.locator("> summary").click()
    cb0 = edit_sel.locator('input[type="checkbox"][data-move="0"]')
    cb1 = edit_sel.locator('input[type="checkbox"][data-move="1"]')
    cb2 = edit_sel.locator('input[type="checkbox"][data-move="2"]')

    # Only move 0 (clears [idx0]) -> 1
    cb1.uncheck()
    cb2.uncheck()
    assert summary.get_attribute("data-sim-findings") == "1", summary.inner_text()
    assert "1 finding resolved" in summary.inner_text()
    assert "Preview · selection changed" in page.locator("#diffs .patch-preview-bar").inner_text()

    # Only move 1 (clears [idx1]) -> 1
    cb0.uncheck()
    cb1.check()
    assert summary.get_attribute("data-sim-findings") == "1", summary.inner_text()

    # Move 0 + Move 1 (clears [idx0, idx1]) -> 2
    cb0.check()
    assert summary.get_attribute("data-sim-findings") == "2", summary.inner_text()
    assert "2 findings resolved" in summary.inner_text()

    # Move 0 + Move 2 (both clear [idx0]) -> 1!
    cb1.uncheck()
    cb2.check()
    assert summary.get_attribute("data-sim-findings") == "1", summary.inner_text()
    assert "1 finding resolved" in summary.inner_text()

    # Restore verified patch -> back to full verified count (2) & preview hidden.
    page.locator('#diffs button[data-action="restore-verified"]').click()
    assert summary.get_attribute("data-sim-findings") == "2"
    assert page.locator("#diffs .patch-preview-bar").is_hidden()

    # 4. Alternatives disclosure preserves exclusion reasons & #m-3 deep-link navigation.
    alts = page.locator("#diffs .patch-alternatives")
    assert not alts.evaluate("d => d.open")
    assert "Alternatives (1)" in alts.locator("> summary").inner_text()
    page.goto(twin_path.as_uri() + "#m-3")
    page.locator("#m-3 .unified").first.wait_for()
    assert alts.evaluate("d => d.open")
    assert page.locator("#m-3").evaluate("n => n.open && n === document.activeElement")
    assert "Excluded because move #1 already clears this finding" in alts.inner_text()
    assert not errors, errors


if __name__ == "__main__":
    flags = Path("/etc/devnet/chrome-gpu-flags")
    with tempfile.TemporaryDirectory() as tmp, sync_playwright() as pw:
        url = report(Path(sys.argv[1]).resolve(), Path(tmp))
        browser = pw.chromium.launch(channel="chrome", args=flags.read_text().split() if flags.exists() else [])
        page = browser.new_page(offline=True)
        try:
            check(page, url)
            embedded_review(page, Path(sys.argv[1]).resolve(), Path(tmp))
            with tempfile.TemporaryDirectory() as single:
                single_change(page, Path(sys.argv[1]).resolve(), Path(single))
                shared_evidence(page, Path(sys.argv[1]).resolve(), Path(single))
            with tempfile.TemporaryDirectory() as studio:
                diff_studio(page, Path(sys.argv[1]).resolve(), Path(studio))
            with tempfile.TemporaryDirectory() as flagship:
                flagship_ux_and_compact(page, browser, Path(sys.argv[1]).resolve(), Path(flagship))
            with tempfile.TemporaryDirectory() as twins_dir:
                twin_key_counting_and_alternatives(page, Path(sys.argv[1]).resolve(), Path(twins_dir))
            with tempfile.TemporaryDirectory() as repro_dir:
                regression_test_generator(page, Path(sys.argv[1]).resolve(), Path(repro_dir))
            with tempfile.TemporaryDirectory() as arch_dir:
                arch_map_and_simulator(page, Path(sys.argv[1]).resolve(), Path(arch_dir))
            with tempfile.TemporaryDirectory() as dial_dir:
                constant_sensitivity_dial(page, Path(sys.argv[1]).resolve(), Path(dial_dir))
            with tempfile.TemporaryDirectory() as study_dir:
                study_laboratory(page, Path(sys.argv[1]).resolve(), Path(study_dir))
        finally:
            page.close()
            browser.close()
