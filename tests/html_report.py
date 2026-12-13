"""Offline interaction regression test. Run with Python Playwright, Chrome and a built slopzero binary.

    python3 tests/html_report.py target/debug/slopzero
"""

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
    page.get_by_role("button", name="Before / After").click()
    page.locator(root + " .split").first.wait_for()
    page.locator(root + " > summary").focus()
    page.keyboard.press("Enter")
    assert not page.locator(root).evaluate("n => n.open")
    page.keyboard.press("Enter")
    page.locator('nav a[href="#diffs"]').focus()
    page.keyboard.press("Enter")
    page.locator("#diffs .changes").first.wait_for()
    assert page.locator("main .patch").count() == 1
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
    for width in (320, 360, 390, 728, 1440):
        page.set_viewport_size({"width":width, "height":680})
        fit_frame(page, frame)
        assert frame.locator("#sections").evaluate("""nav => {
            for (const a of nav.querySelectorAll('a')) {
                const kids = [...a.children].map(c => c.getBoundingClientRect());
                if (kids.length === 2 && kids[1].width > 0 && kids[0].right > kids[1].left + 0.5) return false;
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
    frame.locator('a[href="#plan"]').click()
    frame.locator("#plan details > summary").first.click()
    frame.locator("#plan .patch").first.wait_for()
    frame.locator('a[href="#diffs"]').click()
    frame.locator("#diffs .unified").first.wait_for()
    assert frame.locator("main .patch").count() == 1
    frame.locator("#summary summary").first.click()
    panel = frame.locator("#summary .panel").inner_text()
    assert panel.count("Files analyzed") == 1 and "slopzero:" not in panel
    assert page.url == "about:blank" and not errors, errors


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
        finally:
            page.close()
            browser.close()
