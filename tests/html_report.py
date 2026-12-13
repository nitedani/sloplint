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


if __name__ == "__main__":
    flags = Path("/etc/devnet/chrome-gpu-flags")
    with tempfile.TemporaryDirectory() as tmp, sync_playwright() as pw:
        url = report(Path(sys.argv[1]).resolve(), Path(tmp))
        browser = pw.chromium.launch(channel="chrome", args=flags.read_text().split() if flags.exists() else [])
        page = browser.new_page(offline=True)
        try:
            check(page, url)
            with tempfile.TemporaryDirectory() as single:
                single_change(page, Path(sys.argv[1]).resolve(), Path(single))
        finally:
            page.close()
            browser.close()
