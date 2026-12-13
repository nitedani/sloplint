"""Turn one slopzero range scan into a PR comment. Never execute code from the PR."""

import base64
import html
import json
import os
import re
import sys
import unicodedata
import urllib.parse
import urllib.request
from pathlib import Path

MARKER = "<!-- slopzero-review -->"


ASSET = "https://raw.githubusercontent.com/nitedani/slopzero/fe40e7ac92bbd2ee549f60c7cfc79b89d40a2795/assets"
HEADER = f"""<a href="https://github.com/nitedani/slopzero">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="{ASSET}/wordmark-dark.png">
  <img alt="slopzero" src="{ASSET}/wordmark-light.png" width="172">
</picture>
</a>"""


def plain(value):
    # A filename or diagnostic can itself contain HTML, a mention, or a newline.
    text = " ".join("".join(c if unicodedata.category(c)[0] != "C" else " " for c in value).split())
    return html.escape(text).replace("@", "&#64;")


def entry(repo, head, item):
    path = item["path"]
    line = item["span"]["line"]
    location = plain(path or "repository")
    if (
        path
        and all(piece not in ("", ".", "..") for piece in path.split("/"))
        and isinstance(line, int)
        and line > 0
    ):
        url = f"https://github.com/{repo}/blob/{head}/{urllib.parse.quote(path)}#L{line}"
        location = f'<a href="{url}">{location}:{line}</a>'
    rule = plain(item["rule"])
    message = re.sub(r"`([^`]+)`", r"<code>\1</code>", plain(item["message"]))
    return f"<li>{message}<br><sub>{location} · <code>{rule}</code></sub></li>\n"


def report_packet(event, report, run):
    pr = event["pull_request"]
    repo = event["repository"]["full_name"]
    number, base, head = pr["number"], pr["base"]["sha"], pr["head"]["sha"]
    if pr["draft"] or pr["state"] != "open" or pr["base"]["repo"]["full_name"] != repo:
        raise ValueError("the pull request is not ready")
    if (
        report["head"] != head
        or not re.fullmatch("[0-9a-f]{40}", head)
        or not re.fullmatch("[0-9a-f]{40}", base)
    ):
        raise ValueError("the scan does not match the pull request")
    items = report["findings"]
    if len(items) != report["summary"]["total"]:
        raise ValueError("incomplete report")
    groups = {priority: [] for priority in ("P1", "P2", "P3", "P4")}
    for item in items:
        groups[item["priority"]].append(item)
    count = (
        "No new or worsened findings"
        if not items
        else f"{len(items)} new or worsened finding{'s' if len(items) != 1 else ''}"
    )
    heading = f"{MARKER}\n{HEADER}\n\n### {count}\n\n"
    files = report["files"]
    if files["unparsed"] or files["skipped"]:
        heading += f"**Incomplete scan** · {files['unparsed']} unparsed and {len(files['skipped'])} skipped files.\n\n"
    footer = f"[Full JSON report](https://github.com/{repo}/actions/runs/{int(run)}) · `{head[:9]}`"
    sections = []
    remaining = 64000 - len((heading + footer).encode())
    shown = 0
    for priority, group in groups.items():
        if not group:
            continue
        expanded = " open" if priority == "P1" else ""
        start = f"<details{expanded}><summary><strong>{priority}</strong> · {len(group)}</summary>\n<ul>\n"
        rows = []
        for item in group:
            row = entry(repo, head, item)
            size = len(row.encode())
            if size > remaining:
                break
            rows.append(row)
            remaining -= size
        shown += len(rows)
        if rows:
            sections.append(start + "".join(rows) + "</ul>\n</details>\n\n")
        if len(rows) < len(group):
            break
    if shown < len(items):
        sections.append(f"{len(items) - shown} more in the full report.\n\n")
    body = heading + "".join(sections) + footer
    return {"repository": repo, "number": number, "base": base, "head": head, "body": body}


def prepare():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    report = json.loads(Path("slopzero.json").read_bytes())
    packet = report_packet(event, report, os.environ["GITHUB_RUN_ID"])
    encoded = base64.b64encode(json.dumps(packet, ensure_ascii=False).encode()).decode("ascii")
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("review=" + encoded, file=out)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        print(packet["body"], file=out)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def github(path, method="GET", data=None):
    request = urllib.request.Request(
        "https://api.github.com/repos/" + os.environ["GITHUB_REPOSITORY"] + path,
        method=method,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Content-Type": "application/json"},
        data=json.dumps(data).encode() if data is not None else None,
    )
    with urllib.request.build_opener(NoRedirect).open(request, timeout=30) as result:
        return json.load(result)


def publish(event, packet, api=github):
    # Only GitHub's event supplies a write destination. The read-only job supplies text.
    pr = event["pull_request"]
    number, base, head = pr["number"], pr["base"]["sha"], pr["head"]["sha"]
    repo = os.environ["GITHUB_REPOSITORY"]
    if (packet["repository"], packet["number"], packet["base"], packet["head"]) != (repo, number, base, head):
        raise ValueError("the review belongs to another pull request")
    body = packet["body"]
    if not body.startswith(MARKER + "\n") or len(body.encode()) > 65536:
        raise ValueError("invalid review comment")
    comments = f"/issues/{number}/comments"
    author = "github-actions[bot]"
    page = 1
    while True:
        batch = api(f"{comments}?per_page=100&page={page}")
        existing = next(
            (c for c in batch if c["user"]["login"] == author and c["body"].startswith(MARKER + "\n")), None
        )
        if existing or len(batch) < 100:
            break
        page += 1
    current = api(f"/pulls/{number}")
    if (
        current["draft"]
        or current["state"] != "open"
        or current["base"]["sha"] != base
        or current["head"]["sha"] != head
    ):
        print("Skipping an outdated review.")
    elif existing is None:
        api(comments, "POST", {"body": body})
    elif existing["body"] != body:
        api(f"/issues/comments/{existing['id']}", "PATCH", {"body": body})


if __name__ == "__main__":
    if sys.argv[1:] == ["prepare"]:
        prepare()
    elif sys.argv[1:] == ["publish"]:
        publish(
            json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes()),
            json.loads(base64.b64decode(os.environ["REVIEW"], validate=True)),
        )
    else:
        sys.exit("expected prepare or publish")
