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
from itertools import chain, zip_longest
from pathlib import Path

MARKER = "<!-- slopzero-review -->"
ASSET = "https://raw.githubusercontent.com/nitedani/slopzero/fe40e7ac92bbd2ee549f60c7cfc79b89d40a2795/assets"
HEADER = f"""<p><a href="https://github.com/nitedani/slopzero">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="{ASSET}/wordmark-dark.png">
  <img alt="slopzero" src="{ASSET}/wordmark-light.png" width="120">
</picture>
</a></p>"""


# Keep each untrusted string in an HTML block. GitHub still turns references
# in text nodes into links, even after escaping, but leaves code alone.
REFERENCE = re.compile(r"@|#\d|://|www\.|\b(?:[a-f0-9]{7,40}|gh-\d+)\b|:[\w+-]+:", re.I)


def clean(value):
    return " ".join("".join(c if unicodedata.category(c)[0] != "C" else " " for c in value).split())


def escape(text):
    # Backslashes otherwise double in the JSON carried in the REVIEW env var.
    return html.escape(text).replace("@", "&#64;").replace("\\", "&#92;")


def code(value):
    return f"<code>{escape(value)}</code>"


def prose(text):
    def word(m):
        token = m[0]
        return code(token) if REFERENCE.search(token) else escape(token)

    return "".join(
        code(part) if i % 2 else re.sub(r"\S+", word, part)
        for i, part in enumerate(re.split(r"`([^`]+)`", text))
    )


def labels(paths):
    # Only the neighbors in suffix order can share the longest suffix.
    ordered = sorted((tuple(reversed(path.casefold().split("/"))), path) for path in set(paths))
    result = {}
    for i, (parts, path) in enumerate(ordered):
        depth = 1
        for other, name in ordered[max(0, i - 1):i + 2]:
            if name != path:
                depth = max(depth, 1 + len(os.path.commonprefix([parts, other])))
        result[path] = clean("/".join(path.split("/")[-depth:])) or "repository"
    return result


class Sources:
    def __init__(self, repo, report, first):
        root = f"https://github.com/{repo}/blob"
        self.head = f'{root}/{report["head"]}'
        base = report.get("base") or ""
        self.base = f"{root}/{base}" if re.fullmatch("[0-9a-f]{40}", base) else None
        steps = first.get("trace") or first.get("witness") or ()
        self.names = labels([f["path"] for f in report["findings"]] + [s["path"] for s in steps])

    def link(self, item, at_base=False):
        # A deleted test can belong to a file that is gone from the head.
        removed = item.get("rule") == "deleted-test"
        blob = self.base if removed or at_base else self.head
        path = item["path"]
        line = item["span"]["line"]
        label = self.names[path]
        if len(label) > 60:
            label = label[:18] + "…" + label[-39:]
        if type(line) is not int or not 0 < line <= 2**32 - 1:
            return code(label)
        label = f"{label}:{line}"
        if not blob or any(piece in ("", ".", "..") for piece in path.split("/")):
            return code(label)
        try:
            encoded = path.encode()
        except UnicodeError:
            return code(label)
        if len(encoded) > 4096:
            return code(label)
        url = f"{blob}/{urllib.parse.quote(encoded)}#L{line}"
        rule = item.get("rule", "")
        title = f' title="{rule}"' if re.fullmatch("[a-z0-9-]{1,80}", rule) else ""
        link = f'<a href="{url}"{title}>{escape(label)}</a>'
        return link + " (base)" if removed else link


def sentence(text):
    if re.match(r"[a-z]+( |$)", text):
        text = text[0].upper() + text[1:]
    return text if not text or text.endswith((".", "!", "?", "…")) else text + "."


def diagnosis(item):
    message = clean(item["message"]) or clean(item["rule"])
    help_text = clean(item.get("help") or "")
    # Some CLI diagnostics already include the entire remediation.
    promise, unhandled, _ = message.partition(" is neither awaited nor caught, so if it rejects,")
    if item["rule"] == "floating-promise" and unhandled:
        message = f"If {promise} rejects, the error goes unhandled."
    elif item["rule"] == "misused-promise" and message == (
        "Promise returned in function argument where a void return was expected."
    ):
        message = "The callback type allows a promise where `void` is expected."
    elif "; " in message or help_text.rstrip(".").casefold() in message.casefold():
        help_text = ""
    return sentence(message), sentence(help_text)


def excerpt(text, width):
    if len(text) <= width:
        return text
    end = text.rfind(" ", width // 2, width)
    short = text[:end if end > 0 else width].rstrip(".,:;")
    if short.count("`") % 2:
        short += "`"
    return short + "…"


def evidence(item, details, sources):
    notes = []
    if details:
        notes.append(prose(excerpt(details, 1000)))
    trace_input = item.get("traceInput")
    if trace_input is not None and f"(breaks on `{trace_input}`)" not in item["message"]:
        notes.append("Input " + code(excerpt(clean(trace_input), 300)))
    reason = (item.get("evidence") or {}).get("reason")
    if reason:
        notes.append(prose(excerpt(clean(reason), 300)))
    # Diff witnesses for removed checks refer to the merge base. Trace steps
    # refer to the scanned head, even when they cross into another file.
    used = 0
    for step in item.get("trace") or item.get("witness") or ():
        note = prose(excerpt(clean(step["note"]), 300))
        at_base = not item.get("trace") and "at base" in step["note"]
        if at_base or (step["path"], step["span"]["line"]) != (item["path"], item["span"]["line"]):
            note = sources.link(step, at_base=at_base) + " · " + note
        used += len(note.encode()) + len("<br>")
        if used > 12000:
            notes.append("More evidence in the full report.")
            break
        notes.append(note)
    if not notes:
        return ""
    return "<details><summary>Evidence</summary><p>" + "<br>".join(notes) + "</p></details>\n"


def lead(item, sources):
    message, action = diagnosis(item)
    title = excerpt(message, 140)
    where = f'{sources.link(item)} · {item["priority"]}'
    if item.get("status") == "worsened":
        where += " · worsened"
    result = f"<p><strong>{prose(title)}</strong><br>{where}</p>\n"
    details = message if title != message else ""
    if action and len(action) <= 140:
        result += f"<p>{prose(action)}</p>\n"
    elif action:
        details = (details + " " + action).strip()
    return result + evidence(item, details, sources)


ROW = "<li>{message}<br>{places}</li>\n"
FOLDED_ROW = "<li><details><summary>{message} ({count:,})</summary>{places}</details></li>\n"


def grouped_rows(groups, sources, room):
    # Take P1s first. Interleave the other tiers while allocating space so
    # one large group doesn't crowd out every example of a lower priority.
    lower = zip_longest(groups["P2"], groups["P3"], groups["P4"])
    rows = {p: {} for p in groups}
    for item in chain(groups["P1"], chain.from_iterable(lower)):
        if item is None:
            continue
        group = rows[item["priority"]]
        message, _ = diagnosis(item)
        key = item["rule"], message
        links = group.get(key, [])
        link = sources.link(item)
        # Charge a diagnostic once and fold long lists of occurrences.
        if not links:
            room -= len(prose(excerpt(message, 180)).encode()) + len(ROW)
        elif len(links) == 3:
            room -= len(FOLDED_ROW) - len(ROW)
        room -= len(link.encode()) + 2
        if room < 0:
            break
        group.setdefault(key, []).append(link)
    return rows


def more_findings(groups, sources, room):
    rows = grouped_rows(groups, sources, room)
    counts = {p: sum(map(len, group.values())) for p, group in rows.items()}
    total = sum(map(len, groups.values()))
    shown = sum(counts.values())
    if not shown:
        return "", 0
    label = "Other findings" if shown < total else f"{shown:,} more finding{'s' if shown != 1 else ''}"
    if 0 < counts["P1"] < shown:
        label += f' · {counts["P1"]:,} P1'
    sections = []
    for priority, group in rows.items():
        if not group:
            continue
        lines = []
        for (_, message), links in group.items():
            template = FOLDED_ROW if len(links) > 3 else ROW
            lines.append(template.format(message=prose(excerpt(message, 180)), places=", ".join(links), count=len(links)))
        listing = "<ul>\n" + "".join(lines) + "</ul>"
        count, available = counts[priority], len(groups[priority])
        title = f"{priority} · {count:,}" if count == available else f"{priority} · {count:,} of {available:,}"
        if count > 3 and total != available:
            sections.append(f"<details><summary>{title}</summary>{listing}</details>")
        elif priority == "P1" and count < shown:
            sections.append(listing)
        else:
            sections.append(f"<strong>{priority}</strong>{listing}")
    return f"<details><summary>{label}</summary>\n" + "\n".join(sections) + "\n</details>\n", shown


def scan_gaps(report):
    files = report["files"]
    gaps = []
    if files["unparsed"]:
        gaps.append(f'{int(files["unparsed"])} unparsed')
    elif any(item["rule"] == "parse-error" for item in report["findings"]):
        gaps.append("parse error")
    if files["skipped"]:
        gaps.append(f'{len(files["skipped"])} skipped')
    skipped = report.get("history", {}).get("blobs_skipped", 0)
    if skipped:
        gaps.append(f"{int(skipped)} skipped in history")
    return ", ".join(gaps)


def comment(report, repo, run):
    items = report["findings"]
    if len(items) != report["summary"]["total"]:
        raise ValueError("incomplete report")
    body = f"{MARKER}\n{HEADER}\n"
    url = f"https://github.com/{repo}/actions/runs/{int(run)}"
    gaps = scan_gaps(report)
    if gaps:
        body += f"<p><strong>Incomplete scan</strong> · {gaps}</p>\n"
    if not items:
        label = "Full report" if gaps else "No new or worsened findings"
        return body + f'<p><a href="{url}">{label}</a></p>'

    groups = {priority: [] for priority in ("P1", "P2", "P3", "P4")}
    for item in items:
        groups[item["priority"]].append(item)
    for group in groups.values():
        group.sort(key=lambda i: i.get("impact", 0), reverse=True)
    first = next(group for group in groups.values() if group).pop(0)
    sources = Sources(repo, report, first)
    body += lead(first, sources)
    # Reserve space for the summaries, closing tags and report link.
    extra, shown = more_findings(groups, sources, 64000 - len(body.encode()))
    shown += 1
    count = f"{shown:,} of {len(items):,} shown · " if shown < len(items) else ""
    return body + extra + f'<p><sub>{count}<a href="{url}">Full report</a></sub></p>'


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
    body = comment(report, repo, run)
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
    if not isinstance(body, str) or not body.startswith(MARKER + "\n") or len(body.encode()) > 65536:
        raise ValueError("invalid review comment")
    comments = f"/issues/{number}/comments"

    def own_review(comment):
        user = comment.get("user") or {}
        body = comment.get("body") or ""
        return user.get("login") == "github-actions[bot]" and body.startswith(MARKER + "\n")

    page = 1
    while True:
        batch = api(f"{comments}?per_page=100&page={page}")
        existing = next((c for c in batch if c and own_review(c)), None)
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
