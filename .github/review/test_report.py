import os
import re
import unittest
from unittest.mock import patch

import report

SHA = "a" * 40
REPO = "example/shop"
EVENT = {
    "pull_request": {
        "number": 17,
        "draft": False,
        "state": "open",
        "base": {"sha": "b" * 40, "repo": {"full_name": REPO}},
        "head": {"sha": SHA},
    },
    "repository": {"full_name": REPO},
}


def finding(level="P2", message="no consumer observes the rejection"):
    return {
        "priority": level,
        "path": "src/a (copy)/queue#1.ts",
        "span": {"line": 23},
        "rule": "floating-promise",
        "message": message,
    }


def scan(*findings):
    return {
        "summary": {"total": len(findings)},
        "head": SHA,
        "files": {"unparsed": 0, "skipped": []},
        "findings": findings,
    }


class TestComment(unittest.TestCase):
    def test_exact_commit_and_order(self):
        top = dict(finding("P1", "the listener drops the reply"), impact=50, help="register it before sending")
        second = dict(finding("P1", "a callback throws"), impact=20, path="lib/other.ts")
        lower = dict(finding("P2", "another issue"), impact=500)
        packet = report.report_packet(EVENT, scan(lower, second, top), 184)
        self.assertEqual((packet["repository"], packet["number"], packet["head"]), (REPO, 17, SHA))
        body = packet["body"]
        self.assertTrue(body.startswith(report.MARKER + "\n"))
        visible, folded = body.split("<details>", 1)
        self.assertIn(f"https://github.com/{REPO}/blob/{SHA}/src/a%20%28copy%29/queue%231.ts#L23", visible)
        self.assertIn("queue#1.ts:23</a> · P1", visible)
        self.assertIn("The listener drops the reply.", visible)
        self.assertIn("Register it before sending.", visible)
        self.assertNotIn("callback throws", visible)
        self.assertLess(folded.index("callback throws"), folded.index("Another issue"))
        self.assertNotIn("listener drops", folded)
        self.assertIn("2 more findings", folded)
        self.assertIn("actions/runs/184", body)
        self.assertIn('media="(prefers-color-scheme: dark)"', body)
        self.assertIn("wordmark-dark.png", body)
        self.assertIn("wordmark-light.png", body)
        self.assertNotIn("<details open", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))

    def test_single_finding_without_impact_or_trace(self):
        item = dict(finding("P2", "`any` turns type checking off here"), rule="any-type",
                    status="worsened", help="use `unknown` and narrow it", witness=[])
        body = report.report_packet(EVENT, dict(scan(item), schema=1, version="0.0.2"), 2)["body"]
        self.assertIn("<code>any</code> turns type checking off here.", body)
        self.assertIn("Use <code>unknown</code> and narrow it.", body)
        self.assertIn("worsened", body)
        self.assertIn('title="any-type"', body)
        self.assertNotIn("any-type", re.sub("<[^>]+>", "", body))
        self.assertNotIn("finding", body)
        self.assertNotIn("<details", body)
        self.assertEqual(body.count("#L23"), 1)
        self.assertNotIn(SHA[:9], re.sub(r'href="[^"]+"', "", body))

    def test_long_diagnostic_and_redundant_help(self):
        item = dict(finding(message="the promise from `send(..)` is neither awaited nor caught, so if it rejects, "
                            "the error goes unhandled; `await` it"), help="await it")
        body = report.report_packet(EVENT, scan(item), 2)["body"]
        self.assertIn("If the promise from <code>send(..)</code> rejects, the error goes unhandled.", body)
        self.assertEqual(body.lower().count("await"), 1)
        item.update(message="call `handle` before sending", help="call `handle` before sending")
        self.assertEqual(report.report_packet(EVENT, scan(item), 2)["body"].count("before sending"), 1)
        item.update(message="A problem in `" + "包" * 250 + "` changes the result.", help="check the receiver")
        body = report.report_packet(EVENT, scan(item), 2)["body"]
        visible, folded = body.split("<details>", 1)
        self.assertIn("…", visible)
        self.assertIn("Check the receiver.", visible)
        self.assertIn("changes the result", folded)
        self.assertEqual(visible.count("<code>"), visible.count("</code>"))

    def test_trace_and_removed_checks_use_their_own_revisions(self):
        call = {"path": "ui/start.ts", "span": {"line": 8}, "note": "passes an empty object"}
        item = dict(finding(), traceInput="read({})", trace=[call], evidence={"reason": "receiver is undefined"})
        body = report.report_packet(EVENT, dict(scan(item), schema=6), 2)["body"]
        self.assertIn("Evidence", body)
        self.assertIn("Input <code>read({})</code>", body)
        self.assertIn("receiver is undefined", body)
        self.assertIn("passes an empty object", body)
        self.assertIn(f"/blob/{SHA}/ui/start.ts#L8", body)
        item = dict(finding(), witness=[dict(call, note="`assert` at base")])
        merge_base = "d" * 40
        body = report.report_packet(EVENT, dict(scan(item), base=merge_base), 2)["body"]
        self.assertIn(f"/blob/{merge_base}/ui/start.ts#L8", body)
        self.assertNotIn(f"/blob/{SHA}/ui/start.ts#L8", body)

    def test_removed_test_file_links_to_the_scanned_base(self):
        removed = dict(finding(), rule="deleted-test", path="test/removed.ts", span={"line": 1})
        base = "d" * 40
        for result in [scan(removed), scan(finding("P1"), removed)]:
            packet = report.report_packet(EVENT, dict(result, base=base), 2)
            self.assertIn(f"/blob/{base}/test/removed.ts#L1", packet["body"])
            self.assertNotIn(f"/blob/{SHA}/test/removed.ts", packet["body"])
            self.assertEqual(packet["base"], EVENT["pull_request"]["base"]["sha"])

    def test_distinct_short_names_and_repeated_diagnostics(self):
        paths = ["pkg/api/util/index.ts", "pkg/ui/util/index.ts", "test/server/index.ts",
                 "src/δ/Case.ts", "src/δ/case.ts", "src/مرحبا 🌍.ts"]
        items = [dict(finding("P3", "same warning"), path=p) for p in paths]
        body = report.report_packet(EVENT, scan(finding(), *items), 2)["body"]
        self.assertEqual(body.count("Same warning."), 1)
        self.assertEqual(body.count("#L23"), 7)
        for label in [
            "api/util/index.ts", "ui/util/index.ts", "server/index.ts",
            "src/δ/Case.ts", "src/δ/case.ts", "مرحبا 🌍.ts",
        ]:
            self.assertIn(f">{label}:23</a>", body)
        self.assertIn("%20%F0%9F%8C%8D.ts#L23", body)

    def test_no_link_to_invalid_paths_or_lines(self):
        for path, line in [("../a.ts", 1), ("a/./b", 1), ("/a.ts", 1), ("", 1), ("a.ts", True), ("a.ts", 0)]:
            item = dict(finding(), path=path, span={"line": line})
            self.assertNotIn("/blob/", report.report_packet(EVENT, scan(item), 2)["body"])

    def test_hostile_filename_and_message(self):
        item = finding(message="` @someone\n</li><img src=x>\n\u202e")
        item["path"] = "evil]\n`@org/bad.ts"
        body = report.report_packet(EVENT, scan(item), 2)["body"]
        self.assertNotIn("@", body)
        self.assertNotIn("\u202e", body)
        self.assertNotIn("<img src=x>", body)
        self.assertNotIn("\n`@", body)
        self.assertIn("%0A", body)

    def test_references_and_markup_are_inert_in_every_section(self):
        text = "@team #142 GH-124 example/proj#33 deadbeef https://bad.test www.example.com"
        item = dict(finding(message=text), path='src/"@org#123.ts', help='</p>\n\n![x](https://bad.test/a) &amp;',
                    traceInput="</code><svg/onload=bad>", evidence={"reason": text},
                    trace=[dict(finding(), note="</details>\n\n" + report.MARKER + " @org/name")])
        body = report.report_packet(EVENT, scan(item, finding("P4", text)), 2)["body"]
        self.assertEqual(body.count(report.MARKER), 1)
        self.assertEqual(body.count("<img"), 1)
        self.assertNotIn("<svg", body)
        self.assertNotIn("@", body)
        self.assertNotIn("\n\n", body)
        self.assertIn("%22%40org%23123.ts#L23", body)
        self.assertIn("&lt;svg/onload=bad&gt;", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))
        for token in ("#142", "GH-124", "deadbeef", "https://bad.test", "example/proj#33"):
            self.assertIn(f"<code>{token}</code>", body)
        for url in re.findall(r'href="([^"]+)"', body):
            self.assertTrue(url.startswith("https://github.com/"))

    def test_clean_and_incomplete(self):
        body = report.report_packet(EVENT, scan(), 2)["body"]
        self.assertIn("No new or worsened findings", body)
        self.assertNotIn("<details", body)
        self.assertNotIn("Incomplete", body)
        for result in [
            dict(scan(), files={"unparsed": 0, "skipped": ["a.ts"]}),
            dict(scan(), files={"unparsed": 1, "skipped": []}),
            dict(scan(), history={"blobs_skipped": 2}),
            scan(dict(finding(), rule="parse-error")),
            dict(scan(finding()), files={"unparsed": 3, "skipped": ["a.ts"]}),
        ]:
            body = report.report_packet(EVENT, result, 2)["body"]
            self.assertIn("Incomplete scan", body)
            self.assertNotIn("No new", body)
            self.assertIn("actions/runs/2", body)
            self.assertNotIn("0 skipped", body)
            self.assertNotIn("0 unparsed", body)
        self.assertIn("3 unparsed, 1 skipped", body)
        self.assertIn("queue#1.ts:23", body)

    def test_draft_wrong_revision_and_inconsistent_totals(self):
        for event, result in [
            (dict(EVENT, pull_request=dict(EVENT["pull_request"], draft=True)), scan()),
            (EVENT, dict(scan(), head="c" * 40)),
            (EVENT, dict(scan(), summary={"total": 9})),
        ]:
            with self.assertRaises(ValueError):
                report.report_packet(event, result, 2)

    def test_large_reports_keep_counts_and_link(self):
        repeated = [dict(finding("P2", "⚠" * 100), span={"line": i + 1}) for i in range(9998)]
        packet = report.report_packet(EVENT, scan(*repeated, finding("P3", "medium"), finding("P4", "low")), 2)
        body = packet["body"]
        self.assertLess(len(body.encode()), 65536)
        shown = int(re.search(r"(\d+) of 10,000 shown", body)[1])
        self.assertEqual(shown, body.count("#L"))
        self.assertIn("Medium.", body)
        self.assertIn("Low.", body)
        self.assertIn("actions/runs/2", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))

    def test_hostile_expansion_stays_within_the_byte_budget(self):
        huge = "😀" * 20000
        step = dict(finding(), note="<&'@" * 1000)
        first = dict(finding("P1", huge), path=huge, help=huge, traceInput=huge,
                     trace=[step] * 1000, evidence={"reason": huge})
        items = [dict(finding(message=str(i) + " <&@ " * 90), path="😀" * 1024) for i in range(25)]
        body = report.report_packet(EVENT, scan(first, *items), 2)["body"]
        self.assertLess(len(body.encode()), 65536)
        self.assertIn("of 26 shown", body)
        self.assertIn("actions/runs/2", body)
        self.assertIn("…", body)
        for tag in ("p", "li", "ul", "details", "summary", "code", "strong"):
            self.assertEqual(body.count(f"<{tag}>"), body.count(f"</{tag}>"))

    def publish(self, batches, current=None, packet=None):
        calls = []

        def request(path, method="GET", data=None):
            if method == "GET":
                if path == "/pulls/17":
                    return current or EVENT["pull_request"]
                self.assertEqual(path, f"/issues/17/comments?per_page=100&page={len(pages) + 1}")
                pages.append(path)
                return batches[len(pages) - 1]
            calls.append((path, method, data["body"]))

        pages = []
        with patch.dict(os.environ, GITHUB_REPOSITORY=REPO):
            report.publish(EVENT, packet or report.report_packet(EVENT, scan(), 5), request)
        return calls

    def test_create_update_and_same_run_redelivery(self):
        message = report.report_packet(EVENT, scan(), 5)["body"]
        impostor = {"id": 8, "body": message, "user": {"login": "contributor"}}
        self.assertEqual(self.publish([[impostor]]), [("/issues/17/comments", "POST", message)])
        own = dict(
            impostor,
            user={"login": "github-actions[bot]"},
            body=report.report_packet(EVENT, scan(finding()), 3)["body"],
        )
        self.assertEqual(self.publish([[impostor] * 100, [own]]), [("/issues/comments/8", "PATCH", message)])
        self.assertEqual(self.publish([[dict(own, body=message)]]), [])

    def test_null_comments_and_deleted_accounts_do_not_hide_a_later_page(self):
        bot = {"login": "github-actions[bot]"}
        body = report.report_packet(EVENT, scan(), 5)["body"]
        deleted = [None, {}, {"user": None, "body": body}, {"user": bot, "body": None}, {"user": bot, "body": ""}]
        valid = {"id": 13, "user": bot, "body": report.MARKER + "\nold"}
        self.assertEqual(self.publish([deleted * 20, [valid]]), [("/issues/comments/13", "PATCH", body)])
        self.assertEqual(self.publish([deleted]), [("/issues/17/comments", "POST", body)])

    def test_never_write_to_a_draft_closed_or_updated_pr(self):
        for change in [
            {"draft": True},
            {"state": "closed"},
            {"base": {"sha": "c" * 40}},
            {"head": {"sha": "d" * 40}},
        ]:
            self.assertEqual(self.publish([[]], dict(EVENT["pull_request"], **change)), [])

    def test_no_write_to_another_repository_or_pull_request(self):
        packet = report.report_packet(EVENT, scan(), 5)
        for change in [
            {"number": 43}, {"repository": "else/where"}, {"body": "unmarked"}, {"body": None},
            {"base": "e" * 40}, {"head": "d" * 40}, {"body": report.MARKER + "\n" + "⚠" * 22000},
        ]:
            with self.assertRaises(ValueError):
                self.publish([[]], packet=dict(packet, **change))
