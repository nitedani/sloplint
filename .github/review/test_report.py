import os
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
        packet = report.report_packet(EVENT, scan(finding(), finding("P1")), 184)
        self.assertEqual((packet["repository"], packet["number"], packet["head"]), (REPO, 17, SHA))
        body = packet["body"]
        self.assertIn(f"https://github.com/{REPO}/blob/{SHA}/src/a%20%28copy%29/queue%231.ts#L23", body)
        self.assertLess(body.index(">P1<"), body.index(">P2<"))
        self.assertIn("actions/runs/184", body)
        self.assertIn("wordmark-dark.png", body)
        self.assertIn("wordmark-light.png", body)
        self.assertIn("<details open>", body)
        self.assertEqual(body.count("<details"), body.count("</details>"))

    def test_hostile_filename_and_message(self):
        item = finding(message="` @someone\n</li><img src=x>\n\u202e")
        item["path"] = "evil]\n`@org/bad.ts"
        body = report.report_packet(EVENT, scan(item), 2)["body"]
        self.assertNotIn("@", body)
        self.assertNotIn("\u202e", body)
        self.assertNotIn("<img src=x>", body)
        self.assertNotIn("\n`@", body)
        self.assertIn("%0A", body)

    def test_clean_and_incomplete(self):
        clean = scan()
        self.assertIn("No new", report.report_packet(EVENT, clean, 2)["body"])
        clean["files"]["unparsed"] = 1
        self.assertIn("Incomplete scan", report.report_packet(EVENT, clean, 2)["body"])

    def test_draft_wrong_revision_and_inconsistent_totals(self):
        for event, result in [
            (dict(EVENT, pull_request=dict(EVENT["pull_request"], draft=True)), scan()),
            (EVENT, dict(scan(), head="c" * 40)),
            (EVENT, dict(scan(), summary={"total": 9})),
        ]:
            with self.assertRaises(ValueError):
                report.report_packet(event, result, 2)

    def test_large_reports_keep_counts_and_link(self):
        packet = report.report_packet(EVENT, scan(*[finding(message="⚠" * 100)] * 10000), 2)
        self.assertLess(len(packet["body"].encode()), 65536)
        self.assertIn("10000 new", packet["body"])
        self.assertIn("more in the full report", packet["body"])
        self.assertIn("actions/runs/2", packet["body"])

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
        for change in [{"number": 43}, {"repository": "else/where"}, {"body": "unmarked"}]:
            with self.assertRaises(ValueError):
                self.publish([[]], packet=dict(packet, **change))
