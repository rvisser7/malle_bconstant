import contextlib
import io
import os
import sys
import tempfile
import unittest
from unittest import mock

from scripts import check_against_lmfdb as cal

N = cal.NULL


class FakeTable:
    """Answers {col: value} and {col: {"$in": [...]}} like a psycodict table."""

    def __init__(self, columns, rows):
        self.col_type = dict.fromkeys(columns, "integer")
        self.rows = [dict(zip(columns, row)) for row in rows]

    def search(self, query, projection):
        unknown = set(projection) - set(self.col_type)
        if unknown:
            raise ValueError(f"{unknown} not column of table")
        for row in self.rows:
            if all(row[c] in v["$in"] if isinstance(v, dict) else row[c] == v
                   for c, v in query.items()):
                yield {c: row[c] for c in projection}


TRANSITIVE = FakeTable(
    ["label", "n", "abstract_label", "malle_b", "malle_turkelli_b",
     "malle_wang_b", "malle_b_status"],
    [["6T1", 6, "6.2", 1, 1, 1, 0],
     ["6T2", 6, "6.1", 1, 1, 1, 0],
     ["6T5", 6, "18.3", 1, 2, 2, 1],
     ["6T6", 6, "24.13", 1, 1, 1, 0],
     ["6T7", 6, None, 1, 1, 1, 0]])
GROUPS = FakeTable(
    ["label", "number_divisions", "malle_turkelli_b_prp", "malle_wang_b_prp",
     "malle_b_status_prp"],
    [["6.1", 3, 2, 2, 0],
     ["6.2", 4, 3, 3, 0],
     ["18.3", 6, None, None, None]])


class CheckAgainstLmfdbTests(unittest.TestCase):
    def run_main(self, *rows, groups=GROUPS, args=()):
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "degree6.txt"), "w") as f:
                f.write("\n".join(["|".join(cal.COLUMNS), "types", "", *rows, ""]))
            log = os.path.join(d, "mismatches.log")
            tables = {"gps_transitive": TRANSITIVE, "gps_groups": groups}
            out = io.StringIO()
            with mock.patch.object(cal, "get_table", tables.get), \
                    mock.patch.object(sys, "argv", ["x", "--data-dir", d, "--log", log, *args]), \
                    contextlib.redirect_stdout(out), \
                    self.assertRaises(SystemExit) as stop:
                cal.main()
            mismatches = []
            if os.path.exists(log):
                with open(log) as f:
                    mismatches = f.read().splitlines()[1:]
            return stop.exception.code, out.getvalue(), mismatches

    def test_prp_values_come_from_gps_groups(self):
        code, out, _ = self.run_main("6T1|1|1|1|0|3|3|3|0", "6T2|1|1|1|0|2|2|2|0",
                                     "6T5|1|2|2|1|5|5|5|0", "6T6|1|1|1|0|7|7|7|0",
                                     f"6T7|1|1|1|0|{N}|{N}|{N}|{N}")
        self.assertEqual(code, 0)
        # column, only files, only lmfdb, agree, disagree
        table = {w[0]: w[1:] for w in map(str.split, out.splitlines())
                 if len(w) == 5 and w[0] in cal.BCOLS}
        self.assertEqual(table["malle_b"], ["0", "0", "5", "0"])
        self.assertEqual(table["malle_b_prp"], ["1", "0", "3", "0"])
        self.assertEqual(table["malle_turkelli_b_prp"], ["2", "0", "2", "0"])
        self.assertIn("no prp values to compare with: 2, e.g. 6T6, 6T7", out)

    def test_examples_of_values_only_in_our_files(self):
        rows = ["6T1|1|1|1|0|3|3|3|0", "6T5|1|2|2|1|5|5|5|0", "6T6|1|1|1|0|7|7|7|0"]
        _, out, _ = self.run_main(*rows)
        report = out.split("our files have a value but the LMFDB does not:")[1]
        self.assertRegex(report, r"malle_b_prp +1:  6T6\n")
        self.assertRegex(report, r"malle_wang_b_prp +2:  6T5, 6T6\n")
        self.assertNotRegex(report, r"malle_wang_b ")
        _, out, _ = self.run_main(*rows, args=["--examples", "1"])
        self.assertRegex(out, r"malle_wang_b_prp +2:  6T5  \.\.\. \(\+1 more\)\n")

    def test_prp_mismatches(self):
        code, _, mismatches = self.run_main("6T1|1|1|1|0|4|3|3|0",
                                            "6T2|1|1|1|0|2|2|1|0")
        self.assertEqual(code, 1)
        self.assertEqual(mismatches,
                         ["malle_b_prp|6T1|4|3", "malle_wang_b_prp|6T2|1|2"])

    def test_gps_groups_without_the_malle_columns(self):
        groups = FakeTable(["label", "number_divisions"], [["6.2", 4]])
        code, out, _ = self.run_main("6T1|1|1|1|0|3|3|3|0", groups=groups)
        self.assertEqual(code, 0)
        self.assertIn("malle_turkelli_b_prp, malle_wang_b_prp, malle_b_status_prp\n", out)


if __name__ == "__main__":
    unittest.main()
