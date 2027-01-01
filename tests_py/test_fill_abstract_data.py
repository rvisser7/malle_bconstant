import contextlib
import io
import os
import tempfile
import unittest
from unittest import mock

import run_parallel as rp
from scripts import fill_abstract_data as fad

N = rp.NULL

# What Magma's IdentifyGroup gives for the groups in FillTests
SMALL_GROUPS = {(3, 2): "6.1", (4, 1): "4.1", (6, 2): "6.1"}


# What the LMFDB's gps_transitive.abstract_label gives: also for 9T1, whose
# abstract group is in no row of data.txt, and with a different label for 6T2
LMFDB = {(3, 2): "6.1", (4, 1): "4.1", (6, 2): "6.2", (9, 1): "9.1"}


def fake_identify_groups(n, indices, magma):
    return {i: SMALL_GROUPS[n, i] for i in indices if (n, i) in SMALL_GROUPS}


def fake_lmfdb(n):
    return {i: label for (m, i), label in LMFDB.items() if m == n}


class CombineTests(unittest.TestCase):
    def test_fills_unknown_row(self):
        self.assertEqual(fad.combine([[N] * 4, ["5", "7", "7", "1"]]),
                         ["5", "7", "7", "1"])
        self.assertEqual(fad.combine([[N] * 4, ["5", "7", N, "4"]]),
                         ["5", "7", N, "4"])

    def test_known_values_replace_unknown_ones(self):
        self.assertEqual(fad.combine([["5", "7", N, "4"], ["5", "7", "6", "3"]]),
                         ["5", "7", "6", "3"])
        # status 3 can be known without b_W, and is kept over status 4
        self.assertEqual(fad.combine([["5", "9", N, "3"], ["5", "9", N, "4"]]),
                         ["5", "9", N, "3"])
        # an older unresolved row can have \N instead of status 4
        self.assertEqual(fad.combine([["5", "7", N, N]]), ["5", "7", N, "4"])

    def test_disagreement(self):
        self.assertIsNone(fad.combine([["5", "7", N, "4"], ["6", "7", N, "4"]]))
        self.assertIsNone(fad.combine([["5", "7", "5", "2"], ["5", "7", "7", "1"]]))
        self.assertIsNone(fad.combine([["5", "9", N, "3"], ["5", "9", "9", "1"]]))


class FillTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name
        os.mkdir(os.path.join(self.dir, "abstract"))
        self.write("degree3.txt", "|".join(rp.COLUMNS), "types",
                   f"3T2|1|1|1|0|{N}|{N}|{N}|{N}")
        self.write("degree4.txt", "|".join(rp.COLUMNS), "types",
                   "4T1|1|1|1|0|2|3|3|1")
        self.write("degree6.txt", "|".join(rp.COLUMNS), "types",
                   "6T2|1|1|1|0|2|2|2|0")
        self.write("degree9.txt", "|".join(rp.COLUMNS), "types",
                   "9T1|1|1|1|0|2|2|2|0")

    def write(self, name, header, types, *rows):
        with open(os.path.join(self.dir, name), "w") as f:
            f.write("\n".join([header, types, "", *rows]) + "\n")

    def fill(self, *rows, args=()):
        """Run the script on these data.txt rows; return (exit code, new rows)."""
        self.write("abstract/data.txt", "|".join(fad.ABSTRACT_COLUMNS), "types", *rows)
        with mock.patch("sys.argv", ["fill", "--data-dir", self.dir,
                                     "--degrees", "3,4,6,9", *args]), \
                mock.patch.object(fad, "identify_groups", fake_identify_groups), \
                mock.patch.object(fad, "lmfdb_abstract_labels", fake_lmfdb), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            code = fad.main()
        self.output = out.getvalue()
        with open(os.path.join(self.dir, "abstract", "data.txt")) as f:
            return code, f.read().splitlines()[3:]

    blank = [f"4.1|{N}|{N}|{N}|{N}", f"4.2|{N}|{N}|{N}|{N}",
             f"6.1|{N}|{N}|{N}|{N}", f"6.2|{N}|{N}|{N}|{N}"]

    def test_fill_with_magma(self):
        blank = self.blank
        self.assertEqual(self.fill(*blank, args=["--labels", "magma", "--dry-run"]),
                         (0, blank))
        filled = ["4.1|2|3|3|1", blank[1], "6.1|2|2|2|0", blank[3]]
        self.assertEqual(self.fill(*blank, args=["--labels", "magma"]), (0, filled))
        self.assertEqual(self.fill(*filled, args=["--labels", "magma"]), (0, filled))

    def test_fill_with_lmfdb(self):
        blank = self.blank
        filled = ["4.1|2|3|3|1", blank[1], blank[2], "6.2|2|2|2|0"]
        self.assertEqual(self.fill(*blank), (0, filled))
        self.assertIn("1 abstract groups have no row", self.output)
        self.assertIn("9.1", self.output)

    def test_both_reports_label_conflicts(self):
        blank = self.blank
        filled = ["4.1|2|3|3|1", blank[1], blank[2], blank[3]]
        self.assertEqual(self.fill(*blank, args=["--labels", "both"]), (1, filled))
        self.assertIn("[LABEL CONFLICT] 6T2: LMFDB says 6.2, Magma says 6.1", self.output)

    def test_conflict_between_transitive_groups_without_row(self):
        # 6T2 and 9T1 disagree, and their abstract group 9.1 has no row
        self.write("degree6.txt", "|".join(rp.COLUMNS), "types",
                   "6T2|1|1|1|0|2|3|3|1")
        with mock.patch.dict(LMFDB, {(6, 2): "9.1"}):
            code, _ = self.fill(*self.blank)
        self.assertEqual(code, 1)
        self.assertIn("[CONFLICT] 9.1: 6T2 has 2/3/3/1, 9T1 has 2/2/2/0", self.output)

    def test_conflicting_row_is_left_alone(self):
        self.assertEqual(self.fill("4.1|2|4|4|1", f"6.1|{N}|{N}|{N}|{N}",
                                   args=["--labels", "magma"]),
                         (1, ["4.1|2|4|4|1", "6.1|2|2|2|0"]))


class FillTransitiveTests(unittest.TestCase):
    """--fill transitive: the degree files from data.txt and each other."""

    setUp, write, fill = FillTests.setUp, FillTests.write, FillTests.fill

    def degree_rows(self, n):
        with open(os.path.join(self.dir, f"degree{n}.txt")) as f:
            return f.read().splitlines()[3:]

    def test_fill_from_abstract_file(self):
        # 3T2 is 6.1 for Magma; data.txt has 6.1, e.g. from run_parallel --abstract
        rows = ["4.1|2|3|3|1", f"6.1|2|5|{N}|4"]
        # 6T2 (also 6.1 for Magma) has 2|2|2|0, which disagrees with data.txt,
        # so 6.1 is reported and neither 3T2 nor 6T2 changes.
        for dry in (["--dry-run"], []):
            self.assertEqual(self.fill(*rows, args=["--labels", "magma", "--fill",
                                                    "transitive", *dry]), (1, rows))
            self.assertIn("[CONFLICT] 6.1", self.output)
            self.assertEqual(self.degree_rows(3), [f"3T2|1|1|1|0|{N}|{N}|{N}|{N}"])
            self.assertEqual(self.degree_rows(6), ["6T2|1|1|1|0|2|2|2|0"])
        # Without the conflicting 6T2, 3T2 gets the values of data.txt.
        self.write("degree6.txt", "|".join(rp.COLUMNS), "types",
                   f"6T2|1|1|1|0|{N}|{N}|{N}|{N}")
        self.assertEqual(self.fill(*rows, args=["--labels", "magma", "--fill",
                                                "transitive", "--dry-run"]), (0, rows))
        self.assertEqual(self.degree_rows(3), [f"3T2|1|1|1|0|{N}|{N}|{N}|{N}"])
        self.assertEqual(self.fill(*rows, args=["--labels", "magma", "--fill",
                                                "transitive"]), (0, rows))
        self.assertEqual(self.degree_rows(3), [f"3T2|1|1|1|0|2|5|{N}|4"])
        self.assertEqual(self.degree_rows(6), [f"6T2|1|1|1|0|2|5|{N}|4"])

    def test_fill_from_data_and_other_degrees(self):
        # With the LMFDB labels 3T2 is 6.1, which only data.txt knows; 6T2 is
        # 6.2, whose row in data.txt is blank. data.txt is not written.
        rows = ["6.1|2|5|5|1", f"6.2|{N}|{N}|{N}|{N}"]
        self.assertEqual(self.fill(*rows, args=["--fill", "transitive"]), (0, rows))
        self.assertEqual(self.degree_rows(3), ["3T2|1|1|1|0|2|5|5|1"])
        self.assertEqual(self.degree_rows(6), ["6T2|1|1|1|0|2|2|2|0"])
        self.assertIn("degree files: 1 rows filled or updated", self.output)

    def test_fill_both(self):
        rows = ["6.1|2|5|5|1", f"6.2|{N}|{N}|{N}|{N}"]
        self.assertEqual(self.fill(*rows, args=["--fill", "both"]),
                         (0, ["6.1|2|5|5|1", "6.2|2|2|2|0"]))
        self.assertEqual(self.degree_rows(3), ["3T2|1|1|1|0|2|5|5|1"])

    def test_unknown_b_W_is_filled(self):
        self.write("degree4.txt", "|".join(rp.COLUMNS), "types",
                   f"4T1|1|1|1|0|2|3|{N}|4")
        self.assertEqual(self.fill("4.1|2|3|3|1", args=["--fill", "transitive"]),
                         (0, ["4.1|2|3|3|1"]))
        self.assertEqual(self.degree_rows(4), ["4T1|1|1|1|0|2|3|3|1"])


class IdentifyGroupsTests(unittest.TestCase):
    def identify(self, output):
        proc = mock.Mock(stdout=output)
        with mock.patch.object(fad.subprocess, "run", return_value=proc):
            return fad.identify_groups(6, [1, 2])

    def test_reads_magma_output(self):
        self.assertEqual(self.identify("1|6.2\n2|6.1\ndone\n"), {1: "6.2", 2: "6.1"})

    def test_magma_error_is_not_missed(self):
        with self.assertRaises(SystemExit):
            self.identify("1|6.2\nRuntime error: something\n")


if __name__ == "__main__":
    unittest.main()
