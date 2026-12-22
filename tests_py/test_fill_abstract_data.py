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


def fake_identify_groups(n, indices, magma):
    return {i: SMALL_GROUPS[n, i] for i in indices}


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

    def write(self, name, header, types, *rows):
        with open(os.path.join(self.dir, name), "w") as f:
            f.write("\n".join([header, types, "", *rows]) + "\n")

    def fill(self, *rows, args=()):
        """Run the script on these data.txt rows; return (exit code, new rows)."""
        self.write("abstract/data.txt", "|".join(fad.ABSTRACT_COLUMNS), "types", *rows)
        with mock.patch("sys.argv", ["fill", "--data-dir", self.dir,
                                     "--degrees", "3,4,6", *args]), \
                mock.patch.object(fad, "identify_groups", fake_identify_groups), \
                contextlib.redirect_stdout(io.StringIO()):
            code = fad.main()
        with open(os.path.join(self.dir, "abstract", "data.txt")) as f:
            return code, f.read().splitlines()[3:]

    def test_fill(self):
        blank = [f"4.1|{N}|{N}|{N}|{N}", f"4.2|{N}|{N}|{N}|{N}", f"6.1|{N}|{N}|{N}|{N}"]
        self.assertEqual(self.fill(*blank, args=["--dry-run"]), (0, blank))
        filled = ["4.1|2|3|3|1", blank[1], "6.1|2|2|2|0"]
        self.assertEqual(self.fill(*blank), (0, filled))
        self.assertEqual(self.fill(*filled), (0, filled))

    def test_conflicting_row_is_left_alone(self):
        self.assertEqual(self.fill("4.1|2|4|4|1", f"6.1|{N}|{N}|{N}|{N}"),
                         (1, ["4.1|2|4|4|1", "6.1|2|2|2|0"]))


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
