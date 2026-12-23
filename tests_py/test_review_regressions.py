"""Regression tests for the failure modes found in the December 2026 review.

  * a result line cut off mid-write must not be read as a result;
  * a --verify run in which a group fails must not exit 0;
  * --verify must not hand witnesses to Magma (so they cannot mask a
    contradiction with the local upper bound);
  * a witness reaching b_T contradicts a stored status 3;
  * concurrent writers to one degree file must not lose each other's cells.

The Magma side is replaced by a tiny fake executable, so these run anywhere.
"""

import os
import stat
import subprocess
import sys
import tempfile
import textwrap
import unittest

import run_parallel as rp
from scripts.witnesses import classify

FAKE_MAGMA = textwrap.dedent(r'''
    #!{python}
    # Fake magma: reads n:=, idxfile:=, outfile:=, knownlowerfile:= and writes
    # the lines given by the FAKE_LINES environment variable ("\n"-separated,
    # with {{i}} replaced by each requested index).  Records its argv.
    import os, sys
    args = dict(a.split(":=", 1) for a in sys.argv[1:] if ":=" in a)
    with open(os.environ["FAKE_ARGV_LOG"], "a") as fh:
        fh.write(" ".join(sys.argv[1:]) + "\n")
    idx = open(args["idxfile"]).read().split()
    with open(args["outfile"], "w") as out:
        out.write("index|b_M|b_T|BW_lower_split|BW_upper_local|seconds\n")
        for i in idx:
            out.write(os.environ["FAKE_LINES"].replace("{{i}}", i))
''')


def write_degree_file(path, rows):
    header = "|".join(rp.COLUMNS)
    types = "text|" + "|".join(["smallint"] * 4 + ["integer"] * 3 + ["smallint"])
    rp.write_data(path, header, types, rows)


class TruncatedOutputTests(unittest.TestCase):
    def _parse(self, text):
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "out.txt")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
            return rp.parse_outfile(path)

    def test_unterminated_last_line_is_ignored(self):
        # The review's example: the final record 5|1|12|1|12|0 cut off after
        # the first digit of the upper bound.
        results, errors, _, provisional = self._parse(
            "index|b_M|b_T|BW_lower_split|BW_upper_local|seconds\n"
            "5|1|12|1|12|0|phase1\n"
            "5|1|12|1|1")
        self.assertEqual(results[5], (1, 12, 1, 12))
        self.assertIn(5, provisional)          # still only the Phase 1 line
        self.assertEqual(errors, {})

    def test_inconsistent_bracket_is_an_error(self):
        results, errors, _, _ = self._parse("7|3|5|4|2|0\n")
        self.assertNotIn(7, results)
        self.assertIn("malformed", errors[7])

    def test_complete_lines_still_parse(self):
        results, errors, seconds, provisional = self._parse(
            "5|1|12|1|12|0|phase1\n5|1|12|12|12|3\n")
        self.assertEqual(results[5], (1, 12, 12, 12))
        self.assertEqual(provisional, set())
        self.assertEqual(seconds[5], 3.0)
        self.assertEqual(errors, {})


class DriverExitStatusTests(unittest.TestCase):
    """Run run_parallel.py end to end against the fake Magma."""

    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        td = self.td.name
        self.data = os.path.join(td, "data")
        self.magma_dir = os.path.join(td, "magma")
        self.wit = os.path.join(td, "witnesses")
        for d in (self.data, self.magma_dir, self.wit):
            os.makedirs(d)
        for entry in ("compute_disc.m", "compute_prp.m"):
            open(os.path.join(self.magma_dir, entry), "w").close()
        self.fake = os.path.join(td, "fake_magma")
        with open(self.fake, "w") as fh:
            fh.write(FAKE_MAGMA.lstrip().replace("{python}", sys.executable))
        os.chmod(self.fake, os.stat(self.fake).st_mode | stat.S_IEXEC)
        self.argv_log = os.path.join(td, "argv.log")
        # 6T5 disc: b_M = 1, b_T = 2, b_W = 2 (status 1).
        write_degree_file(os.path.join(self.data, "degree6.txt"), [
            ["6T5", "1", "2", "2", "1"] + [rp.NULL] * 4,
        ])

    def tearDown(self):
        self.td.cleanup()

    def run_driver(self, lines, *extra):
        env = dict(os.environ, FAKE_LINES=lines, FAKE_ARGV_LOG=self.argv_log)
        cmd = [sys.executable, os.path.join(rp.REPO_ROOT, "run_parallel.py"),
               "--data-dir", self.data, "--magma-dir", self.magma_dir,
               "--magma", self.fake, "--witness-dir", self.wit,
               "--workers", "1", "--degrees", "6", "--quiet",
               "--error-log", os.path.join(self.td.name, "err.log"),
               "--mismatch-log", os.path.join(self.td.name, "mm.log"),
               *extra]
        return subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=120)

    def test_verify_with_phase2_error_is_incomplete(self):
        # Phase 1 line, then a deliberate Phase 2 failure: the review's 6T5
        # simulation.  This used to print "No disagreements" and exit 0.
        proc = self.run_driver("{{i}}|1|2|1|2|0|phase1\n{{i}}|ERROR|boom\n",
                               "--verify")
        self.assertEqual(proc.returncode, 2, proc.stdout)
        self.assertIn("INCOMPLETE", proc.stdout)

    def test_verify_clean_run_passes(self):
        proc = self.run_driver("{{i}}|1|2|1|2|0|phase1\n{{i}}|1|2|2|2|0\n",
                               "--verify")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertIn("No disagreements", proc.stdout)

    def test_verify_empty_selection_is_incomplete(self):
        proc = self.run_driver("", "--verify", "--only-status", "3")
        self.assertEqual(proc.returncode, 2, proc.stdout)

    def test_verify_does_not_feed_witnesses_to_magma(self):
        with open(os.path.join(self.wit, "witnesses.txt"), "w") as fh:
            fh.write("label|ordering|coefficients|source|notes\n")
            fh.write("6T5|disc|[1,0,1]|fixture|\n")
        with open(os.path.join(self.wit, "verified_disc.txt"), "w") as fh:
            fh.write("label|b_witness|identification_exact|b_M|b_T|survivors|source|poly\n")
            fh.write("6T5|2|1|1|2|1|fixture|[1,0,1]\n")
        # Magma's independent bracket says U = 1 < witness 2: a contradiction
        # that only shows up when Magma did not get the witness as a floor.
        proc = self.run_driver("{{i}}|1|2|1|1|0\n", "--verify")
        self.assertEqual(proc.returncode, 1, proc.stdout)
        self.assertIn("WITNESS CONFLICT", proc.stdout)
        with open(self.argv_log) as fh:
            self.assertNotIn("knownlowerfile", fh.read())

        os.remove(self.argv_log)
        proc = self.run_driver("{{i}}|1|2|2|2|0\n", "--verify",
                               "--verify-trust-witnesses")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        with open(self.argv_log) as fh:
            self.assertIn("knownlowerfile", fh.read())

    def test_fill_run_writes_results_then_reports_errors(self):
        write_degree_file(os.path.join(self.data, "degree6.txt"), [
            ["6T5"] + [rp.NULL] * 8,
            ["6T6"] + [rp.NULL] * 8,
        ])
        proc = self.run_driver("{{i}}|1|2|1|2|0|phase1\n{{i}}|1|2|2|2|0\n")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        _, _, rows = rp.read_data(os.path.join(self.data, "degree6.txt"))
        self.assertEqual(rows[0][1:5], ["1", "2", "2", "1"])
        self.assertEqual(rows[1][1:5], ["1", "2", "2", "1"])

        # A Phase 2 failure keeps the Phase 1 values and exits nonzero, so the
        # failure is not missed.
        write_degree_file(os.path.join(self.data, "degree6.txt"), [
            ["6T5"] + [rp.NULL] * 8,
        ])
        proc = self.run_driver("{{i}}|1|2|1|2|0|phase1\n{{i}}|ERROR|boom\n")
        self.assertEqual(proc.returncode, 2, proc.stdout)
        self.assertIn("INCOMPLETE", proc.stdout)
        _, _, rows = rp.read_data(os.path.join(self.data, "degree6.txt"))
        self.assertEqual(rows[0][1:5], ["1", "2", rp.NULL, "4"])


class MergeWriteTests(unittest.TestCase):
    def test_other_columns_and_rows_survive(self):
        with tempfile.TemporaryDirectory() as td:
            path = os.path.join(td, "degree6.txt")
            write_degree_file(path, [
                ["6T5"] + [rp.NULL] * 8,
                ["6T6"] + [rp.NULL] * 8,
            ])
            disc = [rp.COLUMNS.index(c) for c in rp.ORDERINGS["disc"]["cols"]]
            prp = [rp.COLUMNS.index(c) for c in rp.ORDERINGS["prp"]["cols"]]
            # Two runs that both read the file before either wrote it.
            blank = [rp.NULL] * 4
            self.assertEqual({}, rp.merge_write(path, {
                "6T5": (blank, ["1", "2", "2", "1"])}, disc))
            self.assertEqual({}, rp.merge_write(path, {
                "6T5": (blank, ["3", "4", "4", "1"]),
                "6T6": (blank, ["5", "5", "5", "0"])}, prp))
            _, _, rows = rp.read_data(path)
        self.assertEqual(rows[0], ["6T5", "1", "2", "2", "1", "3", "4", "4", "1"])
        self.assertEqual(rows[1], ["6T6"] + [rp.NULL] * 4 + ["5", "5", "5", "0"])


class WitnessStatusThreeTests(unittest.TestCase):
    def test_witness_at_bT_contradicts_status_three(self):
        # 24T14275 prp has b_M = 100, b_T = 143, b_W unknown, status 3.
        verdict, detail = classify(("100", "143", rp.NULL, "3"),
                                   (143, 100, 143, True, "x"))
        self.assertEqual(verdict, "CONFLICT")
        self.assertIn("status 3", detail)

    def test_status_three_can_still_be_raised(self):
        verdict, _ = classify(("100", "143", rp.NULL, "3"),
                              (120, 100, 143, True, "x"))
        self.assertEqual(verdict, "raises")


if __name__ == "__main__":
    unittest.main()
