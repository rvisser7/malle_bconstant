"""run_parallel.py --abstract with a stand-in for Magma. No Magma required."""
import os
import subprocess
import sys
import tempfile
import unittest

import run_parallel as rp

N = rp.NULL

# Writes b_M = n, b_T = n + i and b_W = b_T for SmallGroup(n, i), and logs
# its command line.
STUB = r'''#!/usr/bin/env python3
import os, sys
args = dict(arg.split(":=", 1) for arg in sys.argv if ":=" in arg)
with open(os.environ["ARGV_LOG"], "a") as log:
    print(" ".join(sys.argv[1:]), file=log)
n = int(args["n"])
with open(args["outfile"], "w") as f:
    for i in map(int, open(args["idxfile"]).read().split()):
        print(f"{i}|{n}|{n + i}|{n}|{n + i}|0|phase1", file=f)
        if "phase1only" not in args:
            print(f"{i}|{n}|{n + i}|{n + i}|{n + i}|0", file=f)
'''


class AbstractRunTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = tmp.name
        self.stub = os.path.join(self.d, "magma")
        with open(self.stub, "w") as f:
            f.write(STUB)
        os.chmod(self.stub, 0o700)
        self.magma_dir = os.path.join(self.d, "magma_dir")
        os.mkdir(self.magma_dir)
        open(os.path.join(self.magma_dir, "compute_prp_abstract.m"), "w").close()
        self.log = os.path.join(self.d, "argv.log")
        self.path = os.path.join(self.d, "data.txt")
        rp.write_data(self.path, "|".join(rp.ABSTRACT_COLUMNS),
                      "text|integer|integer|integer|smallint", [
                          ["4.1", N, N, N, N],
                          ["4.2", N, N, N, N],
                          ["6.1", "2", "2", "2", "0"],
                          ["6.2", N, N, N, N],
                          ["2016.a", N, N, N, N],     # not a small group
                      ])

    def run_parallel(self, *options):
        cmd = [sys.executable, os.path.join(rp.REPO_ROOT, "run_parallel.py"),
               "--abstract", "--data-dir", self.d, "--magma", self.stub,
               "--magma-dir", self.magma_dir, "--workers", "2",
               "--chunk-size", "1", "--workdir", os.path.join(self.d, "scratch"),
               "--error-log", os.path.join(self.d, "errors"),
               "--mismatch-log", os.path.join(self.d, "mismatches"), *options]
        return subprocess.run(cmd, env=dict(os.environ, ARGV_LOG=self.log),
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, timeout=120)

    def rows(self):
        return [r[1:] for r in rp.read_data(self.path, rp.ABSTRACT_COLUMNS)[2]]

    def magma_calls(self):
        with open(self.log) as f:
            return sorted(f.read().splitlines())

    def test_fills_blank_rows_only(self):
        proc = self.run_parallel()
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows(), [["4", "5", "5", "1"], ["4", "6", "6", "1"],
                                       ["2", "2", "2", "0"], ["6", "8", "8", "1"],
                                       [N] * 4])
        calls = self.magma_calls()
        self.assertEqual(len(calls), 3)
        self.assertTrue(all(c.endswith("compute_prp_abstract.m") for c in calls))
        self.assertEqual(sorted(c.split()[1] for c in calls), ["n:=4", "n:=4", "n:=6"])

        # A second run has nothing left to do.
        proc = self.run_parallel()
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertIn("Nothing to do", proc.stdout)

    def test_orders_and_phase1_only(self):
        proc = self.run_parallel("--orders", "6", "--phase1-only")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows()[2:4], [["2", "2", "2", "0"], ["6", "8", N, "4"]])
        self.assertEqual(self.rows()[:2], [[N] * 4] * 2)

        # A retry then settles b_W.
        proc = self.run_parallel("--orders", "6", "--retry-unresolved")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows()[3], ["6", "8", "8", "1"])

    def test_labels_file(self):
        labels = os.path.join(self.d, "labels.txt")
        with open(labels, "w") as f:
            f.write("4.2\n")
        proc = self.run_parallel("--labels-file", labels)
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows()[:2], [[N] * 4, ["4", "6", "6", "1"]])

    def test_disc_is_refused(self):
        proc = self.run_parallel("--ordering", "disc")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("prp ordering only", proc.stdout)


if __name__ == "__main__":
    unittest.main()
