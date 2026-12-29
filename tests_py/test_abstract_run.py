"""run_parallel.py --abstract with a stand-in for Magma. No Magma required."""
import os
import subprocess
import sys
import tempfile
import textwrap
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
    if "permfile" in args:
        print("PERM " + open(args["permfile"]).read().strip(), file=log)
n = int(args["n"])
with open(args["outfile"], "w") as f:
    for i in map(int, open(args["idxfile"]).read().split()):
        j = i % 1000                  # 2016.c has index 10^12 + 3
        print(f"{i}|{n}|{n + j}|{n}|{n + j}|0|phase1", file=f)
        if "phase1only" not in args:
            print(f"{i}|{n}|{n + j}|{n + j}|{n + j}|0", file=f)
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
                          ["2016.c", N, N, N, N],     # one with a permutation rep
                      ])
        # A stand-in for lmfdb-lite: 2016.c has a permutation representation
        # (generators of rank 1 and 3 in degree 3), and so has 6.2 (rank 27 in
        # degree 5, the intransitive C6 = <(1,2)(3,4,5)>); 2016.a has none.
        # 2016.a and 4.1 have pc presentations (made-up ones: the stub does
        # not read them).
        self.fake_lmf = os.path.join(self.d, "fake_lmf")
        os.mkdir(self.fake_lmf)
        with open(os.path.join(self.fake_lmf, "lmf.py"), "w") as f:
            f.write(textwrap.dedent("""\
                import os
                class _Table:
                    def search(self, query, projection):
                        with open(os.environ["ARGV_LOG"], "a") as log:
                            print("LMFDB " + ",".join(query["label"]["$in"]), file=log)
                        reps = {"2016.a": {"PC": {"pres": [3, -2, -3, -4]}},
                                "2016.c": {"Perm": {"d": 3, "gens": [1, 3]}},
                                "4.1": {"PC": {"pres": [2, -2, -2, 5]}},
                                "6.2": {"Perm": {"d": 5, "gens": [27]}}}
                        return [{"label": x, "representations": reps[x]}
                                for x in query["label"]["$in"] if x in reps]
                class db:
                    gps_groups = _Table()
            """))

    def run_parallel(self, *options):
        cmd = [sys.executable, os.path.join(rp.REPO_ROOT, "run_parallel.py"),
               "--abstract", "--data-dir", self.d, "--magma", self.stub,
               "--magma-dir", self.magma_dir, "--workers", "2",
               "--chunk-size", "1", "--workdir", os.path.join(self.d, "scratch"),
               "--error-log", os.path.join(self.d, "errors"),
               "--mismatch-log", os.path.join(self.d, "mismatches"), *options]
        env = dict(os.environ, ARGV_LOG=self.log,
                   PYTHONPATH=os.pathsep.join([self.fake_lmf, os.environ.get("PYTHONPATH", "")]))
        return subprocess.run(cmd, env=env,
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
                                       [N] * 4, [N] * 4])
        calls = self.magma_calls()
        self.assertEqual(len(calls), 3)          # no LMFDB queries either
        self.assertTrue(all(c.endswith("compute_prp_abstract.m") for c in calls))
        self.assertEqual(sorted(c.split()[1] for c in calls), ["n:=4", "n:=4", "n:=6"])

        # A second run has nothing left to do.
        proc = self.run_parallel()
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertIn("Nothing to do", proc.stdout)

    def test_lmfdb_perms(self):
        proc = self.run_parallel("--lmfdb-perms")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows(), [["4", "5", "5", "1"], ["4", "6", "6", "1"],
                                       ["2", "2", "2", "0"], ["6", "8", "8", "1"],
                                       [N] * 4, ["2016", "2019", "2019", "1"]])
        calls = self.magma_calls()
        # The LMFDB is asked about exactly the groups to compute, ...
        asked = [c for c in calls if c.startswith("LMFDB")]
        self.assertEqual(len(asked), 1)
        self.assertEqual(sorted(asked[0].split()[1].split(",")),
                         ["2016.a", "2016.c", "4.1", "4.2", "6.2"])
        # ... and its representations are used for small groups too. Rank 1
        # is (2,3) and rank 3 is (1,2,3), passed to Magma as images.
        self.assertEqual(sorted(c for c in calls if c.startswith("PERM")),
                         [f"PERM {rp.LETTER_OFFSET + 3}|3|1,3,2;2,3,1",
                          "PERM 2|5|2,1,4,5,3"])
        magma = [c for c in calls if c.endswith("compute_prp_abstract.m")]
        self.assertEqual(sorted(c.split()[1] for c in magma),
                         ["n:=2016", "n:=4", "n:=4", "n:=6"])

        # Next time only 2016.a (no permutation representation) is asked
        # about, and skipped.
        proc = self.run_parallel("--lmfdb-perms")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertIn("Nothing to do", proc.stdout)
        self.assertIn("LMFDB 2016.a", self.magma_calls())

    def test_lmfdb_pc(self):
        proc = self.run_parallel("--lmfdb-pc", "--orders", "4,2016")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        # 2016.a comes from its pc presentation; 2016.c has none, so is skipped.
        self.assertEqual(self.rows()[4:], [["2016", "2017", "2017", "1"], [N] * 4])
        self.assertEqual(self.rows()[:2], [["4", "5", "5", "1"], ["4", "6", "6", "1"]])
        calls = self.magma_calls()
        self.assertEqual(sorted(c for c in calls if c.startswith("PERM")),
                         [f"PERM {rp.LETTER_OFFSET + 1}|pc|3,-2,-3,-4",
                          "PERM 1|pc|2,-2,-2,5"])
        self.assertIn("2016.c have none", proc.stdout)

    def test_lmfdb_perms_and_pc(self):
        proc = self.run_parallel("--lmfdb-perms", "--lmfdb-pc", "--orders", "2016")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows()[4:], [["2016", "2017", "2017", "1"],
                                           ["2016", "2019", "2019", "1"]])
        self.assertEqual(sorted(c for c in self.magma_calls() if c.startswith("PERM")),
                         [f"PERM {rp.LETTER_OFFSET + 1}|pc|3,-2,-3,-4",
                          f"PERM {rp.LETTER_OFFSET + 3}|3|1,3,2;2,3,1"])

    def test_lmfdb_perms_verify(self):
        # --verify recomputes 6.1 from the LMFDB data; the stub's b_T = 7
        # differs from the stored 2, so it is reported and nothing is written.
        proc = self.run_parallel("--lmfdb-perms", "--verify", "--orders", "6")
        self.assertEqual(proc.returncode, 1, proc.stdout)
        self.assertIn("[MISMATCH] 6.1", proc.stdout)
        self.assertIn("LMFDB 6.1,6.2", self.magma_calls())
        self.assertEqual(self.rows()[2:4], [["2", "2", "2", "0"], [N] * 4])

    def test_orders_and_phase1_only(self):
        proc = self.run_parallel("--orders", "6", "--phase1-only")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows()[2:4], [["2", "2", "2", "0"], ["6", "8", N, "4"]])
        self.assertEqual(self.rows()[:2], [[N] * 4] * 2)

        # A retry then settles b_W.
        proc = self.run_parallel("--orders", "6", "--retry-unresolved")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertEqual(self.rows()[3], ["6", "8", "8", "1"])

    def test_order_ranges_visit_only_orders_in_the_file(self):
        proc = self.run_parallel("--orders", "5-10^20", "--dry-run")
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertNotIn("[warn]", proc.stdout)
        self.assertIn("[plan] order 6: 1/2 groups to compute", proc.stdout)
        self.assertIn("1 groups would be computed", proc.stdout)
        # An order named on its own that has no groups is still reported.
        proc = self.run_parallel("--orders", "5,6", "--dry-run")
        self.assertIn("[warn] order 5: no groups", proc.stdout)

    def test_select_orders(self):
        self.assertEqual(rp.parse_number("10^20"), 10 ** 20)
        self.assertEqual(rp.select_orders("10^4-10^20,7:46112",
                                          [5, 7, 10 ** 4, 46112, 46128, 10 ** 21]),
                         ([7, 10 ** 4, 46128], []))
        self.assertEqual(rp.select_orders("6,8,9", [6, 8]), ([6, 8], [9]))
        self.assertEqual(rp.parse_degrees("1-5:3"), [1, 2, 4, 5])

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
