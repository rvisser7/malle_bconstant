import os
import subprocess
import sys
import tempfile
import unittest

from run_parallel import COLUMNS, NULL, REPO_ROOT
from scripts.witnesses import audit, classify


class WitnessClassificationTests(unittest.TestCase):
    def test_every_classification_branch(self):
        cases = [
            ((NULL, NULL, NULL, NULL), (2, 1, 2, True, "x"), "not-computed"),
            (("1", "3", NULL, "4"), (2, 1, 2, True, "x"), "CONFLICT"),
            (("1", "3", NULL, "4"), (4, 1, 3, True, "x"), "CONFLICT"),
            (("2", "5", NULL, "4"), (2, 2, 5, True, "x"), "no-gain"),
            (("1", "5", "4", "3"), (3, 1, 5, True, "x"), "consistent"),
            (("1", "5", "3", "3"), (4, 1, 5, True, "x"), "CONFLICT"),
            (("1", "5", NULL, "4"), (5, 1, 5, True, "x"), "settles"),
            (("1", "5", NULL, "4"), (3, 1, 5, False, "x"), "raises"),
        ]
        for stored, witness, want in cases:
            with self.subTest(want=want):
                got, _ = classify(stored, witness)
                self.assertEqual(got, want)


CANDIDATES = """label|ordering|poly|source|note
6T5|disc|[4,0,0,-2,0,0,1]|constructed|verified now
6T5|disc|[1, 0, 0, 1, 0, 0, 1]|constructed|second polynomial, never verified
6T6|both|[1,2,3]|x|verified by older code
6T7|disc|[1,0,1]|x|failed
6T8|prp|[1,1]|x|other ordering only
"""

VERIFIED = """# verifier FP-NEW
label|b_witness|identification_exact|b_M|b_T|survivors|source|poly|verifier|evidence
6T5|2|1|1|2|1|constructed|[4,0,0,-2,0,0,1]|FP-NEW|direct
6T6|1|1|1|1|1|x|[1,2,3]|FP-OLD|direct
6T7|ERROR|polynomial is reducible|[1,0,1]
"""


class WitnessAuditTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.wdir = os.path.join(self.tmp.name, "witnesses")
        self.ddir = os.path.join(self.tmp.name, "data")
        os.makedirs(self.wdir)
        os.makedirs(self.ddir)
        with open(os.path.join(self.wdir, "witnesses.txt"), "w") as fh:
            fh.write(CANDIDATES)
        with open(os.path.join(self.wdir, "verified_disc.txt"), "w") as fh:
            fh.write(VERIFIED)
        rows = ["6T5|1|2|\\N|4|1|1|1|0", "6T6|1|1|1|0|1|1|1|0",
                "6T7|1|2|\\N|4|1|1|1|0", "6T8|1|1|1|0|1|1|1|0"]
        with open(os.path.join(self.ddir, "degree6.txt"), "w") as fh:
            fh.write("|".join(COLUMNS) + "\n" + "|".join(["text"] + ["smallint"] * 8)
                     + "\n\n" + "\n".join(rows) + "\n")

    def tearDown(self):
        self.tmp.cleanup()

    def test_pending_and_old_code_are_reported(self):
        rep = audit("disc", self.wdir)
        self.assertEqual(rep["fingerprint"], "FP-NEW")
        # The second 6T5 polynomial has no row; the ERROR row covers 6T7;
        # 6T8 is not offered to disc.
        self.assertEqual([lab for lab, _ in rep["pending"]], ["6T5"])
        self.assertEqual(rep["old_code"], ["6T6"])

    def test_missing_verified_file_makes_everything_pending(self):
        rep = audit("prp", self.wdir)
        self.assertEqual(sorted(lab for lab, _ in rep["pending"]), ["6T6", "6T8"])

    def test_incomplete_audit_exits_2(self):
        script = os.path.join(REPO_ROOT, "scripts", "witnesses.py")
        res = subprocess.run([sys.executable, script, "--ordering", "disc",
                              "--witness-dir", self.wdir, "--data-dir", self.ddir],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, timeout=60)
        self.assertEqual(res.returncode, 2, res.stdout)
        self.assertIn("[PENDING  ] 6T5", res.stdout)
        self.assertIn("[ERROR   ] 6T7", res.stdout)
        self.assertIn("settles", res.stdout)


if __name__ == "__main__":
    unittest.main()
