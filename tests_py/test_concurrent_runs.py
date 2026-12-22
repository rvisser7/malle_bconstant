"""Integration tests with deterministic worker timing. No Magma required."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

import run_parallel as rp
from scripts.witnesses import classify


# A worker can pause before computing or after closing its output.
# Barriers select the interleaving without relying on process start order.
STUB = r'''#!/usr/bin/env python3
from pathlib import Path
import os, sys, time
args = dict(arg.split(":=", 1) for arg in sys.argv if ":=" in arg)
root = Path(__file__).parent
indices = Path(args["idxfile"]).read_text().split()
mode = os.environ["TEST_MODE"]

def pause():
    (root / "ready").touch()
    for _ in range(1500):
        if (root / "release").exists():
            return
        time.sleep(0.01)
    raise RuntimeError("barrier timed out")

if mode == "before" or (mode == "second" and indices == ["6"]):
    pause()
with open(args["outfile"], "w") as f:
    for i in indices:
        if sys.argv[-1].endswith("compute_prp.m"):
            m, t, w = 5, 5, 5
        elif i == "5":
            m, t, w = 1, 2, 2
        else:
            m, t, w = 1, 1, 1
        print(f"{i}|{m}|{t}|{m}|{t}|0|phase1", file=f)
        if "phase1only" in args:
            continue
        if mode == "error":
            print(f"{i}|ERROR|deliberate failure", file=f)
        elif mode == "partial":
            f.write(f"{i}|1|12|1|1")
        elif mode == "witness":
            w = t if "knownlowerfile" in args else m
            print(f"{i}|{m}|{t}|{w}|{w}|0", file=f)
        else:
            print(f"{i}|{m}|{t}|{w}|{w}|0", file=f)
if mode == "after":
    pause()
'''


@unittest.skipUnless(rp.fcntl is not None, "requires POSIX file locking")
class DriverTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = Path(tmp.name)
        self.stub = self.d / "worker"
        self.stub.write_text(STUB)
        self.stub.chmod(0o700)
        self.path = self.d / "degree6.txt"
        self.header = "|".join(rp.COLUMNS)
        self.types = "text|smallint|smallint|smallint|smallint|integer|integer|integer|smallint"
        rp.write_data(self.path, self.header, self.types,
                      [[label] + [rp.NULL] * 8 for label in ("6T5", "6T6")])
        (self.d / "single").write_text("6T5\n")

    def start(self, mode, *options, both=False, witnesses=False):
        args = [sys.executable, str(Path(rp.REPO_ROOT) / "run_parallel.py"),
                "--magma", str(self.stub), "--data-dir", str(self.d),
                "--degrees", "6", "--workers", "2", "--chunk-size", "1",
                "--workdir", str(self.d / "scratch"),
                "--error-log", "errors", "--mismatch-log", "mismatches"]
        if not both:
            args.extend(["--labels-file", "single"])
        if not witnesses:
            args.append("--no-witnesses")
        proc = subprocess.Popen(args + list(options), cwd=self.d,
                                env=dict(os.environ, TEST_MODE=mode),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True)
        self.addCleanup(proc.communicate, timeout=20)
        self.addCleanup((self.d / "release").touch)
        return proc

    def finish(self, proc, expected=0):
        out, _ = proc.communicate(timeout=20)
        self.assertEqual(proc.returncode, expected, out)
        return out

    def row(self):
        return rp.read_data(self.path)[2][0][1:]

    def ready(self, flushed=False):
        for _ in range(1000):
            if (self.d / "ready").exists() and (not flushed or self.row()[0] == "1"):
                return
            time.sleep(.01)
        self.fail("first driver did not reach barrier")

    def release(self, proc, expected=0):
        (self.d / "release").touch()
        self.finish(proc, expected)

    def test_shared_scratch_and_separate_orderings(self):
        first = self.start("after")
        self.ready()
        self.finish(self.start("full", "--ordering", "prp"))
        self.release(first)
        self.assertEqual(self.row(), "1 2 2 1 5 5 5 0".split())

    def test_late_phase_one_cannot_erase_exact_result(self):
        first = self.start("before", "--phase1-only")
        self.ready()
        self.finish(self.start("full"))
        self.release(first, 1)
        self.assertEqual(self.row()[:4], "1 2 2 1".split())

    def test_next_flush_does_not_replay_already_saved_rows(self):
        first = self.start("second", "--phase1-only", both=True)
        self.ready(flushed=True)
        self.assertEqual(self.row()[:4], ["1", "2", rp.NULL, "4"])
        self.finish(self.start("full", "--retry-unresolved"))
        self.release(first)
        self.assertEqual(self.row()[:4], "1 2 2 1".split())

    def test_verification_incomplete(self):
        for mode in ("error", "partial"):
            with self.subTest(mode=mode):
                output = self.finish(self.start(mode, "--verify"), 2)
                self.assertIn("INCOMPLETE", output)

    def test_bad_label_among_valid_ones(self):
        (self.d / "single").write_text("6T5\n6t6\n")
        self.finish(self.start("full", "--verify"), 2)

    def test_witness_independent_verification(self):
        # The repository supplies a verified witness for 6T5 with b_W >= 2.
        output = self.finish(self.start("witness", "--verify", witnesses=True), 1)
        self.assertIn("WITNESS CONFLICT", output)
        self.finish(self.start("witness", "--verify", "--verify-trust-witnesses",
                               witnesses=True))

    def test_apply_after_phase_one(self):
        self.finish(self.start("full", "--phase1-only"))
        wd = self.d / "witnesses"
        wd.mkdir()
        src = Path(rp.REPO_ROOT) / "data" / "witnesses" / "verified_disc.txt"
        lines = src.read_text().splitlines()
        (wd / src.name).write_text(lines[0] + "\n" + next(
            line for line in lines if line.startswith("6T5|")) + "\n")
        subprocess.run([sys.executable, str(Path(rp.REPO_ROOT) / "scripts" / "witnesses.py"),
                        "--apply", "--ordering", "disc", "--data-dir", str(self.d),
                        "--witness-dir", str(wd)], check=True, timeout=10,
                       capture_output=True)
        self.assertEqual(self.row()[:4], "1 2 2 1".split())


class InputTests(unittest.TestCase):
    def test_status_three(self):
        verdict, _ = classify(["1", "5", rp.NULL, "3"], (5, 1, 5, True, "test"))
        self.assertEqual(verdict, "CONFLICT")

    def test_no_duplicate_tasks(self):
        self.assertEqual(rp.parse_degrees("3-4,4,5"), [3, 4, 5])
