import os
import re
import unittest

import run_parallel as rp
from scripts import witnesses as witnesses_script


_LABEL_RE = re.compile(r"^[1-9][0-9]*T[1-9][0-9]*$")

# Candidates known to be waiting for a run of magma/verify_witnesses_<ordering>.m.
# Remove labels from here once their verified row is committed.
ALL = object()
EXPECTED_PENDING = {
    "disc": {
        # added 2026-10-23
        "32T2801199", "32T2801200", "32T2801232", "35T248",
        # C4:C4 batch (m145 field), added 2026-12-23
        "40T322", "40T324", "40T336", "40T338", "40T363", "40T365",
        "40T1749", "40T1751", "40T1752", "40T5752", "40T5784", "40T5785",
        "40T5788", "40T106922", "40T106923",
    },
    "prp": set(),
}


class RepositoryWitnessIntegrityTests(unittest.TestCase):
    def test_candidate_witness_file_has_valid_rows(self):
        path = os.path.join(rp.REPO_ROOT, "data", "witnesses", "witnesses.txt")
        self.assertTrue(os.path.exists(path))

        seen = set()
        count = 0
        with open(path, encoding="utf-8") as fh:
            for lineno, raw in enumerate(fh, 1):
                line = raw.strip()
                if not line or line.startswith("#") or line.startswith("label|"):
                    continue

                parts = line.split("|", 4)
                self.assertEqual(len(parts), 5, f"{path}:{lineno}")
                label, ordering, poly_text, source, _note = parts
                self.assertRegex(label, _LABEL_RE, f"{path}:{lineno}")
                self.assertIn(ordering, {"disc", "prp", "both"}, f"{path}:{lineno}")
                self.assertTrue(source, f"{path}:{lineno}: empty source")

                try:
                    poly = rp._parse_witness_coeffs(poly_text)
                except ValueError as exc:
                    self.fail(f"{path}:{lineno}: bad polynomial: {exc}")
                factors = poly if isinstance(poly[0], tuple) else (poly,)
                for factor in factors:
                    self.assertGreaterEqual(len(factor), 2, f"{path}:{lineno}")
                    self.assertNotEqual(factor[-1], 0,
                                        f"{path}:{lineno}: zero leading coefficient")

                key = (label, ordering, poly)
                self.assertNotIn(key, seen, f"duplicate witness row at {path}:{lineno}")
                seen.add(key)
                count += 1

        self.assertGreater(count, 0)

    def test_verified_witness_files_are_current(self):
        """Every row of a committed verified file must be well formed, every
        result must still be offered in witnesses.txt, and its b_M/b_T must
        agree with the data files.  ERROR rows fail the test."""
        witness_dir = os.path.join(rp.REPO_ROOT, "data", "witnesses")
        data_by_label = {}
        for degree in range(1, 100):
            path = os.path.join(rp.REPO_ROOT, "data", f"degree{degree}.txt")
            if not os.path.exists(path):
                continue
            _header, _types, rows = rp.read_data(path)
            for row in rows:
                data_by_label[row[0]] = row

        for ordering in ("disc", "prp"):
            path = os.path.join(witness_dir, f"verified_{ordering}.txt")
            if not os.path.exists(path):
                continue

            nrows = 0
            for raw, complete in rp._iter_logical_lines(path):
                self.assertTrue(complete, f"{path}: unterminated last line")
                line = raw.strip()
                if not line or line.startswith("#") or line.startswith("label|"):
                    continue
                parts = line.split("|")
                self.assertNotEqual(parts[1] if len(parts) > 1 else "", "ERROR",
                                    f"{path}: {line[:200]}")
                self.assertGreaterEqual(len(parts), 8,
                                        f"{path}: row without polynomial: {line[:200]}")
                bw, exact, bM, bT, nsurv = (int(x) for x in parts[1:6])
                self.assertIn(exact, (0, 1), f"{path}: {parts[0]}")
                self.assertGreaterEqual(nsurv, 0, f"{path}: {parts[0]}")
                self.assertTrue(0 <= bw <= bT and 0 <= bM <= bT,
                                f"{path}: {parts[0]}: inconsistent bounds")
                nrows += 1

            best, errors = rp.load_witnesses(path)
            self.assertFalse(errors, f"{path}: {dict(errors)}")
            if nrows:
                self.assertTrue(best, f"{path}: no verified witnesses loaded")

            cols = rp.ORDERINGS[ordering]["cols"]
            i_bm = rp.COLUMNS.index(cols[0])
            i_bt = rp.COLUMNS.index(cols[1])
            for label, (_bw, wbM, wbT, _exact, _source) in best.items():
                self.assertIn(label, data_by_label, f"{path}: unknown label {label}")
                row = data_by_label[label]
                bM, bT = row[i_bm], row[i_bt]
                if bM == rp.NULL:
                    # The witness can legitimately be verified before the data
                    # row has been computed, so there is nothing to compare yet.
                    continue
                self.assertEqual((wbM, wbT), (int(bM), int(bT)),
                                 f"{path}: stale Phase-1 values for {label}")

    def test_every_candidate_has_a_result(self):
        """Each candidate offered in witnesses.txt has a row in the verified
        file of each ordering it is offered to, unless it is listed in
        EXPECTED_PENDING.  Add a new witness there until verify_witnesses_*.m
        has been run, and remove it afterwards."""
        for ordering in ("disc", "prp"):
            report = witnesses_script.audit(ordering)
            allowed = EXPECTED_PENDING.get(ordering, set())
            if allowed is ALL:
                continue
            unexpected = sorted({label for label, _ in report["pending"]} - allowed)
            self.assertFalse(unexpected,
                             f"{ordering}: witnesses without a verified result "
                             f"(run magma/verify_witnesses_{ordering}.m): {unexpected}")


if __name__ == "__main__":
    unittest.main()
