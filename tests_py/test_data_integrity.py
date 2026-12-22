import glob
import os
import re
import unittest

import run_parallel as rp


class RepositoryDataIntegrityTests(unittest.TestCase):
    def test_all_degree_files(self):
        seen = set()
        paths = sorted(glob.glob(os.path.join(rp.REPO_ROOT, "data", "degree*.txt")))
        self.assertTrue(paths)

        for path in paths:
            m = re.search(r"degree(\d+)\.txt$", path)
            self.assertIsNotNone(m)
            degree = int(m.group(1))
            header, _, rows = rp.read_data(path)
            self.assertEqual(header.split("|"), rp.COLUMNS)

            for row in rows:
                label = row[0]
                self.assertNotIn(label, seen, f"duplicate label {label}")
                seen.add(label)
                self.assertTrue(label.startswith(f"{degree}T"), (path, label))

                for ordering in ("disc", "prp"):
                    offs = [rp.COLUMNS.index(c) for c in rp.ORDERINGS[ordering]["cols"]]
                    bM, bT, bW, status = (row[o] for o in offs)
                    if bM == rp.NULL:
                        self.assertEqual([bT, bW, status], [rp.NULL, rp.NULL, rp.NULL])
                        continue

                    bM_i, bT_i = int(bM), int(bT)
                    self.assertLessEqual(bM_i, bT_i, (label, ordering))
                    bW_i = None if bW == rp.NULL else int(bW)
                    if bW_i is not None:
                        self.assertLessEqual(bM_i, bW_i, (label, ordering))
                        self.assertLessEqual(bW_i, bT_i, (label, ordering))

                    # A small number of older computed rows predate status=4.
                    # They are allowed only in the genuinely unresolved shape.
                    if status == rp.NULL:
                        self.assertIsNone(bW_i, (label, ordering))
                        self.assertLess(bM_i, bT_i, (label, ordering))
                        continue

                    self.assertIn(status, {"0", "1", "2", "3", "4"})
                    if status == "0":
                        self.assertEqual((bW_i, bT_i), (bM_i, bM_i))
                    elif status == "1":
                        self.assertTrue(bW_i is not None and bM_i < bW_i == bT_i)
                    elif status == "2":
                        self.assertTrue(bW_i is not None and bM_i == bW_i < bT_i)
                    elif status == "3":
                        self.assertLess(bM_i, bT_i)
                        if bW_i is not None:
                            self.assertTrue(bM_i < bW_i < bT_i)
                    elif status == "4":
                        self.assertIsNone(bW_i)
                        self.assertLess(bM_i, bT_i)


    def test_declared_types_hold_every_value(self):
        # psycodict loads these files into PostgreSQL with the types on line 2.
        # prp b-constants exceed the smallint range (e.g. 44T564 has 95326),
        # so the three prp b columns must be integer, and every value must fit
        # the type it is declared with.
        limits = {"smallint": 2**15 - 1, "integer": 2**31 - 1}
        want = (["text"] + ["smallint"] * 4 + ["integer"] * 3 + ["smallint"])
        paths = sorted(glob.glob(os.path.join(rp.REPO_ROOT, "data", "degree*.txt")))
        for path in paths:
            _, types, rows = rp.read_data(path)
            types = types.split("|")
            self.assertEqual(types, want, path)
            for row in rows:
                for col, typ, cell in zip(rp.COLUMNS[1:], types[1:], row[1:]):
                    if cell == rp.NULL:
                        continue
                    v = int(cell)
                    self.assertTrue(0 <= v <= limits[typ],
                                    (os.path.basename(path), row[0], col, v, typ))

    def test_abstract_data_file(self):
        path = os.path.join(rp.REPO_ROOT, "data", "abstract", "data.txt")
        header, types, rows = rp.read_data(path, rp.ABSTRACT_COLUMNS)
        self.assertEqual(types, "text|integer|integer|integer|smallint")
        for row in rows:
            self.assertRegex(row[0], r"^[1-9][0-9]*\.([1-9][0-9]*|[a-z]+)$")
        labels = [rp.abstract_label_key(row[0]) for row in rows]
        self.assertEqual(labels, sorted(set(labels)), "labels unsorted or repeated")
        for row in rows:
            bM, bT, bW, status = row[1:]
            if bM == rp.NULL:
                self.assertEqual([bT, bW, status], [rp.NULL] * 3, row[0])
                continue
            bM, bT = int(bM), int(bT)
            self.assertLessEqual(bM, bT, row[0])
            self.assertIn(status, {"0", "1", "2", "3", "4"}, row[0])
            if bW == rp.NULL:
                self.assertIn(status, {"3", "4"}, row[0])
                self.assertLess(bM, bT, row[0])
            else:
                want = rp.b_values(bM, bT, int(bW), int(bW))
                self.assertEqual([bW, status], want[2:], row[0])


if __name__ == "__main__":
    unittest.main()
