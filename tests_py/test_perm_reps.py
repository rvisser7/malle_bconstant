import sys
import types
import unittest
from unittest import mock

import run_parallel as rp

# 2888.m in the LMFDB: representations["Perm"] and its generators as cycles
PERM_2888_M = {"d": 38, "gens": [42439151261182131693247590942013928576130599,
                                 274094321643793919361829442310493769308776666]}
CYCLES_2888_M = [
    "(1,4,7,10,13,16,19,3,6,9,12,15,18,2,5,8,11,14,17)(20,33)(21,32)(22,31)"
    "(23,30)(24,29)(25,28)(26,27)(34,38)(35,37)",
    "(1,20,19,24)(2,35,18,28)(3,31,17,32)(4,27,16,36)(5,23,15,21)(6,38,14,25)"
    "(7,34,13,29)(8,30,12,33)(9,26,11,37)(10,22)",
]


def images_from_cycles(d, cycles):
    images = list(range(1, d + 1))
    for c in cycles.strip("()").split(")("):
        pts = [int(x) for x in c.split(",")]
        for a, b in zip(pts, pts[1:] + pts[:1]):
            images[a - 1] = b
    return images


class PermFromRankTests(unittest.TestCase):
    def test_lmfdb_example(self):
        for r, cycles in zip(PERM_2888_M["gens"], CYCLES_2888_M):
            self.assertEqual(rp.perm_from_rank(38, r), images_from_cycles(38, cycles))

    def test_small_degree(self):
        self.assertEqual([rp.perm_from_rank(3, r) for r in range(6)],
                         [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]])
        with self.assertRaises(ValueError):
            rp.perm_from_rank(3, 6)

    def test_letter_indices(self):
        for s in ["a", "m", "z", "aa", "az", "ba", "zz", "aaa"]:
            self.assertEqual(rp.index_to_letters(rp.letters_to_index(s)), s)
        self.assertEqual(rp.label_index("2888.m"), rp.LETTER_OFFSET + 13)
        self.assertEqual(rp.label_index("96.3"), 3)
        self.assertEqual(rp.label_index("12T7"), 7)


class FetchTests(unittest.TestCase):
    def test_fetch(self):
        asked = []

        class Table:
            def search(self, query, projection):
                assert projection == ["label", "representations"]
                asked.extend(query["label"]["$in"])
                return [{"label": "2888.m", "representations": {"Perm": PERM_2888_M, "PC": {}}},
                        {"label": "2888.n", "representations": {"PC": {}}}]

        fake = types.ModuleType("lmf")
        fake.db = types.SimpleNamespace(gps_groups=Table())
        with mock.patch.dict(sys.modules, {"lmf": fake}):
            reps = rp.fetch_lmfdb_perm_reps(["2888.m", "2888.n"])
        self.assertEqual(asked, ["2888.m", "2888.n"])
        self.assertEqual(reps, {"2888.m": (38, PERM_2888_M["gens"])})


if __name__ == "__main__":
    unittest.main()
