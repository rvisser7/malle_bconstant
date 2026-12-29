import json
import math
import sys
import types
import unittest
from unittest import mock

import run_parallel as rp

# 2888.m in the LMFDB: representations["Perm"] and its generators as cycles
PERM_2888_M = {"d": 38, "gens": [42439151261182131693247590942013928576130599,
                                 274094321643793919361829442310493769308776666]}
# 10692.a in the LMFDB: representations["PC"]
PC_10692_A = {"code": "54901520427112687057521761462244292992509011111",
              "gens": [1, 3, 5, 6, 7, 8],
              "pres": [8, -2, -11, -2, -3, -3, -3, -3, -3, 16, 2642, 66, 2819,
                       10564, 38021, 133062, 456199]}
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
                return [{"label": "2888.m", "representations": {"Perm": PERM_2888_M,
                                                                "PC": PC_10692_A}},
                        {"label": "10692.a", "representations": {"PC": PC_10692_A}},
                        {"label": "2888.n", "representations": {}}]

        fake = types.ModuleType("lmf")
        fake.db = types.SimpleNamespace(gps_groups=Table())
        labels = ["2888.m", "10692.a", "2888.n"]
        with mock.patch.dict(sys.modules, {"lmf": fake}):
            perms = rp.fetch_lmfdb_reps(labels)
            pcs = rp.fetch_lmfdb_reps(labels, perm=False, pc=True)
            both = rp.fetch_lmfdb_reps(labels, perm=True, pc=True)
        self.assertEqual(asked, labels * 3)
        perm = ("perm", 38, PERM_2888_M["gens"])
        pc = ("pc", PC_10692_A["pres"])
        self.assertEqual(perms, {"2888.m": perm})
        self.assertEqual(pcs, {"2888.m": pc, "10692.a": pc})
        # a permutation representation is preferred
        self.assertEqual(both, {"2888.m": perm, "10692.a": pc})

    def test_fetch_large_degree(self):
        # In degree 2000 a rank has up to 5736 digits, more than Python's default
        # limit of 4300 for int <-> str conversion. psycodict decodes the
        # representations column with json.loads, which hits that limit.
        d = 2000
        cycle = list(range(2, d + 1)) + [1]            # (1,2,...,2000)
        swap = [2, 1] + list(range(3, d + 1))          # (1,2)
        ranks = [rank_of(cycle), rank_of(swap)]
        self.assertEqual([rp.perm_from_rank(d, r) for r in ranks], [cycle, swap])
        if not hasattr(sys, "set_int_max_str_digits"):
            self.skipTest("this Python has no limit on integer string conversion")
        old = sys.get_int_max_str_digits()
        sys.set_int_max_str_digits(0)
        text = '{"Perm": {"d": %d, "gens": [%s]}}' % (d, ",".join(map(str, ranks)))
        sys.set_int_max_str_digits(4300)               # the default
        try:
            class Table:
                def search(self, query, projection):
                    return [{"label": "2000.x", "representations": json.loads(text)}]

            fake = types.ModuleType("lmf")
            fake.db = types.SimpleNamespace(gps_groups=Table())
            with mock.patch.dict(sys.modules, {"lmf": fake}):
                reps = rp.fetch_lmfdb_reps(["2000.x"])
            self.assertEqual(reps, {"2000.x": ("perm", d, ranks)})
        finally:
            sys.set_int_max_str_digits(old)


def rank_of(images):
    """The lexicographic rank of a permutation, the inverse of perm_from_rank."""
    items, r = sorted(images), 0
    for k, x in enumerate(images):
        q = items.index(x)
        r += q * math.factorial(len(images) - 1 - k)
        items.pop(q)
    return r


if __name__ == "__main__":
    unittest.main()
