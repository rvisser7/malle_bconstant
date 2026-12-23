import contextlib
import io
import os
import tempfile
import unittest
from unittest import mock

from scripts import remaining_abstract_work as raw

N = raw.NULL
ROWS = [
    ["6.1", "2", "2", "2", "0"],
    ["6.2", "1", "3", N, "4"],          # computed, b_W undetermined
    ["150.1", N, N, N, N],
    ["2016.1", N, N, N, N],
    ["2016.a", N, N, N, N],             # not a SmallGroup label
    ["123456.b", "1", "1", "1", "0"],
]


class RemainingAbstractWorkTests(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.TemporaryDirectory()
        self.path = os.path.join(self.d.name, "data.txt")
        with open(self.path, "w") as f:
            f.write("|".join(raw.COLUMNS) + "\ntext|integer|integer|integer|smallint\n\n"
                    + "\n".join("|".join(r) for r in ROWS) + "\n")

    def tearDown(self):
        self.d.cleanup()

    def test_bands(self):
        self.assertEqual(raw.order_band(1), (1, "1-100"))
        self.assertEqual(raw.order_band(2000), (1901, "1901-2000"))
        self.assertEqual(raw.order_band(2001), (2001, "2001-9999"))
        self.assertEqual(raw.order_band(123456), (10 ** 5, "10^5-10^6"))
        self.assertEqual(raw.order_band(10 ** 25), (10 ** 20, ">= 10^20"))

    def test_counts(self):
        c = raw.count_file(self.path, raw.order_band)
        self.assertEqual(c[(1, "1-100")], {"groups": 2, "nosg": 0, "malle_b_prp": 0,
                                           "malle_turkelli_b_prp": 0,
                                           "malle_wang_b_prp": 1})
        self.assertEqual(c[(2001, "2001-9999")]["nosg"], 1)
        self.assertEqual(c[(2001, "2001-9999")]["malle_b_prp"], 2)

    def run_main(self, *options):
        out = io.StringIO()
        with mock.patch("sys.argv", ["raw", "--data-file", self.path, *options]), \
                contextlib.redirect_stdout(out):
            raw.main()
        return out.getvalue()

    def test_report(self):
        out = self.run_main()
        self.assertIn("Groups still to compute: 3 of 6 (3 done), of which 1 have "
                      "no SmallGroup label", out)
        self.assertIn("b_W still \\N (status 3 or 4, see --retry-unresolved): 1.", out)
        band = [ln for ln in out.splitlines() if ln.split()[:1] == ["10^5-10^6"]]
        self.assertEqual(len(band), 1)
        self.assertIn("(complete)", band[0])

    def test_per_order_pending_only(self):
        out = self.run_main("--per-order", "--pending-only", "--max-order", "2016")
        orders = [ln.split()[0] for ln in out.splitlines() if "|" in ln][1:-1]
        self.assertEqual(orders, ["6", "150", "2016"])
        self.assertIn("Groups still to compute: 3 of 5", out)


if __name__ == "__main__":
    unittest.main()
