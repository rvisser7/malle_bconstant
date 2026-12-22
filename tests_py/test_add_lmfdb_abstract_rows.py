import contextlib
import io
import os
import tempfile
import unittest
from unittest import mock

import run_parallel as rp
from scripts import add_lmfdb_abstract_rows as add

N = rp.NULL


class AddRowsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.data = os.path.join(tmp.name, "data.txt")
        rp.write_data(self.data, "|".join(rp.ABSTRACT_COLUMNS),
                      "text|integer|integer|integer|smallint",
                      [["1.1", "0", "0", "0", "0"], ["2000.963", N, N, N, N],
                       ["2005.2", "3", "3", "3", "0"]])

    def run_script(self, labels, *options):
        with mock.patch.object(add, "fetch_lmfdb_labels", return_value=labels), \
                mock.patch("sys.argv", ["add", "--data-file", self.data, *options]), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            add.main()
        return out.getvalue(), [r[0] for r in rp.read_data(self.data, rp.ABSTRACT_COLUMNS)[2]]

    def test_adds_small_group_labels_in_order(self):
        labels = ["2016.a", "2010.12", "2005.1", "2005.2", "1536.1", "2010.3",
                  "10000.bc", "2005.10"]
        out, rows = self.run_script(labels)
        self.assertEqual(rows, ["1.1", "2000.963", "2005.1", "2005.2", "2005.10",
                                "2010.3", "2010.12"])
        self.assertIn("4 new rows added", out)
        _, _, data = rp.read_data(self.data, rp.ABSTRACT_COLUMNS)
        self.assertEqual(data[3], ["2005.2", "3", "3", "3", "0"])
        self.assertEqual(data[2], ["2005.1", N, N, N, N])

        out, rows2 = self.run_script(labels)
        self.assertEqual(rows2, rows)
        self.assertIn("0 new rows added", out)

    def test_dry_run_and_min_order(self):
        out, rows = self.run_script(["1536.1", "2005.1"], "--dry-run", "--min-order", "1")
        self.assertIn("2 new rows would be added", out)
        self.assertEqual(rows, ["1.1", "2000.963", "2005.2"])
        _, rows = self.run_script(["1536.1", "2005.1"], "--min-order", "1")
        self.assertEqual(rows, ["1.1", "1536.1", "2000.963", "2005.1", "2005.2"])


if __name__ == "__main__":
    unittest.main()
