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

    def test_adds_every_label_in_order(self):
        labels = ["2016.b", "2010.12", "2005.1", "2005.2", "1536.1", "2016.a",
                  "2016.ba", "2016.z", "10000.bc", "2005.10", "1.1", "Weird"]
        out, rows = self.run_script(labels)
        self.assertEqual(rows, ["1.1", "1536.1", "2000.963", "2005.1", "2005.2",
                                "2005.10", "2010.12", "2016.a", "2016.b", "2016.z",
                                "2016.ba", "10000.bc"])
        self.assertIn("9 new rows added: 4 with a small group label", out)
        self.assertIn("skipped 1 labels of another form, e.g. Weird", out)
        _, _, data = rp.read_data(self.data, rp.ABSTRACT_COLUMNS)
        self.assertEqual(data[4], ["2005.2", "3", "3", "3", "0"])
        self.assertEqual(data[3], ["2005.1", N, N, N, N])

        out, rows2 = self.run_script(labels)
        self.assertEqual(rows2, rows)
        self.assertIn("0 new rows added", out)

    def test_dry_run_and_options(self):
        labels = ["1536.1", "2005.1", "2016.a"]
        out, rows = self.run_script(labels, "--dry-run")
        self.assertIn("3 new rows would be added", out)
        self.assertEqual(rows, ["1.1", "2000.963", "2005.2"])
        _, rows = self.run_script(labels, "--min-order", "2001", "--small-group-labels-only")
        self.assertEqual(rows, ["1.1", "2000.963", "2005.1", "2005.2"])


class LabelKeyTests(unittest.TestCase):
    def test_key(self):
        self.assertTrue(rp.is_small_group_label("96.3"))
        self.assertFalse(rp.is_small_group_label("2016.a"))
        labels = ["10.2", "2.1", "10.ab", "10.b", "10.10", "10.z"]
        self.assertEqual(sorted(labels, key=rp.abstract_label_key),
                         ["2.1", "10.2", "10.10", "10.b", "10.z", "10.ab"])


if __name__ == "__main__":
    unittest.main()
