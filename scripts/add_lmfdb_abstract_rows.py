#!/usr/bin/env python3
"""Add a row to data/abstract/data.txt for every abstract group in the LMFDB
(db.gps_groups) that has a SmallGroups label n.i and is not in the file yet.

Groups that are not in the small groups database have labels such as 2016.a
in the LMFDB, and are left out.  By default only groups of order above 2000
are added, since the orders up to 2000 that data.txt leaves out (those above
500 divisible by 128) were left out on purpose; --min-order changes this.

New rows have every b column \\N, and run_parallel.py --abstract computes them.
Rows already in the file are never changed, and the file stays sorted by
order and then by SmallGroup id.

    python3 scripts/add_lmfdb_abstract_rows.py --dry-run
    python3 scripts/add_lmfdb_abstract_rows.py

Instead of asking the LMFDB, --labels-file reads the labels from a file, one
per line.  The LMFDB access is isolated in fetch_lmfdb_labels().
"""

import argparse
import os
import re
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import run_parallel as rp  # noqa: E402

DATA_FILE = os.path.join(rp.REPO_ROOT, "data", "abstract", "data.txt")
SMALL_GROUP_LABEL = re.compile(r"([1-9][0-9]*)\.([1-9][0-9]*)")


def fetch_lmfdb_labels(min_order):
    """Labels n.i of the groups in db.gps_groups of order >= min_order."""

    # Use "from lmf" if using lmfdb-lite, otherwise "from lmfdb" if using full lmfdb
    from lmf import db                       # lazy: only needed for a real run

    # labels such as 2016.a are dropped afterwards, by small_group_labels
    return db.gps_groups.search({"order": {"$gte": min_order}}, projection="label")


def small_group_labels(labels, min_order):
    """The labels of the form n.i with n >= min_order, as sorted (n, i)."""
    keys = set()
    for label in labels:
        m = SMALL_GROUP_LABEL.fullmatch(label.strip())
        if m and int(m[1]) >= min_order:
            keys.add((int(m[1]), int(m[2])))
    return sorted(keys)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-file", default=DATA_FILE)
    ap.add_argument("--min-order", type=int, default=2001,
                    help="only add groups of at least this order (default 2001)")
    ap.add_argument("--labels-file", default=None,
                    help="read the labels from this file instead of the LMFDB")
    ap.add_argument("--dry-run", action="store_true",
                    help="report what would be added, without writing")
    args = ap.parse_args()

    if args.labels_file:
        with open(args.labels_file, encoding="utf-8") as f:
            labels = f.read().split()
    else:
        labels = fetch_lmfdb_labels(args.min_order)
    found = small_group_labels(labels, args.min_order)

    with rp.data_lock(args.data_file):
        header, types, rows = rp.read_data(args.data_file, rp.ABSTRACT_COLUMNS)
        present = {row[0] for row in rows}
        new = [[f"{n}.{i}"] + [rp.NULL] * 4 for n, i in found
               if f"{n}.{i}" not in present]
        if new and not args.dry_run:
            rows = sorted(rows + new,
                          key=lambda row: tuple(map(int, row[0].split("."))))
            rp.write_data(args.data_file, header, types, rows)

    by_order = Counter(int(row[0].split(".")[0]) for row in new)
    print(f"{len(found)} groups of order >= {args.min_order} with a small group "
          f"label; {len(found) - len(new)} already in the file")
    print(f"{len(new)} new rows{' would be' if args.dry_run else ''} added, "
          f"in {len(by_order)} orders")
    if by_order:
        top = ", ".join(f"{n} ({c})" for n, c in by_order.most_common(10))
        print(f"most new groups: {top}; largest order {max(by_order)}")


if __name__ == "__main__":
    main()
