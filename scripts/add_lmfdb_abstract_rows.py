#!/usr/bin/env python3
"""Add a row to data/abstract/data.txt for every abstract group in the LMFDB
(db.gps_groups) that is not in the file yet.

This includes the groups that are not in the small groups database, whose
LMFDB labels look like 2016.a: run_parallel.py --abstract cannot compute
those, so their rows stay \\N for now.  --small-group-labels-only keeps only
labels n.i, and --min-order only groups of at least that order.

New rows have every b column \\N.  Rows already in the file are never
changed, and the file stays sorted by order, with the labels n.i of an order
(by SmallGroup id) before its labels such as n.a, n.b, ..., n.ba (in LMFDB
order).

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
LABEL = re.compile(r"[1-9][0-9]*\.(?:[1-9][0-9]*|[a-z]+)")


def fetch_lmfdb_labels(min_order):
    """Labels of the groups in db.gps_groups of order >= min_order."""
    try:
        from lmf import db                     # lmfdb-lite
    except ImportError:
        from lmfdb import db                   # the full lmfdb
    query = {"order": {"$gte": min_order}} if min_order > 1 else {}
    return db.gps_groups.search(query, projection="label")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-file", default=DATA_FILE)
    ap.add_argument("--min-order", type=int, default=1,
                    help="only add groups of at least this order (default: all)")
    ap.add_argument("--small-group-labels-only", action="store_true",
                    help="only add labels n.i, not labels such as 2016.a")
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

    found, unusual = set(), set()
    for label in labels:
        label = label.strip()
        if not LABEL.fullmatch(label):
            unusual.add(label)
        elif (int(label.split(".")[0]) >= args.min_order
              and not (args.small_group_labels_only and not rp.is_small_group_label(label))):
            found.add(label)

    with rp.data_lock(args.data_file):
        header, types, rows = rp.read_data(args.data_file, rp.ABSTRACT_COLUMNS)
        present = {row[0] for row in rows}
        new = [[label] + [rp.NULL] * 4 for label in found - present]
        if new and not args.dry_run:
            rows = sorted(rows + new, key=lambda row: rp.abstract_label_key(row[0]))
            rp.write_data(args.data_file, header, types, rows)

    n_small = sum(rp.is_small_group_label(row[0]) for row in new)
    print(f"{len(found)} LMFDB groups of order >= {args.min_order}; "
          f"{len(found) - len(new)} already in the file")
    print(f"{len(new)} new rows{' would be' if args.dry_run else ''} added: "
          f"{n_small} with a small group label n.i, {len(new) - n_small} "
          f"with a label such as 2016.a")
    by_order = Counter(int(row[0].split(".")[0]) for row in new)
    if by_order:
        small = sum(c for n, c in by_order.items() if n <= 2000)
        print(f"{small} of the new rows have order at most 2000; largest order "
              f"{max(by_order)}")
    if unusual:
        print(f"skipped {len(unusual)} labels of another form, e.g. "
              f"{', '.join(sorted(unusual)[:5])}")


if __name__ == "__main__":
    main()
