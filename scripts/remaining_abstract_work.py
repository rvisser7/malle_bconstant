#!/usr/bin/env python3
"""Report how many abstract groups in data/abstract/data.txt still need their
prp b-constants computed, by group order.

Like scripts/remaining_work.py for the degree files, it counts the \\N entries
in each column. The number of groups still to compute is the malle_b_prp
column; malle_wang_b_prp can also be \\N as a final result (b_W undetermined,
status 3 or 4), so its count may be larger.

The "no SG" column counts the groups still to compute whose label, such as
2888.m, is not a SmallGroup label: run_parallel.py --abstract computes these
only with --lmfdb-perms, from the LMFDB's permutation representation.

By default the orders are grouped in bands (orders up to 2000 in steps of
100, larger orders by their number of digits); --per-order gives one line
per order.

    python3 scripts/remaining_abstract_work.py
    python3 scripts/remaining_abstract_work.py --per-order --pending-only --max-order 2000
"""

import argparse
import os
from collections import defaultdict

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_FILE = os.path.join(REPO_ROOT, "data", "abstract", "data.txt")
COLUMNS = ["label", "malle_b_prp", "malle_turkelli_b_prp", "malle_wang_b_prp",
           "malle_b_status_prp"]
VALUE_COLS = COLUMNS[1:4]
NULL = r"\N"


def order_band(n):
    """(sort key, name) of the band that order n is reported in: orders up to
    2000 in steps of 100, then 2001-9999, 10^4-10^5, ..., and all orders of
    10^20 or more together."""
    if n <= 2000:
        lo = (n - 1) // 100 * 100 + 1
        return lo, f"{lo}-{lo + 99}"
    if n < 10 ** 4:
        return 2001, "2001-9999"
    k = len(str(n)) - 1
    if k >= 20:
        return 10 ** 20, ">= 10^20"
    return 10 ** k, f"10^{k}-10^{k + 1}"


def count_file(path, key):
    """{key(order): counts}, where counts has the number of rows ('groups'),
    the \\N count of each value column, and 'nosg', the groups still to
    compute that have no SmallGroup label."""
    out = defaultdict(lambda: dict.fromkeys(["groups", "nosg", *VALUE_COLS], 0))
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    if lines[0] != "|".join(COLUMNS):
        raise ValueError(f"{path}: expected the header {'|'.join(COLUMNS)}")
    for ln in lines[2:]:                       # skip header + types lines
        if ln.strip() == "":
            continue
        cells = ln.split("|")
        if len(cells) != len(COLUMNS):
            raise ValueError(f"{path}: row has {len(cells)} cols, expected "
                             f"{len(COLUMNS)}: {ln!r}")
        order, ident = cells[0].split(".", 1)
        c = out[key(int(order))]
        c["groups"] += 1
        for col, v in zip(COLUMNS[1:4], cells[1:4]):
            if v == NULL:
                c[col] += 1
        if cells[1] == NULL and not ident.isdigit():
            c["nosg"] += 1
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-file", default=DATA_FILE,
                    help="the abstract groups data file "
                         "(default: the repo's data/abstract/data.txt)")
    ap.add_argument("--per-order", action="store_true",
                    help="one line per group order instead of per band of orders")
    ap.add_argument("--min-order", type=int, default=1)
    ap.add_argument("--max-order", type=int, default=None)
    ap.add_argument("--pending-only", action="store_true",
                    help="show only orders (or bands) with work remaining")
    args = ap.parse_args()

    def key(n):
        if not args.min_order <= n <= (args.max_order or n):
            return None
        return (n, str(n)) if args.per_order else order_band(n)

    counts = count_file(args.data_file, key)
    counts.pop(None, None)

    w = 9
    label_w = max([6] + [len(k[1]) for k in counts]) + 2

    def fmt(name, c):
        return (f"{name:>{label_w}}{c['groups']:>{w}} | "
                + "".join(f"{c[col]:>{w}}" for col in VALUE_COLS)
                + f" | {c['nosg']:>{w}}")

    print(f"Remaining \\N entries per prp b-constant column in "
          f"{os.path.abspath(args.data_file)}\n")
    head = f"{'order' if args.per_order else 'orders':>{label_w}}{'groups':>{w}} | "
    head += "".join(f"{s:>{w}}" for s in ["malle", "turk", "wang"]) + f" | {'no SG':>{w}}"
    print(head)
    print("-" * len(head))
    total = dict.fromkeys(["groups", "nosg", *VALUE_COLS], 0)
    for k in sorted(counts):
        c = counts[k]
        for col in total:
            total[col] += c[col]
        pending = any(c[col] for col in VALUE_COLS)
        if args.pending_only and not pending:
            continue
        print(fmt(k[1], c) + ("" if pending else "   (complete)"))
    print("-" * len(head))
    print(fmt("TOTAL", total))

    todo, nosg = total["malle_b_prp"], total["nosg"]
    print(f"\nGroups still to compute: {todo} of {total['groups']} "
          f"({total['groups'] - todo} done), of which {nosg} have no SmallGroup "
          f"label (only computable with run_parallel.py --abstract --lmfdb-perms).")
    print(f"Groups computed but with b_W still \\N (status 3 or 4, see "
          f"--retry-unresolved): {total['malle_wang_b_prp'] - todo}.")


if __name__ == "__main__":
    main()
