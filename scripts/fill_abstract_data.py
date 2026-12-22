#!/usr/bin/env python3
"""Fill data/abstract/data.txt with the prp b-constants already computed for
transitive groups in data/degree<n>.txt.

In the prp ordering b_M, b_T and b_W depend only on the abstract group, so all
transitive groups nTt with the same abstract group N.i have the same values.
The label N.i of each nTt comes from Magma's IdentifyGroup
(magma/identify_groups.m), so this script needs Magma.

For each abstract group the known values of all its transitive groups are
combined, together with what data.txt already has.  Only unknown cells are
filled: \\N, or a status 4 (b_W unknown) once the status is known.  If two
sources disagree, the group is reported and its row is left as it is, and the
exit code is 1.  The degree files are only read.

Run it again whenever the degree files have new values:

    python3 scripts/fill_abstract_data.py --dry-run     # only report
    python3 scripts/fill_abstract_data.py
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import run_parallel as rp  # noqa: E402

DATA_DIR = os.path.join(rp.REPO_ROOT, "data")
PRP_COLS = rp.ORDERINGS["prp"]["cols"]          # b_M, b_T, b_W, status
ABSTRACT_COLUMNS = ["label", *PRP_COLS]


def read_table(path, columns):
    """Return (header, types, rows) of a file with the given columns."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().splitlines()
    if not lines or lines[0].split("|") != columns:
        raise SystemExit(f"{path}: expected the columns {'|'.join(columns)}")
    rows = [line.split("|") for line in lines[2:] if line.strip()]
    for row in rows:
        if len(row) != len(columns):
            raise SystemExit(f"{path}: wrong number of columns: {'|'.join(row)}")
    return lines[0], lines[1], rows


def combine(sources):
    """Combine lists of cells (b_M, b_T, b_W, status) of one abstract group.

    Returns the combined cells, or None if two sources disagree.
    """
    merged = []
    for k in range(4):
        unknown = {rp.NULL} if k < 3 else {rp.NULL, rp.STATUS_WANG_UNKNOWN}
        values = {cells[k] for cells in sources} - unknown
        if len(values) > 1:
            return None
        merged.append(values.pop() if values else rp.NULL)

    b_M, b_T, b_W, status = merged
    if rp.NULL in (b_M, b_T):
        return merged
    if b_W != rp.NULL:
        # b_W is known, so it fixes the status
        expected = rp.b_values(int(b_M), int(b_T), int(b_W), int(b_W))
        return expected if status in (rp.NULL, expected[3]) else None
    if status == rp.NULL:
        merged[3] = rp.STATUS_WANG_UNKNOWN
    return merged


def identify_groups(n, indices, magma="magma"):
    """Return {i: "N.k"} for the groups TransitiveGroup(n, i) in the range of
    data.txt, using Magma."""
    with tempfile.TemporaryDirectory() as tmp:
        idxfile = os.path.join(tmp, "idx.txt")
        with open(idxfile, "w") as f:
            f.write("\n".join(map(str, sorted(indices))))
        proc = subprocess.run([magma, "-b", f"n:={n}", f"idxfile:={idxfile}",
                               "identify_groups.m"],
                              cwd=rp.MAGMA_DIR, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = proc.stdout.splitlines()
    if "done" not in lines:
        raise SystemExit(f"Magma failed in degree {n}:\n" + "\n".join(lines[-15:]))
    found = (re.fullmatch(r"(\d+)\|(\d+\.\d+)", line) for line in lines)
    return {int(m[1]): m[2] for m in found if m}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-dir", default=DATA_DIR,
                    help="folder with the degree files and abstract/ (default: data)")
    ap.add_argument("--degrees", default="1-47", help="e.g. 12, 1-10 or 8,24 (default: 1-47)")
    ap.add_argument("--magma", default="magma", help="Magma executable")
    ap.add_argument("--dry-run", action="store_true",
                    help="report what would change, without writing data.txt")
    args = ap.parse_args()

    abstract_file = os.path.join(args.data_dir, "abstract", "data.txt")

    # abstract label -> [(transitive label, prp cells)], computed rows only
    sources = defaultdict(list)
    offsets = [rp.COLUMNS.index(c) for c in PRP_COLS]
    for n in rp.parse_degrees(args.degrees):
        _, _, rows = rp.read_data(os.path.join(args.data_dir, f"degree{n}.txt"))
        computed = {rp.label_index(row[0]): [row[k] for k in offsets]
                    for row in rows if row[offsets[0]] != rp.NULL}
        if not computed:
            continue
        labels = identify_groups(n, computed, args.magma)
        print(f"degree {n}: identified {len(labels)} groups", flush=True)
        for i, label in labels.items():
            sources[label].append((f"{n}T{i}", computed[i]))

    with rp.data_lock(abstract_file):
        header, types, rows = read_table(abstract_file, ABSTRACT_COLUMNS)
        missing = set(sources) - {row[0] for row in rows}
        if missing:
            raise SystemExit(f"{abstract_file}: no row for {', '.join(sorted(missing)[:5])}")

        changed = conflicts = 0
        for row in rows:
            found = sources.get(row[0])
            if not found:
                continue
            new = combine([row[1:]] + [cells for _, cells in found])
            if new is None:
                conflicts += 1
                print(f"[CONFLICT] {row[0]}: data.txt has {'/'.join(row[1:])}; " +
                      ", ".join(f"{label} has {'/'.join(cells)}" for label, cells in found))
            elif new != row[1:]:
                changed += 1
                row[1:] = new
        if changed and not args.dry_run:
            rp.write_data(abstract_file, header, types, rows)

    computed = [row for row in rows if row[1] != rp.NULL]
    unresolved = sum(row[3] == rp.NULL for row in computed)
    print(f"{changed} rows {'would be ' if args.dry_run else ''}filled or updated, "
          f"{conflicts} conflicts")
    print(f"{len(computed)} of {len(rows)} abstract groups have b_M and b_T; "
          f"b_W is unknown for {unresolved} of these")
    return 1 if conflicts else 0


if __name__ == "__main__":
    sys.exit(main())
