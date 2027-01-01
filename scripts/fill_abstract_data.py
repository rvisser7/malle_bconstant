#!/usr/bin/env python3
"""Fill data/abstract/data.txt with the prp b-constants already computed for
transitive groups in data/degree<n>.txt, and (--fill transitive) the other
way round: the degree files from data.txt.

In the prp ordering b_M, b_T and b_W depend only on the abstract group, so all
transitive groups nTt with the same abstract group have the same values.  The
abstract group of each nTt comes from one of two places (--labels):

  lmfdb  (default) the column abstract_label of the LMFDB table gps_transitive,
         read with lmfdb-lite (from lmf import db) or the lmfdb package.  It
         includes groups that are not in the small groups database, with
         labels such as 177843714048000.a (17T9).
  magma  Magma's IdentifyGroup (magma/identify_groups.m), for the groups of
         order at most 2000 in data.txt only.
  both   both of them; a transitive group whose two labels disagree is
         reported and not used.

For each abstract group the known values of all its transitive groups are
combined, together with what data.txt already has.  Only unknown cells are
filled: \\N, or a status 4 (b_W unknown) once the status is known.  If two
sources disagree, the group is reported and its row is left as it is, and the
exit code is 1.

--fill says which files are written:

  abstract    (default) only data.txt; the degree files are only read.
  transitive  only the degree files: each transitive group gets the combined
              values of its abstract group, i.e. from data.txt (e.g. values
              computed with run_parallel.py --abstract) and from the other
              transitive groups with the same abstract group.  Each degree
              file is changed under its lock, so this is safe while
              run_parallel.py is running.
  both        both.

Run it again whenever the degree files have new values:

    python3 scripts/fill_abstract_data.py --dry-run     # only report
    python3 scripts/fill_abstract_data.py
    python3 scripts/fill_abstract_data.py --labels both
    python3 scripts/fill_abstract_data.py --fill transitive --dry-run

Abstract groups that have no row in data.txt are reported and left out:
scripts/add_lmfdb_abstract_rows.py adds the rows of all LMFDB groups.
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


def lmfdb_abstract_labels(n):
    """Return {i: abstract label} for the transitive groups nTi in the LMFDB."""
    try:
        from lmf import db                     # lmfdb-lite
    except ImportError:
        from lmfdb import db                   # the full lmfdb
    rows = db.gps_transitive.search({"n": n}, projection=["label", "abstract_label"])
    return {rp.label_index(r["label"]): r["abstract_label"]
            for r in rows if r.get("abstract_label")}


def fill_degree_file(path, updates, dry_run):
    """Fill the prp cells of the rows {index: cells} of one degree file,
    under its lock and against its current contents (run_parallel.py may be
    writing to it). Returns (rows changed, rows left alone because they now
    disagree)."""
    offsets = [rp.COLUMNS.index(c) for c in PRP_COLS]
    changed = conflicts = 0
    with rp.data_lock(path):
        header, types, rows = rp.read_data(path)
        for row in rows:
            cells = updates.get(rp.label_index(row[0]))
            if cells is None:
                continue
            old = [row[k] for k in offsets]
            new = combine([old, cells])
            if new is None:
                conflicts += 1
                print(f"[CONFLICT] {row[0]}: {path} has {'/'.join(old)}, "
                      f"its abstract group {'/'.join(cells)}; not changed")
            elif new != old:
                changed += 1
                for k, v in zip(offsets, new):
                    row[k] = v
        if changed and not dry_run:
            rp.write_data(path, header, types, rows)
    return changed, conflicts


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-dir", default=DATA_DIR,
                    help="folder with the degree files and abstract/ (default: data)")
    ap.add_argument("--degrees", default="1-47", help="e.g. 12, 1-10 or 8,24 (default: 1-47)")
    ap.add_argument("--labels", choices=["lmfdb", "magma", "both"], default="lmfdb",
                    help="where the abstract group of each nTt comes from (default: lmfdb)")
    ap.add_argument("--fill", choices=["abstract", "transitive", "both"], default="abstract",
                    help="which files to fill: data/abstract/data.txt from the "
                         "degree files (default), the degree files from "
                         "data.txt and from each other, or both")
    ap.add_argument("--magma", default="magma", help="Magma executable")
    ap.add_argument("--dry-run", action="store_true",
                    help="report what would change, without writing any file")
    args = ap.parse_args()
    fill_abstract = args.fill in ("abstract", "both")
    fill_transitive = args.fill in ("transitive", "both")

    abstract_file = os.path.join(args.data_dir, "abstract", "data.txt")

    # abstract label -> [(transitive label, prp cells)], computed rows only
    sources = defaultdict(list)
    # abstract label -> [(degree, index)], every row (for --fill transitive)
    members = defaultdict(list)
    label_conflicts = 0
    offsets = [rp.COLUMNS.index(c) for c in PRP_COLS]
    for n in rp.parse_degrees(args.degrees):
        _, _, rows = rp.read_data(os.path.join(args.data_dir, f"degree{n}.txt"))
        cells = {rp.label_index(row[0]): [row[k] for k in offsets] for row in rows}
        computed = {i for i, c in cells.items() if c[0] != rp.NULL}
        # To fill the degree files the rows not yet computed need labels too.
        wanted = set(cells) if fill_transitive else computed
        if not wanted:
            continue
        from_lmfdb = lmfdb_abstract_labels(n) if args.labels != "magma" else {}
        from_magma = (identify_groups(n, wanted, args.magma)
                      if args.labels != "lmfdb" else {})
        n_found = n_all = 0
        for i in sorted(wanted):
            label = from_lmfdb.get(i, from_magma.get(i))
            if label is None:
                continue
            if i in from_magma and from_magma[i] != label:
                label_conflicts += 1
                print(f"[LABEL CONFLICT] {n}T{i}: LMFDB says {label}, "
                      f"Magma says {from_magma[i]}; not used")
                continue
            members[label].append((n, i))
            n_all += 1
            if i in computed:
                sources[label].append((f"{n}T{i}", cells[i]))
                n_found += 1
        print(f"degree {n}: abstract group known for {n_found} of the "
              f"{len(computed)} computed groups"
              + (f" ({n_all} of all {len(cells)})" if fill_transitive else ""),
              flush=True)

    # The combined values of each abstract group: its row in data.txt and
    # all of its computed transitive groups. None if they disagree.
    merged = {}
    with rp.data_lock(abstract_file):
        header, types, rows = read_table(abstract_file, ABSTRACT_COLUMNS)
        missing = sorted(set(sources) - {row[0] for row in rows},
                         key=rp.abstract_label_key)
        if missing and fill_abstract:
            print(f"[warn] {len(missing)} abstract groups have no row in "
                  f"{abstract_file} and are left out, e.g. {', '.join(missing[:5])}; "
                  f"scripts/add_lmfdb_abstract_rows.py adds them")

        changed = conflicts = 0
        for row in rows:
            found = sources.get(row[0], [])
            if not found and not (fill_transitive and row[0] in members):
                continue
            new = combine([row[1:]] + [cells for _, cells in found])
            merged[row[0]] = new
            if new is None:
                conflicts += 1
                print(f"[CONFLICT] {row[0]}: data.txt has {'/'.join(row[1:])}; " +
                      ", ".join(f"{label} has {'/'.join(cells)}" for label, cells in found))
            elif new != row[1:] and fill_abstract:
                changed += 1
                row[1:] = new
        if changed and not args.dry_run:
            rp.write_data(abstract_file, header, types, rows)
    for label in missing:
        merged[label] = combine([cells for _, cells in sources[label]])
        if merged[label] is None:
            conflicts += 1
            print(f"[CONFLICT] {label}: " + ", ".join(
                f"{t} has {'/'.join(cells)}" for t, cells in sources[label]))

    would = "would be " if args.dry_run else ""
    if fill_abstract:
        computed = [row for row in rows if row[1] != rp.NULL]
        unresolved = sum(row[3] == rp.NULL for row in computed)
        print(f"data.txt: {changed} rows {would}filled or updated")
        print(f"{len(computed)} of {len(rows)} abstract groups have b_M and b_T; "
              f"b_W is unknown for {unresolved} of these")

    t_changed = t_conflicts = 0
    if fill_transitive:
        by_degree = defaultdict(dict)
        for label, where in members.items():
            cells = merged.get(label)
            if cells is None or cells[0] == rp.NULL:
                continue
            for n, i in where:
                by_degree[n][i] = cells
        for n in sorted(by_degree):
            c, k = fill_degree_file(os.path.join(args.data_dir, f"degree{n}.txt"),
                                    by_degree[n], args.dry_run)
            t_changed += c
            t_conflicts += k
            if c or k:
                print(f"degree {n}: {c} rows {would}filled or updated"
                      + (f", {k} conflicts" if k else ""), flush=True)
        print(f"degree files: {t_changed} rows {would}filled or updated")

    print(f"{conflicts + t_conflicts} conflicts" +
          (f", {label_conflicts} label conflicts" if args.labels == "both" else ""))
    return 1 if conflicts or t_conflicts or label_conflicts else 0


if __name__ == "__main__":
    sys.exit(main())
