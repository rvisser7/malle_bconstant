#!/usr/bin/env python3
"""
check_against_lmfdb.py  --  Cross-check the generated b-constant data files
against what is already in the LMFDB.

The disc columns are compared with db.gps_transitive.  The prp columns are
invariants of the abstract group, so the LMFDB keeps them in db.gps_groups:
the row for nTt is the one labelled gps_transitive.abstract_label.  There is
no malle_b_prp column there; b_M in the prp ordering is number_divisions - 1.

For every (label, column) cell it classifies the datum as:
  * only in our files   (we have a value, LMFDB has NULL / no such column)
  * only in the LMFDB   (LMFDB has a value, our file has \\N)
  * in both, agreeing
  * in both, DISAGREEING  <-- the critical case; logged loudly + nonzero exit

A cell counts as "present" in a file when it is not \\N, and "present" in the
LMFDB when the column exists and the value is not None.  (\\N in malle_wang_b /
malle_b_status is a legitimate "undetermined" result, so it is treated as
"no concrete value to compare" rather than agreement.)

The LMFDB access is isolated in fetch_lmfdb_degree() and fetch_lmfdb_groups();
everything else is pure and unit-testable without a database connection.
"""

import os
import re
import sys
import glob
import argparse
from dataclasses import dataclass, field

BCOLS = ["malle_b", "malle_turkelli_b", "malle_wang_b", "malle_b_status",
         "malle_b_prp", "malle_turkelli_b_prp", "malle_wang_b_prp",
         "malle_b_status_prp"]
COLUMNS = ["label"] + BCOLS
NULL = r"\N"

DISC_COLS = BCOLS[:4]
# prp column in our files -> the gps_groups column it is compared with
# (malle_b_prp is compared with number_divisions - 1)
PRP_SOURCE = {c: c for c in BCOLS[4:]}
PRP_SOURCE["malle_b_prp"] = "number_divisions"

# Columns for the "LMFDB has it, we don't" example report (Turkelli's / Wang's b,
# in both orderings). Only these columns collect example labels.
TURKELLI_WANG_COLS = ["malle_turkelli_b", "malle_wang_b",
                      "malle_turkelli_b_prp", "malle_wang_b_prp"]


def label_key(label):
    """'12T7' -> (12, 7) for stable numeric sorting across degrees."""
    n, t = label.split("T", 1)
    return (int(n), int(t))


# --------------------------------------------------------------------------
#  Pure helpers (no LMFDB dependency)
# --------------------------------------------------------------------------
def parse_file(path):
    """Return {label: {col: int|None}} for a single malle_b_<n>.txt file."""
    with open(path) as f:
        lines = f.read().split("\n")
    rows = {}
    for ln in lines[2:]:                      # skip header + types lines
        if ln.strip() == "":
            continue
        cells = ln.split("|")
        if len(cells) != len(COLUMNS):
            raise ValueError(f"{path}: row has {len(cells)} cols, expected "
                             f"{len(COLUMNS)}: {ln!r}")
        label = cells[0]
        rows[label] = {c: (None if v == NULL else int(v))
                       for c, v in zip(BCOLS, cells[1:])}
    return rows


def find_files(data_dir, name_pattern):
    """Map degree -> path for every file matching the name pattern."""
    rx = re.compile("^" + re.escape(name_pattern).replace(r"\{n\}", r"(\d+)") + "$")
    out = {}
    for p in sorted(glob.glob(os.path.join(data_dir, "*"))):
        m = rx.match(os.path.basename(p))
        if m:
            out[int(m.group(1))] = p
    return out


@dataclass
class ColStat:
    only_files: int = 0
    only_lmfdb: int = 0
    agree: int = 0
    disagree: list = field(default_factory=list)   # (label, file_val, lmfdb_val)
    only_files_labels: list = field(default_factory=list)  # labels for only_files
    only_lmfdb_labels: list = field(default_factory=list)  # labels for only_lmfdb

    def merge(self, other):
        self.only_files += other.only_files
        self.only_lmfdb += other.only_lmfdb
        self.agree += other.agree
        self.disagree.extend(other.disagree)
        self.only_files_labels.extend(other.only_files_labels)
        self.only_lmfdb_labels.extend(other.only_lmfdb_labels)


def compare_degree(file_rows, lmfdb_rows, collect_for=TURKELLI_WANG_COLS):
    """Compare one degree. file_rows/lmfdb_rows are {label: {col: int|None}}.

    LMFDB rows need only contain the columns that actually exist; a missing key
    is read as None (i.e. LMFDB has no value for that cell).

    For columns in `collect_for`, the labels of "only in LMFDB" cells (LMFDB has
    a value, our file has \\N or no row) are recorded for the example report.
    The labels of "only in our files" cells are recorded for every column.
    """
    collect = set(collect_for)
    stats = {c: ColStat() for c in BCOLS}
    labels_f, labels_l = set(file_rows), set(lmfdb_rows)
    only_f_labels = labels_f - labels_l
    only_l_labels = labels_l - labels_f

    for label in labels_f & labels_l:
        fv, lv = file_rows[label], lmfdb_rows[label]
        for c in BCOLS:
            f, l = fv.get(c), lv.get(c)
            if f is None and l is None:
                continue
            if f is not None and l is None:
                stats[c].only_files += 1
                stats[c].only_files_labels.append(label)
            elif f is None and l is not None:
                stats[c].only_lmfdb += 1
                if c in collect:
                    stats[c].only_lmfdb_labels.append(label)
            elif f == l:
                stats[c].agree += 1
            else:
                stats[c].disagree.append((label, f, l))

    # Cells belonging to labels present on only one side are "only there".
    for label in only_f_labels:
        for c in BCOLS:
            if file_rows[label].get(c) is not None:
                stats[c].only_files += 1
                stats[c].only_files_labels.append(label)
    for label in only_l_labels:
        for c in BCOLS:
            if lmfdb_rows[label].get(c) is not None:
                stats[c].only_lmfdb += 1
                if c in collect:
                    stats[c].only_lmfdb_labels.append(label)

    return stats, only_f_labels, only_l_labels


# --------------------------------------------------------------------------
#  LMFDB access (isolated so the rest stays testable)
# --------------------------------------------------------------------------
def get_table(table_name):
    from lmf import db                      # lazy: only needed for a real run
    return getattr(db, table_name)


def lmfdb_columns(table):
    """The set of column names that actually exist on the table."""
    ct = getattr(table, "col_type", None)
    if isinstance(ct, dict):
        return set(ct)
    cols = set(getattr(table, "search_cols", []) or [])
    cols |= set(getattr(table, "extra_cols", []) or [])
    return cols


def fetch_lmfdb_groups(groups, labels, prp_cols, batch=1000):
    """Return {abstract label: {prp col: value|None}} for those of these
    labels that have a row in gps_groups."""
    labels, rows = sorted(labels), {}
    proj = ["label"] + [PRP_SOURCE[c] for c in prp_cols]
    for k in range(0, len(labels), batch):
        for r in groups.search({"label": {"$in": labels[k:k + batch]}},
                               projection=proj):
            row = {c: r.get(PRP_SOURCE[c]) for c in prp_cols}
            if row.get("malle_b_prp") is not None:
                row["malle_b_prp"] -= 1        # number_divisions - 1
            rows[r["label"]] = row
    return rows


def fetch_lmfdb_degree(table, groups, n, present_bcols, degree_col):
    """Return ({label: {col: value|None}}, labels without a gps_groups row)
    for all groups of degree n."""
    disc_cols = [c for c in present_bcols if c in DISC_COLS]
    prp_cols = [c for c in present_bcols if c in PRP_SOURCE]
    rows, abstract = {}, {}
    for r in table.search({degree_col: n},
                          projection=["label", "abstract_label"] + disc_cols):
        rows[r["label"]] = {c: r.get(c) for c in disc_cols}
        abstract[r["label"]] = r.get("abstract_label")
    group_rows = fetch_lmfdb_groups(
        groups, {a for a in abstract.values() if a is not None}, prp_cols)
    no_group = set()
    for label, a in abstract.items():
        if a in group_rows:
            rows[label].update(group_rows[a])
        else:
            no_group.add(label)
    return rows, no_group


# --------------------------------------------------------------------------
#  Reporting
# --------------------------------------------------------------------------
def print_report(global_stats, only_f_total, only_l_total, present_bcols,
                 log_path, examples=10, no_group=()):
    missing_cols = [c for c in BCOLS if c not in present_bcols]
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    if missing_cols:
        print("Columns not (yet) present in the LMFDB tables -- every value we "
              "have for these is necessarily 'only in files':")
        print("   " + ", ".join(missing_cols))
    if only_f_total:
        print(f"\nGroup labels in our files but absent from the LMFDB table: "
              f"{len(only_f_total)}")
    if only_l_total:
        print(f"Group labels in the LMFDB table but with no file row: "
              f"{len(only_l_total)}")
    if no_group:
        ex = ", ".join(sorted(no_group, key=label_key)[:examples])
        print(f"Transitive groups with no gps_groups row, so no prp values to "
              f"compare with: {len(no_group)}, e.g. {ex}")

    print(f"\n{'column':<22}{'only files':>12}{'only lmfdb':>12}"
          f"{'agree':>10}{'DISAGREE':>10}")
    print("-" * 66)
    total_disagree = 0
    for c in BCOLS:
        s = global_stats[c]
        total_disagree += len(s.disagree)
        print(f"{c:<22}{s.only_files:>12}{s.only_lmfdb:>12}"
              f"{s.agree:>10}{len(s.disagree):>10}")

    # ---- Turkelli's / Wang's b that LMFDB has but we have not computed ------
    combined = set()
    for c in TURKELLI_WANG_COLS:
        combined |= set(global_stats[c].only_lmfdb_labels)
    print("\n" + "-" * 70)
    print("Groups where the LMFDB has Turkelli's or Wang's b but our files do "
          "not:")
    if not combined:
        print("   (none)")
    else:
        ordered = sorted(combined, key=label_key)
        shown = ", ".join(ordered[:examples])
        more = f"  ... (+{len(ordered) - examples} more)" if len(ordered) > examples else ""
        print(f"   {len(ordered)} group(s); first {min(examples, len(ordered))}: "
              f"{shown}{more}")
        # per-column breakdown for context
        for c in TURKELLI_WANG_COLS:
            labs = sorted(set(global_stats[c].only_lmfdb_labels), key=label_key)
            if labs:
                ex = ", ".join(labs[:examples])
                tail = f"  ... (+{len(labs) - examples} more)" if len(labs) > examples else ""
                print(f"     {c:<22} {len(labs):>7}:  {ex}{tail}")

    # ---- values we have that the LMFDB does not -----------------------------
    # (columns the LMFDB does not have at all are already listed at the top)
    print("\n" + "-" * 70)
    print("Groups where our files have a value but the LMFDB does not:")
    found = False
    for c in present_bcols:
        labs = sorted(global_stats[c].only_files_labels, key=label_key)
        if labs:
            found = True
            ex = ", ".join(labs[:examples])
            tail = f"  ... (+{len(labs) - examples} more)" if len(labs) > examples else ""
            print(f"     {c:<22} {len(labs):>7}:  {ex}{tail}")
    if not found:
        print("   (none)")

    if total_disagree == 0:
        print("\nNo disagreements. Every overlapping cell matches. \u2713")
        return 0

    # ---- the critical case -------------------------------------------------
    print("\n" + "!" * 70)
    print(f"!!!  CRITICAL: {total_disagree} cell(s) DISAGREE between files and "
          f"LMFDB  !!!")
    print("!" * 70)
    with open(log_path, "w") as log:
        log.write("column|label|file_value|lmfdb_value\n")
        for c in BCOLS:
            for (label, f, l) in global_stats[c].disagree:
                line = f"{c}|{label}|{f}|{l}"
                print("   MISMATCH  " + line)
                log.write(line + "\n")
    print(f"\nFull mismatch list written to: {log_path}")
    return 1


# --------------------------------------------------------------------------
#  Main
# --------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-dir", default="data")
    ap.add_argument("--name", default="degree{n}.txt",
                    help="data filename pattern, must contain {n}")
    ap.add_argument("--degrees", default=None,
                    help="optional filter, e.g. '1-19,23,25,28'; default: all "
                         "files found")
    ap.add_argument("--table", default="gps_transitive",
                    help="LMFDB table with the disc columns and abstract_label "
                         "(default: gps_transitive)")
    ap.add_argument("--groups-table", default="gps_groups",
                    help="LMFDB table with the prp columns (default: gps_groups)")
    ap.add_argument("--degree-col", default="n",
                    help="column holding the degree in that table (default: n)")
    ap.add_argument("--log", default="bconstant_mismatches.log")
    ap.add_argument("--examples", type=int, default=10,
                    help="how many example labels to show per column for values "
                         "that only the LMFDB or only our files have (default: 10)")
    args = ap.parse_args()

    files = find_files(args.data_dir, args.name)
    if args.degrees:
        wanted = set(parse_degrees(args.degrees))
        files = {n: p for n, p in files.items() if n in wanted}
    if not files:
        print("No data files found.")
        return 0

    table = get_table(args.table)
    groups = get_table(args.groups_table)
    disc_present, prp_present = lmfdb_columns(table), lmfdb_columns(groups)
    present_bcols = ([c for c in DISC_COLS if c in disc_present] +
                     [c for c, src in PRP_SOURCE.items() if src in prp_present])
    print(f"Comparing {len(files)} file(s) against db.{args.table} (disc) and "
          f"db.{args.groups_table} (prp).")
    print(f"b-columns present in LMFDB: {present_bcols or '(none yet)'}")

    global_stats = {c: ColStat() for c in BCOLS}
    only_f_total, only_l_total, no_group = set(), set(), set()

    for n in sorted(files):
        file_rows = parse_file(files[n])
        lmfdb_rows, ng = fetch_lmfdb_degree(table, groups, n, present_bcols,
                                            args.degree_col)
        no_group |= ng
        stats, of, ol = compare_degree(file_rows, lmfdb_rows)
        for c in BCOLS:
            global_stats[c].merge(stats[c])
        only_f_total |= {f"{n}:{x}" for x in of}
        only_l_total |= {f"{n}:{x}" for x in ol}
        nd = sum(len(stats[c].disagree) for c in BCOLS)
        flag = f"  <-- {nd} DISAGREE" if nd else ""
        print(f"  degree {n:>2}: {len(file_rows)} file rows, "
              f"{len(lmfdb_rows)} lmfdb rows{flag}")

    rc = print_report(global_stats, only_f_total, only_l_total,
                      present_bcols, args.log, args.examples, no_group)
    sys.exit(rc)


def parse_degrees(spec):
    spec, _, excl = spec.partition(":")
    excluded = {int(x) for x in excl.split(",") if x.strip()} if excl else set()
    out = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-")
            out.extend(range(int(a), int(b) + 1))
        else:
            out.append(int(part))
    return [d for d in out if d not in excluded]


if __name__ == "__main__":
    main()
