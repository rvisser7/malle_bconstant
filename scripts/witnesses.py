#!/usr/bin/env python3
"""
witnesses.py  --  compare verified witness fields with the data files.

Reads data/witnesses/verified_<ordering>.txt, written by
magma/verify_witnesses_<ordering>.m (see data/witnesses/README.md), and
classifies every witness against the stored row for its label:

  no-gain    b_witness <= b_M: proves nothing new.
  consistent b_W is stored exactly and b_witness <= b_W.
  settles    b_W is unknown and b_witness = b_T, so b_W = b_T (but see
             CONFLICT for status 3).
  raises     b_W is unknown and b_M < b_witness < b_T: the lower bound goes
             up, but whether the bracket now closes needs the upper bound,
             which the data files do not store -- recompute the row.
  CONFLICT   b_witness exceeds a stored exact b_W or b_T, or the witness's
             b_M / b_T disagree with the stored ones, or the row has status 3
             (which proves b_W < b_T strictly, even when b_W itself is null)
             and b_witness = b_T.  Something is wrong, either in the data or
             in the code: investigate.
  ERROR      the Magma verification itself failed for this witness.

Before classifying, every candidate in witnesses.txt offered for the ordering
is matched against verified_<ordering>.txt by (label, polynomial):

  PENDING    offered, but neither verified nor recorded as an ERROR: run
             magma/verify_witnesses_<ordering>.m.
  OLD-CODE   verified, but by code with a different fingerprint than the
             file's latest run (or before fingerprints existed).  Reported
             only; rerun the verifier with refresh_stale:=1 to refresh.

Exit status: 1 if there is any CONFLICT; otherwise 2 if anything is
PENDING, ERROR or MISSING (the audit is incomplete); otherwise 0.

    python3 scripts/witnesses.py --ordering prp
    python3 scripts/witnesses.py --ordering prp --apply
    python3 scripts/witnesses.py --ordering prp --write-labels raise.txt
    python3 run_parallel.py --ordering prp --retry-unresolved --labels-file raise.txt

--apply writes only the "settles" rows (b_W := b_T, status 1, or 0 if
b_M = b_T), and writes nothing at all if there is any CONFLICT.
"""

from contextlib import ExitStack
import os
import sys
import argparse
from collections import defaultdict

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_ROOT)
from run_parallel import (COLUMNS, NULL, ORDERINGS, read_data,  # noqa: E402
                          data_lock, write_data, b_values, load_witnesses,
                          _iter_logical_lines, _parse_witness_coeffs)

WITNESS_DIR = os.path.join(REPO_ROOT, "data", "witnesses")


def verified_path(ordering, witness_dir=WITNESS_DIR):
    return os.path.join(witness_dir, f"verified_{ordering}.txt")


def _poly_key(text):
    """Canonical key of a coefficient vector, or None if it does not parse."""
    try:
        return _parse_witness_coeffs(text.strip())
    except ValueError:
        return None


def offered_candidates(ordering, witness_dir=WITNESS_DIR):
    """[(label, poly_key, lineno)] for every witnesses.txt row offered to this
    ordering ("both" included).  poly_key is None for a malformed vector."""
    path = os.path.join(witness_dir, "witnesses.txt")
    out = []
    if not os.path.exists(path):
        return out
    with open(path, encoding="utf-8") as fh:
        for lineno, raw in enumerate(fh, 1):
            ln = raw.strip()
            if not ln or ln.startswith("#") or ln.startswith("label|"):
                continue
            parts = [x.strip() for x in raw.rstrip("\n").split("|", 4)]
            if len(parts) < 3 or parts[1] not in ("both", ordering):
                continue
            out.append((parts[0], _poly_key(parts[2]), lineno))
    return out


def audit(ordering, witness_dir=WITNESS_DIR):
    """Match the candidates against the verified file.

    Returns a dict with
      pending:  [(label, lineno)] offered but with no result row at all;
      old_code: sorted labels whose (offered) result was produced by code
                with another fingerprint than the file's latest run;
      fingerprint: the latest run's fingerprint, or None (legacy file).
    """
    cands = offered_candidates(ordering, witness_dir)
    path = verified_path(ordering, witness_dir)
    done, err_keys, err_labels, rowfp = set(), set(), set(), {}
    header_fp = None
    if os.path.exists(path):
        for raw, complete in _iter_logical_lines(path):
            if not complete:
                continue
            ln = raw.strip()
            if ln.startswith("# verifier "):
                header_fp = ln[len("# verifier "):].strip()
                continue
            if not ln or ln.startswith("#") or ln.startswith("label|"):
                continue
            parts = ln.split("|")
            if len(parts) >= 2 and parts[1] == "ERROR":
                if len(parts) >= 4:
                    err_keys.add((parts[0], _poly_key(parts[3])))
                else:
                    err_labels.add(parts[0])        # legacy: no polynomial
                continue
            if len(parts) < 8:
                continue
            key = (parts[0], _poly_key(parts[7]))
            done.add(key)
            rowfp[key] = parts[8] if len(parts) >= 9 else None
    pending, old_code = [], set()
    for label, key, lineno in cands:
        k = (label, key)
        if k in done:
            if header_fp is None or rowfp.get(k) != header_fp:
                old_code.add(label)
        elif k not in err_keys and label not in err_labels:
            pending.append((label, lineno))
    return {"pending": pending, "old_code": sorted(old_code),
            "fingerprint": header_fp}


def classify(stored, w):
    """stored = (b_M, b_T, wang, status) strings from the data file;
    w = (b_witness, b_M, b_T, identification_exact, source).  Returns (verdict, detail)."""
    bw, wbM, wbT, _, _ = w
    sM, sT, sW, sStatus = stored
    if sM == NULL or sT == NULL:
        return "not-computed", "row has no b_M/b_T yet"
    sM, sT = int(sM), int(sT)
    if (wbM, wbT) != (sM, sT):
        return "CONFLICT", (f"witness Galois group gives b_M={wbM}, b_T={wbT}; "
                            f"data file has b_M={sM}, b_T={sT}")
    if bw > sT:
        return "CONFLICT", f"b_witness={bw} > b_T={sT}"
    if bw <= sM:
        return "no-gain", f"b_witness={bw} <= b_M={sM}"
    if sW != NULL:
        if bw > int(sW):
            return "CONFLICT", f"b_witness={bw} > stored b_W={sW}"
        return "consistent", f"b_witness={bw} <= stored b_W={sW}"
    if bw == sT:
        if sStatus == "3":
            # Status 3 is set from the bracket [L, U] with U < b_T, so it
            # proves b_M < b_W < b_T even though b_W was not pinned down.
            return "CONFLICT", (f"b_witness={bw} = b_T, but the stored status 3 "
                                f"proves b_W < b_T")
        return "settles", f"b_W = b_T = {sT}"
    return "raises", f"b_W >= {bw} (b_M={sM}, b_T={sT}); recompute to close"


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--ordering", choices=sorted(ORDERINGS), required=True)
    ap.add_argument("--data-dir", default=os.path.join(REPO_ROOT, "data"))
    ap.add_argument("--witness-dir", default=WITNESS_DIR)
    ap.add_argument("--apply", action="store_true",
                    help="write b_W = b_T for every 'settles' row")
    ap.add_argument("--write-labels", default=None, metavar="PATH",
                    help="write the 'raises' labels to PATH, one per line, for "
                         "run_parallel.py --retry-unresolved --labels-file")
    args = ap.parse_args()

    cfg = ORDERINGS[args.ordering]
    offs = [COLUMNS.index(c) for c in cfg["cols"]]
    best, errors = load_witnesses(verified_path(args.ordering, args.witness_dir))
    report = audit(args.ordering, args.witness_dir)
    if not best and not errors and not report["pending"]:
        print(f"No verified witnesses for the {args.ordering} ordering "
              f"(run magma/verify_witnesses_{args.ordering}.m first).")
        return

    by_degree = defaultdict(list)
    for label in set(best) | set(errors):
        by_degree[int(label.split("T", 1)[0])].append(label)

    # Acquire in degree order and retain the locks through the conflict
    # check and the write. Never re-lock a file already held by this process.
    with ExitStack() as locks:
        process(args, offs, best, errors, by_degree, locks, report)


def process(args, offs, best, errors, by_degree, locks, report=None):
    tally = defaultdict(int)
    if report is not None:
        for label, lineno in report["pending"]:
            print(f"[PENDING  ] {label}: witnesses.txt line {lineno} has no result "
                  f"in verified_{args.ordering}.txt")
            tally["PENDING"] += 1
        if report["old_code"]:
            print(f"[OLD-CODE ] {len(report['old_code'])} result(s) verified by other "
                  f"code than the latest run: {' '.join(report['old_code'])}")
            tally["old-code"] = len(report["old_code"])
    raise_labels = []
    pending = []
    for n in sorted(by_degree):
        path = os.path.join(args.data_dir, f"degree{n}.txt")
        if not os.path.exists(path):
            for label in by_degree[n]:
                print(f"[MISSING ] {label}: {path} not found")
                tally["missing"] += 1
            continue
        if args.apply:
            locks.enter_context(data_lock(path))
        header, types, rows = read_data(path)
        idx = {r[0]: r for r in rows}
        changed = False
        for label in sorted(by_degree[n], key=lambda s: int(s.split("T", 1)[1])):
            for msg in errors.get(label, []):
                print(f"[ERROR   ] {label}: {msg}")
                tally["ERROR"] += 1
            if label not in best:
                continue
            row = idx.get(label)
            if row is None:
                print(f"[MISSING ] {label}: no such row in {path}")
                tally["missing"] += 1
                continue
            stored = [row[o] for o in offs]
            verdict, detail = classify(stored, best[label])
            tally[verdict] += 1
            print(f"[{verdict:<9}] {label} ({best[label][4]}): {detail}")
            if verdict == "raises":
                raise_labels.append(label)
            if verdict == "settles" and args.apply:
                bM, bT = int(stored[0]), int(stored[1])
                for off, value in zip(offs, b_values(bM, bT, bT, bT)):
                    row[off] = value
                changed = True
        if changed:
            pending.append((path, header, types, rows))

    if args.write_labels is not None:
        with open(args.write_labels, "w", encoding="utf-8") as fh:
            fh.write("".join(f"{lab}\n" for lab in raise_labels))
        print(f"\nWrote {len(raise_labels)} label(s) to {args.write_labels}")

    if args.apply:
        if tally.get("CONFLICT"):
            print("\n--apply: NOTHING written, because there are conflicts. "
                  "Resolve them first.")
        else:
            for item in pending:
                write_data(*item)
            print(f"\n--apply: wrote {tally.get('settles', 0)} row(s) in "
                  f"{len(pending)} file(s).")

    print("\n" + ", ".join(f"{k}: {v}" for k, v in sorted(tally.items())))
    if tally.get("CONFLICT"):
        sys.exit(1)
    if tally.get("PENDING") or tally.get("ERROR") or tally.get("missing"):
        print("Incomplete: some witnesses are pending, failed or have no data row.")
        sys.exit(2)


if __name__ == "__main__":
    main()
