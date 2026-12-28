#!/usr/bin/env python3
"""
run_parallel.py  --  Fill the Malle b-constant columns in the data files by calling
Magma only for the groups still marked \\N.

Pipeline, per degree n:
  1. Read data/degree<n>.txt, find rows whose columns are still \\N.
  2. Hand those group indices to Magma, in parallel chunks.
  3. Merge the computed values back into the data file (atomic write).

Re-running is safe and resumable: only \\N rows are ever recomputed, so an
interrupted run just picks up where it left off.

With --retry-unresolved it also revisits rows that were processed before but
whose b_W column is still \\N, which is what you want after the certificates or
the local tests learn something new. It fills blanks only: a row whose stored
values disagree with the freshly computed ones is reported and left alone.

With --verify it instead recomputes rows that are ALREADY filled in, as if the
data files were empty, and reports every cell where the fresh value disagrees
with what is on disk. Nothing is written in this mode. Use --verify-sample to
spot-check a random subset rather than all 512,614 rows, and --only-status
to restrict either mode to rows with a given stored status, e.g.

    python3 run_parallel.py --ordering prp --verify --only-status 1,2,3

re-checks every row whose bracket was ever moved off b_M or b_T -- the rows
an older, less careful version of the certificates or local tests could have
got wrong.

Mismatches are appended to --mismatch-log as they are found, not at the end of
the run, so an interrupted verify pass still leaves a usable record. Pair that
with --quiet to suppress the per-chunk progress chatter.

Verified witness fields (data/witnesses/verified_<ordering>.txt, see
data/witnesses/README.md) are fed into Magma BEFORE Phase 2, so pairs with
b(pi,phi) <= b_witness need not be tested at all (and b_witness=b_T returns
immediately).  The witness's stored b_M,b_T are checked against fresh Phase 1
before it can prune anything.  The merge step then checks the witness again as
a defence-in-depth consistency check.  --no-witnesses disables all of this.
In --verify mode the witnesses are NOT fed to Magma (unless
--verify-trust-witnesses): the bracket is recomputed from the local tests and
certificates alone and the witness is then checked against its upper bound,
which is the only way a witness that contradicts the local tests can show up.

Exit status: 0 when every requested group produced a result and nothing
conflicted; 1 on a mismatch or conflict; 2 when the run is incomplete (a
Magma ERROR, a failed or timed-out chunk, a missing data file, an unknown
--labels-file label, or a --verify selection that matched nothing).  Fill runs
write every successful result before exiting nonzero.

Each write re-reads the degree file and changes only the cells this run
computed, under an exclusive lock (data/.degree<n>.txt.lock), so a disc run
and a prp run on the same files can safely run at the same time on a
filesystem with working flock. Use one writer where fcntl is unavailable.
A changed block is checked against the original snapshot even with
--force-overwrite. Re-run a conflicting group to use the current data.

With --abstract it works on abstract groups instead, in the prp ordering
only: the file is data/abstract/data.txt, --orders (or --degrees) are group
orders, the groups are SmallGroup(n, i) with labels n.i, and the entry point
is magma/compute_prp_abstract.m.  Everything else works as above, e.g.

    python3 run_parallel.py --abstract --orders 1-100 --phase1-only
    python3 run_parallel.py --abstract --retry-unresolved

With --lmfdb-perms every group to compute is first looked up in the LMFDB
(gps_groups.representations, so lmfdb-lite must be importable). A group with a
"Perm" representation there is built from it, which is usually of much smaller
degree than the regular representation; this is also how groups with labels
such as 2888.m, which are not in the small groups database, get computed.
Together with --verify it checks the stored values against that representation.

    PYTHONPATH=~/sage-extra sage -python run_parallel.py --abstract --lmfdb-perms

--lmfdb-pc does the same with the LMFDB's polycyclic presentations ("PC"),
which also exist for many solvable groups without a permutation
representation there, e.g. 10692.a; Magma then computes with the pc group
itself.  With both flags a group's permutation representation is preferred.

All of the mathematics lives in magma/ -- see magma/README.md. This script
knows only two things about it: how to invoke an entry point, and how to turn
(b_M, b_T, BW_lower, BW_upper) into four column values.
"""

import os
import re
import sys
import ast
import argparse
import datetime
import subprocess
import random
import tempfile
import time
import math
import contextlib
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED

try:                      # POSIX only; on other platforms writes are unlocked
    import fcntl
except ImportError:       # pragma: no cover
    fcntl = None

# --------------------------------------------------------------------------
# File schema  (must match the generator that created the data files)
# --------------------------------------------------------------------------
COLUMNS = [
    "label",
    "malle_b", "malle_turkelli_b", "malle_wang_b", "malle_b_status",
    "malle_b_prp", "malle_turkelli_b_prp", "malle_wang_b_prp", "malle_b_status_prp",
]
# data/abstract/data.txt (--abstract): prp columns only, labels n.i for
# SmallGroup(n, i).  See magma/compute_prp_abstract.m.
ABSTRACT_COLUMNS = ["label", *COLUMNS[5:]]
NULL = r"\N"
STATUS_WANG_UNKNOWN = "4"   # b_T known, b_W not (see b_values)

# Repo layout: this script lives at the repository root; magma/ and data/ are
# subdirectories of it.
REPO_ROOT = os.path.dirname(os.path.abspath(__file__))
MAGMA_DIR = os.path.join(REPO_ROOT, "magma")

# --------------------------------------------------------------------------
# Two orderings, each filling a disjoint block of four columns of the SAME
# data file.  The math (FullCheck) and the b_M/b_W/b_T -> status mapping are
# identical; only the Magma entry point, the target columns, and the
# "already computed" sentinel differ.
#
# The entry points are committed files (magma/compute_disc.m and
# magma/compute_prp.m).  They load the same lib/ modules in the same order and
# differ on exactly one line: which index file they pull in.
#
# Sentinel rule: a row is "done" iff its sentinel column is non-null.  The
# sentinel MUST be a column that is always written once a group is processed.
# That is the b_M column (always an integer); the wang and status columns can
# legitimately be \N, so they would cause endless recompute if used.
#
# Running the two orderings is fully independent: each writes only its own four
# columns and round-trips the rest, so `disc` then `prp` (or vice versa) on the
# same files is safe, in any order, and each resumes on its own sentinel.
# --------------------------------------------------------------------------
ORDERINGS = {
    "disc": {
        "cols":     ("malle_b", "malle_turkelli_b",
                     "malle_wang_b", "malle_b_status"),
        "sentinel": "malle_b",
        "entry":    "compute_disc.m",
    },
    "prp": {
        "cols":     ("malle_b_prp", "malle_turkelli_b_prp",
                     "malle_wang_b_prp", "malle_b_status_prp"),
        "sentinel": "malle_b_prp",
        "entry":    "compute_prp.m",
    },
}


# --------------------------------------------------------------------------
#  >>> THE ONE PLACE THAT ENCODES DATA SEMANTICS <<<
# --------------------------------------------------------------------------
def b_values(b_M, b_T, bw_lower, bw_upper):
    """Map a Magma FullCheck result to the four (b, turkelli_b, wang_b, status)
    column strings.  Identical for both orderings -- only which physical columns
    these land in differs (see ORDERINGS).

    FullCheck gives exact b_M, b_T, and Wang's b as a bracket [L, U] =
    [BW_lower_split, BW_upper_local], with b_M <= L <= U <= b_T.

      * b        = b_M
      * turkelli = b_T
      * wang     = b_W when the bracket collapses (L == U), else \\N
      * status   = relationship code among b_M, b_W, b_T:
              0 : b_M = b_W = b_T
              1 : b_M < b_W = b_T
              2 : b_M = b_W < b_T
              3 : b_M < b_W < b_T
              4 : b_M < b_T, and the comparisons cannot be determined
                  from [L, U] (so b_W is unknown)

    Each comparison is resolved independently; the status is set only when BOTH
    resolve.  This can succeed even when b_W itself is not pinned down -- e.g.
    b_M=1, b_T=5, [L,U]=[2,4] proves b_M < b_W < b_T (status 3) without knowing
    the exact value of b_W.

    Status 4 used to be applied downstream by scripts/set_status_4.py.  It is
    now emitted here, because a stored 4 next to a freshly computed \\N made
    every --retry-unresolved row a CONFLICT and every --verify row a
    MISMATCH.  It is exactly the "neither comparison resolves" case: then
    L < U (else both resolve), so b_W is \\N, and b_M < b_T.  The script is
    still correct, and idempotent, on files written before this change.
    """
    L, U = bw_lower, bw_upper

    wang = str(L) if L == U else NULL          # exact Wang's b, or \N

    # b_M vs b_W  (b_M <= L, so L > b_M forces strict; U == b_M forces equal)
    if L > b_M:
        mw = "lt"
    elif U == b_M:
        mw = "eq"
    else:                                       # L == b_M < U : ambiguous
        mw = None

    # b_W vs b_T  (U <= b_T, so U < b_T forces strict; L == b_T forces equal)
    if U < b_T:
        wt = "lt"
    elif L == b_T:
        wt = "eq"
    else:                                       # L < U == b_T : ambiguous
        wt = None

    status = {("eq", "eq"): "0", ("lt", "eq"): "1",
              ("eq", "lt"): "2", ("lt", "lt"): "3"}.get((mw, wt), NULL)
    if status == NULL:
        assert wang == NULL and b_M < b_T
        status = STATUS_WANG_UNKNOWN

    return [str(b_M), str(b_T), wang, status]


# --------------------------------------------------------------------------
#  Data-file I/O
# --------------------------------------------------------------------------
def read_data(path, columns=COLUMNS):
    """Return (header, types, rows) where rows is a list of column-lists.

    columns is COLUMNS for the degree files and ABSTRACT_COLUMNS for
    data/abstract/data.txt."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().replace("\r\n", "\n").split("\n")
    if len(lines) < 2:
        raise ValueError(f"{path}: too short to be a valid data file.")
    header, types = lines[0], lines[1]
    if header.split("|") != columns:
        raise ValueError(f"{path}: unexpected column names or order")
    rows = []
    for ln in lines[2:]:
        if ln.strip() == "":
            continue
        cells = ln.split("|")
        if len(cells) != len(columns):
            raise ValueError(f"{path}: row has {len(cells)} cols, expected "
                             f"{len(columns)}: {ln!r}")
        rows.append(cells)
    return header, types, rows


def write_data(path, header, types, rows):
    """Atomic rewrite: write to a temp file in the same dir, then os.replace."""
    body = [header, types, ""]
    body += ["|".join(r) for r in rows]
    text = "\n".join(body) + "\n"
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(dir=d, prefix=".tmp_", suffix=".txt")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


@contextlib.contextmanager
def data_lock(path):
    """Exclusive lock for one data file, held across read-merge-write.

    The lock lives in a hidden sibling file (.degree<n>.txt.lock), not on the
    data file itself: write_data replaces the data file, so a lock on its old
    inode would protect nothing.  Without fcntl (Windows) this is a no-op.
    """
    if fcntl is None:
        print("WARNING: fcntl unavailable, use only one writer.", file=sys.stderr)
        yield
        return
    d, base = os.path.split(os.path.abspath(path))
    with open(os.path.join(d, f".{base}.lock"), "a+") as fh:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(fh.fileno(), fcntl.LOCK_UN)


def merge_write(path, updates, offsets, columns=COLUMNS):
    """Apply pending label -> (original, proposed) blocks under one lock.

    Accept identical concurrent writes. A concurrent change to another
    block is irrelevant. If this block changed, keep the current value
    and return a conflict for a fresh retry, even for --force-overwrite.
    """
    if not updates:
        return {}
    conflicts = {}
    remaining = set(updates)
    changed = False
    with data_lock(path):
        header, types, rows = read_data(path, columns)
        for row in rows:
            label = row[0]
            if label not in updates:
                continue
            if label not in remaining:
                raise ValueError(f"{path}: duplicate label {label}")
            remaining.remove(label)
            before, proposed = updates[label]
            current = [row[o] for o in offsets]
            if current == proposed:
                continue
            if current != before:
                conflicts[label] = (f"{label} changed on disk: was {before}, "
                                    f"now {current}, proposed {proposed}")
                continue
            for off, value in zip(offsets, proposed):
                row[off] = value
            changed = True
        for label in sorted(remaining):
            conflicts[label] = f"{label} disappeared from {path}"
        if changed:
            write_data(path, header, types, rows)
    return conflicts


def is_small_group_label(label):
    """True for '96.3' (SmallGroup(96, 3)), False for '2016.a', a group in
    data/abstract/data.txt that is not in the small groups database."""
    return label.partition(".")[2].isdigit()


def abstract_label_key(label):
    """Sort key for data/abstract/data.txt: by order, then the labels n.i by
    SmallGroup id, then labels such as n.a, ..., n.z, n.ba in LMFDB order."""
    n, _, rest = label.partition(".")
    if rest.isdigit():
        return (int(n), 0, int(rest), "")
    return (int(n), 1, len(rest), rest)


# Abstract groups with labels such as 2888.m are not in the small groups
# database. They get the index LETTER_OFFSET + k, where the suffix is the k-th
# string in the order a, ..., z, aa, ab, ... (bijective base 26), so they never
# collide with SmallGroup ids.
LETTER_OFFSET = 10**12


def letters_to_index(s):
    k = 0
    for ch in s:
        k = 26 * k + (ord(ch) - ord("a") + 1)
    return LETTER_OFFSET + k


def index_to_letters(i):
    k, out = i - LETTER_OFFSET, ""
    while k > 0:
        k, r = divmod(k - 1, 26)
        out = chr(ord("a") + r) + out
    return out


def label_index(label):
    """'12T7' -> 7; for an abstract group '96.3' -> 3, and '2888.m' ->
    LETTER_OFFSET + 13."""
    rest = re.split(r"[T.]", label, maxsplit=1)[1]
    return int(rest) if rest.isdigit() else letters_to_index(rest)


def perm_from_rank(d, r):
    """The permutation of 1..d (as its list of images) with lexicographic rank
    r, counted from 0.  This is how the LMFDB stores permutations: Sage's
    Permutations(d).unrank(r)."""
    items, images, f = list(range(1, d + 1)), [], math.factorial(d)
    if not 0 <= r < f:
        raise ValueError(f"rank {r} out of range for degree {d}")
    for k in range(d, 0, -1):
        f //= k
        q, r = divmod(r, f)
        images.append(items.pop(q))
    return images


def fetch_lmfdb_reps(labels, perm=True, pc=False, batch=1000):
    """{label: representation} for those of these labels that have a usable
    entry in the LMFDB's gps_groups.representations:

      ("perm", degree, [ranks of the generators])   from "Perm" (if perm), e.g.
          2888.m -> ("perm", 38, [42439151261182131693247590942013928576130599, ...]);
          each rank decodes with perm_from_rank;
      ("pc", [integers])                            from "PC" (if pc): its
          "pres" list, which Magma reads with PCGroup, e.g.
          10692.a -> ("pc", [8, -2, -11, -2, -3, -3, -3, -3, -3, 16, 2642, ...]).

    With both, a group that has both gets its permutation representation."""
    try:
        from lmf import db                     # lmfdb-lite
    except ImportError:
        from lmfdb import db                   # the full lmfdb
    # A rank in degree d has about log10(d!) digits, which passes Python's
    # default limit of 4300 digits for int <-> str conversion (Python 3.11,
    # and 3.10.7 on) from degree 1600 or so: json.loads inside psycodict and
    # int() would then raise "Exceeds the limit (4300) for integer string
    # conversion". Lift the limit for this process.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    labels, reps = list(labels), {}
    for k in range(0, len(labels), batch):
        for r in db.gps_groups.search({"label": {"$in": labels[k:k + batch]}},
                                      projection=["label", "representations"]):
            representations = r.get("representations") or {}
            p = representations.get("Perm")
            q = representations.get("PC")
            if perm and p and p.get("gens"):
                d = int(p["d"])
                gens = [int(g) for g in p["gens"]]
                for g in gens:
                    perm_from_rank(d, g)       # checks that g is a valid rank
                reps[r["label"]] = ("perm", d, gens)
            elif pc and q and q.get("pres"):
                reps[r["label"]] = ("pc", [int(x) for x in q["pres"]])
        if len(labels) > batch:
            print(f"[perm] asked the LMFDB for {min(k + batch, len(labels))} "
                  f"of {len(labels)} groups", flush=True)
    return reps


def needs_compute(row, sentinel_off):
    return row[sentinel_off] == NULL


def is_unresolved(row, wang_off):
    """True for a row that was processed but whose b_W came out \\N.

    The sentinel says only that a group has been through Magma, so once b_M is
    written the row is skipped forever. That is right while the code is fixed,
    and wrong after the code learns something new: a bracket that failed to
    collapse under the old certificates may collapse under the new ones. 10T20
    in the disc ordering is the case that prompted this -- b_M and b_T were
    computed long ago, b_W was not, and the row was never revisited.

    Note the asymmetry with --verify: this is not a correctness check, it is a
    second attempt at cells that were honestly left blank.
    """
    return row[wang_off] == NULL


def compare_row(label, old, new, colnames):
    """Compare four stored strings against four freshly computed ones.

    Returns (verdict, detail) where verdict is one of:
      "match"    -- every cell agrees
      "new"      -- every stored cell was \\N, so there was nothing to check
      "mismatch" -- at least one stored non-null cell disagrees

    A stored \\N against a computed value is NOT a mismatch: it just means that
    cell had never been computed. A stored value against a computed \\N IS a
    mismatch -- we used to be able to determine it and now cannot.

    A stored status 4 ("b_W unknown") is a placeholder, not a determination,
    so it is treated like \\N: replacing it by 0-3 is the point of a retry,
    not a conflict.  The four cells are (b, turkelli, wang, status).
    """
    old = list(old)
    if old[3] == STATUS_WANG_UNKNOWN and old[2] == NULL:
        old[3] = NULL
    if all(o == NULL for o in old):
        return "new", ""
    bad = [(c, o, n) for c, o, n in zip(colnames, old, new)
           if o != NULL and o != n]
    if not bad:
        return "match", ""
    detail = "; ".join(f"{c}: file={o} computed={n}" for c, o, n in bad)
    return "mismatch", f"{label}  {detail}"


# --------------------------------------------------------------------------
#  Worker: one Magma invocation over a chunk of indices for a single degree
# --------------------------------------------------------------------------
def parse_outfile(outfile):
    """Read a (possibly partial) Magma output file.

    Lines are  index|b_M|b_T|lo|up[|seconds[|phase1]]  or  index|ERROR|message.
    Returns (results, errors, seconds, provisional): the first three keyed by
    group index, provisional the set of indices whose latest result line is
    the Phase-1-only line index|b_M|b_T|b_M|b_T|seconds|phase1 (b_T exact,
    b_W bracket still trivial).  A later full line for the same index clears
    it; a later ERROR line (Phase 2 failed) keeps the Phase 1 values.
    Anything unparseable -- e.g. a last line cut off by a kill -- is ignored,
    so that group simply counts as unfinished.
    """
    results, errors, seconds, provisional = {}, {}, {}, set()
    if not os.path.exists(outfile):
        return results, errors, seconds, provisional
    with open(outfile, encoding="utf-8") as f:
        for raw in f:
            # Magma's Write ends every record with a newline.  A record
            # without one was cut off mid-write (a kill, a full disk), and its
            # last field may be a prefix of the real number: "...|12" written
            # as "...|1".  Such a line must not be read as a result; the
            # previous complete line for that index (e.g. its Phase 1 line)
            # stays in force.
            if not raw.endswith("\n"):
                continue
            ln = raw.strip()
            if not ln or ln.startswith("index|"):
                continue
            parts = ln.split("|")
            try:
                i = int(parts[0])
            except ValueError:
                continue
            if len(parts) >= 2 and parts[1] == "ERROR":
                errors[i] = "|".join(parts[2:]).strip()
                continue
            if len(parts) < 5:
                continue
            try:
                vals = tuple(int(x) for x in parts[1:5])
            except ValueError:
                continue
            bM, bT, lo, up = vals
            if not (0 <= bM <= lo <= up <= bT):
                errors[i] = (f"malformed result line {ln!r}: expected "
                             f"0 <= b_M <= lower <= upper <= b_T")
                results.pop(i, None)
                provisional.discard(i)
                continue
            results[i] = vals
            if len(parts) >= 7 and parts[6].strip() == "phase1":
                provisional.add(i)
            else:
                provisional.discard(i)
            if len(parts) >= 6:
                try:
                    seconds[i] = float(parts[5])
                except ValueError:
                    pass
    return results, errors, seconds, provisional


def _iter_logical_lines(path):
    """Yield logical text lines, joining Magma ``\\\n`` continuations.

    Magma's pretty-printer may wrap long strings by writing a backslash at the
    end of a physical line.  Verified witness rows can therefore span several
    physical lines even though they are logically one pipe-separated record.
    The verifier now writes through a raw IO channel, but accepting the old
    continuation format keeps already-generated certificate files usable.

    Yields ``(line, complete)`` where ``complete`` is false only for a final
    unterminated logical line (which callers should treat as a partial write).
    """
    pending = ""
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            complete = raw.endswith("\n")
            physical = raw[:-1] if complete else raw
            if physical.endswith("\\"):
                pending += physical[:-1]
                continue
            yield pending + physical, complete
            pending = ""
    if pending:
        yield pending, False


def _parse_witness_coeffs(text):
    """Parse and validate a witness coefficient vector without executing it.

    A compositum witness "[c0,...]*[e0,...]" (see data/witnesses/README.md)
    gives a pair of vectors; an ordinary witness a single vector."""
    if "*" in text:
        pieces = text.split("*")
        if len(pieces) != 2:
            raise ValueError("a compositum witness has exactly two factors")
        return tuple(_parse_witness_coeffs(piece) for piece in pieces)
    try:
        value = ast.literal_eval(text)
    except (ValueError, SyntaxError):
        raise ValueError("invalid polynomial coefficient vector")
    if not isinstance(value, (list, tuple)) or not value:
        raise ValueError("polynomial coefficient vector must be a nonempty list")
    if any(type(c) is not int for c in value):
        raise ValueError("polynomial coefficients must all be integers")
    return tuple(value)


def _candidate_witness_polys(verified_path):
    """Return the currently offered (label, polynomial) witnesses.

    The ordering is inferred from verified_disc.txt / verified_prp.txt.  If the
    source witnesses.txt is unavailable (for example in a custom witness
    directory containing only a verified file), return None and retain the old
    behaviour rather than guessing that every verification is stale.
    """
    base = os.path.basename(verified_path)
    ordering = None
    if base.startswith("verified_") and base.endswith(".txt"):
        ordering = base[len("verified_"):-len(".txt")]
    source = os.path.join(os.path.dirname(verified_path), "witnesses.txt")
    if ordering not in ORDERINGS or not os.path.exists(source):
        return None

    offered = defaultdict(set)
    with open(source, encoding="utf-8") as fh:
        for raw in fh:
            ln = raw.strip()
            if not ln or ln.startswith("#") or ln.startswith("label|"):
                continue
            parts = raw.rstrip("\n").split("|", 4)
            if len(parts) < 3:
                continue
            label, offered_ordering, poly = (x.strip() for x in parts[:3])
            if offered_ordering not in ("both", ordering):
                continue
            try:
                offered[label].add(_parse_witness_coeffs(poly))
            except ValueError:
                # The Magma verifier will report malformed witness rows.
                continue
    return offered


def load_witnesses(path):
    """Read a verified-witness file (data/witnesses/verified_<ordering>.txt,
    written by magma/verify_witnesses_<ordering>.m).

    Returns (best, errors):
      best:   label -> (b_witness, b_M, b_T, identification_exact, source), keeping the
              witness with the largest b_witness for each label;
      errors: label -> list of verification/staleness error messages.

    New verifier output includes the polynomial coefficient vector.  When the
    neighbouring witnesses.txt is available, a verified row is accepted only
    if that exact (label, polynomial) is still offered for this ordering.  This
    prevents an edited witnesses.txt from silently reusing an old certificate.
    Legacy rows without the polynomial field are rejected and should simply be
    regenerated with magma/verify_witnesses_<ordering>.m.

    A missing verified file just means no witnesses.  Lines that do not parse,
    or that were cut off mid-write, are skipped.
    """
    best, errors = {}, defaultdict(list)
    if not os.path.exists(path):
        return best, errors
    offered = _candidate_witness_polys(path)
    for raw, complete in _iter_logical_lines(path):
        if not complete:
            continue
        ln = raw.strip()
        if not ln or ln.startswith("#") or ln.startswith("label|"):
            continue
        parts = ln.split("|")
        label = parts[0]
        if len(parts) >= 2 and parts[1] == "ERROR":
            # label|ERROR|message (old) or label|ERROR|message|poly (format 2)
            errors[label].append(parts[2] if len(parts) >= 3 else "")
            continue
        if len(parts) < 7:
            continue
        if offered is not None:
            if len(parts) < 8:
                errors[label].append(
                    "legacy verified witness has no polynomial fingerprint; "
                    "rerun magma/verify_witnesses_<ordering>.m")
                continue
            try:
                verified_poly = _parse_witness_coeffs(parts[7])
            except ValueError as exc:
                errors[label].append(f"bad polynomial fingerprint: {exc}")
                continue
            if verified_poly not in offered.get(label, set()):
                errors[label].append(
                    "stale verified witness: this polynomial is no longer "
                    "present in witnesses.txt for this ordering")
                continue
        try:
            bw, identification_exact, bM, bT = (int(x) for x in parts[1:5])
        except ValueError:
            continue
        if label not in best or bw > best[label][0]:
            best[label] = (bw, bM, bT, bool(identification_exact), parts[6])
    return best, errors


def apply_witness(label, bM, bT, lo, up, witnesses):
    """Raise the lower bound with a verified witness field, if there is one.

    Returns (lo, conflict): the new lower bound, and None or a description of
    why the witness cannot be right together with this computation (it
    disagrees on b_M or b_T, or exceeds the upper bound).  A witness only
    ever moves lo; it never touches up.
    """
    w = witnesses.get(label)
    if w is None:
        return lo, None
    bw, wbM, wbT, _, src = w
    if (wbM, wbT) != (bM, bT):
        return lo, (f"{label}  witness ({src}) has b_M={wbM}, b_T={wbT}; "
                    f"computed b_M={bM}, b_T={bT}")
    if bw > up:
        return lo, (f"{label}  witness ({src}) proves b_W >= {bw}, but the "
                    f"computed upper bound is {up}")
    return max(lo, bw), None


def run_chunk(args):
    """Run one chunk.  Returns (n, results, errors, seconds, unfinished,
    timed_out).

    A timeout no longer throws the chunk away: the driver writes each group's
    line as soon as it finishes, so everything finished before the kill is
    read back, and only the unfinished indices are reported (the caller
    re-queues them one per chunk, so one slow group cannot take others down
    with it).
    """
    (n, indices, workdir, magma, entry, magma_dir, timeout, known_lowers,
     memlimit, phase1_only, perm_reps) = args
    tag = f"{n}_{indices[0]}_{indices[-1]}_{len(indices)}"
    idxfile = os.path.join(workdir, f"idx_{tag}.txt")
    outfile = os.path.join(workdir, f"out_{tag}.txt")
    with open(idxfile, "w") as f:
        f.write(" ".join(map(str, indices)))
    if os.path.exists(outfile):
        os.remove(outfile)

    knownlowerfile = None
    if known_lowers:
        knownlowerfile = os.path.join(workdir, f"known_{tag}.txt")
        with open(knownlowerfile, "w", encoding="utf-8") as fh:
            for i, bw, bM, bT in known_lowers:
                fh.write(f"{i}|{bw}|{bM}|{bT}\n")

    # Representations from the LMFDB (--abstract), one line per group:
    #     index|degree|images of generator 1;images of generator 2;...
    #     index|pc|the integers of a pc presentation, for PCGroup
    permfile = None
    if perm_reps:
        permfile = os.path.join(workdir, f"perm_{tag}.txt")
        with open(permfile, "w", encoding="utf-8") as fh:
            for i, rep in perm_reps:
                if rep[0] == "pc":
                    fh.write(f"{i}|pc|{','.join(map(str, rep[1]))}\n")
                else:
                    _, d, ranks = rep
                    gens = ";".join(",".join(map(str, perm_from_rank(d, r)))
                                    for r in ranks)
                    fh.write(f"{i}|{d}|{gens}\n")

    # cwd = magma/ so that the `load "lib/..."` lines in the entry point
    # resolve.  idxfile/outfile are absolute, so they are unaffected.
    #
    # stdin=DEVNULL matters: if a `load` raises, Magma abandons the script and
    # drops to its interactive prompt.  With an inherited terminal it would sit
    # there forever printing ">"; with stdin closed it hits EOF and exits, so
    # the error surfaces here instead of hanging the whole pool.
    cmd = [magma, "-b", f"n:={n}",
           f"idxfile:={idxfile}", f"outfile:={outfile}"]
    if knownlowerfile is not None:
        cmd.append(f"knownlowerfile:={knownlowerfile}")
    if permfile is not None:
        cmd.append(f"permfile:={permfile}")
    if memlimit:
        cmd.append(f"memlimit:={int(memlimit * 2**30)}")
    if phase1_only:
        cmd.append("phase1only:=1")
    cmd.append(entry)
    timed_out = False
    proc = None
    try:
        proc = subprocess.run(cmd, cwd=magma_dir, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                              text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True          # subprocess.run has already killed Magma

    # Magma exits 0 even when a script raises, so a nonzero code is not the
    # only failure mode -- a missing output file is the real signal.  Either
    # way, surface what Magma actually said instead of swallowing it.
    if not timed_out and (proc.returncode != 0 or not os.path.exists(outfile)):
        why = (f"exit code {proc.returncode}" if proc.returncode != 0
               else "produced no output file")
        if proc.returncode < 0:
            # subprocess reports death by signal N as -N.  Our own --timeout
            # never lands here (that is TimeoutExpired), so the signal came
            # from outside: SIGTERM (15) from a memory-pressure killer
            # (systemd-oomd, earlyoom) or a job scheduler, SIGKILL (9) from
            # the kernel OOM killer.
            try:
                import signal as _signal
                sig = _signal.Signals(-proc.returncode).name
            except (ValueError, AttributeError):
                sig = f"signal {-proc.returncode}"
            why += (f" (killed by {sig} from outside Magma -- usually memory "
                    f"pressure; try fewer --workers or --memlimit-gb)")
        out = (proc.stdout or "").strip()
        tail = "\n".join(out.splitlines()[-15:]) if out else "(no output)"

        # A specific failure worth naming: if the entry point's `assigned
        # outfile` test does not see the command-line variable, Magma silently
        # falls back to its default filename in the cwd and computes every
        # group of the degree rather than our chunk.  Everything looks healthy
        # in Magma's own output; only the missing file gives it away.
        hint = ""
        stray = os.path.join(magma_dir, f"bconst_results_{n}.txt")
        if os.path.exists(stray):
            hint = (f"\n    NOTE: {stray} exists. Magma ignored outfile:= and "
                    f"wrote its\n          default filename instead, which "
                    f"means the `assigned` tests in\n          the entry point "
                    f"are not seeing the command-line variables.\n"
                    f"          The CLI block must be at TOP LEVEL, not inside "
                    f"a procedure.")

        raise RuntimeError(
            f"Magma {why}.\n"
            f"    command: {' '.join(cmd)}\n"
            f"    cwd:     {magma_dir}\n"
            f"    --- last lines of Magma output ---\n{tail}{hint}")

    results, errors, seconds, provisional = parse_outfile(outfile)
    # A group with only its Phase 1 line was cut off during Phase 2 (unless
    # Phase 2 was skipped on purpose).  Its b_M/b_T are still returned.
    if phase1_only:
        provisional = set()
    unexpected = (set(results) | set(errors)) - set(indices)
    if unexpected:
        raise ValueError(f"{outfile}: unexpected indices {sorted(unexpected)}")
    unfinished = [i for i in indices
                  if (i not in results or i in provisional) and i not in errors]
    return n, results, errors, seconds, unfinished, timed_out, provisional


# --------------------------------------------------------------------------
#  Main
# --------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data-dir", default=None,
                    help="directory holding degree<n>.txt (default: <repo>/data, "
                         "or <repo>/data/abstract with --abstract)")
    ap.add_argument("--name", default=None,
                    help="data filename pattern, must contain {n} (default "
                         "degree{n}.txt); with --abstract the one file's name "
                         "(default data.txt)")
    ap.add_argument("--degrees", "--orders", dest="degrees", default=None,
                    help="degrees to process, e.g. '1-47:32' = 1..47 except 32, "
                         "or '12,16,18' (default 1-47).  With --abstract these "
                         "are group orders (default: every order in the file); "
                         "a range then covers only the orders in the file, and "
                         "may use powers, e.g. 10^4-10^20")
    ap.add_argument("--lmfdb-perms", action="store_true",
                    help="with --abstract: build each group from the permutation "
                         "representation stored in the LMFDB, where there is "
                         "one (gps_groups.representations, fetched at start with "
                         "lmfdb-lite or lmfdb); this also computes groups that "
                         "are not in the small groups database, such as 2888.m")
    ap.add_argument("--lmfdb-pc", action="store_true",
                    help="with --abstract: build each group from the pc "
                         "presentation stored in the LMFDB, where there is one "
                         "(and, with --lmfdb-perms too, no permutation "
                         "representation); Magma then works with the GrpPC "
                         "directly, e.g. for 10692.a")
    ap.add_argument("--abstract", action="store_true",
                    help="abstract groups SmallGroup(n, i) in data/abstract/data.txt "
                         "instead of transitive groups: prp ordering only, and "
                         "--orders are group orders")
    ap.add_argument("--chunk-size", type=int, default=20,
                    help="group indices per Magma invocation (default 20)")
    ap.add_argument("--workers", type=int, default=30)
    ap.add_argument("--flush-every", type=int, default=None,
                    help="rewrite a degree's file after this many completed chunks; "
                         "with --abstract, rewrite data.txt at most once every "
                         "this many seconds instead (default 30 there)")
    ap.add_argument("--ordering", choices=sorted(ORDERINGS), default=None,
                    help="which block of four columns to fill: 'disc' "
                         "(discriminant ordering, first four columns) or 'prp' "
                         "(product of ramified primes, last four). Default: "
                         "disc, or prp with --abstract")
    ap.add_argument("--magma", default="magma")
    ap.add_argument("--timeout", type=float, default=None, metavar="SEC",
                    help="kill a Magma chunk after this many seconds; the rows "
                         "stay \\N and are retried next run (default: no limit)")
    ap.add_argument("--phase1-only", action="store_true",
                    help="compute only b_M and b_T (skip the Phase 2 b_W "
                         "search); rows get status 0 or 4. A later "
                         "--retry-unresolved run does Phase 2")
    ap.add_argument("--memlimit-gb", type=float, default=None, metavar="GB",
                    help="pass memlimit:= to Magma, which calls SetMemoryLimit, "
                         "so a group that needs more memory than this fails "
                         "inside Magma instead of the whole machine running out "
                         "(default: no limit)")
    ap.add_argument("--magma-dir", default=MAGMA_DIR,
                    help="directory containing the Magma entry points and lib/ "
                         "(default: <repo>/magma)")
    ap.add_argument("--entry", default=None,
                    help="Magma entry point filename, relative to --magma-dir "
                         "(default depends on --ordering)")
    ap.add_argument("--workdir", default=None,
                    help="parent directory for a private scratch directory")
    ap.add_argument("--timing-log", default=None, metavar="PATH",
                    help="append 'label seconds' for every computed group "
                         "(Magma CPU time), to find the slow ones")
    ap.add_argument("--error-log",
                    default=os.path.join(REPO_ROOT, "bconstant_errors.log"),
                    help="where to APPEND per-group Magma errors and groups "
                         "that timed out on their own "
                         "(default: <repo>/bconstant_errors.log)")
    ap.add_argument("--witness-dir",
                    default=os.path.join(REPO_ROOT, "data", "witnesses"),
                    help="directory holding verified_<ordering>.txt "
                         "(default: <repo>/data/witnesses)")
    ap.add_argument("--no-witnesses", action="store_true",
                    help="ignore verified witness fields; by default the best "
                         "verified witness is fed into Magma before Phase 2 "
                         "and is also checked again when the row is merged")
    ap.add_argument("--dry-run", action="store_true",
                    help="just report what's missing; don't call Magma")
    ap.add_argument("--quiet", action="store_true",
                    help="suppress the per-chunk [ok  ] lines and the per-degree "
                         "[plan]/[skip] lines; only mismatches, errors and the "
                         "final summary are printed. A progress line is printed "
                         "every --progress-every chunks instead.")
    ap.add_argument("--progress-every", type=int, default=500, metavar="K",
                    help="with --quiet, print a progress line every K completed "
                         "chunks (0 to disable entirely; default 500)")

    ap.add_argument("--retry-unresolved", action="store_true",
                    help="also recompute rows that were already processed but "
                         "whose wang column is still \\N, i.e. groups where an "
                         "earlier run could determine b_M and b_T but not b_W. "
                         "Use this after the certificates or the local tests "
                         "improve. Existing non-null cells are never silently "
                         "overwritten: a row whose stored values disagree with "
                         "the new ones is reported and left alone unless "
                         "--force-overwrite is given.")
    ap.add_argument("--force-overwrite", action="store_true",
                    help="with --retry-unresolved, write the new values even "
                         "when they disagree with what is stored")

    grp = ap.add_argument_group("verification")
    grp.add_argument("--verify", action="store_true",
                     help="recompute rows that are ALREADY filled in, as if the "
                          "data files were empty, and report disagreements. "
                          "Writes nothing; exits 1 if any mismatch is found.")
    grp.add_argument("--verify-sample", type=int, default=None, metavar="K",
                     help="with --verify, check a random sample of K groups per "
                          "degree instead of all of them")
    grp.add_argument("--seed", type=int, default=0,
                     help="random seed for --verify-sample (default 0, so the "
                          "same sample is reproducible)")
    grp.add_argument("--only-status", default=None, metavar="CODES",
                     help="restrict --verify (or --retry-unresolved) to rows "
                          "whose STORED status in this ordering is one of "
                          "CODES, comma-separated, N for \\N; e.g. 1,2,3 to "
                          "re-check every row whose bracket ever moved off b_M "
                          "or b_T")
    grp.add_argument("--labels-file", default=None, metavar="PATH",
                     help="restrict --verify (or --retry-unresolved) to the "
                          "labels listed in PATH (one per line, e.g. 24T8727; "
                          "blank lines and # comments ignored)")
    grp.add_argument("--verify-trust-witnesses", action="store_true",
                     help="with --verify, still hand verified witnesses to "
                          "Magma as KnownLower. By default --verify does not: "
                          "with the witness as a floor for BOTH bounds, Phase 2 "
                          "cannot reveal that the local tests alone would put "
                          "the upper bound below the witness. Without it the "
                          "witness is compared with the independent bracket in "
                          "Python (a WITNESS CONFLICT if it exceeds the upper "
                          "bound). Faster, but a weaker check.")
    grp.add_argument("--mismatch-log",
                     default=os.path.join(REPO_ROOT, "bconstant_mismatches.log"),
                     help="where to APPEND mismatches found by --verify, as they "
                          "are found (default: <repo>/bconstant_mismatches.log)")
    args = ap.parse_args()

    if (args.lmfdb_perms or args.lmfdb_pc) and not args.abstract:
        ap.error("--lmfdb-perms and --lmfdb-pc go with --abstract")
    use_lmfdb = args.lmfdb_perms or args.lmfdb_pc
    if args.abstract:
        if args.ordering == "disc":
            ap.error("--abstract is for the prp ordering only: disc b-constants "
                     "depend on the permutation action, not just the group")
        args.ordering = "prp"
        args.no_witnesses = True        # witness fields are keyed by nTt
        args.data_dir = args.data_dir or os.path.join(REPO_ROOT, "data", "abstract")
        args.name = args.name or "data.txt"
        columns, sep, kind = ABSTRACT_COLUMNS, ".", "order"
    else:
        args.ordering = args.ordering or "disc"
        args.degrees = args.degrees or "1-47"
        args.data_dir = args.data_dir or os.path.join(REPO_ROOT, "data")
        args.name = args.name or "degree{n}.txt"
        columns, sep, kind = COLUMNS, "T", "degree"

    def lab(n, i):
        if args.abstract and i > LETTER_OFFSET:
            return f"{n}.{index_to_letters(i)}"
        return f"{n}{sep}{i}"

    if args.flush_every is None:
        args.flush_every = 30 if args.abstract else 1
    if min(args.workers, args.chunk_size, args.flush_every) < 1:
        ap.error("--workers, --chunk-size and --flush-every must be positive")
    if args.verify_sample is not None and not args.verify:
        ap.error("--verify-sample only makes sense with --verify")
    if args.phase1_only and args.verify:
        ap.error("--verify needs the full computation; drop --phase1-only.")
    if args.retry_unresolved and args.verify:
        ap.error("--retry-unresolved writes; --verify does not. Pick one.")
    if args.force_overwrite and not args.retry_unresolved:
        ap.error("--force-overwrite only makes sense with --retry-unresolved")
    if args.verify_trust_witnesses and not args.verify:
        ap.error("--verify-trust-witnesses only makes sense with --verify")

    cfg = ORDERINGS[args.ordering]
    target_offsets = [columns.index(c) for c in cfg["cols"]]
    sentinel_off = columns.index(cfg["sentinel"])
    wang_off = columns.index(cfg["cols"][2])
    status_off = columns.index(cfg["cols"][3])
    only_labels = None
    if args.labels_file is not None:
        with open(args.labels_file, encoding="utf-8") as fh:
            only_labels = {ln.split("#", 1)[0].strip() for ln in fh}
        only_labels.discard("")
        bad = sorted(x for x in only_labels
                     if not re.fullmatch(rf"[1-9][0-9]*{re.escape(sep)}[1-9][0-9]*"
                                         + (r"|[1-9][0-9]*\.[a-z]+" if args.abstract else ""), x))
        if bad:
            ap.error(f"malformed group label(s): {bad[:5]}")
    only_status = None
    if args.only_status is not None:
        only_status = {NULL if c.strip().upper() == "N" else c.strip()
                       for c in args.only_status.split(",") if c.strip()}
    entry = args.entry or ("compute_prp_abstract.m" if args.abstract
                           else cfg["entry"])

    entry_path = os.path.join(args.magma_dir, entry)
    if not args.dry_run and not os.path.exists(entry_path):
        sys.exit(f"error: Magma entry point not found: {entry_path}")

    witnesses = {}
    if not args.no_witnesses:
        wpath = os.path.join(args.witness_dir, f"verified_{args.ordering}.txt")
        witnesses, werrors = load_witnesses(wpath)
        if witnesses or werrors:
            print(f"[wit ] {len(witnesses)} verified witness label(s) from {wpath}"
                  + (f"; {len(werrors)} label(s) with verification ERRORs, "
                     f"ignored" if werrors else ""))

    # --abstract: all orders share one file, read here once and split by order
    abstract_rows = {}
    perm_reps = {}
    if args.abstract:
        path = os.path.join(args.data_dir, args.name)
        if not os.path.exists(path):
            sys.exit(f"error: {path} not found")
        header, types, rows = read_data(path, columns)
        # Labels such as 2016.a are not in the small groups database, so
        # Magma can only build these groups from a representation in the
        # LMFDB (--lmfdb-perms, --lmfdb-pc); without one their rows are left
        # as they are.
        for r in rows:
            if is_small_group_label(r[0]) or use_lmfdb:
                abstract_rows.setdefault(int(r[0].split(".")[0]), []).append(r)

    missing_orders = []
    if not args.abstract:
        degrees = parse_degrees(args.degrees)
    elif args.degrees is None:
        degrees = sorted(abstract_rows)
    else:
        # Most orders in a range such as 10^4-10^5 have no group in the file:
        # only the orders that do are visited.
        degrees, missing_orders = select_orders(args.degrees, abstract_rows)
    # One [plan] line per order would be thousands of lines with --abstract.
    show_plan = not args.quiet and not (args.abstract and len(degrees) > 30)
    n_complete = 0

    print(f"[cfg ] ordering={args.ordering}  columns={cfg['cols']}  "
          f"entry={entry_path}")

    # --- Load every degree, build the task list -----------------------------
    state = {}      # n -> dict(path, header, types, rows, idx_to_row, updates)
    shared_updates = {}
    tasks = []      # (n, chunk_indices)
    missing_files = []
    for n in missing_orders:
        print(f"[warn] order {n}: no groups in {path}, skipping")
        missing_files.append(f"{path} (order {n})")
    known_labels = set()
    for n in degrees:
        if args.abstract:
            rows = abstract_rows[n]
        else:
            path = os.path.join(args.data_dir, args.name.format(n=n))
            if not os.path.exists(path):
                print(f"[warn] {kind} {n}: {path} not found, skipping")
                missing_files.append(path)
                continue
            header, types, rows = read_data(path)
        idx_to_row = {label_index(r[0]): r for r in rows}
        if len(idx_to_row) != len(rows) or any(
                r[0] != lab(n, i) for i, r in idx_to_row.items()):
            raise ValueError(f"{path}: duplicate or wrong degree label")
        known_labels.update(r[0] for r in rows)
        # With --abstract every order is in the same file, so all orders share
        # one dict of pending updates and each flush writes them all at once.
        state[n] = dict(path=path, header=header, types=types,
                        rows=rows, idx_to_row=idx_to_row,
                        updates=shared_updates if args.abstract else {})

        if args.verify:
            # Ignore the sentinel entirely: recompute as if nothing were filled
            # in. Rows that really are all \N still get computed; they simply
            # report as "new" rather than as agreeing or disagreeing.
            targets = sorted(idx_to_row)
            if args.verify_sample is not None and args.verify_sample < len(targets):
                targets = sorted(random.Random(args.seed + n)
                                 .sample(targets, args.verify_sample))
                if show_plan:
                    print(f"[plan] {kind} {n}: verifying a sample of "
                          f"{len(targets)}/{len(rows)} groups")
            else:
                if show_plan:
                    print(f"[plan] {kind} {n}: verifying all {len(targets)} groups")
        else:
            fresh = [label_index(r[0]) for r in rows
                     if needs_compute(r, sentinel_off)]
            retry = []
            if args.retry_unresolved:
                retry = [label_index(r[0]) for r in rows
                         if not needs_compute(r, sentinel_off)
                         and is_unresolved(r, wang_off)]
            targets = sorted(set(fresh) | set(retry))
            if not targets:
                n_complete += 1
                if show_plan:
                    print(f"[skip] {kind} {n}: complete ({len(rows)} groups)")
                continue
            if show_plan:
                extra = f" ({len(retry)} of them unresolved b_W)" if retry else ""
                print(f"[plan] {kind} {n}: {len(targets)}/{len(rows)} groups "
                      f"to compute{extra}")

        if only_labels is not None:
            targets = [i for i in targets if lab(n, i) in only_labels]
            if not targets:
                continue

        if only_status is not None:
            targets = [i for i in targets
                       if idx_to_row[i][status_off] in only_status]
            if show_plan:
                print(f"[plan] {kind} {n}: {len(targets)} groups with stored "
                      f"status in {sorted(only_status)}")
            if not targets:
                continue

        for c in chunked(targets, args.chunk_size):
            tasks.append((n, c))

    if not args.quiet and not show_plan:
        print(f"[plan] {sum(len(c) for _, c in tasks)} groups to "
              f"{'verify' if args.verify else 'compute'} in "
              f"{len({n for n, _ in tasks})} of the {len(degrees)} selected orders"
              f" ({n_complete} of them complete)")

    if use_lmfdb and tasks:
        # Ask the LMFDB about exactly the groups this run computes. Those
        # with a "Perm" (--lmfdb-perms) or "PC" (--lmfdb-pc) representation
        # are built from it, the permutation representation first; the others
        # are built from SmallGroup(n, i), or skipped for labels such as 2016.a.
        kinds = " or ".join(k for k, on in [("permutation", args.lmfdb_perms),
                                            ("pc", args.lmfdb_pc)] if on)
        wanted = [lab(n, i) for n, c in tasks for i in c]
        print(f"[perm] fetching LMFDB {kinds} representations of "
              f"{len(wanted)} groups", flush=True)
        perm_reps = fetch_lmfdb_reps(wanted, perm=args.lmfdb_perms,
                                     pc=args.lmfdb_pc)
        no_rep = [x for x in wanted
                  if x not in perm_reps and not is_small_group_label(x)]
        n_pc = sum(rep[0] == "pc" for rep in perm_reps.values())
        print(f"[perm] {len(perm_reps)} of them have one"
              + (f" ({n_pc} pc presentations)" if args.lmfdb_pc else "")
              + (f"; {len(no_rep)} groups such as {no_rep[0]} have none and "
                 f"are not in the small groups database, so they are skipped"
                 if no_rep else ""))
        no_rep = set(no_rep)
        tasks = [(n, [i for i in c if lab(n, i) not in no_rep]) for n, c in tasks]
        tasks = [(n, c) for n, c in tasks if c]

    unknown_labels = []
    if only_labels is not None:
        selected = set(degrees)
        wanted = {x for x in only_labels
                  if x.split(sep, 1)[0].isdigit()
                  and int(x.split(sep, 1)[0]) in selected}
        unknown_labels = sorted(wanted - known_labels)
        for x in unknown_labels:
            print(f"[warn] {x} (from {args.labels_file}) is not in any "
                  f"selected data file")

    if args.dry_run:
        total = sum(len(c) for _, c in tasks)
        verb = "verified" if args.verify else "computed"
        print(f"\n[dry-run] {len(tasks)} chunks, {total} groups would be {verb}.")
        return

    if not tasks:
        if args.verify:
            # An empty selection is not evidence of agreement.
            print("\nINCOMPLETE: --verify selected no groups (check --degrees, "
                  "--only-status, --labels-file and the data files).")
            sys.exit(2)
        print("\nNothing to do -- all requested degrees are complete.")
        if missing_files or unknown_labels:
            sys.exit(2)
        return
    n_requested = sum(len(c) for _, c in tasks)

    # Each invocation owns its scratch files, even under a shared --workdir.
    if args.workdir:
        os.makedirs(args.workdir, exist_ok=True)
    workdir = os.path.abspath(tempfile.mkdtemp(
        prefix=f"{args.ordering}_work_", dir=args.workdir))

    # --- Run in parallel; merge + flush as chunks finish --------------------
    mode = "VERIFY (nothing will be written)" if args.verify else "fill"
    print(f"\nLaunching {len(tasks)} chunks on {args.workers} workers "
          f"[{mode}]\n(scratch: {workdir})\n" + "=" * 60, flush=True)
    # In --verify mode the witnesses are NOT handed to Magma (unless
    # --verify-trust-witnesses): Phase 2 then computes the bracket from the
    # local tests and certificates alone, and apply_witness below compares
    # the witness with that independent upper bound.
    feed_witnesses = not args.verify or args.verify_trust_witnesses

    def known_lower_rows(n, chunk):
        rows = []
        if not feed_witnesses:
            return rows
        for i in chunk:
            w = witnesses.get(lab(n, i))
            if w is None:
                continue
            bw, wbM, wbT, _, _ = w
            rows.append((i, bw, wbM, wbT))
        return rows

    def perm_rep_rows(n, chunk):
        if not args.abstract:
            return []
        return [(i, perm_reps[lab(n, i)]) for i in chunk if lab(n, i) in perm_reps]

    payloads = [(n, c, workdir, args.magma, entry, args.magma_dir, args.timeout,
                 known_lower_rows(n, c), args.memlimit_gb, args.phase1_only,
                 perm_rep_rows(n, c))
                for (n, c) in tasks]
    done_chunks = defaultdict(int)
    n_failed = [0]                # so the first failure can be shown in full
    n_errors = [0]                # groups whose Magma run ended in an ERROR line
    n_done = [0]                  # completed chunks, for the --quiet progress line
    tally = defaultdict(int)      # verify mode: match / new / mismatch counts
    mismatches = []               # verify mode: human-readable lines

    # The log is opened lazily on the first mismatch and line-buffered, so that
    # (a) a clean run leaves no stray file, and (b) an interrupted run still
    # leaves every mismatch found so far on disk.  Appending rather than
    # truncating means a later clean run cannot erase an earlier run's findings.
    mlog = [None]

    def log_mismatch(detail):
        if mlog[0] is None:
            mlog[0] = open(args.mismatch_log, "a", encoding="utf-8", buffering=1)
            mlog[0].write(
                f"# {args.ordering} ordering, run "
                f"{datetime.datetime.now():%Y-%m-%d %H:%M:%S}\n")
        mlog[0].write(detail + "\n")

    expected = defaultdict(int)
    for n, _ in tasks:
        expected[n] += 1

    def log_line(path, line):
        with open(path, "a", encoding="utf-8") as f:
            f.write(line + "\n")

    last_flush = [time.monotonic()]

    def flush(st):
        pending = st["updates"]
        conflicts = merge_write(st["path"], pending, target_offsets, columns)
        if args.retry_unresolved:
            # Count successful fills only after the commit decision.
            tally["filled"] += sum(
                old[2] == NULL and new[2] != NULL
                for label, (old, new) in pending.items()
                if label not in conflicts)
        pending.clear()  # No replay on a later chunk or the final flush.
        for detail in conflicts.values():
            tally["conflict"] += 1
            mismatches.append(detail)
            log_mismatch("CONCURRENT CONFLICT " + detail)
            print(f"[CONCURRENT CONFLICT, not written] {detail}", flush=True)

    try:
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = {ex.submit(run_chunk, p): p for p in payloads}
            while futs:
                done, _ = wait(futs, return_when=FIRST_COMPLETED)
                for fut in done:
                    p = futs.pop(fut)
                    n, chunk = p[0], p[1]
                    try:
                        (_, results, errors, seconds, unfinished, timed_out,
                         provisional) = fut.result()
                    except Exception as e:
                        n_failed[0] += 1
                        if n_failed[0] == 1:
                            print("\n" + "!" * 60)
                            print(f"FIRST FAILURE -- {kind} {n} chunk "
                                  f"{chunk[0]}..{chunk[-1]}:\n{e}")
                            print("!" * 60 + "\n", flush=True)
                        else:
                            first = str(e).splitlines()[0] if str(e) else ""
                            print(f"[ERR ] {kind} {n} chunk {chunk[0]}..{chunk[-1]}: "
                                  f"{type(e).__name__}: {first} (left as \\N, will retry)",
                                  flush=True)
                        # Every failed chunk goes to the error log, not just
                        # the first, so that a run can be diagnosed afterwards.
                        first = str(e).splitlines()[0] if str(e) else type(e).__name__
                        for i in chunk:
                            log_line(args.error_log,
                                     f"{lab(n, i)}\t{args.ordering}\tPROCESS\t{first}")
                        done_chunks[n] += 1
                        continue

                    # Unfinished groups of a multi-group chunk are re-queued
                    # one per chunk, so whichever one is slow times out alone.
                    if unfinished and len(chunk) > 1:
                        for i in unfinished:
                            one_known = [r for r in p[7] if r[0] == i]
                            q = (n, [i], p[2], p[3], p[4], p[5], p[6], one_known,
                                 p[8], p[9], [r for r in p[10] if r[0] == i])
                            futs[ex.submit(run_chunk, q)] = q
                        expected[n] += len(unfinished)
                        print(f"[requ] {kind} {n}: {len(unfinished)} unfinished "
                              f"group(s) of chunk {chunk[0]}..{chunk[-1]} re-queued "
                              f"individually", flush=True)
                    elif unfinished:
                        why = "timed out" if timed_out else "no output"
                        n_failed[0] += 1      # never checked: --verify must not pass
                        for i in unfinished:
                            if i in provisional and not args.verify:
                                print(f"[TIME] {lab(n, i)}: {why} in Phase 2 (b_M, b_T "
                                      f"written, b_W left as \\N)", flush=True)
                                log_line(args.error_log,
                                         f"{lab(n, i)}\t{args.ordering}\t{why} in Phase 2")
                            else:
                                print(f"[TIME] {lab(n, i)}: {why} (left as \\N)", flush=True)
                                log_line(args.error_log, f"{lab(n, i)}\t{args.ordering}\t{why}")

                    # A Phase-1-only result says nothing new about b_W, so a
                    # --verify pass must not compare it against the data.
                    if args.verify and provisional:
                        results = {i: r for i, r in results.items()
                                   if i not in provisional}

                    for i, msg in errors.items():
                        n_errors[0] += 1
                        print(f"[MERR] {lab(n, i)}: {msg}", flush=True)
                        log_line(args.error_log, f"{lab(n, i)}\t{args.ordering}\tERROR\t{msg}")

                    if args.timing_log:
                        for i, secs in seconds.items():
                            log_line(args.timing_log, f"{lab(n, i)}\t{args.ordering}\t{secs:g}")

                    st = state[n]
                    for i, (bM, bT, lo, up) in results.items():
                        row = st["idx_to_row"][i]
                        # A Phase-1-only result (--phase1-only, or Phase 2 cut
                        # off) only fills rows whose b_T is still blank; any
                        # row with b_T already has at least as much.
                        if ((args.phase1_only or i in provisional)
                                and row[target_offsets[1]] != NULL):
                            continue
                        lo, wconflict = apply_witness(f"{lab(n, i)}", bM, bT, lo, up,
                                                      witnesses)
                        if wconflict is not None:
                            # A verified field contradicts this computation.
                            # One of the two is wrong; write nothing.
                            tally["witness_conflict"] += 1
                            mismatches.append(wconflict)
                            log_mismatch("WITNESS CONFLICT " + wconflict)
                            print(f"[WITNESS CONFLICT, not written] {wconflict}",
                                  flush=True)
                            continue
                        vals = b_values(bM, bT, lo, up)

                        if args.verify:
                            old = [row[off] for off in target_offsets]
                            verdict, detail = compare_row(row[0], old, vals,
                                                          cfg["cols"])
                            tally[verdict] += 1
                            if verdict == "mismatch":
                                mismatches.append(detail)
                                log_mismatch(detail)
                                print(f"[MISMATCH] {detail}", flush=True)
                        else:
                            old_cells = [row[off] for off in target_offsets]
                            conflict = None
                            if args.retry_unresolved and not args.force_overwrite:
                                verdict, detail = compare_row(row[0], old_cells,
                                                              vals, cfg["cols"])
                                if verdict == "mismatch":
                                    conflict = detail
                            if conflict is not None:
                                # A retry pass is meant to fill blanks. Anything
                                # else is a change of value, which belongs in a
                                # --verify pass with a human reading the output.
                                tally["conflict"] += 1
                                mismatches.append(conflict)
                                log_mismatch(conflict)
                                print(f"[CONFLICT, not written] {conflict}",
                                      flush=True)
                            else:
                                filled = (args.retry_unresolved
                                          and old_cells[2] == NULL
                                          and vals[2] != NULL)
                                for off, v in zip(target_offsets, vals):
                                    row[off] = v
                                # A requeued result may replace a provisional
                                # result before the next flush.
                                prior = st["updates"].get(row[0])
                                before = prior[0] if prior else old_cells
                                st["updates"][row[0]] = (before, list(vals))
                                if filled:
                                    if not args.quiet:
                                        print(f"[pending fill] {row[0]}: "
                                              f"{cfg['cols'][2]}={vals[2]}, "
                                              f"{cfg['cols'][3]}={vals[3]}",
                                              flush=True)

                    done_chunks[n] += 1
                    n_done[0] += 1
                    if not args.verify and results:
                        if args.abstract:
                            # One 5 MB file for every order: rewrite it on a
                            # timer, not after every chunk.
                            if time.monotonic() - last_flush[0] >= args.flush_every:
                                flush(st)
                                last_flush[0] = time.monotonic()
                        elif (done_chunks[n] % args.flush_every == 0
                                or done_chunks[n] == expected[n]):
                            flush(st)

                    if args.quiet:
                        if (args.progress_every
                                and n_done[0] % args.progress_every == 0):
                            note = (f", {tally['mismatch']} mismatches"
                                    if args.verify else "")
                            print(f"[....] {n_done[0]} chunks done, "
                                  f"{len(futs)} pending{note}", flush=True)
                    else:
                        print(f"[ok  ] {kind} {n}: chunk {chunk[0]}..{chunk[-1]} "
                              f"({done_chunks[n]}/{expected[n]} chunks)")
        if not args.verify:
            for st in state.values():
                flush(st)
    finally:
        if mlog[0] is not None:
            mlog[0].close()

    if tally["witness_conflict"]:
        print("=" * 60)
        print(f"{tally['witness_conflict']} row(s) contradicted a verified witness "
              f"field and were NOT written; see {args.mismatch_log}.")

    if args.retry_unresolved:
        print("=" * 60)
        print(f"Retry pass over the {args.ordering} ordering:")
        print(f"  newly determined b_W      : {tally['filled']}")
        print(f"  conflicts, left untouched : {tally['conflict']}")
        if tally["conflict"]:
            print(f"\nConflicts appended to {args.mismatch_log}. These are rows "
                  f"whose stored values disagree with the new ones; investigate "
                  f"with --verify before using --force-overwrite.")

    if args.verify:
        print("=" * 60)
        print(f"Verified {sum(tally.values())} groups in the {args.ordering} "
              f"ordering:")
        print(f"  agree with the data files : {tally['match']}")
        print(f"  not previously computed   : {tally['new']}")
        print(f"  DISAGREE                  : {tally['mismatch']}")
        if tally["witness_conflict"]:
            print(f"  WITNESS CONFLICT          : {tally['witness_conflict']}")
        if mismatches:
            print(f"\nMismatches appended to {args.mismatch_log}")
            sys.exit(1)
        # Groups that were never compared are not evidence of agreement.
        # Count comparisons, not failures: a group whose Phase 2 ended in an
        # ERROR line, a chunk that died, a missing degree file or an unknown
        # label all leave the count short.
        compared = (tally["match"] + tally["new"] + tally["mismatch"]
                    + tally["witness_conflict"])
        short = []
        if compared != n_requested:
            short.append(f"only {compared} of {n_requested} requested groups "
                         f"were compared")
        if n_errors[0]:
            short.append(f"{n_errors[0]} group(s) ended in a Magma ERROR")
        if n_failed[0]:
            short.append(f"{n_failed[0]} chunk(s) failed or timed out")
        if missing_files:
            short.append(f"{len(missing_files)} data file(s) not found")
        if unknown_labels:
            short.append(f"{len(unknown_labels)} requested label(s) not found")
        if short:
            print("\nINCOMPLETE: " + "; ".join(short)
                  + f". See {args.error_log}.")
            sys.exit(2)
        print("\nNo disagreements. Nothing was written.")
        return

    # Exit status: 0 only if every requested group produced a result and
    # nothing conflicted.  Successful results are written above either way.
    problems = []
    if n_errors[0]:
        problems.append(f"{n_errors[0]} group(s) ended in a Magma ERROR")
    if n_failed[0]:
        problems.append(f"{n_failed[0]} chunk(s) failed or timed out")
    if missing_files:
        problems.append(f"{len(missing_files)} data file(s) not found")
    if unknown_labels:
        problems.append(f"{len(unknown_labels)} requested label(s) not found")
    conflicts = tally["conflict"] + tally["witness_conflict"]
    print("=" * 60)
    if conflicts:
        print(f"All done, with {conflicts} conflict(s) left unwritten"
              + (f"; also {'; '.join(problems)}" if problems else "")
              + f". See {args.mismatch_log} and {args.error_log}.")
        sys.exit(1)
    if problems:
        print("All done, but INCOMPLETE: " + "; ".join(problems)
              + f". See {args.error_log}; rerun to retry.")
        sys.exit(2)
    print("All done.")


# --------------------------------------------------------------------------
#  small helpers
# --------------------------------------------------------------------------
def chunked(seq, size):
    for i in range(0, len(seq), size):
        yield seq[i:i + size]


def parse_number(x):
    """'1500' -> 1500; also powers such as '10^20' or '2^10'."""
    x = x.strip()
    if "^" in x:
        base, exp = x.split("^")
        return int(base) ** int(exp)
    return int(x)


def parse_order_spec(spec):
    """'1-47:32' -> ([(1, 47)], [], {32}); '12,16,18' -> ([], [12, 16, 18],
    set()). Returns (ranges, single numbers, excluded numbers)."""
    spec, _, excl = spec.partition(":")
    excluded = {parse_number(x) for x in excl.split(",") if x.strip()}
    ranges, singles = [], []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-")
            ranges.append((parse_number(a), parse_number(b)))
        else:
            singles.append(parse_number(part))
    return ranges, singles, excluded


def parse_degrees(spec):
    """'1-47:32' -> [1..47] minus {32}; '12,16,18' -> [12,16,18]."""
    excluded = parse_order_spec(spec)[2]
    out = []
    for part in spec.partition(":")[0].split(","):
        part = part.strip()
        if "-" in part:
            a, b = part.split("-")
            out.extend(range(parse_number(a), parse_number(b) + 1))
        elif part:
            out.append(parse_number(part))
    return [d for d in dict.fromkeys(out) if d not in excluded]


def select_orders(spec, available):
    """The orders in `available` (the orders that occur in the abstract data
    file) that the spec asks for, in increasing order, and the orders the
    spec names one by one that are not available. A range such as 10^4-10^20
    is matched against the file, never stepped through."""
    ranges, singles, excluded = parse_order_spec(spec)
    wanted = set(singles)
    picked = [n for n in sorted(available)
              if n not in excluded
              and (n in wanted or any(a <= n <= b for a, b in ranges))]
    missing = sorted(n for n in wanted - set(available) if n not in excluded)
    return picked, missing


if __name__ == "__main__":
    main()
