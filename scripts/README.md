# Scripts

These are just some small Python utility files for working with the data in `../data/`.

* `witnesses.py` compares the verified witness fields in
  `../data/witnesses/verified_<ordering>.txt` with the data files: it reports
  conflicts, writes `b_W = b_T` for rows a witness settles (`--apply`), and
  lists rows whose lower bound a witness raises (`--write-labels`) for
  `run_parallel.py --retry-unresolved --labels-file`. See
  `../data/witnesses/README.md`.

* `list_unresolved.py` lists the groups whose b_M and b_T are computed but
  whose b_W is still `\N`, per ordering (`--ordering disc|prp|both`), with
  `--summary` for counts per degree and `--labels-only` for a file that
  `run_parallel.py --labels-file` accepts.

* `fill_abstract_data.py` fills `../data/abstract/data.txt` with the prp
  b-constants already computed for transitive groups in `../data/degree<n>.txt`.
  The abstract group of each transitive group comes from the LMFDB
  (`gps_transitive.abstract_label`, which also covers groups such as
  `177843714048000.a`), or from Magma's `IdentifyGroup` with `--labels magma`,
  or from both with `--labels both`. It fills only unknown values, and reports
  any conflict. Run it again whenever the degree files have new prp values
  (`--dry-run` only reports, `--degrees` limits the degrees).

* `add_lmfdb_abstract_rows.py` adds a blank row to `../data/abstract/data.txt`
  for every abstract group in the LMFDB that is not in it yet, including
  labels such as `2016.a` (`--small-group-labels-only` leaves those out). It
  uses `from lmf import db` (lmfdb-lite), or `from lmfdb import db`. It never
  changes existing rows (`--dry-run` only reports, `--labels-file` reads
  labels from a file instead).
