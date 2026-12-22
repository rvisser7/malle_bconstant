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
  It needs Magma, whose `IdentifyGroup` gives the small group label of each
  transitive group. It fills only unknown values, and reports any conflict. Run
  it again whenever the degree files have new prp values (`--dry-run` only
  reports, `--degrees` limits the degrees).

* `add_lmfdb_abstract_rows.py` adds a blank row to `../data/abstract/data.txt`
  for every abstract group of order above 2000 in the LMFDB with a small group
  label `n.i` (not `2016.a`, say), using `from lmfdb import db` like
  `generate_degree32_file.py`. It never changes existing rows (`--dry-run`
  only reports, `--labels-file` reads labels from a file instead).
