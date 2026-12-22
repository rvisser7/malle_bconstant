# Data of $b$-constants

_This folder is work-in-progress_

Data on the computed $b$-constants is given in this folder.

There is one file per degree, `degree<n>.txt`,  containing exactly one row for each transitive group of degree $n$ (labels nT1, nT2, etc.) contained in the LMFDB database.

Each file is formatted to be easily uploadable into a PostgreSQL database using [psycodict](https://github.com/roed314/psycodict). The first line always consists of the column headers, the second line is the postgres data type for each corresponding column, and the third line is empty.  The fourth line onwards contains the $b$-constant data, given in the same order as the column headers (separated by `|`).  Data which could not be computed is recorded as `\N` (PostgreSQL null marker).

| Column | Type | Description |
| --- | --- | --- |
| `label` | text | the LMFDB label nTt of the Galois group G |
| `malle_b` | smallint | Malle's original conjectured $b$ (for discriminant ordering) |
| `malle_turkelli_b` | smallint | Turkelli's conjectured $b$ (for discriminant ordering) |
| `malle_wang_b` | smallint | Wang's conjectured $b$ (for discriminant ordering) |
| `malle_b_status` | smallint | An integer which encodes the relationship between the three $b$ above |
| `malle_b_prp` | integer | Malle's original conjectured $b$ (for product of ramified primes ordering) |
| `malle_turkelli_b_prp` | integer | Turkelli's conjectured $b$ (for product of ramified primes ordering) |
| `malle_wang_b_prp` | integer | Wang's conjectured $b$ (for product of ramified primes ordering) |
| `malle_b_status_prp` | smallint | An integer which encodes the relationship between the three $b$ above  |       


For a fixed ordering write $b_M$, $b_W$, $b_T$ for Malle's, Wang's, and Türkelli's constants. These always satisfy $b_M \le b_W \le b_T$, and the status column records which of the inequalities are strict:
 
| Value | Meaning |
| --- | --- |
| `0` | $b_M = b_W = b_T$ |
| `1` | $b_M < b_W = b_T$ |
| `2` | $b_M = b_W < b_T$ |
| `3` | $b_M < b_W < b_T$ |
| `4` | $b_M < b_T$ and $b_W$ unknown |
| `\N` | the relationship could not be determined |

Status `3` can appear with `malle_wang_b` (or `malle_wang_b_prp`) equal to `\N`: the computed bracket for $b_W$ can prove $b_M < b_W < b_T$ without pinning $b_W$ down.

The three prp $b$ columns are `integer`, not `smallint`. prp $b$-constants of large groups exceed the `smallint` maximum of 32,767: for example $b_M(S_{43}) = p(43) - 1 = 63{,}260$ (43T10) and 44T564 has $b = 95{,}326$. A database created with `smallint` prp columns needs `ALTER TABLE ... ALTER COLUMN ... TYPE integer` for these three columns before the data is loaded. The discriminant columns stay `smallint` (the largest value is 31).

## Abstract groups

`abstract/data.txt` has the prp columns only, for abstract groups, with
their LMFDB labels: `n.i` for `SmallGroup(n, i)` (as in GAP and Magma), and
labels such as `2016.a` for groups that are not in the small groups database.
It covers every order up to 2000 except the orders above 500 that are
divisible by 128, and every other group in the LMFDB (added with
`python3 scripts/add_lmfdb_abstract_rows.py`). Rows are sorted by order, with
the labels `n.i` of an order before its labels `n.a`, `n.b`, ... In the prp
ordering the three b-constants depend only on the abstract group, so the
values come from two places:

* `python3 scripts/fill_abstract_data.py` copies them from the transitive
  groups in the degree files, using the abstract group that the LMFDB gives
  for each transitive group;
* `python3 run_parallel.py --abstract` computes the rows that are still `\N`
  in Magma (`magma/compute_prp_abstract.m`), with the same options as for the
  degree files, e.g. `--orders 1-200`, `--phase1-only` or
  `--retry-unresolved`.
