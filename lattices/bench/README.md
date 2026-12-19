# Genus representative benchmark

`bench_genus_reps.py` measures the practical side of "Efficient enumeration of
quadratic lattices" (Assaf, Chen, Garg, Wang; arXiv:2601.18990). It produces
one lattice in each genus of a given rank, signature and determinant with each
of the methods the paper analyses:

| method | what runs | code |
|---|---|---|
| `sage` | Sage's `representative()`: Brandhorst's implementation of Kirschmer's method, with Sage's maximal overlattice | Sage |
| `hanke` | the same, with the maximal overlattice replaced by Hanke's Algorithm 4.6. This is what the pipeline's listing stage runs | [`hanke_full.py`](../hanke_full.py) |
| `dh` | Dubey–Holenstein | [`lasVegas.py`](../lasVegas.py) |
| `hanke_split` | split off `<1>^a + <-1>^b` only (Benny Wang's reduction), then `hanke` on the rest | [`genus_representative.py`](../genus_representative.py) |
| `auto` | Split-Representative: split off the largest unimodular `I_{a,b}` or `U^j + E8^i`, then `hanke` on the rest. This is what `genus_representative.representative()` runs by default | [`genus_representative.py`](../genus_representative.py) |
| `maxover` | maximal overlattice on its own, Sage's against Hanke's, on the same input lattices | both |

Every output is checked outside the timed region: `Genus(rep)` must equal the
input symbol, and for `maxover` the two maximal overlattices must lie in the same
genus. A wrong answer is reported as a failure, never as a time.

## Reproducing

From `lattices/`, with Sage 10.x:

```sh
sage -python bench/bench_genus_reps.py run --ranks 4:10 --dets 1:64 --nminus 0,1 \
    --timeout 300 -j 10 --out bench/results/r4-10_d1-64
sage -python bench/bench_genus_reps.py summarize bench/results/r4-10_d1-64
```

`run` writes one CSV per (method, signature, determinant) cell under
`<out>/raw/`, with one row per genus. Each row holds the time, the status
(`ok`, `timeout`, `error` or `wrong`), and the largest entry of the output Gram
matrix. A rerun skips cells that are already complete, so an interrupted run
resumes. `<out>/run.json` records the arguments, the Sage version, the git
commit and the machine.

`summarize` writes:

- `summary.md`: per rank and signature, the number of genera, failures, and
  total, median and maximum time per method. It also gives paired speedups, the
  geometric mean over genera where both methods succeeded, and lists every error
  and wrong answer.
- `summary.tex`: the timing table as a `booktabs` tabular for the paper.
- `scaling.md`: the slope of log(cumulative time for all det ≤ D) against log D.
  It can be read beside the bound in Theorem 1.2, but that theorem gives an upper
  bound, not a prediction.

## Figures

```sh
sage -python bench/plot_genus_reps.py bench/results/checked_r4-10_d1-64 \
    bench/results/checked_r{12,14,16,18,20,24,28}-sampled_d1-64 \
    --out bench/results/figures --det-ranks 10,28
```

reads `raw/` or `raw.tar.xz` from each directory and writes `rank.pdf`
(geometric mean time per genus against rank, even and odd genera), one
`det_rank<n>.pdf` per `--det-ranks` (cumulative time against D) and `table.tex`
(total time per rank and method). The figures in `results/figures` come from
the `checked_*` run (Sage 10.10; ranks 12-28 sample 4 genera per determinant
and signature, `--sample 4 --timeout 600`). Only `auto` was run at dac092c,
where it checks its own output; the other methods' raw CSVs were copied from
the run at 9f0cec2, since their code did not change. That run, including
`auto` without the check, is in the history at 9fa8013. Its `run.json` says
`"dirty": true` because the results directories were untracked in that
worktree; no code differed from dac092c. Since Sage's genus `==` ignores the
signature (`Genus(E8) == Genus(-E8)`), the check in these runs did not compare
signatures. Every output of `sage`, `hanke`, `dh` and `auto` (37120 in all) was
later recomputed and its signature checked: all were correct. The check now
compares signatures too.

## Things that affect the numbers

- Each method runs in its own process, because `hanke` monkey-patches a Sage
  class and Sage caches a representative on its genus symbol. Each process
  warms up on a genus outside the grid first, so one-time costs (imports,
  loading PARI's `qfsolve.gp`) are not charged to the first genus.
- `-j` runs cells in parallel. Values near the core count slow every cell down,
  so use the same `-j` for runs you compare, and say which `-j` you used when
  you report timings.
- `dh` falls back to Sage's `representative()` below rank 4, so its rank ≤ 3
  rows do not measure Dubey–Holenstein.
- `dh` LLL-reduces its output and `sage`/`hanke` do not. The summary's
  "median max entry" column shows the difference in output size.
- `lasVegas.py` on `main` does not include the last Dubey–Holenstein commit,
  which is still only on `BennyFork` (`0a4a6c6`).
