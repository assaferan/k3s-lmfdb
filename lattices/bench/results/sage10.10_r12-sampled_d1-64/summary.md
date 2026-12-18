# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `134b2aee8d` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 12 | (12,0) | sage | 204 | 204 | 0/0/0 | 63.93 | 0.3121 | 0.652 | 6 |
| 12 | (12,0) | hanke | 204 | 204 | 0/0/0 | 27.23 | 0.1294 | 0.316 | 7 |
| 12 | (12,0) | hanke_split | 204 | 204 | 0/0/0 | 12.51 | 0.0462 | 0.250 | 9 |
| 12 | (12,0) | dh | 204 | 204 | 0/0/0 | 23.48 | 0.0879 | 0.389 | 8.5 |
| 12 | (12,0) | maxover_sage | 64 | 64 | 0/0/0 | 2.75 | 0.0340 | 0.112 | 4 |
| 12 | (12,0) | maxover_hanke | 64 | 64 | 0/0/0 | 1.24 | 0.0182 | 0.072 | 5 |
| 12 | (11,1) | sage | 205 | 205 | 0/0/0 | 64.49 | 0.3024 | 0.651 | 6 |
| 12 | (11,1) | hanke | 205 | 205 | 0/0/0 | 31.92 | 0.1472 | 0.344 | 7 |
| 12 | (11,1) | hanke_split | 205 | 205 | 0/0/0 | 12.86 | 0.0470 | 0.233 | 10 |
| 12 | (11,1) | dh | 205 | 205 | 0/0/0 | 28.69 | 0.1032 | 0.692 | 10 |
| 12 | (11,1) | maxover_sage | 72 | 72 | 0/0/0 | 3.22 | 0.0371 | 0.124 | 5 |
| 12 | (11,1) | maxover_hanke | 72 | 72 | 0/0/0 | 1.59 | 0.0189 | 0.119 | 6 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 12 | (12,0) | sage / hanke | 2.30x | 204 |
| 12 | (12,0) | sage / dh | 3.15x | 204 |
| 12 | (12,0) | hanke / dh | 1.37x | 204 |
| 12 | (12,0) | hanke / hanke_split | 2.65x | 204 |
| 12 | (12,0) | dh / hanke_split | 1.94x | 204 |
| 12 | (12,0) | maxover_sage / maxover_hanke | 2.12x | 64 |
| 12 | (11,1) | sage / hanke | 1.99x | 205 |
| 12 | (11,1) | sage / dh | 2.69x | 205 |
| 12 | (11,1) | hanke / dh | 1.35x | 205 |
| 12 | (11,1) | hanke / hanke_split | 2.97x | 205 |
| 12 | (11,1) | dh / hanke_split | 2.20x | 205 |
| 12 | (11,1) | maxover_sage / maxover_hanke | 2.14x | 72 |
| all |  | sage / hanke | 2.14x | 409 |
| all |  | sage / dh | 2.91x | 409 |
| all |  | hanke / dh | 1.36x | 409 |
| all |  | hanke / hanke_split | 2.81x | 409 |
| all |  | dh / hanke_split | 2.07x | 409 |
| all |  | maxover_sage / maxover_hanke | 2.13x | 136 |
