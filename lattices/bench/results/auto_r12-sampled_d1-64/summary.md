# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `9f0cec213f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 12 | (12,0) | sage | 204 | 204 | 0/0/0 | 48.61 | 0.2529 | 0.372 | 6 |
| 12 | (12,0) | hanke | 204 | 204 | 0/0/0 | 20.04 | 0.0969 | 0.145 | 7 |
| 12 | (12,0) | hanke_split | 204 | 204 | 0/0/0 | 7.73 | 0.0267 | 0.123 | 9 |
| 12 | (12,0) | auto | 204 | 204 | 0/0/0 | 5.20 | 0.0249 | 0.049 | 9 |
| 12 | (12,0) | dh | 204 | 204 | 0/0/0 | 17.80 | 0.0690 | 0.284 | 8.5 |
| 12 | (12,0) | maxover_sage | 64 | 64 | 0/0/0 | 2.11 | 0.0334 | 0.056 | 4 |
| 12 | (12,0) | maxover_hanke | 64 | 64 | 0/0/0 | 1.12 | 0.0182 | 0.035 | 5 |
| 12 | (11,1) | sage | 205 | 205 | 0/0/0 | 46.93 | 0.2356 | 0.391 | 6 |
| 12 | (11,1) | hanke | 205 | 205 | 0/0/0 | 20.75 | 0.0994 | 0.146 | 7 |
| 12 | (11,1) | hanke_split | 205 | 205 | 0/0/0 | 8.02 | 0.0292 | 0.134 | 10 |
| 12 | (11,1) | auto | 205 | 205 | 0/0/0 | 4.73 | 0.0217 | 0.066 | 12 |
| 12 | (11,1) | dh | 205 | 205 | 0/0/0 | 18.18 | 0.0643 | 0.286 | 10 |
| 12 | (11,1) | maxover_sage | 72 | 72 | 0/0/0 | 2.48 | 0.0337 | 0.075 | 5 |
| 12 | (11,1) | maxover_hanke | 72 | 72 | 0/0/0 | 1.24 | 0.0170 | 0.065 | 6 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 12 | (12,0) | sage / hanke | 2.36x | 204 |
| 12 | (12,0) | sage / dh | 3.18x | 204 |
| 12 | (12,0) | hanke / dh | 1.35x | 204 |
| 12 | (12,0) | hanke / hanke_split | 3.13x | 204 |
| 12 | (12,0) | dh / hanke_split | 2.32x | 204 |
| 12 | (12,0) | hanke_split / auto | 1.31x | 204 |
| 12 | (12,0) | dh / auto | 3.03x | 204 |
| 12 | (12,0) | sage / auto | 9.64x | 204 |
| 12 | (12,0) | maxover_sage / maxover_hanke | 1.90x | 64 |
| 12 | (11,1) | sage / hanke | 2.20x | 205 |
| 12 | (11,1) | sage / dh | 3.00x | 205 |
| 12 | (11,1) | hanke / dh | 1.37x | 205 |
| 12 | (11,1) | hanke / hanke_split | 3.14x | 205 |
| 12 | (11,1) | dh / hanke_split | 2.30x | 205 |
| 12 | (11,1) | hanke_split / auto | 1.53x | 205 |
| 12 | (11,1) | dh / auto | 3.52x | 205 |
| 12 | (11,1) | sage / auto | 10.56x | 205 |
| 12 | (11,1) | maxover_sage / maxover_hanke | 2.05x | 72 |
| all |  | sage / hanke | 2.28x | 409 |
| all |  | sage / dh | 3.09x | 409 |
| all |  | hanke / dh | 1.36x | 409 |
| all |  | hanke / hanke_split | 3.14x | 409 |
| all |  | dh / hanke_split | 2.31x | 409 |
| all |  | hanke_split / auto | 1.41x | 409 |
| all |  | dh / auto | 3.26x | 409 |
| all |  | sage / auto | 10.09x | 409 |
| all |  | maxover_sage / maxover_hanke | 1.98x | 136 |
