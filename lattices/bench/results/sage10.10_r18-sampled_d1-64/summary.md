# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `134b2aee8d` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 18 | (18,0) | sage | 205 | 205 | 0/0/0 | 91.15 | 0.4811 | 0.770 | 7 |
| 18 | (18,0) | hanke | 205 | 205 | 0/0/0 | 45.83 | 0.2242 | 0.296 | 9 |
| 18 | (18,0) | hanke_split | 205 | 205 | 0/0/0 | 11.74 | 0.0287 | 0.256 | 10 |
| 18 | (18,0) | dh | 205 | 205 | 0/0/0 | 26.79 | 0.0704 | 0.571 | 9 |
| 18 | (18,0) | maxover_sage | 72 | 72 | 0/0/0 | 4.31 | 0.0575 | 0.143 | 5 |
| 18 | (18,0) | maxover_hanke | 72 | 72 | 0/0/0 | 2.70 | 0.0410 | 0.062 | 6 |
| 18 | (17,1) | sage | 205 | 205 | 0/0/0 | 99.72 | 0.4994 | 0.764 | 6 |
| 18 | (17,1) | hanke | 205 | 205 | 0/0/0 | 46.58 | 0.2288 | 0.308 | 7 |
| 18 | (17,1) | hanke_split | 205 | 205 | 0/0/0 | 11.79 | 0.0288 | 0.364 | 12 |
| 18 | (17,1) | dh | 205 | 205 | 0/0/0 | 26.80 | 0.0701 | 1.036 | 10 |
| 18 | (17,1) | maxover_sage | 73 | 73 | 0/0/0 | 4.18 | 0.0562 | 0.111 | 6 |
| 18 | (17,1) | maxover_hanke | 73 | 73 | 0/0/0 | 2.60 | 0.0393 | 0.085 | 8 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 18 | (18,0) | sage / hanke | 1.92x | 205 |
| 18 | (18,0) | sage / dh | 4.90x | 205 |
| 18 | (18,0) | hanke / dh | 2.55x | 205 |
| 18 | (18,0) | hanke / hanke_split | 6.14x | 205 |
| 18 | (18,0) | dh / hanke_split | 2.41x | 205 |
| 18 | (18,0) | maxover_sage / maxover_hanke | 1.62x | 72 |
| 18 | (17,1) | sage / hanke | 2.07x | 205 |
| 18 | (17,1) | sage / dh | 5.38x | 205 |
| 18 | (17,1) | hanke / dh | 2.59x | 205 |
| 18 | (17,1) | hanke / hanke_split | 6.22x | 205 |
| 18 | (17,1) | dh / hanke_split | 2.40x | 205 |
| 18 | (17,1) | maxover_sage / maxover_hanke | 1.58x | 73 |
| all |  | sage / hanke | 2.00x | 410 |
| all |  | sage / dh | 5.13x | 410 |
| all |  | hanke / dh | 2.57x | 410 |
| all |  | hanke / hanke_split | 6.18x | 410 |
| all |  | dh / hanke_split | 2.40x | 410 |
| all |  | maxover_sage / maxover_hanke | 1.60x | 145 |
