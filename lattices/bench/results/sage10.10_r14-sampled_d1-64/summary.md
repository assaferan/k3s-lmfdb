# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `134b2aee8d` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 14 | (14,0) | sage | 205 | 205 | 0/0/0 | 84.07 | 0.4003 | 0.824 | 4 |
| 14 | (14,0) | hanke | 205 | 205 | 0/0/0 | 36.17 | 0.1608 | 0.384 | 7 |
| 14 | (14,0) | hanke_split | 205 | 205 | 0/0/0 | 12.99 | 0.0429 | 0.271 | 8 |
| 14 | (14,0) | dh | 205 | 205 | 0/0/0 | 26.94 | 0.0848 | 0.638 | 9 |
| 14 | (14,0) | maxover_sage | 72 | 72 | 0/0/0 | 3.68 | 0.0422 | 0.189 | 4 |
| 14 | (14,0) | maxover_hanke | 72 | 72 | 0/0/0 | 1.75 | 0.0236 | 0.101 | 4 |
| 14 | (13,1) | sage | 204 | 204 | 0/0/0 | 78.21 | 0.3733 | 0.806 | 6 |
| 14 | (13,1) | hanke | 204 | 204 | 0/0/0 | 36.41 | 0.1772 | 0.300 | 8 |
| 14 | (13,1) | hanke_split | 204 | 204 | 0/0/0 | 13.77 | 0.0431 | 0.301 | 10 |
| 14 | (13,1) | dh | 204 | 204 | 0/0/0 | 29.07 | 0.0813 | 0.719 | 9 |
| 14 | (13,1) | maxover_sage | 64 | 64 | 0/0/0 | 3.83 | 0.0537 | 0.161 | 4 |
| 14 | (13,1) | maxover_hanke | 64 | 64 | 0/0/0 | 1.80 | 0.0260 | 0.172 | 4 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 14 | (14,0) | sage / hanke | 2.28x | 205 |
| 14 | (14,0) | sage / dh | 4.05x | 205 |
| 14 | (14,0) | hanke / dh | 1.77x | 205 |
| 14 | (14,0) | hanke / hanke_split | 3.64x | 205 |
| 14 | (14,0) | dh / hanke_split | 2.05x | 205 |
| 14 | (14,0) | maxover_sage / maxover_hanke | 2.03x | 72 |
| 14 | (13,1) | sage / hanke | 2.10x | 204 |
| 14 | (13,1) | sage / dh | 3.67x | 204 |
| 14 | (13,1) | hanke / dh | 1.75x | 204 |
| 14 | (13,1) | hanke / hanke_split | 3.50x | 204 |
| 14 | (13,1) | dh / hanke_split | 2.01x | 204 |
| 14 | (13,1) | maxover_sage / maxover_hanke | 2.19x | 64 |
| all |  | sage / hanke | 2.19x | 409 |
| all |  | sage / dh | 3.85x | 409 |
| all |  | hanke / dh | 1.76x | 409 |
| all |  | hanke / hanke_split | 3.57x | 409 |
| all |  | dh / hanke_split | 2.03x | 409 |
| all |  | maxover_sage / maxover_hanke | 2.11x | 136 |
