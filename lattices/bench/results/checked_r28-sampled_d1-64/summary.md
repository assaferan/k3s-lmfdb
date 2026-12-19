# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `dac092cb5f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 28 | (28,0) | sage | 204 | 204 | 0/0/0 | 284.11 | 1.4459 | 2.296 | 6 |
| 28 | (28,0) | hanke | 204 | 204 | 0/0/0 | 176.15 | 0.8562 | 1.163 | 8.5 |
| 28 | (28,0) | hanke_split | 204 | 204 | 0/0/0 | 32.60 | 0.0326 | 0.961 | 10 |
| 28 | (28,0) | auto | 204 | 204 | 0/0/0 | 8.04 | 0.0380 | 0.077 | 9 |
| 28 | (28,0) | dh | 204 | 204 | 0/0/0 | 79.75 | 0.0961 | 2.298 | 8.5 |
| 28 | (28,0) | maxover_sage | 64 | 64 | 0/0/0 | 8.88 | 0.1380 | 0.252 | 4 |
| 28 | (28,0) | maxover_hanke | 64 | 64 | 0/0/0 | 8.81 | 0.1545 | 0.260 | 5 |
| 28 | (27,1) | sage | 205 | 205 | 0/0/0 | 243.75 | 1.2780 | 1.834 | 6 |
| 28 | (27,1) | hanke | 205 | 205 | 0/0/0 | 156.83 | 0.7629 | 1.015 | 9 |
| 28 | (27,1) | hanke_split | 205 | 205 | 0/0/0 | 28.45 | 0.0279 | 0.794 | 11 |
| 28 | (27,1) | auto | 205 | 205 | 0/0/0 | 7.55 | 0.0356 | 0.073 | 12 |
| 28 | (27,1) | dh | 205 | 205 | 0/0/0 | 70.07 | 0.0795 | 2.018 | 10 |
| 28 | (27,1) | maxover_sage | 72 | 72 | 0/0/0 | 8.92 | 0.1236 | 0.246 | 5 |
| 28 | (27,1) | maxover_hanke | 72 | 72 | 0/0/0 | 8.31 | 0.1388 | 0.205 | 6 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 28 | (28,0) | sage / hanke | 1.57x | 204 |
| 28 | (28,0) | sage / dh | 9.25x | 204 |
| 28 | (28,0) | hanke / dh | 5.89x | 204 |
| 28 | (28,0) | hanke / hanke_split | 16.94x | 204 |
| 28 | (28,0) | dh / hanke_split | 2.88x | 204 |
| 28 | (28,0) | hanke_split / auto | 1.33x | 204 |
| 28 | (28,0) | dh / auto | 3.81x | 204 |
| 28 | (28,0) | sage / auto | 35.26x | 204 |
| 28 | (28,0) | maxover_sage / maxover_hanke | 1.08x | 64 |
| 28 | (27,1) | sage / hanke | 1.51x | 205 |
| 28 | (27,1) | sage / dh | 8.95x | 205 |
| 28 | (27,1) | hanke / dh | 5.92x | 205 |
| 28 | (27,1) | hanke / hanke_split | 17.23x | 205 |
| 28 | (27,1) | dh / hanke_split | 2.91x | 205 |
| 28 | (27,1) | hanke_split / auto | 1.25x | 205 |
| 28 | (27,1) | dh / auto | 3.63x | 205 |
| 28 | (27,1) | sage / auto | 32.50x | 205 |
| 28 | (27,1) | maxover_sage / maxover_hanke | 1.16x | 72 |
| all |  | sage / hanke | 1.54x | 409 |
| all |  | sage / dh | 9.10x | 409 |
| all |  | hanke / dh | 5.91x | 409 |
| all |  | hanke / hanke_split | 17.08x | 409 |
| all |  | dh / hanke_split | 2.89x | 409 |
| all |  | hanke_split / auto | 1.29x | 409 |
| all |  | dh / auto | 3.72x | 409 |
| all |  | sage / auto | 33.85x | 409 |
| all |  | maxover_sage / maxover_hanke | 1.13x | 136 |
