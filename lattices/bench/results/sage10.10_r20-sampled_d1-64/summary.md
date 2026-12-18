# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `134b2aee8d` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 20 | (20,0) | sage | 204 | 204 | 0/0/0 | 115.84 | 0.6199 | 0.828 | 6 |
| 20 | (20,0) | hanke | 204 | 204 | 0/0/0 | 58.07 | 0.2834 | 0.374 | 7.5 |
| 20 | (20,0) | hanke_split | 204 | 204 | 0/0/0 | 13.34 | 0.0269 | 0.316 | 9 |
| 20 | (20,0) | dh | 204 | 204 | 0/0/0 | 31.51 | 0.0753 | 0.746 | 8.5 |
| 20 | (20,0) | maxover_sage | 64 | 64 | 0/0/0 | 4.24 | 0.0659 | 0.114 | 4 |
| 20 | (20,0) | maxover_hanke | 64 | 64 | 0/0/0 | 3.23 | 0.0559 | 0.096 | 5 |
| 20 | (19,1) | sage | 205 | 205 | 0/0/0 | 113.99 | 0.5896 | 0.856 | 6 |
| 20 | (19,1) | hanke | 205 | 205 | 0/0/0 | 60.54 | 0.2946 | 0.420 | 8 |
| 20 | (19,1) | hanke_split | 205 | 205 | 0/0/0 | 14.15 | 0.0274 | 0.329 | 10 |
| 20 | (19,1) | dh | 205 | 205 | 0/0/0 | 33.89 | 0.0747 | 1.180 | 10 |
| 20 | (19,1) | maxover_sage | 72 | 72 | 0/0/0 | 4.90 | 0.0683 | 0.164 | 5 |
| 20 | (19,1) | maxover_hanke | 72 | 72 | 0/0/0 | 3.39 | 0.0538 | 0.094 | 6 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 20 | (20,0) | sage / hanke | 1.93x | 204 |
| 20 | (20,0) | sage / dh | 5.83x | 204 |
| 20 | (20,0) | hanke / dh | 3.02x | 204 |
| 20 | (20,0) | hanke / hanke_split | 8.01x | 204 |
| 20 | (20,0) | dh / hanke_split | 2.65x | 204 |
| 20 | (20,0) | maxover_sage / maxover_hanke | 1.37x | 64 |
| 20 | (19,1) | sage / hanke | 1.83x | 205 |
| 20 | (19,1) | sage / dh | 5.50x | 205 |
| 20 | (19,1) | hanke / dh | 3.01x | 205 |
| 20 | (19,1) | hanke / hanke_split | 7.90x | 205 |
| 20 | (19,1) | dh / hanke_split | 2.62x | 205 |
| 20 | (19,1) | maxover_sage / maxover_hanke | 1.50x | 72 |
| all |  | sage / hanke | 1.88x | 409 |
| all |  | sage / dh | 5.66x | 409 |
| all |  | hanke / dh | 3.02x | 409 |
| all |  | hanke / hanke_split | 7.95x | 409 |
| all |  | dh / hanke_split | 2.64x | 409 |
| all |  | maxover_sage / maxover_hanke | 1.44x | 136 |
