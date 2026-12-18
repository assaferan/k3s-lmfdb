# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `dac092cb5f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 20 | (20,0) | sage | 204 | 204 | 0/0/0 | 147.50 | 0.7534 | 1.354 | 6 |
| 20 | (20,0) | hanke | 204 | 204 | 0/0/0 | 75.31 | 0.3554 | 0.573 | 7.5 |
| 20 | (20,0) | hanke_split | 204 | 204 | 0/0/0 | 18.02 | 0.0370 | 0.521 | 9 |
| 20 | (20,0) | auto | 204 | 204 | 0/0/0 | 7.09 | 0.0331 | 0.068 | 9 |
| 20 | (20,0) | dh | 204 | 204 | 0/0/0 | 41.85 | 0.0984 | 1.063 | 8.5 |
| 20 | (20,0) | maxover_sage | 64 | 64 | 0/0/0 | 5.75 | 0.0832 | 0.220 | 4 |
| 20 | (20,0) | maxover_hanke | 64 | 64 | 0/0/0 | 4.76 | 0.0728 | 0.258 | 5 |
| 20 | (19,1) | sage | 205 | 205 | 0/0/0 | 123.40 | 0.6252 | 0.900 | 6 |
| 20 | (19,1) | hanke | 205 | 205 | 0/0/0 | 66.29 | 0.3177 | 0.527 | 8 |
| 20 | (19,1) | hanke_split | 205 | 205 | 0/0/0 | 16.64 | 0.0316 | 0.491 | 10 |
| 20 | (19,1) | auto | 205 | 205 | 0/0/0 | 6.35 | 0.0297 | 0.067 | 12 |
| 20 | (19,1) | dh | 205 | 205 | 0/0/0 | 37.38 | 0.0819 | 0.929 | 10 |
| 20 | (19,1) | maxover_sage | 72 | 72 | 0/0/0 | 5.58 | 0.0755 | 0.228 | 5 |
| 20 | (19,1) | maxover_hanke | 72 | 72 | 0/0/0 | 3.71 | 0.0561 | 0.100 | 6 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 20 | (20,0) | sage / hanke | 1.90x | 204 |
| 20 | (20,0) | sage / dh | 5.61x | 204 |
| 20 | (20,0) | hanke / dh | 2.95x | 204 |
| 20 | (20,0) | hanke / hanke_split | 7.70x | 204 |
| 20 | (20,0) | dh / hanke_split | 2.61x | 204 |
| 20 | (20,0) | hanke_split / auto | 1.41x | 204 |
| 20 | (20,0) | dh / auto | 3.69x | 204 |
| 20 | (20,0) | sage / auto | 20.70x | 204 |
| 20 | (20,0) | maxover_sage / maxover_hanke | 1.30x | 64 |
| 20 | (19,1) | sage / hanke | 1.81x | 205 |
| 20 | (19,1) | sage / dh | 5.40x | 205 |
| 20 | (19,1) | hanke / dh | 2.98x | 205 |
| 20 | (19,1) | hanke / hanke_split | 7.31x | 205 |
| 20 | (19,1) | dh / hanke_split | 2.45x | 205 |
| 20 | (19,1) | hanke_split / auto | 1.50x | 205 |
| 20 | (19,1) | dh / auto | 3.67x | 205 |
| 20 | (19,1) | sage / auto | 19.83x | 205 |
| 20 | (19,1) | maxover_sage / maxover_hanke | 1.54x | 72 |
| all |  | sage / hanke | 1.86x | 409 |
| all |  | sage / dh | 5.50x | 409 |
| all |  | hanke / dh | 2.96x | 409 |
| all |  | hanke / hanke_split | 7.50x | 409 |
| all |  | dh / hanke_split | 2.53x | 409 |
| all |  | hanke_split / auto | 1.45x | 409 |
| all |  | dh / auto | 3.68x | 409 |
| all |  | sage / auto | 20.26x | 409 |
| all |  | maxover_sage / maxover_hanke | 1.43x | 136 |
