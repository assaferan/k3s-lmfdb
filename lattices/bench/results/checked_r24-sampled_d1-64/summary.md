# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `dac092cb5f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 24 | (24,0) | sage | 205 | 205 | 0/0/0 | 196.25 | 1.0001 | 1.727 | 6 |
| 24 | (24,0) | hanke | 205 | 205 | 0/0/0 | 104.05 | 0.5034 | 0.741 | 8 |
| 24 | (24,0) | hanke_split | 205 | 205 | 0/0/0 | 21.76 | 0.0362 | 0.591 | 10 |
| 24 | (24,0) | auto | 205 | 205 | 0/0/0 | 8.55 | 0.0387 | 0.085 | 9 |
| 24 | (24,0) | dh | 205 | 205 | 0/0/0 | 49.64 | 0.0899 | 1.455 | 9 |
| 24 | (24,0) | maxover_sage | 73 | 73 | 0/0/0 | 7.11 | 0.0990 | 0.182 | 6 |
| 24 | (24,0) | maxover_hanke | 73 | 73 | 0/0/0 | 5.92 | 0.0938 | 0.152 | 6 |
| 24 | (23,1) | sage | 205 | 205 | 0/0/0 | 224.96 | 1.0900 | 1.911 | 4 |
| 24 | (23,1) | hanke | 205 | 205 | 0/0/0 | 117.46 | 0.5584 | 0.883 | 8 |
| 24 | (23,1) | hanke_split | 205 | 205 | 0/0/0 | 26.04 | 0.0404 | 0.855 | 9 |
| 24 | (23,1) | auto | 205 | 205 | 0/0/0 | 7.53 | 0.0358 | 0.068 | 10 |
| 24 | (23,1) | dh | 205 | 205 | 0/0/0 | 61.67 | 0.1011 | 1.715 | 9 |
| 24 | (23,1) | maxover_sage | 72 | 72 | 0/0/0 | 8.28 | 0.1092 | 0.245 | 4 |
| 24 | (23,1) | maxover_hanke | 72 | 72 | 0/0/0 | 6.23 | 0.0938 | 0.195 | 4 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 24 | (24,0) | sage / hanke | 1.83x | 205 |
| 24 | (24,0) | sage / dh | 7.79x | 205 |
| 24 | (24,0) | hanke / dh | 4.25x | 205 |
| 24 | (24,0) | hanke / hanke_split | 10.39x | 205 |
| 24 | (24,0) | dh / hanke_split | 2.44x | 205 |
| 24 | (24,0) | hanke_split / auto | 1.24x | 205 |
| 24 | (24,0) | dh / auto | 3.02x | 205 |
| 24 | (24,0) | sage / auto | 23.55x | 205 |
| 24 | (24,0) | maxover_sage / maxover_hanke | 1.21x | 73 |
| 24 | (23,1) | sage / hanke | 1.86x | 205 |
| 24 | (23,1) | sage / dh | 7.43x | 205 |
| 24 | (23,1) | hanke / dh | 3.98x | 205 |
| 24 | (23,1) | hanke / hanke_split | 10.00x | 205 |
| 24 | (23,1) | dh / hanke_split | 2.51x | 205 |
| 24 | (23,1) | hanke_split / auto | 1.62x | 205 |
| 24 | (23,1) | dh / auto | 4.05x | 205 |
| 24 | (23,1) | sage / auto | 30.10x | 205 |
| 24 | (23,1) | maxover_sage / maxover_hanke | 1.36x | 72 |
| all |  | sage / hanke | 1.85x | 410 |
| all |  | sage / dh | 7.61x | 410 |
| all |  | hanke / dh | 4.12x | 410 |
| all |  | hanke / hanke_split | 10.19x | 410 |
| all |  | dh / hanke_split | 2.48x | 410 |
| all |  | hanke_split / auto | 1.41x | 410 |
| all |  | dh / auto | 3.50x | 410 |
| all |  | sage / auto | 26.62x | 410 |
| all |  | maxover_sage / maxover_hanke | 1.28x | 145 |
