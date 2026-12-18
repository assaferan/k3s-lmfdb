# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `9f0cec213f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 14 | (14,0) | sage | 205 | 205 | 0/0/0 | 64.65 | 0.3405 | 0.502 | 4 |
| 14 | (14,0) | hanke | 205 | 205 | 0/0/0 | 26.39 | 0.1272 | 0.174 | 7 |
| 14 | (14,0) | hanke_split | 205 | 205 | 0/0/0 | 8.97 | 0.0283 | 0.157 | 8 |
| 14 | (14,0) | auto | 205 | 205 | 0/0/0 | 5.85 | 0.0269 | 0.078 | 8 |
| 14 | (14,0) | dh | 205 | 205 | 0/0/0 | 20.41 | 0.0630 | 0.384 | 9 |
| 14 | (14,0) | maxover_sage | 72 | 72 | 0/0/0 | 3.04 | 0.0405 | 0.114 | 4 |
| 14 | (14,0) | maxover_hanke | 72 | 72 | 0/0/0 | 1.58 | 0.0242 | 0.037 | 4 |
| 14 | (13,1) | sage | 204 | 204 | 0/0/0 | 61.77 | 0.3243 | 0.498 | 6 |
| 14 | (13,1) | hanke | 204 | 204 | 0/0/0 | 27.14 | 0.1312 | 0.200 | 8 |
| 14 | (13,1) | hanke_split | 204 | 204 | 0/0/0 | 9.18 | 0.0305 | 0.167 | 10 |
| 14 | (13,1) | auto | 204 | 204 | 0/0/0 | 4.77 | 0.0240 | 0.042 | 11 |
| 14 | (13,1) | dh | 204 | 204 | 0/0/0 | 20.39 | 0.0643 | 0.392 | 9 |
| 14 | (13,1) | maxover_sage | 64 | 64 | 0/0/0 | 2.64 | 0.0410 | 0.102 | 4 |
| 14 | (13,1) | maxover_hanke | 64 | 64 | 0/0/0 | 1.49 | 0.0241 | 0.065 | 4 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 14 | (14,0) | sage / hanke | 2.37x | 205 |
| 14 | (14,0) | sage / dh | 4.07x | 205 |
| 14 | (14,0) | hanke / dh | 1.71x | 205 |
| 14 | (14,0) | hanke / hanke_split | 3.82x | 205 |
| 14 | (14,0) | dh / hanke_split | 2.23x | 205 |
| 14 | (14,0) | hanke_split / auto | 1.29x | 205 |
| 14 | (14,0) | dh / auto | 2.87x | 205 |
| 14 | (14,0) | sage / auto | 11.66x | 205 |
| 14 | (14,0) | maxover_sage / maxover_hanke | 1.91x | 72 |
| 14 | (13,1) | sage / hanke | 2.22x | 204 |
| 14 | (13,1) | sage / dh | 3.93x | 204 |
| 14 | (13,1) | hanke / dh | 1.77x | 204 |
| 14 | (13,1) | hanke / hanke_split | 3.83x | 204 |
| 14 | (13,1) | dh / hanke_split | 2.16x | 204 |
| 14 | (13,1) | hanke_split / auto | 1.61x | 204 |
| 14 | (13,1) | dh / auto | 3.48x | 204 |
| 14 | (13,1) | sage / auto | 13.65x | 204 |
| 14 | (13,1) | maxover_sage / maxover_hanke | 1.80x | 64 |
| all |  | sage / hanke | 2.29x | 409 |
| all |  | sage / dh | 4.00x | 409 |
| all |  | hanke / dh | 1.74x | 409 |
| all |  | hanke / hanke_split | 3.82x | 409 |
| all |  | dh / hanke_split | 2.19x | 409 |
| all |  | hanke_split / auto | 1.44x | 409 |
| all |  | dh / auto | 3.16x | 409 |
| all |  | sage / auto | 12.62x | 409 |
| all |  | maxover_sage / maxover_hanke | 1.85x | 136 |
