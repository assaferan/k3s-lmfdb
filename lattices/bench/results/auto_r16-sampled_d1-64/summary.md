# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `9f0cec213f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 16 | (16,0) | sage | 205 | 205 | 0/0/0 | 80.69 | 0.4067 | 0.617 | 6 |
| 16 | (16,0) | hanke | 205 | 205 | 0/0/0 | 35.92 | 0.1735 | 0.248 | 7 |
| 16 | (16,0) | hanke_split | 205 | 205 | 0/0/0 | 10.31 | 0.0309 | 0.209 | 10 |
| 16 | (16,0) | auto | 205 | 205 | 0/0/0 | 6.33 | 0.0270 | 0.071 | 9 |
| 16 | (16,0) | dh | 205 | 205 | 0/0/0 | 22.65 | 0.0755 | 0.486 | 9 |
| 16 | (16,0) | maxover_sage | 73 | 73 | 0/0/0 | 3.52 | 0.0483 | 0.088 | 6 |
| 16 | (16,0) | maxover_hanke | 73 | 73 | 0/0/0 | 2.08 | 0.0306 | 0.055 | 6 |
| 16 | (15,1) | sage | 205 | 205 | 0/0/0 | 87.33 | 0.4423 | 0.705 | 4 |
| 16 | (15,1) | hanke | 205 | 205 | 0/0/0 | 37.88 | 0.1831 | 0.276 | 7 |
| 16 | (15,1) | hanke_split | 205 | 205 | 0/0/0 | 11.75 | 0.0332 | 0.360 | 9 |
| 16 | (15,1) | auto | 205 | 205 | 0/0/0 | 5.93 | 0.0274 | 0.080 | 10 |
| 16 | (15,1) | dh | 205 | 205 | 0/0/0 | 26.08 | 0.0772 | 0.555 | 9 |
| 16 | (15,1) | maxover_sage | 72 | 72 | 0/0/0 | 3.90 | 0.0522 | 0.128 | 4 |
| 16 | (15,1) | maxover_hanke | 72 | 72 | 0/0/0 | 2.16 | 0.0319 | 0.074 | 4 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 16 | (16,0) | sage / hanke | 2.17x | 205 |
| 16 | (16,0) | sage / dh | 4.55x | 205 |
| 16 | (16,0) | hanke / dh | 2.09x | 205 |
| 16 | (16,0) | hanke / hanke_split | 4.78x | 205 |
| 16 | (16,0) | dh / hanke_split | 2.29x | 205 |
| 16 | (16,0) | hanke_split / auto | 1.34x | 205 |
| 16 | (16,0) | dh / auto | 3.06x | 205 |
| 16 | (16,0) | sage / auto | 13.92x | 205 |
| 16 | (16,0) | maxover_sage / maxover_hanke | 1.63x | 73 |
| 16 | (15,1) | sage / hanke | 2.24x | 205 |
| 16 | (15,1) | sage / dh | 4.51x | 205 |
| 16 | (15,1) | hanke / dh | 2.02x | 205 |
| 16 | (15,1) | hanke / hanke_split | 4.61x | 205 |
| 16 | (15,1) | dh / hanke_split | 2.29x | 205 |
| 16 | (15,1) | hanke_split / auto | 1.56x | 205 |
| 16 | (15,1) | dh / auto | 3.58x | 205 |
| 16 | (15,1) | sage / auto | 16.14x | 205 |
| 16 | (15,1) | maxover_sage / maxover_hanke | 1.83x | 72 |
| all |  | sage / hanke | 2.21x | 410 |
| all |  | sage / dh | 4.53x | 410 |
| all |  | hanke / dh | 2.05x | 410 |
| all |  | hanke / hanke_split | 4.70x | 410 |
| all |  | dh / hanke_split | 2.29x | 410 |
| all |  | hanke_split / auto | 1.45x | 410 |
| all |  | dh / auto | 3.31x | 410 |
| all |  | sage / auto | 14.99x | 410 |
| all |  | maxover_sage / maxover_hanke | 1.73x | 145 |
