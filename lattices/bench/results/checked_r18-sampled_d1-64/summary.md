# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `dac092cb5f` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 18 | (18,0) | sage | 205 | 205 | 0/0/0 | 103.55 | 0.5358 | 0.897 | 7 |
| 18 | (18,0) | hanke | 205 | 205 | 0/0/0 | 52.84 | 0.2502 | 0.419 | 9 |
| 18 | (18,0) | hanke_split | 205 | 205 | 0/0/0 | 14.46 | 0.0364 | 0.396 | 10 |
| 18 | (18,0) | auto | 205 | 205 | 0/0/0 | 6.83 | 0.0303 | 0.113 | 9 |
| 18 | (18,0) | dh | 205 | 205 | 0/0/0 | 30.93 | 0.0800 | 0.776 | 9 |
| 18 | (18,0) | maxover_sage | 72 | 72 | 0/0/0 | 4.97 | 0.0656 | 0.228 | 5 |
| 18 | (18,0) | maxover_hanke | 72 | 72 | 0/0/0 | 3.10 | 0.0422 | 0.090 | 6 |
| 18 | (17,1) | sage | 205 | 205 | 0/0/0 | 112.83 | 0.5558 | 0.896 | 6 |
| 18 | (17,1) | hanke | 205 | 205 | 0/0/0 | 52.74 | 0.2544 | 0.382 | 7 |
| 18 | (17,1) | hanke_split | 205 | 205 | 0/0/0 | 14.34 | 0.0372 | 0.348 | 12 |
| 18 | (17,1) | auto | 205 | 205 | 0/0/0 | 6.34 | 0.0298 | 0.074 | 13 |
| 18 | (17,1) | dh | 205 | 205 | 0/0/0 | 31.09 | 0.0792 | 0.708 | 10 |
| 18 | (17,1) | maxover_sage | 73 | 73 | 0/0/0 | 4.87 | 0.0646 | 0.206 | 6 |
| 18 | (17,1) | maxover_hanke | 73 | 73 | 0/0/0 | 2.87 | 0.0435 | 0.079 | 8 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 18 | (18,0) | sage / hanke | 1.90x | 205 |
| 18 | (18,0) | sage / dh | 4.93x | 205 |
| 18 | (18,0) | hanke / dh | 2.60x | 205 |
| 18 | (18,0) | hanke / hanke_split | 5.75x | 205 |
| 18 | (18,0) | dh / hanke_split | 2.21x | 205 |
| 18 | (18,0) | hanke_split / auto | 1.43x | 205 |
| 18 | (18,0) | dh / auto | 3.16x | 205 |
| 18 | (18,0) | sage / auto | 15.59x | 205 |
| 18 | (18,0) | maxover_sage / maxover_hanke | 1.62x | 72 |
| 18 | (17,1) | sage / hanke | 2.08x | 205 |
| 18 | (17,1) | sage / dh | 5.31x | 205 |
| 18 | (17,1) | hanke / dh | 2.56x | 205 |
| 18 | (17,1) | hanke / hanke_split | 5.54x | 205 |
| 18 | (17,1) | dh / hanke_split | 2.17x | 205 |
| 18 | (17,1) | hanke_split / auto | 1.60x | 205 |
| 18 | (17,1) | dh / auto | 3.46x | 205 |
| 18 | (17,1) | sage / auto | 18.37x | 205 |
| 18 | (17,1) | maxover_sage / maxover_hanke | 1.64x | 73 |
| all |  | sage / hanke | 1.99x | 410 |
| all |  | sage / dh | 5.12x | 410 |
| all |  | hanke / dh | 2.58x | 410 |
| all |  | hanke / hanke_split | 5.65x | 410 |
| all |  | dh / hanke_split | 2.19x | 410 |
| all |  | hanke_split / auto | 1.51x | 410 |
| all |  | dh / auto | 3.31x | 410 |
| all |  | sage / auto | 16.92x | 410 |
| all |  | maxover_sage / maxover_hanke | 1.63x | 145 |
