# Genus representative benchmark

- Sage: SageMath 10.10
- Commit: `134b2aee8d` (uncommitted changes)
- Machine: Darwin arm64, 14 CPUs
- Dets 1:64, timeout 600s, jobs 10, sample 4, all genera

Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + wrong answers (wrong = Genus(output) differs from the input symbol). 'median max entry' is the median over genera of the largest |entry| of the output Gram matrix: dh LLL-reduces its output, sage and hanke do not.

| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |
|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|
| 16 | (16,0) | sage | 205 | 205 | 0/0/0 | 86.07 | 0.4265 | 0.745 | 6 |
| 16 | (16,0) | hanke | 205 | 205 | 0/0/0 | 38.95 | 0.1838 | 0.332 | 7 |
| 16 | (16,0) | hanke_split | 205 | 205 | 0/0/0 | 11.63 | 0.0319 | 0.414 | 10 |
| 16 | (16,0) | dh | 205 | 205 | 0/0/0 | 24.84 | 0.0814 | 0.481 | 9 |
| 16 | (16,0) | maxover_sage | 73 | 73 | 0/0/0 | 3.74 | 0.0484 | 0.134 | 6 |
| 16 | (16,0) | maxover_hanke | 73 | 73 | 0/0/0 | 2.10 | 0.0317 | 0.055 | 6 |
| 16 | (15,1) | sage | 205 | 205 | 0/0/0 | 83.93 | 0.4348 | 0.609 | 4 |
| 16 | (15,1) | hanke | 205 | 205 | 0/0/0 | 36.02 | 0.1741 | 0.358 | 7 |
| 16 | (15,1) | hanke_split | 205 | 205 | 0/0/0 | 10.91 | 0.0314 | 0.399 | 9 |
| 16 | (15,1) | dh | 205 | 205 | 0/0/0 | 25.63 | 0.0771 | 0.567 | 9 |
| 16 | (15,1) | maxover_sage | 72 | 72 | 0/0/0 | 3.63 | 0.0498 | 0.116 | 4 |
| 16 | (15,1) | maxover_hanke | 72 | 72 | 0/0/0 | 2.12 | 0.0302 | 0.085 | 4 |

## Paired speedups

Geometric mean of time(baseline) / time(method) over genera where both succeeded.

| rank | sig | comparison | speedup | pairs |
|---:|:---:|:---|---:|---:|
| 16 | (16,0) | sage / hanke | 2.14x | 205 |
| 16 | (16,0) | sage / dh | 4.50x | 205 |
| 16 | (16,0) | hanke / dh | 2.10x | 205 |
| 16 | (16,0) | hanke / hanke_split | 4.83x | 205 |
| 16 | (16,0) | dh / hanke_split | 2.30x | 205 |
| 16 | (16,0) | maxover_sage / maxover_hanke | 1.69x | 73 |
| 16 | (15,1) | sage / hanke | 2.26x | 205 |
| 16 | (15,1) | sage / dh | 4.39x | 205 |
| 16 | (15,1) | hanke / dh | 1.94x | 205 |
| 16 | (15,1) | hanke / hanke_split | 4.69x | 205 |
| 16 | (15,1) | dh / hanke_split | 2.42x | 205 |
| 16 | (15,1) | maxover_sage / maxover_hanke | 1.78x | 72 |
| all |  | sage / hanke | 2.20x | 410 |
| all |  | sage / dh | 4.45x | 410 |
| all |  | hanke / dh | 2.02x | 410 |
| all |  | hanke / hanke_split | 4.76x | 410 |
| all |  | dh / hanke_split | 2.36x | 410 |
| all |  | maxover_sage / maxover_hanke | 1.74x | 145 |
