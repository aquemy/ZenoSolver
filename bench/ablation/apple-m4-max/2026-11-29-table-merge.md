# Ablation, 2026-11-29T22:48:43+01:00

Commit `422158e`, apple-m4-max-shared (Darwin arm64, 16 CPUs), 3 repetitions, timeout 300 s, extra arguments `-`.
Median wall time in seconds, and the speed-up over `off`. A cell is marked when the front differs or a bracket is contradicted (it must never be).

## sweep-sym-n

| Instance | off | table-merge | on | default | default-without-table-merge |
|---|---|---|---|---|---|
| F-n5 | 0.020 | 0.020 (×0.98) | 0.016 (×1.26) | 0.016 (×1.27) | 0.016 (×1.27) |
| F-n10 | 1.186 | 1.231 (×0.96) | 0.328 (×3.61) | 0.318 (×3.73) | 0.374 (×3.17) |
| F-n15 | 1.906 | 1.692 (×1.13) | 2.402 (×0.79) | 0.874 (×2.18) | 1.750 (×1.09) |
| F-n20 | 12.792 | 14.450 (×0.89) | 2.771 (×4.62) | 1.784 (×7.17) | 2.049 (×6.24) |
| F-n30 | 16.450 | 22.358 (×0.74) | 11.119 (×1.48) | 9.222 (×1.78) | 19.328 (×0.85) |
| G-n10 | 0.522 | 0.533 (×0.98) | 0.161 (×3.24) | 0.171 (×3.04) | 0.166 (×3.15) |
| G-n20 | 7.045 | 6.472 (×1.09) | 0.458 (×15.39) | 0.442 (×15.95) | 0.402 (×17.54) |
| G-n40 | 0.414 | 0.441 (×0.94) | 0.286 (×1.45) | 0.258 (×1.61) | 0.196 (×2.12) |
