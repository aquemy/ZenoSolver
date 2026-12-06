| Set | Certificates | Verdicts | Median | Slowest | Recorded |
|---|--:|---|--:|---|---|
| Lean `zeno-check`, test certificates (`lean/test/certificates`, versions 1, 2 and 3) | 342 | 82 accepted, 260 rejected (each as expected) | 25 ms | 2.7 s (`accepted/v2-search-zero-city`) | 2026-12-06 |
| Lean `zeno-check`, version 2 certificates of random non-symmetric instances | 152 | 152 accepted, 0 rejected | 31 ms | 239 ms (`v2-random/prop57`) | 2026-11-30 |
| Lean `zeno-check`, certificates whose cities all survive the dominance merge | 8 | 8 accepted, 0 rejected | 185 ms | 12.5 s (`many-cities/n40t20p8C2D2r100`) | 2026-11-24 |
| C++ `zeno check`, test certificates | 342 | 82 accepted, 260 rejected (each as expected) | 2.1 ms | 3.7 ms (`accepted/forest-r240`) | 2026-12-06 |
| Lean `zeno-check`, `bench/certificates/n5t10p3C2E1W3r100.cert` (99 points; gaps: 89 balanced, 7 lagrangian, 2 roles) | 1 | 1 accepted, 0 rejected | 70.8 s | 70.8 s, median of 3 runs | 2026-11-30 |
| C++ `zeno check`, `bench/certificates/n5t10p3C2E1W3r100.cert` (99 points; gaps: 89 balanced, 7 lagrangian, 2 roles) | 1 | 1 accepted, 0 rejected | 11.7 s | 11.7 s, median of 3 runs | 2026-11-30 |
