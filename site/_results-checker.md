| Set | Certificates | Verdicts | Median | Slowest | Recorded |
|---|--:|---|--:|---|---|
| Lean `zeno-check`, test certificates (`lean/test/certificates`, versions 1 and 2) | 51 | 26 accepted, 25 rejected (each as expected) | 28 ms | 2.7 s (`accepted/v2-search-zero-city`) | 2026-11-30 |
| Lean `zeno-check`, version 2 certificates of random non-symmetric instances | 152 | 152 accepted, 0 rejected | 31 ms | 239 ms (`v2-random/prop57`) | 2026-11-30 |
| Lean `zeno-check`, certificates whose cities all survive the dominance merge | 8 | 8 accepted, 0 rejected | 185 ms | 12.5 s (`many-cities/n40t20p8C2D2r100`) | 2026-11-24 |
| C++ `zeno check`, test certificates | 25 | 13 accepted, 12 rejected (each as expected) | 2.1 ms | 5.1 ms (`accepted/forest-r25`) | 2026-11-24 |
