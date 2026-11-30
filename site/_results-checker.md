| Set | Certificates | Verdicts | Median | Slowest | Recorded |
|---|--:|---|--:|---|---|
| Lean `zeno-check`, test certificates (`lean/test/certificates`, versions 1 and 2) | 51 | 26 accepted, 25 rejected (each as expected) | 28 ms | 2.7 s (`accepted/v2-search-zero-city`) | 2026-11-30 |
| Lean `zeno-check`, version 2 certificates of random non-symmetric instances | 152 | 151 accepted, 1 rejected | 23 ms | 2.3 s (`v2-random/e1w2`) | 2026-11-24 |
| Lean `zeno-check`, certificates whose cities all survive the dominance merge | 8 | 8 accepted, 0 rejected | 185 ms | 12.5 s (`many-cities/n40t20p8C2D2r100`) | 2026-11-24 |
| C++ `zeno check`, test certificates | 25 | 13 accepted, 12 rejected (each as expected) | 2.1 ms | 5.1 ms (`accepted/forest-r25`) | 2026-11-24 |

The instance of `v2-random/e1w2` is also the test certificate `accepted/v2-balanced-e1w2`: recorded on 2026-11-30, the checker takes 96 ms on it.
