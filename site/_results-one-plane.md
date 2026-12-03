| Family | Kind | Instances | Exact before | Exact after | Certificates accepted by both checkers, after | Median time, before and after (indicative) |
|---|---|--:|--:|--:|--:|---|
| `asymmetric-between-hubs` | crossed | 4,200 | 2,381 | 4,200 | 4,200 of 4,200 | 5.9 ms, 3.0 ms |
| `ns-crossed` | crossed | 4,200 | 2,421 | 4,200 | 4,200 of 4,200 | 5.6 ms, 2.9 ms |
| `asymmetric-beyond-goal` | aligned | 840 | 840 | 840 | 840 of 840 | 5.3 ms, 2.9 ms |
| `ns-aligned` | aligned | 840 | 840 | 840 | 840 of 840 | 5.2 ms, 2.9 ms |

Cells: E15's cells with p = 1: n in [2, 3, 4, 5, 6, 8, 12], t in [1, 2, 3, 4, 5, 7]; 42 cells per family. *Before* is the solver of E15, and its counts equal E15's committed ones; *after* is the default command, whose certificates use the `odd` bound under `H`.

| Question | Instances | Result |
|---|--:|---|
| Does a checker accept a mutated certificate that must be rejected? | 3,128 of 3,830 mutants of 423 certificates | 0 accepted |
| Does the flow model of all plans contradict an `odd` bound? | 135 sampled, 295 gaps and fastest points | 0 contradictions |
