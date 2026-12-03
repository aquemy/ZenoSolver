| Family | Kind | Instances | Whole front exact, before → after | Fastest point certified, before → after | Fronts the new plans change | Certificates that list central flights | Median time, before → after (indicative) |
|---|---|--:|--:|--:|--:|--:|---|
| `asymmetric-between-hubs` | crossed | 2,800 | 506 → 951 | 593 → 1,418 | 2,061 | 445 | 12 ms → 14 ms |
| `ns-crossed` | crossed | 2,800 | 1,133 → 1,663 | 1,567 → 2,193 | 1,247 | 530 | 7.1 ms → 4.0 ms |
| `asymmetric-beyond-goal` | control, aligned | 560 | 560 → 560 | 560 → 560 | 0 | 0 | 5.8 ms → 3.3 ms |
| `ns-aligned` | control, aligned | 560 | 560 → 560 | 560 → 560 | 0 | 0 | 5.7 ms → 2.9 ms |

Cells: E15's cells with t = p + 1 and p ≥ 2: n in [2, 3, 4, 5, 6, 8, 12], p in [2, 3, 4, 6]; 28 cells per family. *Before* is `--switches run-configs=off`, the solver of E15, and its counts equal E15's committed ones; *after* is the default command. A front counts as exact when `zeno` reports it exact and both checkers accept its certificate; they accept all 3,734 certificates of the after arm.

| Question | Instances | Result |
|---|--:|---|
| Are the points the front of all plans, central flights included (flow model, `asymmetric-between-hubs`)? | 180 sampled | before 86, after 180 |
| Are the points the front of all plans, central flights included (flow model, `ns-crossed`)? | 600 sampled | before 416, after 600 |
| Does the flow model contradict a certified gap or fastest point, in either arm? | 4,900 gaps and fastest points | 0 contradictions |
| Does a plan fail a simulator written in the experiment, which knows the central flights? | 29,858 plans of the crossed families | none |
| Does a checker accept a mutated certificate that must be rejected? | 1,375 of 1,524 mutants of 156 certificates that list central flights | 0 accepted |
