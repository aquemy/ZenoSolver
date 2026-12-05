| E15's crossed instances, $t \ge p + 2$ | Instances | Whole front exact, before → after | Fastest point certified, before → after | Gaps certified, before → after | Fronts that change |
|---|--:|--:|--:|--:|--:|
| `asymmetric-between-hubs` | 15,400 | 72.2% → 82.0% | 87.8% → 97.2% | 79.6% → 82.0% | 2,105 |
| `ns-crossed` | 15,400 | 76.6% → 81.7% | 95.4% → 99.5% | 80.5% → 81.2% | 1,001 |
| both families | 30,800 | 74.4% → 81.9% | 91.6% → 98.4% | 80.1% → 81.6% | 3,106 |
| both, two planes or more | 25,200 | 68.7% → 77.8% | 89.7% → 98.0% | 71.7% → 74.0% | 3,106 |
| both, $t - p = 2$ | 7,000 | 70.5% → 92.4% | 80.1% → 99.6% | 90.4% → 96.9% | 1,716 |
| both, $t - p = 3$ | 7,000 | 72.7% → 80.0% | 91.6% → 98.5% | 87.1% → 88.8% | 847 |
| both, $t - p = 4$ | 7,000 | 77.9% → 81.7% | 94.1% → 97.2% | 89.1% → 89.5% | 466 |
| both, $t - p = 6$ | 7,000 | 78.7% → 78.8% | 97.3% → 97.4% | 79.4% → 79.4% | 42 |
| both, $t - p = 8$ | 1,400 | 70.1% → 70.1% | 100.0% → 100.0% | 47.5% → 47.4% | 18 |
| both, $t - p = 12$ | 1,400 | 66.5% → 66.4% | 100.0% → 100.0% | 29.3% → 29.0% | 17 |

| $t - p$ | Searched | Finished within the work limit | Stopped at the work limit | With sets of routes left unfinished | Seconds of the search, median (indicative) |
|--:|--:|--:|--:|--:|--:|
| 2 | 2,065 | 1,364 | 698 | 4 | 5.9 ms |
| 3 | 1,908 | 630 | 1,263 | 40 | 141 ms |
| 4 | 1,545 | 107 | 1,363 | 703 | 180 ms |
| 6 | 1,489 | 0 | 1,475 | 1,487 | 227 ms |
| 8 | 419 | 0 | 419 | 419 | 278 ms |
| 12 | 470 | 0 | 470 | 470 | 342 ms |

| E18's items that lacked a plan | Items | Plan found | Of which certified |
|---|--:|--:|--:|
| all | 344 | 337 | 286 of 337 |
| `asymmetric-between-hubs` | 166 | 166 | 142 of 166 |
| `ns-crossed` | 178 | 171 | 144 of 171 |
| $t - p = 2$ | 260 | 260 | 221 of 260 |
| $t - p = 3$ | 55 | 48 | 39 of 48 |
| $t - p = 4$ | 29 | 29 | 26 of 29 |
| fastest point | 185 | 185 | 179 of 185 |
| first gap | 44 | 44 | 31 of 44 |
| later gaps | 115 | 108 | 76 of 108 |

*Before* is `--switches thread-configs=off`; *after* is the default command, with the work limits `threadWork` 3,000,000 and `threadSetWork` 100,000. E15's instances: its crossed cells with $t \ge p + 2$, 30,800 instances; with one plane nothing is searched. Of the 250 fronts of E18 that lacked a plan, 249 have every plan after, and 207 are certified (0 before); the 7 items still missing are found with ten times both limits. Points that are the front of all plans (flow model, small instances with $t - p$ of 2 and 3), before → after: `asymmetric-between-hubs` 164 → 180 of 180; `ns-crossed` 436 → 450 of 450; no contradiction. Both checkers accept all 25,218 certificates of the after arm, 2,314 of which list the central flights of a thread configuration; of 2,230 mutated certificates, both reject the 2,006 that must be rejected. 7,616 plans of 924 second runs pass a simulator written in the experiment, and each second run repeats the first. 906 instances reached `--refine-seconds`; the 28 differences between the arms on them are counted apart.

