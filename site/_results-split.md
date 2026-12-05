| Gaps of E18's class c | Gaps | Closed by a tree [95% interval] |
|---|--:|--:|
| both families | 2,111 | 93.2% [92.0, 94.2] |
| `asymmetric-between-hubs` | 72 | 83.3% [73.1, 90.2] |
| `ns-crossed` | 2,039 | 93.5% [92.4, 94.5] |
| $t - p = 1$ | 106 | 84.9% [76.9, 90.5] |
| $t - p = 2$ | 226 | 85.8% [80.7, 89.8] |
| $t - p = 3$ | 883 | 92.8% [90.9, 94.3] |
| $t - p = 4$ | 896 | 96.4% [95.0, 97.5] |
| $p = 2$ | 1,151 | 94.3% [92.8, 95.5] |
| $p = 3$ | 692 | 93.4% [91.3, 95.0] |
| $p = 4$ | 268 | 88.1% [83.6, 91.4] |
| $n = 2$ | 87 | 96.6% [90.4, 98.8] |
| $n = 3$ | 378 | 95.0% [92.3, 96.8] |
| $n = 4$ | 543 | 94.3% [92.0, 96.0] |
| $n = 5$ | 542 | 92.1% [89.5, 94.1] |
| $n = 6$ | 561 | 91.4% [88.8, 93.5] |

| E18's diagnosis of the gap | Gaps | Closed by a tree |
|---|--:|--:|
| one split on the landings of a city, prices in both cases | 1,540 | 1,535 (99.7%) |
| no such split | 571 | 432 (75.7%) |
| one split of any of its four kinds, prices in both cases | 1,630 | 1,596 (97.9%) |
| no such split of any of its four kinds | 481 | 371 (77.1%) |

| Mutation | Mutants | Must be rejected | Rejected by both checkers |
|---|--:|--:|--:|
| E8's seven (a point dropped, a cost or a makespan lowered, a leg shifted, a passenger changed, an assumption dropped, a gap weakened to `relaxed`) | 1,765 | 1,460 | 1,760 |
| the token `T` removed | 300 | 300 | 300 |
| the charges of a leaf dropped | 300 | 300 | 300 |
| the prices of a leaf halved | 292 | 258 | 258 |
| the denominator of a leaf doubled | 300 | 282 | 282 |
| the two cases of a branch swapped | 300 | 300 | 300 |
| the number of a branch moved by one | 300 | 296 | 296 |
| a branch replaced by one of its cases | 300 | 294 | 294 |
| the level lowered by one | 300 | 300 | 300 |

Items: the 2,111 gaps of E18's class c, on 583 fronts, solved again by E15's command; none is certified without a tree. `zeno` accepts all 1,967 trees that the search returns. The other 144 gaps have no tree: at each the search ends at a fractional plan whose numbers of landings are whole in every city it may split on (19 of them also met the limit on the programs). 1,219 trees split on one city, the others on 2 to 6; a tree has 2 cases at the median, 8 at the 90% quantile and 30 at most; the search of a gap takes 7 linear programs and 40 ms at the median (indicative). Whole fronts exact: 0 without the trees, 462 of 583 (79.2%) with them (`asymmetric-between-hubs` 37 of 49; `ns-crossed` 425 of 534). Both checkers accept all 462 certificates, 39 of which list central flights; of 4,157 mutated certificates, from 300 of them, both reject the 3,790 that must be rejected. A mutated tree must be rejected when it no longer reaches the cost of its gap, by a third evaluation written in the experiment. Beyond those, both also reject the 300 gaps weakened to `relaxed`, which the experiment does not require.

The fixed case `asymmetric-between-hubs.M.d2.c1k-0000` ($n = 4$, $t = 12$, $p = 4$, a map with durations in the hundreds) is beyond these sizes. It has 47 points; without trees 34 of its 46 gaps are certified, and with its 12 trees (31 cases, found by the same search with longer limits) all 46: the front is exact, assuming `T`. `zeno check` accepts the certificate in 0.01 s and the Lean `zeno-check` in 0.16 s.

