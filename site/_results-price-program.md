| E15's crossed instances | Instances | Whole front exact, before → after | Fastest point certified, before → after | Gaps certified, before → after | Median time, before → after | 95% quantile of the time, before → after |
|---|--:|--:|--:|--:|--:|--:|
| `asymmetric-between-hubs` | 22,400 | 54.1% → 72.3% | 74.6% → 86.2% | 45.7% → 76.7% | 4.0 ms → 3.1 ms | 535 ms → 825 ms |
| `ns-crossed` | 22,400 | 65.4% → 79.7% | 88.7% → 94.9% | 59.5% → 82.0% | 3.2 ms → 2.9 ms | 282 ms → 235 ms |
| both families | 44,800 | 59.8% → 76.0% | 81.6% → 90.5% | 52.8% → 79.5% | 3.4 ms → 3.0 ms | 451 ms → 486 ms |
| both, two planes or more | 36,400 | 50.5% → 70.5% | 77.4% → 88.3% | 34.4% → 71.4% | 5.2 ms → 3.3 ms | 521 ms → 654 ms |

44,800 instances: E15's 100 draws in each of its 224 cells, on its two crossed families. *Before* is `--switches price-program=off`, the supergradient ascent alone: its whole fronts exact are E15's, plus those that the one-plane bound (E16) and the run configurations (E17) added; *after* is the default command. Both checkers accept all 37,544 certificates that the after arm writes, on these instances and on E18's. The times are one run per arm on a shared machine: indicative.

| By | Instances | Whole front exact, before → after |
|---|--:|--:|
| $n = 2$ | 6,400 | 79.3% → 89.5% |
| $n = 3$ | 6,400 | 68.0% → 83.2% |
| $n = 4$ | 6,400 | 60.7% → 77.5% |
| $n = 5$ | 6,400 | 57.1% → 74.8% |
| $n = 6$ | 6,400 | 54.2% → 73.4% |
| $n = 8$ | 6,400 | 51.1% → 70.2% |
| $n = 12$ | 6,400 | 47.7% → 63.4% |
| $p = 1$ | 8,400 | 100.0% → 100.0% |
| $p = 2$ | 8,400 | 53.9% → 76.8% |
| $p = 3$ | 8,400 | 51.7% → 69.6% |
| $p = 4$ | 9,800 | 47.5% → 69.7% |
| $p = 6$ | 9,800 | 49.5% → 66.4% |

| Items that `zeno` left uncertified on E18's instances, by E18's class | Items | Certified after |
|---|--:|--:|
| a: the flow model of all plans has a better plan | 344 | 0 |
| b1: prices of Proposition 3.8 exist | 3,687 | 3,687 |
| b2: prices exist on the instance's own central table only | 539 | 0 |
| c: beyond the fractional flow model | 2,112 | 0 |
| d: undecided | 36 | 0 |

4,680 instances, those of E18. The before arm leaves uncertified exactly E18's 6,718 items. Whole fronts exact: 2,745 before, 3,502 after.

E18's instances are draws of E15's cells, so the questions count them in both parts.

| Question | Instances, both parts | Result |
|---|--:|---|
| Is an item certified after one where the flow model of all plans has a better plan (E18's class a)? | 344 items of class a | 0 |
| Where neither run reached the time limit, do the arms differ in their points, or does an item certified before lose its certificate after? | 48,575 | 0 |
| Where a run reached the time limit (`--refine-seconds`), do they? | 905 | 7 with different points; 9 items certified before only |
| Does a checker accept a mutated certificate that must be rejected? | 2,208 of 2,566 mutants of 300 certificates with the program's prices | 0 accepted |
| Does an instance fail? | 49,480 | 0 |
