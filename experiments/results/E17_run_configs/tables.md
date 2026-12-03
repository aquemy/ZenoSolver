# E17: the fronts of t = p + 1 before and after the run configurations

Written by `experiments/E17_run_configs/run.py` from its results; the numbers are those of `summary.json`.
*Before*: `--switches run-configs=off`. *After*: the default command. Shares with their counts.

## asymmetric-between-hubs (crossed; 2800 instances)

| Measure | Before | After |
|---|---|---|
| whole front certified exact (a certificate, both checkers) | 18.1% (506 of 2800) | 34.0% (951 of 2800) |
| front exact by zeno's bounds (certificate or not) | 18.1% (506 of 2800) | 34.0% (951 of 2800) |
| fastest point certified | 21.2% (593 of 2800) | 50.6% (1418 of 2800) |
| fastest achieved makespan = B (Theorem 7.2, computed here) | 15.8% (443 of 2800) | 64.8% (1813 of 2800) |
| fastest achieved makespan = W (the work bound) | 2.3% (64 of 2800) | 3.4% (95 of 2800) |
| width at the fast end, M_1 minus the best lower bound: mean over all fronts | 16.5629 | 9.7229 |
| the same over the fronts whose fastest point is not certified | 17.5147 | 8.178 |
| M_1 over the best lower bound, those fronts: median, 90%, max | 1.3778, 1.65, 1.95 | 1.1333, 1.38, 1.825 |
| achieved points | 12141 | 16596 |
| zeno's wall time: median, 90%, max (s) | 0.0122, 0.0611, 0.317 | 0.0139, 0.4524, 0.7082 |

| Where a front stands | Before | After |
|---|---|---|
| certified exact | 506 | 951 |
| reported exact without certificate | 0 | 0 |
| bracket: every gap certified, the fastest point not | 1098 | 445 |
| bracket: the fastest point certified, some gap not | 87 | 467 |
| bracket: neither | 1109 | 937 |

Fronts that the run configurations change: 73.6% (2061 of 2800); the fastest point is faster on 1975 of them. After the change they are: certified exact: 445, reported exact without certificate: 0, bracket: every gap certified, the fastest point not: 336, bracket: the fastest point certified, some gap not: 428, bracket: neither: 852.

Fronts with a plan that flies between central cities: 2061 (8000 points; 8000 points are run configurations). Enumeration complete on 75.4% (2110 of 2800). Plans re-simulated: 16596; dropped by zeno's simulator: 0.

Of the fronts that changed, after: 336 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 208 of them (0 with no plan that flies between central cities) and above B on 128. The fastest point is not certified on 1188 in all, and is B on 605 of them (397 of the 852 that also have an uncertified gap).

Of all the fronts, after: 445 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 215 of them (7 with no plan that flies between central cities) and above B on 230. The fastest point is not certified on 1382 in all, and is B on 613 of them (398 of the 937 that also have an uncertified gap).

| n | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 55% | 82% | 55% | 82% | 56% | 83% | 46% | 88% | 100% |
| 3 | 33% | 59% | 33% | 59% | 37% | 70% | 31% | 83% | 100% |
| 4 | 18% | 41% | 18% | 41% | 22% | 58% | 16% | 75% | 100% |
| 5 | 12% | 26% | 12% | 26% | 17% | 52% | 12% | 63% | 100% |
| 6 | 5% | 18% | 5% | 18% | 8% | 41% | 5% | 60% | 89% |
| 8 | 2% | 8% | 2% | 8% | 4% | 30% | 2% | 50% | 31% |
| 12 | 2% | 3% | 2% | 3% | 4% | 20% | 0% | 35% | 8% |

| p | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 32% | 35% | 32% | 35% | 39% | 48% | 17% | 21% | 66% |
| 3 | 13% | 35% | 13% | 35% | 15% | 44% | 16% | 58% | 74% |
| 4 | 14% | 35% | 14% | 35% | 16% | 54% | 16% | 82% | 80% |
| 6 | 13% | 31% | 13% | 31% | 14% | 57% | 15% | 98% | 82% |

## ns-crossed (crossed; 2800 instances)

| Measure | Before | After |
|---|---|---|
| whole front certified exact (a certificate, both checkers) | 40.5% (1133 of 2800) | 59.4% (1663 of 2800) |
| front exact by zeno's bounds (certificate or not) | 40.5% (1133 of 2800) | 59.4% (1663 of 2800) |
| fastest point certified | 56.0% (1567 of 2800) | 78.3% (2193 of 2800) |
| fastest achieved makespan = B (Theorem 7.2, computed here) | 58.5% (1637 of 2800) | 89.7% (2511 of 2800) |
| fastest achieved makespan = W (the work bound) | 2.6% (74 of 2800) | 4.2% (119 of 2800) |
| width at the fast end, M_1 minus the best lower bound: mean over all fronts | 4.8218 | 4.035 |
| the same over the fronts whose fastest point is not certified | 5.8816 | 4.5222 |
| M_1 over the best lower bound, those fronts: median, 90%, max | 1.5, 1.7778, 2.0833 | 1.375, 1.7273, 2.0 |
| achieved points | 12121 | 13262 |
| zeno's wall time: median, 90%, max (s) | 0.0071, 0.0201, 0.1094 | 0.004, 0.2065, 0.5096 |

| Where a front stands | Before | After |
|---|---|---|
| certified exact | 1133 | 1663 |
| reported exact without certificate | 0 | 0 |
| bracket: every gap certified, the fastest point not | 785 | 304 |
| bracket: the fastest point certified, some gap not | 434 | 530 |
| bracket: neither | 448 | 303 |

Fronts that the run configurations change: 44.5% (1247 of 2800); the fastest point is faster on 948 of them. After the change they are: certified exact: 530, reported exact without certificate: 0, bracket: every gap certified, the fastest point not: 153, bracket: the fastest point certified, some gap not: 310, bracket: neither: 254.

Fronts with a plan that flies between central cities: 1247 (2391 points; 2391 points are run configurations). Enumeration complete on 90.9% (2544 of 2800). Plans re-simulated: 13262; dropped by zeno's simulator: 0.

Of the fronts that changed, after: 153 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 127 of them (0 with no plan that flies between central cities) and above B on 26. The fastest point is not certified on 407 in all, and is B on 339 of them (212 of the 254 that also have an uncertified gap).

Of all the fronts, after: 304 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 235 of them (108 with no plan that flies between central cities) and above B on 69. The fastest point is not certified on 607 in all, and is B on 470 of them (235 of the 303 that also have an uncertified gap).

| n | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 56% | 88% | 56% | 88% | 60% | 90% | 54% | 91% | 100% |
| 3 | 53% | 78% | 53% | 78% | 67% | 88% | 68% | 94% | 100% |
| 4 | 45% | 68% | 45% | 68% | 65% | 86% | 65% | 93% | 100% |
| 5 | 46% | 63% | 46% | 63% | 62% | 84% | 63% | 91% | 100% |
| 6 | 39% | 57% | 39% | 57% | 56% | 80% | 59% | 89% | 99% |
| 8 | 29% | 38% | 29% | 38% | 52% | 73% | 57% | 87% | 82% |
| 12 | 16% | 23% | 16% | 23% | 30% | 47% | 44% | 83% | 56% |

| p | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 58% | 64% | 58% | 64% | 74% | 83% | 57% | 66% | 87% |
| 3 | 36% | 59% | 36% | 59% | 53% | 77% | 61% | 94% | 92% |
| 4 | 35% | 59% | 35% | 59% | 49% | 78% | 58% | 99% | 92% |
| 6 | 34% | 55% | 34% | 55% | 48% | 75% | 57% | 100% | 93% |

## asymmetric-beyond-goal (control, aligned; 560 instances)

| Measure | Before | After |
|---|---|---|
| whole front certified exact (a certificate, both checkers) | 100.0% (560 of 560) | 100.0% (560 of 560) |
| front exact by zeno's bounds (certificate or not) | 100.0% (560 of 560) | 100.0% (560 of 560) |
| fastest point certified | 100.0% (560 of 560) | 100.0% (560 of 560) |
| fastest achieved makespan = B (Theorem 7.2, computed here) | 100.0% (560 of 560) | 100.0% (560 of 560) |
| fastest achieved makespan = W (the work bound) | 0.0% (0 of 560) | 0.0% (0 of 560) |
| width at the fast end, M_1 minus the best lower bound: mean over all fronts | 0.0 | 0.0 |
| the same over the fronts whose fastest point is not certified | None | None |
| M_1 over the best lower bound, those fronts: median, 90%, max | None, None, None | None, None, None |
| achieved points | 3095 | 3095 |
| zeno's wall time: median, 90%, max (s) | 0.0058, 0.0086, 0.0209 | 0.0033, 0.2062, 0.3904 |

| Where a front stands | Before | After |
|---|---|---|
| certified exact | 560 | 560 |
| reported exact without certificate | 0 | 0 |
| bracket: every gap certified, the fastest point not | 0 | 0 |
| bracket: the fastest point certified, some gap not | 0 | 0 |
| bracket: neither | 0 | 0 |

Fronts that the run configurations change: 0.0% (0 of 560); the fastest point is faster on 0 of them. After the change they are: certified exact: 0, reported exact without certificate: 0, bracket: every gap certified, the fastest point not: 0, bracket: the fastest point certified, some gap not: 0, bracket: neither: 0.

Fronts with a plan that flies between central cities: 0 (0 points; 0 points are run configurations). Enumeration complete on 80.0% (448 of 560). Plans re-simulated: 3095; dropped by zeno's simulator: 0.

Of the fronts that changed, after: 0 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 0 of them (0 with no plan that flies between central cities) and above B on 0. The fastest point is not certified on 0 in all, and is B on 0 of them (0 of the 0 that also have an uncertified gap).

Of all the fronts, after: 0 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 0 of them (0 with no plan that flies between central cities) and above B on 0. The fastest point is not certified on 0 in all, and is B on 0 of them (0 of the 0 that also have an uncertified gap).

| n | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 3 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 4 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 5 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 6 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 90% |
| 8 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 70% |
| 12 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 0% |

| p | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 82% |
| 3 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 80% |
| 4 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 80% |
| 6 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 78% |

## ns-aligned (control, aligned; 560 instances)

| Measure | Before | After |
|---|---|---|
| whole front certified exact (a certificate, both checkers) | 100.0% (560 of 560) | 100.0% (560 of 560) |
| front exact by zeno's bounds (certificate or not) | 100.0% (560 of 560) | 100.0% (560 of 560) |
| fastest point certified | 100.0% (560 of 560) | 100.0% (560 of 560) |
| fastest achieved makespan = B (Theorem 7.2, computed here) | 100.0% (560 of 560) | 100.0% (560 of 560) |
| fastest achieved makespan = W (the work bound) | 11.8% (66 of 560) | 11.8% (66 of 560) |
| width at the fast end, M_1 minus the best lower bound: mean over all fronts | 0.0 | 0.0 |
| the same over the fronts whose fastest point is not certified | None | None |
| M_1 over the best lower bound, those fronts: median, 90%, max | None, None, None | None, None, None |
| achieved points | 3135 | 3135 |
| zeno's wall time: median, 90%, max (s) | 0.0057, 0.0066, 0.012 | 0.0029, 0.047, 0.318 |

| Where a front stands | Before | After |
|---|---|---|
| certified exact | 560 | 560 |
| reported exact without certificate | 0 | 0 |
| bracket: every gap certified, the fastest point not | 0 | 0 |
| bracket: the fastest point certified, some gap not | 0 | 0 |
| bracket: neither | 0 | 0 |

Fronts that the run configurations change: 0.0% (0 of 560); the fastest point is faster on 0 of them. After the change they are: certified exact: 0, reported exact without certificate: 0, bracket: every gap certified, the fastest point not: 0, bracket: the fastest point certified, some gap not: 0, bracket: neither: 0.

Fronts with a plan that flies between central cities: 0 (0 points; 0 points are run configurations). Enumeration complete on 93.8% (525 of 560). Plans re-simulated: 3135; dropped by zeno's simulator: 0.

Of the fronts that changed, after: 0 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 0 of them (0 with no plan that flies between central cities) and above B on 0. The fastest point is not certified on 0 in all, and is B on 0 of them (0 of the 0 that also have an uncertified gap).

Of all the fronts, after: 0 are brackets only for lack of a bound at the fast end (every gap certified); the fastest point is B on 0 of them (0 with no plan that flies between central cities) and above B on 0. The fastest point is not certified on 0 in all, and is B on 0 of them (0 of the 0 that also have an uncertified gap).

| n | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 3 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 4 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 5 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 6 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% |
| 8 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 81% |
| 12 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 75% |

| p | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | fastest = B, before | after | enumeration complete |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 96% |
| 3 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 94% |
| 4 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 94% |
| 6 | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 100% | 91% |

## The flow model (the front of all plans, on the sample)

| Family | Arm | Fronts | Points are the front of all plans | A plan is missing | Unresolved | Fastest point is the fastest of all plans | Contradictions |
|---|---|---|---|---|---|---|---|
| ns-crossed | before | 600 | 69.3% (416 of 600) | 184 | 0 | 76.3% (458 of 600) | 0 |
| ns-crossed | after | 600 | 100.0% (600 of 600) | 0 | 0 | 100.0% (600 of 600) | 0 |
| asymmetric-between-hubs | before | 180 | 47.8% (86 of 180) | 94 | 0 | 49.4% (89 of 180) | 0 |
| asymmetric-between-hubs | after | 180 | 100.0% (180 of 180) | 0 | 0 | 100.0% (180 of 180) | 0 |

## E15's committed counts on the same cells (crossed families)

| Family | Cells | E15: exact | Before arm: exact | E15: fastest certified | Before arm: fastest certified |
|---|---|---|---|---|---|
| asymmetric-between-hubs | 28 | 506 | 506 | 593 | 593 |
| ns-crossed | 28 | 1133 | 1133 | 1567 | 1567 |

## The after arm on the solver without central certificates (commit 9c42615) and now

| Family | Certified exact then | Exact by the bounds without certificate then | Certified exact now | Certificates with central flights now | Exact without certificate now |
|---|---|---|---|---|---|
| asymmetric-between-hubs | 506 | 445 | 951 | 445 | 0 |
| ns-crossed | 1133 | 530 | 1663 | 530 | 0 |

## Mutants of 156 certificates that list central flights (2 from the corpus)

| Mutation | Mutants | Must be rejected | Rejected by zeno check | Rejected by the Lean checker |
|---|---|---|---|---|
| drop-point | 149 | 149 | 149 | 149 |
| lower-cost | 134 | 134 | 134 | 134 |
| lower-makespan | 156 | 156 | 156 | 156 |
| weaken-gap | 149 | 0 | 149 | 149 |
| central-leg-longer | 156 | 156 | 156 | 156 |
| central-entry-removed | 156 | 156 | 156 | 156 |
| central-entry-changed | 156 | 156 | 156 | 156 |
| central-entry-below-T | 156 | 156 | 156 | 156 |
| central-entry-twice | 156 | 156 | 156 | 156 |
| passenger-two-planes | 156 | 156 | 156 | 156 |

Accepted although they must be rejected: 0. Verdicts that differ between the two checkers: 0.
