# E22, case splits on the landings: tables

Written by `run.py` from `summary.json`; shares with 95% Wilson intervals are there.

## A. The gaps of E18's class c

2111 gaps on 583 fronts (583 resolved).

| State today | Gaps |
|---|---|
| no tree | 144 |
| tree | 1967 |

Searched: 2111. Closed by a tree that zeno accepts: 1967 of 2111 (93%).

| Group | Closed by a tree |
|---|---|
| asymmetric-between-hubs | 60 of 72 (83%) |
| ns-crossed | 1907 of 2039 (94%) |
| r = 1 | 90 of 106 (85%) |
| r = 2 | 194 of 226 (86%) |
| r = 3 | 819 of 883 (93%) |
| r = 4 | 864 of 896 (96%) |
| n = 2 | 84 of 87 (97%) |
| n = 3 | 359 of 378 (95%) |
| n = 4 | 512 of 543 (94%) |
| n = 5 | 499 of 542 (92%) |
| n = 6 | 513 of 561 (91%) |
| p = 2 | 1085 of 1151 (94%) |
| p = 3 | 646 of 692 (93%) |
| p = 4 | 236 of 268 (88%) |

| Against E18's splits with prices | Closed by a tree |
|---|---|
| e18 no such split | 432 of 571 (76%) |
| e18 none of its four kinds | 371 of 481 (77%) |
| e18 one split on landings with prices | 1535 of 1540 (100%) |
| e18 some split with prices of its four kinds | 1596 of 1630 (98%) |

| Why no tree | Gaps |
|---|---|
| a fractional plan with whole numbers of landings in the cities of the splits | 125 |
| a fractional plan with whole numbers of landings in the cities of the splits; limit on the programs | 19 |

## The trees

1967 trees. Leaves: median 2, 90% quantile 8, most 30. Tokens in the certificate: median 135, most 2950. Linear programs per gap searched: median 7, most 70; seconds per gap: median 0.04, 90% quantile 0.28, most 6.31.

| Longest chain of branches | Trees |
|---|---|
| 1 | 1219 |
| 2 | 131 |
| 3 | 186 |
| 4 | 156 |
| 5 | 111 |
| 6 | 70 |
| 7 | 39 |
| 8 | 21 |
| 9 | 24 |
| 10 | 5 |
| 11 | 3 |
| 12 | 2 |

| Cities split on | Trees |
|---|---|
| 1 | 1219 |
| 2 | 157 |
| 3 | 324 |
| 4 | 165 |
| 5 | 80 |
| 6 | 22 |

| Largest denominator of a leaf | Trees |
|---|---|
| 1 | 690 |
| 2 | 262 |
| 3 | 285 |
| 4 | 154 |
| 5 | 238 |
| 6 | 54 |
| 8 | 47 |
| 10 | 33 |
| 12 | 29 |
| 15 | 26 |
| 20 | 25 |
| 24 | 14 |
| 30 | 21 |
| 60 | 42 |
| 120 | 36 |
| 360 | 11 |

## The fronts

583 fronts with a gap searched; exact before: 0; exact with the trees: 462 of 583 (79%).

| Family | Exact with the trees |
|---|---|
| `asymmetric-between-hubs` | 37 of 49 (76%) |
| `ns-crossed` | 425 of 534 (80%) |

Certificates written: 462, 462 with the kind `split` (39 of them list central flights); accepted by both checkers: 462. Bytes of a certificate with the kind: median 4587, most 38169.

## B. Mutants

300 certificates that use the kind `split`, 4157 mutants, 3790 that must be rejected.

| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |
|---|---|---|---|---|
| change-passenger | 284 | 284 | 284 | 284 |
| double-denominator | 300 | 282 | 282 | 282 |
| drop-T | 300 | 300 | 300 | 300 |
| drop-assumption | 0 | 0 | 0 | 0 |
| drop-charges | 300 | 300 | 300 | 300 |
| drop-point | 300 | 300 | 300 | 300 |
| halve-prices | 292 | 258 | 258 | 258 |
| lower-cost | 297 | 297 | 297 | 297 |
| lower-makespan | 300 | 300 | 300 | 300 |
| prune-case | 300 | 294 | 294 | 294 |
| shift-branch | 300 | 296 | 296 | 296 |
| shift-leg | 284 | 279 | 279 | 279 |
| shift-level | 300 | 300 | 300 | 300 |
| swap-cases | 300 | 300 | 300 | 300 |
| weaken-gap | 300 | 0 | 300 | 300 |

Accepted although they must be rejected: 0. Mutants on which the two checkers disagree: 0.

## C. The fixed case

`asymmetric-between-hubs.M.d2.c1k-0000`: 12 trees.

| | Points | Gaps certified | Front exact | Kinds of the gaps |
|---|---|---|---|---|
| without the trees | 47 | 34 of 46 | no | 12 balanced, 34 price |
| with the trees | 47 | 46 of 46 | yes | 34 price, 12 split |

The trees have 31 cases in all, and at most 3 branches on a chain. Certificate: 41215 bytes; `zeno check` accepts it in 0.01 s, Lean `zeno-check` accepts it in 0.16 s.
