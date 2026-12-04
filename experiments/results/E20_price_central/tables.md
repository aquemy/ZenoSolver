# E20, the price bound on the instance's central flights: tables

Written by `run.py` from `summary.json` (commit `2fd8aac`). *Before*: `zeno --switches price-central=off` (the price bound on the least central table that (T) allows only). *After*: the default command (then the linear program of the prices on the instance's table, for what is left). Shares with 95% Wilson intervals, in percent. Times are wall-clock seconds of one run per arm on a shared machine, in milliseconds: indicative.

## A. E18's instances

4680 instances, 3031 fastest points and gaps uncertified before. Items uncertified before that differ from E18's committed items other than class b1: 0.

### Items uncertified before, by E18's class: certified after

| E18's class | Certified after |
|---|---|
| a: a plan is missing | 0 of 344 (0% [0, 1]) |
| b1: prices of Proposition 3.8 exist on the least table | none |
| b2: prices on the instance's table only | 539 of 539 (100% [99, 100]) |
| c: beyond the fractional model | 0 of 2112 (0% [0, 0]) |
| d: undecided | 0 of 36 (0% [0, 10]) |
| not an item of E18 | none |

Items of class b2 still uncertified: 0 (none).

### Class b2, certified after. By family

| | Certified after |
|---|---|
| asymmetric-between-hubs | 333 of 333 (100% [99, 100]) |
| ns-crossed | 206 of 206 (100% [98, 100]) |

### Class b2, certified after. By position

| | Certified after |
|---|---|
| fastest point | 290 of 290 (100% [99, 100]) |
| first gap | 103 of 103 (100% [96, 100]) |
| later gaps | 146 of 146 (100% [97, 100]) |

### Class b2, certified after. By r = t − p

| | Certified after |
|---|---|
| r = 1 | 445 of 445 (100% [99, 100]) |
| r = 2 | 66 of 66 (100% [94, 100]) |
| r = 3 | 14 of 14 (100% [78, 100]) |
| r = 4 | 14 of 14 (100% [78, 100]) |

### Class b2, certified after. By n

| | Certified after |
|---|---|
| n = 2 | 66 of 66 (100% [94, 100]) |
| n = 3 | 158 of 158 (100% [98, 100]) |
| n = 4 | 197 of 197 (100% [98, 100]) |
| n = 5 | 56 of 56 (100% [94, 100]) |
| n = 6 | 62 of 62 (100% [94, 100]) |

### Whole fronts

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs | 1680 | 1284 of 1680 (76% [74, 78]) | 1521 of 1680 (91% [89, 92]) | 1398 of 1680 (83% [81, 85]) | 1588 of 1680 (95% [93, 96]) | 3944 of 4233 (93% [92, 94]) | 4087 of 4233 (97% [96, 97]) | 6.4 | 6.5 | 11.6 | 11.9 |
| both | 4680 | 3502 of 4680 (75% [74, 76]) | 3876 of 4680 (83% [82, 84]) | 4204 of 4680 (90% [89, 91]) | 4494 of 4680 (96% [95, 97]) | 14732 of 17287 (85% [85, 86]) | 14981 of 17287 (87% [86, 87]) | 6.6 | 6.7 | 16.6 | 17.1 |
| ns-crossed | 3000 | 2218 of 3000 (74% [72, 75]) | 2355 of 3000 (78% [77, 80]) | 2806 of 3000 (94% [93, 94]) | 2906 of 3000 (97% [96, 97]) | 10788 of 13054 (83% [82, 83]) | 10894 of 13054 (83% [83, 84]) | 6.8 | 7.0 | 19.4 | 21.3 |

E18's forecasts, in fronts certified:

| | Instances | Certified by `zeno` in E18 | E18: the best prices of Proposition 3.8 (E19 reached it) | E18: the best prices, also on the instance's central table | E20, before | E20, after |
|---|---|---|---|---|---|---|
| asymmetric-between-hubs | 1680 | 984 (59%) | 1284 (76%) | 1521 (91%) | 1284 (76%) | 1521 (91%) |
| both | 4680 | 2745 (59%) | 3502 (75%) | 3876 (83%) | 3502 (75%) | 3876 (83%) |
| ns-crossed | 3000 | 1761 (59%) | 2218 (74%) | 2355 (78%) | 2218 (74%) | 2355 (78%) |

### The price searches

| | Before | After |
|---|---|---|
| gaps searched on the least table | 17021 | 17021 |
| gaps certified there | 14466 | 14466 |
| fastest points searched there | 2852 | 2852 |
| fastest points certified there | 2376 | 2376 |
| searches not started (out of time) | 0 | 0 |
| programs on the least table | 19873 | 19873 |
| their pivots | 223861 | 223861 |
| instances where the programs on the instance's table ran | 0 | 826 |
| gaps given to them | 0 | 1443 |
| gaps they certified | 0 | 249 |
| fastest points given to them | 0 | 405 |
| fastest points they certified | 0 | 290 |
| their pivots | 0 | 35401 |
| their verified evaluations | 0 | 584 |
| evaluations to choose the flights to list | 0 | 3462 |
| seconds in the price search on the least table, summed | 1.6 | 1.6 |
| seconds in the programs on the instance's table and the choice of the flights, summed | 0 | 0.3 |
| the same, per instance: 95% quantile and largest, in ms | none | 0.3, 4.6 |
| seconds of the whole runs, summed | 41.7 | 42.5 |

Certificates of the default command: 3876; `zeno check`: {'accepted': 3876}; Lean `zeno-check`: {'accepted': 3876}. Fronts reported exact without a certificate: 0.

### The central flights that the certificates list

| | Certificates with `price-central` | Central flights listed | Pairs of cities (the whole table) | Listed for the bounds alone | Certificates that list every pair | Flights per certificate, median | largest | Pairs per certificate, largest |
|---|---|---|---|---|---|---|---|---|
| all | 374 | 737 | 1992 | 285 | 84 | 2 | 7 | 15 |
| n = 2 | 66 | 66 | 66 | 13 | 66 | 1 | 1 | 1 |
| n = 3 | 121 | 207 | 363 | 68 | 17 | 2 | 3 | 3 |
| n = 4 | 118 | 296 | 708 | 84 | 1 | 2 | 6 | 6 |
| n = 5 | 36 | 81 | 360 | 50 | 0 | 2 | 6 | 10 |
| n = 6 | 33 | 87 | 495 | 70 | 0 | 2 | 7 | 15 |

Bounds of the kind `price-central` per such certificate: median 1, largest 7. Size of such a certificate: median 1046 bytes, 95% quantile 2969, largest 7302; of the other certificates: median 566, 95% quantile 3516, largest 14593. A listed flight is one line of three numbers. Checking such a certificate: `zeno check` 5.3 ms at the median and 20.0 at most, Lean `zeno-check` 43.1 ms at the median, 50.9 at the 95% quantile and 72.8 at most (the other certificates: 42.3, 51.4 and 120.5). Evaluations run to choose the flights: 2931.

## B. E15's crossed cells

44800 instances.

### All, and with two planes or more

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| all | 44800 | 34040 of 44800 (76% [76, 76]) | 36455 of 44800 (81% [81, 82]) | 40555 of 44800 (91% [90, 91]) | 42204 of 44800 (94% [94, 94]) | 207789 of 261701 (79% [79, 80]) | 216314 of 261692 (83% [83, 83]) | 5.0 | 5.0 | 659.2 | 724.2 |
| p ≥ 2 | 36400 | 25640 of 36400 (70% [70, 71]) | 28055 of 36400 (77% [77, 78]) | 32155 of 36400 (88% [88, 89]) | 33804 of 36400 (93% [93, 93]) | 134272 of 188184 (71% [71, 72]) | 142797 of 188175 (76% [76, 76]) | 5.4 | 5.4 | 868.8 | 1033.1 |

### By family

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs | 22400 | 16191 of 22400 (72% [72, 73]) | 17956 of 22400 (80% [80, 81]) | 19302 of 22400 (86% [86, 87]) | 20506 of 22400 (92% [91, 92]) | 96839 of 126477 (77% [76, 77]) | 104499 of 126472 (83% [82, 83]) | 6.6 | 6.7 | 1140.0 | 1410.2 |
| ns-crossed | 22400 | 17849 of 22400 (80% [79, 80]) | 18499 of 22400 (83% [82, 83]) | 21253 of 22400 (95% [95, 95]) | 21698 of 22400 (97% [97, 97]) | 110950 of 135224 (82% [82, 82]) | 111815 of 135220 (83% [82, 83]) | 3.4 | 3.2 | 224.2 | 242.7 |

### By family and n

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs, n = 12 | 3200 | 1718 of 3200 (54% [52, 55]) | 2181 of 3200 (68% [67, 70]) | 2500 of 3200 (78% [77, 80]) | 2787 of 3200 (87% [86, 88]) | 15685 of 29456 (53% [53, 54]) | 20963 of 29457 (71% [71, 72]) | 84.6 | 118.5 | 10016.1 | 10018.0 |
| asymmetric-between-hubs, n = 2 | 3200 | 2836 of 3200 (89% [87, 90]) | 2927 of 3200 (91% [90, 92]) | 2953 of 3200 (92% [91, 93]) | 3044 of 3200 (95% [94, 96]) | 5438 of 5776 (94% [94, 95]) | 5443 of 5776 (94% [94, 95]) | 5.5 | 5.5 | 11.7 | 11.5 |
| asymmetric-between-hubs, n = 3 | 3200 | 2612 of 3200 (82% [80, 83]) | 2787 of 3200 (87% [86, 88]) | 2856 of 3200 (89% [88, 90]) | 2995 of 3200 (94% [93, 94]) | 10153 of 11080 (92% [91, 92]) | 10264 of 11080 (93% [92, 93]) | 4.9 | 4.8 | 17.8 | 18.2 |
| asymmetric-between-hubs, n = 4 | 3200 | 2400 of 3200 (75% [73, 76]) | 2639 of 3200 (82% [81, 84]) | 2791 of 3200 (87% [86, 88]) | 2972 of 3200 (93% [92, 94]) | 13330 of 15335 (87% [86, 87]) | 13610 of 15335 (89% [88, 89]) | 5.4 | 5.3 | 49.0 | 48.7 |
| asymmetric-between-hubs, n = 5 | 3200 | 2292 of 3200 (72% [70, 73]) | 2553 of 3200 (80% [78, 81]) | 2784 of 3200 (87% [86, 88]) | 2943 of 3200 (92% [91, 93]) | 15700 of 18634 (84% [84, 85]) | 16181 of 18625 (87% [86, 87]) | 7.4 | 7.5 | 146.4 | 143.9 |
| asymmetric-between-hubs, n = 6 | 3200 | 2233 of 3200 (70% [68, 71]) | 2502 of 3200 (78% [77, 80]) | 2736 of 3200 (86% [84, 87]) | 2906 of 3200 (91% [90, 92]) | 17898 of 21485 (83% [83, 84]) | 18511 of 21485 (86% [86, 87]) | 10.4 | 10.8 | 706.7 | 697.9 |
| asymmetric-between-hubs, n = 8 | 3200 | 2100 of 3200 (66% [64, 67]) | 2367 of 3200 (74% [72, 75]) | 2682 of 3200 (84% [82, 85]) | 2859 of 3200 (89% [88, 90]) | 18635 of 24711 (75% [75, 76]) | 19527 of 24714 (79% [78, 80]) | 13.0 | 14.2 | 10010.6 | 10010.8 |
| ns-crossed, n = 12 | 3200 | 2342 of 3200 (73% [72, 75]) | 2480 of 3200 (78% [76, 79]) | 2973 of 3200 (93% [92, 94]) | 3059 of 3200 (96% [95, 96]) | 23709 of 30899 (77% [76, 77]) | 24013 of 30895 (78% [77, 78]) | 6.1 | 6.1 | 10009.0 | 10009.3 |
| ns-crossed, n = 2 | 3200 | 2890 of 3200 (90% [89, 91]) | 2942 of 3200 (92% [91, 93]) | 3033 of 3200 (95% [94, 96]) | 3079 of 3200 (96% [96, 97]) | 4850 of 5302 (91% [91, 92]) | 4858 of 5302 (92% [91, 92]) | 3.3 | 3.1 | 4.7 | 4.5 |
| ns-crossed, n = 3 | 3200 | 2711 of 3200 (85% [83, 86]) | 2795 of 3200 (87% [86, 88]) | 3063 of 3200 (96% [95, 96]) | 3125 of 3200 (98% [97, 98]) | 10496 of 12027 (87% [87, 88]) | 10543 of 12027 (88% [87, 88]) | 2.9 | 2.8 | 8.6 | 8.6 |
| ns-crossed, n = 4 | 3200 | 2559 of 3200 (80% [79, 81]) | 2631 of 3200 (82% [81, 84]) | 3052 of 3200 (95% [95, 96]) | 3108 of 3200 (97% [96, 98]) | 14054 of 16584 (85% [84, 85]) | 14127 of 16584 (85% [85, 86]) | 3.3 | 3.2 | 16.9 | 17.2 |
| ns-crossed, n = 5 | 3200 | 2494 of 3200 (78% [76, 79]) | 2585 of 3200 (81% [79, 82]) | 3055 of 3200 (95% [95, 96]) | 3114 of 3200 (97% [97, 98]) | 16914 of 20317 (83% [83, 84]) | 17024 of 20317 (84% [83, 84]) | 3.7 | 3.5 | 47.0 | 46.9 |
| ns-crossed, n = 6 | 3200 | 2463 of 3200 (77% [75, 78]) | 2569 of 3200 (80% [79, 82]) | 3049 of 3200 (95% [94, 96]) | 3122 of 3200 (98% [97, 98]) | 19500 of 23360 (83% [83, 84]) | 19626 of 23360 (84% [84, 84]) | 3.5 | 3.4 | 137.4 | 138.1 |
| ns-crossed, n = 8 | 3200 | 2390 of 3200 (75% [73, 76]) | 2497 of 3200 (78% [77, 79]) | 3028 of 3200 (95% [94, 95]) | 3091 of 3200 (97% [96, 97]) | 21427 of 26735 (80% [80, 81]) | 21624 of 26735 (81% [80, 81]) | 3.7 | 3.6 | 519.1 | 526.6 |

### By family and r = t - p

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs, r = 0 | 3500 | 3500 of 3500 (100% [100, 100]) | 3500 of 3500 (100% [100, 100]) | 3500 of 3500 (100% [100, 100]) | 3500 of 3500 (100% [100, 100]) | 4200 of 4200 (100% [100, 100]) | 4200 of 4200 (100% [100, 100]) | 5.3 | 5.2 | 10.5 | 10.3 |
| asymmetric-between-hubs, r = 1 | 3500 | 2087 of 3500 (60% [58, 61]) | 3344 of 3500 (96% [95, 96]) | 2674 of 3500 (76% [75, 78]) | 3489 of 3500 (100% [99, 100]) | 13309 of 16678 (80% [79, 80]) | 16426 of 16678 (98% [98, 99]) | 7.2 | 7.3 | 773.5 | 880.7 |
| asymmetric-between-hubs, r = 12 | 700 | 453 of 700 (65% [61, 68]) | 455 of 700 (65% [61, 68]) | 700 of 700 (100% [99, 100]) | 700 of 700 (100% [99, 100]) | 1228 of 5281 (23% [22, 24]) | 1239 of 5271 (24% [22, 25]) | 14.0 | 13.3 | 10854.9 | 10909.5 |
| asymmetric-between-hubs, r = 2 | 3500 | 2197 of 3500 (63% [61, 64]) | 2338 of 3500 (67% [65, 68]) | 2424 of 3500 (69% [68, 71]) | 2534 of 3500 (72% [71, 74]) | 12959 of 15411 (84% [84, 85]) | 13689 of 15411 (89% [88, 89]) | 6.4 | 6.6 | 289.1 | 347.1 |
| asymmetric-between-hubs, r = 3 | 3500 | 2278 of 3500 (65% [63, 67]) | 2436 of 3500 (70% [68, 71]) | 2887 of 3500 (82% [81, 84]) | 3033 of 3500 (87% [85, 88]) | 16925 of 20983 (81% [80, 81]) | 18290 of 20983 (87% [87, 88]) | 7.3 | 7.4 | 705.3 | 984.7 |
| asymmetric-between-hubs, r = 4 | 3500 | 2522 of 3500 (72% [71, 74]) | 2680 of 3500 (77% [75, 78]) | 3083 of 3500 (88% [87, 89]) | 3191 of 3500 (91% [90, 92]) | 20500 of 24822 (83% [82, 83]) | 22217 of 24822 (90% [89, 90]) | 7.3 | 7.4 | 991.3 | 1244.7 |
| asymmetric-between-hubs, r = 6 | 3500 | 2665 of 3500 (76% [75, 78]) | 2711 of 3500 (77% [76, 79]) | 3334 of 3500 (95% [94, 96]) | 3359 of 3500 (96% [95, 97]) | 25394 of 33703 (75% [75, 76]) | 26055 of 33708 (77% [77, 78]) | 8.1 | 8.0 | 10010.4 | 10011.0 |
| asymmetric-between-hubs, r = 8 | 700 | 489 of 700 (70% [66, 73]) | 492 of 700 (70% [67, 74]) | 700 of 700 (100% [99, 100]) | 700 of 700 (100% [99, 100]) | 2324 of 5399 (43% [42, 44]) | 2383 of 5399 (44% [43, 45]) | 10.4 | 11.4 | 10594.6 | 10537.3 |
| ns-crossed, r = 0 | 3500 | 3500 of 3500 (100% [100, 100]) | 3500 of 3500 (100% [100, 100]) | 3500 of 3500 (100% [100, 100]) | 3500 of 3500 (100% [100, 100]) | 4084 of 4084 (100% [100, 100]) | 4084 of 4084 (100% [100, 100]) | 3.1 | 2.9 | 3.9 | 3.7 |
| ns-crossed, r = 1 | 3500 | 2741 of 3500 (78% [77, 80]) | 3210 of 3500 (92% [91, 93]) | 3161 of 3500 (90% [89, 91]) | 3499 of 3500 (100% [100, 100]) | 12302 of 13240 (93% [92, 93]) | 12812 of 13240 (97% [96, 97]) | 3.4 | 3.3 | 297.9 | 302.8 |
| ns-crossed, r = 12 | 700 | 475 of 700 (68% [64, 71]) | 476 of 700 (68% [64, 71]) | 700 of 700 (100% [99, 100]) | 700 of 700 (100% [99, 100]) | 2383 of 7144 (33% [32, 34]) | 2398 of 7144 (34% [32, 35]) | 6.9 | 7.2 | 10512.0 | 10409.5 |
| ns-crossed, r = 2 | 3500 | 2517 of 3500 (72% [70, 73]) | 2597 of 3500 (74% [73, 76]) | 3019 of 3500 (86% [85, 87]) | 3073 of 3500 (88% [87, 89]) | 14799 of 16256 (91% [91, 91]) | 14929 of 16256 (92% [91, 92]) | 3.4 | 3.2 | 28.1 | 33.1 |
| ns-crossed, r = 3 | 3500 | 2597 of 3500 (74% [73, 76]) | 2656 of 3500 (76% [74, 77]) | 3346 of 3500 (96% [95, 96]) | 3379 of 3500 (97% [96, 97]) | 19200 of 22208 (86% [86, 87]) | 19312 of 22208 (87% [87, 87]) | 3.5 | 3.3 | 51.6 | 55.7 |
| ns-crossed, r = 4 | 3500 | 2746 of 3500 (78% [77, 80]) | 2775 of 3500 (79% [78, 81]) | 3380 of 3500 (97% [96, 97]) | 3393 of 3500 (97% [96, 97]) | 24428 of 27608 (88% [88, 89]) | 24503 of 27608 (89% [88, 89]) | 3.6 | 3.5 | 69.5 | 74.9 |
| ns-crossed, r = 6 | 3500 | 2786 of 3500 (80% [78, 81]) | 2798 of 3500 (80% [79, 81]) | 3447 of 3500 (98% [98, 99]) | 3454 of 3500 (99% [98, 99]) | 30130 of 37272 (81% [80, 81]) | 30148 of 37273 (81% [80, 81]) | 3.7 | 3.5 | 986.6 | 998.3 |
| ns-crossed, r = 8 | 700 | 487 of 700 (70% [66, 73]) | 487 of 700 (70% [66, 73]) | 700 of 700 (100% [99, 100]) | 700 of 700 (100% [99, 100]) | 3624 of 7412 (49% [48, 50]) | 3629 of 7407 (49% [48, 50]) | 4.1 | 4.2 | 10028.3 | 10036.9 |

### By n

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 12 | 6400 | 4060 of 6400 (63% [62, 65]) | 4661 of 6400 (73% [72, 74]) | 5473 of 6400 (86% [85, 86]) | 5846 of 6400 (91% [91, 92]) | 39394 of 60355 (65% [65, 66]) | 44976 of 60352 (75% [74, 75]) | 12.9 | 13.8 | 10011.7 | 10012.7 |
| 2 | 6400 | 5726 of 6400 (89% [89, 90]) | 5869 of 6400 (92% [91, 92]) | 5986 of 6400 (94% [93, 94]) | 6123 of 6400 (96% [95, 96]) | 10288 of 11078 (93% [92, 93]) | 10301 of 11078 (93% [92, 93]) | 4.4 | 4.3 | 9.3 | 9.1 |
| 3 | 6400 | 5323 of 6400 (83% [82, 84]) | 5582 of 6400 (87% [86, 88]) | 5919 of 6400 (92% [92, 93]) | 6120 of 6400 (96% [95, 96]) | 20649 of 23107 (89% [89, 90]) | 20807 of 23107 (90% [90, 90]) | 4.0 | 3.9 | 14.2 | 14.3 |
| 4 | 6400 | 4959 of 6400 (77% [76, 78]) | 5270 of 6400 (82% [81, 83]) | 5843 of 6400 (91% [91, 92]) | 6080 of 6400 (95% [94, 96]) | 27384 of 31919 (86% [85, 86]) | 27737 of 31919 (87% [87, 87]) | 4.4 | 4.3 | 33.1 | 33.3 |
| 5 | 6400 | 4786 of 6400 (75% [74, 76]) | 5138 of 6400 (80% [79, 81]) | 5839 of 6400 (91% [91, 92]) | 6057 of 6400 (95% [94, 95]) | 32614 of 38951 (84% [83, 84]) | 33205 of 38942 (85% [85, 86]) | 5.4 | 5.4 | 94.4 | 99.8 |
| 6 | 6400 | 4696 of 6400 (73% [72, 74]) | 5071 of 6400 (79% [78, 80]) | 5785 of 6400 (90% [90, 91]) | 6028 of 6400 (94% [94, 95]) | 37398 of 44845 (83% [83, 84]) | 38137 of 44845 (85% [85, 85]) | 6.8 | 6.8 | 445.8 | 453.9 |
| 8 | 6400 | 4490 of 6400 (70% [69, 71]) | 4864 of 6400 (76% [75, 77]) | 5710 of 6400 (89% [88, 90]) | 5950 of 6400 (93% [92, 94]) | 40062 of 51446 (78% [78, 78]) | 41151 of 51449 (80% [80, 80]) | 6.7 | 7.0 | 1829.2 | 1833.8 |

### By p

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 8400 | 8400 of 8400 (100% [100, 100]) | 8400 of 8400 (100% [100, 100]) | 8400 of 8400 (100% [100, 100]) | 8400 of 8400 (100% [100, 100]) | 73517 of 73517 (100% [100, 100]) | 73517 of 73517 (100% [100, 100]) | 4.0 | 3.8 | 9.2 | 9.2 |
| 2 | 8400 | 6449 of 8400 (77% [76, 78]) | 6735 of 8400 (80% [79, 81]) | 8153 of 8400 (97% [97, 97]) | 8323 of 8400 (99% [99, 99]) | 38514 of 51819 (74% [74, 75]) | 40590 of 51819 (78% [78, 79]) | 5.3 | 5.2 | 526.9 | 542.8 |
| 3 | 8400 | 5849 of 8400 (70% [69, 71]) | 6487 of 8400 (77% [76, 78]) | 7534 of 8400 (90% [89, 90]) | 8001 of 8400 (95% [95, 96]) | 32536 of 42748 (76% [76, 77]) | 34839 of 42750 (81% [81, 82]) | 5.2 | 5.2 | 616.8 | 664.5 |
| 4 | 9800 | 6833 of 9800 (70% [69, 71]) | 7567 of 9800 (77% [76, 78]) | 8507 of 9800 (87% [86, 87]) | 9042 of 9800 (92% [92, 93]) | 35426 of 50772 (70% [69, 70]) | 37673 of 50771 (74% [74, 75]) | 5.6 | 5.6 | 1724.3 | 2050.9 |
| 6 | 9800 | 6509 of 9800 (66% [65, 67]) | 7266 of 9800 (74% [73, 75]) | 7961 of 9800 (81% [80, 82]) | 8438 of 9800 (86% [85, 87]) | 27796 of 42845 (65% [64, 65]) | 29695 of 42835 (69% [69, 70]) | 5.6 | 5.5 | 10007.1 | 10007.0 |

### By r = t - p

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 7000 | 7000 of 7000 (100% [100, 100]) | 7000 of 7000 (100% [100, 100]) | 7000 of 7000 (100% [100, 100]) | 7000 of 7000 (100% [100, 100]) | 8284 of 8284 (100% [100, 100]) | 8284 of 8284 (100% [100, 100]) | 3.9 | 3.7 | 8.6 | 8.5 |
| 1 | 7000 | 4828 of 7000 (69% [68, 70]) | 6554 of 7000 (94% [93, 94]) | 5835 of 7000 (83% [82, 84]) | 6988 of 7000 (100% [100, 100]) | 25611 of 29918 (86% [85, 86]) | 29238 of 29918 (98% [98, 98]) | 5.2 | 5.2 | 667.2 | 692.6 |
| 12 | 1400 | 928 of 1400 (66% [64, 69]) | 931 of 1400 (66% [64, 69]) | 1400 of 1400 (100% [100, 100]) | 1400 of 1400 (100% [100, 100]) | 3611 of 12425 (29% [28, 30]) | 3637 of 12415 (29% [28, 30]) | 11.1 | 11.4 | 10662.6 | 10652.0 |
| 2 | 7000 | 4714 of 7000 (67% [66, 68]) | 4935 of 7000 (70% [69, 72]) | 5443 of 7000 (78% [77, 79]) | 5607 of 7000 (80% [79, 81]) | 27758 of 31667 (88% [87, 88]) | 28618 of 31667 (90% [90, 91]) | 4.8 | 4.8 | 69.6 | 89.3 |
| 3 | 7000 | 4875 of 7000 (70% [69, 71]) | 5092 of 7000 (73% [72, 74]) | 6233 of 7000 (89% [88, 90]) | 6412 of 7000 (92% [91, 92]) | 36125 of 43191 (84% [83, 84]) | 37602 of 43191 (87% [87, 87]) | 5.2 | 5.2 | 195.3 | 252.0 |
| 4 | 7000 | 5268 of 7000 (75% [74, 76]) | 5455 of 7000 (78% [77, 79]) | 6463 of 7000 (92% [92, 93]) | 6584 of 7000 (94% [93, 95]) | 44928 of 52430 (86% [85, 86]) | 46720 of 52430 (89% [89, 89]) | 5.4 | 5.4 | 278.4 | 306.6 |
| 6 | 7000 | 5451 of 7000 (78% [77, 79]) | 5509 of 7000 (79% [78, 80]) | 6781 of 7000 (97% [96, 97]) | 6813 of 7000 (97% [97, 98]) | 55524 of 70975 (78% [78, 79]) | 56203 of 70981 (79% [79, 79]) | 5.9 | 5.9 | 6288.5 | 6984.9 |
| 8 | 1400 | 976 of 1400 (70% [67, 72]) | 979 of 1400 (70% [67, 72]) | 1400 of 1400 (100% [100, 100]) | 1400 of 1400 (100% [100, 100]) | 5948 of 12811 (46% [46, 47]) | 6012 of 12806 (47% [46, 48]) | 8.0 | 8.0 | 10391.0 | 10396.3 |

### The price searches

| | Before | After |
|---|---|---|
| gaps searched on the least table | 165811 | 165855 |
| gaps certified there | 132414 | 135067 |
| fastest points searched there | 15745 | 15745 |
| fastest points certified there | 11606 | 11615 |
| searches not started (out of time) | 20621 | 20568 |
| programs on the least table | 179760 | 179804 |
| their pivots | 23179308 | 23179631 |
| instances where the programs on the instance's table ran | 0 | 8191 |
| gaps given to them | 0 | 27146 |
| gaps they certified | 0 | 5872 |
| fastest points given to them | 0 | 3731 |
| fastest points they certified | 0 | 1640 |
| their pivots | 0 | 9804638 |
| their verified evaluations | 0 | 16543 |
| evaluations to choose the flights to list | 0 | 256036 |
| seconds in the price search on the least table, summed | 1313.5 | 1313.9 |
| seconds in the programs on the instance's table and the choice of the flights, summed | 0 | 473.0 |
| the same, per instance: 95% quantile and largest, in ms | none | 6.5, 1755.6 |
| seconds of the whole runs, summed | 12890.9 | 13367.7 |

Certificates of the default command: 36455; `zeno check`: {'accepted': 36455}; Lean `zeno-check`: {'accepted': 36455}. Fronts reported exact without a certificate: 0.

### The central flights that the certificates list

| | Certificates with `price-central` | Central flights listed | Pairs of cities (the whole table) | Listed for the bounds alone | Certificates that list every pair | Flights per certificate, median | largest | Pairs per certificate, largest |
|---|---|---|---|---|---|---|---|---|
| all | 2373 | 11542 | 59357 | 6267 | 183 | 3 | 36 | 66 |
| n = 12 | 560 | 5194 | 36960 | 3499 | 0 | 7 | 36 | 66 |
| n = 2 | 143 | 143 | 143 | 41 | 143 | 1 | 1 | 1 |
| n = 3 | 259 | 439 | 777 | 169 | 35 | 2 | 3 | 3 |
| n = 4 | 310 | 786 | 1860 | 306 | 5 | 2 | 6 | 6 |
| n = 5 | 352 | 1198 | 3520 | 476 | 0 | 3 | 9 | 10 |
| n = 6 | 375 | 1582 | 5625 | 693 | 0 | 4 | 12 | 15 |
| n = 8 | 374 | 2200 | 10472 | 1083 | 0 | 5 | 19 | 28 |

Bounds of the kind `price-central` per such certificate: median 1, largest 21. Size of such a certificate: median 2341 bytes, 95% quantile 12978, largest 28938; of the other certificates: median 594, 95% quantile 8420, largest 54077. A listed flight is one line of three numbers. Checking such a certificate: `zeno check` 4.5 ms at the median and 162.8 at most, Lean `zeno-check` 41.6 ms at the median, 68.2 at the 95% quantile and 435.1 at most (the other certificates: 39.9, 55.2 and 650.6). Evaluations run to choose the flights: 156612.

## C. Mutants

300 certificates that use the kind `price-central` (part A), 3958 mutants, 3470 that must be rejected.

| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |
|---|---|---|---|---|
| as-price | 300 | 300 | 300 | 300 |
| block-removed | 300 | 300 | 300 | 300 |
| change-passenger | 83 | 83 | 83 | 83 |
| double-denominator | 300 | 96 | 96 | 96 |
| drop-T | 300 | 300 | 300 | 300 |
| drop-assumption | 0 | 0 | 0 | 0 |
| drop-point | 273 | 273 | 273 | 273 |
| drop-prices | 300 | 300 | 300 | 300 |
| duration-below-T | 300 | 300 | 300 | 300 |
| duration-lowered | 273 | 273 | 273 | 273 |
| entry-removed | 300 | 300 | 300 | 300 |
| halve-prices | 300 | 299 | 299 | 299 |
| lower-cost | 273 | 273 | 273 | 273 |
| lower-makespan | 300 | 300 | 300 | 300 |
| shift-leg | 83 | 73 | 73 | 73 |
| weaken-gap | 273 | 0 | 273 | 273 |

Accepted although they must be rejected: 0. Mutants on which the two checkers disagree: 0.

## Verdict

Contradictions with the flow model (items certified after in E18's class a): 0. Problems: 0. Items certified before and not after: 0. Certificates rejected: 0. Instances failed: 0.

Instances where a run reached the time limit (`--refine-seconds`), counted apart: 925. Of them, with different points in the two arms: 16 (asymmetric-between-hubs-n5p4t12-99, asymmetric-between-hubs-n5p6t18-0, asymmetric-between-hubs-n5p6t18-3, asymmetric-between-hubs-n5p6t18-33, asymmetric-between-hubs-n8p3t9-57, asymmetric-between-hubs-n8p3t9-75, asymmetric-between-hubs-n8p3t9-96, asymmetric-between-hubs-n8p4t10-9, asymmetric-between-hubs-n8p4t10-75, asymmetric-between-hubs-n8p4t10-96, asymmetric-between-hubs-n8p6t18-54, asymmetric-between-hubs-n12p4t10-24, asymmetric-between-hubs-n12p4t10-84, ns-crossed-n5p6t18-61, ns-crossed-n12p3t9-57, ns-crossed-n12p4t12-63); items certified before and not after: 1 (asymmetric-between-hubs-n12p4t10-50 item 0).

Fronts reported exact whose bracket leaves a gap open that prices certify (each has its certificate): 13 (asymmetric-between-hubs-n6p4t12-75 (1), asymmetric-between-hubs-n8p6t12-69 (2), asymmetric-between-hubs-n8p6t12-90 (1), asymmetric-between-hubs-n12p4t10-25 (1), asymmetric-between-hubs-n12p6t12-30 (3), asymmetric-between-hubs-n12p6t12-72 (1), ns-crossed-n4p6t18-58 (4), ns-crossed-n4p6t18-66 (2), ns-crossed-n5p6t18-31 (2), ns-crossed-n6p6t18-7 (3), ns-crossed-n6p6t18-39 (1), ns-crossed-n8p6t18-37 (3), ns-crossed-n12p6t12-75 (1)).
