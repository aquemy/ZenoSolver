# E19, the linear program of the prices: tables

Written by `run.py` from `summary.json` (commit `6f7cbaf`). *Before*: `zeno --switches price-program=off` (the supergradient ascent alone). *After*: the default command (the linear program of the prices first). Shares with 95% Wilson intervals, in percent. Times are wall-clock seconds of one run per arm on a shared machine, in milliseconds: indicative.

## A. E18's instances

4680 instances, 6718 fastest points and gaps uncertified before. Items uncertified before that differ from E18's committed items: 0.

### Items uncertified before, by E18's class: certified after

| E18's class | Certified after |
|---|---|
| a: a plan is missing | 0 of 344 (0% [0, 1]) |
| b1: prices of Proposition 3.8 exist | 3687 of 3687 (100% [100, 100]) |
| b2: prices on the instance's table only | 0 of 539 (0% [0, 1]) |
| c: beyond the fractional model | 0 of 2112 (0% [0, 0]) |
| d: undecided | 0 of 36 (0% [0, 10]) |
| not an item of E18 | none |

Items of class b1 still uncertified: 0 (none).

### Class b1, certified after. By family

| | Certified after |
|---|---|
| asymmetric-between-hubs | 1007 of 1007 (100% [100, 100]) |
| ns-crossed | 2680 of 2680 (100% [100, 100]) |

### Class b1, certified after. By position

| | Certified after |
|---|---|
| fastest point | 301 of 301 (100% [99, 100]) |
| gap | 3386 of 3386 (100% [100, 100]) |

### Class b1, certified after. By what E18's rerun of the ascent needed

| | Certified after |
|---|---|
| found by the ascent with 5,000 iterations | 3042 of 3042 (100% [100, 100]) |
| not found with 100,000 | 127 of 127 (100% [97, 100]) |
| with 100,000 | 37 of 37 (100% [91, 100]) |
| with 20,000 | 481 of 481 (100% [99, 100]) |

### Class b1, certified after. By the denominator of the prices that E18 read from its program

| | Certified after |
|---|---|
| another denominator | 354 of 354 (100% [99, 100]) |
| in the ascent's list | 3333 of 3333 (100% [100, 100]) |

### Whole fronts

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs | 1680 | 984 of 1680 (59% [56, 61]) | 1284 of 1680 (76% [74, 78]) | 1282 of 1680 (76% [74, 78]) | 1398 of 1680 (83% [81, 85]) | 3053 of 4233 (72% [71, 73]) | 3944 of 4233 (93% [92, 94]) | 4.2 | 2.9 | 21.9 | 4.6 |
| both | 4680 | 2745 of 4680 (59% [57, 60]) | 3502 of 4680 (75% [74, 76]) | 3903 of 4680 (83% [82, 84]) | 4204 of 4680 (90% [89, 91]) | 11346 of 17287 (66% [65, 66]) | 14732 of 17287 (85% [85, 86]) | 4.0 | 2.9 | 34.7 | 7.9 |
| ns-crossed | 3000 | 1761 of 3000 (59% [57, 60]) | 2218 of 3000 (74% [72, 75]) | 2621 of 3000 (87% [86, 89]) | 2806 of 3000 (94% [93, 94]) | 8293 of 13054 (64% [63, 64]) | 10788 of 13054 (83% [82, 83]) | 3.8 | 2.9 | 43.0 | 10.0 |

E18's forecasts, in fronts certified:

| | Certified by `zeno` in E18 | E18: the ascent with 5,000 iterations | E18: the best prices of Proposition 3.8 | E19, before | E19, after |
|---|---|---|---|---|---|
| asymmetric-between-hubs | 984 | 1204 | 1284 | 984 | 1284 |
| both | 2745 | 3306 | 3502 | 2745 | 3502 |
| ns-crossed | 1761 | 2102 | 2218 | 1761 | 2218 |

### The price searches

| | Before | After |
|---|---|---|
| gaps searched | 17021 | 17021 |
| gaps certified by prices | 11080 | 14466 |
| fastest points searched | 2852 | 2852 |
| fastest points certified by prices | 2075 | 2376 |
| gaps beyond the size caps | 0 | 0 |
| searches not started (out of time) | 0 | 0 |
| iterations of the ascent | 10307694 | 0 |
| verified evaluations | 102090 | 18450 |
| searches where the program ran | 0 | 19873 |
| certified by the program | 0 | 16842 |
| the program finished without prices | 0 | 3031 |
| the program stopped without a verdict | 0 | 0 |
| pivots of the program | 0 | 223861 |
| seconds in the price search, summed | 24.9 | 1.1 |

Uses of the price bound stated after: 16842; denominator 1: 11945; one of the ascent's (1, 2, 3, 4, 6, 8, 12): 15346; above 12: 112; the largest: 75.

Certificates of the default command: 3502; `zeno check`: {'accepted': 3502}; Lean `zeno-check`: {'accepted': 3502}. Fronts reported exact without a certificate: 0.

## B. E15's crossed cells

44800 instances.

### All, and with two planes or more

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| all | 44800 | 26769 of 44800 (60% [59, 60]) | 34042 of 44800 (76% [76, 76]) | 36576 of 44800 (82% [81, 82]) | 40555 of 44800 (91% [90, 91]) | 138203 of 261683 (53% [53, 53]) | 207890 of 261676 (79% [79, 80]) | 3.4 | 3.0 | 451.0 | 486.3 |
| p ≥ 2 | 36400 | 18369 of 36400 (50% [50, 51]) | 25642 of 36400 (70% [70, 71]) | 28176 of 36400 (77% [77, 78]) | 32155 of 36400 (88% [88, 89]) | 64686 of 188166 (34% [34, 35]) | 134373 of 188159 (71% [71, 72]) | 5.2 | 3.3 | 521.3 | 654.3 |

### By family

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs | 22400 | 12121 of 22400 (54% [53, 55]) | 16193 of 22400 (72% [72, 73]) | 16714 of 22400 (75% [74, 75]) | 19302 of 22400 (86% [86, 87]) | 57740 of 126448 (46% [45, 46]) | 96971 of 126443 (77% [76, 77]) | 4.0 | 3.1 | 534.9 | 825.1 |
| ns-crossed | 22400 | 14648 of 22400 (65% [65, 66]) | 17849 of 22400 (80% [79, 80]) | 19862 of 22400 (89% [88, 89]) | 21253 of 22400 (95% [95, 95]) | 80463 of 135235 (60% [59, 60]) | 110919 of 135233 (82% [82, 82]) | 3.2 | 2.9 | 281.7 | 234.9 |

### By family and n

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs, n = 12 | 3200 | 1426 of 3200 (45% [43, 46]) | 1718 of 3200 (54% [52, 55]) | 2200 of 3200 (69% [67, 70]) | 2500 of 3200 (78% [77, 80]) | 11436 of 29430 (39% [38, 39]) | 15701 of 29425 (53% [53, 54]) | 39.3 | 60.7 | 10010.9 | 10011.1 |
| asymmetric-between-hubs, n = 2 | 3200 | 2416 of 3200 (76% [74, 77]) | 2836 of 3200 (89% [87, 90]) | 2867 of 3200 (90% [88, 91]) | 2953 of 3200 (92% [91, 93]) | 3733 of 5776 (65% [63, 66]) | 5438 of 5776 (94% [94, 95]) | 3.0 | 2.8 | 20.1 | 5.4 |
| asymmetric-between-hubs, n = 3 | 3200 | 1989 of 3200 (62% [60, 64]) | 2612 of 3200 (82% [80, 83]) | 2598 of 3200 (81% [80, 82]) | 2856 of 3200 (89% [88, 90]) | 6178 of 11080 (56% [55, 57]) | 10153 of 11080 (92% [91, 92]) | 3.4 | 2.9 | 59.5 | 12.6 |
| asymmetric-between-hubs, n = 4 | 3200 | 1722 of 3200 (54% [52, 56]) | 2400 of 3200 (75% [73, 76]) | 2370 of 3200 (74% [73, 76]) | 2791 of 3200 (87% [86, 88]) | 7674 of 15345 (50% [49, 51]) | 13330 of 15345 (87% [86, 87]) | 5.2 | 3.0 | 148.9 | 33.3 |
| asymmetric-between-hubs, n = 5 | 3200 | 1592 of 3200 (50% [48, 51]) | 2292 of 3200 (72% [70, 73]) | 2280 of 3200 (71% [70, 73]) | 2784 of 3200 (87% [86, 88]) | 8683 of 18635 (47% [46, 47]) | 15774 of 18635 (85% [84, 85]) | 7.6 | 3.2 | 288.8 | 89.8 |
| asymmetric-between-hubs, n = 6 | 3200 | 1506 of 3200 (47% [45, 49]) | 2234 of 3200 (70% [68, 71]) | 2213 of 3200 (69% [68, 71]) | 2736 of 3200 (86% [84, 87]) | 9701 of 21488 (45% [44, 46]) | 17909 of 21488 (83% [83, 84]) | 10.0 | 3.7 | 536.7 | 430.4 |
| asymmetric-between-hubs, n = 8 | 3200 | 1470 of 3200 (46% [44, 48]) | 2101 of 3200 (66% [64, 67]) | 2186 of 3200 (68% [67, 70]) | 2682 of 3200 (84% [82, 85]) | 10335 of 24694 (42% [41, 42]) | 18666 of 24694 (76% [75, 76]) | 15.8 | 6.8 | 10006.1 | 10007.0 |
| ns-crossed, n = 12 | 3200 | 1627 of 3200 (51% [49, 53]) | 2342 of 3200 (73% [72, 75]) | 2466 of 3200 (77% [76, 78]) | 2973 of 3200 (93% [92, 94]) | 13740 of 30901 (44% [44, 45]) | 23709 of 30899 (77% [76, 77]) | 8.1 | 6.2 | 10008.7 | 10009.2 |
| ns-crossed, n = 2 | 3200 | 2662 of 3200 (83% [82, 84]) | 2890 of 3200 (90% [89, 91]) | 2993 of 3200 (94% [93, 94]) | 3033 of 3200 (95% [94, 96]) | 4091 of 5302 (77% [76, 78]) | 4850 of 5302 (91% [91, 92]) | 3.0 | 2.8 | 9.3 | 4.1 |
| ns-crossed, n = 3 | 3200 | 2363 of 3200 (74% [72, 75]) | 2711 of 3200 (85% [83, 86]) | 2985 of 3200 (93% [92, 94]) | 3063 of 3200 (96% [95, 96]) | 8806 of 12027 (73% [72, 74]) | 10496 of 12027 (87% [87, 88]) | 3.1 | 2.8 | 26.4 | 8.5 |
| ns-crossed, n = 4 | 3200 | 2165 of 3200 (68% [66, 69]) | 2560 of 3200 (80% [79, 81]) | 2943 of 3200 (92% [91, 93]) | 3052 of 3200 (95% [95, 96]) | 11437 of 16584 (69% [68, 70]) | 14069 of 16584 (85% [84, 85]) | 3.2 | 2.9 | 55.5 | 16.7 |
| ns-crossed, n = 5 | 3200 | 2065 of 3200 (65% [63, 66]) | 2494 of 3200 (78% [76, 79]) | 2912 of 3200 (91% [90, 92]) | 3055 of 3200 (95% [95, 96]) | 13255 of 20322 (65% [65, 66]) | 16914 of 20322 (83% [83, 84]) | 3.4 | 3.0 | 113.2 | 43.7 |
| ns-crossed, n = 6 | 3200 | 1963 of 3200 (61% [60, 63]) | 2463 of 3200 (77% [75, 78]) | 2849 of 3200 (89% [88, 90]) | 3049 of 3200 (95% [94, 96]) | 14568 of 23364 (62% [62, 63]) | 19500 of 23364 (83% [83, 84]) | 3.5 | 3.0 | 225.4 | 127.8 |
| ns-crossed, n = 8 | 3200 | 1803 of 3200 (56% [55, 58]) | 2389 of 3200 (75% [73, 76]) | 2714 of 3200 (85% [84, 86]) | 3028 of 3200 (95% [94, 95]) | 14566 of 26735 (54% [54, 55]) | 21381 of 26735 (80% [79, 80]) | 3.9 | 3.2 | 644.7 | 524.8 |

### By n

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 12 | 6400 | 3053 of 6400 (48% [46, 49]) | 4060 of 6400 (63% [62, 65]) | 4666 of 6400 (73% [72, 74]) | 5473 of 6400 (86% [85, 86]) | 25176 of 60331 (42% [41, 42]) | 39410 of 60324 (65% [65, 66]) | 12.2 | 10.3 | 10010.1 | 10010.3 |
| 2 | 6400 | 5078 of 6400 (79% [78, 80]) | 5726 of 6400 (89% [89, 90]) | 5860 of 6400 (92% [91, 92]) | 5986 of 6400 (94% [93, 94]) | 7824 of 11078 (71% [70, 71]) | 10288 of 11078 (93% [92, 93]) | 3.0 | 2.8 | 15.1 | 4.6 |
| 3 | 6400 | 4352 of 6400 (68% [67, 69]) | 5323 of 6400 (83% [82, 84]) | 5583 of 6400 (87% [86, 88]) | 5919 of 6400 (92% [92, 93]) | 14984 of 23107 (65% [64, 65]) | 20649 of 23107 (89% [89, 90]) | 3.2 | 2.8 | 46.2 | 10.7 |
| 4 | 6400 | 3887 of 6400 (61% [60, 62]) | 4960 of 6400 (78% [76, 79]) | 5313 of 6400 (83% [82, 84]) | 5843 of 6400 (91% [91, 92]) | 19111 of 31929 (60% [59, 60]) | 27399 of 31929 (86% [85, 86]) | 3.4 | 2.9 | 95.0 | 24.7 |
| 5 | 6400 | 3657 of 6400 (57% [56, 58]) | 4786 of 6400 (75% [74, 76]) | 5192 of 6400 (81% [80, 82]) | 5839 of 6400 (91% [91, 92]) | 21938 of 38957 (56% [56, 57]) | 32688 of 38957 (84% [84, 84]) | 3.8 | 3.1 | 195.0 | 64.6 |
| 6 | 6400 | 3469 of 6400 (54% [53, 55]) | 4697 of 6400 (73% [72, 74]) | 5062 of 6400 (79% [78, 80]) | 5785 of 6400 (90% [90, 91]) | 24269 of 44852 (54% [54, 55]) | 37409 of 44852 (83% [83, 84]) | 4.4 | 3.2 | 437.4 | 358.7 |
| 8 | 6400 | 3273 of 6400 (51% [50, 52]) | 4490 of 6400 (70% [69, 71]) | 4900 of 6400 (77% [76, 78]) | 5710 of 6400 (89% [88, 90]) | 24901 of 51429 (48% [48, 49]) | 40047 of 51429 (78% [78, 78]) | 5.9 | 3.7 | 1761.9 | 1614.9 |

### By p

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 8400 | 8400 of 8400 (100% [100, 100]) | 8400 of 8400 (100% [100, 100]) | 8400 of 8400 (100% [100, 100]) | 8400 of 8400 (100% [100, 100]) | 73517 of 73517 (100% [100, 100]) | 73517 of 73517 (100% [100, 100]) | 2.8 | 2.7 | 3.5 | 3.4 |
| 2 | 8400 | 4523 of 8400 (54% [53, 55]) | 6449 of 8400 (77% [76, 78]) | 7275 of 8400 (87% [86, 87]) | 8153 of 8400 (97% [97, 97]) | 14323 of 51819 (28% [27, 28]) | 38514 of 51819 (74% [74, 75]) | 4.5 | 3.1 | 426.3 | 410.5 |
| 3 | 8400 | 4344 of 8400 (52% [51, 53]) | 5849 of 8400 (70% [69, 71]) | 6581 of 8400 (78% [77, 79]) | 7534 of 8400 (90% [89, 90]) | 15840 of 42761 (37% [37, 38]) | 32542 of 42758 (76% [76, 77]) | 4.8 | 3.1 | 422.4 | 469.4 |
| 4 | 9800 | 4653 of 9800 (47% [46, 48]) | 6835 of 9800 (70% [69, 71]) | 7138 of 9800 (73% [72, 74]) | 8507 of 9800 (87% [86, 87]) | 17372 of 50728 (34% [34, 35]) | 35552 of 50724 (70% [70, 70]) | 6.1 | 3.4 | 1114.1 | 1219.8 |
| 6 | 9800 | 4849 of 9800 (49% [48, 50]) | 6509 of 9800 (66% [65, 67]) | 7182 of 9800 (73% [72, 74]) | 7961 of 9800 (81% [80, 82]) | 17151 of 42858 (40% [40, 40]) | 27765 of 42858 (65% [64, 65]) | 5.0 | 3.3 | 10005.7 | 10006.1 |

### By r = t - p

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after | ms per instance, median, before | after | 95% quantile, before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 7000 | 7000 of 7000 (100% [100, 100]) | 7000 of 7000 (100% [100, 100]) | 7000 of 7000 (100% [100, 100]) | 7000 of 7000 (100% [100, 100]) | 8284 of 8284 (100% [100, 100]) | 8284 of 8284 (100% [100, 100]) | 2.7 | 2.6 | 3.4 | 3.3 |
| 1 | 7000 | 4014 of 7000 (57% [56, 58]) | 4828 of 7000 (69% [68, 70]) | 5011 of 7000 (72% [71, 73]) | 5835 of 7000 (83% [82, 84]) | 21631 of 29918 (72% [72, 73]) | 25611 of 29918 (86% [85, 86]) | 4.3 | 3.1 | 455.9 | 472.1 |
| 12 | 1400 | 656 of 1400 (47% [44, 49]) | 928 of 1400 (66% [64, 69]) | 1400 of 1400 (100% [100, 100]) | 1400 of 1400 (100% [100, 100]) | 1105 of 12438 (9% [8, 9]) | 3580 of 12438 (29% [28, 30]) | 21.4 | 5.3 | 10409.4 | 10435.4 |
| 2 | 7000 | 3693 of 7000 (53% [52, 54]) | 4714 of 7000 (67% [66, 68]) | 4868 of 7000 (70% [68, 71]) | 5443 of 7000 (78% [77, 79]) | 21177 of 31667 (67% [66, 67]) | 27758 of 31667 (88% [87, 88]) | 4.2 | 3.0 | 81.3 | 64.4 |
| 3 | 7000 | 3340 of 7000 (48% [47, 49]) | 4875 of 7000 (70% [69, 71]) | 4947 of 7000 (71% [70, 72]) | 6233 of 7000 (89% [88, 90]) | 23384 of 43191 (54% [54, 55]) | 36125 of 43191 (84% [83, 84]) | 5.7 | 3.2 | 167.7 | 181.5 |
| 4 | 7000 | 3651 of 7000 (52% [51, 53]) | 5268 of 7000 (75% [74, 76]) | 5711 of 7000 (82% [81, 82]) | 6463 of 7000 (92% [92, 93]) | 27592 of 52430 (53% [52, 53]) | 44928 of 52430 (86% [85, 86]) | 4.8 | 3.2 | 289.8 | 244.4 |
| 6 | 7000 | 3762 of 7000 (54% [53, 55]) | 5451 of 7000 (78% [77, 79]) | 6239 of 7000 (89% [88, 90]) | 6781 of 7000 (97% [96, 97]) | 33435 of 70933 (47% [47, 48]) | 55557 of 70925 (78% [78, 79]) | 4.2 | 3.4 | 4238.0 | 4943.4 |
| 8 | 1400 | 653 of 1400 (47% [44, 49]) | 978 of 1400 (70% [67, 72]) | 1400 of 1400 (100% [100, 100]) | 1400 of 1400 (100% [100, 100]) | 1595 of 12822 (12% [12, 13]) | 6047 of 12823 (47% [46, 48]) | 16.4 | 3.7 | 10073.3 | 10056.9 |

### The price searches

| | Before | After |
|---|---|---|
| gaps searched | 165965 | 165952 |
| gaps certified by prices | 62828 | 132515 |
| fastest points searched | 15746 | 15746 |
| fastest points certified by prices | 7627 | 11606 |
| gaps beyond the size caps | 0 | 0 |
| searches not started (out of time) | 20448 | 20454 |
| iterations of the ascent | 133447175 | 6987280 |
| verified evaluations | 673561 | 208456 |
| searches where the program ran | 0 | 179902 |
| certified by the program | 0 | 143889 |
| the program finished without prices | 0 | 30689 |
| the program stopped without a verdict | 0 | 5324 |
| pivots of the program | 0 | 23239734 |
| seconds in the price search, summed | 1107.6 | 1015.5 |

Uses of the price bound stated after: 144121; denominator 1: 100210; one of the ascent's (1, 2, 3, 4, 6, 8, 12): 131185; above 12: 1896; the largest: 806.

Certificates of the default command: 34042; `zeno check`: {'accepted': 34042}; Lean `zeno-check`: {'accepted': 34042}. Fronts reported exact without a certificate: 0.

## C. Mutants

300 certificates that exist only with the program (part A), 2566 mutants, 2208 that must be rejected.

| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |
|---|---|---|---|---|
| change-passenger | 279 | 279 | 279 | 279 |
| double-denominator | 300 | 222 | 222 | 222 |
| drop-assumption | 0 | 0 | 0 | 0 |
| drop-point | 267 | 267 | 267 | 267 |
| drop-prices | 300 | 300 | 300 | 300 |
| halve-prices | 300 | 290 | 290 | 290 |
| lower-cost | 274 | 274 | 274 | 274 |
| lower-makespan | 300 | 300 | 300 | 300 |
| shift-leg | 279 | 276 | 276 | 276 |
| weaken-gap | 267 | 0 | 267 | 267 |

Accepted although they must be rejected: 0.

## Verdict

Contradictions with the flow model (items certified after in E18's class a): 0. Problems: 0. Items certified before and not after: 0. Certificates rejected: 0. Instances failed: 0.

Instances where a run reached the time limit (`--refine-seconds`), counted apart: 905. Of them, with different points in the two arms: 7 (asymmetric-between-hubs-n8p3t9-72, asymmetric-between-hubs-n8p4t12-84, asymmetric-between-hubs-n12p3t9-42, asymmetric-between-hubs-n12p3t9-63, asymmetric-between-hubs-n12p4t10-96, ns-crossed-n12p3t9-57, ns-crossed-n12p4t12-22); items certified before and not after: 9 (ns-crossed-n8p6t18-37 item 5, ns-crossed-n8p6t18-37 item 7, ns-crossed-n8p6t18-37 item 8, ns-crossed-n8p6t18-37 item 9, ns-crossed-n8p6t18-37 item 10, ns-crossed-n8p6t18-37 item 11, ns-crossed-n8p6t18-37 item 12, ns-crossed-n8p6t18-37 item 13, ns-crossed-n8p6t18-37 item 14).
