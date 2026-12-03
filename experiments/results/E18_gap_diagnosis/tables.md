# E18, gap diagnosis: tables

Written by `run.py` from `summary.json` (commit `cebad38`). Shares with 95% Wilson intervals, in percent. The items of one front are not independent: the intervals of the item tables are those of a sample of items, and the table of fronts counts instances.

4680 instances, 1935 fronts not certified by `zeno`, 6718 uncertified items (fastest points and gaps).

## The classes

### All items

|  | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| all | 6718 | 344 (5% [5, 6]) | 4226 (63% [62, 64]) | 3687 (55% [54, 56]) | 539 (8% [7, 9]) | 0 (0% [0, 0]) | 2112 (31% [30, 33]) | 36 (1% [0, 1]) |

### By family

| family | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs | 1578 | 166 (11% [9, 12]) | 1340 (85% [83, 87]) | 1007 (64% [61, 66]) | 333 (21% [19, 23]) | 0 (0% [0, 0]) | 72 (5% [4, 6]) | 0 (0% [0, 0]) |
| ns-crossed | 5140 | 178 (3% [3, 4]) | 2886 (56% [55, 57]) | 2680 (52% [51, 54]) | 206 (4% [4, 5]) | 0 (0% [0, 0]) | 2040 (40% [38, 41]) | 36 (1% [1, 1]) |

### By number of cities n

| n | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 2 | 393 | 53 (13% [10, 17]) | 253 (64% [60, 69]) | 187 (48% [43, 53]) | 66 (17% [13, 21]) | 0 (0% [0, 1]) | 87 (22% [18, 26]) | 0 (0% [0, 1]) |
| 3 | 1218 | 77 (6% [5, 8]) | 761 (62% [60, 65]) | 603 (50% [47, 52]) | 158 (13% [11, 15]) | 0 (0% [0, 0]) | 378 (31% [28, 34]) | 2 (0% [0, 1]) |
| 4 | 1931 | 123 (6% [5, 8]) | 1263 (65% [63, 68]) | 1066 (55% [53, 57]) | 197 (10% [9, 12]) | 0 (0% [0, 0]) | 544 (28% [26, 30]) | 1 (0% [0, 0]) |
| 5 | 1410 | 41 (3% [2, 4]) | 819 (58% [55, 61]) | 763 (54% [52, 57]) | 56 (4% [3, 5]) | 0 (0% [0, 0]) | 542 (38% [36, 41]) | 8 (1% [0, 1]) |
| 6 | 1766 | 50 (3% [2, 4]) | 1130 (64% [62, 66]) | 1068 (60% [58, 63]) | 62 (4% [3, 4]) | 0 (0% [0, 0]) | 561 (32% [30, 34]) | 25 (1% [1, 2]) |

### By number of planes p

| p | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 2 | 2826 | 9 (0% [0, 1]) | 1636 (58% [56, 60]) | 1551 (55% [53, 57]) | 85 (3% [2, 4]) | 0 (0% [0, 0]) | 1151 (41% [39, 43]) | 30 (1% [1, 2]) |
| 3 | 2385 | 107 (4% [4, 5]) | 1579 (66% [64, 68]) | 1349 (57% [55, 59]) | 230 (10% [9, 11]) | 0 (0% [0, 0]) | 693 (29% [27, 31]) | 6 (0% [0, 1]) |
| 4 | 1507 | 228 (15% [13, 17]) | 1011 (67% [65, 69]) | 787 (52% [50, 55]) | 224 (15% [13, 17]) | 0 (0% [0, 0]) | 268 (18% [16, 20]) | 0 (0% [0, 0]) |

### By r = t − p

| r | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 1 | 787 | 0 (0% [0, 0]) | 681 (87% [84, 89]) | 236 (30% [27, 33]) | 445 (57% [53, 60]) | 0 (0% [0, 0]) | 106 (13% [11, 16]) | 0 (0% [0, 0]) |
| 2 | 1465 | 260 (18% [16, 20]) | 979 (67% [64, 69]) | 913 (62% [60, 65]) | 66 (5% [4, 6]) | 0 (0% [0, 0]) | 226 (15% [14, 17]) | 0 (0% [0, 0]) |
| 3 | 2258 | 55 (2% [2, 3]) | 1319 (58% [56, 60]) | 1305 (58% [56, 60]) | 14 (1% [0, 1]) | 0 (0% [0, 0]) | 883 (39% [37, 41]) | 1 (0% [0, 0]) |
| 4 | 2208 | 29 (1% [1, 2]) | 1247 (56% [54, 59]) | 1233 (56% [54, 58]) | 14 (1% [0, 1]) | 0 (0% [0, 0]) | 897 (41% [39, 43]) | 35 (2% [1, 2]) |

### By whether p divides t

| p divides t | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| no | 4088 | 336 (8% [7, 9]) | 2532 (62% [60, 63]) | 1998 (49% [47, 50]) | 534 (13% [12, 14]) | 0 (0% [0, 0]) | 1213 (30% [28, 31]) | 7 (0% [0, 0]) |
| yes | 2630 | 8 (0% [0, 1]) | 1694 (64% [63, 66]) | 1689 (64% [62, 66]) | 5 (0% [0, 0]) | 0 (0% [0, 0]) | 899 (34% [32, 36]) | 29 (1% [1, 2]) |

### By position in the front

| position | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| fastest point | 777 | 185 (24% [21, 27]) | 591 (76% [73, 79]) | 301 (39% [35, 42]) | 290 (37% [34, 41]) | 0 (0% [0, 0]) | 1 (0% [0, 1]) | 0 (0% [0, 0]) |
| first gap | 967 | 44 (5% [3, 6]) | 760 (79% [76, 81]) | 657 (68% [65, 71]) | 103 (11% [9, 13]) | 0 (0% [0, 0]) | 163 (17% [15, 19]) | 0 (0% [0, 0]) |
| later gaps | 4974 | 115 (2% [2, 3]) | 2875 (58% [56, 59]) | 2729 (55% [53, 56]) | 146 (3% [2, 3]) | 0 (0% [0, 0]) | 1948 (39% [38, 41]) | 36 (1% [1, 1]) |

### By number of points of the front

| front points | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 1 | 174 | 60 (34% [28, 42]) | 114 (66% [58, 72]) | 80 (46% [39, 53]) | 34 (20% [14, 26]) | 0 (0% [0, 2]) | 0 (0% [0, 2]) | 0 (0% [0, 2]) |
| 2 | 213 | 56 (26% [21, 33]) | 155 (73% [66, 78]) | 71 (33% [27, 40]) | 84 (39% [33, 46]) | 0 (0% [0, 2]) | 2 (1% [0, 3]) | 0 (0% [0, 2]) |
| 3-4 | 612 | 59 (10% [8, 12]) | 541 (88% [86, 91]) | 397 (65% [61, 69]) | 144 (24% [20, 27]) | 0 (0% [0, 1]) | 12 (2% [1, 3]) | 0 (0% [0, 1]) |
| 5-8 | 1479 | 103 (7% [6, 8]) | 1092 (74% [72, 76]) | 909 (61% [59, 64]) | 183 (12% [11, 14]) | 0 (0% [0, 0]) | 284 (19% [17, 21]) | 0 (0% [0, 0]) |
| 9+ | 4240 | 66 (2% [1, 2]) | 2324 (55% [53, 56]) | 2230 (53% [51, 54]) | 94 (2% [2, 3]) | 0 (0% [0, 0]) | 1814 (43% [41, 44]) | 36 (1% [1, 1]) |

### By family and position

| family and position | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs, fastest point | 398 | 92 (23% [19, 28]) | 306 (77% [72, 81]) | 116 (29% [25, 34]) | 190 (48% [43, 53]) | 0 (0% [0, 1]) | 0 (0% [0, 1]) | 0 (0% [0, 1]) |
| asymmetric-between-hubs, first gap | 391 | 25 (6% [4, 9]) | 357 (91% [88, 94]) | 292 (75% [70, 79]) | 65 (17% [13, 21]) | 0 (0% [0, 1]) | 9 (2% [1, 4]) | 0 (0% [0, 1]) |
| asymmetric-between-hubs, later gaps | 789 | 49 (6% [5, 8]) | 677 (86% [83, 88]) | 599 (76% [73, 79]) | 78 (10% [8, 12]) | 0 (0% [0, 0]) | 63 (8% [6, 10]) | 0 (0% [0, 0]) |
| ns-crossed, fastest point | 379 | 93 (25% [20, 29]) | 285 (75% [71, 79]) | 185 (49% [44, 54]) | 100 (26% [22, 31]) | 0 (0% [0, 1]) | 1 (0% [0, 1]) | 0 (0% [0, 1]) |
| ns-crossed, first gap | 576 | 19 (3% [2, 5]) | 403 (70% [66, 74]) | 365 (63% [59, 67]) | 38 (7% [5, 9]) | 0 (0% [0, 1]) | 154 (27% [23, 30]) | 0 (0% [0, 1]) |
| ns-crossed, later gaps | 4185 | 66 (2% [1, 2]) | 2198 (53% [51, 54]) | 2130 (51% [49, 52]) | 68 (2% [1, 2]) | 0 (0% [0, 0]) | 1885 (45% [44, 47]) | 36 (1% [1, 1]) |

### By family and r

| family and r | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| asymmetric-between-hubs, r = 1 | 468 | 0 (0% [0, 1]) | 455 (97% [95, 98]) | 162 (35% [30, 39]) | 293 (63% [58, 67]) | 0 (0% [0, 1]) | 13 (3% [2, 5]) | 0 (0% [0, 1]) |
| asymmetric-between-hubs, r = 2 | 753 | 165 (22% [19, 25]) | 573 (76% [73, 79]) | 533 (71% [67, 74]) | 40 (5% [4, 7]) | 0 (0% [0, 1]) | 15 (2% [1, 3]) | 0 (0% [0, 1]) |
| asymmetric-between-hubs, r = 3 | 357 | 1 (0% [0, 2]) | 312 (87% [84, 90]) | 312 (87% [84, 90]) | 0 (0% [0, 1]) | 0 (0% [0, 1]) | 44 (12% [9, 16]) | 0 (0% [0, 1]) |
| ns-crossed, r = 1 | 319 | 0 (0% [0, 1]) | 226 (71% [66, 76]) | 74 (23% [19, 28]) | 152 (48% [42, 53]) | 0 (0% [0, 1]) | 93 (29% [24, 34]) | 0 (0% [0, 1]) |
| ns-crossed, r = 2 | 712 | 95 (13% [11, 16]) | 406 (57% [53, 61]) | 380 (53% [50, 57]) | 26 (4% [2, 5]) | 0 (0% [0, 1]) | 211 (30% [26, 33]) | 0 (0% [0, 1]) |
| ns-crossed, r = 3 | 1901 | 54 (3% [2, 4]) | 1007 (53% [51, 55]) | 993 (52% [50, 54]) | 14 (1% [0, 1]) | 0 (0% [0, 0]) | 839 (44% [42, 46]) | 1 (0% [0, 0]) |
| ns-crossed, r = 4 | 2208 | 29 (1% [1, 2]) | 1247 (56% [54, 59]) | 1233 (56% [54, 58]) | 14 (1% [0, 1]) | 0 (0% [0, 0]) | 897 (41% [39, 43]) | 35 (2% [1, 2]) |

### `asymmetric-between-hubs`: by number of cities n

| n | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 2 | 126 | 21 (17% [11, 24]) | 98 (78% [70, 84]) | 53 (42% [34, 51]) | 45 (36% [28, 44]) | 0 (0% [0, 3]) | 7 (6% [3, 11]) | 0 (0% [0, 3]) |
| 3 | 531 | 59 (11% [9, 14]) | 448 (84% [81, 87]) | 329 (62% [58, 66]) | 119 (22% [19, 26]) | 0 (0% [0, 1]) | 24 (5% [3, 7]) | 0 (0% [0, 1]) |
| 4 | 921 | 86 (9% [8, 11]) | 794 (86% [84, 88]) | 625 (68% [65, 71]) | 169 (18% [16, 21]) | 0 (0% [0, 0]) | 41 (4% [3, 6]) | 0 (0% [0, 0]) |

### `asymmetric-between-hubs`: by number of planes p

| p | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 2 | 457 | 0 (0% [0, 1]) | 443 (97% [95, 98]) | 389 (85% [82, 88]) | 54 (12% [9, 15]) | 0 (0% [0, 1]) | 14 (3% [2, 5]) | 0 (0% [0, 1]) |
| 3 | 787 | 54 (7% [5, 9]) | 675 (86% [83, 88]) | 533 (68% [64, 71]) | 142 (18% [16, 21]) | 0 (0% [0, 0]) | 58 (7% [6, 9]) | 0 (0% [0, 0]) |
| 4 | 334 | 112 (34% [29, 39]) | 222 (66% [61, 71]) | 85 (25% [21, 30]) | 137 (41% [36, 46]) | 0 (0% [0, 1]) | 0 (0% [0, 1]) | 0 (0% [0, 1]) |

### `asymmetric-between-hubs`: by whether p divides t

| p divides t | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| no | 936 | 165 (18% [15, 20]) | 748 (80% [77, 82]) | 415 (44% [41, 48]) | 333 (36% [33, 39]) | 0 (0% [0, 0]) | 23 (2% [2, 4]) | 0 (0% [0, 0]) |
| yes | 642 | 1 (0% [0, 1]) | 592 (92% [90, 94]) | 592 (92% [90, 94]) | 0 (0% [0, 1]) | 0 (0% [0, 1]) | 49 (8% [6, 10]) | 0 (0% [0, 1]) |

### `asymmetric-between-hubs`: by number of points of the front

| front points | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 1 | 54 | 24 (44% [32, 58]) | 30 (56% [42, 68]) | 22 (41% [29, 54]) | 8 (15% [8, 27]) | 0 (0% [0, 7]) | 0 (0% [0, 7]) | 0 (0% [0, 7]) |
| 2 | 118 | 33 (28% [21, 37]) | 85 (72% [63, 79]) | 30 (25% [18, 34]) | 55 (47% [38, 56]) | 0 (0% [0, 3]) | 0 (0% [0, 3]) | 0 (0% [0, 3]) |
| 3-4 | 343 | 34 (10% [7, 14]) | 307 (90% [86, 92]) | 199 (58% [53, 63]) | 108 (31% [27, 37]) | 0 (0% [0, 1]) | 2 (1% [0, 2]) | 0 (0% [0, 1]) |
| 5-8 | 590 | 63 (11% [8, 13]) | 492 (83% [80, 86]) | 378 (64% [60, 68]) | 114 (19% [16, 23]) | 0 (0% [0, 1]) | 35 (6% [4, 8]) | 0 (0% [0, 1]) |
| 9+ | 473 | 12 (3% [1, 4]) | 426 (90% [87, 92]) | 378 (80% [76, 83]) | 48 (10% [8, 13]) | 0 (0% [0, 1]) | 35 (7% [5, 10]) | 0 (0% [0, 1]) |

### `ns-crossed`: by number of cities n

| n | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 2 | 267 | 32 (12% [9, 16]) | 155 (58% [52, 64]) | 134 (50% [44, 56]) | 21 (8% [5, 12]) | 0 (0% [0, 1]) | 80 (30% [25, 36]) | 0 (0% [0, 1]) |
| 3 | 687 | 18 (3% [2, 4]) | 313 (46% [42, 49]) | 274 (40% [36, 44]) | 39 (6% [4, 8]) | 0 (0% [0, 1]) | 354 (52% [48, 55]) | 2 (0% [0, 1]) |
| 4 | 1010 | 37 (4% [3, 5]) | 469 (46% [43, 50]) | 441 (44% [41, 47]) | 28 (3% [2, 4]) | 0 (0% [0, 0]) | 503 (50% [47, 53]) | 1 (0% [0, 1]) |
| 5 | 1410 | 41 (3% [2, 4]) | 819 (58% [55, 61]) | 763 (54% [52, 57]) | 56 (4% [3, 5]) | 0 (0% [0, 0]) | 542 (38% [36, 41]) | 8 (1% [0, 1]) |
| 6 | 1766 | 50 (3% [2, 4]) | 1130 (64% [62, 66]) | 1068 (60% [58, 63]) | 62 (4% [3, 4]) | 0 (0% [0, 0]) | 561 (32% [30, 34]) | 25 (1% [1, 2]) |

### `ns-crossed`: by number of planes p

| p | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 2 | 2369 | 9 (0% [0, 1]) | 1193 (50% [48, 52]) | 1162 (49% [47, 51]) | 31 (1% [1, 2]) | 0 (0% [0, 0]) | 1137 (48% [46, 50]) | 30 (1% [1, 2]) |
| 3 | 1598 | 53 (3% [3, 4]) | 904 (57% [54, 59]) | 816 (51% [49, 54]) | 88 (6% [4, 7]) | 0 (0% [0, 0]) | 635 (40% [37, 42]) | 6 (0% [0, 1]) |
| 4 | 1173 | 116 (10% [8, 12]) | 789 (67% [65, 70]) | 702 (60% [57, 63]) | 87 (7% [6, 9]) | 0 (0% [0, 0]) | 268 (23% [21, 25]) | 0 (0% [0, 0]) |

### `ns-crossed`: by whether p divides t

| p divides t | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| no | 3152 | 171 (5% [5, 6]) | 1784 (57% [55, 58]) | 1583 (50% [48, 52]) | 201 (6% [6, 7]) | 0 (0% [0, 0]) | 1190 (38% [36, 39]) | 7 (0% [0, 0]) |
| yes | 1988 | 7 (0% [0, 1]) | 1102 (55% [53, 58]) | 1097 (55% [53, 57]) | 5 (0% [0, 1]) | 0 (0% [0, 0]) | 850 (43% [41, 45]) | 29 (1% [1, 2]) |

### `ns-crossed`: by number of points of the front

| front points | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table | b3: fractional flow model only | c: beyond | d: undecided |
|---|---|---|---|---|---|---|---|---|
| 1 | 120 | 36 (30% [23, 39]) | 84 (70% [61, 77]) | 58 (48% [40, 57]) | 26 (22% [15, 30]) | 0 (0% [0, 3]) | 0 (0% [0, 3]) | 0 (0% [0, 3]) |
| 2 | 95 | 23 (24% [17, 34]) | 70 (74% [64, 81]) | 41 (43% [34, 53]) | 29 (31% [22, 40]) | 0 (0% [0, 4]) | 2 (2% [1, 7]) | 0 (0% [0, 4]) |
| 3-4 | 269 | 25 (9% [6, 13]) | 234 (87% [82, 90]) | 198 (74% [68, 79]) | 36 (13% [10, 18]) | 0 (0% [0, 1]) | 10 (4% [2, 7]) | 0 (0% [0, 1]) |
| 5-8 | 889 | 40 (4% [3, 6]) | 600 (67% [64, 70]) | 531 (60% [56, 63]) | 69 (8% [6, 10]) | 0 (0% [0, 0]) | 249 (28% [25, 31]) | 0 (0% [0, 0]) |
| 9+ | 3767 | 54 (1% [1, 2]) | 1898 (50% [49, 52]) | 1852 (49% [48, 51]) | 46 (1% [1, 2]) | 0 (0% [0, 0]) | 1779 (47% [46, 49]) | 36 (1% [1, 1]) |

## The fronts

| | `ns-crossed` | `asymmetric-between-hubs` | both |
|---|---|---|---|
| instances | 3000 | 1680 | 4680 |
| front certified by `zeno` | 1761 (59% [57, 60]) | 984 (59% [56, 61]) | 2745 (59% [57, 60]) |
| not certified | 1239 | 696 | 1935 |
| — certified with the prices extracted | 457 (37% [34, 40]) | 300 (43% [39, 47]) | 757 (39% [37, 41]) |
| — prices exist, extraction failed on an item | 0 (0% [0, 0]) | 0 (0% [0, 1]) | 0 (0% [0, 0]) |
| — a linear bound on every item, not all by prices of Proposition 3.8 | 137 (11% [9, 13]) | 237 (34% [31, 38]) | 374 (19% [18, 21]) |
| — an item beyond the fractional model | 493 (40% [37, 43]) | 47 (7% [5, 9]) | 540 (28% [26, 30]) |
| — a plan is missing | 138 (11% [10, 13]) | 112 (16% [14, 19]) | 250 (13% [12, 14]) |
| — undecided | 14 (1% [1, 2]) | 0 (0% [0, 1]) | 14 (1% [0, 1]) |
| certified with the prices extracted (of all instances) | 2218 (74% [72, 75]) | 1284 (76% [74, 78]) | 3502 (75% [74, 76]) |
| certified if every existing price were found | 2218 (74% [72, 75]) | 1284 (76% [74, 78]) | 3502 (75% [74, 76]) |
| certified with any bound of the fractional model | 2355 (78% [77, 80]) | 1521 (91% [89, 92]) | 3876 (83% [82, 84]) |

Fronts certified, of all instances, if every uncertified item of the front were closed by:

| | `ns-crossed` | `asymmetric-between-hubs` | both |
|---|---|---|---|
| nothing more (`zeno` now) | 1761 (59% [57, 60]) | 984 (59% [56, 61]) | 2745 (59% [57, 60]) |
| zeno's search with 5,000 iterations | 2102 (70% [68, 72]) | 1204 (72% [69, 74]) | 3306 (71% [69, 72]) |
| zeno's search with 20,000 iterations | 2185 (73% [71, 74]) | 1274 (76% [74, 78]) | 3459 (74% [73, 75]) |
| zeno's search with 100,000 iterations | 2191 (73% [71, 75]) | 1283 (76% [74, 78]) | 3474 (74% [73, 75]) |
| the best prices of Proposition 3.8 (extracted and verified) | 2218 (74% [72, 75]) | 1284 (76% [74, 78]) | 3502 (75% [74, 76]) |
| the best prices, also on the instance's central table | 2355 (78% [77, 80]) | 1521 (91% [89, 92]) | 3876 (83% [82, 84]) |
| the best prices of Proposition 3.8, and one split closed by such prices | 2531 (84% [83, 86]) | 1321 (79% [77, 81]) | 3852 (82% [81, 83]) |
| any bound of the fractional model, and one split | 2682 (89% [88, 90]) | 1566 (93% [92, 94]) | 4248 (91% [90, 92]) |

The three programs: of 6718 uncertified items with three values, the fractional flow model differs from the program of Proposition 3.8 on the instance's table at 8, and that one from the program on the least table at 656; the three values are equal at 2101 of the items of class c.

## Prices (class b1)

- items where prices of Proposition 3.8 exist: 3687
- prices extracted from the dual and accepted by `zeno::evaluatePrice`: 3687 (100% [100, 100])
- by family: `asymmetric-between-hubs` 1007 (100% [100, 100]); `ns-crossed` 2680 (100% [100, 100])
- by position: fastest point 301 (100% [99, 100]); first gap 657 (100% [99, 100]); later gaps 2729 (100% [100, 100])
- least denominator of the list that certifies (count): {'1': 2716, '2': 272, '3': 252, '4': 45, '5': 108, '6': 12, '8': 29, '10': 42, '12': 7, '15': 32, '20': 27, '24': 13, '30': 34, '60': 45, '120': 45, '360': 8}
- of which a denominator of zeno's search (1, 2, 3, 4, 6, 8, 12): 3333 (90% [89, 91])
- least denominator up to 120 that makes the dual integral (None: none): {'1': 2710, '10': 20, '11': 22, '12': 9, '13': 33, '14': 17, '15': 10, '16': 2, '17': 7, '18': 1, '19': 8, '2': 265, '20': 1, '21': 1, '22': 2, '23': 2, '25': 2, '26': 1, '27': 1, '3': 257, '30': 2, '31': 3, '32': 1, '33': 1, '37': 3, '4': 42, '49': 1, '5': 109, '59': 1, '6': 10, '7': 88, '8': 24, '9': 31}
- largest price (integer): median, 90%, max: 36, 184, 4680 (of 3687)
- largest price over the denominator: median, 90%, max: 26.0, 168.0, 1074.0 (of 3687)
- flights with a price: median, 90%, max: 15, 26, 32 (of 3687)
- `zeno`'s search again at these items without its work limits, by the least number of iterations that finds prices: {'100000': 37, '20000': 481, '5000': 3042, 'none': 127}
- of these items, on an instance where `zeno`'s price search ran out of time: 0

## Beyond the fractional model (class c)

| | Items | Gaps | Fastest points | Gap: cost − fractional value (median, 90%, max) | — rounded up | — over the cost | Fastest: makespan − least fractional level | — over the makespan |
|---|---|---|---|---|---|---|---|---|
| all | 2112 | 2111 | 1 | 1.666667, 3.5, 40.5 (of 2111) | 1, 3, 40 (of 2111) | 0.0507, 0.1346, 0.5 (of 2111) | 2, 2, 2 (of 1) | 0.0556, 0.0556, 0.0556 (of 1) |
| asymmetric-between-hubs | 72 | 72 | 0 | 5.0, 12.0, 40.5 (of 72) | 5, 12, 40 (of 72) | 0.0431, 0.1212, 0.2564 (of 72) | none | none |
| ns-crossed | 2040 | 2039 | 1 | 1.666667, 3.333333, 8.0 (of 2039) | 1, 3, 8 (of 2039) | 0.0513, 0.1389, 0.5 (of 2039) | 2, 2, 2 (of 1) | 0.0556, 0.0556, 0.0556 (of 1) |

One case split, with the fractional flow model in both cases, and with the program of Proposition 3.8 in both cases (prices close each case):

| | Program in the cases | Items | One split closes | departures | arrivals | central flight | landings | Undecided |
|---|---|---|---|---|---|---|---|---|
| all | fractional flow model | 2112 | 1642 (78% [76, 79]) | 365 | 373 | 36 | 1548 | 0 |
| all | Proposition 3.8 | 2112 | 1630 (77% [75, 79]) | 354 | 364 | 30 | 1540 | |
| asymmetric-between-hubs | fractional flow model | 72 | 70 (97% [90, 99]) | 55 | 55 | 13 | 55 | 0 |
| asymmetric-between-hubs | Proposition 3.8 | 72 | 66 (92% [83, 96]) | 52 | 52 | 8 | 53 | |
| ns-crossed | fractional flow model | 2040 | 1572 (77% [75, 79]) | 310 | 318 | 23 | 1493 | 0 |
| ns-crossed | Proposition 3.8 | 2040 | 1564 (77% [75, 78]) | 302 | 312 | 22 | 1487 | |

| Position | Items | One split closes | departures | arrivals | central flight | landings |
|---|---|---|---|---|---|---|
| fastest point | 1 | 0 | 0 | 0 | 0 | 0 |
| first gap | 163 | 133 | 36 | 39 | 11 | 119 |
| later gaps | 1948 | 1509 | 329 | 334 | 25 | 1429 |

## Plans missing (class a)

| Family | r = t − p | Items | Fastest points | Gaps | Plan found flies between cities | Hub flights alone give a better plan | Needs a central flight | Unresolved | zeno built run configurations | Fastest: zeno − truth (median, 90%, max) | Gap: zeno's cost − least cost |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 2 | 165 | 92 | 73 | 165 | 0 | 165 | 0 | 0 | 4, 10, 14 (of 92) | 22, 72, 154 (of 73) |
| `asymmetric-between-hubs` | 3 | 1 | 0 | 1 | 1 | 0 | 1 | 0 | 0 | none | 3, 3, 3 (of 1) |
| `ns-crossed` | 2 | 95 | 47 | 48 | 95 | 0 | 95 | 0 | 0 | 2, 2, 4 (of 47) | 4, 12, 22 (of 48) |
| `ns-crossed` | 3 | 54 | 23 | 31 | 54 | 0 | 54 | 0 | 0 | 2, 2, 4 (of 23) | 2, 5, 11 (of 31) |
| `ns-crossed` | 4 | 29 | 23 | 6 | 29 | 0 | 29 | 0 | 0 | 2, 4, 4 (of 23) | 5, 6, 6 (of 6) |

All 344 items: 0 with t = p + 1; by p: {'2': 9, '3': 107, '4': 228}; by position: {'fastest point': 185, 'first gap': 44, 'later gaps': 115}.

## Safety and the fixed case

- contradictions: 0; problems: 0; instances failed: 0
- certified items checked against CP-SAT: 1511 (0 unresolved)
- items certified by the work or the price bound, proved by the fractional model: 14915
- items certified by prices, proved by the program of Proposition 3.8: 13155
- CP-SAT models unresolved on uncertified items: 38
- Example 15.8 (t = 3, p = 2): front of `zeno` [[4, 24]]; in class c: True; items: fastest: class c, least fractional level 22, departures closes, arrivals closes, central does not close, landings does not close
