# E23: fronts of instances on a flight graph

Written by `experiments/E23_graphs/run.py` from `summary.json`.

## A. The two samples (true fronts from the flow model)

| | sample 1 | sample 2 |
|---|---|---|
| instances | 200 | 150 |
| fronts exact (certificate accepted by both checkers) | 200 of 200 | 150 of 150 |
| ... and equal to the true front | 200 | 150 |
| exact but not the true front | 0 | 0 |
| fronts equal to the true front | 200 of 200 | 150 of 150 |
| points (true points) | 278 (278) | 700 (700) |
| gaps, open | 78, 0 | 550, 0 |
| fastest point / floor not certified | 0 / 0 | 0 / 0 |
| exact fronts with a split on the landings / on the flights | 2 / 0 | 57 / 1 |
| thread search to its end | 183 | 133 |
| seconds per instance: median, 90%, max | 0.003, 0.349, 0.711 | 0.004, 0.583, 0.782 |
| Lean checker, seconds: median, max | 0.027, 0.03 | 0.027, 0.031 |

## B. Size sweep, the generator of sample 1 (time limit 60 s; 3 graphs per cell: undirected, one-way flights, a flight between the hubs)

390 instances; certified within 60 s: 373 of 390; within 10 s: 373 of 390; time limit reached: 0; brackets: 17 (the thread search stopped at its work limit in 17; fastest point uncertified in 13; 15 open gaps); fronts of one point: 333.

By n: certified, brackets, time limit, points per front (median, max), seconds (median, max), Lean checker seconds (max):

| n | instances | certified | brackets | time limit | points | seconds | Lean |
|---|---|---|---|---|---|---|---|
| 4 | 30 | 30 | 0 | 0 | 1, 8 | 0.005, 0.962 | 0.03 |
| 6 | 30 | 30 | 0 | 0 | 1, 4 | 0.004, 0.716 | 0.03 |
| 8 | 30 | 30 | 0 | 0 | 1, 5 | 0.005, 0.74 | 0.029 |
| 12 | 30 | 30 | 0 | 0 | 1, 10 | 0.383, 0.698 | 0.03 |
| 16 | 30 | 30 | 0 | 0 | 1, 10 | 0.04, 0.813 | 0.034 |
| 24 | 30 | 28 | 2 | 0 | 1, 7 | 0.372, 0.966 | 0.036 |
| 32 | 30 | 29 | 1 | 0 | 1, 7 | 0.442, 1.462 | 0.037 |
| 48 | 30 | 30 | 0 | 0 | 1, 6 | 0.475, 1.907 | 0.043 |
| 64 | 30 | 29 | 1 | 0 | 1, 4 | 0.429, 2.09 | 0.066 |
| 96 | 30 | 28 | 2 | 0 | 1, 9 | 0.47, 2.286 | 0.186 |
| 128 | 30 | 27 | 3 | 0 | 1, 6 | 0.559, 1.639 | 0.246 |
| 192 | 30 | 28 | 2 | 0 | 1, 8 | 0.561, 2.24 | 1.04 |
| 256 | 30 | 24 | 6 | 0 | 1, 1 | 0.563, 1.778 | 0.569 |

Certified within 10 s / within 60 s, of 3, by n (rows) and p, t - p (columns):

| n | p=1 t-p=0 | p=1 t-p=1 | p=1 t-p=2 | p=1 t-p=3 | p=1 t-p=4 | p=2 t-p=0 | p=2 t-p=1 | p=2 t-p=2 | p=2 t-p=3 | p=2 t-p=4 |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 6 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 8 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 12 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 16 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 24 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 2 / 2 |
| 32 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 3 / 3 |
| 48 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 64 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 |
| 96 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 1 / 1 | 3 / 3 |
| 128 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 1 / 1 |
| 192 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 1 / 1 |
| 256 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 3 / 3 | 3 / 3 | 2 / 2 | 2 / 2 | 0 / 0 |

Largest n with all 3 certified within 10 s / within 60 s / with at least one within 60 s:

| p, t - p | 10 s | 60 s | some, 60 s |
|---|---|---|---|
| p=1 t-p=0 | 256 | 256 | 256 |
| p=1 t-p=1 | 256 | 256 | 256 |
| p=1 t-p=2 | 256 | 256 | 256 |
| p=1 t-p=3 | 256 | 256 | 256 |
| p=1 t-p=4 | 192 | 192 | 256 |
| p=2 t-p=0 | 256 | 256 | 256 |
| p=2 t-p=1 | 256 | 256 | 256 |
| p=2 t-p=2 | 192 | 192 | 256 |
| p=2 t-p=3 | 192 | 192 | 256 |
| p=2 t-p=4 | 96 | 96 | 192 |

## C. Size sweep, the generator of sample 2 (trade-offs) (time limit 60 s; 3 graphs per cell: undirected, one-way flights, a flight between the hubs)

390 instances; certified within 60 s: 362 of 390; within 10 s: 362 of 390; time limit reached: 0; brackets: 28 (the thread search stopped at its work limit in 28; fastest point uncertified in 20; 49 open gaps); fronts of one point: 299.

By n: certified, brackets, time limit, points per front (median, max), seconds (median, max), Lean checker seconds (max):

| n | instances | certified | brackets | time limit | points | seconds | Lean |
|---|---|---|---|---|---|---|---|
| 4 | 30 | 29 | 1 | 0 | 1, 24 | 0.006, 0.996 | 0.032 |
| 6 | 30 | 30 | 0 | 0 | 2, 8 | 0.03, 0.741 | 0.029 |
| 8 | 30 | 30 | 0 | 0 | 1, 6 | 0.007, 0.872 | 0.03 |
| 12 | 30 | 28 | 2 | 0 | 1, 11 | 0.058, 0.976 | 0.029 |
| 16 | 30 | 27 | 3 | 0 | 1, 11 | 0.429, 1.406 | 0.03 |
| 24 | 30 | 27 | 3 | 0 | 1, 19 | 0.393, 1.878 | 0.06 |
| 32 | 30 | 30 | 0 | 0 | 1, 8 | 0.405, 1.661 | 0.037 |
| 48 | 30 | 28 | 2 | 0 | 1, 9 | 0.461, 2.604 | 0.068 |
| 64 | 30 | 28 | 2 | 0 | 1, 7 | 0.498, 2.101 | 0.065 |
| 96 | 30 | 27 | 3 | 0 | 1, 9 | 0.547, 1.675 | 0.174 |
| 128 | 30 | 27 | 3 | 0 | 1, 10 | 0.453, 1.077 | 0.424 |
| 192 | 30 | 25 | 5 | 0 | 1, 3 | 0.593, 1.227 | 0.383 |
| 256 | 30 | 26 | 4 | 0 | 1, 8 | 0.563, 1.787 | 2.229 |

Certified within 10 s / within 60 s, of 3, by n (rows) and p, t - p (columns):

| n | p=1 t-p=0 | p=1 t-p=1 | p=1 t-p=2 | p=1 t-p=3 | p=1 t-p=4 | p=2 t-p=0 | p=2 t-p=1 | p=2 t-p=2 | p=2 t-p=3 | p=2 t-p=4 |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 |
| 6 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 8 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 12 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 1 / 1 |
| 16 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 1 / 1 |
| 24 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 1 / 1 | 2 / 2 |
| 32 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 |
| 48 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 2 / 2 |
| 64 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 3 / 3 | 2 / 2 |
| 96 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 2 / 2 | 2 / 2 |
| 128 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 1 / 1 |
| 192 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 2 / 2 | 1 / 1 | 1 / 1 |
| 256 | 3 / 3 | 3 / 3 | 2 / 2 | 3 / 3 | 2 / 2 | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | 1 / 1 |

Largest n with all 3 certified within 10 s / within 60 s / with at least one within 60 s:

| p, t - p | 10 s | 60 s | some, 60 s |
|---|---|---|---|
| p=1 t-p=0 | 256 | 256 | 256 |
| p=1 t-p=1 | 256 | 256 | 256 |
| p=1 t-p=2 | 192 | 192 | 256 |
| p=1 t-p=3 | 256 | 256 | 256 |
| p=1 t-p=4 | 192 | 192 | 256 |
| p=2 t-p=0 | 256 | 256 | 256 |
| p=2 t-p=1 | 256 | 256 | 256 |
| p=2 t-p=2 | 256 | 256 | 256 |
| p=2 t-p=3 | 256 | 256 | 256 |
| p=2 t-p=4 | 32 | 32 | 256 |
