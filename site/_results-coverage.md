62,720 random instances in 1,344 cells, 100 per cell for the crossed families and 20 for the controls; grid: n in [2, 3, 4, 5, 6, 8, 12], p in [1, 2, 3, 4, 6], t = p + r for r in [0, 1, 2, 3, 4, 6] and t in 2p, 3p: 224 cells. One thread and 10 s of refinement per instance; every certificate goes through both checkers, the Lean one with 120 s per certificate.

A share reads: percent [95% Wilson interval].

| Family | Kind | Instances | Whole front exact | Fastest point certified | Ran out of time |
|---|---|--:|---|---|--:|
| `asymmetric-between-hubs` | crossed, map | 22,400 | 44.0% [43.4, 44.7] | 70.9% [70.3, 71.5] | 536 |
| `ns-crossed` | crossed, random table | 22,400 | 55.1% [54.4, 55.7] | 85.9% [85.4, 86.3] | 371 |
| `asymmetric-beyond-goal` | aligned, map | 4,480 | 98.1% [97.7, 98.5] | 99.9% [99.7, 100.0] | 78 |
| `ns-aligned` | aligned, random table | 4,480 | 99.2% [98.9, 99.4] | 100.0% [99.9, 100.0] | 26 |
| `sym-metric` | symmetric, random points | 4,480 | 100.0% [99.9, 100.0] | 100.0% [99.9, 100.0] | 0 |
| `symmetric-line` | symmetric, map | 4,480 | 100.0% [99.9, 100.0] | 100.0% [99.9, 100.0] | 0 |

The crossed families by t and p, then by the number of points of the front:

| Crossed | map: whole front | fastest point | instances | random table: whole front | fastest point | instances |
|---|--:|--:|--:|--:|--:|--:|
| t = p | 100.0% | 100.0% | 3,500 | 100.0% | 100.0% | 3,500 |
| p divides t | 62.2% | 100.0% | 13,300 | 64.3% | 100.0% | 13,300 |
| p does not divide t | 17.5% | 28.5% | 9,100 | 41.7% | 65.2% | 9,100 |
| 1 point | 85.2% | 85.2% | 8,117 | 88.5% | 88.5% | 9,596 |
| 2 points | 44.7% | 49.2% | 2,585 | 69.8% | 72.5% | 1,776 |
| 3–4 points | 38.8% | 60.9% | 3,176 | 61.2% | 83.7% | 2,201 |
| 5–8 points | 16.4% | 62.2% | 3,245 | 31.9% | 84.1% | 2,935 |
| 9–16 points | 0.6% | 63.3% | 3,105 | 9.1% | 83.8% | 3,271 |
| 17–32 points | 0.0% | 76.5% | 1,666 | 1.2% | 89.6% | 1,856 |
| 33+ points | 0.0% | 100.0% | 506 | 0.1% | 96.7% | 765 |

| Question | Instances | Result |
|---|--:|---|
| Does the flow model of all plans contradict a bound `zeno` certified? | 536 sampled, 1,292 certified bounds | 0 contradictions |
| One plane: are `zeno`'s points the front that {{< node "Corollary 5.18" >}} gives? | 11,760 | 11,760 |
| Is a fastest point below the work bound? | 62,720 | 0 |
| Do the checkers accept `zeno`'s certificates? | 40,010 written | `zeno check` 40,010, Lean `zeno-check` 39,995, 0 rejected, 15 not finished within 120 s |
| Crossed, p divides t: is the fastest point certified? | 26,600 | 26,600 |
| Crossed, out of time at 10 s: exact with 60 s? | 60 run again | 0 |

Over the crossed families, when t = p the whole front is exact on every one of the 7,000 instances, and when p divides t the fastest point is certified on every one of the 26,600 instances, so in every cell of the grid.

On the sample, the flow model of all plans (CP-SAT) solved 296 fronts that `zeno` does not certify. 185 of them (62.5% [56.9, 67.8]) lack only the bound: `zeno`'s points are the front of all plans. 111 (37.5% [32.2, 43.1]) lack a plan, at the fastest point in 97 and in a gap in 23. Of the 133 levels where a better plan exists, hub flights alone reach it at 0 of them; the others need central flights. Of the 139 sampled fastest points that `zeno` leaves open, 97 have a faster plan and 42 lack only the bound.
