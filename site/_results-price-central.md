| E15's crossed instances | Instances | Whole front exact, before → after | Fastest point certified, before → after | Gaps certified, before → after |
|---|--:|--:|--:|--:|
| `asymmetric-between-hubs` | 22,400 | 72.3% → 80.2% | 86.2% → 91.5% | 76.6% → 82.6% |
| `ns-crossed` | 22,400 | 79.7% → 82.6% | 94.9% → 96.9% | 82.0% → 82.7% |
| both families | 44,800 | 76.0% → 81.4% | 90.5% → 94.2% | 79.4% → 82.7% |
| both, two planes or more | 36,400 | 70.4% → 77.1% | 88.3% → 92.9% | 71.4% → 75.9% |
| both, $t - p = 0$ | 7,000 | 100.0% → 100.0% | 100.0% → 100.0% | 100.0% → 100.0% |
| both, $t - p = 1$ | 7,000 | 69.0% → 93.6% | 83.4% → 99.8% | 85.6% → 97.7% |
| both, $t - p = 2$ | 7,000 | 67.3% → 70.5% | 77.8% → 80.1% | 87.7% → 90.4% |
| both, $t - p = 3$ | 7,000 | 69.6% → 72.7% | 89.0% → 91.6% | 83.6% → 87.1% |
| both, $t - p = 4$ | 7,000 | 75.3% → 77.9% | 92.3% → 94.1% | 85.7% → 89.1% |
| both, $t - p = 6$ | 7,000 | 77.9% → 78.7% | 96.9% → 97.3% | 78.2% → 79.2% |
| both, $t - p = 8$ | 1,400 | 69.7% → 69.9% | 100.0% → 100.0% | 46.4% → 46.9% |
| both, $t - p = 12$ | 1,400 | 66.3% → 66.5% | 100.0% → 100.0% | 29.1% → 29.3% |

| E18's instances | Instances | Whole front exact, before → after |
|---|--:|--:|
| `asymmetric-between-hubs` | 1,680 | 76.4% → 90.5% |
| `ns-crossed` | 3,000 | 73.9% → 78.5% |
| both | 4,680 | 74.8% → 82.8% |

*Before* is `--switches price-central=off`; *after* is the default command. E15's instances: 100 draws in each of its 224 cells, on its two crossed families. Of E18's class b2, the items whose prices exist only on the instance's own central table, 539 of 539 are certified after. Both checkers accept all 40,331 certificates that the after arm writes; of 3,958 mutated certificates, both reject the 3,470 that must be rejected.

