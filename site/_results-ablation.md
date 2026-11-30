| Switch | Instances | Wall | CPU | Largest, wall |
|---|--:|--:|--:|---|
| `forest-prune` alone | 20 | 1.26x | 1.21x | 2.8x (`F-p24`) |
| `forest-merge` alone | 20 | 2.29x | 1.88x | 12.3x (`F-p10`) |
| `thread-pool` alone | 20 | 0.76x | 1.00x | 1.2x (`F-p10`) |
| `step-functions` alone | 20 | 1.30x | 1.56x | 7.7x (`F-p2`) |
| every switch on | 20 | 3.76x | 4.61x | 12.7x (`F-p10`) |
| `table-merge`, as shipped with against without | 6 | 1.31x | 1.03x | 2.1x (`F-n30`) |

Recorded 2026-11-29 on an Apple M4 Max shared with other jobs. Source: `bench/ablation/apple-m4-max/`.
