# Ablation of the algorithmic optimisations

`bench/tools/ablation.py` times every optimisation switch of `zeno` (`include/zeno/switches.hpp`) alone,
against all of them off, over the one-parameter sweeps `bench/instances/sweep-{sym,ns}-{t,p,n}.txt`,
and checks every run: the same front as with every switch off (symmetric), brackets that never
contradict each other (non-symmetric), and a certificate that `zeno check` accepts.

## Runs of 29 November 2026

| File | Binary | Variants | Repetitions | Limits |
|---|---|---|---|---|
| `apple-m4-max/2026-11-29-symmetric.{json,md}` | `b45346f` (#102) | off, forest-prune, forest-merge, thread-pool, step-functions, on | 3 | 300 s per run |
| `apple-m4-max/2026-11-29-non-symmetric.{json,md}` | `7f56979` (#104) | off, role-dp, schedule-search, gap-search, on, default | 2 | `--refine-seconds 30`, 180 s per run |

The `commit` field of each manifest is the checkout the driver ran from; the binary is the one named
in `executable`. `default` is the configuration as shipped (every switch on but thread-pool).

**Machine.** Apple M4 Max, 16 cores, shared with other jobs: load average 81 to 166 during the runs.
Single cells can be off by about 30%; the geometric means and the direction of each effect are the
results to read. A rerun on an idle machine is still to do.

**Optimality.** Every variant of every instance gave the reference front (symmetric: 24 instances x 6
variants) or a bracket consistent with it (non-symmetric: 14 x 6); no certificate was rejected or
timed out.

## Symmetric solver

Speed-up over every switch off, geometric mean over the 20 instances that take at least 0.5 s:

| Switch | Wall | CPU | Largest |
|---|---|---|---|
| forest-merge | 2.29x | 1.88x | 12.3x (F-p10) |
| step-functions | 1.30x | 1.56x | 7.7x (F-p2) |
| forest-prune | 1.26x | 1.21x | 2.8x (F-p24) |
| thread-pool | 0.76x | 1.00x | 1.2x; off by default since |
| all on | 3.76x | 4.61x | 12.7x wall (F-p10), 12.8x CPU (F-p2) |

All on, against the swept parameter (wall time, every switch off -> all on):

- t (family F, n=10 p=6): t=40 1.44 -> 0.55 s (2.6x); t=60 1.51 -> 0.56 s (2.7x); t=80 16.95 -> 3.64 s (4.7x).
- p (family F, n=10 t=40): p=2 5.8x; p=4 1.7x; p=6 1.6x; p=10 12.7x; p=16 3.6x; p=24 5.0x.
- n (family F, t=40 p=6): n=10 3.2x; n=15 1.8x; n=20 2.7x; n=30 29.96 -> 13.97 s (2.1x). At large n the
  sort of the one-plane table's staircases (not one of these switches) becomes the cost.
- Family G (log costs, square-root durations): 1.7x to 10.3x (G-p8) on the instances above 0.5 s.

## Non-symmetric bracket

On the instances that every variant solves exactly and that take at least 0.3 s (5 of 14):
role-dp 1.66x wall (1.52x CPU), gap-search 1.25x (1.13x), schedule-search 1.07x (1.00x),
as shipped 2.31x (1.71x).

Where the bracket with every switch off is still open after 30 s, the measure is the number of
certified gaps (the time of a variant that stays open is the budget):

| Instance | Every switch off | role-dp | gap-search | schedule-search | As shipped |
|---|---|---|---|---|---|
| NS-p2 (n=5 t=10 p=2) | 41/100 gaps, 42.4 s | exact, 2.2 s | 88/91 | 41/100 | exact, 2.4 s |
| NS-t10 / NS-p3 (n=5 t=10 p=3) | 40/93, 31 s | exact, 5.8 s | 48/95 | 40/93 | exact, 6.3 s |
| NS-n8 (n=8 t=8 p=3) | 31/92, 32.4 s | exact, 12.2 s | 48/92 | 31/92 | exact, 8.9 s |
| NS-t12 (n=5 t=12 p=3) | 16/114, 30.6 s | 52/122 | 19/114 | 16/114 | 52/122 |

schedule-search changes nothing measurable here: on these families the gap search closes gaps on cost
before it schedules any configuration. `bm-ns BM_SearchGapsWaiting` (the harmful-waiting family of
Proposition 5.7) is where the gap and schedule searches do real work; there gap-search closes all 26
gaps of n=2 t=15 p=4 in 5.7 s, against 15 of 26 in 15.8 s (budget exhausted) without it.

## One-plane table merge (#113)

`apple-m4-max/2026-11-29-table-merge.{json,md}`: the binary of #117 over `sweep-sym-n`, 3 repetitions,
with the variants off, table-merge alone, on, default (as shipped) and default without table-merge
(load average 72 to 179). Every front identical, every certificate accepted.

As shipped, with against without the switch: F-n30 19.33 -> 9.22 s (2.1x), F-n15 1.75 -> 0.87 s
(2.0x), F-n20 2.05 -> 1.78 s (1.15x), F-n10 1.17x; the family G points (0.2 to 0.4 s) are within
noise. Geometric mean over the instances above 0.5 s: 1.31x wall, 1.03x CPU. The table is built
once, single-threaded, before the parallel phases, so the gain is in wall time. As shipped against
every switch off: 4.14x on the same instances.

## Reproduce

```sh
cmake --preset release && cmake --build --preset release
bench/tools/ablation.py --exe build/release/zeno \
    --suite bench/instances/sweep-sym-t.txt --suite bench/instances/sweep-sym-p.txt --suite bench/instances/sweep-sym-n.txt \
    --item forest-prune --item forest-merge --item thread-pool --item step-functions \
    --repetitions 3 --timeout 300 --out symmetric.json --summary symmetric.md
bench/tools/ablation.py --exe build/release/zeno \
    --suite bench/instances/sweep-ns-t.txt --suite bench/instances/sweep-ns-p.txt --suite bench/instances/sweep-ns-n.txt \
    --item role-dp --item schedule-search --item gap-search --args "--refine-seconds 30" \
    --repetitions 2 --timeout 180 --out non-symmetric.json --summary non-symmetric.md
```
