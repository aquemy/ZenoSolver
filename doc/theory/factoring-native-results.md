# Native factoring results and the remaining search cost

The exact native implementation with coordinate screening is **2.916 times
faster than the original Python solver** on this fresh cohort. It remains
**24.904 times slower than native FLINT Pollard-Brent** and loses all 80
per-input median comparisons. Neither predeclared competitiveness gate passes.
The screen is a useful preparation improvement. This is not a competitive
factoring result or a new complexity bound.

## Frozen complete-cost comparison

The [protocol](factoring-native-protocol.md), generator and manifest were
committed at `802015e` before any search on these inputs. Methods were committed
at `c80c36d` before the single timing run. All 3,200 planned queries completed
and passed the same proper-factor multiplication check. No timing was replaced,
no failed query was removed, and no method, input, budget or endpoint changed
after measurements. Protocol deviations: none.

The 80 random unequal-prime products span 31–64 bits. Each target size has eight
balanced and eight unbalanced products. Solvers receive N alone. Independent
regeneration verifies labels, sampling order, and disjointness from 519 old
inputs across 18 saved timing experiments, including their companion records.
The primary endpoint is the median of five sums of 80 complete query costs,
not a sum of per-input medians.

| Method | Median complete workload (ms) | Range of five totals (ms) |
| --- | ---: | ---: |
| Original Python split search | 571.686504 | 561.299–609.248 |
| Python interface control | 582.283879 | 568.532–602.900 |
| Python with coordinate screen | 488.698457 | 461.679–536.818 |
| Native geometry, Python arithmetic | 503.752706 | 497.303–566.571 |
| Python geometry, native arithmetic | 300.786959 | 286.697–323.235 |
| Complete native bulk search | 215.154709 | 209.082–218.895 |
| Complete native bulk with screen | 196.050081 | 190.986–210.384 |
| Native FLINT Pollard-Brent | 7.872207 | 7.637–8.207 |

These are local measurements on macOS 15.7.1 arm64, Python 3.12.8, Apple Clang
17.0.0, GMP 6.3.0 and FLINT 3.3.1. Five repetitions on one machine establish
neither statistical generalization nor cryptographic-size performance. The
previous 48-input experiment is not pooled with this larger cohort, so its
103-fold gap must not be compared directly with this 24.9-fold gap.

## What the matched controls establish

The Python interface control costs 1.854% more than the original solver. It
keeps the cost of introducing native backend hooks visible. Relative to this
control, native geometry costs 0.8651 times as much, native arithmetic costs
0.5166 times, and the complete native bulk costs 0.3695 times. The individual
savings are not additive: the mixed variants cross the Python/native boundary
between preparation and arithmetic, while the complete variant uses one call.

Coordinate screening reduces the complete Python workload by 16.07%, with
76/80 per-input median wins over its interface control. It reduces the complete
native workload by 8.88%, with 71/80 wins over native unscreened search. Both
matched workloads improve and all non-geometry semantics agree, satisfying
the screen's promotion rule on this cohort.

Across the 80 inputs, the screen passes 1,692 of 1,840 nonsingleton panels.
Gauss steps fall from 3,797 to 413 and direction tests from 29,440 to 2,368.
The unchanged arithmetic exits through exact line recovery on 40 inputs,
order GCD on 39, and polynomial GCD on one. None needs the width52 fallback.
These are algorithmic counts from the frozen records, not a new phase profile.

The native port still pays for complete preparation before factor discovery,
its shared power table, modular operations and GCD checks. It retains exact
integers, work counters and full diagnostic output; the native baseline returns
one factor. This tested port does not prove an optimal native implementation.
Final multiplication checking is retained for every method and is small:
its median summed cost is 0.047035 ms for screened native search and 0.024037 ms
for FLINT. Dropping it cannot explain or close the measured gap.

## Predeclared input families

| Target bits / family | Screened native (ms) | Native Brent (ms) | Cost ratio | Screened native input wins |
| --- | ---: | ---: | ---: | ---: |
| 32 / balanced | 1.4070 | 0.0677 | 20.78 | 0/8 |
| 32 / unbalanced | 1.3915 | 0.0297 | 46.77 | 0/8 |
| 40 / balanced | 2.6025 | 0.1130 | 23.03 | 0/8 |
| 40 / unbalanced | 1.3233 | 0.0321 | 41.19 | 0/8 |
| 48 / balanced | 7.0401 | 0.2843 | 24.76 | 0/8 |
| 48 / unbalanced | 2.0296 | 0.0374 | 54.24 | 0/8 |
| 56 / balanced | 29.4377 | 1.4015 | 21.00 | 0/8 |
| 56 / unbalanced | 4.3030 | 0.0386 | 111.53 | 0/8 |
| 64 / balanced | 129.2650 | 5.7840 | 22.35 | 0/8 |
| 64 / unbalanced | 15.2239 | 0.0678 | 224.43 | 0/8 |

The strongest balanced stratum still costs more than twenty times the baseline.
The gap grows sharply on larger unbalanced products. No stratum has the required
10% workload saving and at least six of eight input wins. The observed overall
speedup is an implementation improvement; no useful winning class was found.

## Correctness and provenance

All seven research paths preserve factor choice, panel descriptions, row order,
masking, fallback behavior and every logical counter outside geometry. The
independent audit validates all raw rows, complete-only totals, ten strata,
per-input summaries and both decision gates. All 640 distinct query outcomes
reproduce without retiming. Eighty fresh native preparations are independently
checked against the old exact geometry, physical row reconstruction and literal
modulo-three masks. The original measured binaries and recorded GMP headers
and libraries were revalidated locally.

Separate bounded controls include 14,693 complete queries across seven paths,
1,992 exact geometry preparations, 708 signed-rational width cases and 10,634
arithmetic cases. Normal Python and `-O` give identical records. The native
arithmetic passes AddressSanitizer and undefined-behavior checks, and a retained
C ABI harness checks allocation/free and malformed transport. Fifteen audit
corruptions are rejected. These are implementation and independent-checker
evidence, separate from the informal coordinate-screen proof.

Compilation, imports, library loading, corpus checks and evidence serialization
are outside the clock. Per-query preparation, conversions, JSON transport,
native allocation and cleanup, fallback, result creation and final checking
are inside. Exact source and build records are in the timing JSON. The search
interface supports 2<=N<2^64, with arbitrary-precision intermediate integers.
Explicit resource failures are retained. The fixed 30-second alarm is soft for
native calls; every measured query returned within budget.

## Next algorithmic target

Keep the screened native implementation as a verified research comparator.
Another local speedup alone will not establish the intended factoring result.
The [dyadic budget proof](factoring-dyadic-budget-floor.md) identifies a concrete
obstacle: one full coordinate panel forces S=Omega(sqrt(N)) retained levels,
and hence a planned baby table of Omega(N^(1/4)). Changing primitive directions
alone cannot remove the planned-list floor while whole real-triangle intervals
and the modulo-three mask are retained. This is an informal policy-specific
bound, not a lower bound for factoring or every execution: early GCDs can
return before the table is built.

The next target must change the cover, exclusion strength or representation
of allowed levels, with all acquisition and arithmetic costs charged. The
existing fifth-root mesh escapes this particular floor, but its earlier
complete Python measurements lost to the coarse mesh. Repeating that partition
without a cost advantage, or merely reducing level counts, would not meet the
research goal. The new native comparator makes a future complete-cost test
possible; no such new-policy speedup has been measured here.

## Evidence and reproduction

- [Protocol](factoring-native-protocol.md), [manifest](checks/factoring_native_manifest.json), and [frozen driver](checks/factoring_native_comparison.py).
- [Complete measurements](checks/factoring_native_timings.json) and [raw query records](checks/factoring_native_timings.raw.jsonl).
- [Independent audit](checks/factoring_native_audit.py), [metadata audit](checks/factoring_native_audit_results.json), and [exact-runtime replay](checks/factoring_native_replay_results.json).
- [Screened Python controls](checks/factoring_screened_search_results.json), [native geometry controls](checks/factoring_native_geometry_results.json), [kernel controls](checks/factoring_native_kernel_results.json), and [complete native controls](checks/factoring_native_search_results.json).

Build a new native library with `factoring_native_search.py --build PATH`.
Set `FACTORING_SEARCH_LIBRARY=PATH`; the pinned FLINT adapter discovers a
python-flint 0.8.0 installation. Run `factoring_native_audit.py --self-test`
for metadata validation and `--replay` for untimed execution of all 640 queries.
Use `--verify-runtime` only where the original recorded binaries and dependency
paths remain available. CI rebuilds the same sources and explicitly reports
platform binary differences; it never regenerates timing evidence.
