# Development test of global physical-form compression

Status: prospective development protocol, not a confirmation experiment or a novelty claim.

Freeze this file and the generated input list before inspecting compression or timing outcomes.
The parent comparator is research/factoring commit aed0b131e62e6d0d1086b40d8566fc2731df6cca.
Do not modify any earlier frozen implementation, cohort or timing record.

## Question and fixed methods

On the same complete fifth-root geometric partition, does merging repeated physical forms
repay preparation and merge costs? Canonicalize each nonempty row (A,B,C0,K) with step four
by orienting (A,B) lexicographically positive, taking c=C0 mod4, and translating its integer
indices. Union overlapping or touching index intervals per key (A,B,c). Apply the unchanged
modulo-three unit-hyperbola mask after the union. Sorting is deterministic.

Compare a matched unmerged fine partition, its merged variant, and the unchanged screened
coarse partition. Both fine methods use the existing coordinate screen, the same 2/3/5 and
square prechecks, and the same post-preparation Q3 mask. Thus the fine baseline is a new
matched wrapper, not a rerun of the older unmasked global implementation. Both prepare
every nonsingleton panel before arithmetic. Use the existing exact Python batch kernel
for all three. A later native port is
outside this development test. Fixed baby length for the count theorem is the unmerged fine
partition's length; the executable kernel also reports its own ceil(sqrt(retained levels))
choice, which need not preserve exact counts or early-exit behavior. Do not conflate them.

## Development inputs

Generate 24 distinct unequal-prime products with Python Random(2026120402): target total
bits 24, 32, 40, 48, three balanced and three unbalanced products per target. A factor has
half the target bits for balanced and one third for unbalanced (integer division); the other
has the remaining bits. Generate uniform odd integers in the prescribed factor bit ranges
and accept only deterministically tested primes. The 64-bit Miller–Rabin bases are
2,325,9375,28178,450775,9780504,1795265022. Reject duplicates and any N present in earlier
factoring timing JSON/JSONL files. Store N and generation labels in the manifest; solvers get
only N. Factor labels are not inputs to selection or search. This is a development cohort,
so it cannot later be called fresh confirmation data for a tuned method.

## Cost accounting and decision

First record complete preparation (including singleton factor checks), number of raw and
merged forms/groups, level sums before and after mask, fixed-budget giant counts, and actual
kernel table/list sizes. Count comparisons/row visits and charge all preparation and merging.
A structural reduction alone is not a speedup claim.

After correctness and count checks, freeze code hashes and run three complete timing
repetitions in rotated method order, serially, with a 30-second per-query deadline. Include
preparation, merging, masking, arithmetic, fallback, result construction and strict proper
factor validation. Exclude imports, corpus validation and diagnostic JSON serialization.
Record failures/timeouts; do not discard or replace inputs. Report the median of summed
workloads, all input medians and paired ratios. No inferential significance claim is planned.

Promote only if merged fine search costs at least 10 percent less than unmerged fine search
and wins at least 16 of 24 input medians. Even if this passes, do not claim competitiveness
unless it also beats the unchanged coarse search. A native/strong-baseline confirmation
requires a separate prospectively frozen experiment. If duplication is negligible, or the
complete cost loses, stop the simple merge route. Direct generation of shared forms is a
separate possible next mechanism; it must save acquisition as well as arithmetic.
