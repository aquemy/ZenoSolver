# Exact union of repeated physical-form intervals

Status: informal proof for the mechanism in
[the form-compression module](checks/factoring_form_compression.py).
This note establishes exact coverage and nonincrease of specified list counts
at a fixed baby length. It establishes no runtime improvement, new factoring
exponent, or novelty claim. The prospective comparison is governed by
[the development protocol](factoring-form-compression-protocol.md); empirical
results belong in a separate report.

The mechanism first prepares every fine geometric panel. It then merges
repeated physical linear forms before applying the existing modulo-three
filter and collision kernel. Consequently it can save later arithmetic while
still paying for every original preparation.

## 1. Rows and their exact canonical form

A row `(A,B,C0,K)` represents the physical equations

    A x+B y = C0+4k,  k=0,...,K-1,                          (1)

where A,B,C0,K are integers, `(A,B)!=(0,0)`, and `K>=0`.
The empty row `K=0` represents nothing and is discarded. No geometric or
primality assumption is needed for the interval-union argument itself.

Orient each nonempty row so that `(A,B)` is lexicographically positive. If
`A<0` or `A=0,B<0`, replace it by

    (-A,-B,-C0-4(K-1),K).                                  (2)

Negating both sides and reversing the K terms proves that (2) represents
exactly the same equations as (1). Negating C0 alone would be incorrect.
Do not divide the coefficients by a common divisor: doing so can change the
step and the represented congruence class.

For the resulting C0 let `r=C0 mod4` be in `{0,1,2,3}` and set

    l=(C0-r)/4,  u=l+K-1.                                  (3)

The canonical record is `(A,B,r,l,u)`. Its index interval `[l,u]` means
`A x+B y=r+4j`. Negative endpoints use exact integer arithmetic.
Only records with the same key `(A,B,r)` are merged. Different residues
modulo four cannot be joined as one step-four row. Proportional but unequal
coefficient pairs are not identified by this mechanism.

For each key, sort by the interval endpoints and merge overlap or adjacency:
the next interval starts no later than `previous_end+1`. A genuine missing
index is preserved. The result is a sorted list of maximal disjoint integer
intervals, separated by at least one missing integer.

**Exact-union lemma.** The returned rows represent exactly the union of the
input equations. They introduce no missing intermediate level and discard
no represented level.

The proof is the ordinary union of integer intervals after the bijective
changes (2)--(3). Every output interval consists of a chain of overlapping
or adjacent input intervals and hence contains exactly their union. Output
rows are reconstructed as `(A,B,r+4l,u-l+1)`.

This preserves any earlier coverage proof: if a candidate factor pair was
represented by some input row, it is represented by an output row. It does
not require remembering which original panel produced a successful proper
factor, since multiplication verifies that factor directly.

## 2. The fixed-budget giant-count theorem

Fix a positive integer baby length H. A nonempty progression of K levels has
the scheduled giant count `ceil(K/H)`. Define

    G_H(input)=sum_i ceil(K_i/H),

with empty rows contributing zero. Consider one merged component containing
input intervals indexed by I and having output length L. Then

    L <= sum_(i in I) K_i,
    ceil(L/H) <= ceil(sum_(i in I) K_i/H)
              <= sum_(i in I) ceil(K_i/H).                 (4)

Summing (4) over keys and components proves

    levels(output) <= levels(input),
    nonempty_rows(output) <= nonempty_rows(input),
    G_H(output) <= G_H(input).                              (5)

The comparisons count multiplicity between different keys. The mechanism
need not eliminate every possible algebraic duplication to satisfy (5).
With the same H, the scheduled combined list size `H+G_H` also cannot
increase. This is a statement about complete planned lists, not about the
number of operations executed before an early factor is found.

The existing executable kernel independently chooses
`H=ceil(sqrt(sum K))` for its actual selected rows. Thus its automatic H can
change after compression. Pointwise dominance for fixed H does not imply
dominance after that change. The existing
[joint-selection note](factoring-joint-selection.md#3-exact-retained-count-selection-and-shared-lists)
gives the concrete lengths `[5,5,3,4]` versus `[5,5,6]`: their automatic budgets
are respectively 5 and 4, and their combined list sizes are 9 and 10. The
last two old intervals can overlap in one index, so this pattern is compatible
with exact union.

For a guaranteed list-count comparison, keep the original H available, or
minimize the same count over a set of budgets that includes it. The current
comparison records both the theorem's fixed-budget counts and the executable
kernel's automatic counts. This note does not claim that the kernel has been
changed to retain the old budget.

## 3. Applying the modulo-three mask after merging

Assume `3` does not divide N, as ensured by the complete wrapper's small-prime
precheck. Every factor pair with `xy=N` has a unit residue pair modulo three.
Since the two units are their own inverses, the physical form can take only

    T_(A,B,N) = {A+B N, -A-B N} mod3.                       (6)

This set has one element if `A+BN=0 mod3` and otherwise two. It includes the
case in which both physical coefficients vanish modulo three. This is the
existing unit-hyperbola mask, whose role is explained in
[the sparse-baby note](factoring-sparse-babies.md).

For a canonical key `(A,B,r)`, define the allowed **global index** classes

    Q_(A,B,r,N) = {q mod3 : r+4q is in T_(A,B,N)}.           (7)

The classes in (7) are fixed for the key. The allowed offsets relative to an
individual row start need not be the same after a merge. Reusing those local
offsets without translation would be unsound.

For a row interval `[l,u]` and an allowed class q, the surviving indices have
`j=q+3v`, where

    ceil((l-q)/3) <= v <= floor((u-q)/3).                  (8)

Thus each nonempty class produces one step-twelve physical progression.
Equation (8) is an exact restriction, including short intervals, negative
indices, and endpoint equality.

**Filtered-union theorem.** Apply the same mask (6) to every input row and to
every merged row. Then, for every fixed H, the total retained level count,
number of nonempty step-twelve progressions, and scheduled giant count cannot
increase after merging.

To prove this, fix a key, a merged component, and one allowed q. Intersecting
its exact union with the class `j=q mod3` commutes with union. In v coordinates
the output is exactly the union of the corresponding input intervals from
(8), and it is one integer interval when nonempty. Its length is at most the
sum of their lengths. Apply (4) to these lengths, then sum over components,
keys, and allowed classes. Every nonempty output branch has at least one
nonempty input branch, which also proves the group-count statement.

Sign normalization is harmless here: negating the physical equation preserves
the unit-pair test and reverses its represented levels. It merely permutes
index residue classes. Distinct original `C mod4` keys remain distinct after
the mask: their step-twelve branches have different residues modulo four and
therefore cannot share a residue modulo twelve. A further step-twelve union
would need the full key `(A,B,C mod12)`; it is not implicitly performed here.

The theorem concerns the union of valid physical equations. It does not infer
that every surviving modular level contains a factor, nor does it identify
occupied exact hyperbola levels for free.

## 4. Acquisition and bit costs

Let P be the number of input rows, including empty rows, and let B bound the
bit length of their coefficients, endpoints, counts, and the integer endpoint
arithmetic used above. Canonicalization reads all P rows and uses O(P)
integer operations. Sorting fixed-length tuples uses `O(P log(P+1))`
comparisons on B-bit integers, hence `O(P B log(P+1))` comparison-bit work.
The subsequent merge and distinct-key count are linear scans. Counting
indices, forming endpoints, and constructing output rows add
`P poly(B)` bit work; for the fixed steps four and twelve these are elementary
integer operations. Storage is O(PB) bits up to container overhead.

The implementation counts distinct keys by adjacent comparisons in the
already-sorted records. It does not rely on hashing arbitrary large integers
to obtain this deterministic sorting bound. Its independent verifier likewise
uses a sorted flat endpoint-event list. The two-element modulo-three image
set in (6) has constant bounded size.

The mask is applied to the output rows with three residue trials per row.
Its work is linear in the number of output rows, with integer-bit costs
charged. Sorting/comparison counters describe operations; they are not a
wall-time model. Exponentiation, polynomial construction, GCDs, line recovery,
order failure, and fallback still have their own costs in the existing
collision kernel.

Most importantly, **post-preparation merging still pays for P preparations**.
The actual wrapper uses the complete fifth-root geometric partition. Both
fine variants have identical small-prime and square prechecks, singleton
checks, coordinate screening, and per-panel preparation. Merging starts only
after all nonsingleton rows have been acquired, unless an earlier singleton
check has already returned a factor. Compression does not retroactively save
those geometry computations.

A method that directly generates a few shared forms would be a different
algorithm. It would need to establish complete factor coverage, produce its
bounds and congruence classes, and provide a checker without hiding the old
P-panel acquisition in either generation or verification. The interval-union
lemma supplies none of those acquisition savings by itself.

## 5. Independently checking a negative result

A returned proper factor is checked by exact division and multiplication.
For a claimed complete exclusion, the checker follows different control flow
from the generator:

1. Reconstruct the fixed fifth-root partition from N and verify every panel
   descriptor. Singleton panels are checked by division. For a nonsingleton
   panel, rebuild the physical projection from its rational vertices and
   supplied primitive normal. Check the exact floor/ceiling bounds. The
   checker does not trust minimum-width optimality or diagnostic counters.
2. Canonicalize each reconstructed row by its two oriented physical
   endpoints. Emit signed events `+1` at l and `-1` at `u+1`. Sort the flat
   events by key and position; sum events at the same position and report
   exactly the regions with positive coverage depth. This endpoint sweep is
   independent of the generator's sorted interval-merging loop.
3. Enumerate the two literal unit pairs modulo three and reconstruct the
   allowed step-twelve rows. Require exact agreement with the submitted
   selected list, including its ordering and integer values.
4. Run the existing independent step-twelve prime-exclusion verification.
   Small-order or unresolved arithmetic cannot be accepted as an exclusion.
   When the complete width fallback was used, verify that separate complete
   proof instead of relying on the attempted merged rows.

This checks both the compression and its use in a complete cover. The sweep
has `O(P log(P+1))` comparisons and O(P) integer events, in addition to all
panel checking and modular exclusion work. It is not a constant-size or
constant-time certificate. Removing a panel, filling a real gap, changing a
residue class, or corrupting a floor/ceiling bound must not be legitimized by
matching a final GCD alone.

## 6. What this phase can establish

The proved mechanism removes duplicate represented levels and unnecessary
fragmentation for equal oriented physical forms. At a retained fixed baby
budget it cannot worsen the complete list counts, before or after the Q3
mask. The proof does not establish that meaningful duplication occurs in the
chosen fine cover, that merge cost is repaid, or that the resulting complete
factorer is faster than the unchanged coarse method.

Those are the separate questions fixed by the
[prospective development protocol](factoring-form-compression-protocol.md).
An automatic baby-budget change, a different order of exact collisions, and
preparation overhead can all affect complete execution. A measured failure
would stop the simple post-preparation merge route without refuting a future
algorithm that acquires a compressed complete cover directly.
