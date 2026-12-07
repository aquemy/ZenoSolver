# Three structural routes toward useful factorization

The three directions were pursued in order: signed orbits, exact form merging,
and coupled projections. None establishes a new competitive factorization algorithm. The second produces a useful internal improvement:
exact form merging makes the fine-cover method 1.856 times faster on the frozen
development workload, but it remains 35.579 times slower than the existing
screened coarse method. This is not a comparison against FLINT.

## 1. Signed orbits: a valid partial kernel, without the proposed shared bound

The [orbit proof](factoring-orbit-collision.md) establishes the common lattice,
lift independence, signed CRT centers, exact carry accounting, and prime-factor
collision. An independent whole-orbit example shows that dropping the carries
can miss a true factor collision.

The implemented unbalanced two-list construction has charged list size
`d + H' h/d`, where h is the number of signs and H' is the carry-expanded index
window. Choosing d gives roughly `sqrt(h H')` when `H'<=h`; otherwise the
available bound is `h+H'`, up to logarithmic and integer-arithmetic costs. It
uses known meet-in-the-middle and multipoint machinery. It does not establish
the desired sharing cost `H + R sqrt(h)` across R blocks.

For polynomially bounded CRT modulus, h is subpolynomial in N. The saving regime
is inactive in the usual fifth-root balance, where H grows as a positive power
of N. No complete-factorer timing cycle is justified by this partial result.
This is a limit of the attempted constructions, not an impossibility theorem
for every structured collision algorithm.

The exact kernel returns a proper factor, a represented-prime exclusion, or an
explicit unresolved outcome. Composite pairwise-coprime input moduli represent
only their specified signs; they are not silently treated as complete quadratic
root orbits. Complete coverage and fallback remain obligations of a whole solver.

[Independent controls](checks/factoring_orbit_controls_results.json) cover 1,587
complete orbits, 137,004 lifts, 3,672 Fermat collisions, 46 resultant identities,
15,164 generic collision cases and 5,865 wrapper cases. Normal and optimized
Python produce identical records. These finite checks support the informal
proof; they do not establish a new factoring exponent or literature novelty.

## 2. Form merging: what was frozen and measured

The [protocol](factoring-form-compression-protocol.md) was committed at
`0d529df`, the [24-input manifest](checks/factoring_form_compression_manifest.json)
at `44f5523`, and all timed code was committed before the
[source freeze](checks/factoring_form_compression_freeze.json). The freeze points
to `908bbc0` and hashes 19 source/protocol/input files. Timings began after the
freeze commit `8fb3fb5`.

The fresh development inputs are unequal-prime products with actual lengths
23–48 bits, generated independently of earlier saved timing inputs. Each of four
target sizes has three balanced and three unbalanced products. Algorithms receive
N alone. The factor labels are used only for corpus validation outside timing.

Three complete methods use the same exact Python arithmetic kernel:

- **Fine:** a matched fifth-root cover with coordinate screening and Q3 filtering.
- **Merged fine:** the same preparation, followed by exact signed physical-form
  interval union and then the same filter.
- **Coarse:** the unchanged screened dyadic method.

The fine baseline is a new matched wrapper, not the earlier unmasked global
implementation. Every method includes its preparation, checks, arithmetic,
fallback, result construction and strict proper-factor validation. There were
three serial repetitions with rotated method order and a 30-second deadline per
query. No inputs, failures or repetitions were discarded. All 216 queries
completed successfully; no fallback was used.

## 3. Complete runtime result

The endpoint is the median of three summed 24-input workloads, not the sum of
per-input medians. Measurements are descriptive development evidence.

| Method | Median complete workload | Range across three repetitions |
|---|---:|---:|
| Fine | 7.560052 s | 7.510216–7.648630 s |
| Merged fine | 4.073391 s | 3.972791–4.091535 s |
| Coarse | 0.114487 s | 0.094551–0.129358 s |

Merging saves 46.12% against the matched fine method and wins 21 of 24 input
medians. It passes the predeclared internal promotion gate of at least 10%
aggregate saving and at least 16 wins. It wins **zero** input medians against
coarse search and costs **35.579 times more** over the median workload.

The three losses against fine search are retained: `24-unbalanced-1`,
`32-balanced-2`, and `32-unbalanced-0`. The complete
[summary](checks/factoring_form_compression_timings.json) gives every paired
median and the [raw record](checks/factoring_form_compression_timings_raw.jsonl)
retains all queries. Timing variability, especially in the shorter coarse
workloads, is visible above. No significance, generalization or cryptographic-size
claim is made. This cohort cannot be reused as fresh confirmation for tuning.

## 4. What changed, and what still costs too much

The following counts sum one complete workload; deterministic work records agree
across all three repetitions. Planned counts and executed work are separate.

| Quantity | Fine | Merged fine | Coarse |
|---|---:|---:|---:|
| Nonsingleton panels prepared | 75,955 | 75,955 | 408 |
| Width direction tests | 601,104 | 601,104 | 688 |
| Retained levels, with row multiplicity | 1,587,259 | 1,444,097 | 18,623,789 |
| Planned baby-plus-giant entries | 134,083 | 54,331 | 27,507 |
| Executed giant steps | 128,595 | 47,427 | 10,556 |

Merging reduces physical rows from 75,955 to 29,039 and post-mask groups from
129,868 to 49,077. The main structural gain is less fragmentation, rather than
a large reduction of retained levels. The fine and merged variants have the same
per-input exit mechanisms. Their preparation counts remain identical.

At the original fixed baby budgets, planned giants fall from 129,868 to 50,245.
The executable recomputes its budgets after merging and plans 50,301 giants.
This small increase relative to the retained-budget alternative illustrates why
[the union theorem](factoring-form-compression.md) is stated at fixed H.

The counts identify two remaining costs: acquiring the many fine panels and
processing the many distinct progression groups. They are not a timed stage
attribution. Direct generation of shared forms would address the first cost,
but would still need to beat the second; this experiment does not show that
avoiding duplicate preparation alone would make the method competitive.

## 5. Coupled projections: a sound product with a stronger existing comparator

The [joint-projection gate](factoring-joint-projection-gate.md) examines two forms
of the same factor pair, `u=Ax+By` and `v=Cx+Dy`, with nonzero determinant delta.
Their exact conic relation is

    (Du-Bv)(Av-Cu) = delta^2 N.

There is a valid way to avoid enumerating a U-by-V grid: form the product of
`Du-Bv` over the grid by a univariate product tree and multipoint evaluation.
Its arithmetic size is roughly U+V, with coefficient GCDs, exact whole-modulus
matches, separation and localization handled explicitly. If delta is a unit
modulo N, a represented proper divisor x gives `gcd(N,Du-Bv)=x`. A negative unit
product therefore excludes the block. Auxiliary factors need not belong to it.

But the narrower projection already gives an unconditional exact algorithm:
enumerate its levels, solve `Ax^2-u*x+BN=0` (or the corresponding second-form
quadratic), and check both roots against divisibility and the other projection.
The linear degeneracies are easy; the zero polynomial is impossible because
the projection matrix is nonsingular. This costs only `min(U,V)` exact root
recoveries, with input bit costs charged. The proposed independent-block
product bound does not improve this existing bound. It does not warrant a new
solver or another timing cycle.

Reducing the conic modulo each prime divisor of N turns it into two lines. A modular
norm equation alone therefore loses the exact integer hyperbola constraint.
This is a limitation of that specific relaxation, not an impossibility result
for coupled algebra. A useful new primitive would have to share work across
many distinct blocks, or obtain stronger cheap exclusions than either marginal
projection. No such bound is established here.

[Independent joint-projection controls](checks/factoring_joint_projection_controls_results.json)
check 27,916 exact-line cases, 11,376 joint blocks, 94,800 literal projection
pairs, 800 product identities and 800 safe residue-deduplication cases. Both
quadratic roots and zero-coefficient cases are covered. Normal and optimized
Python agree. These are bounded identity and oracle checks, not a new joint
solver or performance experiment.

## 6. Verification and decision

[Form controls](checks/factoring_form_controls_results.json) include 3,040 literal
unions, 1,216 masks, 21,280 fixed-budget inequalities, 370 complete searches,
96 corrupted certificates and four forced fallbacks. The negative checker
rebuilds the cover and uses an independent endpoint sweep. All 24 cohort
preparations were checked before timing. Eleven timing-record corruptions were
rejected, with failures retained rather than assigned zero cost.

The saved-evidence audit checks the pre-timing source blobs, raw hash, query order,
full coverage, strict factors, deadlines, summary arithmetic and deterministic
repeat records. An untimed replay reproduces all 72 distinct search results and
work records. Normal and optimized Python both audit the saved records. CI runs
the arithmetic controls and replay without retiming the experiment.

Exact counter replay uses CPython 3.15.2, the version recorded in the freeze.
The controls also pass on CPython 3.12.8, but that version's sort routine makes
a different number of comparisons on 23 of the 24 cohort inputs. With identical
142-row input for `24-balanced-0`, sorting takes 451 comparisons on 3.12.8 and
452 on 3.15.2; the merged rows are identical. The full control records differ
only in those comparison counters and the digest derived from them. CI therefore
checks correctness and normal/optimized agreement on Python 3.12, then uses
3.15.2 for byte-for-byte saved-counter replay. Frozen sources and timing records
remain unchanged.

**Decision:** retain exact merging as an improvement to the experimental fine
cover. Keep the existing coarse method as the practical research comparator.
Do not port this fine variant to native code merely on the basis of its internal
win, and do not describe it as a new competitive algorithm.

The next structural obligation is an affordable construction of a complete cover
with fewer distinct forms or progression groups, with generation and independent
checking charged. It must improve a full bound such as acquisition cost plus
`H + sum ceil(K_i/H)`, rather than only deduplicate a cover already constructed.
Any direct-generation proposal needs a new prospective experiment. The coupled-projection test supplies no escape through independent local
resultants. Sharing arithmetic across distinct blocks is still an unproved
research target. The overall goal of a novel useful pseudo-polynomial
factorization algorithm remains open.

## Reproduction

From the repository root, using CPython 3.15.2 for exact counter replay:

```sh
python3 doc/theory/checks/factoring_orbit_controls.py --output /tmp/orbit.json
cmp doc/theory/checks/factoring_orbit_controls_results.json /tmp/orbit.json
python3 doc/theory/checks/factoring_form_controls.py --output /tmp/forms.json
cmp doc/theory/checks/factoring_form_controls_results.json /tmp/forms.json
python3 doc/theory/checks/factoring_form_comparison.py --audit --replay
python3 doc/theory/checks/factoring_joint_projection_controls.py --output /tmp/joint.json
cmp doc/theory/checks/factoring_joint_projection_controls_results.json /tmp/joint.json
```

The comparison driver refuses to overwrite the frozen timings. Earlier frozen
methods, cohorts and measurement records were not changed.
