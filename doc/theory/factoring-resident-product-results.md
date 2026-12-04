# Resident arithmetic and implicit modular-product results

The goal remains a new useful classical factoring algorithm, with all discovery,
construction, search and recovery costs included. This cycle establishes a
local product construction and two reasons not to promote the current complete
search recipe. It does not establish competitiveness or mathematical priority.

## 1. Exact product construction

For supplied parameters, the new primitive computes

    product_(0 <= j < R) [z+d*((c*j+t) mod m)] mod N,

with optional closed physical clipping. It preserves repeated leaves. Splitting
indices into blocks turns modular wrapping into two intervals in a short sorted
list. Batched monic polynomial queries reuse that list and its product tree.
The informal proof gives soft-O(h+R/h) structural cost, hence soft-O(sqrt(R))
with a balanced block size, using fast arithmetic. Reading all parameters,
construction, queries, the tail, and proper-factor localization are charged.
The bit bound includes every input coefficient. Python's built-in integer
multiplier is not assumed quasi-linear.

A whole-modulus product GCD is localized within the same bound when retained
physical leaves are certified to lie strictly between 1 and N. Otherwise the
routine can correctly return unresolved. It is a product over supplied support,
not a method for discovering support containing an unknown factor.

[Proof and contract](factoring-modular-product.md).
[Portable controls](checks/factoring_modular_product_results.json).
[FLINT controls](checks/factoring_modular_product_flint_results.json).
Both backends pass 1,607 product cases against 37,414 literal index evaluations,
720 polynomial primitive checks, 648 corrupted-result checks and 37 malformed
inputs. Growing cases reach R=4,096. Normal and optimized-Python outputs agree.
The semantic checker uses a different blocking but shares arithmetic primitives;
only the bounded literal oracle is an independent implementation.

## 2. Removing interface work does not close the measured gap

The [prospective protocol](factoring-resident-protocol.md) was committed at
`d49f2d01d78e2da8ceab0d146f747c877d770164` before freezing and running measurements.
The unchanged native arithmetic receives persistent, prevalidated input rows.
Its clock excludes row acquisition, parsing, input storage and output transport.
Work-map counters and temporary kernel allocations remain included. The FLINT
comparison includes its pinned complete Python adapter and proper-factor check.
This intentionally optimistic comparison favors the research kernel; it is not
a matched complete-factorer benchmark.

All 1,040 primary calls and 104 separate profile calls completed. Every factor,
status, exit reason and work counter matches the saved expectations. There was
one run, five primary repetitions, no hidden warmups and no retiming. These are
reused development inputs, not a fresh confirmation cohort.

| Saved cohort | Inputs | Resident workload | FLINT workload | Resident / FLINT | Resident input wins |
|---|---:|---:|---:|---:|---:|
| Screened coarse | 80 | 219.673873 ms | 10.674916 ms | 20.5785 | 1 / 80 |
| Coalesced CF | 24 | 11.389085 ms | 0.239667 ms | 47.5205 | 2 / 24 |

Each workload figure is the median of five complete workload totals. It is not
a sum of input medians. The fixed gate required a ratio at most 0.5 and wins on
at least 75% of inputs in the relevant cohort. Both gates fail. Even an
interface-free version of this unchanged arithmetic has no measured headroom
for a competitive complete implementation on these inputs. This conclusion
does not rule out a different arithmetic kernel or another input class.

The separate instrumented profile attributes the coarse total mainly to giant
traversal (42.72%), order/table construction (40.81%) and lookup preparation
(16.18%); polynomial work is 0.126%. In the CF profile, polynomial work is
80.68%. Instrumentation overhead remains included, so these shares diagnose
where time goes; they are not overhead-free Amdahl bounds or a guarantee that
an optimization will save that fraction.

[Freeze](checks/factoring_resident_freeze.json),
[all results](checks/factoring_resident_results.json),
[append-only query journal](checks/factoring_resident_results.json.jsonl),
[independent saved-record audit](checks/factoring_resident_audit_results.json).
The audit reconstructs the historical row geometry, sequence, outcomes,
whole-workload medians, profile sums and cohort gates without rerunning timing.
CI separately rebuilds the driver and replays untimed correctness controls.

## 3. The complete-cover limit

The [complete-cover analysis](factoring-modular-product-cover-gate.md) also
constructs an exact affine-strip support product in soft-O(sqrt(U)) work for
U candidate indices. It uses orthogonal range queries and monic polynomial
trees, including arbitrary strip thickness. This is an informal construction
with bounded identity controls, not an implemented fast 2D engine.

For one context, the unmasked physical progression already has that same
square-root product bound. A factor found outside the geometric strip is still
a valid factor. Thus an exact sparse support contract alone does not improve
factoring.

More decisively, in the existing explicit-residue acquisition model, let W be
the complete context-acquisition charge and T the retained candidate count.
The earlier inequality is L <= 2T+C*N^(1/4)*W on a balanced band of length
L=Theta(sqrt(N)). Product calls of lengths R_j covering those candidates satisfy
sum R_j >= T. Therefore the declared complete structural budget

    F = W+sum_j sqrt(R_j)

is Omega(N^(1/4)). Replacing the sum by sqrt(sum R_j) still leaves this floor
while W remains the stipulated acquisition charge. This is a lower bound on
that chosen full-cover budget, not an actual-runtime lower bound, an early-exit
bound, or an impossibility theorem for factoring. The product theorem is an
upper bound; the argument does not turn it into a universal product lower bound.

## 4. Decision and remaining proof obligation

Do not build another complete factorer by attaching this primitive to the
current flat residue cover. Do not port the same arithmetic merely to remove
its interface. Those two proposed integrations have failed their respective
structural and measured gates.

The local primitive remains a checked arithmetic result with unresolved
priority. The factoring gap is now specific: acquire and process changing
residue contexts jointly, without enumerating the current W contexts or
expanding all their candidates. Reusing a tree only for changed offsets does
not meet that obligation.

A future proposal must supply a factor-blind complete representation, prove
its total size and acquisition cost, process it and localize a proper factor,
and beat the unmasked progression comparator. An asymptotic factoring claim
must also improve an appropriate established complete bound, not just the
old explicit-pattern implementation. A practical claim instead needs a fresh,
fixed-policy complete-cost comparison on a defined useful input class.

The next cheap gate is a complete cost derivation for such a jointly represented
family. A mechanism that still visits every residue, hides a support oracle,
or leaves whole-modulus localization uncharged is rejected before a solver
implementation. No currently verified construction meets that gate.
