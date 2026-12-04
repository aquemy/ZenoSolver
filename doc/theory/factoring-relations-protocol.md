# Productive relation search: fixed bounded protocol

This protocol is recorded before running this milestone's cohort. It is an internal
prospective protocol, not an externally registered study. The evaluation numbers
are disjoint from the development numbers; neither cohort establishes performance
on cryptographic-size integers. All queries and unsuccessful outcomes are retained.

## Question and stopping rule

Can exact arithmetic structure reduce the work of finding all bounded normalized
relations U-NV=R with Q dividing R and 0<|R|<=KQ, without discarding
productive relations? Test a completion-preserving rule before applying Pareto
pruning. If the proposed scalar dominance is unsound, preserve its counterexample
and use an exact residue and denominator range join as a matched arithmetic
alternative. No novelty or end-to-end factoring speedup is assumed.

## Fixed inputs

- Development N: 899=29*31, 1517=37*41, 3127=53*59, 10403=101*103.
- Evaluation N: 1333=31*43, 2501=41*61, 4891=67*73, 11663=107*109.
- Active prime base: (2,3,7,11,13,17); each signed exponent is in [-2,2].
- Q: 5 and 25. The prime 5 is reserved for the residual and cannot divide U or V.
- K: 16,64,256; every combination is retained (48 primary queries).
- Scaling controls: active primes (2,3,7,11,13,17,19,23), the same exponent bound,
  N=(899,3127,1333,4891), Q=(5,25), K=64 (8 additional queries).
- Split the ordered active base at its midpoint. No split tuning.
- Factor-base trial division of N is a prerequisite; these inputs have no such factor.

## Methods

1. Literal full Cartesian search over independently built signed-exponent halves.
2. Exact compatible-residue Cartesian join using the same halves.
3. Compatible-residue join grouped by the exact right denominator V, sorted by U,
   with integer lower and upper limits and binary searches. No ratio approximation.

All three methods must return the identical set of bounded relations. All relations
undergo the same exact smoothness and exponent-parity processing. An independent
literal full-exponent oracle is used on small controls. The main cohort comparison
uses the full Cartesian baseline and separate relation checking. Lattice/Babai and
production NFS collectors are NOT covered by this bounded milestone; an advantage
over methods 1/2 does not establish superiority to those algorithms.

## Measurements and controls

Retain preprocessing/half-state generation, modular inversions, sorting and binary
search comparisons, denominator groups visited, exact divisions, full residual
evaluations, bounded relations, smooth relations, dependency attempts, nontrivial
factors, and storage. Do not equate unlike operations. Optional local wall-clock
measurements use all three methods, rotating their order across three repetitions,
and include construction, relation generation, checking, smoothness, and recovery.
No selection based on the evaluation results.

Verify normalization, exact U-NV, divisibility by Q, residual bound, reconstruction
from exponents, smoothness, and congruences of squares before accepting factors.
Keep counterexamples to unsafe dominance and approximate ratio windows. Normal and
Python -O reproducibility must agree. Malformed-input checks must remain active
under optimization.

Success for this milestone means a sound bounded algorithm and honest comparison.
A useful new factoring algorithm remains open unless additional theory and broader
matched experiments establish it.
