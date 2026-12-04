# Factoring through exact MZT planning

**Research question.** Can the structural reduction and pseudo-polynomial
algorithm for symmetric MultiZenoTravel (MZT) yield a new classical algorithm
that recovers a nontrivial factor of an integer N?

**Target.** A new useful pseudo-polynomial integer-factorization algorithm,
with every construction, search and recovery cost included. A quasi-polynomial
bound in the input bit length L would be a stronger result, not a requirement. Polynomial dependence on N alone is not a breakthrough: elementary
trial division is already pseudo-polynomial in this sense.

The dedicated branch is `research/factoring`. This note is its entry point.
The results below are informal proofs and reproducible exact checks. They are
not Lean formalizations, and literature novelty is not established.

## Latest results: direct-cover and reusable-planning gates

The [new bounded cycle](factoring-cover-cycle-results.md) proves exact
finite-grid optimization and a quarter-exponent floor for that grid, then
runs two separate development cohorts. An integer-only reach query is
7.0007 times faster than the matched rational implementation, but adaptive
cover construction alone still costs 2.3907 times the complete incumbent
on the fresh follow-up workload. It is not promoted to a complete solver.

A periodic-strip product has an explicit paid-pattern and localization bound;
it does not yet beat the stronger complete-search comparator. A pinned ECM
source audit shows no equal-block permutation saving and limited ordinary
root-generation headroom. Only a narrow base-two source-model candidate
remains for possible native validation. These are informal proofs, exact
controls and scoped development results, not a competitive new factorer or
an exponent breakthrough. Frozen earlier evidence remains unchanged.

## Previous results: orbit limits and exact form merging

The [three-direction result](factoring-orbit-form-results.md) pursues signed CRT
orbits, exact union of repeated physical forms, then coupled projections. The orbit identities
and carry-safe partial kernel are proved and independently checked, but the
proposed shared collision bound remains unproved. The available unbalanced
meet-in-the-middle saving is inactive in the usual long-index parameter regime.
No better complete factoring bound follows.

Exact form merging has a proved fixed-budget list guarantee, including the
modulo-three mask. On 24 fresh development inputs and 216 checked queries,
it makes the matched fine-cover method 1.856 times faster and wins 21 input
medians. It still costs 35.579 times more than unchanged coarse search and loses
all 24 comparisons against it. All 72 distinct results reproduce in untimed
replay. These are complete Python costs, not a new comparison against FLINT.

A coupled-projection product also fails its local cost gate: its U+V arithmetic
size does not improve the existing min(U,V) exact quadratic checks. The next
structural obligation is to acquire and jointly process a complete cover with
fewer physical forms and progression groups without first preparing thousands
of panels. Post-preparation union saves arithmetic but retains that acquisition
cost. The goal of a novel useful competitive factorer remains open.

## Previous cycle: exact native search and the remaining gap

The [screened native comparison](factoring-native-results.md) completes all
3,200 checked queries on 80 fresh random 31–64-bit semiprimes. On this matched
cohort, native search with the proved coordinate screen takes 196.050 ms per
complete workload, versus 571.687 ms for original Python and 7.872 ms for native
FLINT Pollard-Brent. That is a 2.916-fold internal speedup, with a remaining
24.904-fold gap to FLINT. Native FLINT wins all 80 input medians. None of the
ten predeclared size/balance strata meets the useful-class decision gate.

The coordinate screen is now integrated and measured. It reduces complete
native cost by 8.88% versus the same unscreened native path, while preserving
all non-geometry outcomes and counters. All 640 distinct results reproduce
in an independent untimed replay, including native geometry and mask checks.
The native geometry and arithmetic have extensive differential and sanitizer
controls. This promotes a preparation shortcut; it does not establish a new
factoring exponent, novelty or competitiveness.

A new [policy-specific budget proof](factoring-dyadic-budget-floor.md) shows
that the current full dyadic panels force Omega(sqrt(N)) retained levels and
an Omega(N^(1/4)) planned baby table. Changing primitive directions alone does
not remove that floor under the same interval and modulo-three assumptions.
Early GCD exits remain exceptions; this is not a lower bound for factoring.
Independent controls include 529 preparation pairs through 129 bits.

The next target must change the cover, exclusion strength or allowed-level
representation, with complete preparation costs charged. The earlier finer
partition already escaped this floor theoretically but lost in complete
Python measurements. The native implementation provides a verified comparator
for a future costed change. A competitive factorer remains an open goal.

## Previous cycle: complete discovery against a native baseline

The [new frozen comparison](factoring-discovery-results.md) completes all 1200
queries on 48 fresh random 31–48-bit semiprimes. The existing split solver takes
69.959 ms per complete workload, versus 0.680 ms for native FLINT Pollard-Brent.
Native wins every input median. A bounded geometric early probe finds 3 factors
early but costs 1.93% more overall; an ordinary Fermat probe finds 2 and costs
2.27% less. The geometric probe is not promoted.

A separate unchanged-output profile attributes the largest costs to geometry
and table preparation. Instrumentation overhead is stated explicitly. The
[joint-selection theorem](factoring-joint-selection.md) gives a constructive
constant-size direction portfolio and pointwise list safeguards, but not a
runtime gain. Forced singleton alignment can have unbounded width inflation,
and changing the rounded baby budget can defeat list-count gains. The broader
goal of a novel competitive factorer remains open.

A further [exact coordinate screen](factoring-coordinate-screen.md) proves
that all but at most two dyadic panels can bypass Gauss reduction. It targets
the largest attributed preparation cost without changing the selected width
direction. At that stage it was a proved shortcut awaiting integration and timing.
The newer comparison above supplies both.

## Previous cycle: support acquisition and arithmetic filtering

This cycle implements exact support queries, charges their complete acquisition,
and tests two arithmetic representations in separate frozen experiments. The
[latest complete comparison](factoring-sparse-results.md) has 500 checked
queries on sixteen fresh 25–39-bit inputs. All 100 distinct outcomes reproduce
in the independent evidence audit. The broader goal of a novel useful factorer
remains open.

- **Projected support is now exact and independently checked.** Distinct
  physical positions are counted by two point queries and an explicit dense
  middle interval. Rank and range queries support a separate cover checker.
  The [frozen structural grid](factoring-projection-results.md) covers 90 settings
  and 2646 panel contexts. Summed level ranges shrink 7.24% for affine support
  and 28.12% for quadratic support. These are structural counts, not speedups.
  The [acquisition bound](factoring-support-acquisition.md) charges complete
  explicit residue visits; the [occupied-level argument](factoring-occupied-levels.md)
  identifies oracles that already contain factor discovery. Both limits have
  stated models and do not constitute general factoring lower bounds.
- **A weak sieve loses its saving through fragmentation.** The first
  [500-query comparison](factoring-sieved-results.md) reduces levels but increases
  baby-plus-giant lists. Modulo 3 is essentially tied overall and its sole
  per-input win comes from an earlier order gcd. Modulo 15 is 1.318 times slower.
- **The exact local hyperbola image supplies a stronger cheap filter.** When
  3 does not divide N, the line Ax+By=C+4k permits only
  k in {A+BN-C,-A-BN-C} modulo 3. This retains at most two residues even when
  the discriminant test is vacuous. A [shared sparse construction](factoring-sparse-babies.md)
  gives B+G <= 2sqrt(2S/3)+2+5P/3 for its uniform punctured layout, where S is
  original levels and P original groups. Generic polynomial derivative
  checks certify the union's separation, including cross-family collisions.
  The result concerns list size; the sieve and sharing ingredients have close
  established precedents.
- **Keeping the existing evaluator is the useful implementation choice.** On
  the fresh complete workload, the stronger filter with residue splitting takes
  25.372 ms versus 27.936 ms for original global batching, a 1.101-fold ratio.
  Exit mechanisms match the original method. On the twelve composites the
  times are 12.085 ms versus 12.269 ms, only a 1.015-fold ratio; the elementary
  rho reference takes 0.793 ms. Sparse sharing improves its matched generic
  dense control by 1.276-fold but remains 7.055 times slower than the original
  geometric evaluator. Its smaller lists do not pay for the new arithmetic.

The surviving implementation direction is inexpensive arithmetic exclusion
inside the existing shared geometric evaluator. A next claim must survive on
longer complete covers, with fixed policies and all checking charged. The
measured gain is chiefly in prime-exclusion certification; it does not establish
competitive factor finding, literature novelty, or a new complexity exponent.
The methods, proofs, rejected alternatives and raw timing records are retained.

## Previous cycle: cheap screening and a curvature obstruction

The [fresh complete comparison](factoring-inexpensive-results.md) tests two
ways to reduce overhead. All 660 prospectively fixed queries complete and pass
checking, and an independent audit regenerates all 132 distinct outcomes.

- **Four points bound every genuinely quadratic range certificate.** The
  [curvature theorem](factoring-curve-curvature.md) gives
  R>=3|c|V³/(2 Xbar), independently of the reciprocal coefficient d. For a
  dense balanced-region cover using only c!=0 certificates, the specified
  batching estimate P+sqrt(sum K_i) is Omega(N^(1/4)), even with disconnected
  domains, different moduli and overlap. This is a limitation of that
  certificate class and cost model, not a lower bound for factoring. To reach
  exponent 1/5 through quadratic-only covers, independent preprocessing must
  leave at most N^(13/30+o(1)) required balanced candidates. This is necessary,
  not sufficient. Mixed linear/quadratic covers and different sharing remain open.
- **Cheaper generation helps, but still costs more than it saves.** Four
  direct candidates with exact Taylor and rational Bernstein screens make the
  curve hybrid 4.011 times faster than its predecessor. It is still 2.008 times
  slower than width52 on this fresh cohort. No LLL is needed, and the final
  certificate checker is unchanged. [Construction and proof](factoring-cheap-curve-research.md).
- **Progressive sharing helps some early exits.** Doubling chunks improve
  three of four unbalanced inputs relative to global dyadic batching, but
  cost 1.374 times more over the full workload. Global dyadic remains the
  fastest research method, and still loses to the elementary rho reference
  by 18.79 times on the fixed composites.

These results rule out increasing quadratic coefficients or disconnecting
their domains as ways around the count-based range obstruction. The next target
must independently exclude enough physical candidates, justify a useful mixed
cover, or share arithmetic outside the stated cost model. [Budgeted discovery](factoring-budgeted-cover-research.md)
records proposals for controlling exploration costs; they are not implemented
or measured. A new useful factorer and literature novelty remain unestablished.

## Previous cycle: global costs and exact-curve certificates

The [new complete comparison](factoring-global-results.md) separates the power
of a certificate from the cost of generating it. All 660 fixed timing queries
complete and pass checking. The protocol predates the measurements.

- **A stronger certificate format.** Exact ranges on xy=N can be checked without
  scanning the interval, and cubic roots recover every represented proper
  divisor. A proved family needs one curve level while every admissible
  full-triangle range certificate needs at least 2U levels. This family is
  easy by an integer cube root, so it proves certificate power, not difficult
  factoring performance. [Proof and scope](factoring-hyperbola-closure.md).
- **A complete global bound.** Shared batching over minimum-width panels gives
  a conditional N^(1/5) polylog(N) bit bound with fast arithmetic. A theoretical
  variant using the existing Harvey-Hittmeir large-order routine removes the
  condition. The measured fixed-base code retains width fallback. The exponent
  and batching ingredients are established prior art. The analogous uniform
  quadratic estimate yields only N^(2/9). [Global proof](factoring-global-batching.md).
- **A useful internal improvement, with clear negative controls.** Global
  batching on original dyadic intervals takes 0.026381 seconds versus 0.045485
  locally, a 1.724-fold all-workload gain. The finer width partition loses to
  its matched coordinate baseline by 1.923-fold. Curve closure reduces nodes
  by 33.47% but is 8.030 times slower. Even the fastest research policy is
  26.49 times slower than elementary rho on the measured composites.

This cycle motivated the cheap screens and progressive sharing tested above.
Global dyadic batching remains the research comparator; failed discovery
attempts and total cover costs remain part of every complete comparison.

## Previous cycle: arithmetic batching and quadratic curve certificates

This cycle produces a stronger local certificate and a faster complete research
implementation. It does not establish a new general factoring exponent,
practical superiority over established methods, or literature novelty.

- **One curve can replace an unbounded number of straight layers.** The
  [quadratic level certificate](factoring-quadratic-closure.md) uses exact LLL
  reduction to find a polynomial whose modular levels cover every possible
  factor in a panel. Independent range checks certify coverage; cubic root
  isolation recovers every represented factor. On a proved family of actual
  panels, one curve suffices while minimum straight lattice width grows as
  (3/32+o(1))sqrt(M). Positive constructed controls through 178-bit inputs
  recover their planted factors, including a panel with width above 6,144.
  These families also lie in an established Coppersmith small-root regime.
  This proves a separation from our straight-layer certificate, not an
  advantage over known small-root algorithms or a hard factoring benchmark.
- **Batched arithmetic improves the complete implementation.** The
  [checked baby-step/giant-step bridge](factoring-layer-bsgs.md) searches many
  geometric layers through modular collisions. It validates every required
  multiplicative-order condition and falls back to the existing complete
  width search when a condition fails. On a prospectively fixed cohort of
  sixteen inputs through 45 bits, the corrected sorted-lookup implementation
  takes 0.124441 seconds against 2.905477 for width52, a 23.35-fold gain in
  the median of five full-workload repetitions. On twelve composites it is
  still 33.75 times slower than the fixed elementary Pollard rho reference.
  All 340 timed queries pass checking. The [measurement report](factoring-batching-results.md)
  retains both the original run and the unchanged-cohort correction.
- **The complexity improvement is conditional and uses known ingredients.**
  If the order checks succeed throughout, batching gives an
  N^(1/4+o(1)) bit-cost template with fast multiplication. The complete
  fixed-base wrapper retains the previous N^(1/3) bound up to logarithmic
  factors because unresolved cases use that fallback. It gives no
  quasi-polynomial bound in log(N); stronger general bounds are already known.
- **Quadratic support can be counted without expanding every lifted lattice.**
  The [compact root classification](factoring-quadratic-layers.md) represents
  all roots of an arbitrary quadratic modulo 2^k by at most two disjoint
  arithmetic progressions, including singular cases. Exact clipping counts
  support on W+1 geometric layers in O((W+1)H) arithmetic operations, with
  bit costs stated separately. This avoids the sqrt(M) component expansion
  when width is small; direct line/hyperbola solving already handles those
  layers for factor recovery, so counting alone is not a faster factorer.

The next research target is a complete-search gain that survives both the
cost of covering all panels and comparison with established small-root and
batched arithmetic methods. The precise opportunity is favorable polynomial
coefficients or shared arithmetic across panels; neither has yet yielded a
new general bound. Local certificate expressiveness and a measured gain over
our own previous implementation are established separately.

## Previous cycle: direct selection, width and stronger arithmetic support

The preceding cycle implements two proposed directions and tests them against
stronger controls. The [full measurement report](factoring-selection-results.md)
separates implementation proofs, local speedups and the open general goal.

- **Direct witness selection is implemented and proved.** The
  [Euclidean selector](factoring-direct-selection.md) finds a fixed prefix outside
  at most two lines in O(L) arithmetic operations on O(L)-bit integers. Its
  own bit bound is O(L D(L)), with multiplication and division charged. It
  removes one logarithmic factor from the conservative peeling bound, giving
  O(N^(1/3) log² N) arithmetic work. It does not improve the numeric exponent.
  The selector preserves the old ordered certificates and complete search trees.
- **Exact width closure is substantially cheaper in the first fixed cohort.**
  The [52-layer comparator](factoring-width-closure.md) takes 0.189131 seconds
  against 2.138041 for the previous count-first rank baseline on twenty fresh
  inputs, an 11.30-fold local gain. Direct selection alone improves peeling by
  10.0%, while slightly slowing rank closure. Established flatness results imply
  that width52 includes every peel-two closure; its checker does not trust the
  width optimizer. These are known geometric ingredients, not a priority claim.
- **The larger confirmation retains the gain but rejects practical superiority.**
  On sixteen disjoint inputs through 43 bits, width takes 1.816475 seconds versus
  23.768098 for rank, about 13.08 times faster. On the twelve fixed composites,
  width takes 1.148404 seconds, trial division 0.092177 and elementary Pollard
  rho 0.001999. All 340 timed queries complete and pass checking. This is a
  stronger research baseline, with no demonstrated practical factoring gain.
- **Stronger modular support is exact, but ordinary state caching fails.** The
  [quadratic condition](factoring-quadratic-support.md) xy=N modulo M³ is exactly
  a union of sqrt(M) ordinary affine lattices. Across 40,120 queries, identical
  Euclidean-state caching saves only 15 of 122,376 expansions. An explicit
  family proves Omega(sqrt(M)) top-level work for that representation, including
  cold preprocessing. The family is easy to factor; this is not a factoring
  lower bound or a barrier against algebraic aggregation of different states.

This cycle motivated the compact roots, batching and nonlinear level tests
above. A useful general factoring improvement and literature novelty remain
unestablished.

## Earlier structural results and measured limits

The preceding explore–focus cycle produced two exact search mechanisms and a
limitation theorem. Their local guarantees are established by informal proofs
and exact controls; they do not establish a faster general factoring algorithm.

- **Geometric relation reporting.** The [angular hull index](factoring-ratio-tree.md)
  reports every bounded relation with preprocessing O(B log B) and query work
  O((A+Z) log²(B+1)) for A left rows, B right rows and Z outputs. These are
  arithmetic operation counts; witness materialization, canonical sorting and
  bit costs are charged separately in the theorem. The
  [fixed-budget lazy hybrid](factoring-ratio-hybrid.md) first uses a cheap ratio
  window, then builds the hull index only when accumulated candidate scans
  would exceed a predetermined budget. It preserves the output-sensitive bound.
- **Full-cost relation measurements.** In the [first frozen 56-query cohort](factoring-geometry-results.md),
  the simple window takes 1.175 seconds, against 20.452 seconds for an informed
  residue scan and 3.601 seconds for the hull tree. In the
  [fresh 16-query confirmation](factoring-hybrid-results.md), the hybrid takes
  1.019 seconds versus 0.986 seconds for the window: a 3.3% overhead for its
  stronger worst-case guarantee. No bucket activates a hull on that cohort;
  switching is checked separately against literal enumeration and on a growing
  geometric stress family. These comparisons concern bounded relation
  collection, checking, smoothness tests and factor recovery, not competitive
  general integer factorization. The two larger targets in each cohort remain
  unfactored by these relation pools.
- **Count-only convex closure.** If a polynomial of degree at most d vanishes on
  every lattice point in a bounded convex region, those points admit at most d
  line factors and d² exceptions. The
  [constructive peeling procedure](factoring-convex-closure-barrier.md) finds a
  sufficient cover using counts and rank selection, without enumerating all
  points or constructing the polynomial. Its independent checking path verifies
  exact line coverage. It includes all earlier rank closures and some more
  complicated panels, but does not improve the proved global factoring exponent.
- **Complete factoring comparison.** Degree-two peeling has a checked complete
  divisor-search implementation and a conservative O(N^(1/3) log³ N) arithmetic
  bound, including cover checking. On fifteen prospectively generated inputs,
  it visits 5,618 nodes versus 7,242 for matched rank-plus-four closure, a 22.4%
  reduction. However, the review-driven count-first comparator takes 0.8244
  seconds versus peeling's 0.8250 seconds in the five-repetition follow-up.
  There is no demonstrated aggregate runtime advantage. The apparent gain
  against moment-first rank closure disappears when cheap-test ordering is
  controlled. Both the original comparison and the amended follow-up are
  retained, with their [chronology disclosed](factoring-peeling-comparator-supplement.md).
- **Arithmetic certificate limitation.** The
  [joint arithmetic width theorem](factoring-signature-width-barrier.md) replaces
  an independence heuristic with a uniform bound using character sums and CRT
  completion. Its negative comparison applies to the specified dense,
  single-query moment engine. It is not a lower bound against all modular,
  sparse, adaptive or amortized algorithms.

The geometric ingredients and rich-line peeling have established antecedents.
Novelty of the precise implicit arithmetic combination remains unestablished.
The complete-search comparison isolates the next obligation: make additional
closures cheaper or prove that they eliminate substantially more search on a
growing arithmetic input family. A stronger local test alone is insufficient.

## Earlier relation and nonlinear-certificate probes

The [original bounded relation experiment](factoring-relations-results.md)
refuted a proposed scalar dominance rule and established an exact replacement.
Its dependency-basis proof establishes factor existence within a fixed collection
for odd inputs with a unit factor base. It does not guarantee enough useful
relations. The initial range join was slower than its informed residue comparator;
the geometric collectors above are subsequent, separately evaluated algorithms.

The [nonlinear modular certificate](factoring-signature-certificate.md) uses a
squared polynomial majorant of modular survivors. Degree two excludes 8 of 9
held-out empty queries surviving every single-prime and two-prime test, but
its generation and independent checking take about 150.7 times the direct
interval sieve in the separate local diagnostic. The
[combined CRT experiment](factoring-crt-results.md) likewise supplies checkable
joint exclusions, with the same pruning as a cheaper rolling calculation.
Neither is retained as a demonstrated acceleration candidate.

## Complete moment-search foundation

We now have a complete deterministic arithmetic factoring candidate:
[exact moment-based search](factoring-moment-search.md). It represents many
possible factor pairs by a modular lattice inside a rational triangle,
computes six exact moments without point enumeration, and recovers factors
when those moments certify a common line. Otherwise it refines either the
interval or the residue. Both choices have one shared depth bound, giving
O(N^(1/3) log² N) arithmetic operations for a factor search.

This is a candidate new algorithmic combination, not an established novelty
claim or a new asymptotic record. Its arithmetic primitives have prior art.
It does not invoke the C++ MZT DP. The connection to the planning work is the
use of exact moment structure and independently checked closure to replace
explicit state lists. The previous MZT composition result remains useful
background, described below.

The [transition-path theorem](factoring-transition-path.md) translates an
explicit layered state machine into a makespan/cost query. Every accepted
canonical MZT partition encodes exactly one accepted execution, up to plane
order. No plane roles or visit multiplicities are imposed outside the model.
A small multiplication program has been translated, and its factors recovered
from shuffled canonical groups.

| Result | Meaning | Evidence |
|---|---|---|
| Arbitrary layered transitions compose | Neighboring states match, each instruction position occurs once, and state updates are allowed | [Informal proof](factoring-transition-path.md), independent review, exact scalar and parity checks |
| Repeated inputs survive two AND gates | All four consistent inputs pass; the original wire-mixing problem is avoided within this architecture | Complete enumeration of 3,876 local-option populations |
| Bounded multiplication and reverse decoding | Instructions generate the transitions; factors are recovered from MZT groups without a supplied execution path | [50-target control and 1,376 broader arithmetic controls](factoring-register-multiplier.md) |
| Actual temporal witnesses are feasible | Generated canonical paths become valid physical plans | [Seven plan-builder/validator checks](factoring-physical-witnesses.md), 550 legs, 14 rejected mutations |
| Unrestricted external connectors are unsafe | Extra gate connections can erase isolated copy constraints | [Parity-interface proof and exhaustive examples](factoring-parity-interfaces.md) |
| Ordinary prefix tables grow exponentially | Low product bits leave every odd prefix possible; many prefixes require different next-block answers | [Fixed-target arithmetic derivation](factoring-prefix-interfaces.md) |
| Complete moment-based factor search | Exact arithmetic candidate with a policy-independent pseudo-polynomial bound | [Proof, implementation and controls](factoring-moment-search.md) |
| Established novelty or improved factoring complexity | Still open | Known arithmetic primitives and faster asymptotic methods remain the comparison |

The [earlier consistency note](factoring-consistency.md) retains the isolated
copy construction, restricted one-plane lower bound and first counterexamples.
The transition compiler resolves composition for explicitly represented layered
systems. It does not resolve compact composition of arbitrary arithmetic circuits.

## What the positive theorem costs

For r path positions and q possible states at each boundary, the construction
uses

- r planes and (r+1)^2 passengers;
- O(r q^2) cities;
- a numeric horizon T = O(r^15 q max(r,q)^4);
- numeric coefficients with O(log r + log q) bits.

The existing single-level DP bound gives conservatively
O(r^23 q^5 max(r,q)^4) steps, plus polynomial-bit arithmetic and traceback.
Construction of the state/transition tables is part of the cost. With q=2^w,
this is r^O(1) 2^O(w). A polynomial number of instructions and polylogarithmic
live-state width would be sufficient for a quasi-polynomial bound in L, **if
that representation and its transitions can also be built within that bound**.

Ordinary reachability already solves an explicitly listed layered system more
cheaply. Compiling a large automaton into MZT therefore adds no factoring speedup
by itself. The missing result must concern the arithmetic representation or a
stronger scheduling construction, not just the local gate translation.

## What the multiplication control establishes

For factors in {3,5,7}, the program accepts exactly the ordered products
9, 15, 21, 25, 35 and 49. It rejects 31, including the previously troublesome
locally valid but globally inconsistent arithmetic. This is bounded-factor
feasibility: 27 is rejected too, because 9 is outside the chosen factor bound.

The program reads factor bits, uses ANDs and full adders, checks every product
bit, and rejects trivial factors. The independent multiplication oracle checks
the result only after the transition system is constructed. Nine positive
witnesses passed the reverse decoder after their planes were shuffled.

These are supplied-witness checks. The factoring control obtains its witnesses
by enumerating executions of the arithmetic automaton; it does not report that
the C++ planning search found them. Its MZT horizon already has 136 bits.

For m-bit factors, this particular program reaches at least 2^m-2 states on
odd targets. The bound follows before most output checks occur: all nontrivial
odd choices of the second factor remain distinct, and reading the next bit of
the first factor doubles them. Thus this implementation is exponential in m.

## Proof targets and evaluation protocol

The [current research specification](factoring-proof-targets.md) fixes the
transfer theorem, full cost accounting, family and general complexity targets,
and held-out comparison criteria.

The price-certificate audit changes the next step:

- [Every price certificate is blocked in the current compiler](factoring-price-obstruction.md)
  when its initial-state set is nonempty. Four fractional plane walks attain
  the target cost even for an empty transition language. The proof is informal
  and independently reviewed, with exact rational-flow controls.
- [Compact finite-price verification](factoring-compact-price-verification.md)
  is now proved and prototyped: O(n^2 J) endpoint tests for J affine pieces per
  location, with integer bit costs charged. This is verification, not generation.
- [A different tight-fill encoding](factoring-tight-fill-prices.md) admits a
  positive packing control: certified cost 80 against budget 79. Its sparse
  generator avoids a horizon scan, but is exponential in the landing count.
  That original packing control alone supplies no factor-region transfer or
  demonstrated speedup; the later arithmetic transfer is described below.

The [direct arithmetic milestone](factoring-direct-research-results.md) now
supplies a compact bit-and-carry encoding, a shared scalar price verifier and a
budgeted rounded-clock generator. A modulo-eight region is certified, but its
direct modular baseline already rejects. The full circuit cohort yields no
negative exclusions, and no useful factoring speedup is established.

The next factoring milestone requires an arithmetic structure and an affordable
certificate excluding an arithmetic region surviving cheaper tests. Practical
comparisons must still include count-plus-line closure and optimized factoring
baselines. No new factoring speedup has been established by this audit.

## The current constructive direction

The [moment-search milestone](factoring-moment-search.md) follows the previous
plan for compact multiplication continuations: define the represented set,
implement exact operations, recover factors, and bound the entire search.
It does not merge all concrete continuation functions. It computes a fixed
number of exact aggregates over one region and refines only when they cannot
resolve factor recovery.

The remaining research questions are specific:

1. Establish whether this exact rank-based factor-search combination and its
   policy-independent refinement theorem are new relative to the closest
   Lenstra, Hiary and integer-hull methods.
2. Reduce counted closure overhead while preserving independent checking, or
   identify an explicit growing arithmetic family where its extra closures
   save enough search to beat count-first rank closure. The fifteen-input
   comparison found no aggregate runtime gain.
3. Find arithmetic structure that bounds the number of rank-two regions more
   sharply than the area argument. A better local test alone does not prove
   a better global exponent.
4. Determine whether the symbolic operations have a useful direct MZT
   realization. The existing explicit-state compiler does not provide one.

## Reproduction

From the repository root:

```sh
python3 doc/theory/checks/factoring_adaptive.py 4623071
python3 doc/theory/checks/factoring_search_check.py
python3 doc/theory/checks/factoring_geometry_controls.py
python3 doc/theory/checks/factoring_hybrid_controls.py
python3 doc/theory/checks/factoring_line_peeling_controls.py
python3 doc/theory/checks/factoring_peeling_search_controls.py
python3 doc/theory/checks/factoring_transition_path.py
python3 doc/theory/checks/factoring_parity_interfaces.py > doc/theory/checks/factoring_parity_interfaces_results.json
python3 doc/theory/checks/factoring_prefix_interfaces.py > doc/theory/checks/factoring_prefix_interfaces_results.json
python3 doc/theory/checks/factoring_register_multiplier.py
python3 doc/theory/checks/factoring_register_controls.py --output doc/theory/checks/factoring_register_controls_results.json
```

The scripts use only Python's standard library and exact integers. The physical
plan check additionally builds the existing C++ library; its commands and range
limits are in [the physical-witness note](factoring-physical-witnesses.md).
Recorded outputs accompany the scripts. Finite checks support the written
proofs; they do not replace them.
