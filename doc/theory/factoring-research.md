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

## Latest relation and nonlinear-certificate probes

The [bounded relation experiment](factoring-relations-results.md) refutes the
proposed scalar dominance rule and implements an exact replacement. All three
matched methods return the same 701 bounded candidates and 345 smooth relations
across 56 queries. A dependency-basis proof establishes factor existence within
a fixed collection for odd inputs with a unit factor base. It does not guarantee
enough useful relations. The range join takes 134.051 ms against 89.785 ms for
the informed residue comparator in the small local timing diagnostic.

The [nonlinear modular certificate](factoring-signature-certificate.md) connects
exact arithmetic moments with a squared polynomial majorant of modular survivors.
Degree two excludes 8 of 9 held-out empty queries surviving every single-prime
and two-prime test. Its generation and independent checking take about 150.7 times
the direct interval sieve in the separate local diagnostic. The independence
model also exposes a low-degree limitation. These are correct arithmetic results,
with no established novelty or useful factoring acceleration.

Both naive implementations are stopped as acceleration candidates. The next
proposal must make joint arithmetic information cheaper: a sound block exclusion
for relation search, or affordable low-degree correlation computations with a
proved advantage on a growing input family. Merely reducing candidate counts or
increasing polynomial degree does not satisfy that requirement.

The earlier [combined CRT experiment](factoring-crt-results.md) likewise provides
checkable joint exclusions, but its rounded multiple-choice DP has the same
pruning power as a direct rolling calculation with additional proof overhead.
The broader research target remains open.

## Current result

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

The next research questions are now specific:

1. Establish whether this exact rank-based factor-search combination and its
   policy-independent refinement theorem are new relative to the closest
   Lenstra, Hiary and integer-hull methods.
2. Reduce the cost per moment query and compare complete runtimes, including
   lookahead, memory and factor recovery, on fixed input families.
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
