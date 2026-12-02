# Factoring through exact MZT planning

**Research question.** Can the structural reduction and pseudo-polynomial
algorithm for symmetric MultiZenoTravel (MZT) yield a new classical algorithm
that recovers a nontrivial factor of an integer N?

**Target.** A quasi-polynomial bound in the input bit length L, or a new useful
pseudo-polynomial bound with every construction, search and recovery cost
included. Polynomial dependence on N alone is not a breakthrough: elementary
trial division is already pseudo-polynomial in this sense.

The dedicated branch is `research/factoring`. This note is its entry point.
The results below are informal proofs and reproducible exact checks. They are
not Lean formalizations, and literature novelty is not established.

## Current result

We can now compose changing arithmetic states correctly in actual symmetric
MZT. We cannot yet do it with a sufficiently small state representation to
improve factoring.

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
| A new efficient factoring algorithm | Still open | No claimed running-time improvement |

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

## The next research milestone

The target is an **exact compact representation of multiplication continuations**.
For M=2^k and an odd low prefix a, the matching prefix is
b=N a^(-1) mod M. The next blocks A,B must satisfy

    B = s_a A + h_a (mod M),
    s_a = -N a^(-2) (mod M),
    h_a = (floor(N/M)-floor(ab/M)) a^(-1) (mod M).

There are exponentially many distinct concrete continuation relations. That
prevents one particular deterministic state-merging strategy; it does not
prevent representing a whole family symbolically.

1. **Specify the representation.** Start with this family of modular affine
   relations, factor intervals and already fixed high/low product bits. Record
   the exact meaning of one represented set and how its size is measured.
2. **Prove closure or expose failure.** Work out intersection, next-block update,
   elimination of temporary variables and witness recovery. Compare every
   operation with complete small-instance enumeration. A short formula alone
   is insufficient if emptiness or recovery remains expensive.
3. **Account for all growth.** Bound representation size, numeric magnitudes,
   update work and branching across the complete computation. Test adversarial
   targets as well as easy examples. A bound for one block is not a bound for
   the whole algorithm.
4. **Connect a successful representation to MZT.** Either show that it produces
   only quasi-polynomially many explicit states, or prove a stronger construction
   that works directly on the compressed relations. The current compiler
   requires explicit states and supplies no symbolic operations automatically.
5. **State a factoring theorem only after recovery and cost are proved.** Cover
   arbitrary factor sizes, handle even inputs, and recover factors rather than
   merely decide compositeness. Compare the resulting bound with primary
   literature before making a novelty claim.

A useful next positive result would be a closure theorem for such relations
with quasi-polynomial total size and recovery cost. A useful negative result
would identify a precise representation/operation pair that necessarily
expands. Neither outcome should be presented as a lower bound for all factoring
algorithms.

## Reproduction

From the repository root:

```sh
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
