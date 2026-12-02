# Instruction-derived multiplication and canonical-witness recovery

This is an end-to-end correctness control for the layered-transition MZT
compiler, not a new efficient factorization algorithm. The instruction program
is generated without knowing the factors. Its explicit reachable-state table
can be exponential in factor bit width. No dense horizon solver is run.

## Program semantics

For width m>=2, the program reads odd candidate factors a,b<2^m. Their low bits
are fixed to 1; the other bits are nondeterministic input instructions. It checks
that each factor has another nonzero bit, excluding 1.

The program reads b first, then streams the bits of a. For row i it computes
each partial product a_i AND b_j using a literal AND instruction. Full-adder
instructions add this row shifted by i into a 2m-bit accumulator. Each full adder
reads three bits and writes their sum bit and carry bit. Carry starts at zero
for each row, and a remaining carry beyond the accumulator is rejected.

After row i, no later row can change product bit i. The program compares that
bit to bit i of the target N and forgets its register. After the final row it
checks and forgets all remaining accumulator bits. Input registers are forgotten
after the final row. An accepting state has no registers. Negative N and N with
bits beyond the 2m-bit accumulator are rejected. Widths below 2 are explicitly
unsupported and raise ValueError.

Induction over rows proves that, before deleting completed low bits, the
accumulator is b times the read low prefix of a. Deleted bits are equal to the
target and cannot be changed by subsequent rows. Thus accepting paths produce
exactly the nontrivial odd factor pairs in the declared bounded domain. Every
such pair supplies valid input choices and an accepting execution.

## Transition construction and MZT translation

Each layer contains the distinct dictionaries of live registers reachable after
one instruction. Its transitions are obtained only by executing that instruction
on those dictionaries. No correct factor-pair list is used to construct or filter
transitions. Input-edge annotations record the chosen bit for later recovery.

The compiler receives these transition relations, the initial state, and the
final accepting states. It produces one path position per instruction, plus
the two endpoints. Layer-local state identifiers are valid because each path
edge already has its own position. The public layer dictionaries disambiguate
their meaning.

For each accepting automaton execution, the control constructs its corresponding
canonical MZT groups and checks the total landing count, each exact load, total
cost, and admissibility by independent binary Gaussian elimination. This is a
translated-witness check, not a claim that a planning solver discovered factors.

## Reverse recovery from canonical groups

The reverse decoder receives only the canonical groups and public reduction
metadata, with no preexisting automaton path. It:

1. Locates the unique known anchor in each group and checks the entire multiset
   against that anchor's local option.
2. Checks loads, cost, landing count and exactly one occurrence of each program
   position, then orders the groups by those positions.
3. Checks neighboring state identifiers agree and the start/end conditions hold.
4. Replays each instruction using its public source/target register dictionaries
   and verifies the input annotation.
5. Reassembles a and b from the recovered input choices.

All witness checks scramble the plane order and reverse the city ordering before
calling this decoder. Missing-plane and duplicated-plane negative controls are
also rejected. The final independent check multiplies the recovered factors;
ordinary multiplication is used only as a validation oracle.

## Recorded three-bit control

The factor domain is {3,5,7}. Across every target N=0,...,49, exactly these
ordered solutions are accepted:

| N | Recovered pairs |
|---:|---|
| 9 | (3,3) |
| 15 | (3,5), (5,3) |
| 21 | (3,7), (7,3) |
| 25 | (5,5) |
| 35 | (5,7), (7,5) |
| 49 | (7,7) |

In particular 31 is rejected. This is bounded-factor feasibility, not a primality
test: 27 is also rejected because 9 exceeds the factor bound, and even numbers
are outside the odd-factor model.

The program has 73 instructions and maximum reachable layer width 6. There are
9 accepting paths in total, and all 9 have been decoded from scrambled canonical
groups. For the representative nonempty odd targets, the MZT instance has
75 planes, 5,776 passengers and 11,477 landings. Its intentionally loose horizon is

    76046140149665181820138625200715692758455

which has 136 bits. A pseudo-polynomial horizon DP is therefore inappropriate
even for this tiny demonstration. The full width profile, operation counts,
input reads, state paths and selected anchor identities are
recorded in [factoring_register_multiplier_results.json](checks/factoring_register_multiplier_results.json).

## Scaling and factor-recovery scope

The instruction count is O(m^2). The state table is not small in m: reading b
already generates 2^(m-1) possible states before excluding 1. For odd targets,
the first nondeterministic higher a bit temporarily doubles the remaining
b states, giving at least 2^m-2 distinct states. The compiler is polynomial in
this explicit state-domain size, not polynomial in its logarithm.

To cover arbitrary odd N without assuming balanced factors, choosing
m=N.bit_length() is a valid loose domain bound, but it preserves exponential
enumeration. A complete factoring wrapper would handle even numbers separately
and recurse on recovered factors. Neither that wrapper nor this pilot changes
the complexity conclusion.

The all-instance soundness of the MZT translation relies on the transition-path
theorem. The pilot does not exhaust unrestricted MZT populations at these large
parameters; it checks all arithmetic execution paths and the explicit translated
positive witnesses. Rejected targets have no accepting automaton execution and
are rejected by MZT under that theorem.

## Independent arithmetic controls

[factoring_register_controls.py](checks/factoring_register_controls.py) checks all
targets in the full 2m-bit range for m=2,3,4,5, plus negative targets and overflow
aliases. All 1,376 cases agree with direct bounded-factor enumeration. The
width lower bound is checked separately on all 696 odd-target cases; observed
maximum widths are 2, 6, 14 and 30. These controls exercise the arithmetic
automaton; the 50-target pilot additionally checks MZT witnesses and the reverse
decoder. The written induction and transition theorem cover the general case.

## Reproduce

```sh
python3 doc/theory/checks/factoring_register_multiplier.py
python3 doc/theory/checks/factoring_register_controls.py \
  --output doc/theory/checks/factoring_register_controls_results.json
```

The first script imports the sibling transition compiler and regenerates its
recorded JSON. Detailed instruction tables and register dictionaries can be
obtained with `compile_target(N, bits, include_detail=True)`; they are omitted
from the checked-in result to keep it readable. These are correctness controls,
not factoring performance benchmarks.
