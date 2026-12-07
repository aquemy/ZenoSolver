# Direct arithmetic encoding into tight-fill MZT

Status: informal proof with an executable compiler and independently reviewed
construction. Not Lean-formalized. This gives a polynomial-size **description**
of a factor-region problem; it does not give a faster factorization algorithm,
a cheap price-certificate generator, or a novelty claim for positional encoding.

The earlier [transition compiler](factoring-transition-path.md) enumerated
complete arithmetic states and had a [universal price obstruction](factoring-price-obstruction.md).
The construction here represents each Boolean wire and each local gate instead.
It transfers a factor region into the [tight-fill family](factoring-tight-fill-prices.md),
where suitable price certificates exist whenever the encoded region is empty.
Finding those certificates remains a separate computational problem.

## Input and precise claim

Let N>=9 be odd, L=bit_length(N), and let

    2 <= a <= b <= floor(sqrt(N)),
    M = 2^m, 1 <= m <= L, 1 <= r < M, r odd.

The question is whether there are integers x,y such that

    xy=N, a<=x<=b, x = r (mod M).

The compiler uses only N,a,b,M,r. It does not receive factors, enumerate candidate
values of x, or construct the table of all complete arithmetic states.
Both x and y are represented as unsigned L-bit integers. This cannot remove a
factor pair: x>=2 and xy=N imply 1<=y<N<2^L.

**Direct-encoding theorem.** In polynomial time in L, this input can be mapped
to positive integer durations d_i, an odd landing count s, and a target T such
that the following are equivalent:

1. The specified factor region contains a pair (x,y).
2. A multiset of exactly s durations, with repetition allowed, sums to T.
3. The associated one-plane MZT instance transports t=(s+1)/2 passengers by
   H=2T at cost at most C=s(T+1)-T.

The number of cities, s, and the number of numerical digit positions are O(L^2).
Every numerical coefficient has O(L^2 log L) bits. A factor pair is recoverable
from any exact-fill witness. These are description and reduction bounds, not a
polynomial-time algorithm for deciding any of the three equivalent statements.

## 1. A circuit made of local arithmetic checks

The circuit contains two L-bit input vectors. Schoolbook multiplication forms
x_i AND y_j for all i,j, then adds each shifted row into a 2L-bit accumulator.
Each full-adder is the five-port relation

    input bits u,v,w; output bits z,c; u+v+w = z+2c.

Its truth table has eight rows. AND, OR, and NOT gates have at most four rows.
The final 2L product bits are fixed to the binary digits of N, including the
zero upper bits. Each row addition's final carry is fixed to zero; a true
partial product fits within 2L bits.

Two linear-size comparator circuits impose x<=b and NOT(x<=a-1). The lowest m
bits of x are fixed to r. Fixing y_0=1 is sound because N is odd. This uses
O(L^2) wires and gates and never introduces a global state variable.

The implementation performs only safe forward simplifications:

- It fixes bits shared by every integer in [a,b], and in the implied interval
  [ceil(N/b),floor(N/a)] for y. These are endpoint calculations, not a divisor
  search. An empty implied interval cannot contain a true factor pair.
- A gate whose inputs are all constant is evaluated immediately.
- Constant AND/OR identities remove redundant gates.
- A full-adder with two zero inputs returns the remaining input and carry zero;
  with two one inputs it returns the remaining input and carry one.

A conflict between forced values creates an explicit group with no choices.
Otherwise every remaining gate keeps its local truth table, filtered only by
already fixed wire values. There is no backward search through assignments.

The comparator invariant is that `equal` means the processed prefix equals the
constant prefix, and `smaller` means it is smaller. Updating from the most
significant bit downward gives the exact comparison. The ripple-add identities
then show that every satisfying circuit assignment has product xy=N, and every
factor pair in the region extends to a satisfying assignment.

## 2. Local consistency becomes an exact sum

Create one choice group for each Boolean wire. A free wire has choices 0 and 1;
a fixed wire has only its required value. Create a further choice group for each
gate, with one choice for each remaining truth-table row. An empty truth table
is an empty choice group. If the number of groups is even, append one dummy
group with exactly one choice, making the number of groups s odd.

Introduce two kinds of positional columns:

- A selector column for each group, with target digit 1. Every choice in that
  group contributes 1 to its selector column.
- A consistency column for every port occurrence of every gate, with target
  digit 1. The corresponding wire choice contributes its bit value, and the
  selected gate row contributes one minus its local bit value.

Gate occurrences remain separate even if the same wire is used more than once
by one gate. A variable choice contributes to all its occurrence columns.
The dummy choice contributes only to its selector.

Let D be the number of columns and choose B=s+1. A choice's raw value is the
base-B integer with the specified zero/one digits. Define

    R = sum_(j=0)^(D-1) B^j.

**No-carry lemma.** A multiset of exactly s choices sums to R if and only if it
selects one choice from every group and all wire/gate occurrences agree.

Proof: in each column, the sum of exactly s zero/one digits is at most s<B, so
no carry can occur. Equality to R therefore requires equality in every column.
Selector digit 1 forces exactly one choice from each group, including the dummy
if present. A consistency digit requires wire_bit+(1-local_bit)=1, which is
equivalent to equality of those two bits. Conversely, a satisfying circuit
assignment selects one wire value and one valid row per gate and makes every
column sum to one. Repeated cities are permitted in the input multiset; the
selector equations themselves rule them out in a valid exact fill. QED.

Each local truth-table choice has raw value between 0 and R. This assertion is
about its digits and does not assume that any solution exists.

## 3. Shift into the tight-fill family

Set

    Q = 2(R+1),
    d_i = Q + raw_i,
    T = sQ + R.

For exactly s choices, sum(d_i)=T is equivalent to sum(raw_i)=R. All durations
are positive, each d_i<=Q+R<=T, and

    T = sQ+R < (s+1)Q <= (s+1)min_i d_i.

The factor two in Q gives additional cardinality slack for coarse-clock
relaxations; Q>R alone would suffice for the equivalence theorem.

Define the MZT instance by

    planes p=1, passengers t=(s+1)/2, horizon H=2T,
    symmetric hub durations d_i,
    central duration d_c(i,j)=d_i+d_j, including i=j,
    landing cost c_i=T+1-d_i > 0,
    query cost C=s(T+1)-T.

The compiler stores the duration vector and an additive-central-duration
function. It does not materialize the dense central table or scan 0..H.

An exact fill gives a transport plan by alternating I-to-G and G-to-I trips
through its s chosen cities, transporting one new passenger on each outward
trip. There are (s+1)/2 outward trips. Total time is 2T and total cost is C.

Conversely, trim any feasible one-plane plan after its final passenger delivery,
so its plane walk starts at I and ends at G. Let k be its central landings and
S their duration sum. The additive central durations give flight time 2S, hence
S<=T. The strict duration inequality implies k<=s. Transporting t passengers
requires at least t departures from I and t arrivals at G. If f is the number
of central-to-central flights, counting landings gives

    k = departures_from_I + arrivals_at_G - 1 + f >= 2t-1 = s.

Thus k=s. Its cost s(T+1)-S is at most C only if S>=T. Consequently S=T and the
landing multiset is an exact fill. The no-carry lemma recovers a satisfying
circuit assignment and hence a factor pair. This proves the stated equivalence.

## 4. API and witness boundary

The implementation is [factoring_direct_encoding.py](checks/factoring_direct_encoding.py):

```python
encoding = compile_region(number, lower, upper, modulus=2, residue=1)
selection = construct_witness(encoding, x, y)  # supplied factors, tests only
assert decode_witness(encoding, selection) == (x, y)
```

`compile_region` rejects malformed integers, including Python booleans, and
invalid input bounds. The witness constructor is separate and is never called
by compilation or certificate generation. It evaluates a supplied factor pair
through the circuit and selects the associated city in every group.

`decode_witness` accepts an arbitrary list or tuple of s city indices, including
repetitions in its input. It checks the exact numerical sum, group coverage,
local agreement, and the recovered arithmetic relation. It expects an unmodified
`Encoding` produced by the compiler; it is not a serialization or generic MZT
certificate checker. `central_duration(i,j)` uses zero-based city indices.

The prototype exposes columns, sparse choice digits, circuit wires, and local
groups for independent validation and future certificate-generation experiments.
Any column permutation preserves the no-carry equivalence, provided the target
and all choice values use the same permutation.

## 5. Complexity and limits

There are O(L^2) Boolean wires, gates, groups, choices, and digit positions. Gate
arity and truth-table size are bounded constants. Thus B=O(L^2), and

    bit_length(R), bit_length(T), bit_length(d_i), bit_length(C)
        = O(L^2 log L).

The explicitly stored duration vector occupies O(L^4 log L) bits. Elementary
exact integer operations construct it in polynomial time. Materializing the
central table would still have polynomial description size but is unnecessary.
Numeric T can be as large as 2^{O(L^2 log L)}. Applying a solver polynomial in
numeric T therefore gives no polynomial-in-N bound from this construction;
indeed this upper bound is worse than a fixed power of N=Theta(2^L). A compact
bit description does not make the original horizon-dependent solver fast.

The tight-fill price theorem means that **some** valid price potential separates
an empty region. Its best value computes the exact packing problem. This does
not show a polynomial number of potential pieces, cheap generation of those
pieces, or improvement over direct arithmetic search. In particular, the same
local-table construction also encodes generic Boolean circuits: universally
polynomial-time construction of complete rejection certificates would solve
CircuitSAT in polynomial time. Restricting to multiplication may permit useful
special families, but that requires an additional theorem or measured evidence.

Positional no-carry encodings are classical. Karp's 1972 reduction of exact
cover to knapsack is a foundational example ([original paper, reprinted](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf)).
Factoring-to-multiple-choice-subset-sum reductions also predate this work.
Hittmeir develops a specific hyperbolic-sieve reformulation in Section 5 and
explicitly notes the classical existence of generic reductions in Remark 5.1
([paper](https://arxiv.org/html/2205.10074v2)). His proposed arithmetic formulation
uses an isolation assumption; no unconditional conclusion is inferred from that
assumption here. The claim here is the explicit, checked connection to this MZT family and its
price-certificate research interface, not invention of either reduction idea.

The next scientific gate is an empty, nontrivial factor region surviving the
declared cheap tests, with an affordably generated potential checked against
the original MZT instance. Failed probes, decoding, and verification must all
be charged in a comparison with direct arithmetic and packing methods.
