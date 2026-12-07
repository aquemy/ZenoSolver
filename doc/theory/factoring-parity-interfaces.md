# Restricted impossibility and a complete cyclic-port classification

Status: informal graph proofs plus exhaustive finite checks. These statements
concern support-incidence parity interfaces. They are not lower bounds on all
MZT encodings or on factorization.

## 1. Monotonicity at fixed group parities

An admissible partition is a bipartite incidence graph with a selected edge set
whose odd-degree vertices are exactly the even-cardinality plane groups. Thus
admissibility holds iff every connected component contains an even number of
these designated vertices.

If more incidence edges are added without changing the designated vertices,
admissibility is preserved: components can only merge, and sums of even
component parities remain even. Alternatively, the old parity witness remains
valid on the enlarged support graph. New edges cannot force an old witness to
select them.

Adding a city to a physical group usually changes its cardinality parity; this
claim therefore explicitly assumes parity preservation. Adding two landings,
or replacing padding while keeping cardinality, meets that condition. It does
not claim the numeric exact-load constraints automatically permit an edge.

## 2. Unrestricted odd-connector theorem

Let an inadmissible selected population have an even total number of
even-cardinality groups. Suppose every connected component with odd designated
parity contains an exposed city that an external group is permitted to use.
Choose one exposed city from each such component. Their number k is even.
Add an odd-cardinality group containing these k cities and one private city.
All formerly odd components now belong to one connected component, whose
designated parity is even; all other components remain even. The extended
population is admissible.

Therefore no interface whose protection consists only of disconnected odd
components is sound against unrestricted odd connector groups touching exposed
cities. Avoiding the connector must be an actual interface restriction enforced
by numerical loads, cardinalities, topology, or other proved invariants.

This does not refute architectures that prohibit the connector. In particular,
it does not establish impossibility of every parity-only protected-port design:
the allowed supports and the way local options are realized are part of an
encoding, and a restricted family need not admit arbitrary attachments.

## 3. All assignments pass the naive two-variable/two-gate cycle

Consider occurrence values x0,x1,y0,y1. There are four even endpoint groups,
each containing its corresponding port A_x0,A_x1,B_y0,B_y1. Give gate j an odd
group containing A_xj and B_yj, plus private output, XOR, and anchor cities.
Its selected local assignment satisfies z_j=x_j AND y_j and w_j=x_j XOR y_j.

Choose the singleton occurrence port in every endpoint parity row, and choose
the two input ports in every gate row. Endpoint rows have odd selected size,
as required for even groups. Gate rows have even selected size, as required for
odd groups. Every input-port occurrence is selected once at its endpoint and
once at its gate, so each city column has even total parity. All other columns
are selected zero times.

This witnesses admissibility for every one of the 16 occurrence assignments.
Only four satisfy x0=x1 and y0=y1. The other twelve are spurious. The failure
is therefore complete erasure of both copy constraints, not just the previously
observed all-zero versus all-one example.

The argument extends to any collection of even endpoint groups, each supplying
one occurrence to exactly one odd gate group with an even number of input ports.
Selecting all those input ports makes the local parity equations hold for every
locally valid assignment. Sharing same-valued wire labels does not repair this:
it merely coalesces columns that already have even parity.

These are support-level statements conditional on all the selected local
options being available. They do not assert one common numeric duration
encoding realizes all gate options without further constraints. A numerical
construction could deliberately forbid an inconsistent population; proving
that is precisely the missing composition theorem.

## 4. Tests and limits

`python3 doc/theory/checks/factoring_parity_interfaces.py` checks all 16 cyclic assignments against literal Definition
2.1 parity-matrix enumeration and an explicit witness. It also enumerates small
populations with one to four groups, group cardinalities one to three, and
three city names. Every invalid population with even global parity is repaired
by the described odd connector, checked by literal enumeration again. The
recorded counts are in [factoring_parity_interfaces_results.json](checks/factoring_parity_interfaces_results.json).

A positive construction for the four consistent assignments is not by itself
evidence of scalable composition. One may enumerate their full assignment
table using a constant number of selector choices. With q independent input
bits, this method can require 2^q choices. Any proposed positive must identify
its composition rule and explicitly bound the growth in the number of
variables and gates; testing only two variables cannot reveal that growth.
