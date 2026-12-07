# Compact verification of MZT price certificates

Status: informal proof, independently reviewed, with an exact Python prototype
and independent finite controls. Not Lean-formalized. This establishes affordable
verification of a restricted representation, not affordable generation or a
factorization speedup.

## Statement

Let H be a nonnegative integer, X the locations, and E the complete MZT flight
set. The central table is supplied explicitly; all hub and central flights,
including central self-flights, are checked. Fix natural prices mu(e), a natural
q, natural landing costs, and integer route potentials rho(x).

At each location x, describe a finite-valued V_x on the integer times 0..H by
J_x nonempty, contiguous, sorted intervals [l,r] partitioning that range. On
one interval, V_x(tau)=a*tau+b, with integer a,b. Pieces may be discontinuous.
Let J=max_x J_x.

**Theorem (compact finite-price verification).** The hypotheses of Proposition
3.8 for these V and rho can be checked in

    O(sum_x J_x + sum_(a,b) in E (J_a+J_b) + |E|)

exact arithmetic tests. In particular this is O((|X|+|E|)J), or O(n^2 J) for the
complete MZT network with n central cities. The test count is independent of
the numeric H. Bit complexity still includes H, all breakpoints, coefficients,
prices, q, passenger/plane counts, and costs. If their bit lengths are at most B,
schoolbook arithmetic costs O(B^2) per test, plus reading/validating the input.

For q>=1, acceptance certifies the cost lower bound

    ceil((p*V_G(H)+t*rho(G))/q).

For q=0, a positive numerator certifies time infeasibility, as in Proposition
3.8(c); there is no cost lower bound obtained by division in that mode.

## Proof

First validate every interval partition, every integer field, the complete
network, nonnegative prices, V_I(0)<=0, and rho(I)<=0.

For waiting, a piece containing two or more integer times satisfies all internal
wait inequalities iff its slope is nonpositive. A singleton imposes no slope
restriction. At each join between pieces, separately check that the value at
the first time of the new piece does not exceed the preceding value. This takes
O(J_x) tests per location and covers every wait, including discontinuities.

Consider a flight a->b with duration delta and weight w=q*c(b)-mu(a,b).
If delta>H, its walk inequality has no instances. Otherwise intersect the source
partition with the destination partition shifted by -delta, restricted to
0..H-delta. A two-pointer merge constructs at most J_a+J_b-1 nonempty cells.
On each cell, the residual

    V_b(tau+delta)-V_a(tau)-w

is affine in tau. Its maximum over the integer interval occurs at an endpoint.
Checking both endpoints, or the unique time of a singleton, is therefore
necessary and sufficient. This covers zero-duration flights, H=0, and delta=H.
It is essential to include the shifted breakpoints; checking only the endpoints
of the whole departure range is unsound.

Finally check rho(b)<=rho(a)+mu(a,b) for every flight, including those longer
than H. These passenger-route conditions do not carry a time bound. The tests
are exactly the finite-valued walk and route hypotheses of Proposition 3.8, so
its conclusion gives the stated certified bound. The overlay and wait counts
give the complexity. All operations use integers of O(B) bits, including the
products of a slope with a time and q with a cost. QED.

The prototype also requires 1<=p<=t, matching the factoring work's domain.
The general price theorem itself has broader count hypotheses. Infinite-valued
pieces are outside this implementation and theorem; it cannot issue a certificate
merely by declaring the goal unreachable.

## Prototype and checks

- [factoring_price_certificate.py](checks/factoring_price_certificate.py)
  reconstructs the full network and checks the conditions with exact integers.
  Missing prices mean zero; unknown price edges and malformed partitions are
  rejected. Piece records are exact records, not subclasses with custom evaluation.
- [factoring_price_certificate_controls.py](checks/factoring_price_certificate_controls.py)
  uses a separate dense checker and a separate explicit edge construction.
- [Reproducible results](checks/factoring_price_certificate_results.json): 5,000
  random shifted-inequality comparisons, 250 valid dense certificates, 250
  mutated-certificate comparisons, and 23 malformed/adversarial rejections.
  Additional fixtures cover an interior spike, a singleton slope, q=0, and a
  flight longer than H whose route inequality still matters.
- H=10 and H=10^100 both require 10 flight endpoint tests for the same one-piece
  cost-bound fixture. This measures test count, not equal runtime: the latter
  has larger integers. All results reproduce with Python assertions disabled.

This is a research-only checker. It neither changes the production certificate
format nor extends the existing Lean checker. Finite tests support the prototype;
the argument above supplies the general mathematical claim.

## What remains open

A cheap checker is useful only if a suitable certificate can be found cheaply.
A dense time table converted into singleton pieces has J=H+1 and saves nothing.
Even a compact certificate may be expensive to discover. The current transition
compiler has a separate [price obstruction](factoring-price-obstruction.md), so
this checker must be used with a changed encoding for a useful factoring result.
The target is still an affordable certificate for an arithmetic region surviving
the declared cheaper tests, followed by total-work or measured savings.
