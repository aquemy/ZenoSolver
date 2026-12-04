# Joint projections: an exact reduction and a local comparison gate

Status: informal proof and a bounded research decision. The transform,
product/GCD certificate, and comparison below are exact. They do not establish
a new factoring exponent, a runtime improvement, or an impossibility result
for methods that share work across blocks. No new solver or timing is reported.

The goal is still a useful factoring algorithm. This phase asks whether keeping
two projection values consistent supplies a cheaper arithmetic object than the
complete one-projection searches already available. It does not, when each
joint block is processed independently by the proposed product construction.

## 1. Invertible coordinates retain the same factor pair

Let N>1 and A,B,C,D be integers with delta=AD-BC nonzero. For physical
coordinates x,y define

    u=A*x+B*y,                 v=C*x+D*y,
    Lx=D*u-B*v,               Ly=A*v-C*u.                    (1)

Then Lx=delta*x and Ly=delta*y. Consequently the following conditions are
exactly equivalent to a proper factor pair represented in finite integer
sets I,J:

    u in I, v in J,
    Lx*Ly=delta^2*N,
    delta divides Lx and delta divides Ly,
    x=Lx/delta, y=Ly/delta are integers with 1<x<N and y>0.  (2)

Any additional physical panel or residue conditions must also be checked if
the claim concerns that narrower block. Negative delta and signed coefficients
cause no change: division in (2) is exact integer division, not rounding.
For nonzero delta neither projection form is identically zero.

Thus the equation

    (D*u-B*v)*(A*v-C*u)=delta^2*N                           (3)

retains common-pair consistency. It is a change of coordinates of xy=N, not
by itself a cheaper decision procedure. Ignoring the divisibility or physical
conditions in (2) can introduce spurious pairs.

## 2. A valid two-list product certificate

For the following modular argument assume gcd(delta,N)=1. A proper gcd of
(delta,N) already factors N. If gcd(delta,N)=N, the modular argument does not
apply, although the exact transform and the line search below remain valid.

Put K=|I| and L=|J|, and form over Z/NZ

    P(Z)=product_(u in I) (Z-D*u),
    T=product_(v in J) P(B*v).                             (4)

A represented proper divisor x of N has

    gcd(N,D*u-B*v)=gcd(N,delta*x)=x.                        (5)

Therefore gcd(N,T)=1 excludes every proper divisor pair represented by the
block. This is an unconditional divisibility certificate. It requires neither
primality of x nor a Fermat order assumption. A proper gcd of a product is a
valid factor even if the responsible pair fails the physical block conditions.
Such a positive result is a factor of N, not necessarily a block witness.

Products and monic multipoint evaluation provide the usual quasi-linear
polynomial-arithmetic implementation in K+L, with coefficient bit lengths,
GCDs, exponent-free point construction, and localization charged. Writing b
for a bound on the bit lengths of N, the coefficients, the listed projection
values, and the integers used in exact quadratic recovery, a conservative bound is

    (K+L)*poly(b) bit operations.                          (6)

If separation cannot be certified, the exact line fallback in Section 3
completes the procedure within this bound. This is standard
product/multipoint machinery, not a new ingredient. The
same arithmetic foundations are documented in the
[existing batching note](factoring-layer-bsgs.md). An expanded K-by-L product
is unnecessary, but removing that expansion does not settle the comparison
with a one-projection algorithm.

### Whole-modulus collisions must not be discarded without justification

The value gcd(N,T)=N is not a negative certificate. Factors may occur in
different query values or in different factors of a single P(B*v). Product
localization and GCDs of the individual differences can recover them.

A literal pair with N dividing D*u-B*v cannot represent a proper divisor x
under gcd(delta,N)=1, by (5). Discarding that one pair is safe. Discarding an
entire query v requires more: otherwise another u in the same query may still
represent a factor.

One sufficient condition is that the root residues D*u are pairwise distinct
modulo every prime dividing N. It can be certified by

    gcd(N, product_(u in I) P'(D*u))=1.                     (7)

For this pure divisibility certificate, equal root residues and equal query
residues may first be deduplicated. Every original pair has the same difference
modulo N as its retained representatives, so the existence of a proper GCD is
preserved. Unlike an exact physical-line recovery callback, this test does not
need distinct original labels. Apply (7) to the distinct root residues. A failed
separation check requires factor extraction or an unresolved/fallback path.

Under (7), suppose B*v equals one root D*u0 modulo N. Any represented proper
divisor x has a prime p dividing x. Equation (5) makes its root D*u equal B*v
modulo p. Separation forces D*u=D*u0 modulo N. But then N divides delta*x,
contradicting 1<x<N and gcd(delta,N)=1. The whole query can therefore be
removed. After these exact matches have been handled, any localized nonunit
difference is a proper factor. This supplies a safe complete handling of a
whole-modulus product GCD using the familiar separation and localization
procedure.

For example, let N=15 and use u=x+y, v=y, so delta=1. With I={3,8} and J={3},
the query v=3 matches the root u=3 modulo N, but the other pair (u,v)=(8,3)
represents x=5,y=3. Deleting this query merely because of its exact match
would lose that factor. The separation check detects gcd(8-3,15)=5.

Deduplication preserves all distinct differences, but does not justify
deleting an entire query merely because one difference is zero. The separation
argument above is what permits that additional deletion. An implementation
using a generic collision interface may conservatively return unresolved on
duplicates instead; that is an implementation choice, not a mathematical
obstruction to deduplication here.

## 3. The smaller projection already supplies an exact search

For each u in I, substituting y=N/x in the first projection gives

    A*x^2-u*x+B*N=0.                                       (8)

If A is nonzero, its discriminant is u^2-4*A*B*N. An exact square-root test
and divisibility by 2*A produce at most two integer roots. Check each root
by 1<x<N, x dividing N, y=N/x, v=C*x+D*y belonging to J, and all declared
physical conditions. If A=0, then B is nonzero. The equation is linear in
x when u is nonzero, and has no solution when u=0 because B*N is nonzero.
The cases B=0 and negative coefficients are included by exact root and
proper-factor validation.

The second projection gives the symmetric equation

    C*x^2-v*x+D*N=0.                                       (9)

Choose the smaller set. With explicitly listed sorted sets, or integer
intervals/arithmetic progressions that permit exact membership checks, this
finds or excludes all proper divisor pairs in the block using

    O(min(K,L)) exact line recoveries,
    min(K,L)*poly(b) bit operations,                       (10)

apart from the separately charged acquisition, representation, and membership
costs of I and J. For explicit unsorted lists, sorting or another justified
membership representation must be charged. Checking both projections is
necessary when certifying exact block feasibility. If only a globally valid
factor is needed, a recovered proper divisor may be returned immediately.

The product method's K+L list cost is therefore not a better asymptotic local
bound than this min(K,L) line search. Existing order-qualified Fermat batching
can improve the comparison further in applicable regimes, but is not needed
for this gate. This conclusion is about the specified independent-block
construction. It is not a universal lower bound for joint projections or for
factoring, and it does not determine implementation constants.

## 4. What would make a joint construction a new algorithmic direction

Reducing (3) modulo N gives

    (D*u-B*v)*(A*v-C*u)=0 (mod N).                          (11)

Under the unit-determinant assumption of Section 2, modulo each prime divisor
of N its solution set is the union of the two inverse-coordinate lines. Thus this particular modular norm equation loses
the nonzero right-hand side that encoded the real hyperbola's curvature. A
resultant or quotient-ring reformulation of (11) must explain what extra
information or cheaper shared operation it supplies. Merely renaming the
same two-list product does not do so.

For a complete cover by blocks (I_j,J_j), the unconditional comparison is

    acquisition + sum_j min(|I_j|,|J_j|)*poly(b),           (12)

with all cover verification and membership costs included. A surviving joint
proposal must amortize work across many blocks or acquire a substantially
smaller complete representation. It must give:

- A precise shared algebraic object and a complete coverage theorem.
- Construction, evaluation, factor recovery, and independent exclusion-check
  costs that avoid visiting the objects allegedly compressed.
- A total bound better than (12) and the relevant existing shared one-form
  kernel, including failed arithmetic prerequisites and fallback.

The earlier [form-union result](factoring-form-compression.md) illustrates why
this matters: merging after all preparations can reduce later fragmentation
while still paying for every input panel. The present two-projection identity
does not remove that acquisition cost or establish the missing shared kernel.

Decision: do not promote the independent joint-block product to a new solver
or benchmark on the strength of (3). Retain the exact reduction and the safe
certificate contract. Further work on this route needs a concrete cross-block
sharing theorem first. No timing or new performance claim accompanies this
note.

The [bounded independent controls](checks/factoring_joint_projection_controls_results.json)
cover signed and degenerate coefficients, both quadratic roots, transform
equivalence, product certificates, safe residue deduplication and explicit
invalid shortcuts. Finite checks support this informal proof; they are not
a replacement for it or an implemented complete joint solver.
