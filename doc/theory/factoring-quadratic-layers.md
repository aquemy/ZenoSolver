# Quadratic support counted along integral layers

Status: exact counting primitive, informal proofs, and independent bounded
controls. Novelty is unestablished. This does not improve the factoring bound
of the existing width method, which already solves the exact factor equation
on each layer.

The stronger support from [the modular-parabola note](factoring-quadratic-support.md)
is

    S = {(u,v) in T intersect Z² : v=q(u) modulo M},
    q(u)=q₂u²+q₁u+q₀,  M=4^j, j>=1.

The direct affine decomposition uses sqrt(M) components. Here an alternative
counts S using W integral layers crossing T. Its arithmetic cost is
O((W+1)H), where H bounds the bit length of the inputs and chosen direction.
This can improve the *counting* primitive when W is smaller than sqrt(M).
It does not make W small or remove the cost of visiting W layers.

## 1. A quadratic has at most two root progressions

**Proposition.** For arbitrary integers A,B,C and k>=0, all integer solutions
of

    A t²+B t+C = 0 modulo 2^k

are a disjoint union of at most two progressions `t=r mod p`, where p is a
power of two dividing 2^k and 0<=r<p. The representation can be computed in
O(k+1) integer arithmetic operations after reducing the input coefficients,
including an ordinary extended-Euclidean inverse when required. No integer
factorization is needed. A progression can represent exponentially many
residue roots.

**Proof.** For k=0 every integer is a root. Otherwise remove the common power
2^g from A,B,C, with each valuation capped at k. If g=k every integer is a
root. In the other cases divide all coefficients by 2^g and replace k by
k-g. At least one resulting coefficient is odd. Reduction of the coefficients
modulo 2^k preserves the root set.

If B is odd, the derivative 2At+B is odd. Start with each root r in {0,1}
modulo two. A root modulo 2^i has exactly one root lift modulo 2^(i+1): choose
r or r+2^i according to the next bit of A r²+B r+C. If A is even, there is
one initial root. If A is odd, there are zero or two initial roots. Thus
there are at most two final classes modulo 2^k. This costs at most two chains
of k-1 bit lifts.

If A and B are both even, primitiveness makes C odd and there are no roots.
The remaining case has A odd and B even. Put h=B/2 and

    D = h²-A C modulo 2^k,  y=A t+h.

Since A is invertible modulo 2^k, the original equation is equivalent to
`y²=D mod 2^k`.

- If D=0, precisely the multiples of 2^ceil(k/2) are solutions y.
- If D is nonzero and its valuation is odd, there are no roots.
- Otherwise write D=2^(2s)d with d odd, and let ell=k-2s>0. Every root has
  y=2^s z with z odd and z²=d modulo 2^ell. For ell=1, every odd z works.
  For ell=2, every odd z works exactly when d=1 modulo four. These cases give
  the single progression `y=2^s mod 2^(s+1)`.
- For ell>=3, roots exist exactly when d=1 modulo eight. Construct an odd
  square root r starting with r=1 modulo eight. At step i>=3, adding
  2^(i-1) to r toggles bit i of r² and preserves its lower bits. This gives
  a root modulo 2^ell in ell-3 steps. Every odd root z is then congruent to
  r or -r modulo 2^(ell-1). Indeed, `(z-r)(z+r)` is divisible by 2^ell;
  one factor has valuation one, so the other has valuation at least ell-1.
  Conversely both classes consist entirely of roots. Therefore all y form
  the two disjoint progressions

      y = +2^s r or -2^s r modulo 2^(k-s-1).

Finally `t=A^-1(y-h)` maps each progression to one progression with the same
period. It preserves disjointness because A is odd. Restoring removed common
content merely views these classes modulo the original larger modulus; no
additional classes are needed. All loops and the inverse take O(k+1)
arithmetic steps on integers whose bit length is bounded by the input size.
This proves both completeness and the cost claim. ∎

The usual list of four odd square roots is unnecessary here: the roots
separated by half the modulus belong to the same progression. The code keeps
these progressions compressed even when the equation has singular roots.

For one progression, the number of roots in a signed integer interval [l,h]
is exactly

    floor((h-r)/p)-floor((l-1-r)/p).

Its first root is `l+(r-l) mod p` if this does not exceed h. Sum counts and
compare first roots across the at most two classes. Empty intervals and
negative endpoints need no special enumeration.

## 2. Arbitrary primitive layers require only Bezout coefficients

Take a primitive integral direction (a,b), so gcd(a,b)=1. Extended Euclid
finds alpha,beta with a*alpha+b*beta=1. Every integer point of the layer

    a u+b v=c

has a unique parameterization

    u=alpha*c+b*t,  v=beta*c-a*t,  t in Z.

Substituting into `v-q(u)=0 mod M` gives the quadratic coefficients

    A = -q₂ b²,
    B = -a-b*q₁-2*q₂*b*alpha*c,
    C = beta*c-q₂*alpha²*c²-q₁*alpha*c-q₀.

Neither a nor b is factored. They may be zero, negative, or have arbitrarily
large prime factors. Each original physical triangle inequality becomes a
linear inequality in t. Their intersection is an integer interval, or empty.
Apply Proposition 1 and the interval formulas to obtain the exact count and
one witness without enumerating roots or points on the layer.

The implementation in
[`factoring_quadratic_layers.py`](checks/factoring_quadratic_layers.py)
clips using the original physical inequalities. It checks each returned
physical witness against x modulo M, xy modulo M³, and those inequalities,
without using the quadratic formula in the witness check. Exact negative
counts rely on the root classification and clipping proof; this module does
not claim a separate independently certified negative-count format.

## 3. Full-panel counting and complete costs

Project the three rational vertices onto (a,b). Let l and h be the smallest
and largest projections, and let

    W=max(0, floor(h)-ceil(l)+1).

The layers at all consecutive integer levels cover every integer point
exactly once. Count each layer and add the results. The implementation can
choose the exact minimum-real-width direction from the
[existing width method](factoring-width-closure.md), or accept any primitive
integral direction. Minimizing real width need not minimize W because the
projection interval's offset also affects the number of integer levels.

Let H bound the binary description of the panel, M, and chosen direction.
The fixed number of coefficient operations, clipping inequalities, Bezout
coefficients, and bounded vertices produces O(H)-bit intermediate integers.
The inverse and root-lifting chain cost O(H) arithmetic per layer. Preprocessing
the direction and support interval costs O(H) arithmetic. Thus counting and
recovering one witness costs O((W+1)H) arithmetic operations, with O(H) working
bits when layers are streamed. This space bound excludes the caller's inputs
and the constant-size output; the implementation does not retain a list of
all layers or roots. Optional width reduction also costs O(H) arithmetic.

For bit costs, let D(H) bound multiplication and division of O(H)-bit integers.
The bound is O((W+1)H D(H)), not unit-cost arithmetic on unbounded integers.
Common-content removal, modular inversion, root construction, clipping, and
physical witness checking are included. Existing support construction is
charged as preprocessing. The optional width algorithm's operation counters
are not duplicated in the new `LayerWork` record; they are not free work.

The older lifted count costs O(min(sqrt(M),U)H), where U is the number of old
u-columns. The layer method replaces that parameter by W. This is an adaptive
counting alternative, not a uniform sub-sqrt(M) guarantee.

## 4. Why global modular layer filtering saves only a constant factor

In the present factoring support, q₂ is odd: it is minus the product of the
odd inverse of r and the odd suffix slope. This assumption is essential to
the following statement.

**Proposition.** For odd q₂, M=4^j with j>=1, and primitive (a,b), the modular
projection image

    I={a*u+b*q(u) modulo M : u in Z}

contains an entire residue class modulo a power of two at most eight. Its
size is at least M/6. Consequently, among any W consecutive integer levels,
at least floor(W/8) are feasible for the congruence on the *unbounded* layer.

**Proof.** Write the projection polynomial as A u²+B u+C, with A=b*q₂ and
B=a+b*q₁.

If b is even, a is odd, so A is even and B is odd. Each target value has one
root modulo two and a unique lift through every subsequent bit. The image is
all residues modulo M.

If b is odd and B is odd, A is odd too. Modulo two the polynomial is the
constant C. Each target of parity C has two simple roots and thus two unique
lifts. The image is exactly that parity class.

If b is odd and B is even, A is odd. Completing the square shows that the
image is an invertible affine image of the square residues modulo M. For
M>=8, every odd number equal to one modulo eight is a square modulo M by
the lifting argument in Proposition 1. Its affine image is a full residue
class modulo eight. For M=4 the same argument uses the class one modulo four.
The number of square residues modulo M=4^j is `(M+8)/6`: there is zero, and
for each even valuation 2s below 2j the odd square parts contribute one
residue when 2j-2s=2, and 2^(2j-2s-3) residues otherwise. Summing the geometric
series gives the formula. Invertible affine maps preserve cardinality.
The other two cases have images M and M/2, proving the claimed lower bound.
Every interval of W consecutive levels contains at least floor(W/8) members
of the guaranteed progression. ∎

This is **not** a lower bound on counting the clipped support. The roots on a
feasible infinite layer can all lie outside the triangle. Geometry-aware
aggregation of many clipped layers remains open. The proposition only rules
out a growing reduction based solely on unrestricted modular feasibility of
individual parallel layers.

There is also an explicit description of the remaining difficulty. In the
odd-b, even-B case of Section 2, the completed-square discriminant is

    D(c)=(a+b*q₁)²/4-q₂*q₀*b²+q₂*b*c.

The quadratic terms in c cancel because a*alpha+b*beta=1. Thus sharing work
across many layers asks for interval-constrained square roots of an affine
sequence of residues, rather than independent scalar roots. Compact scalar
root descriptions alone do not solve that aggregation problem.

## 5. Relation to factoring and controls

The width factoring method already covers the same W layers and intersects
each corresponding physical line with **xy=N over the integers**. That is a
single linear or quadratic equation per layer. Our modular method solves a
relaxation on every layer and still needs factor recovery. Therefore the
O(W poly(H)) counting result does not by itself improve the corresponding
factoring cost or exponent. Any practical benefit would require an explicit
matched comparison; none is claimed here.

Controls are in
[`factoring_quadratic_layers_controls.py`](checks/factoring_quadratic_layers_controls.py).
They exhaust all 37,449 coefficient triples modulo 2^k for 0<=k<=5, compare
3,900 signed polynomials and signed-interval queries against literal
enumeration, and exercise 20 constructed singular equations through 4,096-bit
moduli. The panel oracle directly enumerates physical rectangles and tests
the original product congruence and triangle inequalities. It does not use
support coefficients, root solving, line clipping, or floor sums. Tests cover
2,880 panel-direction queries, signed and coordinate directions, 576 optional
minimum-width queries, individual layer counts and physical witnesses. There
are also 800 modular-projection image controls and malformed-input rejection.
These finite checks support the implementation; the asymptotic statements
rest on the informal proofs above.

Reproduce from the repository root:

    python3 doc/theory/checks/factoring_quadratic_layers_controls.py
    python3 -O doc/theory/checks/factoring_quadratic_layers_controls.py

The outputs must agree exactly. Production validation and control assertions
use explicit exceptions, so optimized Python does not disable those checks.
