# Exact occupied levels and their acquisition cost

Status: informal proof, independently reviewed. These are elementary proof
gates for the proposed certificate model, not factoring complexity lower
bounds or a novelty claim.

## Bounded fibers limit occupied-level compression

Let U_i be finite sets of integer coordinates. On each U_i let

    h_i(u)=P_i(u)/x_i(u),

where P_i is a rational polynomial of degree at most D, D>=1 is fixed, and
x_i is a nonconstant affine polynomial which is nonzero on U_i. Assume each
h_i is a nonconstant rational function. A certificate lists a finite set E_i
of exact occupied integer values and covers coordinates u for which
h_i(u) belongs to E_i. Let S=sum_i |E_i|.

Each listed value k has at most D preimages. The equation h_i(u)=k is
P_i(u)-k x_i(u)=0, a polynomial equation of degree at most D. It is not the
zero polynomial, because that would make h_i the constant k. Thus the
polynomial root bound applies over the rationals and in particular on U_i.

Suppose the affine coordinate maps are injective into the physical candidate
space, and the covered images jointly contain T distinct required candidates.
Overlap between certificates does not increase the number of distinct
candidates covered. Therefore

    T <= D sum_i |E_i| = D S,
    S >= T/D.                                                   (1)

In a model charging one unit per certificate and the square root of the total
number of listed levels, (1) implies P+sqrt(S)>=sqrt(T/D). If T is of order
sqrt(N) and D is fixed, this gives an N^(1/4) lower bound for that declared
proxy. It is not a lower bound for factoring algorithms.

The integrality and coverage premises are essential. Generic candidate
coordinates need not make h_i integral. The theorem does not charge an
unoccupied integer between extrema and does not claim that a certificate
must cover every point of its real interval. To omit a required candidate
because h_i is not integral, an algorithm must establish that exclusion and
pay its cost. A support consisting only of the unknown true factor rows does
not satisfy a dense-candidate premise. Constant rational maps, including
constant maps on all but removable poles, are excluded explicitly.

## In the current encoding, integrality can already identify divisors

Use the existing residue coordinates with integer data and M>0:

    x=r+Mu > 0,
    v=(N/x-y0-M lambda u)/M^2,
    h=(a+bu+cu^2+d v)/M.

Clearing denominators gives the exact rational identity

    M^3 x h
      = x[M^2(a+bu+cu^2)-d(y0+M lambda u)] + dN.                 (2)

If u is an integer and h is an integer, the left side of (2) is a multiple
of the positive integer x, as is the bracketed term on the right. Hence

    integer h implies x divides dN.                             (3)

If x is odd and d is a nonzero signed power of two, gcd(x,d)=1 and (3)
implies x divides N. This includes the nonzero d=1,2,4,8 values in the cheap
curve policy. The condition d!=0 matters: for d=0 the divisibility statement
x divides dN is vacuous. For arbitrary d, (3) only gives x divides dN and
must not be strengthened to x divides N without a coprimality argument.

At an actual factor row represented by the residue lattice, v is integral.
The certificate's admissibility congruence a+bu+cu^2+dv=0 modulo M then
ensures integer h. Thus on represented admissible rows with odd x and
nonzero signed power-of-two d, exact integrality distinguishes divisors.
This converse requires representation and admissibility; x divides N alone
does not assert membership in a prescribed residue context.

For dN nonzero the rational map h cannot be constant. After multiplying by
M^3 x, the numerator in (2) has value dN at the rational zero x=0. A constant
map would instead have numerator equal to a constant multiple of x, which
vanishes there. Also the numerator has degree at most three in u. Every
reported integer level therefore permits at most three exact algebraic
preimages, followed by the usual proper-divisor check.

An algorithm that cheaply lists the exact occupied integer levels for these
maps would already contain divisor-discovery information. This observation
does not rule such an algorithm out. It rules out treating that list as a
free preprocessing oracle and then crediting only its short size to the
factoring method. Compare the full acquisition and recovery cost with direct
factor search.

## Scope for the next experiment

The [small-prime discriminant proposal](factoring-certificate-alternatives.md)
uses a computable necessary condition and deliberately retains false
positives. It does not request exact occupied integer levels. That is why it
has a concrete acquisition cost which can be compared with its arithmetic
savings. These arguments complement the distinct
[full-range curvature obstruction](factoring-curve-curvature.md); the latter
charges every integer in a certified enclosing level interval, whereas (1)
charges only the exact listed values on an already integral covered support.
