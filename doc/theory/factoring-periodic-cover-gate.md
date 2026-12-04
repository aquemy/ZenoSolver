# When adjacent tangent bands have a useful repeating support

Status: exact support and sharing identities, a proved gate for the new
continued-fraction cover, and bounded independent controls. No new complete
factorer, timing result, or mathematical priority claim is made.

The question is whether adjacent rational-tangent panels can share a small
periodic support and thereby save arithmetic acquisition. There is a useful
conditional sharing identity. For the complete projection bands of the new
CF policy, however, the support is already dense on every nonterminal panel
once J is large enough. Keeping the full triangle or stronger arithmetic
constraints is a different question.

## 1. An exact test before acquiring a support pattern

Let a,b be coprime integers with b>0, and let l,h be integers. Put
K=max(0,h-l+1). Consider the parallel band

    l <= a u+b v <= h,  with u,v integers.                    (1)

For a fixed u, an integer v exists exactly when a u modulo b is among the
residues represented by l,...,h. Therefore:

- K=0 gives empty support.
- K>=b gives every integer u.
- 0<K<b gives a period-b binary support with exactly K occupied residues.

For the last case its indicator is

    e(u)=floor((h-a u)/b)-floor((l-1-a u)/b).                 (2)

The closed-endpoint offset l-1 is essential. For K>=b, the same difference
counts admissible v and can exceed one; its positivity remains the support
test. The result follows because multiplication by a permutes residues modulo
b. It includes negative a and negative u. The excluded b=0 case is a direct
coordinate interval, not a periodic restriction.

This is a band projection. It does not say that each u has a point inside the
original triangle, on xy=N, or in another modular context. A triangle's
projection interval deliberately forgets its other two bounding inequalities.
Thus K>=b is a rejection gate for using this *band alone* as a sparse pattern,
not a lower bound on exact support algorithms.

A useful extension is immediate. If a prescribed residue v=v0 modulo m must
also hold, the permitted levels for fixed u form one class modulo mb. Hence
K>=mb guarantees some such v for every u, without a coprimality assumption on
b and m. In canonical M=2 coordinates with 3 not dividing N, each physical
x not divisible by 3 has one v residue modulo 3 satisfying xy=N modulo 3.
Consequently K>=3b prevents this band plus that congruence from eliminating
any additional unit-x abscissa. It still says nothing about triangle support.

## 2. The new CF policy reaches this dense case

Use the exact policy in
[the fine-cover note](factoring-fine-cover-acquisition.md):

    J=ceil(N^(1/5)),  L>=2J^2+1,  L<=floor(sqrt(N)),
    Q=ceil(L/J^2),  theta=(N+L^2)/(2L^2).

Let a/b be the last ordinary convergent with denominator at most Q. Write
A=2a-b, E=|A-bN/L^2|, and let Delta be the largest nonnegative integer with

    f(Delta)=E Delta+bN Delta^2/L^3 <=4J.                    (3)

A nonterminal panel uses the full interval [L,L+Delta]. A final panel clipped
to floor(sqrt(N)) need not satisfy the following conclusion.

**Proposition.** If J>=256, the actual real triangle width W in this normal
satisfies W>J/13. Its consecutive integer projection interval consequently has
K>=b. If J>=4096, it also has K>=3b.

Proof. The fine-cover progress bound gives Delta>=floor(L/J)>=2J. Also
b<=Q<=ceil(sqrt(J)). Since (J-1)^5<N and J>=256, sqrt(N)>4J. Thus
f(L)>=bN/L>=sqrt(N)>4J, proving Delta<L.

Put R=L+Delta, delta=A-bN/L^2, z=delta*Delta,

    t=L/(2L+Delta),  c=bN Delta^2/(L^2 R).

Subtracting the left-vertex physical projection from all three vertex
projections gives precisely

    0,  t z,  z+c.                                        (4)

Here 1/3<t<=1/2 and c>0. Their range is at least (|z|+c)/6. For z>=0 this
is immediate. For z=-u<0 and c<=u, the range is at least t u, which is at
least t(u+c)/2. For c>=u it equals c-(1-t)u, also at least t(u+c)/2.
Since R<2L, c>bN Delta^2/(2L^3). Lattice levels divide the physical
projection by four, so

    W >= f(Delta)/48.                                     (5)

Maximality gives f(Delta+1)>4J. Because f has nonnegative linear and
quadratic coefficients,

    f(Delta+1) <= ((Delta+1)/Delta)^2 f(Delta).

Using Delta>=2J yields

    W > (J/12)*(2J/(2J+1))^2 > J/13.                      (6)

The last inequality already holds for J>=13. For J>=256,
ceil(sqrt(J))<=sqrt(J)+1<=17J/256<J/13. For J>=4096,
3ceil(sqrt(J))<=195J/4096<J/13. Every closed real interval of length W
contains at least floor(W) integers, proving the stated K bounds.

The constants are deliberately conservative. The proposition does not limit
the new CF constructor's acquisition saving, which comes from generating an
endpoint directly. It limits a different proposal: taking each entire
projection band as a sparse repeating abscissa mask. Such a mask has no
sparsity to share on these nonterminal panels. Smaller bands, exact triangle
support, changing moduli and additional constraints remain outside the claim.

## 3. What can actually be shared when a sparse pattern exists

For fixed integers a,m,w with m>0 and 0<=w<=m, consider

    e_b(i)=floor((a i+b+w)/m)-floor((a i+b)/m).

Set g=gcd(a,m), p=m/g, A=a/g, and write b=g B+s with 0<=s<g. Then exactly

    e_b(i)=floor((A i+B+v_s)/p)-floor((A i+B)/p),
    v_s=floor((s+w)/g).                                   (7)

For p>1 choose t=A^(-1)B modulo p. Equation (7) is the phase shift i -> i+t
of the zero-intercept word with width v_s. The p=1 case is constant. Since
v_s has at most two values, all intercepts of a fixed slope and thickness
use at most two base patterns. For g=1 they use one. This gives a precise
sharing condition; it does not make changing slopes or widths identical.

Suppose one such paid base support S in [0,p) has R elements. After absorbing
a phase into the physical origin, a family of complete aligned h-period
blocks can all use the single polynomial

    G_h(Z)=product_{j in S, 0<=q<h} (Z+d(j+p q)).            (8)

It has degree hR. A block beginning at period q0 and physical origin z is
G_h(z+d p q0). Thus Q total complete periods, each grouped in h-period
blocks, cost soft-O(R+hR+Q/h+P) ring work for P supplied families, in addition
to acquiring their parameters. Arbitrary evaluation points and composite
rings are permitted by monic product/remainder trees; no modular division
is needed. Balancing h gives the familiar soft-O(R+sqrt(RQ)+P) expression
when the complete-block hypotheses hold.

Incomplete periods and per-family remainders are not free. A literal policy
adds up to O(P hR) work; a better range-product or multiscale construction
would need its own accounted implementation. Whole-modulus GCD localization
can scan one hR-factor block only when its physical factors lie strictly
between 1 and N. These are the same obligations as in the
[paid strip-product theorem](factoring-implicit-product-gate.md).

No new complete family meeting a better global cost bound is established
here. In particular, the unmasked product over a contiguous physical search
interval of length B already costs soft-O(sqrt(B)); a factor discovered
outside the proposed mask is still useful. Shared support must beat that
stronger comparator after cover, phase, pattern and recovery costs.

## 4. Existing complete constructions and the decision gate

Bare CRT support is already understood: if gcd(N,m)=1, every unit x modulo m
has the unique partner y=N/x. Projecting xy=N modulo m alone therefore keeps
all unit x. The small-prime wheel and paid periodic product are not a fresh
complete factoring mechanism. Costa and Harvey explicitly build that unit
pattern and account for polynomial construction, nonunit handling and
localization in Section 3 and Proposition 9 of
[*Faster deterministic integer factorization*](https://arxiv.org/pdf/1201.2116),
Math. Comp. 83(285), 2014, 339-345, DOI
[10.1090/S0025-5718-2013-02707-X](https://doi.org/10.1090/S0025-5718-2013-02707-X).

The stronger complete comparator is the fifth-exponent algorithm of Harvey
and Hittmeir, Theorem 1.1 of
[*A log-log speedup for exponent one-fifth deterministic integer factorisation*](https://arxiv.org/pdf/2105.11105).
These primary texts were opened in full. Neither citation is a claim about
the current record or about the novelty of every specialization above.

The next viable sharing proposal must identify a genuinely sparse support
that survives the gate in Section 1, prove that adjacent panels reuse its
shape with cheaply known phases, and pay for all boundary blocks and exact
factor recovery. Repeating the whole CF band or the bare CRT unit wheel does
not supply that missing mechanism.

## 5. Independent bounded controls

The retained [control script](checks/factoring_periodic_cover_controls.py)
and [result](checks/factoring_periodic_cover_results.json) check:

- 1,290 signed band cases against 32,700 literal existential coordinate tests,
  including 177 exact K=b boundaries.
- 4,356 phase identities over 56,034 signed coordinates, and 10,692 direct
  versus shared-polynomial block products in composite rings.
- 1,500 exact rational triangle-range lower bounds.
- 36 local CF panels through 130-bit inputs, using tail-rebuilt convergents
  and independent binary radius search; 18 also check K>=3b.
- One full cover of N=1,099,511,627,773: all 241 untruncated CF panels satisfy
  K>=b. Its coordinate prefix and one clipped final panel are separate.

Normal and optimized Python produce byte-identical results. The evidence
digest is `446920effc08b4b88472671e615af5344946a850c297d293ce9c787bdc4949f4`.
The large local panels use their full analytic radius, even when an actual
last panel would be clipped. The checks validate the identities and bounded
instances; the symbolic proof supplies the uniform claims. No test measures
time or establishes a practical factorization advantage.

```sh
python3 doc/theory/checks/factoring_periodic_cover_controls.py --output /tmp/periodic-cover.json
python3 -O doc/theory/checks/factoring_periodic_cover_controls.py --output /tmp/periodic-cover-optimized.json
cmp /tmp/periodic-cover.json /tmp/periodic-cover-optimized.json
cmp /tmp/periodic-cover.json doc/theory/checks/factoring_periodic_cover_results.json
```
