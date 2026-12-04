# Joint width and modulo-three selection

Status: informal elementary proofs with exact finite controls. This is a
constructive selection result for the existing certificate and arithmetic
format. It is not a new factoring exponent, a complete integrated policy, a
runtime result, or a priority claim.

The current split method first minimizes real triangle width, then applies a
modulo-three unit-hyperbola filter. These objectives can be combined cheaply.
A global optimum of width times image size needs at most five additional
width tests after the existing reduced-basis search. A related finite policy
cannot increase retained levels, nonempty progressions, or giant counts at
any fixed shared baby length. Candidate acquisition still costs work.

## 1. The two possible unit images

Assume N is odd and coprime to three. The existing small-prime precheck handles
multiples of three before these certificates are used. The canonical M=2
lattice is

    x=1+2u, y=y0+2u+4v.

A primitive normal d=(a,b) and integer level l give the physical line

    A x+B y=4l+A+B y0,  A=2a-b, B=b.

The two unit factor pairs modulo three are (1,N) and (-1,-N). Consequently
the image of A x+B y consists of the residues

    {A+BN, -A-BN} modulo 3.

Its cardinality m(d) is one exactly when

    f(d)=2a+(N-1)b=0 modulo 3,

and is two otherwise. This linear functional is nonzero. The map from (a,b)
to (A,B) is invertible modulo three, so a primitive normal cannot make both
physical coefficients zero modulo three.

For a layer row (A,B,C0,K), the allowed indices are

    R(d)={A+BN-C0, -A-BN-C0} modulo 3.

Each r in R produces the nonempty progression

    (A,B,C0+4r, 1+floor((K-1-r)/3)), provided r<K.

Every progression has common physical step 12. The same shared geometric
polynomial evaluation applies to every selected direction. No generic sparse
multipoint backend is introduced. The existing prime-exclusion proof, signed
exponent handling, order checks and complete fallback remain necessary.

## 2. A constant-size global weighted-width search

Let T be any nondegenerate rational triangle in lattice coordinates. Let
W(d) be its real width in primitive integer direction d, and define

    J(d)=m(d)W(d),  J*=min_d J(d).

The minimum is over primitive nonzero integer directions, up to sign. This
is a real-width objective, not an integer-level-count objective.

Use the edge map G and the cleared integer lattice from
[the width proof](factoring-width-closure.md). If z=DGd, its triangle-width
norm is H(z)=max(|z1|,|z2|,|z1-z2|), and

    ||z|| <= sqrt(2)H(z),  H(z) <= sqrt(2)||z||.

Let z1,z2 be its Gauss-reduced basis, ordered by length, and let d1,d2 be the
unimodular integer preimages. Write mu=(z1 dot z2)/||z1||^2. Then

    |mu|<=1/2,  ||z2 perpendicular to z1||>=sqrt(3)||z1||/2.

Let d0 be an ordinary minimum-width direction, of width W*. A weighted
minimizer d* satisfies

    W(d*) <= J(d*) <= J(d0) <= 2W*.

After multiplying by D, the norm inequalities give

    ||DGd*|| <= 2sqrt(2) D W* <= 4||z1||.

For DGd*=i z1+j z2, its perpendicular component therefore implies
|j|<=8/sqrt(3)<5. Its parallel component gives |i+j mu|<=4. Hence

    |j|<=4,  |i|<=6.                                      (1)

This proves the finite search window. Among directions with m=2, d0 is at
least as good as every other such direction. It is enough to retain d0 and
inspect the singleton-image directions in (1). If m(d0)=1, d0 already attains
the global weighted optimum, although other candidates can still have a
better rounded integer count.

Primitive directions correspond exactly to gcd(i,j)=1 because the preimage
basis is unimodular. Test the congruence on these primitive pairs directly.
Do not first admit a nonprimitive multiple such as 3d0 and then divide it:
division by three can destroy the singleton congruence.

Up to sign and nonzero scalar modulo three, the reduced functional has only
four types. Exact enumeration of the fixed window gives:

| Reduced functional | Primitive singleton directions in (1) | Outside the existing [-3,3]^2 width window |
| --- | ---: | ---: |
| i | 9 | 4 |
| j | 9 | 4 |
| i+j | 8 | 5 |
| i-j | 8 | 5 |

Thus at most five new width tests are needed if the existing Gauss basis and
width-test results are reused. At most nine singleton support intervals and
masks must also be computed. Those extra exact rational operations are part
of acquisition. A standalone implementation that repeats Gauss reduction
cannot claim this incremental cost.

## 3. Exact retained-count selection and shared lists

For every candidate in the finite portfolio, compute its exact support
interval, integer bounds, allowed residues and nonempty progression lengths.
Let S0 be the incumbent panel's total retained count. Retain the incumbent on
ties and switch only when a singleton candidate has a strictly smaller total
S1. This is an explicit policy with no input-family labels or timing-based
threshold. It need not choose the weighted-width minimizer.

Every replacement has at most one nonempty progression. For every integer
baby length s>=1,

    ceil(S1/s) <= ceil(S0/s)
               <= sum over incumbent progressions ceil(Lr/s).       (2)

The empty case contributes zero. Therefore this policy cannot increase the
total retained count S, the number of nonempty groups P', or the giant count
G(s), for any fixed common s. If the incumbent already has one group, the
same argument applies. This is an arithmetic-list dominance statement before
exact-match removal. It does not compare which early factors are encountered.

The portfolio contains a global weighted-width minimizer. For any direction,
each residue class contributes at most W(d)/3+1 integers, so its retained
count obeys

    S(d) <= J(d)/3+m(d) <= J(d)/3+2.

The exact-count selector thus satisfies, panel by panel,

    S_selected <= min(S_incumbent, J*/3+2).                 (3)

This does not assert global minimization of the rounded count: a direction
outside the finite window could benefit from its projection offset.

There is an important baby-budget qualification. The present kernel chooses
s=ceil(sqrt(S)) separately for each input list. Pointwise dominance (2) does
not guarantee dominance after changing s. For example,

    old lengths=[5,5,3,4], S=17, s=5, s+G(s)=9;
    new lengths=[5,5,6],   S=16, s=4, s+G(s)=10.

The replacement [3,4] by [6] satisfies (2) for every fixed s. The loss comes
from choosing a different rounded baby length. An integrated policy must
retain the old s as an available choice, or minimize s+G(s). Comparing only
the old s and ceil(sqrt(S_selected)) already retains the old list-cost bound.
The current kernel has not been changed to do this.

## 4. Costs and limits of the constructive result

For P panels with O(L)-bit rational geometry, the extra candidate work is
O(P poly(L)): at most five new integral width comparisons per panel, at most
nine singleton support/mask calculations, and a constant number of exact
progression counts. The preimages and line coefficients remain O(L) bits.
Every candidate, rejected candidate and budget comparison must be charged.

At a retained common s, the complete negative search still includes panel
acquisition, exponent generation, order checks, a giant-root product of degree
G(s), one geometric evaluation at s babies, GCD recovery and independent
negative checking. With quasi-linear packed multiplication, its existing
bound has the form

    O(M_int((s+G)(L+log(s+G))) log(s+G)
      +(s+G+P) poly(L))

in addition to acquisition, where M_int is integer multiplication cost.
The list inequality alone is not a bit-operation inequality: coefficient
sizes and modular-power exponents can change, and acquisition is additional.
Python multiplication is not assumed quasi-linear. Fixed-base order failures
continue to require the complete fallback. Positive runs may exit in a
different order, so fewer planned giants need not mean faster factoring.

For a full-cost experiment, the necessary savings gate is that arithmetic
work removed exceeds candidate acquisition and any changed exponent work.
Neither (2) nor (3) proves that inequality. This note introduces no measured
implementation and makes no claim that the selector closes the current gap
to the rho reference.

## 5. Forced singleton alignment has no bounded width penalty

The option to retain the ordinary direction is essential even for a panel
from the original dyadic partition. Let

    N=(30t)^2+30t+1, t>=1, and take panel [4,7].

These N are odd, coprime to three and five, and lie strictly between the
consecutive squares (30t)^2 and (30t+1)^2. The panel is below sqrt(N).
The ordinary coordinate direction (a,b)=(1,0) has width 3/2.

At the intersection of the two physical tangent lines, x=56/11, the upper
secant and lower tangent differ vertically by

    N(7-4)^2/(4*7*(4+7)) = 9N/308.

The lattice-coordinate projection a u+b v changes by b times one fourth of
that vertical distance. Every direction with b!=0 therefore has width at
least 9N/1232, which exceeds 3/2 for all N in this family. Consequently the
ordinary minimum width is exactly 3/2, attained by (1,0) up to sign.

Since N=1 modulo three, a singleton image requires a=0 modulo three. A
primitive singleton cannot have b=0. Every primitive singleton direction
therefore has width inflation at least

    (9N/1232)/(3/2)=3N/616.                                (4)

This diverges with N. No fixed-factor guarantee for forced primitive
singleton alignment is possible, even on a standard dyadic panel. Multiplying
the coordinate direction by three is nonprimitive and simply rescales its
old levels; it does not evade (4). This geometric example is not a family
claimed to be difficult to factor.

## 6. Prior work and exact controls

[Stanica's 2026 preprint, Lemma 3.7 and Proposition 3.8](https://arxiv.org/html/2611.06580v1)
selects a nearby reduced-lattice vector to make local quadratic images
nondegenerate, with separate regular and skinny cases. Proposition 3.5 aligns
images by translation. That is close prior work for joint geometry and
modular selection. Our finite argument concerns a fixed mod-three linear
unit image and the specific triangle-width norm. No priority is claimed for
combining a reduced basis, modular restrictions and shared arithmetic. This
note does not independently verify the preprint's full complexity theorem.

The independent finite checker exhausts original-coordinate directions inside
an inverse-edge bound that contains every improving direction. It does not
use the reduced-coordinate window for that oracle. It additionally checks
literal unit-pair masks, represented factor-row coverage, exact list
inequalities and the actual dyadic obstruction family.

- [Control program](checks/factoring_joint_selection_controls.py).
- [Deterministic output](checks/factoring_joint_selection_results.json).

The saved run checks 640 weighted-width cases against 10,538 original
primitive directions, 384 factoring panels, 24,576 fixed-budget inequalities,
475 factor-row coverage cases and five obstruction-family sizes. It observes
93 strict retained-count improvements in that bounded panel set. This count
is a correctness/control observation, not a frozen performance comparison.
Normal Python and `python3 -O` produce identical output. No complete factoring
wrapper or timing policy was added for this selector.
