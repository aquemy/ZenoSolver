# Sparse shared babies without residue-group fragmentation

Status: implemented arithmetic primitive and informal proof, independently
reviewed at the algebraic-design level. No measured speedup, new factoring
exponent, or priority claim is made. The preceding
[fixed-modulus sieve](factoring-certificate-alternatives.md) can create many
short progressions. This construction keeps one giant sequence per original
line group and shares an explicitly chosen set of baby exponents.

## A generic union kernel

Let N>=3 and let alpha be invertible modulo N. Put beta=alpha^4. A row consists
of integers

    (A, B, C, K, t, c),

with (A,B) nonzero, K>=0, t>0, and 0<=c<=2. Its physical lines are

    A x+B y=C+4k,  0<=k<K.

Let E be an explicit finite set of distinct nonnegative integer exponents,
each smaller than the maximum row block length. If there are no rows, E must
be empty. For a nonempty row prepare giants indexed by

    q=0,...,floor((K-1+c)/t),
    z_q=alpha^(A+B N-C) beta^(c-qt).                         (1)

The baby belonging to e in E is b_e=beta^e. An admissible decoding of a
collision in this row requires

    e<t,  k=qt+e-c,  0<=k<K.                                (2)

This kernel covers only represented indices: those k for which

    (k+c) mod t belongs to E.                               (3)

A whole-search wrapper must prove that every required prime-divisor row
satisfies (3). Arbitrary omissions from E are not justified by this kernel.
Empty rows create no giants. An empty E excludes only an empty represented
set; its use as a whole-search proof needs a separate coverage justification.

If a prime divisor p lies on a represented physical line, Fermat's theorem
gives

    alpha^(A+B N-C) = beta^k (mod p).

Take q=floor((k+c)/t) and e=(k+c) mod t. Then e is in E and (1) equals b_e
modulo p. The inverse powers in (1) are valid because alpha is a unit. Signed
A,B,C cause no additional restriction. The statement concerns prime-divisor
rows; a nontrivial factor found by another collision is still a valid answer.

## Separation of a nonconsecutive baby set

Distinct exponents need not give distinct residues modulo N. First sort the
pairs (b_e,e). If two different exponents give the same residue modulo N,
return unresolved and use the complete fallback. Dropping one exponent would
lose its decoding label and is not justified.

When the residues are distinct modulo N, form

    F(X)=product_{e in E}(X-b_e).

For every e,

    F'(b_e)=product_{f in E, f!=e}(b_e-b_f).                  (4)

The empty product for a singleton E is one. Thus

    gcd(N, product_{e in E} F'(b_e))=1                       (5)

holds exactly when every difference between distinct babies is invertible
modulo N. In particular, (5) certifies that the entire baby set is injective
modulo every prime divisor of N. Pairwise separation within each individual
row family would not imply this global property.

Compute (4) by a monic product tree and generic multipoint evaluation of F'.
A proper GCD with N yields a factor. If the product GCD equals N, descend a
product tree of the derivative values to a nonunit leaf. A proper leaf GCD
already finishes. Otherwise inspect its individual baby differences. At
least one is nonunit, and every difference is nonzero modulo N by the initial
duplicate check. Its GCD is therefore a proper factor. The final scan uses
O(|E|) GCDs and is performed at most once before returning a factor.

Consequently a successfully completed separation test either returns a proper
factor or proves (5). An exact duplicate modulo N is the unresolved case.
A simpler implementation may test the derivative GCDs individually; this
also uses O(|E|) GCDs. It must handle a derivative value divisible by N using
the same individual-difference argument.

## Safe cross-family matches and negative verification

Assume separation has succeeded. For each giant, look up an exact match
modulo N against the entire baby set. There is at most one.

If an exact matching e satisfies (2), solve the physical line

    A x^2-(C+4k)x+B N=0

and validate every reported proper divisor. A wrapper may additionally test
its modular mask, but generic recovery need not assume that an extra baby
came from the same mask family. A proper divisor is accepted by direct
multiplication. If there is no proper divisor, remove that giant. If the
matching e violates (2), remove the giant directly.

This cross-family removal is sound. If a required prime-divisor row were
represented by the same giant, its admissible baby e' would collide modulo
that prime. Global separation forces e'=e. A failed admissibility check or
an exact line without a proper divisor contradicts such a row. This is why
the separation test must cover the union of babies, including babies supplied
only by other families.

After handling exact matches, form the polynomial H(X) whose roots are the
remaining giants and evaluate H at all babies. If an evaluation has proper
GCD with N, return it. If the GCD equals N, scan that baby's differences from
the remaining giants. Each is nonzero modulo N because exact matches were
removed. A nonunit difference therefore produces a proper factor. If all
GCDs are one, no represented prime-divisor row exists. These arguments also
handle prime powers and composite cofactors.

A negative checker must reconstruct the rows and E, verify the wrapper's
coverage condition, repeat global separation, and verify one union exclusion.
The separation certificate is computed arithmetic, not a trusted claim about
multiplicative order. The checker may share controlled polynomial primitives
with the generator while using independent coverage and recovery flow. This
is independently checkable arithmetic, not a formal verification claim.

## Bit cost and implementation obligations

Let B0=|E|, let G be the number of giant positions in (1), let P be the number
of nonempty rows, and put H0=B0+G+1. Let L bound the bit lengths of N, all
coefficients, all row parameters, and max(E). The construction requires:

- O(B0+P) modular powers with exponent bit lengths O(L), plus O(G) modular
  multiplications to generate each giant sequence;
- sorting O(B0+G) residue records, product trees, derivative evaluation, and
  a generic evaluation of the giant polynomial at the B0 baby residues;
- O(B0+G) ordinary GCD work, including a possible final localization scan,
  and O(G) bounded-degree exact line checks in the worst case.

For the geometric panels used here, L is polynomial in log N. With fast
packed multiplication and fast monic remainder trees, a conservative form of
the arithmetic bound is

    O(M_int(H0 (log N+log H0)) polylog(H0)
      + (B0+G+P) poly(L)).                                  (6)

All packed integers are charged by their full lengths. Python multiplication
is not assumed quasi-linear. The bound requires a genuinely fast monic
remainder implementation, for example reversed-polynomial Newton inversion.
The reversed monic divisor has constant coefficient one, so this requires
only ring additions and multiplications even over Z/NZ. Schoolbook division
at every tree node would not justify (6). The existing geometric evaluator
alone does not supply arbitrary-point evaluation at density cost.

Coverage generation, mask construction, layout selection, memory for the
product/remainder trees, independent verification, and a complete fallback
are additional charged work. Nonconsecutive separation may find a factor or
fail on different inputs from the old consecutive-order test. Keeping
beta=alpha^4 avoids the forced replacement by alpha^(4Q), but does not
promise fewer fallback events. A smaller B0+G is a list-size improvement,
not a bit-runtime or measured speedup theorem.

## Q=3 masks can share three nested layers

For a physical group A x+B y=C+4k, let R be its allowed discriminant residues
modulo 3, including zero squares. Its cardinality j is 1, 2, or 3. Normalize
by a shift c in {0,1,2}:

- if j=1 and R={r}, choose c=1-r modulo 3;
- if j=2 and f is the missing residue, choose c=-f modulo 3;
- if j=3, choose c=0.

The normalized sets R+c are respectively

    H1={1},  H2={1,2},  H3={0,1,2}.

Choose positive block lengths t1>=t2>=t3, each a multiple of 3. A row in
class j receives t=tj and its normalization shift c. Define the one baby set

    E = {0<=e<t1 : e=1 mod 3}
        union {0<=e<t2 : e=2 mod 3}
        union {0<=e<t3 : e=0 mod 3}.                         (7)

Every actual factor-row index is retained by its discriminant mask. Since
tj is divisible by 3, e=(k+c) mod tj has the same normalized residue and
lies in E. This proves (3). The shortest dense prefix, the next two-residue
part, and the final one-residue part overlap only through the explicit union;
no baby residue is counted twice.

The baby count is exactly

    B0=(t1+t2+t3)/3.                                        (8)

Each original group has one giant sequence. It is not split into one sequence
per allowed residue. For K_i>0 its exact giant count is

    ceil((K_i+c_i)/t_j).

The first giant may have negative decoded k and the last may contain padding.
Both are handled by (2). Write S_j for the sum of the original, unfiltered
K_i in class j, and S=S1+S2+S3. Then

    G <= sum_j S_j/t_j + P + sum_i c_i/t_class(i)
      <= sum_j S_j/t_j + 5P/3,                              (9)

because c_i<=2 and t_j>=3. The simpler bound with +2P is also valid. Shifts
can add at most one giant per original group compared with unshifted blocks;
this boundary work is not free. All-pass groups have j=3 and c=0.

## An exact gate in the continuous list relaxation

Ignore the explicit boundary terms in (9) for a moment and consider

    Phi(t1,t2,t3)=sum_{j=1}^3 (t_j/3+S_j/t_j),
    t1>=t2>=t3>0.                                          (10)

If a class is absent, allow a zero limit with 0/0 interpreted as zero in that
class. The common choice t1=t2=t3=sqrt(S), for S>0, has Phi=2sqrt(S).
Thus the continuous optimum never exceeds the dense list relaxation.

Without the ordering constraint, each length would be sqrt(3S_j). If adjacent
lengths violate their required order, pool them. A contiguous block I held
at a common length contributes

    |I|t/3 + (sum_{j in I} S_j)/t,

whose optimum is t=sqrt(3 sum_{j in I} S_j/|I|). Pool adjacent violations until
the block lengths are nonincreasing. Equivalently, for three classes evaluate
the four contiguous partitions 1|2|3, 12|3, 1|23, 123, retaining those whose
block optima respect the order. Convexity gives the constrained minimum.
Rounding every resulting length upward to a positive multiple of 3 preserves
the order, increases the baby term by at most 3 in total, and decreases every
S_j/t_j term. It does not remove the boundary charge in (9).

There is a particularly simple no-benefit gate. For S>0, the all-pooled dense
choice is optimal in (10) if and only if

    S1 <= S/3  and  S3 >= S/3.                              (11)

At the common length sqrt(S), the partial derivatives are 1/3-S_j/S.
Feasible increases of the first coordinate and of the first two coordinates
have nonnegative derivatives exactly under (11). These are the constrained
first-order conditions; convexity makes them sufficient as well as necessary.
If S3>=2S/3 then (11) follows automatically. This criterion uses unfiltered
class totals, not the number of retained indices.

For comparison, if all rows have two allowed residues, pooling classes 1 and
2 gives leading value 2sqrt(2S/3). If all rows have one allowed residue, the
leading value is 2sqrt(S/3). If all rows are unrestricted, all three classes
pool and the value is 2sqrt(S). These are statements about (10), not full
arithmetic timings.

Condition (11) is therefore a useful rejection gate before implementing or
benchmarking a supposed sparse advantage on a particular layout. When it
holds, the idealized construction has no strict list benefit to offset its
generic-evaluation and separation costs. The original dense kernel remains
available. Even when (11) fails, a proposed comparison must pay normalization,
all exact giant counts, tree construction, verification, and changed fallback
behavior. The successful proof obligation is a full-cost advantage, not just
a lower value of (10).

## Unit hyperbola masks remove the all-pass class

The preceding discriminant mask deliberately accepts too much when a
coefficient vanishes modulo a sieve prime. Actual factor coordinates are
units modulo every prime ell not dividing N. This supplies a stronger exact
local image without knowing any factor of N.

Let ell be an odd prime with ell not dividing N. A residue C can equal
A x+B y for a unit pair xy=N modulo ell precisely under these conditions:

- if A=B=0 modulo ell, then C=0;
- if exactly one of A,B is zero modulo ell, then C!=0;
- if A B!=0 modulo ell, then C^2-4ABN is a square, including zero.

The first two statements follow directly from x,y being units. In the third
case the equation is A x^2-C x+BN=0. A square discriminant is equivalent to a
root over the odd prime field. Its roots have nonzero product BN/A, so each
root x is a unit and y=N/x supplies the required pair. Thus the condition is
sufficient as well as necessary. When N has a small prime divisor, the common
precheck returns it; N equal to that prime is handled as a small prime input.
The unit-image argument must not be applied under a false coprimality premise.

For ell=3 the actual unit pairs are (1,N) and (-1,-N). Since 4=1 modulo 3,
the exact mask of layer indices is therefore

    R={(A+BN-C) mod 3, (-A-BN-C) mod 3}.                     (12)

It always has cardinality one or two. There is no unrestricted three-residue
class. In the canonical M=2 primitive width rows, A=2a-lambda*b and B=b;
A and B cannot both vanish modulo 3 because a,b are coprime. Formula (12)
also handles arbitrary nonprimitive rows, including A=B=0 modulo 3.

Normalize these one- or two-element masks using the same shifts above. For a
uniform positive block length t divisible by 3, choose

    E={0<=e<t : e mod 3 belongs to {1,2}}.                   (13)

The one-element normalized mask is a subset of this common two-residue set.
Every factor-row index is represented, and every original group still gives
one giant sequence. Equations (8)-(9) now simplify to

    B0=2t/3,
    G=sum_i ceil((K_i+c_i)/t)
      <= S/t + P + 2P/t.                                   (14)

Choose the least positive multiple of 3 satisfying 2t^2>=3S, for S>0. This
rounds sqrt(3S/2) upward by less than 3, so

    B0+G <= 2sqrt(2S/3) + 2 + P + 2P/t
           <= 2sqrt(2S/3) + 2 + 5P/3.                      (15)

The leading dense relaxation is 2sqrt(S). If P=o(sqrt(S)), (15) has limiting
list ratio at most sqrt(2/3). This gives a constructive, input-independent
list reduction for the stated local unit sieve, including the coefficient
patterns that made the earlier discriminant mask vacuous. It does not rely
on an average distribution of the width coefficients. Individual early-exit
paths, exact finite counts, preprocessing, generic evaluation, separation,
verification, and fallback still decide whether it is faster in practice.

The negative checker can construct (12) by literal enumeration of unit pairs,
independently of the generator's formula, then check normalization and (13).
The weak discriminant and exact unit-image policies must be distinguished in
any comparison. In particular, the earlier all-pass gate (11) applies to the
weak mask. Formula (12) changes that premise rather than contradicting the
gate. This is an established modular-hyperbola sieve ingredient; the new
question for this repository is whether its unfragmented shared-baby
integration pays its full arithmetic cost.

## Scope and closest established ingredients

[Hittmeir, Sections 2-3](https://arxiv.org/pdf/2205.10074) studies modular
hyperbola images of linear combinations of co-divisors and their use in
factoring sieves. The unit-image restriction above belongs to this established
arithmetic framework.

[Harvey (2020)](https://arxiv.org/pdf/2010.05450) already shares one BSGS search
across the full factoring search space. He also explains the computational
advantage of geometric evaluation. Abandoning the geometric grid to use
sparse babies can give some of that advantage back.

[Stănică (2026), Section 3](https://arxiv.org/html/2611.06580v1) translates
candidate-dependent local images into a shared sparse exponent set. Lemma 3.9
supplies monic arbitrary-point evaluation over Z/NZ, and Lemma 3.10 combines
it with collision factoring after exact matches are treated separately.
The preprint's global complexity theorem is not independently verified here.
These are close precedents for the mechanism, so shared sparse babies,
translation of masks, and polynomial collision products are not presented as
new factoring ideas.

The derivative identity (4) is the elementary product derivative identity;
its use here makes the required global separation condition explicit. The
remaining concrete question is whether a layout passing (11)'s rejection
gate has enough savings to pay for this stronger arithmetic primitive. No
answer from timing is assumed in this note.

## Implementation and bounded controls

The [generic kernel](checks/factoring_sparse_babies.py) implements fast monic
remainders by Newton inversion and reuses one subproduct tree for separation
and collision evaluation. Its checker shares these controlled arithmetic
primitives but reconstructs collisions and physical roots independently.
The [layout selector](checks/factoring_sparse_layout.py) enumerates a constant
set of rounded poolings and chooses by exact baby-plus-giant count, including
the original dense layout. It claims no global optimality or runtime guarantee.
A uniform-threshold candidate also gets an unshifted dense comparison, so a
ceiling-rounding improvement is not credited to sparse filtering.

The implemented nested layout retains a minimal dense prefix even when no
row needs it. Consequently its finite constants need not equal the pure
punctured construction in (13)-(15); that extra baby and its checking are
charged. The leading bound and mask coverage remain applicable.

The saved [kernel controls](checks/factoring_sparse_babies_results.json) cover
2500 literal polynomial remainders, 2500 multipoint evaluations at 23491
literal points, 3215 kernel cases including 1200 planted prime-factor rows,
360 separation identities, 1260 mixed-mask covers, 264 dense layouts and
nine explicit collision mechanisms. They also reject 46 malformed inputs
and exercise adversarial integer hashes. Sorting and binary lookup avoid
assuming constant-time integer hashing in the arithmetic bound.

The [layout controls](checks/factoring_sparse_layout_results.json) check 1333
layouts and 142829 literal level indices; 1512 coprime hyperbola masks all
have at most two residues. Normal and optimized Python give identical records.

Two structural replays reuse the earlier sieve cohort after its results were
known. They are explicitly exploratory, not fresh performance confirmation.
The weak-mask replay selects no nonuniform sparse layout and gives 6046
planned entries versus the original dense6061; the small difference is dense
rounding. The exact-hyperbola replay selects nested sparse layouts for all16
inputs, with 2408 babies and2581 giants,4989 entries in total. Both charge
mask construction and every candidate-layout row visit. Neither contains
wall-clock measurements or establishes a runtime benefit.

## The surviving geometric split and its finite size guarantee

The exact unit mask also strengthens the earlier residue-splitting method,
which retains the existing geometric evaluator. This uses the known
modular-hyperbola sieve, not a new arithmetic restriction. Suppose N is
coprime to 3, and discard empty original groups. Let P be the number of
remaining groups and S the sum of their unfiltered lengths K_i. Every exact
unit mask has at most two residues modulo 3. Split those residues into
progressions of step12 as in the fixed-modulus construction. Write P' for
the number of nonempty subgroups and S' for the sum of their lengths.

For one group write K=3a+b, with b in {0,1,2}. Complete blocks retain at most
2a indices, and the last block retains at most b. Therefore

    retained(K) <= 2a+b = 2K/3+b/3 <= 2(K+1)/3.

Summing and counting the possible residue subgroups gives

    S' <= 2(S+P)/3,       P' <= 2P.                         (16)

For S'>0 choose s'=ceil(sqrt(S')). The existing geometric kernel has at most
G'=sum ceil(K'_i/s') giant positions before early exits and exact-match
removal. Hence

    s'+G' <= 2sqrt(S')+P'+1
           <= 2sqrt(2(S+P)/3)+2P+1.                        (17)

If S'=0, there is no collision list. For comparison, every positive dense
baby length s has

    s+sum_i ceil(K_i/s) >= 2sqrt(S).                        (18)

Thus (17)<2sqrt(S) is a sufficient finite list-size crossover. In a declared
proxy charging additional acquisition by A units, the stronger sufficient
condition is

    A+2sqrt(2(S+P)/3)+2P+1 < 2sqrt(S).                      (19)

The units and weights of A must be specified. Equation (19) is not a
wall-clock inequality and does not make upper-bound constants for different
operations interchangeable.

If S tends to infinity, P=o(sqrt(S)), and acquisition is also o(sqrt(S)) in
the declared proxy, (16)-(18) give leading ratio at most sqrt(2/3). This
long-row condition is directly checkable from the generated certificates.
The original dyadic partition has O(log N) groups, so it can satisfy the
condition when its layer total grows sufficiently faster than log^2 N.
It is not automatic merely from the dyadic partition definition. Nor may
one assume it for the fifth-root partition, whose number of panels is of
the same exponent scale as the arithmetic lists.

This construction still changes the common base to alpha^12. A fixed-base
order failure, all subgroup preparation, modular powers, geometric polynomial
work, independent checking, and complete fallback remain charged. The
conditional dyadic quarter-exponent and the separate known fifth-exponent
construction are unchanged. This is not a new factoring complexity bound.

The narrow next target, if pursued, is to test whether the long-row crossover
predicts a reproducible total-cost advantage on a predeclared class after
these obligations are paid. A gain in complete negative checks must be
reported separately from a gain in finding factors of composites. The
current list theorem alone does not establish either practical claim.
