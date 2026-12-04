# Exact projected support and checked curve covers

Status: informal proofs, implementation and independent physical-oracle controls.
This is a local search/certificate primitive. No complete factorer, improved
factoring exponent or literature novelty is established here.

## Count positions, rather than all points above them

Fix N>0, an interval 1<=a<b and the canonical triangular enclosure of y=N/x:

    L(x)=max(N(2a-x)/a², N(2b-x)/b²),
    U(x)=N(a+b-x)/(ab),                 a<=x<=b.

In a residue context x=r+M u, admissible y form one arithmetic progression of
physical period Q. The affine support uses Q=M². The stronger quadratic support
uses Q=M³, for the existing power-of-four M implementation. Every actual factor
pair in the panel with its specified x residue lies in both supports.

For an integer coordinate interval I, let C(I) count admissible points in the
triangle. Let D(I) count distinct u having at least one admissible point. These
are different: at a closed section of height Q, both progression endpoints may
be present, but they represent one possible divisor position.

**Projection theorem.** Let J be I intersected with the integer coordinates
satisfying

    a+Q a²b/[N(b-a)] <= r+M u <= b-Q ab²/[N(b-a)].          (1)

Then

    D(I)=C(I)-C(J)+|J|,                                    (2)

where C(empty)=|empty|=0. If J=I, D(I)=|I| directly. Otherwise
(2) uses at most two calls to the existing exact point counter.

**Proof.** The physical height is

    U(x)-L(x)=min(N(b-a)(x-a)/(a²b),
                 N(b-a)(b-x)/(ab²)).

It is at least Q exactly on (1). Any closed interval of length at least Q
contains a representative of every arithmetic progression of period Q.
A section of length less than Q contains at most one representative. Thus
points outside J already count distinct positions, and the count inside J must
be replaced by |J|. This proves (2), including exact-height endpoints.

The equivalent formula C(left tail)+C(right tail)+|J| may avoid visits belonging
only to the dense centre. The recorded diagnostic uses (2), not that proposed
refinement. Neither formula aggregates different residue contexts for free.

## Exact ranks and ranges without listing the positions

D is a monotone prefix count. Binary search therefore supplies the kth supported
coordinate, and inclusive predecessor/successor queries, with O(log(Uc+1))
count queries, where Uc is the number of coordinate positions in the interval.

For integer coefficients (a0,b0,c0,d0), consider

    h(u)=[a0+b0 u+c0 u²+d0 v_hyp(u)]/M,
    v_hyp(u)=[N/(r+Mu)-y0-M lambda u]/M².

After multiplication by M³(r+Mu), the numerator is an integer cubic. The sign
of h(u+1)-h(u) is consequently the sign of an integer polynomial of degree at
most three, because both denominators are positive. The existing exact integer
sign-run routine partitions the domain into a constant number of monotone
pieces. On each piece, the first and last supported coordinate contain its
extrema. Query those endpoints and evaluate h there. Taking their minimum and
maximum gives the **exact range on projected support**, even when it is sparse
or disconnected. Empty support returns no range.

Point-count existence also suffices to find these endpoints. Distinct-position
counts are needed for cardinality and kth-position selection, but not for
existence. The independent cover checker below uses that distinction.

The implementation is [ProjectionSupport](checks/factoring_projection_support.py).
Its diagnostics expose every count request, rank step, component visit and
underlying context construction. No supplied factorization or support list is
used. Signed affine coordinates, clipped queries and all four existing quadratic
count engines have literal controls.

## A separate certificate contract

The [projected cover](checks/factoring_projected_cover.py) records its panel,
support kind, integral curve coefficients, level cap and every integer between
the supported minimum and maximum. Coefficient congruences are the existing
ones ensuring h(u) is integer at actual factor pairs. In particular this is still
an inclusive-range certificate, not an oracle listing only attained integers.

**Coverage corollary.** Every proper divisor represented by the panel is
recovered from a valid projected cover.

**Proof.** Its factor pair lies in the triangular modular support, so its
coordinate lies in the projection. The coefficient congruences make h integral
there, hence its value belongs to the recorded interval. For each recorded
integer k, clear the positive denominator in h(u)=k and solve the resulting
integer polynomial of degree at most three. Nonconstant coefficients and N>0
prevent this equation from being identically zero. Check the recovered x directly
against N, the panel and proper-divisor bounds. Every represented divisor appears,
and the final divisibility check rejects every false positive.

The checker reconstructs the adjacent difference directly in physical
coordinates, searches for endpoint existence using fresh point-count contexts,
and checks the exact inclusive level list. It never calls the generator's
projection formula or range routine. It shares the established floor sums,
integer sign-run routine and root-isolation primitive; this is the stated trusted
implementation base, not a formally verified independent arithmetic library.
The old hyperbola-only checker rejects the new schema, as intended.

Generation work is reported separately. Checking, root recovery and any whole-
input cover must additionally be charged by a complete algorithm. No full
factorer is modified in this cycle.

## Complexity and controls

Let H bound the bit lengths of the input, curve coefficients and intermediate
values, and Uc the number of coordinate positions. One affine point count takes
O(H) integer arithmetic operations. The current uncached quadratic lift visits
at most min(sqrt(M),Uc) components and costs that factor times O(H). Range and
rank search use O(H) such count queries. Thus conservative range bounds are
O(H²) arithmetic operations in the affine case and
O(min(sqrt(M),Uc) H²) for the lifted quadratic baseline. Under schoolbook
arithmetic these give conservative O(H⁴) and O(min(sqrt(M),Uc) H⁴) bit bounds.
Input validation and fixed-degree sign isolation are included at this scale.
Cached variants retain and charge their state rather than obtaining free memory.

[Projection controls](checks/factoring_projection_support_results.json) cover
453 panels, 10,872 supported-range queries, 1,369 ranks, signed coordinates,
clipping and both exact-height boundary witnesses. The oracles work in physical
coordinates: the quadratic oracle checks xy=N modulo Q directly, and the affine
oracle checks its physical lattice progression. Separate
[cover controls](checks/factoring_projected_cover_results.json) exercise 5,607
covers, 735 positive queries, 810 recovered proper factors, and 56,070 malformed
certificates. There are 142 cases with nonempty projected support but no integer
curve level. Normal and Python -O runs agree byte for byte. These are bounded
controls supporting the informal proofs, not proofs of all program behavior.

The [complete structural diagnostic](factoring-projection-results.md) measures
all residue contexts across fixed bands. The
[support-acquisition analysis](factoring-support-acquisition.md) explains why
cheap single-context queries alone do not establish cheap global elimination.
