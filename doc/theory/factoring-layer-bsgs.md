# Searching geometric layers by modular collisions

Status: implemented conditional kernel, informal correctness and cost proofs,
and deterministic bounded controls. The collision mechanism, product trees and
geometric polynomial evaluation are established methods. This is a transfer of
those methods into the exact-width representation, not a new factoring-exponent
or priority claim. End-to-end timings and the fallback policy are separate work.

## 1. The change of contract

The width comparator covers a panel by K parallel physical lines and solves K
line-hyperbola intersections. Its cost is linear in K. Instead, construct two
lists of roughly sqrt(K) modular powers. A polynomial calculation tests all
cross-collisions between those lists without examining their Cartesian product.

The resulting negative statement is narrower and sufficient for a complete
factor finder: **the panel contains no proper prime divisor p paired with N/p**.
It does not exclude composite-divisor rows, count modular candidates, or certify
an ordinary all-divisor line cover. A complete search can use these certificates
only if its panels cover every possible proper prime divisor. A positive result
is simply a proper divisor verified by division; it may be discovered by an
auxiliary GCD outside the panel.

The implementation is
[`factoring_layer_bsgs.py`](checks/factoring_layer_bsgs.py). The public panel
interface is `close_panel_bsgs(panel, alpha=2)`. Its status is `factor`,
`no_prime_factor`, or `unresolved`. The last status is an explicit base/order
failure and requires a valid fallback. The generic `batch_layers` interface
handles signed coefficients and positive arithmetic-progression steps.

## 2. From a width direction to an exponent interval

Let a canonical suffix lattice be

    x = r + M u,
    y = y0 + M lambda u + M² v.

Suppose a primitive width direction is (a,b), with integer levels

    lower <= a u+b v <= upper.

In physical coordinates, put

    A = aM-b lambda,   B=b,
    C0 = M² lower + A r+B y0,   delta=M²,
    K=max(0,upper-lower+1).

All represented integer points lie on one of

    A x+B y = C0+delta j,     0<=j<K.                    (1)

The checker recomputes the two support bounds from the physical triangle
vertices. It need not trust the width optimizer or prove that the supplied
direction minimizes width; any valid direction gives a sound cover.

Choose an integer alpha coprime to N and set

    beta=alpha^delta mod N,
    gamma=alpha^(A+B N-C0) mod N.

If p is a prime divisor of N and q=N/p, Fermat's theorem gives

    alpha^(A p+B q) = alpha^(A+B N) mod p.               (2)

This holds even when q is composite, when N is a prime power, or when A or B
is negative: alpha is a unit modulo every prime divisor. For a prime-factor
row in layer j, (1) and (2) imply beta^j=gamma modulo p. Signed exponents in
the code use modular inverses. It would be incorrect to substitute an arbitrary
composite x for p in this argument.

## 3. The conditional batch lemma

**Lemma.** Let N>=3, delta>0, K>=0, A and B not both zero, and all the input
integers have at most L bits. Write s=ceil(sqrt(K)) for K>0. The implemented
algorithm returns a proper divisor, correctly excludes every proper prime
factor row in (1), or explicitly reports an unsuitable base. Once its base and
order checks succeed, it finishes using O(s) modular list entries, one product
tree of degree at most s, and one polynomial convolution of degree O(s).

**Proof.** K=0 is immediate. First compute gcd(alpha,N). A proper GCD is a
factor; gcd=N reports `unresolved`. For 1<=i<s, compute

    gcd(beta^i-1,N).                                     (3)

Again a proper value is a factor and N reports `unresolved`. If every check is
one, the order of beta modulo every prime p dividing N is at least s.
In particular the baby values beta^i, 0<=i<s, are pairwise distinct modulo p
and modulo N. The checks themselves cost O(s) modular multiplications/GCDs.

Write j=i+s h. Construct baby values beta^i and giant values

    v_h=gamma beta^(-s h) mod N,
    0<=h<ceil(K/s).

For every exact equality v_h=beta^i modulo N, check the corresponding line
j=i+s h if j<K, then remove this giant value. There is at most one matching
baby per giant. Removing the entire giant is safe: if the same block contained
a true prime-factor row i0+s h, then beta^i0=beta^i modulo that prime. The
order condition and 0<=i,i0<s force i=i0, so the exact line check would have
found a proper divisor. An equality whose padded index is >=K cannot remove
a valid prime-factor row for the same reason.

Let V contain the remaining giants, all unequal to every baby modulo N. Form

    F(X)=product_{v in V}(X-v) modulo N.

Evaluate F(beta^i) for all babies. If its GCD with N is a proper divisor, return
it. If the GCD is N, inspect gcd(beta^i-v,N) over V until a proper factor is
found. At least one difference is a nonunit, and no difference is zero modulo
N because exact equalities were removed. Thus this localization always finds
a proper divisor and happens at most once. This argument does not assume that
N is squarefree or semiprime.

Finally, if every GCD is one, no remaining giant equals a baby modulo any prime
divisor. Every true proper prime-factor row would have yielded such a collision,
so none remains. The removed giants were checked safely above. This proves the
negative statement. The numbers of baby values, giants, exact line checks and
localization GCDs are each O(s). The implementation sorts baby/index pairs and
uses binary search, giving O(s log s) integer comparisons without an expected-cost
hash-table assumption. QED.

A fixed base such as alpha=2 is not guaranteed to pass the order checks. For
example, beta=2^4 modulo 17 has order two, so K=9 causes an explicit order
failure. An unsuccessful base is not evidence that a panel is empty.

## 4. Actual polynomial arithmetic and its cost

The implementation uses a balanced product tree. Each polynomial multiplication
packs coefficients into integer digits wide enough to prevent carries between
coefficients. For coefficient lists of lengths f and g, every unreduced output
coefficient is at most min(f,g)(N-1)². A digit base strictly above that bound
makes integer multiplication exactly equal to polynomial convolution before
coefficient reduction modulo N. Packing and extraction use contiguous byte
arrays, avoiding an O(degree²) chain of progressively larger shift-and-add
operations.

For geometric evaluation, the identity

    ij = binom(i,2)+binom(-j,2)-binom(i-j,2)

turns F(beta^i) into one convolution. All chirp coefficients are generated by
short multiplicative recurrences; there is no loop over all baby/giant pairs.
The output is exact modular arithmetic, not a floating-point FFT approximation.

Let M(t) be the bit cost of t-bit integer multiplication. The product tree and
convolution cost

    O(M(s(L+log s)) log s + s poly(L))                  (4)

under a standard monotone multiplication-cost model; logarithms may be replaced
by max(1,log s). The second term includes the modular powers, GCDs, comparison-based sorting/lookup
representation overhead and exact line recovery. With quasi-linear integer
multiplication this is sqrt(K) poly(L). It is not O(sqrt(K)) arithmetic on only
L-bit words: packed multiplication operands have O(s(L+log s)) bits.
The counters expose packed operand lengths, total packed input/output bits,
coefficient visits, modular powers/multiplications and GCDs separately.

Python's integer multiplication is an implementation dependency, not assumed to
be asymptotically quasi-linear. Formula (4) is the appropriate parameterized
bound for the implementation; the simplified sqrt(K) poly(L) statement refers
to a fast-multiplication realization. Peak lists and packed arrays occupy
O(s(L+log s)) bits, apart from Python object overhead. The product tree discards
each completed level. The retained negative certificate has only O(L) bits,
but verification repeats the computation and needs the same order of workspace.

## 5. A conditional whole-search bound and what it does not mean

For the original dyadic panel [A,min(2A-1,floor(sqrt(N)))], the physical triangle
area is at most N/12: with t=(b-a)/a in [0,1], its ratio to N is
t³/(2(1+t)(2+t)), an increasing function with endpoint value 1/12. Its
lattice-coordinate area T for the initial M=2 lattice is therefore at most N/96.

The exact width proof gives a useful general estimate. For the edge-map lattice
G Z², its determinant is 2 area(T). A Gauss-reduced shortest vector z satisfies

    ||z||² <= (2/sqrt(3)) det(G Z²),
    width(T) <= sqrt(2)||z|| <= sqrt(8 area(T)/sqrt(3))
             <= sqrt(N/(12 sqrt(3))).

Hence K=O(sqrt(N)) for every original dyadic panel. If the fixed base passes all
order checks, or a check already yields a factor, using the batch on O(log N)
original panels gives N^(1/4+o(1)) bit complexity with fast integer arithmetic.
The proof covers prime powers and composite cofactors because the panels need
only cover the least prime divisor, which is at most sqrt(N) for composite N.

This statement is conditional on the order tests, and the implementation does
not pretend that a constant list of bases guarantees them. Falling back to the
existing exact search on failure preserves completeness and its older general
bound; it does not prove the quarter exponent unconditionally. The quarter
exponent itself is long known, and faster deterministic bounds are already
known. Optimal-width directions reduce the number of locally tested levels;
no theorem here beats the global cost of the established linear-form searches.
A possible unconditional implementation could incorporate an established
large-order-element routine, but that routine and its costs are not silently
supplied to this prototype.

## 6. Independent checking and bounded evidence

`verify_panel_exclusion` checks the canonical suffix lattice, recomputes physical
support endpoints, and invokes `verify_layer_exclusion`. This is a separate
checking flow: it never calls the generator, its line-recovery function, or the
width optimizer. It uses the existing independently structured quadratic line
solver for exact modular matches. Generator and verifier do share the packed
polynomial arithmetic; bounded literal convolution and direct polynomial
value tests independently exercise that shared kernel. This is not a formally
verified arithmetic library.

The deterministic controls in
[`factoring_layer_bsgs_controls.py`](checks/factoring_layer_bsgs_controls.py)
contain 3,000 literal polynomial products, 3,000 product-tree evaluations,
1,822 direct geometric-evaluation comparisons, 8,925 generic layer queries,
and 27,720 generated suffix panels. The generic cases include 420 prime-power
queries, 1,960 with a composite cofactor, and 3,855 negative exponents. Literal
proper-prime enumeration checks the exclusion contract. They also check
padding beyond K, gcd=N localization, exact global collisions, zero coefficients,
explicit low-order/nonunit fallbacks, 28 malformed inputs, and 18 corrupted
panel certificates. An additional 514 lookups use integer values with identical
Python hashes and agree with a literal scan. A monkeypatch control prevents the checker from invoking
the generator or width optimizer.

Reproduce from the repository root:

    python3 doc/theory/checks/factoring_layer_bsgs_controls.py --output /tmp/layer-bsgs.json
    python3 -O doc/theory/checks/factoring_layer_bsgs_controls.py --output /tmp/layer-bsgs-o.json
    cmp /tmp/layer-bsgs.json /tmp/layer-bsgs-o.json

These are correctness and operation records. A practical comparison must include
width selection, every order test, polynomial construction/evaluation, exact
recovery, independent verification, and the complete fallback, on all inputs.

## 7. Closest established mechanism

The linear-form exponent congruence and collision search follow the
Hittmeir/Harvey factoring approach. Harvey's Lemmas 2.3–2.4 describe product-tree
construction and geometric evaluation; Algorithms 4.1–4.2 handle collisions,
exact global matches and order checks. Our adaptations are the arbitrary signed
width-derived progression, its explicit step M², the proper-prime exclusion
contract for general N, and the physical-projection certificate checker.
These adaptations are not asserted to be novel. Harvey also explains why a
single shared search across many linear forms can outperform independent local
searches. [Primary paper](https://arxiv.org/pdf/2010.05450).

The same paper proves a deterministic N^(1/5+o(1)) factoring bound. The
conditional quarter-exponent observation above therefore supplies a coherent
bridge to established algorithms, not a record or an indication that general
quasipolynomial factoring is close.
