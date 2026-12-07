# ECM stage-two planning gate

Status: exact source-model analysis and bounded controls. No ECM timing or
new factorization result. The ordinary-model findings do not justify a broad
block-planning implementation.

## 1. Implementation and provenance

This analysis pins the contributor-maintained GMP-ECM source import at
[`8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e`](https://github.com/sethtroisi/gmp-ecm/tree/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e),
dated 2026-03-09. Its `configure.ac` declares version 7.0.6. The official Inria
GitLab endpoint returned an access-denied page during this audit. Consequently,
this is a claim about the pinned implementation, not confirmation that the
Inria development tip is identical. No GMP-ECM executable was installed locally.

The downloaded archive has SHA256
`32339eaedca0664e20049894821d030d04d3265703d262ab38dfe6e0e6af1494`.
The retained control record pins `bestd.c`, `stage2.c`, `ecm2.c`, `ecm.c`, and
`configure.ac` separately. It executes no factorization and changes no upstream
source file. The optional source check compiles the original `bestD` body in a
small parameter-only harness. All 20 tested parameter choices agree with it.

This audit covers generic ECM stage two, including its NTT/non-NTT variants.
It does not cover the separate fast P-1/P+1 continuation. Product sharing and
fast polynomial evaluation are established ECM ingredients, described in
[Zimmermann, *20 years of ECM*, sections 3.2–3.4](https://members.loria.fr/PZimmermann/papers/ecm.pdf).

## 2. The collision factors that must be preserved

Fix the stage-one point Q and the source parameters `(d1,d2,i0,d,k,S)`.
Here d is the polynomial degree and k the number of giant blocks. Write
psi(t)=t^S for S>0, or the degree |S| Dickson polynomial D_|S|(t,-1) for S<0.
The actual retained index lists are:

- J: the first d positive j with j=1 modulo 6 and gcd(j,d1)=1;
- I: the first kd integers i>=i0 with gcd(i,d2)=1.

In particular, all padding roots must be retained. The end of J need not be
d1 when d was rounded upward. Define baby roots f_j=x([psi(j d2)]Q) and giant
roots g_i=x([psi(i d1)]Q), where these affine computations are defined. The
completed stage computes the gcd with N of

    R = product over j in J, i in I of (f_j - g_i).

The source references are
[`bestd.c:38–94`](https://github.com/sethtroisi/gmp-ecm/blob/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e/bestd.c#L38),
[`ecm2.c:421–586`](https://github.com/sethtroisi/gmp-ecm/blob/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e/ecm2.c#L421),
and
[`ecm2.c:604–854`](https://github.com/sethtroisi/gmp-ecm/blob/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e/ecm2.c#L604).

Preserving only B1 and requested B2 is insufficient: `bestD` enlarges the
actual range, padding adds roots, and psi produces Brent–Suyama extra
collisions. Preserving the two complete root-label lists preserves R.

This is a completed-product contract. Different initialization chains can
encounter different noninvertible denominators before producing the lists.
Proper gcds found there are useful, but a whole-N gcd is not automatically a
proper-factor success. Any eventual changed implementation must retain a
localization or incumbent fallback and charge it. The controls here establish
label equality, not equality of every early exit on every composite modulus.

## 3. Equal-block permutation has no kernel-count headroom

Let F(X)=product_j(X-f_j). Each giant block produces a monic degree-d G_b.
The implementation forms H=(product_b G_b) mod F and evaluates H at the d
baby roots only once. Its completed polynomial-call profile is:

| Work | Number |
| --- | ---: |
| Baby product tree | 1 |
| Reciprocal of F | 1 for d>1 |
| Degree-d giant product tree | k |
| Degree-<d modular product and reduction | k-1 |
| Final multipoint evaluation | 1 |
| Final scalar product and gcd | 1 each |

For every giant block, G_b mod F is obtained by G_b-F because the two
polynomials are monic and have equal degree. See
[`stage2.c:449–734`](https://github.com/sethtroisi/gmp-ecm/blob/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e/stage2.c#L449).

Permuting these equal blocks leaves this call profile and all polynomial
dimensions unchanged. Thus permutation alone cannot improve a cost model
that prices these existing calls by their dimensions. This is not a wall-time
lower bound: cache behavior, coefficient-dependent effects and early exits
are outside that statement. Unequal block degrees require different reduction
work, so a proposed optimizer must price those kernels explicitly. Counting
fewer conceptual blocks would not establish a saving.

## 4. A defensible, narrower optimization variable

The source chooses how many disjoint finite-difference progressions generate
the point roots. It approximates the giant progression count with a floating
formula using inversion weights 6 for ordinary arithmetic or 18 for its
base-two representation. It chooses baby sieving by a greedy formula for
primes 5 and 7; a sieve-by-11 branch is present but disabled with a comment
that it lacks unit-test coverage. See
[`ecm2.c:634–677`](https://github.com/sethtroisi/gmp-ecm/blob/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e/ecm2.c#L634)
and
[`stage2.c:230–274`](https://github.com/sethtroisi/gmp-ecm/blob/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e/stage2.c#L230).

Changing these progressions can preserve the ordered retained lists exactly.
For giant roots, choose r a positive multiple of phi(d2). Initialize all
coprime starts in a consecutive interval of length d2*r/phi(d2), then
interleave their finite differences. This still emits I in its original
order. For baby roots, choose a sieve divisor z of d1 with 6 dividing z.
Initialize starts j=1 mod 6 coprime to z; reject any generated j not coprime
to d1. This still emits J in its original order.

### Exact source-counter formula

For initialization, the source multiplies Q by a list of integer coefficients
q_l. After the first progression, the common highest difference coefficient
is replaced by 1 and its resulting point is later overwritten by the first
progression's value. Let

    b = floor(log2(max_l |q_l|)),
    h = sum_l max(popcount(|q_l|)-1, 0),
    e = 1 if max_l |q_l| is not a power of two, otherwise 0.

For an all-zero list set b=e=0. The completed `multiplyW2n` trace reports

    M_init = 4b + 6h - 3e,
    I_init = b + e.

This follows by counting scheduled additions and doublings at each bit.
The sum of batch sizes is b+h; there are b+e nonempty inverse batches.
The independent bit-loop controls check this formula, including zero,
negative and power-of-two coefficients.

For s=|S| and r progressions, `addWnm` reports 6rs-3 multiplications and one
inversion per update. For giant generation from its initial state, its
`dsieve` is exactly 1 and its initial `next` is zero. Therefore the number
of updates across all k blocks is floor((kd-1)/r). The state persists across
block boundaries. For baby generation replace kd by the number of
z-eligible positions traversed through the last retained baby root. Do not
replace it by d: discarded intermediate positions also incur work.

These are the implementation's reported counters on a completed trace.
They are not universally exact arithmetic-instruction counts: exceptional
point cases can skip operations, and inversion, squaring, small-integer
multiplication, allocation and cache costs differ. In particular,
M+lambda I is a source-derived proxy, not calibrated elapsed time.

## 5. Bounded gate and results

The gate uses all ten bound pairs in the pinned README's table, both NTT
power-of-two and non-NTT choices, with the source's automatic k and no global
memory cap. It then freezes `(d1,d2,i0,d,k,S)` and searches only:

- giant r: positive multiples of phi(d2), at most twice the incumbent r;
- baby z: 6 times a subset of {5,7,11}, restricted to divisors of d1.

Every incumbent is included. A second selection forbids increasing each
root generator's finite-difference table. This is a bounded candidate search,
not a proof of globally optimal root generation. The source's two inversion
weights are assessed separately, including the corresponding incumbent
choice for each. There are 40 cases altogether.

For the ordinary weight lambda=6:

- No giant choice improves the proxy in any of the 20 configurations.
- Four baby changes improve it. All four require more finite-difference
  storage. No improvement remains when that storage cannot increase.
- The combined baby-plus-giant root-counter reductions are:

| B1 | Polynomial mode | Baby sieve change | Combined root proxy reduction |
| ---: | --- | --- | ---: |
| 11,000 | non-NTT | 30 to 210 | 102/7,979 = 1.2784% |
| 50,000 | non-NTT | 30 to 210 | 432/37,550 = 1.1505% |
| 850,000,000 | non-NTT | 210 to 2,310 | 8,762,248/544,617,542 = 1.6089% |
| 850,000,000 | NTT | 210 to 2,310 | 446,140/687,788,741 = 0.0649% |

For the base-two weight lambda=18, 12/20 configurations improve the root
proxy. Eight configurations permit an improvement without increasing either
finite-difference table. The largest overall reduction is
1,146/10,203 = 11.2320%, at B1=11,000 without NTT, and uses a larger baby
sieve. The largest reduction without extra finite-difference storage is
10,508/1,159,690 = 0.9061%, at B1=1,000,000 with NTT. These are results under
the source's assumed inversion price, not measurements confirming that price.

The root score includes initialization and advancement, not just an isolated
initialization saving. It omits the unchanged polynomial stage, stage one,
root-generation loop overhead, candidate planning, allocation and fallback.
Adding any nonnegative unchanged cost dilutes the percentage reduction in
this same additive proxy. It does not turn that proxy into a runtime bound.
The result file records candidate coefficient-generation counts, finite-
difference subtractions, coefficient sizes and state sizes so that a future
native test cannot treat preparation or memory as free.

## 6. Controls and decision

The deterministic record contains:

- 506 initialization bit-loop comparisons;
- 1,170 exact prefix counts against literal enumeration;
- 144 giant-stream and 96 baby-stream label-equivalence checks;
- 20 comparisons with compiled, unmodified upstream `bestD` selection code.

Normal and optimized Python runs produce byte-identical records. No ECM
curves, semiprime cohort or factoring timing were run. No conclusion about
native speed, novelty, or competitive factor discovery follows from these
controls.

The immediate decision is to park equal-block planning and ordinary giant
progression tuning. The evidence supports, at most, a small native validation
of the identified baby/giant progression changes on base-two inputs, with the
ordinary cases retained as negative controls. That validation must first
measure root-generation's share of complete ECM cost. It must preserve the
actual root lists, include intermediate-gcd recovery, charge planning and
allocation, and report complete-ECM time as well as stage two. For m curves,
reuse is beneficial only if

    T_plan + m*T_new < m*T_incumbent.

A successful result would be a narrowly scoped implementation improvement.
The current gate provides no reason to expect a new factoring exponent or
that it closes the earlier native factoring performance gap.

## Reproduction

Fetch the pinned archive from
https://codeload.github.com/sethtroisi/gmp-ecm/tar.gz/8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e
and verify its SHA256 above. The retained script verifies the five source
files again. From `doc/theory/checks`, use a fresh output path:

```sh
python3 factoring_ecm_plan_gate.py \
  --source-dir /path/to/gmp-ecm-8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e \
  --check-upstream --gmp-prefix /opt/homebrew/opt/gmp \
  --output /tmp/ecm-plan-gate.json
```

Repeat with `python3 -O` and compare the files. Omit `--gmp-prefix` where
GMP headers and libraries are on the compiler's default path. The parameter
harness disables the memory cap; its otherwise unused memory estimator
aborts if called. Without `--check-upstream`, the Python mathematical
controls still run, but the output omits the compiled-upstream check count.
The script refuses to overwrite an output file.
