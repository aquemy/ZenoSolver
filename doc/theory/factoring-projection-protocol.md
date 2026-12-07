# Projected-support structural diagnostic

Status: frozen before running the diagnostic. This is a correctness and work-count
experiment, not a timing comparison or a complete factoring benchmark.

## Question

Can exact arithmetic support reduce the integer-level interval of the existing
curve certificates, after all residue contexts and lifted components are charged?
The geometric domain is a complete balanced band, not selected successful panels.

## Fixed inputs and policies

- Six odd inputs: N=2^k+c for k in (14,18,22), c in (1,123), in that order.
  Their factors do not influence inputs, partitions, moduli or coefficients.
- A=(isqrt(N)+1)//2, B=isqrt(N), W=B-A+1.
- For P in (1,4,16), partition the integer band into P disjoint blocks with
  a_i=A+floor(iW/P), b_i=A+floor((i+1)W/P)-1. Each has a_i<b_i.
- Affine support: M in (2,4,16), product modulus Q=M^2.
- Quadratic support: M in (4,16), product modulus Q=M^3, cached lifted engine.
- Visit every odd residue r in [1,M), and every block. Reuse one quadratic
  context per (N,M,r) across blocks within a P setting. No cross-setting cache.
  Record even empty coordinate contexts. All represented candidates are odd.
- For a panel with at least two integer coordinates, take the first vector
  returned by screened_candidates: the existing fixed d=1 policy. Do not select
  a candidate using projected ranges. For at most one coordinate, use
  (-M*lo,M,0,0), including the empty case.
- Compare the exact full-coordinate hyperbola range and the exact range at
  supported coordinates for the same vector. Record inclusive integer-level
  counts K=max(0,floor(max)-ceil(min)+1), with K=0 for empty domains.
- No new certificate is accepted by the production checker, and no factorer is
  modified. The current checker has a different domain contract.

## Independent oracle and recorded work

For each physical odd x in each block, independently calculate the rational
triangle bounds L=max(N(2a-x)/a^2,N(2b-x)/b^2) and U=N(a+b-x)/(ab).
Admissible y satisfy y=N*x^(-1) (mod Q). Count this arithmetic progression between
ceil(L) and floor(U), and record x iff nonempty. Do not call the generator's
coordinate bounds, projection formula or floor-sum engine. Independently evaluate
h through physical coordinates at every supported x, and compare both extrema.
Check that every actual divisor in the band survives the support. Trial division
here is an oracle cost, never attributed to the research algorithm.

Record per context: point count, distinct positions, full coordinate count,
full/projected range and K, projection queries and underlying count calls.
Record per complete setting: all context constructions, modular inversions,
lifted-component construction/visits, floor-engine requests/expansions, range
queries and their support acquisition. Include all zero-support and failed-to-
reduce cases. Query/report counter names may follow the finalized primitive.
The extra diagnostic point-count query is reported separately from primitive
range queries. No comparison of unlike primitive counters is called runtime.

## Reporting and stopping

Run the fixed grid once normally and once under Python -O; records must agree
byte for byte. Any correctness mismatch stops interpretation until repaired,
with the repair documented. Report all 90 complete settings (6*3*5) and totals,
not just best examples. State whether K reductions coincide with expensive
support acquisition, whether a credible complete-algorithm experiment is justified,
and the precise next hypothesis. No speedup, asymptotic exponent or universal
novelty claim can follow from these structural counts alone.
