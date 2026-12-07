# Larger factoring confirmation and elementary references

This protocol is fixed on 2026-12-03 before timing the confirmation cohort.
The implementation is `checks/factoring_confirmation_controls.py`. It tests
whether the bounded-width method retains its advantage over count-first
rank-plus-four closure on larger, distinct integers, and places both methods
beside elementary factoring implementations. It does not establish novelty,
a new numeric exponent, or competitiveness with modern factoring software.

## Frozen cohort

Let nextprime(a) mean the least prime at least a. For each
`e in {9,13,17,21}`, set

    p = nextprime(2^e + 101),
    q = nextprime(2^e + 401).

Use these four families, in the displayed order:

- Close balanced: `p*q`.
- Separated balanced: `p*nextprime(3*2^(e-1)+173)`.
- Prime: `nextprime(p*q+631)`.
- Unbalanced: `nextprime(2^(e//2)+83)*nextprime(2^(3*e//2)+179)`.

The original proposed separated offset was 151. Before running controls or
any timing, construction detected that at e=9 both the close and separated
factors were 919, producing the duplicate N=563347. The separated offset was
therefore changed globally to 173. This is a recorded construction correction,
not a choice based on algorithm outcomes or timing. The corrected sixteen
integers are distinct and disjoint from both the previous fifteen-input cohort
and the twenty-input direct-selection cohort. The harness checks this and the
exact manifest below before every run.

| e | Family | N |
|---:|---|---:|
| 9 | close_balanced | 563347 |
| 9 | separated_balanced | 576833 |
| 9 | prime | 563987 |
| 9 | unbalanced | 846077 |
| 13 | close_balanced | 71294921 |
| 13 | separated_balanced | 103438589 |
| 13 | prime | 71295557 |
| 13 | unbalanced | 78150053 |
| 17 | close_balanced | 17250176831 |
| 17 | separated_balanced | 25820619197 |
| 17 | prime | 17250177467 |
| 17 | unbalanced | 11643459733 |
| 21 | close_balanced | 4399120295663 |
| 21 | separated_balanced | 6597767088071 |
| 21 | prime | 4399120296301 |
| 21 | unbalanced | 2381559597413 |

All sixteen inputs form the certification workload. The practical reference
comparison uses exactly the twelve rows whose family is not `prime`. These
composites are selected by the formula before results exist; no input is
removed because a method is slow. Trial-division construction and labels are
available to the evaluator only. Every search receives N alone.

## Fixed algorithms

The two research methods use the existing left-first interval tree, retain
all generated proof data, and receive the default `rank` selector:

1. `width_52`: exact bounded-width closure, with the existing cap of 52 layers.
2. `count_first_rank_four`: count first, then the existing rank-plus-four closure.

On the twelve composites, also evaluate these elementary references:

3. `odd_trial`: test evenness, then odd divisors from 3 through floor(sqrt(N)).
4. `bounded_fermat_trial`: handle even N; otherwise start at ceil(sqrt(N)) and
   test exactly the next 4,096 successive values of a unless a proper factor is
   found through a²-N=b². A trivial factor 1 does not certify primality. If no
   proper factor is found within the budget, use complete odd trial division.
5. `bounded_rho_trial`: handle even N; otherwise use f(x)=x²+c modulo N,
   initial x=y=2, constants c=1,2,...,8, and Floyd's one-step/two-step updates.
   For each constant perform at most 4,096 updates and gcd(|x-y|,N) checks.
   A proper gcd returns a factor; gcd=N restarts with the next constant.
   Exhausting all constants uses complete odd trial division.

The references are deterministic, elementary implementations. Their complete
trial fallback gives a conservative O(sqrt(N)) arithmetic bound. No claim of
competitive Pollard-rho engineering, modern factoring performance, or an
improved factoring exponent follows from this comparison. Do not give an
algorithm precomputed factors, primality labels, or a family-specific branch.

## Correctness gates

Run every one of the five methods on N=2..1024. Check factor/nonfactor status
against independent dense trial division, testing every integer divisor. Any
proper returned factor is acceptable; references need not find the smallest
one. Verify all positives by the common multiplication check below. Verify
negative research outputs by their independent complete-cover checker, and
negative reference outputs by the dense trial oracle.

Also check both research methods on all sixteen frozen inputs, and all three
references on the twelve frozen composites. Require that width visits no more
nodes than count-first rank-plus-four on every checked input. Reject malformed
N, corrupt positive factors, and false reference negatives. Include nextprime
boundary controls for anchors below two. Normal and optimized Python must
produce byte-identical deterministic JSON. No correctness result is inferred
from timing alone.

## Timing and verification accounting

Use five repetitions. At repetition r rotate the fixed five-method list by r
positions. Within each method, retain the exact cohort order above, skipping
only the four predeclared primes for the elementary references. This produces
340 timed queries: 160 research rows and 180 reference rows. Research rows are
reused when reporting the twelve-composite comparison, not measured a second
time. Run on an otherwise idle research benchmark session.

Time `search` and final `verify` separately, with their sum also reported. A
positive result from any method uses the identical final check: strict integer
N, divisor and cofactor; both factors proper; and divisor*cofactor=N. A negative
research result uses the independent complete-cover checker. Reference negative
checks exist for controls only because references are timed only on composites.
The research search necessarily performs internal certificate checking during
recovery, and that cost remains inside its search time. The final verification
time does not represent all certificate work already performed by the search.

The 30-second per-query deadline covers search plus final verification. Disable
the alarm immediately after verification, before fingerprints, diagnostic
collection, summaries or serialization. Record whether a timeout happened
during search or verification and retain elapsed work for that phase. Preload
all dispatch modules and construct/check the entire cohort before the first
timer. Exclude imports, cohort generation, labels, fingerprints, diagnostics and
serialization. Do not include a primality test in either research search.

Preserve every raw query, including failures and timeouts. The harness writes
an append-only JSONL row immediately after each query and refuses to overwrite
an existing timing artifact. Its final JSON repeats all raw rows and reports
per-repetition sums and their median separately for search, verification and
total time. Report the all-sixteen certification comparison and the matched
twelve-composite practical comparison separately. If any query in an aggregate
fails or times out, that repetition's total and the aggregate median are null;
do not replace the query by its timeout cap or omit it from a successful total.

Keep per-input values and diagnostic work available. A difference within timing
variation is not an established speedup. A win over these elementary references
would only support a comparison with these exact implementations and inputs.
A loss would directly limit the practical claim. Neither outcome changes the
proved complexity exponent.

## Commands

Correctness and reproducibility:

    python3 doc/theory/checks/factoring_confirmation_controls.py --output /tmp/confirmation-normal.json
    python3 -O doc/theory/checks/factoring_confirmation_controls.py --output /tmp/confirmation-optimized.json
    cmp /tmp/confirmation-normal.json /tmp/confirmation-optimized.json

Run timing only after this protocol is committed and the controls reviewed:

    python3 doc/theory/checks/factoring_confirmation_controls.py --timings --output doc/theory/checks/factoring_confirmation_timings.json

The raw stream is then
`doc/theory/checks/factoring_confirmation_timings.raw.jsonl`. Run this command
only once per uniquely named artifact; retain separate names for any repeats
or accounting corrections. The deterministic controls artifact is
`doc/theory/checks/factoring_confirmation_results.json`.
