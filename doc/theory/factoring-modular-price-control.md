# A modular arithmetic integration control for MZT prices

Status: an exact arithmetic-to-MZT integration control, checked by the finite
price verifier. The direct modulo-eight baseline already rejects the same
region with four residue-pair tests. This does not establish additional
exclusion power, novelty, or a factorization speedup; it does not beat the
existing geometric or rank-based arithmetic methods.

## The region and its sound relaxation

Consider N=31 and the smaller-factor region 3<=x<=5. Any true pair xy=N in this
region must satisfy

    ceil(31/5)=7 <= y <= floor(31/3)=10.

Because N is odd, both factors must be odd. Their possible residues modulo 8 are

    X={3,5}, Y={1,7}, and xy=7 (mod 8).

The multiplication relation over all odd residues has four rows:

    (1,7), (3,5), (5,3), (7,1).

Create three choice groups: an X residue, a Y residue, and one multiplication
row. They contain two, two, and four choices, respectively. The compiler obtains
interval residue support by inspecting the four odd residue classes; it does
not enumerate every integer in either interval or receive a factor pair.

Use the same positional mechanism as the
[direct circuit encoding](factoring-direct-encoding.md): three selector columns,
then three consistency-bit columns for X and three for Y. A variable choice
contributes its three bits, and a multiplication row contributes the complements
of its three local bits. Every target digit is one. With exactly s=3 choices,
base B=4 prevents carries, including for repeated cities.

Consequently an exact sum selects one choice per group and agrees on both
residues. Any true factor pair would give such a selection. Conversely, an exact
sum gives a surviving modular pair, but it need not give an actual factor pair:
this construction deliberately retains only a sound relaxation of multiplication.

For the fixed nine columns,

    R=87381, Q=2(R+1)=174764, T=3Q+R=611673,
    d=(175085,175853,178864,260784,176060,192188,240572,256700).

These are the [tight-fill family](factoring-tight-fill-prices.md) with p=1,
t=2, H=1223346, costs c_i=T+1-d_i, additive central durations, and query
cost C=3(T+1)-T=1223349. A price bound greater than C therefore excludes the
specified factor region without assuming that the relaxation is complete.

## Checked outcome and all fixed budget probes

The [control script](checks/factoring_modular_price_control.py) uses the bounded
[shared scalar generator](checks/factoring_direct_price.py). It records failed
probes as well as successes, and independently checks every returned scalar
potential. Successful probes are additionally expanded and checked against the
full MZT network, including every central-to-central flight.

| Requested tick cap | Item relaxations | Scalar pieces | Certified bound minus C |
| ---: | ---: | ---: | ---: |
| 64 | 379 | 30 | -20163 |
| 256 | 1488 | 72 | -4035 |
| 1024 | 5916 | 168 | -817 |
| 4096 | 23592 | 202 | -256 |
| 16384 | 94086 | 213 | -49 |
| 32768 | 186112 | 213 | 49 |
| 65536 | 372219 | 213 | 49 |

At the first successful cap, the rounded scale is 46, the extended scalar
horizon uses 32263 ticks, and the checked cost lower bound is 1223398>C. The
scalar checker makes 4198 flight-recurrence endpoint tests; the expanded network
cross-check makes 34940 flight tests and 96 route tests. These verification costs
are additional to generation.

All probes through the first success perform 311573 item relaxations. Including
the already measured larger confirmation probe gives 683792. The larger probe
is not required by an algorithm that stops at the first valid exclusion. No
wall-time or competitive speed claim is made from these operation counts.

A separate enumeration of all 120 three-city multisets, with repetition,
produces 112 distinct sums and finds no exact fill. The largest sum below T is
T-49, matching the certified gap. This enumeration checks the result; it is not
called by compilation or by certificate generation.

## Controls and interpretation

The script separately constructs genuine-factor exact-fill witnesses for
35=5*7 with x in [3,5], 77=7*11 with x in [5,8], and 143=11*13 with x in [9,11].
Their full-network price checks do not reject them. It also rejects eight
malformed compiler inputs and four invalid supplied witnesses. Normal Python
and optimized Python produce byte-identical JSON records. The `--output` option
writes the complete deterministic record.

The direct comparator examines X cross Y and finds only product residues 3 and
5, whereas N requires 7. It thus rejects after four residue-pair tests, before
any MZT encoding is needed. Furthermore N=31 is a small prime; this fixture is
an integration test, not a difficult factorization application.

The useful verified statement is narrow: an actual arithmetic region can be
mapped soundly to this MZT family, and an explicitly budgeted generator can
produce an independently checkable price rejection for that instance. The
central research goal remains unresolved: reject a region surviving stronger
cheap arithmetic tests, or obtain a family complexity improvement after charging
encoding, all failed probes, and verification. This control supplies neither.
