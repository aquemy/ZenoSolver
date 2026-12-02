# The work bound cannot reject the current transition compiler

Status: informal proof, independently reviewed; not Lean-formalized. This is
an obstruction for one construction, not for all reductions from factoring to
MZT, and not for the price bound.

## Proposition

Consider any instance of the [transition-path compiler](factoring-transition-path.md)
with r >= 2 and q >= 1. At its query deadline H = 2T, no potential in
[Proposition 3.7](exact-front.md) gives an infeasibility certificate. This holds
whether or not the encoded transition system has an accepted run.

The construction has

    p = r, t = (r+1)^2, s = 2t-p,
    D = maximum small-city duration > 0,
    T = (2s+1)D,
    symmetric hub durations d_i = dbar_i,
    central durations d_c(i,j) = d_i+d_j.

There are always positive filler cities, even when no transition option is
allowed. Put d_min = min_i d_i; in particular d_min <= D.

## Proof

Every valid work potential satisfies

    Phi <= phi_i+d_i <= 2d_i,

so Phi <= 2d_min. The maximum Phi = 2d_min is attained: take every central
potential phi_i = d_min. These values satisfy all five potential inequalities.

At H = 2T, the strongest rounded work inequality is

    t*Phi <= p*floor((2T+Phi)/2).

To see that the maximum Phi is strongest, move p*floor(Phi/2) to the left.
The expression t*Phi-p*floor(Phi/2) increases by t or t-p when Phi increases
by one; both are nonnegative because t >= p. At Phi = 2d_min the inequality
therefore reduces to

    s*d_min <= p*T.

But s*d_min <= s*D < T/2 < p*T. Thus even the strongest potential passes
strictly, and every weaker potential passes too. The explicit hub work bound
W = ceil(2s*d_min/p) likewise cannot exceed the query deadline. QED.

## What this rules out, and what remains open

Running a more sophisticated search for work potentials cannot improve this
particular query: the best possible Phi already fails to reject it. This
includes compiling a restricted arithmetic program by the same construction,
as long as the stated filler cities, durations and query deadline are retained.
It does not cover a different encoding or subsequent changes to those parameters.

The complementary cost threshold C_star = sK-pT forces an accepted canonical
partition to have aggregate load pT. This exact-fill equality is distinct from
the work potential's lower bound, which sees the cheapest origin-to-goal route.
All accepted canonical partitions also have the same cost C_star. There is no
cost ordering of their factor witnesses to exploit.

The [price bound, Proposition 3.8](exact-front.md), is not excluded by this
argument. Its potential usefulness still requires a sound arithmetic-to-MZT
map, an efficiently constructible certificate, and enough pruning to repay the
construction and checking costs. These obligations are specified in the
[proof targets and evaluation protocol](factoring-proof-targets.md).
