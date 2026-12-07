# Budgeted discovery of factor certificates

Status: proposed policy and elementary model theorems, not an implemented
speedup or a new factoring exponent. The purpose is to stop paying unbounded
amounts for stronger geometry that does not repay its construction cost.
The [previous complete measurements](factoring-global-results.md) motivate the
question; their inputs must not become a new policy's confirmation cohort.

## 1. Separate three costs

A candidate cover has discovery cost A, future preparation/checking cost C,
and arithmetic lists of sizes

    s + sum_i ceil(K_i/s).

Here s is the common baby length and K_i the certified number of levels in
group i. Failed geometry attempts and rejected candidates belong to A.
Verification must be charged, including the eventual negative proof. A
prediction of C is not a runtime guarantee, and minimizing sum K_i alone
ignores both per-group work and the cost of obtaining those K_i.

Keep two distinct claims:

- A strict work guarantee compares against the actual uninterrupted execution
  of a particular baseline algorithm, including its early factor discoveries.
- A model guarantee compares against an explicit cost proxy or certified upper
  bound for completely executing a cover. It need not compare well with an
  early-stopping baseline on a composite input.

## 2. A baseline-earned allowance gives a strict work guarantee

Let B be a complete baseline, with its internal state and execution order
unchanged. It may be the current global dyadic policy. Include final result
checking in its work. Run B incrementally and count completed baseline work b.
All optional work, its bookkeeping, and its verification have cumulative cost a.
Allow optional execution only while

    a <= epsilon*b + sigma,

where sigma is a prospectively fixed startup allowance. Assume interruption
points leave at most q units of optional work uninterruptible. If no optional
answer has already passed verification, stop when B's checked answer is ready.
For the standalone checked baseline cost T_B,

    T_total <= (1+epsilon) T_B + sigma + q.                  (1)

Proof: B executes at most T_B baseline work, and the allowance bounds all
additional work. Completeness comes from retaining B. Optional output may
terminate the run only after its own correctness check.

This is a work-model theorem. For a CPU-time interpretation, the scheduler
must actually preempt or yield at bounded CPU-time intervals. Checking a clock
after an unbounded LLL or packed-polynomial call does not establish (1). Nor
does a counter that assigns the same cost to arbitrarily large integer
multiplications. A claim about elapsed wall time additionally requires accounting
for scheduling, process startup, contention, and memory behavior.

Verified optional certificates must not silently change B's behavior. Replacing
its cover because a proxy says the replacement is cheaper does not preserve
(1). A mutation or skipped computation needs a separate proof that B's charged
work cannot increase. Auxiliary GCDs can discover factors outside the current
panel, so even an exclusion of that panel does not certify how long B would
have run there.

A simple fixed-share portfolio has the related guarantee

    T_total <= min((1+epsilon)T_B,
                   (1+1/epsilon)T_A) + interruption overhead

for another complete persistent algorithm A. Thus a small allowance cannot
harvest every modest alternative speedup. At epsilon=1/4 the optional solver
gets only one fifth of total work. This should prevent overselling a generic
portfolio as a practical explanation for the previous 1.724-fold internal gain.

The first implementation candidate is narrower: after each low-x panel is
prepared by the global dyadic baseline, use available credit for a tiny local
factor probe on already prepared data. A verified factor can avoid preparing
later panels. Failed probes consume the allowance and eventually stop.
Complete curve generation is not the default probe merely because it creates
smaller certificates. All optional workers use N and already obtained public
state, not factor labels or the eventual successful panel.

## 3. Optimal selection on an already revealed cover tree

Suppose a finite rooted binary tree is revealed. Children partition their
parent's integer interval. Each node v may offer several already checked
certificate options r, with nonnegative future local cost c(v,r) and a level
count K(v,r). A cover is an antichain meeting every root-to-leaf path. It uses
one option at each chosen node and hence still covers the entire interval.

For a fixed integer s>=1 define the explicit proxy

    F_s(C)=beta*s + sum_(v,r in C) [c(v,r)+gamma*ceil(K(v,r)/s)],

with fixed positive beta,gamma. They can encode declared arithmetic weights;
if learned from timings, training and confirmation inputs must be disjoint.
The exact optimal revealed cover is obtained by

    D_s(v)=min(min_r[c(v,r)+gamma*ceil(K(v,r)/s)],
               D_s(left(v))+D_s(right(v))).                (2)

Missing alternatives have infinite cost. At a leaf only the first term exists.
The result is beta*s+D_s(root). This follows by induction: every complete cover
either uses its root or partitions into complete covers of its two children.
The dynamic program takes time linear in the revealed nodes and options for
each s. All its own work belongs to discovery cost A.

When a complete cover using only K=0 options exists, evaluate its no-arithmetic
cost separately. Among covers with a nonempty arithmetic group, an optimum
need never use s>K_max, the largest revealed K: beyond that point
every nonempty group already has one giant block and baby cost only increases.
Trying powers of two up to the first one above K_max gives a factor-two
approximation to the best integer-s proxy. For 0<eta<=1, a (1+eta)
approximation uses the integer grid

    s_0=1,   s_(j+1)=max(s_j+1, floor((1+eta)s_j)),

through the first point >=K_max. It has O((1+log K_max)/eta) points. For any
integer optimum s*, its next grid value s' satisfies s'<= (1+eta)s*: when a
grid step has length one, there is no intervening integer; otherwise this follows
from its multiplicative construction. Every ceil(K/s') is no larger than
ceil(K/s*), while beta*s' <=(1+eta)beta*s*. Applying (2) at each grid point
therefore gives a (1+eta)-approximation to this proxy on the revealed tree.

This result deliberately uses the ceilings, not only sqrt(sum K_i). It can
prefer a cover with more total levels and far fewer groups. It still does not
optimize true packed-integer multiplication time, input-dependent GCD exits,
or unknown order-check outcomes. Those require a richer, validated cost model
or execution under the strict allowance from section 2.

Most importantly, the result is for revealed options. Computing every expensive
candidate and reporting only the winning cover's cost does not satisfy it.

## 4. A savings bank bounds discovery plus modeled execution

Let Phi_0 be the cost of an available complete baseline cover in a fixed,
explicitly declared model, and let Phi be the current complete cover's cost.
Start a bank at epsilon*Phi_0. Charge every discovery step, failed attempt,
checker call and selection pass against the bank. Commit a replacement cover
only after it passes its coverage and certificate checks. If it lowers Phi by
delta, credit exactly delta to the bank. Never spend more than the bank, apart
from a declared interruption quantum q. Then

    bank = epsilon*Phi_0 + Phi_0-Phi-A,
    A+Phi <= (1+epsilon)Phi_0+q.                             (3)

This is a potential-function accounting identity. It lets actual verified
improvements finance further discovery; failures cannot mint new credit.
An ancestor and its descendants cannot each be charged an independent full
allowance. Their savings are credited only through the change in the global
remaining-cover potential.

If Phi is a certified bit-operation upper bound, (3) bounds discovery plus the
chosen execution by the stated baseline upper bound. If Phi predicts seconds,
(3) is only a prediction-model bound. It does not become a competitive runtime
guarantee because the input later proves to be a negative instance. To retain
(1) on all inputs, the baseline-earned allowance must also be enforced.

A cheap rejection test follows at fixed s. Replacing one current leaf can save
at most its entire future local proxy cost c+gamma*ceil(K/s). If a proposed
attempt has a certified minimum acquisition cost at least that amount, it cannot
improve this fixed-s proxy even with a perfect free replacement. Previously
spent preparation cost is sunk and cannot be counted as recoverable savings.
This bound can reject hopeless work; a smaller acquisition estimate does not
predict success.

## 5. What cannot be guaranteed without structure

Consider an acquisition oracle with m hidden candidate refinements. Each costs
one unit to inspect. Exactly one gives a free final cover; all others leave a
very expensive baseline unchanged. Until the winning candidate is inspected,
all observations are identical. A clairvoyant pays one unit. A deterministic
policy can be forced to inspect all m; under a uniformly hidden winner, any
fixed ordering takes (m+1)/2 inspections in expectation. Randomization does not
remove this expectation against that distribution.

Thus a constant-factor comparison with the best *unrevealed* cover, charging
only discovery of its winner, is unavailable in this black-box model. This is
not a lower bound for factoring. It explains why a useful adaptive selector
needs cheap predictive structure, reusable intermediate work, or an explicit
budget rather than an oracle comparison that hides failed attempts.

Potentially useful structure includes the derivative coefficients already
available from physical endpoints, a small rational approximation that can be
checked before LLL, and coarse range bounds that reject most candidates. A
predictor is valuable only if its own acquisition cost is charged and its
positive decisions survive new complete-search measurements. None is proved
useful by this note.

## 6. Prior art and the claim that would be worth testing

Time sharing and interleaving solver portfolios are established ideas.
[Gomes and Selman, Algorithm portfolios (2001)](https://www.cs.cornell.edu/gomes/pdf/2001_gomes_ai_portfolios.pdf)
studies their computational advantages and risks. Interruptibility and
allocation of computation among components are also established:
[Zilberstein and Russell, Optimal composition of real-time systems (1996)](https://people.eecs.berkeley.edu/~russell/papers/aij-anytime.pdf).
Our allowance is an elementary specialization, not a new portfolio theorem.

Tree optimization by additive costs is likewise established. Scott's
[Tree pruning with subadditive penalties (2005)](https://web.eecs.umich.edu/~cscott/pubs/pruningTSP.pdf)
reviews bottom-up additive pruning and studies subadditive penalties, including
square-root penalties. Its assumptions and size penalty are not identical to
our weighted level counts and exact ceilings. Nevertheless, merely applying
bottom-up dynamic programming or a concave penalty is not a novelty basis.

The narrower possible contribution is a complete, independently checked
factoring cover selector whose measured discovery and verification costs are
controlled, whose early probes improve unbalanced inputs, and whose allowed
failures do not reproduce the previous eightfold regression. This is a proposed
engineering/theory interface, not an established new factoring result.

A prospective experiment should freeze the baseline, optional budget, allowed
observations, queue order, interruption granularity, range predictor and cost
weights before fresh confirmation inputs are generated. Record every rejected
or interrupted attempt, unused credits, geometry and checking work, all-input
results, familywise results, worst per-input slowdown, and complete timings.
Include primes, balanced and unbalanced composites, and order-check fallbacks.
Keep the known cube-root-easy separation family as a structural control, outside
claims about hard factoring performance. A reduction in levels or tree nodes
is not the success criterion.
