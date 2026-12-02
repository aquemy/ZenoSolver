# Count-first comparator supplement

This supplement is fixed after the original three-method exhaustive correctness
run, before inspection of any complete-search timing results and before
implementation of the additional comparator. It strengthens the protocol in section 8 of
[factoring-convex-closure-barrier.md](factoring-convex-closure-barrier.md).

An independent implementation review identified a possible attribution problem:
`lazy_rank_four` computes moments even when a cheap count would reveal at most
four candidates. Peeling counts first. A timing advantage could therefore come
partly from the order of cheap tests rather than from additional closures.

Retain the original `legacy_rank`, `lazy_rank_four`, and `peel_two` algorithms.
Add a fourth, `count_first_rank_four`, using the same lazy interval traversal,
complete-cover checker and rank-plus-four closure condition as `lazy_rank_four`.
It first counts candidates. If there are at most four, it enumerates them using
exact rank selection and uses the exception-point certificate. Otherwise it
computes moments and attempts the same rank closure. This comparator can be
slower on small collinear panels because point selection and line recovery have
different costs; no runtime dominance is presumed.

Extend the exhaustive N=2..1024 and original fifteen-input cohort checks to the
fourth method, requiring exact factor/negative-cover verification. The two
rank-plus-four variants must have identical visited node counts; peeling must
visit no more nodes than either. Include mutation controls for the new mode.

Use the original fifteen integers, timeout, full-cost definition and five
repetitions in a separate follow-up cycling all four methods. No complete-search
timing result had been inspected when this amendment was selected. Preserve the
original three-method timing run separately, as well as every method, query and
raw repetition in the follow-up, including failures; do not select a winner's test order or threshold afterwards. Report
both rank-plus-four schedules rather than treating the added comparator as
universally stronger.

**Chronology correction and protocol amendment:** the original three-method
timing process started concurrently with preparing this supplement, before the
implementing agent received its committed notification. The initial supplement
therefore incorrectly stated that no timing run had started. No timing results
were inspected before the amendment or the fourth implementation. Retain the
original three-method run, then perform a separate four-method rotation. This
is a review-driven follow-up on the same inputs, not an unchanged original
protocol or an independent new input cohort. No input generation, degree,
refinement policy or timeout changes.
