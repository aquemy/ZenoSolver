/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Examples.Greedy
public import ZenoFront.Examples.Ex413
public import ZenoFront.Examples.Prop65
public import ZenoFront.Examples.Ex611
public import ZenoFront.Examples.PropI
public import ZenoFront.Examples.Shuttle

/-!
# The counterexamples of the theory note, checked by the kernel

Concrete refutations of claims of the 2015 and 2023 papers, and of the hypotheses of the note's
own theorems. Every computation is done by the Lean **kernel** (`decide +kernel`): no compiled
code and no `native_decide`.

This file only imports the examples, one file each in `Examples/`. No file of the theory and
neither executable imports them.

* `Examples/Greedy.lean` (`ZenoFront.Greedy`): Proposition 4.8, the per-PPP greedy of both papers
  is not exact. The file also says how the steps the papers leave open are read.
* `Examples/Ex413.lean` (`ZenoFront.Ex413`): Example 4.7, the triangles through a hub cannot be
  dropped.
* `Examples/Prop65.lean` (`ZenoFront.Prop65`): Proposition 5.7, harmful waiting.
* `Examples/Ex611.lean` (`ZenoFront.Ex611`): Example 5.9, the reduction of arXiv §2.4 misses the
  front.
* `Examples/PropI.lean` (`ZenoFront.PropI`): Example 4.6, Proposition I holds only in the front
  sense.
* `Examples/Shuttle.lean` (`ZenoFront.Shuttle`): Example 5.10, the shuttle construction of arXiv
  §3.3 misses the front; the work bound and the price bound on its instance; and the control for
  Theorem 5.12 (the instance is not aligned, and no scheduled configuration dominates its plan).

## Main results

* `ZenoFront.Greedy.evocop_misses_lpt`, `ZenoFront.Greedy.arxiv_misses_lpt`: neither greedy reaches
  the front point `(260, 60)` of the `lpt` instance.
* `ZenoFront.Greedy.arxiv_misses_p3First`: the arXiv greedy does not reach the front point
  `(42, 12)` of the `p3First` instance; `ZenoFront.Greedy.evocop_reaches_p3First`: EvoCOP's does.
* `ZenoFront.Ex413.plan_feasible`, `ZenoFront.Ex413.not_admissible_le`,
  `ZenoFront.Ex413.not_isParetoFront`: Example 4.7.
* `ZenoFront.Prop65.prop65`, `ZenoFront.Prop65.harmful_waiting`: Proposition 5.7.
* `ZenoFront.Ex611.reduced_front`, `ZenoFront.Ex611.fronts_differ`: Example 5.9.
* `ZenoFront.PropI.plan9_pareto`: a Pareto-optimal plan with more than `2t − p` landings.
* `ZenoFront.Shuttle.shuttle_misses`: Example 5.10.
* `ZenoFront.Shuttle.fastest_makespan`: the fastest makespan of the instance of Example 5.10 is 8,
  by the work bound (Proposition 3.7).
* `ZenoFront.Shuttle.cost_ge_of_makespan_le`, `ZenoFront.Shuttle.front_point`: on that instance,
  every plan of makespan at most 9 costs at least 15, by the price bound (Proposition 3.8), and
  `(15, 8)` is a point of the front.
* `ZenoFront.Shuttle.net_not_aligned`, `ZenoFront.Shuttle.lt_tmpl`,
  `ZenoFront.Shuttle.not_schedDominated`: the instance of Example 5.10 is not aligned, and the
  conclusion of Theorem 5.12 fails on it.
-/
