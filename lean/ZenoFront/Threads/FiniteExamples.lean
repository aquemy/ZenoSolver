/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Finite
public import ZenoFront.Threads.Examples

/-!
# Makespans and a whole front computed by the kernel

The makespan of a thread configuration is computed by the Bellman–Ford iteration of
`Threads/Precedence.lean`, and the front of the family by the list of `Threads/Finite.lean`.
Here the kernel evaluates both.

* The makespans of the two configurations of `Threads/Examples.lean` are `8` and `22`: no
  timetable of them arrives earlier than the ones given there.
* On the instance of Example 5.10 of the note (two crossed cities), the kernel lists the `224`
  configurations for one plane and one route, computes the makespan of each, and returns the
  front `[(3, 12)]`. With Corollary 5.25 (thread paper: 3.3) this is the front of all feasible plans
  with one plane and two passengers.

For two planes and one route the list has `1728` configurations and the front is
`[(4, 10), (15, 8)]` (`#eval threadFront net c 2 1`). The kernel confirms it by `decide +kernel`
in about 95 s, with 21 GB of memory, so that check is not part of the library.
-/

@[expose] public section

namespace ZenoFront.ThreadExamples

namespace Shuttle

theorem config_makespanLP : config.makespanLP net = (8 : ℕ) := by decide +kernel

/-- The makespan of the configuration of Example 5.10 is `8`, as a longest walk. -/
theorem config_makespan : config.makespan net = (8 : ℕ) :=
  config_valid.makespan_eq_makespanLP.trans config_makespanLP

set_option maxRecDepth 1000000 in
/-- The front of the `224` thread configurations for one plane and one route, evaluated by the
kernel. -/
theorem threadFront_one : threadFront net c 1 1 = [(3, 12)] := by decide +kernel

/-- **The front of Example 5.10 with one plane and two passengers**, obtained from the family
of thread configurations. -/
theorem isParetoFront_one : IsParetoFront (achievable net c (1 + 1) 1) [(3, 12)] :=
  threadFront_one ▸ isParetoFront_achievable_threadFront net_aTri net_positive c

end Shuttle

namespace TwoThreads

theorem config_makespanLP : config.makespanLP net = (22 : ℕ) := by decide +kernel

/-- The makespan of the configuration of Example 2.2 is `22`, as a longest walk. -/
theorem config_makespan : config.makespan net = (22 : ℕ) :=
  config_valid.makespan_eq_makespanLP.trans config_makespanLP

end TwoThreads

end ZenoFront.ThreadExamples
