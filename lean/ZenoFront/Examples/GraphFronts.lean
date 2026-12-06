/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphFinite
public import ZenoFront.Examples.GraphThreads

/-!
# Whole fronts of flight graphs, computed by the kernel

The front of a flight graph for `p` planes and `p + r` passengers is the list `gThreadFront` of
`Threads/GraphFinite.lean`. Here the kernel lists the thread configurations on three small
graphs, computes the makespan of each by the Bellman–Ford iteration, and returns the front; the
theorem on flight graphs then gives the front of all the feasible plans.

* `GraphThreads.Path`: the path `C_I – a – b – C_G` of Example 5.9 of the note. It has one
  return route, `C_G → b → a → C_I`, and one simple path between two locations, so the list has
  `6`, `24` and `60` configurations for one, two and three planes and one route. The fronts are
  `[(6, 12)]`, `[(8, 8)]` and `[(10, 8)]`: the point `(8, 8)` of Example 5.9 is the whole front
  for two planes and three passengers.
* `GraphThreads.HubFlight`: the graph of Example 4.5 of `doc/theory/general-graphs.md`, with a
  flight between the hubs. Two return routes, `16` and `96` configurations, fronts of four
  points.
* `GraphThreads.OneWay`: a directed graph, in which no flight has a return flight, with the
  flight `C_G → C_I`. Two return routes, `4` and `12` configurations, fronts of two points.

What the kernel does not evaluate. The values `[(12, 8)]` for four planes and one route on the
path (`120` configurations) and `[(0, 9), (4, 8), (16, 4), (8, 5)]` for three planes and one
route on the graph with a hub flight (`384` configurations) are given by `#eval gThreadFront …`
only; they are evaluations of the compiled code, not theorems. With two routes the list of the
path has `720` configurations for one plane and `5040` for two
(`#eval (GThreadConfig.enum U 1 2).length`). For one plane `#eval gThreadFront U c 1 2` returns
`[(10, 20)]` after about five minutes; it was not run for two planes, and the kernel was not
asked for either. The time goes into the table of `Threads/LongestPath.lean`, a function that
is recomputed at every call, so that the cost grows exponentially with the number of rounds,
the number of arcs of the precedence graph (`11` here, against `7` for two planes and one
route).
-/

@[expose] public section

namespace ZenoFront

namespace GraphThreads

namespace Path

open Ex611

theorem length_enum_one : (GThreadConfig.enum U 1 1).length = 6 := by decide +kernel

theorem length_enum_two : (GThreadConfig.enum U 2 1).length = 24 := by decide +kernel

theorem length_enum_three : (GThreadConfig.enum U 3 1).length = 60 := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `6` thread configurations on the path for one plane and one route,
evaluated by the kernel. -/
theorem gThreadFront_one : gThreadFront U c 1 1 = [(6, 12)] := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `24` thread configurations on the path for two planes and one route,
evaluated by the kernel. -/
theorem gThreadFront_two : gThreadFront U c 2 1 = [(8, 8)] := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `60` thread configurations on the path for three planes and one route,
evaluated by the kernel. -/
theorem gThreadFront_three : gThreadFront U c 3 1 = [(10, 8)] := by decide +kernel

/-- **The front of the path of Example 5.9 with one plane and two passengers.** -/
theorem isParetoFront_one : IsParetoFront (gAchievable U c (1 + 1) 1) [(6, 12)] :=
  gThreadFront_one ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

/-- **The front of the path of Example 5.9 with two planes and three passengers** is the point
`(8, 8)` of the example. -/
theorem isParetoFront_two : IsParetoFront (gAchievable U c (2 + 1) 2) [(8, 8)] :=
  gThreadFront_two ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

/-- **The front of the path of Example 5.9 with three planes and four passengers.** -/
theorem isParetoFront_three : IsParetoFront (gAchievable U c (3 + 1) 3) [(10, 8)] :=
  gThreadFront_three ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

end Path

namespace HubFlight

theorem length_enum_one : (GThreadConfig.enum U 1 1).length = 16 := by decide +kernel

theorem length_enum_two : (GThreadConfig.enum U 2 1).length = 96 := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `16` thread configurations for one plane and one route on the graph with a
flight between the hubs, evaluated by the kernel. -/
theorem gThreadFront_one : gThreadFront U c 1 1 = [(0, 9), (4, 8), (12, 6), (8, 7)] := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `96` thread configurations for two planes and one route, evaluated by the
kernel. -/
theorem gThreadFront_two : gThreadFront U c 2 1 = [(0, 9), (4, 8), (16, 4), (8, 5)] := by
  decide +kernel

/-- **The front of the graph with a flight between the hubs, one plane and two passengers.** -/
theorem isParetoFront_one :
    IsParetoFront (gAchievable U c (1 + 1) 1) [(0, 9), (4, 8), (12, 6), (8, 7)] :=
  gThreadFront_one ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

/-- **The front of the graph with a flight between the hubs, two planes and three
passengers.** -/
theorem isParetoFront_two :
    IsParetoFront (gAchievable U c (2 + 1) 2) [(0, 9), (4, 8), (16, 4), (8, 5)] :=
  gThreadFront_two ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

end HubFlight

namespace OneWay

/-- A directed graph on two cities: the flights `C_I → 1` and `C_G → 2 → C_I` of duration `1`,
`1 → C_G` of duration `2`, `2 → 1` of duration `1`, and `C_G → C_I` of duration `4`. No flight
has a return flight. -/
def U : FlightGraph 2 :=
  ⟨fun x y => match x, y with
    | .ci, .city 0 => some 1
    | .city 0, .cg => some 2
    | .cg, .city 1 => some 1
    | .city 1, .ci => some 1
    | .city 1, .city 0 => some 1
    | .cg, .ci => some 4
    | _, _ => none⟩

/-- The landing costs. -/
def c : Fin 2 → ℕ := ![2, 3]

theorem U_positive : U.Positive := positive_of_forall_mem (by decide +kernel)

/-- No flight of the graph has a return flight. -/
theorem U_oneWay : ∀ a ∈ allLocs 2, ∀ b ∈ allLocs 2, (U.dur a b).isSome → U.dur b a = none := by
  decide +kernel

/-- The return routes of the graph: the flight `C_G → C_I`, and `C_G → 2 → C_I`. -/
theorem routeLists_eq : GThreadConfig.routeLists U = [[], [1]] := by decide +kernel

theorem length_enum_one : (GThreadConfig.enum U 1 1).length = 4 := by decide +kernel

theorem length_enum_two : (GThreadConfig.enum U 2 1).length = 12 := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `4` thread configurations for one plane and one route on the directed
graph, evaluated by the kernel. -/
theorem gThreadFront_one : gThreadFront U c 1 1 = [(4, 10), (7, 8)] := by decide +kernel

set_option maxRecDepth 1000000 in
/-- The front of the `12` thread configurations for two planes and one route, evaluated by the
kernel. -/
theorem gThreadFront_two : gThreadFront U c 2 1 = [(6, 10), (9, 8)] := by decide +kernel

/-- **The front of the directed graph with one plane and two passengers.** -/
theorem isParetoFront_one : IsParetoFront (gAchievable U c (1 + 1) 1) [(4, 10), (7, 8)] :=
  gThreadFront_one ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

/-- **The front of the directed graph with two planes and three passengers.** -/
theorem isParetoFront_two : IsParetoFront (gAchievable U c (2 + 1) 2) [(6, 10), (9, 8)] :=
  gThreadFront_two ▸ isParetoFront_gAchievable_gThreadFront_of_positive U_positive c

end OneWay

end GraphThreads

end ZenoFront
