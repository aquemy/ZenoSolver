/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Count
public import ZenoFront.Examples.GraphFronts

/-!
# Sizes of the lists of thread configurations, decided by the kernel

The length of the list of the thread configurations is `ThreadConfig.numConfigs n p r`
(`Threads/Count.lean`), a sum over the lists of routes that is computed without the list. Here
the kernel evaluates it for a few small cases, so that these sizes are theorems: `224` and
`1728` configurations for two cities, one route and one or two planes, `433152` for two cities,
one plane and two routes (a list that the kernel could not build), `38070` for three cities.

On the path of Example 5.9 of the note there is one return route and one simple path between
two locations, and the bound of `GThreadConfig.length_enum_le` is the length of the list.

Larger values are evaluations of the compiled code (`#eval ThreadConfig.numConfigs n p r`),
given in the note with that label.
-/

@[expose] public section

namespace ZenoFront

namespace ThreadCounts

open ThreadConfig

theorem numRoutes_two : numRoutes 2 = 4 := by decide +kernel

theorem numRoutes_three : numRoutes 3 = 15 := by decide +kernel

theorem numRoutes_four : numRoutes 4 = 64 := by decide +kernel

/-- Two cities, one plane, one route: `224` configurations. -/
theorem length_enum_211 : (enum 2 1 1).length = 224 :=
  (length_enum 2 1 1).trans (by decide +kernel)

/-- Two cities, two planes, one route: `1728` configurations. -/
theorem length_enum_221 : (enum 2 2 1).length = 1728 :=
  (length_enum 2 2 1).trans (by decide +kernel)

/-- Two cities, one plane, two routes: `433152` configurations. -/
theorem length_enum_212 : (enum 2 1 2).length = 433152 :=
  (length_enum 2 1 2).trans (by decide +kernel)

/-- Three cities, one plane, one route: `38070` configurations. -/
theorem length_enum_311 : (enum 3 1 1).length = 38070 :=
  (length_enum 3 1 1).trans (by decide +kernel)

/-- The bound for two cities, one plane and one route is `384`. -/
theorem bound_211 : numRoutes 2 ^ 1 * configCount 2 1 (1 * (2 + 1)) = 384 := by decide +kernel

namespace Path

open Ex611 GThreadConfig

/-- The path has one simple path between two locations. -/
theorem maxWays_eq : maxWays U = 1 := by decide +kernel

/-- The path has one return route. -/
theorem length_routeLists : (routeLists U).length = 1 := by decide +kernel

/-- **On the path the counting bound is attained**: for one route and one, two and three planes
it is `6`, `24` and `60`, the lengths of the lists. -/
theorem bound_eq :
    (List.range 3).map (fun p =>
      (routeLists U).length ^ 1 * configCount (maxWays U) (p + 1) (1 * (2 + 1))) = [6, 24, 60] := by
  decide +kernel

end Path

end ThreadCounts

end ZenoFront
