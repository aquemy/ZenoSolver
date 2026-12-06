/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.ZeroDuration

/-!
# An instance where every way is a shortest route and (AΔ) fails

The proof of Theorem 5.24(b) of the note (thread paper: 3.2(b)) uses the triangle inequality only
through `Network.WayShortest`: the ways of the configurations are shortest routes. With a symmetric
central table this is (AΔ) (`Network.WayShortest.aTri_of_symm`). With a central table that is not
symmetric it is weaker: it does not constrain the flights into `C_I` and out of `C_G`. This file
gives a network that satisfies it, violates (AΔ) and violates the hub triangles (T), so that the
hypothesis is not between (T) and (AΔ).

The network has two cities, `d = (3, 1)`, `d̄ = (2, 2)`, and central flights of duration `1`
from the first city to the second and `2` back. The flight from the first city to `C_I` lasts
`3`, and the route through the second city lasts `2`.
-/

@[expose] public section

namespace ZenoFront.ThreadExamples

/-- `Network.WayShortest` from the finitely many flights of a network and a table of bounds. -/
theorem wayShortest_of_forall_mem {n : ℕ} {N : Network n} (ψ : Loc n → Loc n → ℕ)
    (hstep : ∀ b ∈ allLocs n, ∀ x ∈ allLocs n, ∀ y ∈ allLocs n,
      ∀ δ ∈ (N.duration x y).toList, ψ b x ≤ δ + ψ b y)
    (hself : ∀ b ∈ allLocs n, ψ b b = 0)
    (hdir : ∀ a ∈ allLocs n, ∀ b ∈ allLocs n, a ≠ .cg → b ≠ .ci →
      ∀ u ∈ (N.duration a b).toList, u ≤ ψ b a) : N.WayShortest :=
  Network.wayShortest_of_potential ψ
    (fun b x y δ h => hstep b (mem_allLocs b) x (mem_allLocs x) y (mem_allLocs y) δ (by simp [h]))
    (fun b => hself b (mem_allLocs b))
    (fun a b u ha hb h => hdir a (mem_allLocs a) b (mem_allLocs b) ha hb u (by simp [h]))

namespace AsymWays

/-- Two cities, `d = (3, 1)`, `d̄ = (2, 2)`; the flight from the first city to the second lasts
`1` and the flight back lasts `2`. -/
def net : Network 2 :=
  ⟨ofList [3, 1], ofList [2, 2], fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 2
    else 0⟩

/-- The rank of a location in the tables. -/
def idx : Loc 2 → ℕ
  | .ci => 0
  | .city i => i.val + 1
  | .cg => 3

/-- The durations of the shortest routes: `dist b a` from `a` to `b`. -/
def dist (b a : Loc 2) : ℕ :=
  (([[0, 2, 1, 3], [3, 0, 2, 2], [1, 1, 0, 2], [3, 2, 2, 0]] : List (List ℕ)).getD (idx b)
    []).getD (idx a) 0

/-- **Every way is a shortest route** in this network. -/
theorem net_wayShortest : net.WayShortest :=
  wayShortest_of_forall_mem dist (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem net_positive : net.Positive := positive_of_forall_mem (by decide +kernel)

/-- (AΔ) fails: the flight from the first city to `C_I` lasts `3`, and `1 + 1` through the
second city. -/
theorem net_not_aTri : ¬net.ATri := fun h =>
  absurd (h (.city 0) (.city 1) .ci (by decide) 3 1 1 rfl rfl rfl) (by decide)

/-- The hub triangles (T) fail too. -/
theorem net_not_aTriHub2 : ¬net.ATriHub2 := fun h => absurd (h.1 0 1).2 (by decide)

/-- **Corollary 5.25 (thread paper: 3.3) applies to this network**, which (AΔ) excludes: for every
`p` and `r` the Pareto front of the feasible plans with `p` planes and `p + r` passengers is the
computed front of the thread configurations. -/
theorem isParetoFront_achievable (c : Fin 2 → ℕ) (p r : ℕ) :
    IsParetoFront (achievable net c (p + r) p) (threadFront net c p r) :=
  isParetoFront_achievable_threadFront_of_wayShortest net_wayShortest net_positive.zeroAcyclic c

end AsymWays

end ZenoFront.ThreadExamples
