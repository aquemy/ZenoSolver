/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.Checker

/-!
# Example 4.6: Proposition I holds only in the front sense

Both papers' Proposition I says that Pareto-optimal plans land exactly `2t − p` times. On `n = 1`,
`d₁ = 1`, `c₁ = 0`, `t = 5`, `p = 3`, the front is `{(0, 6)}` (`PropI.front`), and a feasible plan
with 9 central landings, more than `2t − p = 7`, attains it (`PropI.plan9_pareto`).

Every computation is done by the Lean **kernel** (`decide +kernel`): no compiled code and no
`native_decide`. `Counterexamples.lean` lists the examples.

## Main results

* `ZenoFront.PropI.plan9_pareto`: a Pareto-optimal plan with more than `2t − p` landings.
-/

@[expose] public section

namespace ZenoFront

namespace PropI

/-- The certificate of `n = 1`, `d₁ = 1`, `c₁ = 0`, `t = 5`, `p = 3`, as written by
`zeno front --certificate`: one point, `(0, 6)`, with groups of 1, 3 and 3 landings. -/
def cert : Cert where
  n := 1
  t := 5
  p := 3
  d := ![1]
  dbar := ![1]
  c := ![0]
  assumptions := ["S"]
  front := [(0, 6)]
  plans := [
    ![[⟨.ci, .city 0, 0, 1, some 0⟩, ⟨.city 0, .cg, 1, 2, some 0⟩],
      [⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .cg, 1, 2, some 1⟩,
        ⟨.cg, .city 0, 2, 3, none⟩, ⟨.city 0, .ci, 3, 4, none⟩,
        ⟨.ci, .city 0, 4, 5, some 2⟩, ⟨.city 0, .cg, 5, 6, some 2⟩],
      [⟨.ci, .city 0, 0, 1, some 3⟩, ⟨.city 0, .cg, 1, 2, some 3⟩,
        ⟨.cg, .city 0, 2, 3, none⟩, ⟨.city 0, .ci, 3, 4, none⟩,
        ⟨.ci, .city 0, 4, 5, some 4⟩, ⟨.city 0, .cg, 5, 6, some 4⟩]]]
  gaps := []

set_option maxRecDepth 100000 in
/-- The kernel accepts the certificate. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- **The front is `{(0, 6)}`**, for every central flight duration (here a flight from the city
to itself). -/
theorem front (dc : Fin 1 → Fin 1 → ℕ) :
    IsParetoFront (achievable ⟨![1], ![1], dc⟩ ![0] 5 3) [(0, 6)] :=
  cert.check_sound_relaxed cert_check (by decide) dc

/-- The number of central landings of a plan. -/
def centralLandings {n t p : ℕ} (P : Plan n t p) : ℕ :=
  ((allLegs P).filter fun ℓ => !ℓ.dst.isHub).length

/-- The plan of the certificate, in which the plane with one landing also flies a crossing pair
`Ā, A`, empty, within its slack. -/
def plan9 : Plan 1 5 3 :=
  ![[⟨.ci, .city 0, 0, 1, some 0⟩, ⟨.city 0, .cg, 1, 2, some 0⟩,
      ⟨.cg, .city 0, 2, 3, none⟩, ⟨.city 0, .ci, 3, 4, none⟩,
      ⟨.ci, .city 0, 4, 5, none⟩, ⟨.city 0, .cg, 5, 6, none⟩],
    [⟨.ci, .city 0, 0, 1, some 1⟩, ⟨.city 0, .cg, 1, 2, some 1⟩,
      ⟨.cg, .city 0, 2, 3, none⟩, ⟨.city 0, .ci, 3, 4, none⟩,
      ⟨.ci, .city 0, 4, 5, some 2⟩, ⟨.city 0, .cg, 5, 6, some 2⟩],
    [⟨.ci, .city 0, 0, 1, some 3⟩, ⟨.city 0, .cg, 1, 2, some 3⟩,
      ⟨.cg, .city 0, 2, 3, none⟩, ⟨.city 0, .ci, 3, 4, none⟩,
      ⟨.ci, .city 0, 4, 5, some 4⟩, ⟨.city 0, .cg, 5, 6, some 4⟩]]

/-- **A Pareto-optimal plan with more than `2t − p` landings.** For `n = 1`, `d₁ = 1`, `c₁ = 0`,
`t = 5`, `p = 3` and every central flight duration, the plan `plan9` is feasible, lands 9 times in
central cities, more than `2t − p = 7`, and attains the point `(0, 6)`, which is Pareto-optimal.
So the papers' Proposition I (Pareto-optimal plans land exactly `2t − p` times) holds only in the
front sense: every front point is attained with `2t − p` landings, not only with them. -/
theorem plan9_pareto (dc : Fin 1 → Fin 1 → ℕ) :
    Feasible ⟨![1], ![1], dc⟩ plan9 ∧ planCost ![0] plan9 = 0 ∧ planMakespan plan9 = 6 ∧
      centralLandings plan9 = 9 ∧ 2 * 5 - 3 < centralLandings plan9 ∧
      Minimal (· ∈ achievable ⟨![1], ![1], dc⟩ ![0] 5 3) (0, 6) :=
  ⟨planOK_feasible dc (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ((front dc).mem_iff_minimal _).mp (by decide)⟩

end PropI

end ZenoFront
