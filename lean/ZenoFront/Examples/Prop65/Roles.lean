/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Bounds.RoleBound
public import ZenoFront.Examples.Prop65.Search

/-!
# Proposition 5.7: the role-load bound at level 73 is 14

On the instance of Proposition 5.7, the cheapest role configuration with every role load at most 73
costs 14 (`Prop65.cheapest_roleConfig`): a configuration of cost 14 (`Prop65.cfg14`), and the
`roles` bound at level 73, computed in the kernel (`Prop65.rolesBound_73`).
-/

@[expose] public section

namespace ZenoFront

namespace Prop65

/-- A role configuration of cost 14 with every role load at most 72: plane 1 crosses at city 1
and picks up three passengers at city 2 (load `6 + 3 · 22 = 72`); the three other planes cross at
city 2 and drop one passenger there (load `30 + 38 = 68`). -/
def cfg14 : RoleConfig 2 4 where
  drop := ![0, {1}, {1}, {1}]
  pick := ![{1, 1, 1}, 0, 0, 0]
  cross := ![{0}, {1}, {1}, {1}]
  odd_card_cross := by decide
  sum_drop_eq_sum_pick := by decide

theorem cfg14_size : size cfg14.groups = 10 := by decide

theorem cfg14_cost : totalCost c cfg14.groups = 14 := by decide

theorem cfg14_load (dc : Fin 2 → Fin 2 → ℕ) : ∀ k, cfg14.roleLoad ⟨d, db, dc⟩ k ≤ 72 := by
  have h : ∀ k, cfg14.roleLoad ⟨d, db, fun _ _ => 0⟩ k ≤ 72 := by decide
  exact h

set_option maxRecDepth 100000 in
/-- The `roles` bound at level 73, computed in the kernel. -/
theorem rolesBound_73 : rolesBoundAt 4 10 73 (roleLayers d db c 73 10)
    (oneplaneTable (fillW d db) c (4 * 73) 10) 73 = 14 := by
  decide +kernel

/-- **The cheapest role configuration with every role load at most 73 costs 14** (with
passenger count 7, that is `2t − p = 10` landings). -/
theorem cheapest_roleConfig (dc : Fin 2 → Fin 2 → ℕ) :
    (∃ cfg : RoleConfig 2 4, size cfg.groups = 10 ∧ totalCost c cfg.groups = 14 ∧
        ∀ k, cfg.roleLoad ⟨d, db, dc⟩ k ≤ 73) ∧
      ∀ cfg : RoleConfig 2 4, size cfg.groups = 10 → (∀ k, cfg.roleLoad ⟨d, db, dc⟩ k ≤ 73) →
        14 ≤ totalCost c cfg.groups := by
  refine ⟨⟨cfg14, cfg14_size, cfg14_cost, fun k => (cfg14_load dc k).trans (by decide)⟩,
    fun cfg hsize hload => ?_⟩
  have h := rolesBoundAt_le_totalCost d db c dc (Tmax := 73) cfg hsize hload
  rw [rolesBound_73] at h
  exact_mod_cast h

end Prop65

end ZenoFront
