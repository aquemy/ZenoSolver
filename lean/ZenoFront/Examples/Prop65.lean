/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Extensions.Graph
public import ZenoFront.Scheduled.DominationAll
public import ZenoFront.Aligned.TwoPlanes
public import ZenoFront.Examples.Prop65.Roles
public import ZenoFront.Examples.Prop65.SearchOpts
public import ZenoFront.Examples.Prop65.Search0
public import ZenoFront.Examples.Prop65.Search29
public import ZenoFront.Examples.Prop65.Search58

/-!
# Proposition 5.7: harmful waiting

On `d = (3, 19)`, `d̄ = (3, 11)`, `c = (5, 1)`, `t = 7`, `p = 4`, the cheapest role configuration
with every role load at most 73 costs 14 (`Prop65.cheapest_roleConfig`, through the `roles` bound).
Yet no feasible plan of makespan at most 73 costs less than 18, for every table of central flights
satisfying (A1-NS) (`Prop65.cost_ge_of_makespan_le`). The proof is Theorem 5.3 and the exhaustive
search of a `search` gap (`SearchData.closed_sound`). The kernel decides that search in eight
pieces, split by the option of the first plane, so that no declaration needs more than a few
gigabytes. The test certificate `v2-search-prop65.cert` also uses `balanced` gaps, whose bound uses
`Std.HashMap`; the kernel cannot reduce it, and with `search` gaps only the whole certificate
exhausts memory. So only the gap below makespan 74 is proved here, which is all the statement
needs.

The instance and the search are in `Prop65/Search.lean`. The kernel checks are in files that
import only what they need, so that they are built in parallel: the eight pieces of the search in
`Prop65/Search<k>.lean`, the list of its options in `Prop65/SearchOpts.lean`, and the role-load
bound in `Prop65/Roles.lean`.

Every computation is done by the Lean **kernel** (`decide +kernel`): no compiled code and no
`native_decide`. `Counterexamples.lean` lists the examples.

## Main results

* `ZenoFront.Prop65.prop65`, `ZenoFront.Prop65.harmful_waiting`: Proposition 5.7.
* `ZenoFront.Prop65.front_ne_loadPoints`: the front is not the Pareto set of
  `(c(cfg), max_k λ_k)` over the role configurations.
-/

@[expose] public section

namespace ZenoFront

namespace Prop65

/-- Without central flights, (A1-NS) holds: in the Lean model, whose table of central flights is
complete, every central flight at least as long as the detour through a hub, for instance of
duration 100. -/
theorem a1ns_of_long : (⟨d, db, fun _ _ => 100⟩ : Network 2).A1NS := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- **The search is closed**: no valid scheduled configuration of cost below 18 has a closed form
(the template makespan of Lemma 5.5) at most 73. -/
theorem search73_closed : search73.closed = true := by
  rw [search73_closed_eq, opts73_eq]
  exact all_drop_of_take _ _ 0 4 search73_0 <| all_drop_of_take _ _ 4 1 search73_4 <|
    all_drop_of_take _ _ 5 24 search73_5 <| all_drop_of_take _ _ 29 1 search73_29 <|
    all_drop_of_take _ _ 30 28 search73_30 <| all_drop_of_take _ _ 58 24 search73_58 <|
    all_drop_of_take _ _ 82 1 search73_82 search73_83

/-- **Every valid scheduled configuration of cost below 18 waits harmfully**: whatever its orders
and link matching, its template makespan exceeds 73. -/
theorem tmpl_gt_of_cost_lt (S : Sched 2 4) (hS : S.Valid) (hsize : S.size = 10)
    (hcost : S.cost c < 18) : 73 < S.tmpl d db :=
  SearchData.closed_sound search73 search73_closed S hS hsize
    (show ((S.cost c : ℕ) : WithTop ℕ) < ((18 : ℕ) : WithTop ℕ) by exact_mod_cast hcost)

/-- **No plan of makespan at most 73 costs less than 18**, for every table of central flights
satisfying (A1-NS): Theorem 5.3 turns the plan into a valid scheduled configuration, of cost at
most the plan's and closed form at most its makespan. -/
theorem cost_ge_of_makespan_le (dc : Fin 2 → Fin 2 → ℕ) (hA : (⟨d, db, dc⟩ : Network 2).A1NS)
    {P : Plan 2 7 4} (hP : Feasible ⟨d, db, dc⟩ P) (hM : planMakespan P ≤ 73) :
    18 ≤ planCost c P := by
  obtain ⟨S, hS, hsize, -, hcost', htmpl⟩ := schedulableDomination_all (by decide) hA hP
  have hcost := hcost' c
  by_contra hlt
  have := tmpl_gt_of_cost_lt S hS hsize (by omega)
  change S.tmpl d db ≤ planMakespan P at htmpl
  omega

/-- The same without central flights: the plans of the clique instance are plans of the network
whose central flights last 100, which satisfies (A1-NS). -/
theorem cost_ge_of_makespan_le_noCentral {P : Plan 2 7 4}
    (hP : GFeasible (cliqueGraph d db) P) (hM : planMakespan P ≤ 73) :
    18 ≤ planCost c P :=
  cost_ge_of_makespan_le _ a1ns_of_long (hP.feasible_of_clique _) hM

/-- **Proposition 5.7.** On `d = (3, 19)`, `d̄ = (3, 11)`, `c = (5, 1)`, `t = 7`, `p = 4`, with
central flights satisfying (A1-NS), the cheapest role configuration with `2t − p = 10` landings and
every role load at most 73 costs 14, and no feasible plan of makespan at most 73 costs less than
18. -/
theorem prop65 (dc : Fin 2 → Fin 2 → ℕ) (hA : (⟨d, db, dc⟩ : Network 2).A1NS) :
    (∃ cfg : RoleConfig 2 4, size cfg.groups = 10 ∧ totalCost c cfg.groups = 14 ∧
        ∀ k, cfg.roleLoad ⟨d, db, dc⟩ k ≤ 73) ∧
      (∀ cfg : RoleConfig 2 4, size cfg.groups = 10 → (∀ k, cfg.roleLoad ⟨d, db, dc⟩ k ≤ 73) →
        14 ≤ totalCost c cfg.groups) ∧
      ∀ x ∈ achievable ⟨d, db, dc⟩ c 7 4, x.2 ≤ 73 → 18 ≤ x.1 :=
  ⟨(cheapest_roleConfig dc).1, (cheapest_roleConfig dc).2,
    fun _ ⟨_, hP, hx⟩ hM => by subst hx; exact cost_ge_of_makespan_le dc hA hP hM⟩

/-- **No harmful waiting is false** (Proposition 5.7 of the note). The configuration `cfg14` has
role loads at most 72, but every valid scheduled configuration of its cost waits: whatever the
orders and the matching, its template makespan exceeds 73. In front form: some role configuration
has cost 14 and role loads at most 73, but no feasible plan has cost at most 14 and makespan at
most 73, so the front is not the Pareto set of (cost, largest role load). -/
theorem harmful_waiting (dc : Fin 2 → Fin 2 → ℕ) (hA : (⟨d, db, dc⟩ : Network 2).A1NS) :
    (∀ k, cfg14.roleLoad ⟨d, db, dc⟩ k ≤ 72) ∧
      (∀ S : Sched 2 4, S.Valid → S.size = 10 → S.cost c ≤ 14 → 73 < S.tmpl d db) ∧
      (∃ cfg : RoleConfig 2 4, size cfg.groups = 10 ∧ totalCost c cfg.groups ≤ 14 ∧
        ∀ k, cfg.roleLoad ⟨d, db, dc⟩ k ≤ 73) ∧
      ¬ ∃ x ∈ achievable ⟨d, db, dc⟩ c 7 4, x.1 ≤ 14 ∧ x.2 ≤ 73 :=
  ⟨cfg14_load dc, fun S hS hsize hcost => tmpl_gt_of_cost_lt S hS hsize (by omega),
    ⟨cfg14, cfg14_size, cfg14_cost.le, fun k => (cfg14_load dc k).trans (by decide)⟩,
    fun ⟨x, hx, h₁, h₂⟩ => absurd ((prop65 dc hA).2.2 x hx h₂) (by omega)⟩

/-- **The front-level form fails** (Proposition 5.7): for every central table satisfying
(A1-NS), the Pareto front of the feasible plans is not the Pareto set of the points
`(c(cfg), max_k λ_k(cfg))` of the role configurations with `2t − p = 10` landings. A minimal such
point below that of `cfg14` has cost at most 14 and largest role load at most 72, and no feasible
plan has cost at most 14 and makespan at most 73. -/
theorem front_ne_loadPoints (dc : Fin 2 → Fin 2 → ℕ) (hA : (⟨d, db, dc⟩ : Network 2).A1NS) :
    ¬ ∀ x, Minimal (· ∈ achievable ⟨d, db, dc⟩ c 7 4) x ↔
      Minimal (· ∈ loadPoints ⟨d, db, dc⟩ c 7 4) x := by
  intro h
  have hmem : (totalCost c cfg14.groups, cfg14.maxRoleLoad ⟨d, db, dc⟩) ∈
      loadPoints ⟨d, db, dc⟩ c 7 4 := ⟨cfg14, cfg14_size, rfl⟩
  obtain ⟨y, hy, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE _).exists_le_minimal hmem
  have h₁ : y.1 ≤ 14 := (Prod.le_def.mp hy).1.trans cfg14_cost.le
  have hload : cfg14.maxRoleLoad ⟨d, db, dc⟩ ≤ 73 :=
    Finset.sup_le fun k _ => (cfg14_load dc k).trans (by decide)
  have h₂ : y.2 ≤ 73 := (Prod.le_def.mp hy).2.trans hload
  exact (harmful_waiting dc hA).2.2.2 ⟨y, ((h y).mpr hmin).prop, h₁, h₂⟩

end Prop65

end ZenoFront
