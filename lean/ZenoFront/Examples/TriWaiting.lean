/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Aligned.TwoPlanes
public import ZenoFront.NoHandover.NoHandover
public import ZenoFront.Extensions.Graph

/-!
# Harmful waiting within the triangle inequality (Example 5.20)

**Example 5.20.** Take `n = 2`, `d = (2, 1)`, `d̄ = (3, 1)`, `c = (0, 1)`, `t = 11`, `p = 5`, so
`2t − p = 17` landings. The central table with `d_c(1, 2) = d_c(2, 1) = 3`, `d_c(1, 1) = 4`,
`d_c(2, 2) = 2` satisfies (AΔ), hence (T), and (A1-NS); the instance is aligned and satisfies the
inequalities (AΔ-path) of revision 2 of the note, `|d_x − d̄_x| ≤ min_y (d_y + d̄_y)` (`Φ = 2`).
For every central table satisfying (A1-NS) or (T):

* (a) the cheapest role configuration with 17 landings and every role load at most 14 costs 5
  (`cheapest_roleConfig`; two planes drop off three times in city 1 and cross at city 2, three
  planes cross at city 2 and pick up twice in city 1, every load exactly 14);
* (b) every valid scheduled configuration with 17 landings and cost at most 5 has `M_tmpl > 14`
  (`tmpl_gt_of_cost_le`);
* (c) every feasible plan of makespan at most 14 costs at least 6 (`cost_ge_of_makespan_le`, by
  Theorem 5.3 or Theorem 5.12 and (b));
* (d) a feasible plan has cost 6 and makespan 14 (`mem_achievable_6_14`, the template of
  `sched6`).

So harmful waiting occurs within the triangle inequality, on an aligned instance under (A1-NS) and
(AΔ-path), with five planes; with two it cannot (Corollary 5.19). This is Example 6.1 of the
working paper `doc/theory/flow-configurations.md`.

The proof of (b) is not an enumeration: the search of a `search` gap (`SearchData.closed`) would
visit 31,152,324 tuples of plane options (156 options) here, about three thousand times the 10,139
of Proposition 5.7, whose kernel check already had to be split in eight. It is the counting
argument of the working paper instead.
A landing in city 1 adds 5 to the sum of the role loads (a drop-off and the pick-up it is linked
to weigh `4 + 6`, a crossing `5`), a landing in city 2 adds 2, so the loads of 17 landings sum to
`85 − 3 c(S)` (`sum_load_add_three_mul_cost`, from `Sched.Valid.sum_load_eq`). With cost at most 5
and loads at most 14 on five planes every load is 14 and every plane costs 1, so every plane is a
*dropper* (drop-offs `1, 1, 1` and a crossing at 2) or a *picker* (a crossing at 2 and pick-ups
`1, 1`), two droppers and three pickers by balance. The first pick-up of a picker leaves city 1 at
`14 − 3 − 6 = 5`, so it must collect the first drop-off of a dropper (landed at 2; the second lands
at 6); three pickers, two droppers.

## Main results

* `ZenoFront.Sched.Valid.sum_load_eq`: the role loads of a valid scheduled configuration sum to
  `Σ (d_x + d̄_x)` over its landings (any instance).
* `ZenoFront.TriWaiting.net_ATri`, `net_A1NS`, `net_aligned`, `net_phi`: the hypotheses.
* `ZenoFront.TriWaiting.cheapest_roleConfig`, `tmpl_gt_of_cost_le`, `cost_ge_of_makespan_le`,
  `mem_achievable_6_14`: (a)–(d).
* `ZenoFront.TriWaiting.harmful_waiting`, `ZenoFront.TriWaiting.maxRoleLoad_lt_leastTmpl`: no
  harmful waiting fails, in schedule form.
* `ZenoFront.TriWaiting.front_ne_loadPoints`: `(5, 14)` is a minimal point of `(c(cfg), max_k λ_k)`
  over the role configurations but not of the feasible plans: Corollary 5.19 fails for `p = 5`.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-- **The role loads of a valid scheduled configuration sum to `Σ (d_x + d̄_x)` over its
landings**: by balance the drop-offs and the pick-ups are the same multiset of cities, so
`2 δ(D) + 2 δ̄(P) = (δ + δ̄)(D) + (δ + δ̄)(P)` summed over the planes. Any instance. -/
theorem Sched.Valid.sum_load_eq {S : Sched n p} (hv : S.Valid) (d db : Fin n → ℕ) :
    ∑ k, S.load d db k = ZenoFront.load (fun x => d x + db x) S.landings := by
  have hbal : ∀ f : Fin n → ℕ,
      ∑ k, ((S.drops k).map f).sum = ∑ k, ((S.picks k).map f).sum := fun f => by
    have := congrArg (ZenoFront.load f) hv.sum_drops_eq
    rw [load_sum, load_sum] at this
    simpa only [ZenoFront.load, Multiset.map_coe, Multiset.sum_coe] using this
  have hd := hbal d
  have hdb := hbal db
  unfold ZenoFront.Sched.landings
  rw [load_sum]
  simp only [load_add, load_add_fun, Sched.load, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [ZenoFront.load, Multiset.map_coe, Multiset.sum_coe]
  omega

namespace TriWaiting

/-! ### The instance -/

/-- The durations to `C_I`, `d = (2, 1)`. -/
def d : Fin 2 → ℕ := ![2, 1]

/-- The durations to `C_G`, `d̄ = (3, 1)`. -/
def db : Fin 2 → ℕ := ![3, 1]

/-- The landing costs, `c = (0, 1)`. -/
def c : Fin 2 → ℕ := ![0, 1]

/-- The central table: `d_c(1, 2) = d_c(2, 1) = 3`, `d_c(1, 1) = 4`, `d_c(2, 2) = 2`. -/
def dc : Fin 2 → Fin 2 → ℕ := ![![4, 3], ![3, 2]]

/-- The instance with its central table. -/
def net : Network 2 := ⟨d, db, dc⟩

/-- (AΔ) holds: the triangles through `C_I` and `C_G` with the central flight of duration 3. -/
theorem net_ATri : net.ATri := by
  intro a x b hab τab τax τxb h₁ h₂ h₃
  have key : ∀ a ∈ allLocs 2, ∀ x ∈ allLocs 2, ∀ b ∈ allLocs 2, a ≠ b →
      ∀ u ∈ (net.duration a b).toList, ∀ v ∈ (net.duration a x).toList,
        ∀ w ∈ (net.duration x b).toList, u ≤ v + w := by
    decide +kernel
  exact key a (mem_allLocs a) x (mem_allLocs x) b (mem_allLocs b) hab τab (by simp [h₁]) τax
    (by simp [h₂]) τxb (by simp [h₃])

/-- (T), the hub triangles, holds (it follows from (AΔ)). -/
theorem net_ATriHub2 : net.ATriHub2 := net_ATri.hub2

/-- (A1-NS) holds, the diagonal included: `3 ≥ min(2 + 1, 3 + 1)`, `4 ≥ min(4, 6)`,
`2 ≥ min(2, 2)`. -/
theorem net_A1NS : net.A1NS := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The instance is aligned (for every central table): city 2 is closer to both hubs. -/
theorem aligned (dc' : Fin 2 → Fin 2 → ℕ) : (⟨d, db, dc'⟩ : Network 2).Aligned := by
  have h : ∀ x y : Fin 2, db x ≤ db y ∨ d y ≤ d x := by decide
  exact h

theorem net_aligned : net.Aligned := aligned dc

/-- The inequalities (AΔ-path) of revision 2 of the note, (Φ) of the working paper:
`d_x ≤ d̄_x + d_y + d̄_y` and `d̄_x ≤ d_x + d_y + d̄_y` for all cities `x`, `y`, that is
`|d_x − d̄_x| ≤ Φ = min_y (d_y + d̄_y) = 2`. -/
theorem net_phi : ∀ x y : Fin 2, net.d x ≤ net.dbar x + (net.d y + net.dbar y) ∧
    net.dbar x ≤ net.d x + (net.d y + net.dbar y) := by
  decide

/-- Schedulable domination for every central table satisfying (A1-NS) (Theorem 5.3) or (T)
(Theorem 5.12, the instance being aligned). -/
theorem schedDominated {dc' : Fin 2 → Fin 2 → ℕ}
    (h : (⟨d, db, dc'⟩ : Network 2).A1NS ∨ (⟨d, db, dc'⟩ : Network 2).ATriHub2) :
    SchedDominated ⟨d, db, dc'⟩ 11 5 :=
  h.elim (fun hA => schedDominated_of_A1NS hA (by decide))
    (fun hT => schedDominated_of_aligned hT (aligned dc') (by decide))

/-! ### Counting on two cities -/

theorem load_fin2 (w : Fin 2 → ℕ) (Y : Multiset (Fin 2)) :
    load w Y = w 0 * Y.count 0 + w 1 * Y.count 1 := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    rw [load_cons, ih]
    fin_cases a <;> simp <;> ring

theorem card_fin2 (Y : Multiset (Fin 2)) : Y.card = Y.count 0 + Y.count 1 := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    rw [Multiset.card_cons, ih]
    fin_cases a <;> simp <;> omega

theorem cost_fin2 (w : Fin 2 → ℕ) (Y : Multiset (Fin 2)) :
    ZenoFront.cost w Y = w 0 * Y.count 0 + w 1 * Y.count 1 :=
  load_fin2 w Y

theorem sum_map_fin2 (w : Fin 2 → ℕ) (L : List (Fin 2)) :
    (L.map w).sum = w 0 * L.count 0 + w 1 * L.count 1 := by
  have := load_fin2 w (L : Multiset (Fin 2))
  simpa only [load, Multiset.map_coe, Multiset.sum_coe, Multiset.coe_count] using this

theorem length_fin2 (L : List (Fin 2)) : L.length = L.count 0 + L.count 1 := by
  have := card_fin2 (L : Multiset (Fin 2))
  simpa only [Multiset.coe_card, Multiset.coe_count] using this

theorem eq_replicate_zero {L : List (Fin 2)} (h : L.count 1 = 0) :
    L = List.replicate (L.count 0) 0 := by
  have hlen := length_fin2 L
  rw [List.eq_replicate_iff]
  refine ⟨by omega, fun b hb => ?_⟩
  fin_cases b
  · rfl
  · exact absurd (List.count_pos_iff.mpr hb) (by simp [h])

/-- The loads and the cost of 17 landings: `Σ_k λ_k + 3 c(S) = 85`. -/
theorem sum_load_add_three_mul_cost {S : Sched 2 5} (hv : S.Valid) (hsize : S.size = 17) :
    ∑ k, S.load d db k + 3 * S.cost c = 85 := by
  rw [hv.sum_load_eq, S.cost_eq_cost_landings, cost_fin2, load_fin2]
  have h := card_fin2 S.landings
  rw [← S.size_eq_card_landings, hsize] at h
  simp only [d, db, c, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- The role load of a plane in the counts of its landings. -/
theorem load_counts (S : Sched 2 5) (k : Fin 5) :
    S.load d db k = 4 * (S.drops k).count 0 + 2 * (S.drops k).count 1 +
      6 * (S.picks k).count 0 + 2 * (S.picks k).count 1 + 5 * (S.cross k).count 0 +
        2 * (S.cross k).count 1 := by
  simp only [Sched.load, sum_map_fin2, load_fin2, d, db, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The cost of a plane: its landings in city 2. -/
def planeCost (S : Sched 2 5) (k : Fin 5) : ℕ :=
  ((S.drops k).map c).sum + ((S.picks k).map c).sum + ZenoFront.cost c (S.cross k)

theorem planeCost_eq (S : Sched 2 5) (k : Fin 5) :
    planeCost S k = (S.drops k).count 1 + (S.picks k).count 1 + (S.cross k).count 1 := by
  simp only [planeCost, sum_map_fin2, cost_fin2, c, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem cost_eq_sum_planeCost (S : Sched 2 5) : S.cost c = ∑ k, planeCost S k := rfl

/-! ### (b): every configuration of cost at most 5 waits harmfully -/

/-- With cost at most 5 and every load at most 14, every load is 14 and every plane costs 1. -/
theorem loads_eq_of_cost_le {S : Sched 2 5} (hv : S.Valid) (hsize : S.size = 17)
    (hcost : S.cost c ≤ 5) (hload : ∀ k, S.load d db k ≤ 14) :
    ∀ k, S.load d db k = 14 ∧ planeCost S k = 1 := by
  have hsum := sum_load_add_three_mul_cost hv hsize
  have h14 : ∀ k, S.load d db k = 14 := by
    have hs : ∑ k, S.load d db k = ∑ _k : Fin 5, 14 := by
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have : ∑ k, S.load d db k ≤ ∑ _k : Fin 5, 14 := Finset.sum_le_sum fun k _ => hload k
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    have := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun k => S.load d db k)
      (g := fun _ => 14) fun k _ => hload k).mp hs
    exact fun k => this k (mem_univ k)
  have h1 : ∀ k, 1 ≤ planeCost S k := fun k => by
    have hl := h14 k
    have ho := hv.odd k
    rw [load_counts] at hl
    rw [planeCost_eq]
    rw [card_fin2] at ho
    obtain ⟨m, hm⟩ := ho
    omega
  have hc := cost_eq_sum_planeCost S
  have h1' : ∀ k, planeCost S k = 1 := by
    have hs : ∑ _k : Fin 5, 1 = ∑ k, planeCost S k := by
      have : ∑ _k : Fin 5, 1 ≤ ∑ k, planeCost S k := Finset.sum_le_sum fun k _ => h1 k
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this ⊢
      omega
    have := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun _ => 1)
      (g := fun k => planeCost S k) fun k _ => h1 k).mp hs
    exact fun k => (this k (mem_univ k)).symm
  exact fun k => ⟨h14 k, h1' k⟩

/-- A plane of load 14 and cost 1 is a dropper (drop-offs `1, 1, 1`, no pick-up) or a picker (no
drop-off, pick-ups `1, 1`). Cities are numbered from 0 in Lean. -/
theorem plane_cases {S : Sched 2 5} (hv : S.Valid) (k : Fin 5) (hl : S.load d db k = 14)
    (hc : planeCost S k = 1) :
    (S.drops k = [0, 0, 0] ∧ S.picks k = []) ∨ (S.drops k = [] ∧ S.picks k = [0, 0]) := by
  have ho := hv.odd k
  rw [load_counts] at hl
  rw [planeCost_eq] at hc
  rw [card_fin2] at ho
  obtain ⟨m, hm⟩ := ho
  have hd := eq_replicate_zero (L := S.drops k) (by omega)
  have hp := eq_replicate_zero (L := S.picks k) (by omega)
  have : ((S.drops k).count 0 = 3 ∧ (S.picks k).count 0 = 0) ∨
      ((S.drops k).count 0 = 0 ∧ (S.picks k).count 0 = 2) := by omega
  rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    rw [h₁] at hd
    rw [h₂] at hp
    exact ⟨hd, hp⟩
  · right
    rw [h₁] at hd
    rw [h₂] at hp
    exact ⟨hd, hp⟩

/-- **(b) Every valid scheduled configuration with 17 landings and cost at most 5 waits
harmfully**: whatever its orders and link matching, its closed form `M_tmpl` (the makespan of its
template, Lemma 5.5) exceeds 14. -/
theorem tmpl_gt_of_cost_le (S : Sched 2 5) (hv : S.Valid) (hsize : S.size = 17)
    (hcost : S.cost c ≤ 5) : 14 < S.tmpl d db := by
  by_contra hle
  push Not at hle
  have hload : ∀ k, S.load d db k ≤ 14 := fun k => (S.load_le_tmpl d db k).trans hle
  have htype := fun k => plane_cases hv k (loads_eq_of_cost_le hv hsize hcost hload k).1
    (loads_eq_of_cost_le hv hsize hcost hload k).2
  -- droppers and pickers
  set D := univ.filter fun k : Fin 5 => S.drops k = [0, 0, 0] with hD
  set P := univ.filter fun k : Fin 5 => ¬ S.drops k = [0, 0, 0] with hP
  have hpick : ∀ k ∈ P, S.drops k = [] ∧ S.picks k = [0, 0] := fun k hk => by
    rcases htype k with h | h
    · exact absurd h.1 (mem_filter.mp hk).2
    · exact h
  have hdrop : ∀ k ∈ D, S.drops k = [0, 0, 0] ∧ S.picks k = [] := fun k hk => by
    rcases htype k with h | h
    · exact h
    · exact absurd ((mem_filter.mp hk).2.symm.trans h.1) (by simp)
  -- 3 |D| = 2 |P| by balance, and |D| + |P| = 5
  have hcard : D.card + P.card = 5 := by
    rw [hD, hP, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hbal : 3 * D.card = 2 * P.card := by
    have h := hv.count
    rw [← sum_filter_add_sum_filter_not univ (fun k => S.drops k = [0, 0, 0]),
      ← sum_filter_add_sum_filter_not univ (fun k => S.drops k = [0, 0, 0])
        (fun k => (S.picks k).length)] at h
    rw [← hD, ← hP] at h
    have e₁ : ∑ k ∈ D, (S.drops k).length = ∑ _k ∈ D, 3 :=
      sum_congr rfl fun k hk => by rw [(hdrop k hk).1]; rfl
    have e₂ : ∑ k ∈ P, (S.drops k).length = ∑ _k ∈ P, 0 :=
      sum_congr rfl fun k hk => by rw [(hpick k hk).1]; rfl
    have e₃ : ∑ k ∈ D, (S.picks k).length = ∑ _k ∈ D, 0 :=
      sum_congr rfl fun k hk => by rw [(hdrop k hk).2]; rfl
    have e₄ : ∑ k ∈ P, (S.picks k).length = ∑ _k ∈ P, 2 :=
      sum_congr rfl fun k hk => by rw [(hpick k hk).2]; rfl
    rw [e₁, e₂, e₃, e₄] at h
    simp only [sum_const, smul_eq_mul] at h
    omega
  -- the first pick-up of a picker collects the first drop-off of a dropper
  have hpre3 : ∀ j < 3, 2 * ((([0, 0, 0] : List (Fin 2)).take j).map d).sum = 4 * j := by
    decide
  have hfirst : ∀ v ∈ P, (S.mate v 0).1 ∈ D ∧ (S.mate v 0).2 = 0 := fun v hv' => by
    obtain ⟨-, hvp⟩ := hpick v hv'
    have hl : 0 < (S.picks v).length := by rw [hvp]; decide
    have hcity := hv.city v 0 hl
    have hterm : S.term d db v ⟨0, hl⟩ ≤ 14 :=
      ((Finset.le_sup (f := fun l => S.term d db v l) (mem_univ ⟨0, hl⟩)).trans
        ((Finset.le_sup (f := fun v => univ.sup fun l => S.term d db v l) (mem_univ v)).trans
          (le_max_right _ _))).trans hle
    have hx0 : (S.picks v)[0]? = some 0 := by rw [hvp]; rfl
    have hx : (S.picks v)[0]'hl = 0 := by
      rw [List.getElem?_eq_getElem hl] at hx0
      exact Option.some.inj hx0
    have hsuf : S.suf db v 0 = 6 := by
      simp only [Sched.suf, hvp]
      decide
    have e : S.term d db v ⟨0, hl⟩ =
        S.pre d (S.mate v 0).1 (S.mate v 0).2 + d 0 + db 0 + S.suf db v 0 := by
      simp only [Sched.term, Fin.getElem_fin, hx]
    rw [hsuf] at e
    rw [hx0] at hcity
    rcases hm : S.mate v 0 with ⟨u, j⟩
    rw [hm] at hcity e
    dsimp only at hcity e ⊢
    have hu : u ∈ D := by
      rcases htype u with h | h
      · exact mem_filter.mpr ⟨mem_univ _, h.1⟩
      · rw [h.1] at hcity
        simp at hcity
    have hdu := (hdrop u hu).1
    rw [hdu] at hcity
    have hj3 : j < 3 := by
      by_contra hj3
      rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)] at hcity
      simp at hcity
    have hpre : S.pre d u j = 4 * j := by
      simp only [Sched.pre, hdu]
      exact hpre3 j hj3
    refine ⟨hu, ?_⟩
    have h5 : d 0 + db 0 = 5 := rfl
    omega
  -- so the pickers inject into the droppers
  have hinj : P.card ≤ D.card := by
    refine Finset.card_le_card_of_injOn (fun v => (S.mate v 0).1) (fun v hv' => (hfirst v hv').1)
      fun v₁ h₁ v₂ h₂ he => ?_
    have hl₁ : 0 < (S.picks v₁).length := by rw [(hpick v₁ h₁).2]; decide
    have hl₂ : 0 < (S.picks v₂).length := by rw [(hpick v₂ h₂).2]; decide
    exact (hv.inj v₁ 0 v₂ 0 hl₁ hl₂ (Prod.ext he
      ((hfirst v₁ h₁).2.trans (hfirst v₂ h₂).2.symm))).1
  omega

/-! ### (a): the role-load bound at level 14 is 5 -/

/-- The role configuration of cost 5: planes 1 and 2 drop off three times in city 1 and cross at
city 2 (load `12 + 2 = 14`); planes 3, 4 and 5 cross at city 2 and pick up twice in city 1
(load `2 + 12 = 14`). Cities are numbered from 0 in Lean. -/
def cfg5 : RoleConfig 2 5 where
  drop := ![{0, 0, 0}, {0, 0, 0}, 0, 0, 0]
  pick := ![0, 0, {0, 0}, {0, 0}, {0, 0}]
  cross := ![{1}, {1}, {1}, {1}, {1}]
  odd_card_cross := by decide
  sum_drop_eq_sum_pick := by decide

theorem cfg5_size : size cfg5.groups = 17 := by decide

theorem cfg5_cost : totalCost c cfg5.groups = 5 := by decide

theorem cfg5_load (dc' : Fin 2 → Fin 2 → ℕ) : ∀ k, cfg5.roleLoad ⟨d, db, dc'⟩ k = 14 := by
  have h : ∀ k, cfg5.roleLoad ⟨d, db, fun _ _ => 0⟩ k = 14 := by decide
  exact h

/-- The loads and the cost of a role configuration with 17 landings:
`Σ_k λ_k + 3 c(cfg) = 85`. -/
theorem sum_roleLoad_add_three_mul_cost (dc' : Fin 2 → Fin 2 → ℕ) {R : RoleConfig 2 5}
    (hsize : size R.groups = 17) :
    ∑ k, R.roleLoad ⟨d, db, dc'⟩ k + 3 * totalCost c R.groups = 85 := by
  obtain ⟨S, hv, hS⟩ := R.exists_sched
  rw [← hS.cost_eq c, ← sum_load_add_three_mul_cost hv (by rw [hS.size_eq, hsize])]
  congr 2
  exact funext fun k => (hS.load_eq ⟨d, db, dc'⟩ k).symm

/-- **(a) The cheapest role configuration with every role load at most 14 costs 5** (with passenger
count 11, that is `2t − p = 17` landings), for every central table. -/
theorem cheapest_roleConfig (dc' : Fin 2 → Fin 2 → ℕ) :
    (∃ cfg : RoleConfig 2 5, size cfg.groups = 17 ∧ totalCost c cfg.groups = 5 ∧
        ∀ k, cfg.roleLoad ⟨d, db, dc'⟩ k ≤ 14) ∧
      ∀ cfg : RoleConfig 2 5, size cfg.groups = 17 → (∀ k, cfg.roleLoad ⟨d, db, dc'⟩ k ≤ 14) →
        5 ≤ totalCost c cfg.groups := by
  refine ⟨⟨cfg5, cfg5_size, cfg5_cost, fun k => (cfg5_load dc' k).le⟩, fun R hsize hload => ?_⟩
  have h := sum_roleLoad_add_three_mul_cost dc' hsize
  have : ∑ k, R.roleLoad ⟨d, db, dc'⟩ k ≤ ∑ _k : Fin 5, 14 := Finset.sum_le_sum fun k _ => hload k
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-! ### (c) and (d): the front at level 14 -/

/-- **(c) No plan of makespan at most 14 costs less than 6**, for every central table satisfying
(A1-NS) or (T): Theorem 5.3 (or 5.12) turns the plan into a valid scheduled configuration of cost
at most the plan's and closed form at most its makespan, and (b) applies. -/
theorem cost_ge_of_makespan_le {dc' : Fin 2 → Fin 2 → ℕ}
    (h : (⟨d, db, dc'⟩ : Network 2).A1NS ∨ (⟨d, db, dc'⟩ : Network 2).ATriHub2)
    {P : Plan 2 11 5} (hP : Feasible ⟨d, db, dc'⟩ P) (hM : planMakespan P ≤ 14) :
    6 ≤ planCost c P := by
  obtain ⟨S, hS, hsize, -, hcost', htmpl⟩ := schedDominated h hP
  have hcost := hcost' c
  by_contra hlt
  have := tmpl_gt_of_cost_le S hS hsize (by omega)
  change S.tmpl d db ≤ planMakespan P at htmpl
  omega

/-- A scheduled configuration of cost 6 whose template has makespan 14 (planes numbered from 0,
cities too): plane 0 crosses once at city 0 and four times at city 1; planes 1 and 2 cross at
city 1 and pick up twice at city 0; planes 3 and 4 drop off twice at city 0 and cross at city 0.
The pick-ups of plane 1 collect the drop-offs of plane 3, those of plane 2 the drop-offs of
plane 4, in order. -/
def sched6 : Sched 2 5 where
  drops := ![[], [], [], [0, 0], [0, 0]]
  picks := ![[], [0, 0], [0, 0], [], []]
  cross := ![{0, 1, 1, 1, 1}, {1}, {1}, {0}, {0}]
  mate v l := (v + 2, l)

theorem sched6_valid : sched6.Valid where
  odd := by decide
  city := by decide
  inj v l v' l' _ _ h := by
    simp only [sched6, Prod.mk.injEq, add_left_inj] at h
    exact h
  count := by decide

theorem sched6_size : sched6.size = 17 := by decide

theorem sched6_cost : sched6.cost c = 6 := by decide

theorem sched6_tmpl : sched6.tmpl d db = 14 := by
  refine le_antisymm (max_le (Finset.sup_le fun k _ => ?_)
    (Finset.sup_le fun v _ => Finset.sup_le fun l _ => ?_)) ?_
  · revert k
    decide
  · revert v l
    decide
  · exact (show sched6.load d db 1 = 14 by decide) ▸ sched6.load_le_tmpl d db 1

/-- **(d) The point `(6, 14)` is achievable**, for every central table: the template of `sched6`
(Lemma 5.5) is a feasible plan of cost 6 and makespan 14 that flies hub flights only. -/
theorem mem_achievable_6_14 (dc' : Fin 2 → Fin 2 → ℕ) :
    ((6, 14) : ℕ × ℕ) ∈ achievable ⟨d, db, dc'⟩ c 11 5 := by
  obtain ⟨hP, -, hc, hm⟩ := sched6.tmplPlan_spec (t := 11) (N := ⟨d, db, dc'⟩) sched6_valid
    (by rw [sched6_size])
  exact ⟨_, hP, by rw [hc c, hm, sched6_cost, sched6_tmpl]⟩

/-- **`F(14) = 6`**: for every central table satisfying (A1-NS) or (T), the least cost of a
feasible plan of makespan at most 14 is 6. -/
theorem leastCost_14 {dc' : Fin 2 → Fin 2 → ℕ}
    (h : (⟨d, db, dc'⟩ : Network 2).A1NS ∨ (⟨d, db, dc'⟩ : Network 2).ATriHub2) :
    IsLeast {C | ∃ x ∈ achievable ⟨d, db, dc'⟩ c 11 5, x.2 ≤ 14 ∧ x.1 = C} 6 :=
  ⟨⟨_, mem_achievable_6_14 dc', le_rfl, rfl⟩, fun _ ⟨_, ⟨P, hP, hx⟩, hM, hC⟩ => by
    subst hx hC
    exact cost_ge_of_makespan_le h hP hM⟩

/-! ### Harmful waiting -/

/-- **Example 5.20 (harmful waiting within the triangle inequality).** For every central table
satisfying (A1-NS) or (T) (the table `dc` satisfies both, (AΔ), and the instance (AΔ-path)): the
role configuration `cfg5` has every role load 14, but every valid scheduled configuration of its
cost waits: whatever the orders and the matching, its template makespan exceeds 14. In front form:
some role configuration has cost at most 5 and role loads at most 14, but no feasible plan has cost
at most 5 and makespan at most 14. -/
theorem harmful_waiting {dc' : Fin 2 → Fin 2 → ℕ}
    (h : (⟨d, db, dc'⟩ : Network 2).A1NS ∨ (⟨d, db, dc'⟩ : Network 2).ATriHub2) :
    (∀ k, cfg5.roleLoad ⟨d, db, dc'⟩ k ≤ 14) ∧
      (∀ S : Sched 2 5, S.Valid → S.size = 17 → S.cost c ≤ 5 → 14 < S.tmpl d db) ∧
      (∃ cfg : RoleConfig 2 5, size cfg.groups = 17 ∧ totalCost c cfg.groups ≤ 5 ∧
        ∀ k, cfg.roleLoad ⟨d, db, dc'⟩ k ≤ 14) ∧
      ¬ ∃ x ∈ achievable ⟨d, db, dc'⟩ c 11 5, x.1 ≤ 5 ∧ x.2 ≤ 14 :=
  ⟨fun k => (cfg5_load dc' k).le, tmpl_gt_of_cost_le,
    ⟨cfg5, cfg5_size, cfg5_cost.le, fun k => (cfg5_load dc' k).le⟩,
    fun ⟨_, ⟨P, hP, hx⟩, h₁, h₂⟩ => by
      subst hx
      have := cost_ge_of_makespan_le h hP h₂
      omega⟩

/-- The largest role load of `cfg5` is 14, for every central table. -/
theorem cfg5_maxRoleLoad (dc' : Fin 2 → Fin 2 → ℕ) : cfg5.maxRoleLoad ⟨d, db, dc'⟩ = 14 :=
  le_antisymm (Finset.sup_le fun k _ => (cfg5_load dc' k).le)
    ((cfg5_load dc' 0).symm.le.trans (Finset.le_sup (f := cfg5.roleLoad ⟨d, db, dc'⟩)
      (mem_univ 0)))

/-- **The schedule form fails**: no order and link matching of `cfg5` reaches its largest role load
14; its least closed form `m(cfg5)` exceeds it, for every central table. -/
theorem maxRoleLoad_lt_leastTmpl (dc' : Fin 2 → Fin 2 → ℕ) :
    cfg5.maxRoleLoad ⟨d, db, dc'⟩ < cfg5.leastTmpl ⟨d, db, dc'⟩ := by
  obtain ⟨S, hv, hS, hm⟩ := cfg5.exists_leastTmpl ⟨d, db, dc'⟩
  rw [cfg5_maxRoleLoad, ← hm]
  exact tmpl_gt_of_cost_le S hv (by rw [hS.size_eq, cfg5_size])
    (by rw [hS.cost_eq c, cfg5_cost])

/-- **Corollary 5.19 fails with five planes.** For every central table satisfying (A1-NS) or (T),
`(5, 14)` is a minimal point of `(c(cfg), max_k λ_k(cfg))` over the role configurations with
17 landings, but it is not a minimal point of the feasible plans (it is not even achievable). -/
theorem front_ne_loadPoints {dc' : Fin 2 → Fin 2 → ℕ}
    (h : (⟨d, db, dc'⟩ : Network 2).A1NS ∨ (⟨d, db, dc'⟩ : Network 2).ATriHub2) :
    Minimal (· ∈ loadPoints ⟨d, db, dc'⟩ c 11 5) (5, 14) ∧
      ¬ Minimal (· ∈ achievable ⟨d, db, dc'⟩ c 11 5) (5, 14) := by
  refine ⟨⟨⟨cfg5, cfg5_size, by rw [cfg5_cost, cfg5_maxRoleLoad]⟩, ?_⟩,
    fun hm => (harmful_waiting h).2.2.2 ⟨_, hm.1, le_rfl, le_rfl⟩⟩
  · rintro y ⟨R, hsize, rfl⟩ hy
    rw [Prod.mk_le_mk] at hy ⊢
    have hload : ∀ k, R.roleLoad ⟨d, db, dc'⟩ k ≤ 14 := fun k =>
      (Finset.le_sup (f := R.roleLoad ⟨d, db, dc'⟩) (mem_univ k)).trans hy.2
    have hc := (cheapest_roleConfig dc').2 R hsize hload
    have hsum := sum_roleLoad_add_three_mul_cost dc' hsize
    refine ⟨hc, ?_⟩
    -- every load is 14
    by_contra hlt
    push Not at hlt
    have : ∀ k, R.roleLoad ⟨d, db, dc'⟩ k < 14 := fun k =>
      lt_of_le_of_lt (Finset.le_sup (f := R.roleLoad ⟨d, db, dc'⟩) (mem_univ k)) hlt
    have : ∑ k, R.roleLoad ⟨d, db, dc'⟩ k < ∑ _k : Fin 5, 14 :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty fun k _ => this k
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega

end TriWaiting

end ZenoFront
