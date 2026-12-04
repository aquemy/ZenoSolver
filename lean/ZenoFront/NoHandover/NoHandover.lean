/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Solver.Solver
public import ZenoFront.Scheduled.NSFront
public import ZenoFront.Scheduled.NonSymmetric

/-!
# Plans without hand-over

A plan has *no hand-over* if no passenger is carried by legs of two different planes
(`NoHandover`). This file proves that the Pareto front of the plans without hand-over is the front
of the *odd partitions*: partitions of `2t − p` central landings into `p` groups of odd size, with
the point `(c(X), max_k w(X_k))` for the crossing weight `w_x = d_x + d̄_x` (`Network.wcross`). It
holds under the hub triangles through `C_I` (H) alone, whatever `d̄` (no symmetry, no alignment),
and under (A1-NS); it holds for feasible plans and for plans whose planes end anywhere. A verified
function computes this front.

* **Crossing bound** (`exists_cross_landing_half`, Lemma N3): a route from `C_I` that reaches `C_G`
  lands in some city `y` with `w_y` at most its flight time, under the first inequality of (H) on
  its central legs.
* **Returns** (`exists_returns`, Lemma N4): a multiset of legs with at most as many departures as
  arrivals at every central city and `k` more arrivals than departures at `C_I` lands in `k`
  cities whose weights sum to at most its flight time, under the second inequality of (H).
* **The converse** (`FeasibleAnywhere.exists_oddPartition_of_hubLegs`): the empty legs of a plane
  carrying `m ≥ 1` passengers have `k = m − 1`; each passenger's legs give one landing; the planes
  carrying nobody take a landing from a plane carrying two or more (`exists_odd_fill`).
* **Achievability** (`exists_noHandover_plan`): the template of Lemma 5.5 with crossings only.
* **The front** (`minimal_achievableNH_iff_oddPoints_hub` and the variants), and the verified
  solver `solveFrontNH` (`solveFrontNH_isParetoFront_hub`).
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-! ### Definitions -/

/-- **No hand-over**: no passenger is carried by legs of two different planes. -/
def NoHandover (P : Plan n t p) : Prop :=
  ∀ (π : Fin t) (k k' : Fin p), ∀ ℓ ∈ P k, ∀ ℓ' ∈ P k', ℓ.pax = some π → ℓ'.pax = some π → k = k'

/-- The crossing weight `w_x = d_x + d̄_x`: the flight time of a crossing `C_I → x → C_G`. -/
def Network.wcross (N : Network n) (i : Fin n) : ℕ := N.d i + N.dbar i

/-- The hub triangles (H) on the central legs of a list of legs. -/
def HubLegs (N : Network n) (L : List (Leg n t)) : Prop :=
  ∀ ℓ ∈ L, ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j →
    N.d j ≤ N.d i + N.dc i j ∧ N.d i ≤ N.dc i j + N.d j

theorem Network.ATriHub.hubLegs {N : Network n} (h : N.ATriHub) (L : List (Leg n t)) :
    HubLegs N L :=
  fun _ _ i j _ _ => h i j

/-- The central city a leg lands in, as a multiset (empty if it lands in a hub). -/
def legLand (ℓ : Leg n t) : Multiset (Fin n) :=
  match ℓ.dst with
  | .city i => {i}
  | _ => 0

/-- The central landings of a multiset of legs. -/
def mLand (E : Multiset (Leg n t)) : Multiset (Fin n) := E.bind legLand

/-- The flight time of a multiset of legs. -/
def mDur (E : Multiset (Leg n t)) : ℕ := (E.map fun ℓ => ℓ.arr - ℓ.dep).sum

@[simp] theorem mLand_zero : mLand (0 : Multiset (Leg n t)) = 0 := by simp [mLand]

@[simp] theorem mLand_cons (ℓ : Leg n t) (E : Multiset (Leg n t)) :
    mLand (ℓ ::ₘ E) = legLand ℓ + mLand E := by simp [mLand]

@[simp] theorem mLand_add (E F : Multiset (Leg n t)) : mLand (E + F) = mLand E + mLand F := by
  simp [mLand, Multiset.add_bind]

@[simp] theorem mDur_zero : mDur (0 : Multiset (Leg n t)) = 0 := by simp [mDur]

@[simp] theorem mDur_cons (ℓ : Leg n t) (E : Multiset (Leg n t)) :
    mDur (ℓ ::ₘ E) = (ℓ.arr - ℓ.dep) + mDur E := by simp [mDur]

@[simp] theorem mDur_add (E F : Multiset (Leg n t)) : mDur (E + F) = mDur E + mDur F := by
  simp [mDur]

theorem mLand_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (Leg n t)) :
    mLand (∑ i ∈ s, f i) = ∑ i ∈ s, mLand (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mLand_add, ih]

theorem mDur_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (Leg n t)) :
    mDur (∑ i ∈ s, f i) = ∑ i ∈ s, mDur (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mDur_add, ih]

theorem countP_sum {ι : Type*} (q : Leg n t → Prop) [DecidablePred q] (s : Finset ι)
    (f : ι → Multiset (Leg n t)) :
    (∑ i ∈ s, f i).countP q = ∑ i ∈ s, (f i).countP q :=
  map_sum (Multiset.countPAddMonoidHom q) f s

theorem routeLandings_eq_mLand : ∀ L : List (Leg n t),
    routeLandings L = mLand (↑L : Multiset (Leg n t))
  | [] => by simp [routeLandings]
  | ⟨src, dst, dep, arr, pax⟩ :: rest => by
    rw [← Multiset.cons_coe, mLand_cons, ← routeLandings_eq_mLand rest]
    cases dst <;> simp [routeLandings, legLand]

theorem durSum_eq_mDur (L : List (Leg n t)) : durSum L = mDur (↑L : Multiset (Leg n t)) := by
  simp [durSum, mDur]

/-- The duration of a flight is the difference of its times. -/
theorem Flies.sub_eq {N : Network n} {ℓ : Leg n t} (h : Flies N ℓ) :
    ∃ τ, N.duration ℓ.src ℓ.dst = some τ ∧ ℓ.arr - ℓ.dep = τ := by
  obtain ⟨τ, h₁, h₂⟩ := h
  exact ⟨τ, h₁, by omega⟩

/-! ### Counting along a route -/

/-- Along a route from `a`, at every location `v`:
`#departures from v + [the route ends at v] = #arrivals at v + [v = a]`. -/
theorem countP_src_add_final (v : Loc n) : ∀ (L : List (Leg n t)) (a : Loc n) (τ : ℕ),
    IsRoute a τ L →
    (L : Multiset (Leg n t)).countP (fun ℓ => ℓ.src = v) + (if finalLoc a L = v then 1 else 0) =
      (L : Multiset (Leg n t)).countP (fun ℓ => ℓ.dst = v) + (if a = v then 1 else 0)
  | [], a, _, _ => by
    simp only [finalLoc_nil, Multiset.coe_nil, Multiset.countP_zero, zero_add]
    exact rfl
  | ℓ :: rest, a, τ, h => by
    obtain ⟨hsrc, -, hrest⟩ := h
    have ih := countP_src_add_final v rest ℓ.dst ℓ.arr hrest
    rw [← Multiset.cons_coe, Multiset.countP_cons, Multiset.countP_cons, finalLoc_cons]
    subst hsrc
    split_ifs at ih ⊢ <;> omega

/-! ### Lemma N3: the crossing bound -/

/-- **Lemma N3 (crossing bound), general form.** A route from `a`, where `a` is `C_I` or a central
city `x` with `d_x ≤ B`, whose legs are flights satisfying the first inequality of (H) on their
central legs, and which arrives in `C_G` at some leg, has a city `y`, a landing of the route or
`a` itself, with `w_y ≤ B + ` its flight time. -/
theorem exists_cross_landing_half_aux {N : Network n} : ∀ (L : List (Leg n t)) (a : Loc n)
    (τ B : ℕ), IsRoute a τ L → (∀ ℓ ∈ L, Flies N ℓ) →
    (∀ ℓ ∈ L, ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j → N.d j ≤ N.d i + N.dc i j) →
    (∃ ℓ ∈ L, ℓ.dst = .cg) → (a = .ci ∨ ∃ x, a = .city x ∧ N.d x ≤ B) →
    ∃ y, (y ∈ routeLandings L ∨ a = .city y) ∧ N.wcross y ≤ B + durSum L
  | [], _, _, _, _, _, _, ⟨_, h, _⟩, _ => absurd h List.not_mem_nil
  | ⟨src, dst, dep, arr, pax⟩ :: rest, a, τ, B, hr, hf, hH, hcg, ha => by
    obtain ⟨hsrc, -, hrest⟩ := hr
    simp only at hsrc hrest
    subst a
    obtain ⟨τ₀, hdur, hsub⟩ := (hf _ List.mem_cons_self).sub_eq
    simp only at hdur hsub
    have hfr : ∀ ℓ ∈ rest, Flies N ℓ := fun ℓ hℓ => hf ℓ (List.mem_cons_of_mem _ hℓ)
    have hHr : ∀ ℓ ∈ rest, ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j →
        N.d j ≤ N.d i + N.dc i j := fun ℓ hℓ => hH ℓ (List.mem_cons_of_mem _ hℓ)
    have hds : durSum (⟨src, dst, dep, arr, pax⟩ :: rest) = τ₀ + durSum rest := by
      simp [durSum, hsub]
    rw [hds]
    cases dst with
    | cg =>
      -- `a` is a central city `x`, and the leg lasts `d̄_x`.
      rcases ha with rfl | ⟨x, rfl, hx⟩
      · simp [Network.duration] at hdur
      · simp only [Network.duration, Option.some.injEq] at hdur
        exact ⟨x, Or.inr rfl, by simp only [Network.wcross]; omega⟩
    | ci =>
      have hcg' : ∃ ℓ ∈ rest, ℓ.dst = .cg := by
        obtain ⟨ℓ, hℓ, h⟩ := hcg
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · simp at h
        · exact ⟨ℓ, hℓ, h⟩
      obtain ⟨y, hy, hw⟩ :=
        exists_cross_landing_half_aux rest .ci arr 0 hrest hfr hHr hcg' (Or.inl rfl)
      refine ⟨y, Or.inl ?_, by omega⟩
      rcases hy with hy | hy
      · simpa [routeLandings] using hy
      · cases hy
    | city z =>
      have hcg' : ∃ ℓ ∈ rest, ℓ.dst = .cg := by
        obtain ⟨ℓ, hℓ, h⟩ := hcg
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · simp at h
        · exact ⟨ℓ, hℓ, h⟩
      have hz : N.d z ≤ B + τ₀ := by
        rcases ha with rfl | ⟨x, rfl, hx⟩
        · simp only [Network.duration, Option.some.injEq] at hdur
          omega
        · simp only [Network.duration, Option.some.injEq] at hdur
          have := hH _ List.mem_cons_self x z rfl rfl
          omega
      obtain ⟨y, hy, hw⟩ := exists_cross_landing_half_aux rest (.city z) arr (B + τ₀) hrest hfr
        hHr hcg' (Or.inr ⟨z, rfl, hz⟩)
      refine ⟨y, Or.inl ?_, by omega⟩
      rcases hy with hy | hy
      · simp [routeLandings, hy]
      · cases hy
        simp [routeLandings]

/-- **Lemma N3 (crossing bound), general form, under both inequalities of (H)** on the central
legs: `exists_cross_landing_half_aux`, which needs the first one only. -/
theorem exists_cross_landing_aux {N : Network n} (L : List (Leg n t)) (a : Loc n) (τ B : ℕ)
    (hr : IsRoute a τ L) (hf : ∀ ℓ ∈ L, Flies N ℓ) (hH : HubLegs N L)
    (hcg : ∃ ℓ ∈ L, ℓ.dst = .cg) (ha : a = .ci ∨ ∃ x, a = .city x ∧ N.d x ≤ B) :
    ∃ y, (y ∈ routeLandings L ∨ a = .city y) ∧ N.wcross y ≤ B + durSum L :=
  exists_cross_landing_half_aux L a τ B hr hf (fun ℓ hℓ i j hi hj => (hH ℓ hℓ i j hi hj).1) hcg ha

/-- **Lemma N3 (crossing bound), Lemma 5.15(a).** A route from `C_I` whose legs are flights
satisfying the first inequality of (H), `d_j ≤ d_i + d_c(i, j)`, on their central legs, and which
arrives in `C_G` at some leg, lands in a city `y` with `w_y = d_y + d̄_y` at most its flight
time. -/
theorem exists_cross_landing_half {N : Network n} {L : List (Leg n t)} {τ : ℕ}
    (hr : IsRoute .ci τ L) (hf : ∀ ℓ ∈ L, Flies N ℓ)
    (hH : ∀ ℓ ∈ L, ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j → N.d j ≤ N.d i + N.dc i j)
    (hcg : ∃ ℓ ∈ L, ℓ.dst = .cg) : ∃ y ∈ routeLandings L, N.wcross y ≤ durSum L := by
  obtain ⟨y, hy, hw⟩ := exists_cross_landing_half_aux L .ci τ 0 hr hf hH hcg (Or.inl rfl)
  rcases hy with hy | hy
  · exact ⟨y, hy, by omega⟩
  · cases hy

/-- **Lemma N3 (crossing bound) under both inequalities of (H)** on the central legs: the form
used with `HubLegs`; `exists_cross_landing_half` needs the first inequality only. -/
theorem exists_cross_landing {N : Network n} {L : List (Leg n t)} {τ : ℕ} (hr : IsRoute .ci τ L)
    (hf : ∀ ℓ ∈ L, Flies N ℓ) (hH : HubLegs N L) (hcg : ∃ ℓ ∈ L, ℓ.dst = .cg) :
    ∃ y ∈ routeLandings L, N.wcross y ≤ durSum L :=
  exists_cross_landing_half hr hf (fun ℓ hℓ i j hi hj => (hH ℓ hℓ i j hi hj).1) hcg

/-! ### Lemma N4: returns -/

/-- **Lemma N4 (returns), general form.** `V` holds *virtual legs* `(z, D)` from a central city `z`
to `C_I` of duration `D ≥ d_z`. If the legs of `E` are flights satisfying the second inequality of
(H) on their central legs, every central city has at most as many departures (legs of `E` and
virtual legs) as arrivals, and `C_I` has `k` more arrivals (virtual legs included) than departures,
then `E` lands in `k` cities whose weights sum to at most the flight time of `E` and `V`. -/
theorem exists_returns_aux {N : Network n} : ∀ (m : ℕ) (E : Multiset (Leg n t))
    (V : Multiset (Fin n × ℕ)) (k : ℕ), Multiset.card E = m →
    (∀ ℓ ∈ E, Flies N ℓ) →
    (∀ ℓ ∈ E, ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j → N.d i ≤ N.dc i j + N.d j) →
    (∀ v ∈ V, N.d v.1 ≤ v.2) →
    (∀ x : Fin n, E.countP (fun ℓ => ℓ.src = .city x) + V.countP (fun v => v.1 = x) ≤
      E.countP (fun ℓ => ℓ.dst = .city x)) →
    E.countP (fun ℓ => ℓ.src = .ci) + k ≤ E.countP (fun ℓ => ℓ.dst = .ci) + Multiset.card V →
    ∃ Y : Multiset (Fin n), Y ≤ mLand E ∧ Multiset.card Y = k ∧
      load N.wcross Y ≤ mDur E + (V.map Prod.snd).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro E V k hm hf hH hV hbal hci
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, Multiset.zero_le _, rfl, by simp⟩
  rcases Multiset.empty_or_exists_mem V with rfl | ⟨⟨z, D⟩, hzV⟩
  · -- No virtual leg: start one from a leg into `C_I`.
    have hpos : 0 < E.countP (fun ℓ => ℓ.dst = .ci) := by simp at hci; omega
    obtain ⟨e, heE, hedst⟩ := Multiset.countP_pos.mp hpos
    obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem heE
    obtain ⟨src, dst, dep, arr, pax⟩ := e
    simp only at hedst
    subst hedst
    obtain ⟨τ₀, hdur, hsub⟩ := (hf _ (Multiset.mem_cons_self _ _)).sub_eq
    simp only at hdur hsub
    cases src with
    | ci => simp [Network.duration] at hdur
    | cg => simp [Network.duration] at hdur
    | city z =>
      simp only [Network.duration, Option.some.injEq] at hdur
      subst hdur
      obtain ⟨Y, hY, hcard, hload⟩ := ih (Multiset.card E') (by simp at hm; omega) E'
        ((z, N.d z) ::ₘ 0) k rfl (fun ℓ hℓ => hf ℓ (Multiset.mem_cons_of_mem hℓ))
        (fun ℓ hℓ => hH ℓ (Multiset.mem_cons_of_mem hℓ)) (by simp)
        (fun x => by
          have := hbal x
          simp only [Multiset.countP_cons, Multiset.countP_zero, Loc.city.injEq, reduceCtorEq,
            ↓reduceIte] at this ⊢
          split_ifs at this ⊢ <;> omega)
        (by simp at hci ⊢; omega)
      refine ⟨Y, hY.trans (by rw [mLand_cons]; exact Multiset.le_add_left _ _), hcard, ?_⟩
      simp only [mDur_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero,
        Multiset.sum_zero] at hload ⊢
      omega
  · -- Extend the virtual leg `(z, D)` backwards by a leg into `z`.
    obtain ⟨V', rfl⟩ := Multiset.exists_cons_of_mem hzV
    have hpos : 0 < E.countP (fun ℓ => ℓ.dst = .city z) := by
      have h₁ := hbal z
      have h₂ : 1 ≤ ((z, D) ::ₘ V').countP (fun v => v.1 = z) := by
        rw [Multiset.countP_cons]
        simp
      omega
    obtain ⟨e, heE, hedst⟩ := Multiset.countP_pos.mp hpos
    obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem heE
    obtain ⟨src, dst, dep, arr, pax⟩ := e
    simp only at hedst
    subst hedst
    obtain ⟨τ₀, hdur, hsub⟩ := (hf _ (Multiset.mem_cons_self _ _)).sub_eq
    simp only at hdur hsub
    have hfE : ∀ ℓ ∈ E', Flies N ℓ := fun ℓ hℓ => hf ℓ (Multiset.mem_cons_of_mem hℓ)
    have hHE : ∀ ℓ ∈ E', ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j →
        N.d i ≤ N.dc i j + N.d j := fun ℓ hℓ => hH ℓ (Multiset.mem_cons_of_mem hℓ)
    have hm' : Multiset.card E' < m := by simp at hm; omega
    have hzD : N.d z ≤ D := hV _ (Multiset.mem_cons_self _ _)
    have hV' : ∀ v ∈ V', N.d v.1 ≤ v.2 := fun v hv => hV v (Multiset.mem_cons_of_mem hv)
    cases src with
    | ci =>
      -- `C_I → z`: the virtual leg closes into a loop at `C_I`; drop it.
      obtain ⟨Y, hY, hcard, hload⟩ := ih _ hm' E' V' k rfl hfE hHE hV'
        (fun x => by
          have := hbal x
          simp only [Multiset.countP_cons, Loc.city.injEq, reduceCtorEq, ↓reduceIte] at this
          split_ifs at this <;> omega)
        (by simp at hci; omega)
      refine ⟨Y, hY.trans (by rw [mLand_cons]; exact Multiset.le_add_left _ _), hcard, ?_⟩
      simp only [mDur_cons, Multiset.map_cons, Multiset.sum_cons] at hload ⊢
      omega
    | cg =>
      -- `C_G → z`: a return `C_G → z → … → C_I`, paid by the landing `z` of this leg.
      simp only [Network.duration, Option.some.injEq] at hdur
      obtain ⟨Y, hY, hcard, hload⟩ := ih _ hm' E' V' (k - 1) rfl hfE hHE hV'
        (fun x => by
          have := hbal x
          simp only [Multiset.countP_cons, Loc.city.injEq, reduceCtorEq, ↓reduceIte] at this
          split_ifs at this <;> omega)
        (by simp at hci; omega)
      refine ⟨z ::ₘ Y, ?_, by simp [hcard]; omega, ?_⟩
      · simp only [mLand_cons, legLand]
        rw [← Multiset.singleton_add]
        exact add_le_add_right hY _
      · simp only [load_cons, mDur_cons, Multiset.map_cons, Multiset.sum_cons, Network.wcross]
          at hload ⊢
        omega
    | city z' =>
      -- `z' → z`: the virtual leg now starts at `z'`, by the second inequality of (H).
      simp only [Network.duration, Option.some.injEq] at hdur
      have hz' : N.d z' ≤ D + τ₀ := by
        have := hH _ (Multiset.mem_cons_self _ _) z' z rfl rfl
        omega
      obtain ⟨Y, hY, hcard, hload⟩ := ih _ hm' E' ((z', D + τ₀) ::ₘ V') k rfl hfE hHE
        (fun v hv => by
          rcases Multiset.mem_cons.mp hv with rfl | hv
          · exact hz'
          · exact hV' v hv)
        (fun x => by
          have := hbal x
          simp only [Multiset.countP_cons, Loc.city.injEq] at this ⊢
          split_ifs at this ⊢ <;> omega)
        (by simp at hci ⊢; omega)
      refine ⟨Y, hY.trans (by rw [mLand_cons]; exact Multiset.le_add_left _ _), hcard, ?_⟩
      simp only [mDur_cons, Multiset.map_cons, Multiset.sum_cons] at hload ⊢
      omega

/-- **Lemma N4 (returns).** If the legs of `E` are flights satisfying the second inequality of (H)
on their central legs, every central city has at most as many departures as arrivals in `E`, and
`C_I` has at least `k` more arrivals than departures, then `E` lands in `k` cities (a
sub-multiset of its central landings) whose weights `w` sum to at most its flight time. -/
theorem exists_returns {N : Network n} (E : Multiset (Leg n t)) (k : ℕ)
    (hf : ∀ ℓ ∈ E, Flies N ℓ)
    (hH : ∀ ℓ ∈ E, ∀ i j : Fin n, ℓ.src = .city i → ℓ.dst = .city j → N.d i ≤ N.dc i j + N.d j)
    (hbal : ∀ x : Fin n, E.countP (fun ℓ => ℓ.src = .city x) ≤ E.countP (fun ℓ => ℓ.dst = .city x))
    (hci : E.countP (fun ℓ => ℓ.src = .ci) + k ≤ E.countP (fun ℓ => ℓ.dst = .ci)) :
    ∃ Y : Multiset (Fin n), Y ≤ mLand E ∧ Multiset.card Y = k ∧ load N.wcross Y ≤ mDur E := by
  obtain ⟨Y, hY, hcard, hload⟩ := exists_returns_aux (N := N) _ E 0 k rfl hf hH (by simp)
    (fun x => by simpa using hbal x) (by simpa using hci)
  exact ⟨Y, hY, hcard, by simpa using hload⟩

/-! ### The legs of a plane, passenger by passenger -/

/-- The passengers carried by plane `k`. -/
def carried (P : Plan n t p) (k : Fin p) : Finset (Fin t) :=
  univ.filter fun π => ∃ ℓ ∈ P k, ℓ.pax = some π

theorem load_sum {ι : Type*} (w : Fin n → ℕ) (s : Finset ι) (f : ι → Multiset (Fin n)) :
    load w (∑ i ∈ s, f i) = ∑ i ∈ s, load w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, load_add, ih]

/-- A multiset of legs is its empty legs plus, for every passenger, the legs that carry it. -/
theorem eq_filter_none_add_sum (R : Multiset (Leg n t)) :
    R = R.filter (fun ℓ => ℓ.pax = none) + ∑ π : Fin t, R.filter (fun ℓ => ℓ.pax = some π) := by
  classical
  ext ℓ
  rw [Multiset.count_add, Multiset.count_sum']
  simp only [Multiset.count_filter]
  rcases h : ℓ.pax with _ | π₀
  · simp
  · simp

theorem filter_pax_eq_zero_of_not_mem {P : Plan n t p} {k : Fin p} {π : Fin t}
    (h : π ∉ carried P k) :
    (↑(P k) : Multiset (Leg n t)).filter (fun ℓ => ℓ.pax = some π) = 0 := by
  rw [Multiset.filter_eq_nil]
  intro ℓ hℓ hpax
  exact h (by simpa [carried] using ⟨ℓ, Multiset.mem_coe.mp hℓ, hpax⟩)

/-- The legs of plane `k`: its empty legs, and the legs carrying each passenger it carries. -/
theorem eq_filter_none_add_sum_carried (P : Plan n t p) (k : Fin p) :
    (↑(P k) : Multiset (Leg n t)) = (↑(P k) : Multiset (Leg n t)).filter (fun ℓ => ℓ.pax = none) +
      ∑ π ∈ carried P k, (↑(P k) : Multiset (Leg n t)).filter (fun ℓ => ℓ.pax = some π) := by
  conv_lhs => rw [eq_filter_none_add_sum (↑(P k) : Multiset (Leg n t))]
  congr 1
  exact (Finset.sum_subset (subset_univ _) fun π _ hπ => filter_pax_eq_zero_of_not_mem hπ).symm

/-- Without hand-over, the legs carrying a passenger of plane `k` are legs of plane `k`. -/
theorem coe_paxLegs_of_noHandover {P : Plan n t p} (hnh : NoHandover P) {π : Fin t} {k : Fin p}
    (hk : π ∈ carried P k) :
    (↑(paxLegs P π) : Multiset (Leg n t)) =
      (↑(P k) : Multiset (Leg n t)).filter (fun ℓ => ℓ.pax = some π) := by
  classical
  obtain ⟨ℓ₀, hℓ₀, hpax₀⟩ : ∃ ℓ ∈ P k, ℓ.pax = some π := by simpa [carried] using hk
  ext ℓ
  rw [paxLegs, ← Multiset.filter_coe, Multiset.count_filter, Multiset.count_filter, allLegs,
    coe_flatMap_finRange, Multiset.count_sum']
  split_ifs with hpax
  · refine Finset.sum_eq_single k (fun k' _ hk' => ?_) (by simp)
    rw [Multiset.count_eq_zero]
    intro hℓ
    exact hk' (hnh π k' k ℓ (Multiset.mem_coe.mp hℓ) ℓ₀ hℓ₀ hpax hpax₀)
  · rfl

/-- **Every passenger rides one plane.** In a plan (of the variant) without hand-over, the numbers
of passengers carried by the planes sum to `t`. -/
theorem sum_card_carried {N : Network n} {P : Plan n t p} (hP : FeasibleAnywhere N P)
    (hnh : NoHandover P) : ∑ k, (carried P k).card = t := by
  classical
  have h₁ : ∀ π : Fin t, (univ.filter fun k => π ∈ carried P k).card = 1 := by
    intro π
    obtain ⟨route, hperm, -, hfin⟩ := hP.pax π
    have hne : route ≠ [] := by
      rintro rfl
      simp at hfin
    obtain ⟨ℓ, hℓ⟩ := List.exists_mem_of_ne_nil route hne
    obtain ⟨hall, hpax⟩ := mem_allLegs_of_mem_paxLegs (hperm.mem_iff.mp hℓ)
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hall
    rw [Finset.card_eq_one]
    refine ⟨k, Finset.ext fun k' => ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, carried]
    constructor
    · rintro ⟨ℓ', hℓ', hpax'⟩
      exact hnh π k' k ℓ' hℓ' ℓ hk hpax' hpax
    · rintro rfl
      exact ⟨ℓ, hk, hpax⟩
  calc ∑ k, (carried P k).card = ∑ k, ∑ π, if π ∈ carried P k then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
    _ = ∑ π, ∑ k, if π ∈ carried P k then 1 else 0 := Finset.sum_comm
    _ = ∑ _π : Fin t, 1 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        simp [Finset.sum_boole, h₁ π]
    _ = t := by simp

/-- **One plane.** In a plan (of the variant) without hand-over whose central legs satisfy (H), a
plane carrying `m` passengers lands in `2m − 1` cities (`0` if `m = 0`), a sub-multiset of its
central landings, whose weights `w` sum to at most its flight time: one landing per passenger
(Lemma N3) and `m − 1` returns among its empty legs (Lemma N4). -/
theorem exists_plane_group {N : Network n} {P : Plan n t p} (hP : FeasibleAnywhere N P)
    (hnh : NoHandover P) (hH : ∀ k, HubLegs N (P k)) (k : Fin p) :
    ∃ Y : Multiset (Fin n), Y ≤ routeLandings (P k) ∧
      Multiset.card Y = 2 * (carried P k).card - 1 ∧ load N.wcross Y ≤ durSum (P k) := by
  classical
  set S := carried P k with hS
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · exact ⟨0, Multiset.zero_le _, by simp [h0], by simp⟩
  set R : Multiset (Leg n t) := ↑(P k) with hRdef
  set E := R.filter (fun ℓ => ℓ.pax = none) with hE
  set C : Fin t → Multiset (Leg n t) := fun π => R.filter (fun ℓ => ℓ.pax = some π) with hC
  have hR : R = E + ∑ π ∈ S, C π := eq_filter_none_add_sum_carried P k
  have hmemR : ∀ ℓ ∈ R, ℓ ∈ P k := fun ℓ hℓ => Multiset.mem_coe.mp hℓ
  -- Every passenger of the plane: its legs `C π` form a route from `C_I` to `C_G`.
  have hpax : ∀ π ∈ S, ∃ y : Fin n, y ∈ mLand (C π) ∧ N.wcross y ≤ mDur (C π) ∧
      (∀ x : Fin n, (C π).countP (fun ℓ => ℓ.src = .city x) =
        (C π).countP (fun ℓ => ℓ.dst = .city x)) ∧
      (C π).countP (fun ℓ => ℓ.src = .ci) = (C π).countP (fun ℓ => ℓ.dst = .ci) + 1 := by
    intro π hπ
    obtain ⟨route, hperm, hroute, hfin⟩ := hP.pax π
    have hcoe : (↑route : Multiset (Leg n t)) = C π := by
      rw [Multiset.coe_eq_coe.mpr hperm, coe_paxLegs_of_noHandover hnh hπ]
    have hmem : ∀ ℓ ∈ route, ℓ ∈ P k := fun ℓ hℓ => by
      have : ℓ ∈ (↑route : Multiset (Leg n t)) := Multiset.mem_coe.mpr hℓ
      rw [hcoe] at this
      exact hmemR ℓ (Multiset.mem_of_mem_filter this)
    have hne : route ≠ [] := by
      rintro rfl
      simp at hfin
    obtain ⟨ℓ, hℓ, hdst⟩ := exists_mem_dst_finalLoc .ci route hne
    rw [hfin] at hdst
    obtain ⟨y, hy, hw⟩ := exists_cross_landing hroute
      (fun ℓ hℓ => (hP.planes k).flies ℓ (hmem ℓ hℓ)) (fun ℓ hℓ => hH k ℓ (hmem ℓ hℓ))
      ⟨ℓ, hℓ, hdst⟩
    refine ⟨y, ?_, ?_, fun x => ?_, ?_⟩
    · rw [← hcoe, ← routeLandings_eq_mLand]
      exact hy
    · rw [← hcoe, ← durSum_eq_mDur]
      exact hw
    · have := countP_src_add_final (.city x) route .ci 0 hroute
      rw [hfin, hcoe] at this
      simpa using this
    · have := countP_src_add_final .ci route .ci 0 hroute
      rw [hfin, hcoe] at this
      simpa using this
  choose y hyl hyw hyx hyci using hpax
  -- The empty legs: Lemma N4 with `k = m − 1`.
  have hcount : ∀ (q : Leg n t → Prop) [DecidablePred q],
      R.countP q = E.countP q + ∑ π ∈ S, (C π).countP q := fun q _ => by
    conv_lhs => rw [hR]
    rw [Multiset.countP_add, countP_sum]
  have hroute := (hP.planes k).route
  have hbal : ∀ x : Fin n, E.countP (fun ℓ => ℓ.src = .city x) ≤
      E.countP (fun ℓ => ℓ.dst = .city x) := fun x => by
    have h₁ := countP_src_add_final (.city x) (P k) .ci 0 hroute
    rw [← hRdef, hcount, hcount] at h₁
    have h₂ : ∑ π ∈ S, (C π).countP (fun ℓ => ℓ.src = .city x) =
        ∑ π ∈ S, (C π).countP (fun ℓ => ℓ.dst = .city x) :=
      Finset.sum_congr rfl fun π hπ => hyx π hπ x
    simp only [reduceCtorEq, ↓reduceIte, add_zero] at h₁
    split_ifs at h₁ <;> omega
  have hci : E.countP (fun ℓ => ℓ.src = .ci) + (S.card - 1) ≤ E.countP (fun ℓ => ℓ.dst = .ci) := by
    have h₁ := countP_src_add_final .ci (P k) .ci 0 hroute
    rw [← hRdef, hcount, hcount] at h₁
    have h₂ : ∑ π ∈ S, (C π).countP (fun ℓ => ℓ.src = .ci) =
        ∑ π ∈ S, (C π).countP (fun ℓ => ℓ.dst = .ci) + S.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun π hπ => hyci π hπ
    simp only [↓reduceIte] at h₁
    split_ifs at h₁ <;> omega
  have hEmem : ∀ ℓ ∈ E, ℓ ∈ P k := fun ℓ hℓ => hmemR ℓ (Multiset.mem_of_mem_filter hℓ)
  obtain ⟨Yr, hYr, hYrcard, hYrload⟩ := exists_returns (N := N) E (S.card - 1)
    (fun ℓ hℓ => (hP.planes k).flies ℓ (hEmem ℓ hℓ))
    (fun ℓ hℓ i j hi hj => (hH k ℓ (hEmem ℓ hℓ) i j hi hj).2) hbal hci
  refine ⟨Yr + ∑ π ∈ S.attach, {y π.1 π.2}, ?_, ?_, ?_⟩
  · rw [routeLandings_eq_mLand, ← hRdef, hR, mLand_add, mLand_sum, ← Finset.sum_attach S]
    exact add_le_add hYr (Finset.sum_le_sum fun π _ => Multiset.singleton_le.mpr (hyl π.1 π.2))
  · rw [Multiset.card_add, Multiset.card_sum, hYrcard]
    simp only [Multiset.card_singleton, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
    omega
  · rw [durSum_eq_mDur, ← hRdef, hR, mDur_add, mDur_sum, load_add, load_sum, ← Finset.sum_attach S]
    refine add_le_add hYrload (Finset.sum_le_sum fun π _ => ?_)
    rw [load_singleton]
    exact hyw π.1 π.2

/-! ### Planes carrying nobody -/

theorem sum_add_eq_of_eq_off_two {M : Type*} [AddCommMonoid M] {f g : Fin p → M} {i j : Fin p}
    (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k + (g i + g j) = ∑ k, g k + (f i + f j) := by
  classical
  have hj : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  rw [← Finset.add_sum_erase univ f (mem_univ i), ← Finset.add_sum_erase _ f hj,
    ← Finset.add_sum_erase univ g (mem_univ i), ← Finset.add_sum_erase _ g hj,
    Finset.sum_congr rfl fun k hk => h k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)]
  abel

/-- **Filling the planes that carry nobody.** Groups of sizes `2m_k − 1` (empty if `m_k = 0`), with
`Σ m_k = t ≥ p`, give `p` groups of odd sizes and `2t − p` landings in all, taken among the old
ones, each a sub-multiset of an old group: while some `m_j = 0`, a plane with `m_i ≥ 2` gives up two
landings and plane `j` takes one of them. -/
theorem exists_odd_fill {α : Type*} [DecidableEq α] : ∀ (z : ℕ) (Y : Fin p → Multiset α)
    (m : Fin p → ℕ), (univ.filter fun k => m k = 0).card = z →
    (∀ k, Multiset.card (Y k) = 2 * m k - 1) → ∑ k, m k = t → p ≤ t →
    ∃ X : Fin p → Multiset α, (∀ k, Odd (Multiset.card (X k))) ∧
      ∑ k, Multiset.card (X k) = 2 * t - p ∧ ∑ k, X k ≤ ∑ k, Y k ∧ ∀ k, ∃ j, X k ≤ Y j := by
  intro z
  induction z with
  | zero =>
    intro Y m hz hY hm hpt
    have hpos : ∀ k, 1 ≤ m k := fun k => by
      by_contra h
      have : k ∈ univ.filter fun k => m k = 0 := by simp; omega
      rw [Finset.card_eq_zero.mp hz] at this
      simp at this
    refine ⟨Y, fun k => ⟨m k - 1, by rw [hY k]; have := hpos k; omega⟩, ?_, le_rfl,
      fun k => ⟨k, le_rfl⟩⟩
    have h₁ : ∑ k, Multiset.card (Y k) + ∑ _k : Fin p, 1 = 2 * ∑ k, m k := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hY k]; have := hpos k; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h₁
    omega
  | succ z ih =>
    intro Y m hz hY hm hpt
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∈ univ.filter fun k => m k = 0 :=
      Finset.card_pos.mp (by omega)
    have hmj₀ : m j₀ = 0 := (Finset.mem_filter.mp hj₀).2
    -- Some plane carries two passengers or more.
    have hp₀ := j₀.pos
    obtain ⟨i, hi⟩ : ∃ i, 2 ≤ m i := by
      by_contra hcon
      push Not at hcon
      have h₁ := Finset.add_sum_erase univ m (mem_univ j₀)
      have h₂ : ∑ k ∈ univ.erase j₀, m k ≤ ∑ _k ∈ univ.erase j₀, 1 :=
        Finset.sum_le_sum fun k _ => by have := hcon k; omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, Fintype.card_fin] at h₂
      omega
    have hij : i ≠ j₀ := by
      rintro rfl
      omega
    obtain ⟨a, ha⟩ : ∃ a, a ∈ Y i :=
      Multiset.card_pos_iff_exists_mem.mp (by rw [hY i]; omega)
    obtain ⟨Y₁, hY₁⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨b, hb⟩ : ∃ b, b ∈ Y₁ :=
      Multiset.card_pos_iff_exists_mem.mp (by have := hY i; rw [hY₁] at this; simp at this; omega)
    obtain ⟨Y₂, hY₂⟩ := Multiset.exists_cons_of_mem hb
    have hYi : Y i = a ::ₘ b ::ₘ Y₂ := by rw [hY₁, hY₂]
    have hYj₀ : Y j₀ = 0 := Multiset.card_eq_zero.mp (by rw [hY j₀, hmj₀])
    set Y' := Function.update (Function.update Y i Y₂) j₀ {a} with hY'
    set m' := Function.update (Function.update m i (m i - 1)) j₀ 1 with hm'
    have hY'i : Y' i = Y₂ := by simp [Y', hij]
    have hY'j : Y' j₀ = {a} := by simp [Y']
    have hY'k : ∀ k, k ≠ i → k ≠ j₀ → Y' k = Y k := fun k h₁ h₂ => by simp [Y', h₁, h₂]
    have hm'i : m' i = m i - 1 := by simp [m', hij]
    have hm'j : m' j₀ = 1 := by simp [m']
    have hm'k : ∀ k, k ≠ i → k ≠ j₀ → m' k = m k := fun k h₁ h₂ => by simp [m', h₁, h₂]
    obtain ⟨X, hodd, hsize, hsum, hsub⟩ := ih Y' m' (by
        have : (univ.filter fun k => m' k = 0) = (univ.filter fun k => m k = 0).erase j₀ := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h₁ : k = j₀
          · subst h₁
            simp [hm'j]
          by_cases h₂ : k = i
          · subst h₂
            simp only [hm'i]
            omega
          · rw [hm'k k h₂ h₁]
            tauto
        rw [this, Finset.card_erase_of_mem hj₀, hz]
        rfl)
      (fun k => by
        by_cases h₁ : k = j₀
        · subst h₁
          rw [hY'j, hm'j]
          rfl
        by_cases h₂ : k = i
        · subst h₂
          rw [hY'i, hm'i]
          have := hY k
          rw [hYi] at this
          simp at this
          omega
        · rw [hY'k k h₂ h₁, hm'k k h₂ h₁]
          exact hY k)
      (by
        have := sum_add_eq_of_eq_off_two hij (f := m') (g := m) fun k h₁ h₂ => hm'k k h₁ h₂
        rw [hm'i, hm'j, hmj₀] at this
        omega) hpt
    refine ⟨X, hodd, hsize, hsum.trans ?_, fun k => ?_⟩
    · rw [Multiset.le_iff_count]
      intro x
      have := sum_add_eq_of_eq_off_two hij (f := fun k => (Y' k).count x)
        (g := fun k => (Y k).count x) fun k h₁ h₂ => by simp only [hY'k k h₁ h₂]
      simp only [hY'i, hY'j, hYi, hYj₀, Multiset.count_cons, Multiset.count_singleton,
        Multiset.count_zero] at this
      rw [Multiset.count_sum', Multiset.count_sum']
      split_ifs at this <;> omega
    · obtain ⟨j, hj⟩ := hsub k
      by_cases h₁ : j = j₀
      · subst h₁
        refine ⟨i, hj.trans ?_⟩
        rw [hY'j, hYi, Multiset.singleton_le]
        exact Multiset.mem_cons_self _ _
      by_cases h₂ : j = i
      · subst h₂
        refine ⟨j, hj.trans ?_⟩
        rw [hY'i, hYi]
        exact (Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)
      · exact ⟨j, hj.trans (le_of_eq (hY'k j h₂ h₁))⟩

/-! ### The converse -/

/-- **Theorem N5 (converse), for central legs satisfying (H).** Let `p ≤ t`. A plan (of the
variant, in particular a feasible plan) without hand-over whose central legs satisfy (H) gives an
odd partition of `2t − p` landings, taken among the plan's central landings (so of cost at most
the plan's, for every cost function), with every `w(X_k)` at most the makespan. -/
theorem FeasibleAnywhere.exists_oddPartition_of_hubLegs {N : Network n} {P : Plan n t p}
    (hP : FeasibleAnywhere N P) (hnh : NoHandover P) (hH : ∀ k, HubLegs N (P k)) (hpt : p ≤ t) :
    ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧ landings X ≤ planLandings P ∧
      ∀ k, load N.wcross (X k) ≤ planMakespan P := by
  classical
  choose Y hY hcard hload using exists_plane_group hP hnh hH
  obtain ⟨X, hodd, hsize, hsum, hsub⟩ := exists_odd_fill _ Y (fun k => (carried P k).card) rfl
    hcard (sum_card_carried hP hnh) hpt
  refine ⟨X, hodd, hsize, hsum.trans (Finset.sum_le_sum fun k _ => hY k), fun k => ?_⟩
  obtain ⟨j, hj⟩ := hsub k
  have hdur := add_durSum_le_endTime (P j) .ci 0 (hP.planes j).route
    fun ℓ hℓ => ((hP.planes j).flies ℓ hℓ).dep_le_arr
  exact (load_mono _ hj).trans ((hload j).trans (by
    have := endTime_le_planMakespan P j
    omega))

/-- **Theorem N5 under (H)**, for the plans of the variant. -/
theorem FeasibleAnywhere.exists_oddPartition_hub {N : Network n} (hL : N.ATriHub)
    {P : Plan n t p} (hP : FeasibleAnywhere N P) (hnh : NoHandover P) (hpt : p ≤ t) :
    ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧ landings X ≤ planLandings P ∧
      ∀ k, load N.wcross (X k) ≤ planMakespan P :=
  hP.exists_oddPartition_of_hubLegs hnh (fun k => hL.hubLegs (P k)) hpt

/-- **Theorem N5 under (H)**, for feasible plans. -/
theorem Feasible.exists_oddPartition_hub {N : Network n} (hL : N.ATriHub) {P : Plan n t p}
    (hP : Feasible N P) (hnh : NoHandover P) (hpt : p ≤ t) :
    ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧ landings X ≤ planLandings P ∧
      ∀ k, load N.wcross (X k) ≤ planMakespan P :=
  hP.anywhere.exists_oddPartition_hub hL hnh hpt

section Split

variable {N : Network n} (hA : N.A1NS)
include hA

/-- Splitting the central flights through a hub (Step 1 of Theorem 5.3) keeps a plan without
hand-over: each new leg carries the passenger of the leg it replaces, on the same plane. -/
theorem NoHandover.split {P : Plan n t p} (hf : ∀ k, ∀ ℓ ∈ P k, Flies N ℓ) (hnh : NoHandover P) :
    NoHandover (splitPlan N P) := by
  intro π k k' m hm m' hm' hpax hpax'
  obtain ⟨ℓ, hℓ, -, -, hℓpax⟩ := mem_flatMap_split hA (hf k) hm
  obtain ⟨ℓ', hℓ', -, -, hℓpax'⟩ := mem_flatMap_split hA (hf k') hm'
  exact hnh π k k' ℓ hℓ ℓ' hℓ' (hℓpax ▸ hpax) (hℓpax' ▸ hpax')

/-- A plan with its central flights split has no central leg, so (H) holds on its central legs. -/
theorem hubLegs_split {P : Plan n t p} (hf : ∀ k, ∀ ℓ ∈ P k, Flies N ℓ) (k : Fin p) :
    HubLegs N (splitPlan N P k) := by
  intro m hm i j hi hj
  obtain ⟨-, -, -, hc, -⟩ := mem_flatMap_split hA (hf k) hm
  simp [Leg.central, hi, hj] at hc

/-- **Step 1 of Theorem 5.3 for the variant.** Under (A1-NS), splitting the central flights of a
plan of the variant gives a plan of the variant with the same cost for every cost function and a
makespan no larger. -/
theorem FeasibleAnywhere.split {P : Plan n t p} (hP : FeasibleAnywhere N P) :
    FeasibleAnywhere N (splitPlan N P) ∧ (∀ c, planCost c (splitPlan N P) = planCost c P) ∧
      planMakespan (splitPlan N P) ≤ planMakespan P := by
  have hall : allLegs (splitPlan N P) = (allLegs P).flatMap (splitLeg N) := by
    simp only [allLegs, List.flatMap_assoc]
    rfl
  have hflies : ∀ ℓ ∈ allLegs P, Flies N ℓ := fun ℓ hℓ => hP.flies_of_mem_allLegs hℓ
  refine ⟨⟨fun k => ⟨fun m hm => ?_, ?_⟩, fun π => ?_⟩, fun c => ?_, ?_⟩
  · obtain ⟨ℓ, -, h, -⟩ := mem_flatMap_split hA (hP.planes k).flies hm
    exact h
  · exact isRoute_flatMap_split hA (hP.planes k).route (hP.planes k).flies
  · obtain ⟨route, hperm, hroute, hfin⟩ := hP.pax π
    have hrf : ∀ ℓ ∈ route, Flies N ℓ := fun ℓ hℓ =>
      hflies ℓ (List.mem_filter.mp (hperm.mem_iff.mp hℓ)).1
    refine ⟨route.flatMap (splitLeg N), ?_, isRoute_flatMap_split hA hroute hrf, ?_⟩
    · rw [paxLegs, hall, filter_flatMap_split hA π hflies]
      exact hperm.flatMap_right _
    · rw [finalLoc_flatMap_split hA _ hrf]
      exact hfin
  · exact Finset.sum_congr rfl fun k _ => landCost_flatMap_split hA c (hP.planes k).flies
  · exact Finset.sup_le fun k _ =>
      (endTime_flatMap_split hA 0 (hP.planes k).flies).trans (endTime_le_planMakespan P k)

/-- **Theorem N5 under (A1-NS)**, for the plans of the variant: split the central flights, then
apply the theorem to a plan without central legs. -/
theorem FeasibleAnywhere.exists_oddPartition_A1NS {P : Plan n t p} (hP : FeasibleAnywhere N P)
    (hnh : NoHandover P) (hpt : p ≤ t) :
    ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧ landings X ≤ planLandings P ∧
      ∀ k, load N.wcross (X k) ≤ planMakespan P := by
  obtain ⟨hP', hc, hM⟩ := hP.split hA
  have hf : ∀ k, ∀ ℓ ∈ P k, Flies N ℓ := fun k => (hP.planes k).flies
  obtain ⟨X, hodd, hsize, hland, hload⟩ := hP'.exists_oddPartition_of_hubLegs
    (hnh.split hA hf) (hubLegs_split hA hf) hpt
  exact ⟨X, hodd, hsize, hland.trans (planLandings_eq_of_planCost_eq hc).le,
    fun k => (hload k).trans hM⟩

/-- **Theorem N5 under (A1-NS)**, for feasible plans. -/
theorem Feasible.exists_oddPartition_A1NS {P : Plan n t p} (hP : Feasible N P)
    (hnh : NoHandover P) (hpt : p ≤ t) :
    ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧ landings X ≤ planLandings P ∧
      ∀ k, load N.wcross (X k) ≤ planMakespan P :=
  hP.anywhere.exists_oddPartition_A1NS hA hnh hpt

end Split

/-! ### Achievability: the template with crossings only -/

/-- The scheduled configuration of a partition: no drop-off, no pick-up, and the groups as
crossings. -/
def oddSched (X : Groups n p) : Sched n p := ⟨fun _ => [], fun _ => [], X, fun k _ => (k, 0)⟩

theorem oddSched_valid {X : Groups n p} (hodd : ∀ k, Odd (X k).card) : (oddSched X).Valid :=
  ⟨hodd, fun _ _ hl => by simp [oddSched] at hl, fun _ _ _ _ hl => by simp [oddSched] at hl,
    by simp [oddSched]⟩

theorem oddSched_size (X : Groups n p) : (oddSched X).size = size X := by
  simp [Sched.size, oddSched, size]

theorem oddSched_landings (X : Groups n p) : (oddSched X).landings = landings X := by
  simp [Sched.landings, oddSched, landings]

theorem oddSched_tmpl (N : Network n) (X : Groups n p) :
    (oddSched X).tmpl N.d N.dbar = maxLoad N.wcross X := by
  have h : ∀ k, load N.wcross (X k) = load N.d (X k) + load N.dbar (X k) := fun k =>
    load_add_fun N.d N.dbar (X k)
  simp [Sched.tmpl, Sched.load, oddSched, maxLoad, h]

theorem mem_of_pid_headD {ls : List ℕ} {π : Fin t} (h : pid t (ls.headD t) = some π) :
    π.val ∈ ls := by
  unfold pid at h
  split at h
  · rename_i hlt
    obtain rfl := Option.some.inj h
    cases ls with
    | nil => simp at hlt
    | cons a ls => simp
  · cases h

/-- A passenger carried by the crossings `tCrossLegs` is one of their labels. -/
theorem val_mem_of_mem_tCrossLegs (d db : Fin n → ℕ) : ∀ (xs : List (Fin n)) (b : Bool) (τ : ℕ)
    (ls : List ℕ) (ℓ : Leg n t) (π : Fin t), ℓ ∈ tCrossLegs d db xs b τ ls → ℓ.pax = some π →
    π.val ∈ ls
  | [], _, _, _, _, _, h, _ => by simp [tCrossLegs] at h
  | x :: xs, true, τ, ls, ℓ, π, h, hp => by
    simp only [tCrossLegs, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact mem_of_pid_headD hp
    · exact mem_of_pid_headD hp
    · exact List.mem_of_mem_tail (val_mem_of_mem_tCrossLegs d db xs false _ _ ℓ π h hp)
  | x :: xs, false, τ, ls, ℓ, π, h, hp => by
    simp only [tCrossLegs, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · simp at hp
    · simp at hp
    · exact val_mem_of_mem_tCrossLegs d db xs true _ _ ℓ π h hp

/-- The template of a partition has no hand-over: each passenger rides the two legs of one
crossing. -/
theorem noHandover_tmplPlan_oddSched (X : Groups n p) (d db : Fin n → ℕ) :
    NoHandover ((oddSched X).tmplPlan (t := t) d db) := by
  have hmem : ∀ (k : Fin p) (ℓ : Leg n t) (π : Fin t),
      ℓ ∈ (oddSched X).tmplPlan (t := t) d db k → ℓ.pax = some π →
        π.val ∈ (oddSched X).xLabs k := by
    intro k ℓ π h hp
    simp only [Sched.tmplPlan, Sched.dropPart, Sched.pickPart, Sched.crossPart, oddSched,
      List.length_nil, List.finRange_zero, List.flatMap_nil, List.map_nil, List.sum_nil,
      mul_zero, List.nil_append, List.append_nil] at h
    exact val_mem_of_mem_tCrossLegs d db _ _ _ _ ℓ π h hp
  intro π k k' ℓ hℓ ℓ' hℓ' hp hp'
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (hmem k ℓ π hℓ hp)
  obtain ⟨i', hi'⟩ := List.mem_ofFn.mp (hmem k' ℓ' π hℓ' hp')
  have := (oddSched X).labelEquiv.injective (Fin.ext (hi.trans hi'.symm))
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at this
  exact this.1

/-- **Theorem N6 (achievability).** Every odd partition `X` with `|X| = 2t − p` is flown by a
feasible plan without hand-over whose central landings are exactly `X` (so of cost `c(X)` for
every cost function) and whose makespan is `max_k w(X_k)`, for every central table and all
durations: every plane flies its group as crossings, carrying a new passenger on each crossing
from `C_I` to `C_G`. -/
theorem exists_noHandover_plan (N : Network n) {X : Groups n p} (hodd : ∀ k, Odd (X k).card)
    (hsize : size X = 2 * t - p) :
    ∃ P : Plan n t p, Feasible N P ∧ NoHandover P ∧ planLandings P = landings X ∧
      planMakespan P = maxLoad N.wcross X := by
  have hs : (oddSched X).size = 2 * t - p := by rw [oddSched_size, hsize]
  obtain ⟨hF, hL, -, hM⟩ := Sched.tmplPlan_spec (N := N) (t := t) (oddSched_valid hodd) hs
  exact ⟨_, hF, noHandover_tmplPlan_oddSched X N.d N.dbar, hL.trans (oddSched_landings X),
    hM.trans (oddSched_tmpl N X)⟩

/-- **Theorem 5.17(a), with the shape of the plan.** The plan of `exists_noHandover_plan` flies the
group of every plane as crossings from time `0` without waiting: the legs of plane `k` are
`tCrossLegs N.d N.dbar L true 0 ls` for a list `L` of the cities of `X_k`, that is `C_I → x → C_G`
then `C_G → x → C_I` empty, alternately, each leg leaving when the previous one arrives. The
labels `ls` of the passengers carried from `C_I` to `C_G` are distinct passengers, one for each
of the `(|X_k| + 1) / 2` crossings from `C_I`. -/
theorem exists_noHandover_plan_crossings (N : Network n) {X : Groups n p}
    (hodd : ∀ k, Odd (X k).card) (hsize : size X = 2 * t - p) :
    ∃ P : Plan n t p, Feasible N P ∧ NoHandover P ∧ planLandings P = landings X ∧
      planMakespan P = maxLoad N.wcross X ∧
      ∀ k, ∃ (L : List (Fin n)) (ls : List ℕ), (L : Multiset (Fin n)) = X k ∧ ls.Nodup ∧
        2 * ls.length = L.length + 1 ∧ (∀ l ∈ ls, l < t) ∧
        P k = tCrossLegs N.d N.dbar L true 0 ls := by
  have hv := oddSched_valid hodd
  have hs : (oddSched X).size = 2 * t - p := by rw [oddSched_size, hsize]
  obtain ⟨hF, hL, -, hM⟩ := Sched.tmplPlan_spec (N := N) (t := t) hv hs
  refine ⟨_, hF, noHandover_tmplPlan_oddSched X N.d N.dbar, hL.trans (oddSched_landings X),
    hM.trans (oddSched_tmpl N X), fun k => ⟨(oddSched X).crossList k, (oddSched X).xLabs k,
      Multiset.sort_eq _ _, ?_, ?_, ?_, ?_⟩⟩
  · exact List.nodup_ofFn.mpr fun i j h => by
      have := (oddSched X).labelEquiv.injective (Fin.ext h)
      simpa using this
  · obtain ⟨m, hm⟩ := hodd k
    simp only [Sched.xLabs, List.length_ofFn, Sched.nCarry, Sched.crossList, Multiset.length_sort,
      oddSched, hm]
    omega
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    have := ((oddSched X).labelEquiv (.inr ⟨k, i⟩)).isLt
    exact this.trans_eq (hv.count_eq hs).1
  · simp [Sched.tmplPlan, Sched.dropPart, Sched.pickPart, Sched.crossPart, oddSched]

/-! ### The front without hand-over -/

/-- The points `(c(X), max_k w(X_k))` of the odd partitions of `2t − p` landings. -/
def oddPoints (N : Network n) (c : Fin n → ℕ) (t p : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧
    (totalCost c X, maxLoad N.wcross X) = x}

/-- The points of the feasible plans without hand-over. -/
def achievableNH (N : Network n) (c : Fin n → ℕ) (t p : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ P : Plan n t p, Feasible N P ∧ NoHandover P ∧ (planCost c P, planMakespan P) = x}

/-- The points of the plans of the variant (planes ending anywhere) without hand-over. -/
def achievableAnywhereNH (N : Network n) (c : Fin n → ℕ) (t p : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ P : Plan n t p, FeasibleAnywhere N P ∧ NoHandover P ∧ (planCost c P, planMakespan P) = x}

theorem oddPoints_subset_achievableNH (N : Network n) (c : Fin n → ℕ) :
    oddPoints N c t p ⊆ achievableNH N c t p := by
  rintro x ⟨X, hodd, hsize, rfl⟩
  obtain ⟨P, hF, hnh, hL, hM⟩ := exists_noHandover_plan (t := t) N hodd hsize
  exact ⟨P, hF, hnh, by rw [planCost_eq_cost_planLandings, hL, hM, totalCost_eq_cost_landings]⟩

theorem achievableNH_subset_anywhere (N : Network n) (c : Fin n → ℕ) :
    achievableNH N c t p ⊆ achievableAnywhereNH N c t p := by
  rintro x ⟨P, hF, hnh, rfl⟩
  exact ⟨P, hF.anywhere, hnh, rfl⟩

theorem oddPoints_subset_anywhere (N : Network n) (c : Fin n → ℕ) :
    oddPoints N c t p ⊆ achievableAnywhereNH N c t p :=
  (oddPoints_subset_achievableNH N c).trans (achievableNH_subset_anywhere N c)

/-- An odd partition taken among the landings of a plan, with loads at most its makespan, gives
a point of `oddPoints` below the plan's. -/
theorem exists_oddPoint_le {N : Network n} (c : Fin n → ℕ) {P : Plan n t p} {X : Groups n p}
    (hodd : ∀ k, Odd (X k).card) (hsize : size X = 2 * t - p) (hland : landings X ≤ planLandings P)
    (hload : ∀ k, load N.wcross (X k) ≤ planMakespan P) :
    ∃ x ∈ oddPoints N c t p, x ≤ (planCost c P, planMakespan P) :=
  ⟨_, ⟨X, hodd, hsize, rfl⟩, Prod.le_def.mpr
    ⟨by rw [totalCost_eq_cost_landings, planCost_eq_cost_planLandings]; exact cost_mono c hland,
      (maxLoad_le_iff _ _ _).mpr hload⟩⟩

/-- Under (H), with `p ≤ t`, every plan of the variant without hand-over is weakly dominated by an
odd partition. -/
theorem achievableAnywhereNH_dominated_hub {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (hpt : p ≤ t) : ∀ y ∈ achievableAnywhereNH N c t p, ∃ x ∈ oddPoints N c t p, x ≤ y := by
  rintro y ⟨P, hP, hnh, rfl⟩
  obtain ⟨X, hodd, hsize, hland, hload⟩ := hP.exists_oddPartition_hub hL hnh hpt
  exact exists_oddPoint_le c hodd hsize hland hload

/-- Under (A1-NS), with `p ≤ t`, every plan of the variant without hand-over is weakly dominated
by an odd partition. -/
theorem achievableAnywhereNH_dominated_A1NS {N : Network n} (hA : N.A1NS) (c : Fin n → ℕ)
    (hpt : p ≤ t) : ∀ y ∈ achievableAnywhereNH N c t p, ∃ x ∈ oddPoints N c t p, x ≤ y := by
  rintro y ⟨P, hP, hnh, rfl⟩
  obtain ⟨X, hodd, hsize, hland, hload⟩ := hP.exists_oddPartition_A1NS hA hnh hpt
  exact exists_oddPoint_le c hodd hsize hland hload

/-- **Theorem N7 (the front without hand-over), under (H).** With `p ≤ t` and the hub triangles
through `C_I`, whatever `d̄`, the front of the feasible plans without hand-over is the set of the
minimal points of the odd partitions of `2t − p` landings. -/
theorem minimal_achievableNH_iff_oddPoints_hub {N : Network n} (hL : N.ATriHub)
    (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievableNH N c t p) x ↔ Minimal (· ∈ oddPoints N c t p) x :=
  (minimal_iff_of_subset_of_dominated (oddPoints_subset_achievableNH N c)
    (fun y hy => achievableAnywhereNH_dominated_hub hL c hpt y
      (achievableNH_subset_anywhere N c hy)) x).symm

/-- **Theorem N7, planes ending anywhere, under (H).** -/
theorem minimal_achievableAnywhereNH_iff_oddPoints_hub {N : Network n} (hL : N.ATriHub)
    (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievableAnywhereNH N c t p) x ↔ Minimal (· ∈ oddPoints N c t p) x :=
  (minimal_iff_of_subset_of_dominated (oddPoints_subset_anywhere N c)
    (achievableAnywhereNH_dominated_hub hL c hpt) x).symm

/-- **Theorem N7 under (A1-NS).** -/
theorem minimal_achievableNH_iff_oddPoints_A1NS {N : Network n} (hA : N.A1NS)
    (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievableNH N c t p) x ↔ Minimal (· ∈ oddPoints N c t p) x :=
  (minimal_iff_of_subset_of_dominated (oddPoints_subset_achievableNH N c)
    (fun y hy => achievableAnywhereNH_dominated_A1NS hA c hpt y
      (achievableNH_subset_anywhere N c hy)) x).symm

/-- **Theorem N7, planes ending anywhere, under (A1-NS).** -/
theorem minimal_achievableAnywhereNH_iff_oddPoints_A1NS {N : Network n} (hA : N.A1NS)
    (c : Fin n → ℕ) (hpt : p ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievableAnywhereNH N c t p) x ↔ Minimal (· ∈ oddPoints N c t p) x :=
  (minimal_iff_of_subset_of_dominated (oddPoints_subset_anywhere N c)
    (achievableAnywhereNH_dominated_A1NS hA c hpt) x).symm

/-! ### `E_odd` and the dynamic program over odd groups -/

/-- `oddCost G j u`: the cheapest way to give `j` planes `u` landings in all, each plane an odd
number of them, a plane with `m` landings costing `G m`. -/
def oddCost (G : ℕ → WithTop ℕ) : ℕ → ℕ → WithTop ℕ
  | 0, u => if u = 0 then 0 else ⊤
  | j + 1, u =>
    (range u).inf fun m => if m % 2 = 0 then G (m + 1) + oddCost G j (u - (m + 1)) else ⊤

/-- `oddCost` only reads `G` on `1, …, u`. -/
theorem oddCost_congr {G G' : ℕ → WithTop ℕ} :
    ∀ (j u : ℕ), (∀ m, 1 ≤ m → m ≤ u → G m = G' m) → oddCost G j u = oddCost G' j u
  | 0, _, _ => rfl
  | j + 1, u, h => by
    simp only [oddCost]
    refine Finset.inf_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [h (m + 1) (by omega) (by omega), oddCost_congr j _ fun m' h₁ h₂ => h m' h₁ (by omega)]

/-- The DP is a lower bound, list form: for groups `ys` of odd sizes, each of cost at least
`G |y|`, `oddCost G |ys| (Σ |y|) ≤ Σ c(y)`. -/
theorem oddCost_le (G : ℕ → WithTop ℕ) (c : Fin n → ℕ) :
    ∀ ys : List (Multiset (Fin n)), (∀ y ∈ ys, Odd y.card ∧ G y.card ≤ cost c y) →
      oddCost G ys.length (ys.map Multiset.card).sum ≤ ((ys.map (cost c)).sum : ℕ)
  | [], _ => by simp [oddCost]
  | y :: ys, h => by
    obtain ⟨⟨r, hr⟩, hGy⟩ := h y List.mem_cons_self
    have ih := oddCost_le G c ys fun y' hy' => h y' (List.mem_cons_of_mem _ hy')
    simp only [List.length_cons, List.map_cons, List.sum_cons, oddCost]
    have hm : y.card - 1 ∈ range (y.card + (ys.map Multiset.card).sum) := by
      rw [Finset.mem_range]
      omega
    refine (Finset.inf_le hm).trans ?_
    have h₁ : y.card - 1 + 1 = y.card := by omega
    have h₂ : (y.card - 1) % 2 = 0 := by omega
    simp only [h₂, ↓reduceIte, h₁, Nat.add_sub_cancel_left, Nat.cast_add]
    exact add_le_add hGy ih

/-- Every finite value of the DP over the one-plane table is the cost of a list of groups of odd
sizes, of the right number and total size, with loads at most `T`. -/
theorem oddCost_attained (w c : Fin n → ℕ) (T : ℕ) : ∀ (j u v : ℕ),
    oddCost (fun m => oneplane w c m T) j u = v →
    ∃ L : List (Multiset (Fin n)), L.length = j ∧ (L.map Multiset.card).sum = u ∧
      (∀ y ∈ L, Odd y.card ∧ load w y ≤ T) ∧ (L.map (cost c)).sum = v
  | 0, u, v, h => by
    simp only [oddCost] at h
    split_ifs at h with hu
    · subst hu
      exact ⟨[], rfl, rfl, by simp, by simpa using WithTop.coe_injective h⟩
    · exact absurd h WithTop.top_ne_coe
  | j + 1, u, v, h => by
    simp only [oddCost] at h
    obtain ⟨m, hm, hm'⟩ := exists_mem_eq_of_inf_eq _ _ h
    rw [Finset.mem_range] at hm
    split_ifs at hm' with hpar
    · obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hm'
      obtain ⟨L, hlen, hsum, hL, hcost⟩ := oddCost_attained w c T j (u - (m + 1)) b hb.symm
      have hne : oneplane w c (m + 1) T ≠ ⊤ := by
        rw [← ha]
        exact WithTop.coe_ne_top
      obtain ⟨Y, hY, hYload, hYcost⟩ := exists_cost_eq_oneplane hne
      have hYa : cost c Y = a := by
        rw [hYcost] at ha
        exact (WithTop.coe_injective ha).symm
      refine ⟨Y :: L, by simp [hlen], ?_, fun y hy => ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hY, hsum]
        omega
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨⟨m / 2, by omega⟩, hYload⟩
        · exact hL y hy
      · simp only [List.map_cons, List.sum_cons, hYa, hcost]
        exact_mod_cast hab
    · exact absurd hm' WithTop.top_ne_coe

/-- `E_odd(T)`: the least cost of an odd partition of `2t − p` landings into `p` groups whose
weights `w(X_k)` are all at most `T` (`⊤` if there is none). -/
noncomputable def minCostOdd (w c : Fin n → ℕ) (t p T : ℕ) : WithTop ℕ :=
  sInf {x | ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧
    (∀ k, load w (X k) ≤ T) ∧ (totalCost c X : WithTop ℕ) = x}

theorem minCostOdd_le (w c : Fin n → ℕ) {t T : ℕ} {X : Groups n p} (hodd : ∀ k, Odd (X k).card)
    (hsize : size X = 2 * t - p) (hT : ∀ k, load w (X k) ≤ T) :
    minCostOdd w c t p T ≤ totalCost c X :=
  sInf_le ⟨X, hodd, hsize, hT, rfl⟩

/-- `E_odd(T)` is attained when it is finite. -/
theorem minCostOdd_attained (w c : Fin n → ℕ) {t T C : ℕ} (h : minCostOdd w c t p T = C) :
    ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧ (∀ k, load w (X k) ≤ T) ∧
      totalCost c X = C := by
  set S : Set (WithTop ℕ) := {x | ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧
    (∀ k, load w (X k) ≤ T) ∧ (totalCost c X : WithTop ℕ) = x} with hS
  have hne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : minCostOdd w c t p T = ⊤ := by
      change sInf S = ⊤
      rw [hne, sInf_empty]
    rw [this] at h
    exact WithTop.top_ne_coe h
  obtain ⟨X, hodd, hsize, hT, hcost⟩ := csInf_mem hne
  exact ⟨X, hodd, hsize, hT, WithTop.coe_injective (hcost.trans h)⟩

/-- `E_odd` is non-increasing. -/
theorem minCostOdd_antitone (w c : Fin n → ℕ) (t p : ℕ) : Antitone (minCostOdd w c t p) :=
  fun _ _ hTT' => sInf_le_sInf fun _ ⟨X, hodd, hsize, hT, hx⟩ =>
    ⟨X, hodd, hsize, fun k => (hT k).trans hTT', hx⟩

/-- **The DP over odd groups is exact** (Proposition N8): over the one-plane table for the weight
`w`, it is `E_odd(T)`. -/
theorem oddCost_eq_minCostOdd (w c : Fin n → ℕ) (t T : ℕ) :
    oddCost (fun m => oneplane w c m T) p (2 * t - p) = minCostOdd w c t p T := by
  apply le_antisymm
  · refine le_sInf fun x ⟨X, hodd, hsize, hload, hx⟩ => hx ▸ ?_
    have := oddCost_le (fun m => oneplane w c m T) c (List.ofFn X) fun y hy => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      exact ⟨hodd k, oneplane_le_cost rfl (hload k)⟩
    simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at this
    rw [← hsize]
    exact this
  · generalize hv : oddCost (fun m => oneplane w c m T) p (2 * t - p) = v
    cases v using WithTop.recTopCoe with
    | top => exact le_top
    | coe v =>
      obtain ⟨L, hlen, hsum, hL, hcost⟩ := oddCost_attained w c T p (2 * t - p) v hv
      have hLmap : (List.finRange p).map (fun k : Fin p => L.getD k 0) = L :=
        map_finRange_getD L 0 hlen
      have hmem : ∀ k : Fin p, L.getD k 0 ∈ L := fun k => by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      refine (minCostOdd_le w c (X := fun k => L.getD k 0) (fun k => (hL _ (hmem k)).1) ?_
        fun k => (hL _ (hmem k)).2).trans (le_of_eq ?_)
      · rw [size, Fin.sum_univ_def, ← hsum]
        conv_rhs => rw [← hLmap]
        rw [List.map_map]
        rfl
      · rw [totalCost, Fin.sum_univ_def, ← hcost]
        conv_rhs => rw [← hLmap]
        rw [List.map_map]
        rfl

/-! ### Memoised rows -/

/-- Row `j + 1` of the DP over odd groups from row `j`, for `u = 0, …, s`. -/
def oddNextRow (G : ℕ → WithTop ℕ) (s : ℕ) (prev : Array (WithTop ℕ)) : Array (WithTop ℕ) :=
  Array.ofFn (n := s + 1) fun u =>
    minUpTo (fun m => if m % 2 = 0 then G (m + 1) + prev.getD (u - (m + 1)) ⊤ else ⊤) u

/-- Row `j` of the DP over odd groups, for `u = 0, …, s`. -/
def oddRow (G : ℕ → WithTop ℕ) (s : ℕ) : ℕ → Array (WithTop ℕ)
  | 0 => Array.ofFn (n := s + 1) fun u => if (u : ℕ) = 0 then 0 else ⊤
  | j + 1 => oddNextRow G s (oddRow G s j)

theorem oddRow_getD (G : ℕ → WithTop ℕ) {s : ℕ} : ∀ (j : ℕ) {u : ℕ}, u ≤ s →
    (oddRow G s j).getD u ⊤ = oddCost G j u
  | 0, u, hu => by
    simp [oddRow, oddCost, Array.getD_eq_getD_getElem?, show u < s + 1 by omega]
  | j + 1, u, hu => by
    simp only [oddRow, oddNextRow, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      show u < s + 1 by omega, oddCost]
    simp only [dite_true, Option.getD_some, minUpTo_eq]
    refine Finset.inf_congr rfl fun m hm => ?_
    split_ifs
    · rw [← Array.getD_eq_getD_getElem?, oddRow_getD G j (by omega)]
    · rfl

/-- `E_odd` at level `T` from a one-plane table with rows `0, …, s` and columns `0, …, Tmax`
(`⊤` above `Tmax`). -/
def oddBoundAt (p s Tmax : ℕ) (table : Array (Array (WithTop ℕ))) (T : ℕ) : WithTop ℕ :=
  if T ≤ Tmax then (oddRow (fun m => (table.getD m #[]).getD T ⊤) s p).getD s ⊤ else ⊤

/-- **The memoised DP is `E_odd`**, at every level up to `Tmax`. -/
theorem oddBoundAt_eq_minCostOdd (w c : Fin n → ℕ) {t Tmax T : ℕ} (hT : T ≤ Tmax) :
    oddBoundAt p (2 * t - p) Tmax (oneplaneTable w c Tmax (2 * t - p)) T =
      minCostOdd w c t p T := by
  unfold oddBoundAt
  rw [ite_eq_left hT, oddRow_getD _ p le_rfl,
    oddCost_congr (G' := fun m => oneplane w c m T) p _ fun m _ hm => oneplaneTable_getD w c hm hT,
    oddCost_eq_minCostOdd]

/-! ### The front from `E_odd` -/

/-- `E_odd(T) ≤ C` iff some odd partition of `2t − p` landings with weights at most `T` costs at
most `C`. -/
theorem minCostOdd_le_coe_iff (w c : Fin n → ℕ) {t T C : ℕ} :
    minCostOdd w c t p T ≤ C ↔ ∃ X : Groups n p, (∀ k, Odd (X k).card) ∧ size X = 2 * t - p ∧
      (∀ k, load w (X k) ≤ T) ∧ totalCost c X ≤ C := by
  constructor
  · intro h
    obtain ⟨C', hC'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    obtain ⟨X, hodd, hsize, hload, hcost⟩ := minCostOdd_attained w c hC'.symm
    refine ⟨X, hodd, hsize, hload, ?_⟩
    rw [hcost]
    exact WithTop.coe_le_coe.mp (hC' ▸ h)
  · rintro ⟨X, hodd, hsize, hload, hcost⟩
    exact (minCostOdd_le w c hodd hsize hload).trans (WithTop.coe_le_coe.mpr hcost)

/-- **The minimal points of the odd partitions** are the breakpoints of `E_odd`: `(C, M)` is
minimal iff `E_odd(M) = C` and `E_odd(T') > C` for every `T' < M`. The levels are makespans. -/
theorem minimal_oddPoints_iff (N : Network n) (c : Fin n → ℕ) {t : ℕ} (C M : ℕ) :
    Minimal (· ∈ oddPoints N c t p) (C, M) ↔
      minCostOdd N.wcross c t p M = C ∧
        ∀ T' < M, (C : WithTop ℕ) < minCostOdd N.wcross c t p T' := by
  constructor
  · rintro ⟨⟨X, hodd, hsize, hx⟩, hmin⟩
    simp only [Prod.mk.injEq] at hx
    obtain ⟨hC, hM⟩ := hx
    have hbelow : ∀ {T' C'}, (∃ X' : Groups n p, (∀ k, Odd (X' k).card) ∧ size X' = 2 * t - p ∧
        (∀ k, load N.wcross (X' k) ≤ T') ∧ totalCost c X' ≤ C') → C' ≤ C → T' ≤ M →
        C ≤ C' ∧ M ≤ T' := by
      rintro T' C' ⟨X', hodd', hsize', hload', hcost'⟩ hC' hT'
      have hml : maxLoad N.wcross X' ≤ T' := (maxLoad_le_iff _ _ _).mpr hload'
      have := hmin (y := (totalCost c X', maxLoad N.wcross X')) ⟨X', hodd', hsize', rfl⟩
        (Prod.le_def.mpr ⟨hcost'.trans hC', hml.trans hT'⟩)
      rw [Prod.le_def] at this
      exact ⟨this.1.trans hcost', this.2.trans hml⟩
    refine ⟨le_antisymm ?_ ?_, fun T' hT' => ?_⟩
    · rw [← hC, ← hM]
      exact minCostOdd_le N.wcross c hodd hsize (load_le_maxLoad N.wcross X)
    · by_contra hlt
      push Not at hlt
      obtain ⟨C', hC'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hC'' : ((C' : ℕ) : WithTop ℕ) = minCostOdd N.wcross c t p M := hC'
      rw [← hC''] at hlt
      have hlt' : C' < C := by exact_mod_cast hlt
      have := hbelow ((minCostOdd_le_coe_iff N.wcross c).mp hC''.symm.le) hlt'.le le_rfl
      omega
    · by_contra hle
      push Not at hle
      have := hbelow ((minCostOdd_le_coe_iff N.wcross c).mp hle) le_rfl hT'.le
      omega
  · rintro ⟨hE, hlt⟩
    obtain ⟨X, hodd, hsize, hload, hcost⟩ := minCostOdd_attained N.wcross c hE
    have hml : maxLoad N.wcross X ≤ M := (maxLoad_le_iff _ _ _).mpr hload
    have hT : maxLoad N.wcross X = M := by
      by_contra hne
      have := hlt (maxLoad N.wcross X) (by omega)
      rw [← hcost] at this
      exact absurd (minCostOdd_le N.wcross c hodd hsize (load_le_maxLoad N.wcross X))
        (not_le.mpr this)
    refine ⟨⟨X, hodd, hsize, by rw [hcost, hT]⟩, ?_⟩
    rintro ⟨C', M'⟩ ⟨X', hodd', hsize', hx'⟩ hle
    simp only [Prod.mk.injEq] at hx'
    obtain ⟨rfl, rfl⟩ := hx'
    rw [Prod.le_def] at hle ⊢
    have h₁ := minCostOdd_le N.wcross c hodd' hsize' (load_le_maxLoad N.wcross X')
    have h₂ : M ≤ maxLoad N.wcross X' := by
      by_contra hlt'
      push Not at hlt'
      have := hlt _ hlt'
      exact absurd (h₁.trans (WithTop.coe_le_coe.mpr hle.1)) (not_le.mpr this)
    refine ⟨?_, h₂⟩
    have h₃ := minCostOdd_le N.wcross c hodd' hsize' fun k =>
      (load_le_maxLoad N.wcross X' k).trans hle.2
    rw [hE] at h₃
    exact_mod_cast h₃

/-- A breakpoint of `E_odd` lies at a level at most `(2t − p) · w_max`. -/
theorem breakpoint_le_odd (w c : Fin n → ℕ) {t T C : ℕ} (hE : minCostOdd w c t p T = C)
    (hlt : ∀ T' < T, (C : WithTop ℕ) < minCostOdd w c t p T') :
    T ≤ (2 * t - p) * maxDur w := by
  by_contra hT
  push Not at hT
  obtain ⟨X, hodd, hsize, -, hcost⟩ := minCostOdd_attained w c hE
  have hload : ∀ k, load w (X k) ≤ (2 * t - p) * maxDur w := fun k => by
    refine (load_le_card_mul_maxDur w (X k)).trans (Nat.mul_le_mul_right _ ?_)
    rw [← hsize, size]
    exact Finset.single_le_sum (f := fun k => (X k).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have := hlt _ hT
  rw [← hcost] at this
  exact absurd (minCostOdd_le w c hodd hsize hload) (not_le.mpr this)

/-! ### The verified solver -/

/-- **The solver for the front without hand-over.** With the weights `w = d + d̄`, the costs `c`,
`t` passengers and `p` planes: the breakpoints `(E_odd(T), T)` of `E_odd`, by increasing makespan,
found by splitting intervals (`breakpoints`) on the levels `0, …, (2t − p) · w_max`; at each level
`E_odd` is the DP over odd groups (`oddBoundAt`) on the one-plane table for `w`, computed once.
`breakpoints` reports a level `T` as `2T`, so the second coordinate is halved. -/
def solveFrontNH (w c : Fin n → ℕ) (t p : ℕ) : List (ℕ × ℕ) :=
  let s := 2 * t - p
  let Tmax := s * maxDur w
  let table := oneplaneTable w c Tmax s
  (breakpoints (oddBoundAt p s Tmax table) 0 Tmax).map fun x => (x.1, x.2 / 2)

/-- The solver is the scan of every level of `E_odd`. -/
theorem solveFrontNH_eq (w c : Fin n → ℕ) (t p : ℕ) :
    solveFrontNH w c t p = (scanFront (minCostOdd w c t p) 0 ((2 * t - p) * maxDur w + 1) ⊤).map
      fun x => (x.1, x.2 / 2) := by
  unfold solveFrontNH
  dsimp only
  rw [breakpoints_eq_scanFront _ (Nat.zero_le _) fun T T' _ h₂ h₃ => by
      rw [oddBoundAt_eq_minCostOdd w c h₃, oddBoundAt_eq_minCostOdd w c (h₂.trans h₃)]
      exact minCostOdd_antitone w c t p h₂,
    scanFront_congr 0 _ ⊤ fun T _ h₂ => oddBoundAt_eq_minCostOdd w c (by omega),
    Nat.sub_zero]

/-- **The solver lists exactly the minimal points of the odd partitions.** -/
theorem mem_solveFrontNH_iff (N : Network n) (c : Fin n → ℕ) {t : ℕ} (x : ℕ × ℕ) :
    x ∈ solveFrontNH N.wcross c t p ↔ Minimal (· ∈ oddPoints N c t p) x := by
  obtain ⟨C, M⟩ := x
  rw [solveFrontNH_eq, List.mem_map, minimal_oddPoints_iff]
  constructor
  · rintro ⟨⟨C', M'⟩, hmem, heq⟩
    obtain ⟨T, -, -, hM', hE, -, hlt⟩ := (mem_scanFront _ 0 _ ⊤ C' M').mp hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [hM', Nat.mul_div_cancel_left _ two_pos]
    exact ⟨hE, fun T' hT' => hlt T' (Nat.zero_le _) hT'⟩
  · rintro ⟨hE, hlt⟩
    have hT := breakpoint_le_odd N.wcross c hE hlt
    refine ⟨(C, 2 * M), (mem_scanFront _ 0 _ ⊤ C (2 * M)).mpr
      ⟨M, Nat.zero_le _, by omega, rfl, hE, WithTop.coe_lt_top C, fun T' _ hT' => hlt T' hT'⟩, ?_⟩
    simp

/-- **The solver is the Pareto front of the odd partitions**, with no assumption. -/
theorem solveFrontNH_isParetoFront_odd (N : Network n) (c : Fin n → ℕ) {t : ℕ} :
    IsParetoFront (oddPoints N c t p) (solveFrontNH N.wcross c t p) := by
  classical
  refine ⟨fun x hx => ((mem_solveFrontNH_iff N c x).mp hx).prop, fun y hy => ?_, ?_⟩
  · obtain ⟨X, hodd, hsize, rfl⟩ := hy
    set T := maxLoad N.wcross X with hTdef
    have hET : minCostOdd N.wcross c t p T ≤ totalCost c X :=
      minCostOdd_le N.wcross c hodd hsize (load_le_maxLoad N.wcross X)
    obtain ⟨C₀, hC₀⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hET)
    have hC₀' : minCostOdd N.wcross c t p T = ((C₀ : ℕ) : WithTop ℕ) := hC₀.symm
    have hex : ∃ T', minCostOdd N.wcross c t p T' ≤ minCostOdd N.wcross c t p T := ⟨T, le_rfl⟩
    set T₁ := Nat.find hex with hT₁
    have hT₁T : T₁ ≤ T := Nat.find_min' hex le_rfl
    have hE₁ : minCostOdd N.wcross c t p T₁ = C₀ := by
      rw [← hC₀']
      exact le_antisymm (Nat.find_spec hex) (minCostOdd_antitone N.wcross c t p hT₁T)
    have hlt : ∀ T' < T₁, ((C₀ : ℕ) : WithTop ℕ) < minCostOdd N.wcross c t p T' := fun T' hT' => by
      rw [← hC₀']
      exact not_le.mp (Nat.find_min hex hT')
    refine ⟨(C₀, T₁), (mem_solveFrontNH_iff N c _).mpr
      ((minimal_oddPoints_iff N c C₀ T₁).mpr ⟨hE₁, hlt⟩), Prod.le_def.mpr ⟨?_, hT₁T⟩⟩
    rw [hC₀'] at hET
    exact_mod_cast hET
  · rw [solveFrontNH_eq, List.pairwise_map]
    have hpw := (scanFront_pairwise (minCostOdd N.wcross c t p) 0
      ((2 * t - p) * maxDur N.wcross + 1) ⊤).2
    refine hpw.imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨Ta, -, -, ha2, -⟩ := (mem_scanFront _ 0 _ ⊤ a.1 a.2).mp ha
    obtain ⟨Tb, -, -, hb2, -⟩ := (mem_scanFront _ 0 _ ⊤ b.1 b.2).mp hb
    have h₁ : a.2 / 2 < b.2 / 2 := by omega
    exact ⟨fun hle => absurd (Prod.le_def.mp hle).1 (not_le.mpr hab.2),
      fun hle => absurd (Prod.le_def.mp hle).2 (not_le.mpr h₁)⟩

/-- **The verified solver, under (H).** With `p ≤ t` and the hub triangles through `C_I`,
whatever `d̄`, `solveFrontNH (d + d̄) c t p` is the Pareto front of the feasible plans without
hand-over. -/
theorem solveFrontNH_isParetoFront_hub {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (hpt : p ≤ t) : IsParetoFront (achievableNH N c t p) (solveFrontNH N.wcross c t p) :=
  (isParetoFront_iff_of_subset_of_dominated (oddPoints_subset_achievableNH N c)
    (fun y hy => achievableAnywhereNH_dominated_hub hL c hpt y
      (achievableNH_subset_anywhere N c hy)) _).mp (solveFrontNH_isParetoFront_odd N c)

/-- **The verified solver, planes ending anywhere, under (H).** -/
theorem solveFrontNH_isParetoFront_anywhere_hub {N : Network n} (hL : N.ATriHub)
    (c : Fin n → ℕ) (hpt : p ≤ t) :
    IsParetoFront (achievableAnywhereNH N c t p) (solveFrontNH N.wcross c t p) :=
  (isParetoFront_iff_of_subset_of_dominated (oddPoints_subset_anywhere N c)
    (achievableAnywhereNH_dominated_hub hL c hpt) _).mp (solveFrontNH_isParetoFront_odd N c)

/-- **The verified solver, under (A1-NS).** -/
theorem solveFrontNH_isParetoFront_A1NS {N : Network n} (hA : N.A1NS) (c : Fin n → ℕ)
    (hpt : p ≤ t) : IsParetoFront (achievableNH N c t p) (solveFrontNH N.wcross c t p) :=
  (isParetoFront_iff_of_subset_of_dominated (oddPoints_subset_achievableNH N c)
    (fun y hy => achievableAnywhereNH_dominated_A1NS hA c hpt y
      (achievableNH_subset_anywhere N c hy)) _).mp (solveFrontNH_isParetoFront_odd N c)

/-- **The verified solver, planes ending anywhere, under (A1-NS).** -/
theorem solveFrontNH_isParetoFront_anywhere_A1NS {N : Network n} (hA : N.A1NS)
    (c : Fin n → ℕ) (hpt : p ≤ t) :
    IsParetoFront (achievableAnywhereNH N c t p) (solveFrontNH N.wcross c t p) :=
  (isParetoFront_iff_of_subset_of_dominated (oddPoints_subset_anywhere N c)
    (achievableAnywhereNH_dominated_A1NS hA c hpt) _).mp (solveFrontNH_isParetoFront_odd N c)

/-- **Proposition N8, the front from `E_odd`, under (H).** `(C, M)` is on the front of the
feasible plans without hand-over iff `E_odd(M) = C` and `E_odd(T') > C` for every `T' < M`. -/
theorem minimal_achievableNH_iff_minCostOdd_hub {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (hpt : p ≤ t) (C M : ℕ) :
    Minimal (· ∈ achievableNH N c t p) (C, M) ↔
      minCostOdd N.wcross c t p M = C ∧ ∀ T' < M, (C : WithTop ℕ) < minCostOdd N.wcross c t p T' :=
  (minimal_achievableNH_iff_oddPoints_hub hL c hpt (C, M)).trans (minimal_oddPoints_iff N c C M)

/-- **Proposition N8, the front from `E_odd`, under (A1-NS).** -/
theorem minimal_achievableNH_iff_minCostOdd_A1NS {N : Network n} (hA : N.A1NS) (c : Fin n → ℕ)
    (hpt : p ≤ t) (C M : ℕ) :
    Minimal (· ∈ achievableNH N c t p) (C, M) ↔
      minCostOdd N.wcross c t p M = C ∧ ∀ T' < M, (C : WithTop ℕ) < minCostOdd N.wcross c t p T' :=
  (minimal_achievableNH_iff_oddPoints_A1NS hA c hpt (C, M)).trans (minimal_oddPoints_iff N c C M)

/-- Under (S), the crossing weight is twice the duration. -/
theorem Network.wcross_of_sym {N : Network n} (hS : N.dbar = N.d) :
    N.wcross = fun i => 2 * N.d i := by
  funext i
  simp [Network.wcross, hS, two_mul]

/-! ### One plane -/

/-- With one plane, no passenger changes plane. -/
theorem noHandover_of_one (P : Plan n t 1) : NoHandover P :=
  fun _ k k' _ _ _ _ _ _ => Subsingleton.elim k k'

/-- With one plane, the plans without hand-over are all the plans. -/
theorem achievableNH_one (N : Network n) (c : Fin n → ℕ) :
    achievableNH N c t 1 = achievable N c t 1 := by
  ext x
  exact ⟨fun ⟨P, hP, _, hx⟩ => ⟨P, hP, hx⟩, fun ⟨P, hP, hx⟩ => ⟨P, hP, noHandover_of_one P, hx⟩⟩

/-- **The front of one plane, under (H).** With one plane and `1 ≤ t`, under the hub triangles
through `C_I` alone (whatever `d̄`, aligned or crossed), the front of all the feasible plans is the
set of the minimal points of the odd multisets of `2t − 1` landings. -/
theorem minimal_achievable_iff_oddPoints_one_hub {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (ht : 1 ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c t 1) x ↔ Minimal (· ∈ oddPoints N c t 1) x := by
  rw [← achievableNH_one]
  exact minimal_achievableNH_iff_oddPoints_hub hL c ht x

/-- **The solver for one plane, under (H).** With one plane and `1 ≤ t`, under the hub triangles
through `C_I` alone (whatever `d̄`, aligned or crossed), `solveFrontNH (d + d̄) c t 1` is the Pareto
front of all the feasible plans: the odd multisets of `2t − 1` landings. -/
theorem solveFrontNH_isParetoFront_one_hub {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (ht : 1 ≤ t) : IsParetoFront (achievable N c t 1) (solveFrontNH N.wcross c t 1) := by
  rw [← achievableNH_one]
  exact solveFrontNH_isParetoFront_hub hL c ht

end ZenoFront
