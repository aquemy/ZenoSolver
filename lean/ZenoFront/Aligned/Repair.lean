/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Aligned.FullPaths

/-!
# Re-pairing the full paths (Lemma 4.1 of the aligned proof)

Fix a leg system, the hub triangles (T) and an aligned instance
(`doc/theory/aligned-conjecture.md`, §4). The hub departures (starts of segments) and the hub
arrivals (ends of segments) of the plan are paired again: `LegSys.OK.mate s` is the end paired
with the start `s`. Off the full paths a start keeps the end of its segment. On a full path
`γ_0 → ⋯ → γ_{m+1}` with starts `s_i`, ends `e_i` and passengers `π_0, …, π_m` (`π_i` rides from
`s_i` to `e_{i+1}`), let `u` be the city of the first hand-off of `π_0` and `v` that of the last
hand-off of `π_m` (Lemma 3.1).

* **(R)**, if `d̄_u ≤ d̄_v` (`LegSys.OK.ModeR`): with `j'` in `1..m+1` of latest `φ(e_{j'})`
  (`LegSys.OK.pivR`), the pairs are `(s_i, e_i)` for `i < j'`, `(s_i, e_{i+1})` for
  `j' ≤ i ≤ m`, and `(s_{m+1}, e_{j'})`.
* **(F)**, otherwise, when `d_v ≤ d_u` by alignment: with `j` in `0..m` of earliest `σ(s_j)`
  (`LegSys.OK.pivF`), the pairs are `(s_i, e_{i+1})` for `i < j`, `(s_j, e_0)`, and
  `(s_i, e_i)` for `j < i ≤ m + 1`.

Both are `seg` after a cycle of the starts of the path: `s_{j'} → ⋯ → s_{m+1} → s_{j'}` for (R)
and `s_0 → ⋯ → s_j → s_0` for (F) (`LegSys.OK.cyc`). The cycles of different full paths move
different starts, and `LegSys.OK.shift` is their product, so `mate` is a bijection between the
starts and the ends, like `seg`.

## Main results

* `ZenoFront.LegSys.OK.ModeR`, `ZenoFront.LegSys.OK.pivR`, `ZenoFront.LegSys.OK.pivF`: the
  choice between (R) and (F) and their pivots.
* `ZenoFront.LegSys.OK.shift`, `ZenoFront.LegSys.OK.mate`: the re-pairing.
* `ZenoFront.LegSys.OK.FullHead.shift_nth_R`, `ZenoFront.LegSys.OK.FullHead.shift_nth_F`,
  `ZenoFront.LegSys.OK.shift_of_not_onFull`: its values.
-/

@[expose] public section

namespace ZenoFront

open Finset

/-! ### Cycles on a part of a list -/

section ListCycles

variable {α : Type*}

theorem getD_drop_add (l : List α) (d : α) (j k : ℕ) :
    (l.drop j).getD k d = l.getD (j + k) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_take_of_lt (l : List α) (d : α) {j k : ℕ} (hk : k < j) :
    (l.take j).getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD_mem_drop_iff (l : List α) (hnd : l.Nodup) (d : α) {j i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l.drop j ↔ j ≤ i := by
  rw [List.getD_eq_getElem _ d hi, List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_drop, ← List.getElem?_eq_getElem hi] at hk
    have hlt : j + k < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hi] at hk
      cases hk
    have := (hnd.getElem?_inj hlt).mp hk
    omega
  · intro hji
    exact ⟨i - j, by rw [List.getElem?_drop, show j + (i - j) = i by omega,
      List.getElem?_eq_getElem hi]⟩

theorem getD_mem_take_iff (l : List α) (hnd : l.Nodup) (d : α) {j i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l.take j ↔ i < j := by
  rw [List.getD_eq_getElem _ d hi, List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_take, ← List.getElem?_eq_getElem hi] at hk
    split_ifs at hk with hkj
    · have hlt : k < l.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hi] at hk
        cases hk
      have := (hnd.getElem?_inj hlt).mp hk
      omega
    · rw [List.getElem?_eq_getElem hi] at hk
      cases hk
  · intro hij
    exact ⟨i, by rw [List.getElem?_take, ite_eq_left hij, List.getElem?_eq_getElem hi]⟩

variable [DecidableEq α]

/-- The cycle of the end of a list, from place `j`: every element goes to the next one, and the
last one to the one at place `j`. -/
theorem formPerm_drop_getD (l : List α) (hnd : l.Nodup) (d : α) {j i : ℕ} (hji : j ≤ i)
    (hi : i < l.length) :
    (l.drop j).formPerm (l.getD i d) =
      if i + 1 < l.length then l.getD (i + 1) d else l.getD j d := by
  have hnd' : (l.drop j).Nodup := hnd.sublist (List.drop_sublist _ _)
  have hlen : (l.drop j).length = l.length - j := List.length_drop
  have hk : i - j < (l.drop j).length := by omega
  have e₁ : l.getD i d = (l.drop j)[i - j] := by
    rw [← List.getD_eq_getElem _ d hk, getD_drop_add]
    congr 1
    omega
  rw [e₁, List.formPerm_apply_getElem _ hnd' _ hk,
    ← List.getD_eq_getElem _ d (Nat.mod_lt _ (by omega)), getD_drop_add, hlen]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  · have : i - j + 1 = l.length - j := by omega
    rw [this, Nat.mod_self, Nat.add_zero]

/-- The cycle of the beginning of a list, up to place `j`: every element goes to the next one,
and the one at place `j` to the first one. -/
theorem formPerm_take_getD (l : List α) (hnd : l.Nodup) (d : α) {j i : ℕ} (hij : i ≤ j)
    (hj : j < l.length) :
    (l.take (j + 1)).formPerm (l.getD i d) = if i < j then l.getD (i + 1) d else l.getD 0 d := by
  have hnd' : (l.take (j + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  have hlen : (l.take (j + 1)).length = j + 1 := by
    rw [List.length_take]
    omega
  have hk : i < (l.take (j + 1)).length := by omega
  have e₁ : l.getD i d = (l.take (j + 1))[i] := by
    rw [← List.getD_eq_getElem _ d hk, getD_take_of_lt _ _ (by omega)]
  rw [e₁, List.formPerm_apply_getElem _ hnd' _ hk,
    ← List.getD_eq_getElem _ d (Nat.mod_lt _ (by omega)), hlen]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega), getD_take_of_lt _ _ (by omega)]
  · have : i + 1 = j + 1 := by omega
    rw [this, Nat.mod_self, getD_take_of_lt _ _ (by omega)]

end ListCycles

variable {n t p : ℕ} {ι : Type}

namespace LegSys

variable {L : LegSys n t p ι} {N : Network n} [Fintype ι] [DecidableEq ι]

/-! ### The choice between (R) and (F) -/

variable (L) in
/-- When the segment of `s` ends: the arrival of its last leg. -/
noncomputable def segArr (s : ι) : ℕ := (L.seg s).elim 0 fun e => (L.leg e).arr

omit [Fintype ι] [DecidableEq ι] in
theorem segArr_of_seg {s e : ι} (h : L.seg s = some e) : L.segArr s = (L.leg e).arr := by
  simp [segArr, h]

/-- **(R) applies** to the full path from `s₀`: `d̄_u ≤ d̄_v`, for the city `u` of the first
hand-off of its first passenger and the city `v` of the last hand-off of its last passenger. -/
def OK.ModeR (h : L.OK N) (s₀ : ι) : Prop :=
  ∀ u v, (L.leg (L.linkR s₀).1).dst = .city u →
    (L.leg (L.linkF (h.nth s₀ (h.len s₀ - 2))).1).dst = .city v → N.dbar u ≤ N.dbar v

/-- The pivot of (R): a segment of the path, other than the first, that ends latest. -/
noncomputable def OK.pivR (h : L.OK N) (s₀ : ι) : ℕ :=
  chooseD (fun j => 1 ≤ j ∧ j < h.len s₀ ∧
    ∀ i, 1 ≤ i → i < h.len s₀ → L.segArr (h.nth s₀ i) ≤ L.segArr (h.nth s₀ j)) 1

/-- The pivot of (F): a segment of the path, other than the last, that starts earliest. -/
noncomputable def OK.pivF (h : L.OK N) (s₀ : ι) : ℕ :=
  chooseD (fun j => j + 1 < h.len s₀ ∧
    ∀ i, i + 1 < h.len s₀ → (L.leg (h.nth s₀ j)).dep ≤ (L.leg (h.nth s₀ i)).dep) 0

open Classical in
/-- The starts that the re-pairing of the full path from `s₀` moves: those from the pivot on for
(R), those up to the pivot for (F). -/
noncomputable def OK.cyc (h : L.OK N) (s₀ : ι) : List ι :=
  if h.ModeR s₀ then (h.path s₀).drop (h.pivR s₀) else (h.path s₀).take (h.pivF s₀ + 1)

open Classical in
/-- **The re-pairing, on the starts**: the product of the cycles of the full paths. -/
noncomputable def OK.shift (h : L.OK N) : Equiv.Perm ι :=
  ((univ.filter fun s₀ => h.FullHead s₀).toList.map fun s₀ => (h.cyc s₀).formPerm).prod

/-- **The re-pairing**: the end paired with a start. -/
noncomputable def OK.mate (h : L.OK N) : ι ≃. ι := h.shift.toPEquiv.trans L.seg

variable {h : L.OK N} {s s' s₀ s₁ : ι}

theorem OK.mate_apply (s : ι) : h.mate s = L.seg (h.shift s) := rfl

omit [DecidableEq ι] in
theorem OK.FullHead.pivR_spec (hF : h.FullHead s₀) :
    1 ≤ h.pivR s₀ ∧ h.pivR s₀ < h.len s₀ ∧
      ∀ i, 1 ≤ i → i < h.len s₀ → L.segArr (h.nth s₀ i) ≤ L.segArr (h.nth s₀ (h.pivR s₀)) := by
  have hlen := hF.two_le_len
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Ico 1 (h.len s₀))
    (fun i => L.segArr (h.nth s₀ i)) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Ico] at hj
  have hex : ∃ j, 1 ≤ j ∧ j < h.len s₀ ∧
      ∀ i, 1 ≤ i → i < h.len s₀ → L.segArr (h.nth s₀ i) ≤ L.segArr (h.nth s₀ j) :=
    ⟨j, hj.1, hj.2, fun i h₁ h₂ => hmax i (Finset.mem_Ico.mpr ⟨h₁, h₂⟩)⟩
  exact chooseD_spec hex

omit [DecidableEq ι] in
theorem OK.FullHead.pivF_spec (hF : h.FullHead s₀) :
    h.pivF s₀ + 1 < h.len s₀ ∧
      ∀ i, i + 1 < h.len s₀ →
        (L.leg (h.nth s₀ (h.pivF s₀))).dep ≤ (L.leg (h.nth s₀ i)).dep := by
  have hlen := hF.two_le_len
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (h.len s₀ - 1))
    (fun i => (L.leg (h.nth s₀ i)).dep) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hj
  have hex : ∃ j, j + 1 < h.len s₀ ∧
      ∀ i, i + 1 < h.len s₀ → (L.leg (h.nth s₀ j)).dep ≤ (L.leg (h.nth s₀ i)).dep :=
    ⟨j, by omega, fun i hi => hmin i (Finset.mem_range.mpr (by omega))⟩
  exact chooseD_spec hex

/-! ### The values of the re-pairing -/

omit [DecidableEq ι] in
theorem OK.mem_path_of_mem_cyc (hs : s ∈ h.cyc s₀) : s ∈ h.path s₀ := by
  unfold OK.cyc at hs
  split_ifs at hs
  · exact List.mem_of_mem_drop hs
  · exact List.mem_of_mem_take hs

theorem OK.shift_of_mem_cyc (hF : h.FullHead s₀) (hs : s ∈ h.cyc s₀) :
    h.shift s = (h.cyc s₀).formPerm s := by
  classical
  refine prod_formPerm_apply_of_mem h.cyc _ s₀ s ?_ (by simpa using hF) hs
  refine (Finset.nodup_toList _).pairwise_of_forall_ne fun a ha b hb hab y hya hyb => hab ?_
  have hFa : h.FullHead a := by simpa using ha
  have hFb : h.FullHead b := by simpa using hb
  exact source_eq_of_mem_walk hFa.source hFb.source (h.mem_path_of_mem_cyc hya)
    (h.mem_path_of_mem_cyc hyb)

theorem OK.shift_of_notMem_cyc (hs : ∀ s₀, h.FullHead s₀ → s ∉ h.cyc s₀) : h.shift s = s := by
  classical
  exact prod_formPerm_apply_of_notMem h.cyc _ s fun s₀ hs₀ => hs s₀ (by simpa using hs₀)

/-- A start that is on no full path keeps the end of its segment. -/
theorem OK.shift_of_not_onFull (hs : ¬ h.OnFull s) : h.shift s = s :=
  h.shift_of_notMem_cyc fun s₀ hF hm =>
    hs ⟨s₀, hF, hF.mem_path.mp (h.mem_path_of_mem_cyc hm)⟩

omit [DecidableEq ι] in
theorem OK.FullHead.nth_notMem_cyc_of_ne (hF : h.FullHead s₀) (hF' : h.FullHead s₁)
    (hne : s₁ ≠ s₀) {i : ℕ} (hi : i < h.len s₀) : h.nth s₀ i ∉ h.cyc s₁ := by
  intro hm
  obtain ⟨j, hj, he⟩ := hF'.exists_nth (hF'.mem_path.mp (h.mem_path_of_mem_cyc hm))
  exact hne (hF'.unique hF hj hi he).1

/-- **The re-pairing (R)** on the starts of a full path: from the pivot on, every start takes
the place of the next one, and the last one that of the pivot. -/
theorem OK.FullHead.shift_nth_R (hF : h.FullHead s₀) (hR : h.ModeR s₀) {i : ℕ}
    (hi : i < h.len s₀) :
    h.shift (h.nth s₀ i) =
      if h.pivR s₀ ≤ i then
        (if i + 1 < h.len s₀ then h.nth s₀ (i + 1) else h.nth s₀ (h.pivR s₀))
      else h.nth s₀ i := by
  have hnd : (h.path s₀).Nodup := walk_nodup hF.onTrack
  have hcyc : h.cyc s₀ = (h.path s₀).drop (h.pivR s₀) := by simp [OK.cyc, hR]
  split_ifs with hp hlt
  · rw [h.shift_of_mem_cyc hF (by rw [hcyc]; exact (getD_mem_drop_iff _ hnd _ hi).mpr hp), hcyc]
    exact (formPerm_drop_getD _ hnd s₀ hp hi).trans (ite_eq_left hlt)
  · rw [h.shift_of_mem_cyc hF (by rw [hcyc]; exact (getD_mem_drop_iff _ hnd _ hi).mpr hp), hcyc]
    exact (formPerm_drop_getD _ hnd s₀ hp hi).trans (ite_eq_right hlt)
  · refine h.shift_of_notMem_cyc fun s₁ hF' hm => ?_
    by_cases hne : s₁ = s₀
    · subst hne
      rw [hcyc] at hm
      exact hp ((getD_mem_drop_iff _ hnd _ hi).mp hm)
    · exact hF.nth_notMem_cyc_of_ne hF' hne hi hm

/-- **The re-pairing (F)** on the starts of a full path: up to the pivot, every start takes the
place of the next one, and the pivot that of the first one. -/
theorem OK.FullHead.shift_nth_F (hF : h.FullHead s₀) (hR : ¬ h.ModeR s₀) {i : ℕ}
    (hi : i < h.len s₀) :
    h.shift (h.nth s₀ i) =
      if i ≤ h.pivF s₀ then (if i < h.pivF s₀ then h.nth s₀ (i + 1) else h.nth s₀ 0)
      else h.nth s₀ i := by
  have hnd : (h.path s₀).Nodup := walk_nodup hF.onTrack
  have hcyc : h.cyc s₀ = (h.path s₀).take (h.pivF s₀ + 1) := by simp [OK.cyc, hR]
  have hpiv := hF.pivF_spec.1
  split_ifs with hp hlt
  · rw [h.shift_of_mem_cyc hF (by
      rw [hcyc]; exact (getD_mem_take_iff _ hnd _ hi).mpr (by omega)), hcyc]
    exact (formPerm_take_getD _ hnd s₀ hp (by unfold OK.len at hpiv; omega)).trans
      (ite_eq_left hlt)
  · rw [h.shift_of_mem_cyc hF (by
      rw [hcyc]; exact (getD_mem_take_iff _ hnd _ hi).mpr (by omega)), hcyc]
    exact (formPerm_take_getD _ hnd s₀ hp (by unfold OK.len at hpiv; omega)).trans
      (ite_eq_right hlt)
  · refine h.shift_of_notMem_cyc fun s₁ hF' hm => ?_
    by_cases hne : s₁ = s₀
    · subst hne
      rw [hcyc] at hm
      have := (getD_mem_take_iff _ hnd _ hi).mp hm
      omega
    · exact hF.nth_notMem_cyc_of_ne hF' hne hi hm

/-! ### The re-pairing is a bijection between the starts and the ends -/

omit [DecidableEq ι] in
/-- The segments of a full path start in a hub. -/
theorem OK.FullHead.isStart_nth (hF : h.FullHead s₀) {i : ℕ} (hi : i < h.len s₀) :
    L.IsStart (h.nth s₀ i) := by
  unfold IsStart
  by_cases hlt : i + 1 < h.len s₀
  · rw [hF.src_nth hlt]
    rfl
  · have : i = h.len s₀ - 1 := by omega
    rw [this, hF.src_last]
    rfl

/-- The re-pairing moves a start of a full path to a start of that path. -/
theorem OK.FullHead.exists_shift_nth (hF : h.FullHead s₀) {i : ℕ} (hi : i < h.len s₀) :
    ∃ j, j < h.len s₀ ∧ h.shift (h.nth s₀ i) = h.nth s₀ j := by
  have hlen := hF.two_le_len
  by_cases hR : h.ModeR s₀
  · rw [hF.shift_nth_R hR hi]
    have := hF.pivR_spec.2.1
    split_ifs
    · exact ⟨i + 1, by omega, rfl⟩
    · exact ⟨h.pivR s₀, this, rfl⟩
    · exact ⟨i, hi, rfl⟩
  · rw [hF.shift_nth_F hR hi]
    have := hF.pivF_spec.1
    split_ifs
    · exact ⟨i + 1, by omega, rfl⟩
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨i, hi, rfl⟩

theorem OK.isStart_shift_iff : L.IsStart (h.shift s) ↔ L.IsStart s := by
  by_cases hs : h.OnFull s
  · obtain ⟨s₀, i, hF, hi, rfl⟩ := hs.exists_nth
    obtain ⟨j, hj, he⟩ := hF.exists_shift_nth hi
    rw [he]
    exact ⟨fun _ => hF.isStart_nth hi, fun _ => hF.isStart_nth hj⟩
  · rw [h.shift_of_not_onFull hs]

/-- The re-pairing pairs a start with an end. -/
theorem OK.mate_isStart {e : ι} (hm : h.mate s = some e) : L.IsStart s ∧ L.IsEnd e :=
  ⟨h.isStart_shift_iff.mp (h.seg_isStart hm), h.seg_isEnd hm⟩

/-- Every start is paired. -/
theorem OK.exists_mate (hs : L.IsStart s) : ∃ e, h.mate s = some e :=
  h.exists_seg (h.isStart_shift_iff.mpr hs)

/-- Every end is paired. -/
theorem OK.exists_mate_symm {e : ι} (he : L.IsEnd e) : ∃ s, h.mate s = some e := by
  obtain ⟨s', hs'⟩ := h.exists_seg_symm he
  exact ⟨h.shift.symm s', by rw [OK.mate_apply, Equiv.apply_symm_apply, hs']⟩

theorem OK.mate_of_not_onFull (hs : ¬ h.OnFull s) : h.mate s = L.seg s := by
  rw [OK.mate_apply, h.shift_of_not_onFull hs]

theorem OK.FullHead.mate_nth_R (hF : h.FullHead s₀) (hR : h.ModeR s₀) {i : ℕ}
    (hi : i < h.len s₀) :
    h.mate (h.nth s₀ i) =
      if h.pivR s₀ ≤ i then
        (if i + 1 < h.len s₀ then L.seg (h.nth s₀ (i + 1)) else L.seg (h.nth s₀ (h.pivR s₀)))
      else L.seg (h.nth s₀ i) := by
  rw [OK.mate_apply, hF.shift_nth_R hR hi]
  split_ifs <;> rfl

theorem OK.FullHead.mate_nth_F (hF : h.FullHead s₀) (hR : ¬ h.ModeR s₀) {i : ℕ}
    (hi : i < h.len s₀) :
    h.mate (h.nth s₀ i) =
      if i ≤ h.pivF s₀ then
        (if i < h.pivF s₀ then L.seg (h.nth s₀ (i + 1)) else L.seg (h.nth s₀ 0))
      else L.seg (h.nth s₀ i) := by
  rw [OK.mate_apply, hF.shift_nth_F hR hi]
  split_ifs <;> rfl

/-! ### The two hand-offs of a full path (Lemma 3.1) -/

omit [DecidableEq ι] in
/-- The first segment of a full path and its passenger: the first hand-off `(b, b')` of the
passenger, at a city `u`, has `b` in the first segment. -/
theorem OK.FullHead.linkR_data (hF : h.FullHead s₀) :
    ∃ π u, L.first π = s₀ ∧ L.seg (h.nth s₀ 1) = some (L.last π) ∧
      Reach L.cnext s₀ (L.linkR s₀).1 ∧ Reach L.step s₀ (L.linkR s₀).1 ∧
      L.cnext (L.linkR s₀).1 = some (L.linkR s₀).2 ∧
      L.succ (L.linkR s₀).1 ≠ some (L.linkR s₀).2 ∧
      (L.leg (L.linkR s₀).1).dst = .city u ∧ (L.leg (L.linkR s₀).2).src = .city u := by
  have hlen := hF.two_le_len
  obtain ⟨π, hπ, hseg⟩ := hF.exists_pax (i := 0) (by omega)
  rw [hF.nth_zero] at hπ
  obtain ⟨e, hse, he⟩ := hF.2.1
  have hne : L.seg (L.first π) ≠ some (L.last π) := by
    rw [hπ, hse]
    intro heq
    rw [Option.some.inj heq, (h.last_spec π).2.2] at he
    cases he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.linkR_spec hne
  rw [hπ] at h₁ h₂ h₃ h₄
  obtain ⟨u, hu₁, hu₂, -⟩ := h.cnext_ok _ _ h₃
  exact ⟨π, u, hπ, hseg, h₁, h₂, h₃, h₄, hu₁, hu₂⟩

omit [DecidableEq ι] in
/-- The last segment of a full path and its passenger: the last hand-off `(b, b')` of the
passenger, at a city `v`, has `b'` in the last segment, after a leg `k` of that segment that
lands in `v`. -/
theorem OK.FullHead.linkF_data (hF : h.FullHead s₀) :
    ∃ π v k, L.first π = h.nth s₀ (h.len s₀ - 2) ∧
      L.seg (h.nth s₀ (h.len s₀ - 1)) = some (L.last π) ∧
      Reach L.cnext (h.nth s₀ (h.len s₀ - 2)) (L.linkF (h.nth s₀ (h.len s₀ - 2))).1 ∧
      L.cnext (L.linkF (h.nth s₀ (h.len s₀ - 2))).1 =
        some (L.linkF (h.nth s₀ (h.len s₀ - 2))).2 ∧
      L.succ (L.linkF (h.nth s₀ (h.len s₀ - 2))).1 ≠
        some (L.linkF (h.nth s₀ (h.len s₀ - 2))).2 ∧
      (L.leg (L.linkF (h.nth s₀ (h.len s₀ - 2))).1).dst = .city v ∧
      (L.leg (L.linkF (h.nth s₀ (h.len s₀ - 2))).2).src = .city v ∧
      L.succ k = some (L.linkF (h.nth s₀ (h.len s₀ - 2))).2 ∧ (L.leg k).dst = .city v ∧
      Reach L.step (h.nth s₀ (h.len s₀ - 1)) k := by
  have hlen := hF.two_le_len
  obtain ⟨π, hπ, hseg⟩ := hF.exists_pax (i := h.len s₀ - 2) (by omega)
  rw [show h.len s₀ - 2 + 1 = h.len s₀ - 1 by omega] at hseg
  have hne : L.seg (L.first π) ≠ some (L.last π) := by
    rw [hπ]
    intro heq
    have := hF.nth_inj (i := h.len s₀ - 2) (j := h.len s₀ - 1) (by omega) (by omega)
      (L.seg.inj heq hseg)
    omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.linkF_spec hne
  rw [hπ] at h₁ h₂ h₃ h₄
  obtain ⟨v, hv₁, hv₂, -⟩ := h.cnext_ok _ _ h₂
  -- The leg before `b'` lies in the last segment.
  obtain ⟨hsrc, hr, -⟩ := L.seg_eq_some.mp hseg
  have hcg := hF.src_last
  have hreach : Reach L.step (h.nth s₀ (h.len s₀ - 1))
      (L.linkF (h.nth s₀ (h.len s₀ - 2))).2 := by
    rcases hr.total_left h₄ with hr' | hr'
    · exact hr'
    · have := hr'.eq_of_source hsrc
      rw [this, hcg] at hv₂
      cases hv₂
  have hneq : h.nth s₀ (h.len s₀ - 1) ≠ (L.linkF (h.nth s₀ (h.len s₀ - 2))).2 := by
    intro heq
    rw [← heq, hcg] at hv₂
    cases hv₂
  obtain ⟨k, hk, hkb⟩ := hreach.exists_pred hneq
  obtain ⟨-, hks⟩ := L.step_eq_some.mp hkb
  exact ⟨π, v, k, hπ, hseg, h₁, h₂, h₃, hv₁, hv₂, hks, (h.succ_ok _ _ hks).1.trans hv₂, hk⟩

omit [DecidableEq ι] in
/-- **Alignment** gives (R) or (F): if (R) does not apply, `d_v ≤ d_u`. -/
theorem OK.d_le_of_not_modeR (hAl : N.Aligned) (hR : ¬ h.ModeR s₀) {u v : Fin n}
    (hu : (L.leg (L.linkR s₀).1).dst = .city u)
    (hv : (L.leg (L.linkF (h.nth s₀ (h.len s₀ - 2))).1).dst = .city v) : N.d v ≤ N.d u := by
  rcases hAl u v with h' | h'
  · exfalso
    refine hR fun u' v' hu' hv' => ?_
    obtain rfl : u = u' := Loc.city.inj (hu.symm.trans hu')
    obtain rfl : v = v' := Loc.city.inj (hv.symm.trans hv')
    exact h'
  · exact h'

end LegSys

end ZenoFront
