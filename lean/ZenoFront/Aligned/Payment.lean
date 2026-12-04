/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Aligned.Repair

/-!
# Paying the landings (Lemma 5.1 of the aligned proof) and the passengers of the pairs

Fix a normal leg system, (T) and an aligned instance (`doc/theory/aligned-conjecture.md`, §§4–6).
Every start `s` of a segment is paired with the end `mate s` (`Repair.lean`). This file gives
every pair its *role* (`LegSys.OK.role`): the leg of the plan that pays for its landing, if it
has one, whose city is the city of the pair, and the passengers that enter and exit with it.

On the full path from `s₀`, with the hand-off `(b, b')` of its link (`LegSys.OK.link`: the first
hand-off of the first passenger for (R), the last hand-off of the last passenger for (F)):

* the *drop-off* (the pair of `s_0` for (R), of the pivot `s_j` for (F)) is paid by `b`, the
  bringing stop of the hand-off, and the *pick-up* (the pair of `s_{m+1}`) by the leg before
  `b'`, its taking stop; the link's passenger enters with the drop-off and exits with the
  pick-up;
* for (R), the pair of `s_i`, `1 ≤ i ≤ m`, is paid by `s_i` itself and carries `π_i`; for (F),
  the pair with end `e_i`, `1 ≤ i ≤ m`, is paid by the leg before `e_i` and carries `π_{i-1}`.

Off the full paths, a segment between the two hubs is paid by one of its legs that is no stop of
a link (`LegSys.OK.freeStop`, which exists: `LegSys.OK.freeStop_spec`, Lemma 5.1(iii)), and
carries the passenger of its outgoing arrow if its arrows lead to a segment that starts in
`C_G`, else the passenger of its incoming arrow. A segment from a hub to itself is idle.

## Main results

* `ZenoFront.LegSys.OK.pair_flown`, `ZenoFront.LegSys.OK.pair_idle` (**Lemma 4.1**): every pair
  with a paying leg can be flown through the city of that leg, and a pair without one goes from
  a hub to itself.
* `ZenoFront.LegSys.OK.pay_inj` (**Lemma 5.1**): different pairs are paid by different legs.
* `ZenoFront.LegSys.OK.exists_pax_pair`: every passenger enters with a pair from `C_I` and exits
  with a pair to `C_G` at the same city: one pair, or a drop-off and a pick-up that satisfy the
  link's inequality (L).
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ} {ι : Type}

/-- The central city a leg lands in, if any. -/
def Leg.landCity (ℓ : Leg n t) : Option (Fin n) :=
  match ℓ.dst with
  | .city x => some x
  | _ => none

theorem Leg.landCity_eq_some {ℓ : Leg n t} {x : Fin n} : ℓ.landCity = some x ↔ ℓ.dst = .city x := by
  unfold Leg.landCity
  rcases hd : ℓ.dst with _ | y | _ <;> simp

/-- The role of a pair: the leg that pays for its landing, the passenger that enters with it and
the passenger that exits with it. -/
structure Role (ι : Type) (t : ℕ) where
  /-- The leg of the plan that pays for the landing of the pair. -/
  pay : Option ι
  /-- The passenger that enters with the pair. -/
  ea : Option (Fin t)
  /-- The passenger that exits with the pair. -/
  xb : Option (Fin t)

namespace LegSys

variable {L : LegSys n t p ι} {N : Network n}

/-! ### The passengers of a start and of an end -/

variable (L) in
open Classical in
/-- The passenger whose first leg is `s`. -/
noncomputable def rider (s : ι) : Option (Fin t) :=
  if hπ : ∃ π, L.first π = s then some hπ.choose else none

variable (L) in
open Classical in
/-- The passenger whose last leg is `e`. -/
noncomputable def ender (e : ι) : Option (Fin t) :=
  if hπ : ∃ π, L.last π = e then some hπ.choose else none

theorem OK.rider_first (h : L.OK N) (π : Fin t) : L.rider (L.first π) = some π := by
  have hex : ∃ π', L.first π' = L.first π := ⟨π, rfl⟩
  rw [rider, dite_eq_left hex]
  exact congrArg some (h.first_inj hex.choose_spec)

variable [Fintype ι]

theorem OK.ender_last (h : L.OK N) (π : Fin t) : L.ender (L.last π) = some π := by
  have hex : ∃ π', L.last π' = L.last π := ⟨π, rfl⟩
  rw [ender, dite_eq_left hex]
  exact congrArg some (h.last_inj hex.choose_spec)

omit [Fintype ι] in
/-- A leg that leaves a central city has a previous leg of its plane, which lands there. -/
theorem OK.exists_pred_of_src_city (h : L.OK N) {j : ι} {x : Fin n}
    (hx : (L.leg j).src = .city x) : ∃ i, L.succ i = some j ∧ (L.leg i).dst = .city x := by
  cases hs : L.succ.symm j with
  | none =>
    obtain ⟨k, rfl⟩ := (h.source j).mp hs
    rw [h.start_ci k] at hx
    cases hx
  | some i =>
    have hi := L.succ.eq_some_iff.mp hs
    exact ⟨i, hi, (h.succ_ok i j hi).1.trans hx⟩

omit [Fintype ι] in
/-- The first leg of a passenger has a next leg in its chain. -/
theorem OK.exists_cnext_of_first (h : L.OK N) (π : Fin t) :
    ∃ x, L.cnext (L.first π) = some x := by
  cases hc : L.cnext (L.first π) with
  | none =>
    have := h.chain_end _ (Or.inl ⟨π, rfl⟩) hc
    obtain ⟨y, hy⟩ := (h.flies (L.first π)).dst_city_of_src_isHub (by rw [h.first_ci π]; rfl)
    rw [hy] at this
    cases this
  | some x => exact ⟨x, rfl⟩

/-- The last leg of a passenger is the next leg, in its chain, of a leg of the chain, and leaves
the city where that leg lands. -/
theorem OK.exists_cnext_last (h : L.OK N) (π : Fin t) :
    ∃ q z, Reach L.cnext (L.first π) q ∧ L.cnext q = some (L.last π) ∧
      (L.leg q).dst = .city z ∧ (L.leg (L.last π)).src = .city z := by
  obtain ⟨hr, -, hcg⟩ := h.last_spec π
  have hne : L.first π ≠ L.last π := by
    intro he
    obtain ⟨y, hy⟩ := (h.flies (L.first π)).dst_city_of_src_isHub (by rw [h.first_ci π]; rfl)
    rw [he, hcg] at hy
    cases hy
  obtain ⟨q, hq, hql⟩ := hr.exists_pred hne
  obtain ⟨z, hz₁, hz₂, -⟩ := h.cnext_ok _ _ hql
  exact ⟨q, z, hq, hql, hz₁, hz₂⟩

omit [Fintype ι] in
/-- A stop cannot both bring a passenger and take another one (normality). -/
theorem Normal.false_of_brings_takes (hN : L.Normal) {c c' d d' : ι} (hc : L.cnext c = some c')
    (hne : L.succ c ≠ some c') (hs : L.succ c = some d') (hd : L.cnext d = some d') : False := by
  have hk : c' ≠ d' := fun he => hne (he ▸ hs)
  obtain rfl := hN c d' c' d hs hc hk hd
  exact hk (Option.some.inj (hc.symm.trans hd))

/-! ### The link of a full path -/

variable [DecidableEq ι]

open Classical in
/-- The hand-off `(b, b')` of the link of the full path from `s₀`: the first hand-off of its
first passenger for (R), the last hand-off of its last passenger for (F). -/
noncomputable def OK.link (h : L.OK N) (s₀ : ι) : ι × ι :=
  if h.ModeR s₀ then L.linkR s₀ else L.linkF (h.nth s₀ (h.len s₀ - 2))

open Classical in
/-- The place on the path of the segment whose passenger rides the link: the first one for (R),
the last but one for (F). -/
noncomputable def OK.linkIdx (h : L.OK N) (s₀ : ι) : ℕ :=
  if h.ModeR s₀ then 0 else h.len s₀ - 2

open Classical in
/-- The place on the path of the start of the drop-off: the first one for (R), the pivot for
(F). -/
noncomputable def OK.dropIdx (h : L.OK N) (s₀ : ι) : ℕ :=
  if h.ModeR s₀ then 0 else h.pivF s₀

/-- A leg that is a stop of the link of a full path: the first leg `b` of its hand-off (the
bringing stop) or the leg before its second leg `b'` (the taking stop). -/
def OK.LinkLeg (h : L.OK N) (ℓ : ι) : Prop :=
  ∃ s₀, h.FullHead s₀ ∧ (ℓ = (h.link s₀).1 ∨ L.succ ℓ = some (h.link s₀).2)

/-- **A leg of the segment of `s` that is no stop of a link** (Lemma 5.1(iii)). -/
noncomputable def OK.freeStop (h : L.OK N) (s : ι) : ι :=
  chooseD (fun ℓ => Reach L.step s ℓ ∧ (∃ x, (L.leg ℓ).dst = .city x) ∧ ¬ h.LinkLeg ℓ) s

open Classical in
/-- **The role of the pair of a start `s`.** -/
noncomputable def OK.role (h : L.OK N) (s : ι) : Role ι t :=
  if h.OnFull s then
    if h.idx s = h.dropIdx (h.head s) then
      ⟨some (h.link (h.head s)).1, L.rider (h.nth (h.head s) (h.linkIdx (h.head s))), none⟩
    else if h.idx s + 1 = h.len (h.head s) then
      ⟨L.succ.symm (h.link (h.head s)).2, none,
        L.rider (h.nth (h.head s) (h.linkIdx (h.head s)))⟩
    else if h.ModeR (h.head s) then ⟨some s, L.rider s, L.rider s⟩
    else if h.idx s < h.pivF (h.head s) then
      ⟨(h.mate s).bind L.succ.symm, L.rider s, L.rider s⟩
    else ⟨(h.mate s).bind L.succ.symm, L.rider (h.nth (h.head s) (h.idx s - 1)),
      L.rider (h.nth (h.head s) (h.idx s - 1))⟩
  else if ∃ e, L.seg s = some e ∧ (L.leg s).src ≠ (L.leg e).dst then
    if h.EndsBbar s then ⟨some (h.freeStop s), L.rider s, L.rider s⟩
    else ⟨some (h.freeStop s), (L.seg s).bind L.ender, (L.seg s).bind L.ender⟩
  else ⟨none, none, none⟩

variable {h : L.OK N} {s s' s₀ s₁ : ι}

omit [DecidableEq ι] in
theorem OK.FullHead.dropIdx_lt (hF : h.FullHead s₀) : h.dropIdx s₀ + 1 < h.len s₀ := by
  unfold OK.dropIdx
  split_ifs
  · have := hF.two_le_len
    omega
  · exact hF.pivF_spec.1

omit [DecidableEq ι] in
theorem OK.FullHead.linkIdx_lt (hF : h.FullHead s₀) : h.linkIdx s₀ + 1 < h.len s₀ := by
  have := hF.two_le_len
  unfold OK.linkIdx
  split_ifs <;> omega

omit [DecidableEq ι] in
/-- The hand-off of the link of a full path: it is a hand-off `(b, b')` at a city `w`, of the
chain of the passenger `π` of the segment at place `linkIdx`. -/
theorem OK.FullHead.link_spec (hF : h.FullHead s₀) :
    ∃ π w, L.first π = h.nth s₀ (h.linkIdx s₀) ∧ Reach L.cnext (L.first π) (h.link s₀).1 ∧
      L.cnext (h.link s₀).1 = some (h.link s₀).2 ∧ L.succ (h.link s₀).1 ≠ some (h.link s₀).2 ∧
      (L.leg (h.link s₀).1).dst = .city w ∧ (L.leg (h.link s₀).2).src = .city w := by
  by_cases hR : h.ModeR s₀
  · obtain ⟨π, u, hπ, -, h₁, -, h₃, h₄, hu₁, hu₂⟩ := hF.linkR_data
    simp only [OK.link, OK.linkIdx, hR, ↓reduceIte]
    rw [hF.nth_zero]
    exact ⟨π, u, hπ, hπ ▸ h₁, h₃, h₄, hu₁, hu₂⟩
  · obtain ⟨π, v, k, hπ, -, h₁, h₂, h₃, hv₁, hv₂, -⟩ := hF.linkF_data
    simp only [OK.link, OK.linkIdx, hR, ↓reduceIte]
    exact ⟨π, v, hπ, hπ ▸ h₁, h₂, h₃, hv₁, hv₂⟩

omit [DecidableEq ι] in
/-- The link's hand-off determines the full path. -/
theorem OK.FullHead.eq_of_link (hF : h.FullHead s₀) (hF' : h.FullHead s₁)
    (he : (h.link s₀).1 = (h.link s₁).1 ∨ (h.link s₀).2 = (h.link s₁).2) : s₀ = s₁ := by
  obtain ⟨π, w, hπ, h₁, h₂, -⟩ := hF.link_spec
  obtain ⟨π', w', hπ', h₁', h₂', -⟩ := hF'.link_spec
  have he' : (h.link s₀).1 = (h.link s₁).1 := by
    rcases he with he | he
    · exact he
    · rw [he] at h₂
      exact L.cnext.inj h₂ h₂'
  rw [he'] at h₁
  obtain rfl := h.pax_unique h₁ h₁'
  have hlt := hF.linkIdx_lt
  have hlt' := hF'.linkIdx_lt
  exact (hF.unique hF' (by omega) (by omega) (hπ.symm.trans hπ')).1

omit [DecidableEq ι] in
/-- The first leg of the link's hand-off is a start only if it is the start of the segment of
the link's passenger. -/
theorem OK.FullHead.link_fst_eq_of_isStart (hF : h.FullHead s₀)
    (hs : L.IsStart (h.link s₀).1) : (h.link s₀).1 = h.nth s₀ (h.linkIdx s₀) := by
  obtain ⟨π, w, hπ, h₁, -⟩ := hF.link_spec
  have hsrc : L.cnext.symm (h.link s₀).1 = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro j hj
    obtain ⟨x, -, hx, -⟩ := h.cnext_ok j _ (L.cnext.eq_some_iff.mp hj)
    unfold IsStart at hs
    rw [hx] at hs
    cases hs
  rw [← hπ]
  exact (h₁.eq_of_source hsrc).symm

/-! ### Lemma 5.1(iii): a leg of a segment that is no stop of a link -/

omit [DecidableEq ι] in
/-- **Lemma 5.1(iii).** A segment that is on no full path has a leg that lands in a central city
and is no stop of a link: its first leg, unless that leg is the taking stop of the first
hand-off of the first passenger of an (R) path; that passenger then leaves the segment by a
later hand-off, whose bringing stop is no stop of a link. -/
theorem OK.freeStop_spec (hN : L.Normal) (hs : L.IsStart s) (hnF : ¬ h.OnFull s) :
    Reach L.step s (h.freeStop s) ∧ (∃ x, (L.leg (h.freeStop s)).dst = .city x) ∧
      ¬ h.LinkLeg (h.freeStop s) := by
  refine chooseD_spec (P := fun ℓ => Reach L.step s ℓ ∧ (∃ x, (L.leg ℓ).dst = .city x) ∧
    ¬ h.LinkLeg ℓ) ?_
  obtain ⟨x, hx⟩ := h.exists_dst_of_isStart hs
  by_cases hlink : h.LinkLeg s
  swap
  · exact ⟨s, .refl, ⟨x, hx⟩, hlink⟩
  obtain ⟨s₁, hF, hcase⟩ := hlink
  have hlen := hF.two_le_len
  rcases hcase with hc | hc
  · -- `s` is the first leg of the hand-off: it starts a segment of the path.
    have hs' : L.IsStart (h.link s₁).1 := hc ▸ hs
    have hs_eq : s = h.nth s₁ (h.linkIdx s₁) := hc.trans (hF.link_fst_eq_of_isStart hs')
    have hon : h.OnFull (h.nth s₁ (h.linkIdx s₁)) :=
      hF.onFull_nth (by have := hF.linkIdx_lt; omega)
    exact absurd (hs_eq ▸ hon) hnF
  · -- `s` is the taking stop of the hand-off.
    have hstep : L.step s = some (h.link s₁).2 := L.step_eq_some.mpr ⟨⟨x, hx⟩, hc⟩
    by_cases hR : h.ModeR s₁
    · obtain ⟨π, u, hπ, hseg, h₁, h₂, h₃, h₄, -⟩ := hF.linkR_data
      have hlk : h.link s₁ = L.linkR s₁ := by simp [OK.link, hR]
      rw [hlk] at hc hstep
      have h₁' : Reach L.cnext (L.first π) (L.linkR s₁).1 := by
        rw [hπ]
        exact h₁
      have hchain : Reach L.cnext (L.first π) (L.linkR s₁).2 := h₁'.tail h₃
      rcases h.fwd_handOff (h.reach_last hchain) with hfw | ⟨b, b', g₁, g₂, g₃, g₄⟩
      · -- The passenger rides `s`'s segment to its end: the segment is the second of the path.
        have hse : L.seg s = some (L.last π) :=
          h.seg_of_reach hs (Relation.ReflTransGen.head hstep hfw)
            (by simp [IsEnd, (h.last_spec π).2.2])
        have hs_eq : s = h.nth s₁ 1 := L.seg.inj hse hseg
        have hon : h.OnFull (h.nth s₁ 1) := hF.onFull_nth (by omega)
        exact absurd (hs_eq ▸ hon) hnF
      · -- A later hand-off: its bringing stop `b` is in the segment and is no stop of a link.
        obtain ⟨y, hy, -⟩ := h.cnext_ok _ _ g₃
        have hsb : Reach L.step s b := Relation.ReflTransGen.head hstep g₂
        refine ⟨b, hsb, ⟨y, hy⟩, ?_⟩
        rintro ⟨s₂, hF₂, hb | hb⟩
        · by_cases hR₂ : h.ModeR s₂
          · obtain ⟨-, -, -, -, -, k₂, -⟩ := hF₂.linkR_data
            have hlk₂ : h.link s₂ = L.linkR s₂ := by simp [OK.link, hR₂]
            rw [hlk₂] at hb
            have hs₂ : L.IsStart s₂ := by simp [IsStart, hF₂.1]
            have hs_eq : s₂ = s := h.seg_start_unique hs₂ hs (hb ▸ k₂) hsb
            have hon : h.OnFull s₂ := ⟨s₂, hF₂, .refl⟩
            exact hnF (hs_eq ▸ hon)
          · obtain ⟨π₂, w₂, hπ₂, k₁, -⟩ := hF₂.link_spec
            rw [← hb] at k₁
            obtain rfl := h.pax_unique (hchain.trans g₁) k₁
            have hl₁ := hF.linkIdx_lt
            have hl₂ := hF₂.linkIdx_lt
            have hidx : h.linkIdx s₁ = 0 := by simp [OK.linkIdx, hR]
            rw [← hF.nth_zero] at hπ
            obtain ⟨rfl, -⟩ := hF.unique hF₂ (i := 0) (by omega) (by omega) (hπ.symm.trans hπ₂)
            exact hR₂ hR
        · obtain ⟨-, -, -, -, k₂, -⟩ := hF₂.link_spec
          exact hN.false_of_brings_takes g₃ g₄ hb k₂
    · obtain ⟨π, v, k, hπ, hseg, -, -, -, -, -, -, -, -⟩ := hF.linkF_data
      have hlk : h.link s₁ = L.linkF (h.nth s₁ (h.len s₁ - 2)) := by simp [OK.link, hR]
      have hF4 : Reach L.step (L.linkF (h.nth s₁ (h.len s₁ - 2))).2 (L.last π) := by
        have hne : L.seg (L.first π) ≠ some (L.last π) := by
          rw [hπ]
          intro heq
          have := hF.nth_inj (i := h.len s₁ - 2) (j := h.len s₁ - 1) (by omega) (by omega)
            (L.seg.inj heq hseg)
          omega
        have := (h.linkF_spec hne).2.2.2
        rwa [hπ] at this
      rw [hlk] at hstep
      have hse : L.seg s = some (L.last π) :=
        h.seg_of_reach hs (Relation.ReflTransGen.head hstep hF4)
          (by simp [IsEnd, (h.last_spec π).2.2])
      have hs_eq : s = h.nth s₁ (h.len s₁ - 1) := L.seg.inj hse hseg
      have hon : h.OnFull (h.nth s₁ (h.len s₁ - 1)) := hF.onFull_nth (by omega)
      exact absurd (hs_eq ▸ hon) hnF

/-! ### The role of a pair, case by case -/

open Classical in
/-- The role of the pair of the start at place `i` of a full path. -/
theorem OK.FullHead.role_nth (hF : h.FullHead s₀) {i : ℕ} (hi : i < h.len s₀) :
    h.role (h.nth s₀ i) =
      if i = h.dropIdx s₀ then
        ⟨some (h.link s₀).1, L.rider (h.nth s₀ (h.linkIdx s₀)), none⟩
      else if i + 1 = h.len s₀ then
        ⟨L.succ.symm (h.link s₀).2, none, L.rider (h.nth s₀ (h.linkIdx s₀))⟩
      else if h.ModeR s₀ then ⟨some (h.nth s₀ i), L.rider (h.nth s₀ i), L.rider (h.nth s₀ i)⟩
      else if i < h.pivF s₀ then
        ⟨(h.mate (h.nth s₀ i)).bind L.succ.symm, L.rider (h.nth s₀ i), L.rider (h.nth s₀ i)⟩
      else ⟨(h.mate (h.nth s₀ i)).bind L.succ.symm, L.rider (h.nth s₀ (i - 1)),
        L.rider (h.nth s₀ (i - 1))⟩ := by
  have hon := hF.onFull_nth hi
  obtain ⟨hh, hidx⟩ := hF.head_nth hi
  unfold OK.role
  rw [ite_eq_left hon, hh, hidx]

/-- The drop-off of a full path. -/
theorem OK.FullHead.role_drop (hF : h.FullHead s₀) :
    h.role (h.nth s₀ (h.dropIdx s₀)) =
      ⟨some (h.link s₀).1, L.rider (h.nth s₀ (h.linkIdx s₀)), none⟩ := by
  rw [hF.role_nth (by have := hF.dropIdx_lt; omega), ite_eq_left rfl]

/-- The pick-up of a full path. -/
theorem OK.FullHead.role_pick (hF : h.FullHead s₀) :
    h.role (h.nth s₀ (h.len s₀ - 1)) =
      ⟨L.succ.symm (h.link s₀).2, none, L.rider (h.nth s₀ (h.linkIdx s₀))⟩ := by
  have h₁ := hF.dropIdx_lt
  have h₂ := hF.two_le_len
  rw [hF.role_nth (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- A crossing of a full path re-paired by (R). -/
theorem OK.FullHead.role_midR (hF : h.FullHead s₀) (hR : h.ModeR s₀) {i : ℕ} (h0 : i ≠ 0)
    (hi : i + 1 < h.len s₀) :
    h.role (h.nth s₀ i) = ⟨some (h.nth s₀ i), L.rider (h.nth s₀ i), L.rider (h.nth s₀ i)⟩ := by
  have hd : h.dropIdx s₀ = 0 := by simp [OK.dropIdx, hR]
  rw [hF.role_nth (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hR]

/-- A crossing of a full path re-paired by (F), before the pivot. -/
theorem OK.FullHead.role_midF_lt (hF : h.FullHead s₀) (hR : ¬ h.ModeR s₀) {i : ℕ}
    (hi : i < h.pivF s₀) :
    h.role (h.nth s₀ i) =
      ⟨(h.mate (h.nth s₀ i)).bind L.succ.symm, L.rider (h.nth s₀ i), L.rider (h.nth s₀ i)⟩ := by
  have hd : h.dropIdx s₀ = h.pivF s₀ := by simp [OK.dropIdx, hR]
  have := hF.pivF_spec.1
  rw [hF.role_nth (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hR,
    ite_eq_left hi]

/-- A crossing of a full path re-paired by (F), after the pivot. -/
theorem OK.FullHead.role_midF_gt (hF : h.FullHead s₀) (hR : ¬ h.ModeR s₀) {i : ℕ}
    (hi : h.pivF s₀ < i) (hl : i + 1 < h.len s₀) :
    h.role (h.nth s₀ i) =
      ⟨(h.mate (h.nth s₀ i)).bind L.succ.symm, L.rider (h.nth s₀ (i - 1)),
        L.rider (h.nth s₀ (i - 1))⟩ := by
  have hd : h.dropIdx s₀ = h.pivF s₀ := by simp [OK.dropIdx, hR]
  rw [hF.role_nth (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hR,
    ite_eq_right (by omega)]

open Classical in
/-- The role of a pair off the full paths. -/
theorem OK.role_off (hs : ¬ h.OnFull s) :
    h.role s =
      if ∃ e, L.seg s = some e ∧ (L.leg s).src ≠ (L.leg e).dst then
        (if h.EndsBbar s then ⟨some (h.freeStop s), L.rider s, L.rider s⟩
        else ⟨some (h.freeStop s), (L.seg s).bind L.ender, (L.seg s).bind L.ender⟩)
      else ⟨none, none, none⟩ := by
  unfold OK.role
  rw [ite_eq_right hs]

/-! ### Lemma 4.1: the pairs of a full path can be flown -/

omit [DecidableEq ι] in
/-- The end of the segment at a place `i ≥ 1` of a full path is the last leg of the passenger of
the segment before it, and arrives in `C_G`. -/
theorem OK.FullHead.seg_nth_succ (hF : h.FullHead s₀) {i : ℕ} (hi : i + 1 < h.len s₀) :
    ∃ π, L.first π = h.nth s₀ i ∧ L.seg (h.nth s₀ (i + 1)) = some (L.last π) ∧
      (L.leg (L.last π)).dst = .cg := by
  obtain ⟨π, hπ, hseg⟩ := hF.exists_pax hi
  exact ⟨π, hπ, hseg, (h.last_spec π).2.2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The leg before the end of a segment lies in the segment. -/
theorem OK.reach_pred_of_seg (h : L.OK N) {X e ℓ : ι} {z : Fin n} (hX : L.seg X = some e)
    (hℓ : L.succ ℓ = some e) (hz : (L.leg e).src = .city z) : Reach L.step X ℓ := by
  obtain ⟨-, hr, -⟩ := L.seg_eq_some.mp hX
  have hne : X ≠ e := by
    rintro rfl
    have := h.seg_isStart hX
    simp [IsStart, hz] at this
  obtain ⟨c, hc, hce⟩ := hr.exists_pred hne
  obtain rfl : c = ℓ := L.succ.inj (L.step_eq_some.mp hce).2 hℓ
  exact hc

/-- **Lemma 4.1, the link.** On a full path, the drop-off and the pick-up are at one city `x`,
that of the link's hand-off; the drop-off goes from `C_I` to `C_I` and can be flown through `x`,
the pick-up arrives in `C_G` and can be flown through `x`, and the link's inequality (L) holds.
(R) uses `d̄_u ≤ d̄_v` for the pick-up, and (F) uses `d_v ≤ d_u`, which alignment gives, for the
drop-off. -/
theorem OK.FullHead.link_data (hT : N.ATriHub2) (hAl : N.Aligned) (hF : h.FullHead s₀) :
    ∃ e₀ e₁ x, h.mate (h.nth s₀ (h.dropIdx s₀)) = some e₀ ∧ (L.leg e₀).dst = .ci ∧
      h.mate (h.nth s₀ (h.len s₀ - 1)) = some e₁ ∧ (L.leg e₁).dst = .cg ∧
      (L.leg (h.link s₀).1).dst = .city x ∧ (L.leg (h.link s₀).2).src = .city x ∧
      (L.leg (h.nth s₀ (h.dropIdx s₀))).dep + N.d x + N.d x ≤ (L.leg e₀).arr ∧
      (L.leg (h.nth s₀ (h.len s₀ - 1))).dep + N.dbar x + N.dbar x ≤ (L.leg e₁).arr ∧
      (L.leg (h.nth s₀ (h.dropIdx s₀))).dep + N.d x + N.dbar x ≤ (L.leg e₁).arr := by
  have hlen := hF.two_le_len
  obtain ⟨π₀, u, hπ₀, hseg1, a₁, a₂, a₃, a₄, hu₁, hu₂⟩ := hF.linkR_data
  obtain ⟨πₘ, v, k, hπₘ, hsegl, b₁, b₂, b₃, hv₁, hv₂, bk₁, bk₂, bk₃⟩ := hF.linkF_data
  have hci := hF.1
  obtain ⟨e₀, hse₀, hde₀⟩ := hF.2.1
  have hcgl := (h.last_spec πₘ).2.2
  -- The first segment lands in `u`, the last one in `v`.
  have hB : (L.leg s₀).dep + N.d u + N.d u ≤ (L.leg e₀).arr := by
    have := h.seg_bound hT hse₀ a₂ hu₁
    simpa [hci, hde₀] using this
  have hBbar : (L.leg (h.nth s₀ (h.len s₀ - 1))).dep + N.dbar v + N.dbar v ≤
      (L.leg (L.last πₘ)).arr := by
    have := h.seg_bound hT hsegl bk₃ bk₂
    simpa [hF.src_last, hcgl] using this
  -- The chains of the first and of the last passenger.
  have hC₀ : (L.leg s₀).dep + N.d u + N.dbar u ≤ (L.leg (L.last π₀)).arr := by
    have := h.chain_bound hT (π := π₀) (by rw [hπ₀]; exact a₁) hu₁
    rwa [hπ₀] at this
  have hCₘ : (L.leg (h.nth s₀ (h.len s₀ - 2))).dep + N.d v + N.dbar v ≤
      (L.leg (L.last πₘ)).arr := by
    have := h.chain_bound hT (π := πₘ) (by rw [hπₘ]; exact b₁) hv₁
    rwa [hπₘ] at this
  by_cases hR : h.ModeR s₀
  · -- (R): the pick-up takes the latest end.
    have hd : h.dropIdx s₀ = 0 := by simp [OK.dropIdx, hR]
    have hlk : h.link s₀ = L.linkR s₀ := by simp [OK.link, hR]
    obtain ⟨hp1, hp2, hpmax⟩ := hF.pivR_spec
    obtain ⟨π', -, hseg', hcg'⟩ := hF.seg_nth_succ (i := h.pivR s₀ - 1) (by omega)
    rw [show h.pivR s₀ - 1 + 1 = h.pivR s₀ by omega] at hseg'
    have hm₀ : h.mate (h.nth s₀ 0) = some e₀ := by
      rw [hF.mate_nth_R hR (by omega), ite_eq_right (by omega), hF.nth_zero, hse₀]
    have hm₁ : h.mate (h.nth s₀ (h.len s₀ - 1)) = some (L.last π') := by
      rw [hF.mate_nth_R hR (by omega), ite_eq_left (by omega), ite_eq_right (by omega), hseg']
    have hmax₁ := hpmax 1 le_rfl (by omega)
    have hmaxl := hpmax (h.len s₀ - 1) (by omega) (by omega)
    rw [segArr_of_seg hseg1, segArr_of_seg hseg'] at hmax₁
    rw [segArr_of_seg hsegl, segArr_of_seg hseg'] at hmaxl
    have huv : N.dbar u ≤ N.dbar v := hR u v hu₁ hv₁
    rw [hd, hlk, hF.nth_zero]
    rw [hF.nth_zero] at hm₀
    exact ⟨e₀, L.last π', u, hm₀, hde₀, hm₁, hcg', hu₁, hu₂, hB, by omega, by omega⟩
  · -- (F): the drop-off takes the earliest start.
    have hd : h.dropIdx s₀ = h.pivF s₀ := by simp [OK.dropIdx, hR]
    have hlk : h.link s₀ = L.linkF (h.nth s₀ (h.len s₀ - 2)) := by simp [OK.link, hR]
    obtain ⟨hj, hjmin⟩ := hF.pivF_spec
    have hvu : N.d v ≤ N.d u := h.d_le_of_not_modeR hAl hR hu₁ hv₁
    have hm₀ : h.mate (h.nth s₀ (h.pivF s₀)) = some e₀ := by
      rw [hF.mate_nth_F hR (by omega), ite_eq_left le_rfl, ite_eq_right (by omega), hF.nth_zero,
        hse₀]
    have hm₁ : h.mate (h.nth s₀ (h.len s₀ - 1)) = some (L.last πₘ) := by
      rw [hF.mate_nth_F hR (by omega), ite_eq_right (by omega), hsegl]
    have hmin₀ := hjmin 0 (by omega)
    have hminl := hjmin (h.len s₀ - 2) (by omega)
    rw [hF.nth_zero] at hmin₀
    rw [hd, hlk]
    exact ⟨e₀, L.last πₘ, v, hm₀, hde₀, hm₁, hcgl, hv₁, hv₂, by omega, hBbar, by omega⟩

/-- **Lemma 4.1, the crossings of (R).** On a full path re-paired by (R), the pair of the start
`s_i`, `1 ≤ i ≤ m`, arrives in `C_G` and can be flown through the city `y` where `s_i` lands:
its end is that of the segment of `s_i` or that of the chain of its passenger. -/
theorem OK.FullHead.mate_midR (hT : N.ATriHub2) (hF : h.FullHead s₀) (hR : h.ModeR s₀) {i : ℕ}
    (h0 : i ≠ 0) (hi : i + 1 < h.len s₀) :
    ∃ e, h.mate (h.nth s₀ i) = some e ∧ (L.leg e).dst = .cg ∧
      ∀ y, (L.leg (h.nth s₀ i)).dst = .city y →
        (L.leg (h.nth s₀ i)).dep + N.d y + N.dbar y ≤ (L.leg e).arr := by
  have hsrc := hF.src_nth hi
  by_cases hp : h.pivR s₀ ≤ i
  · obtain ⟨π, hπ, hseg, hcg⟩ := hF.seg_nth_succ hi
    refine ⟨L.last π, by rw [hF.mate_nth_R hR (by omega), ite_eq_left hp, ite_eq_left hi, hseg],
      hcg, fun y hy => ?_⟩
    have := h.chain_bound hT (π := π) .refl (hπ ▸ hy)
    rwa [hπ] at this
  · obtain ⟨π, -, hseg, hcg⟩ := hF.seg_nth_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hseg
    refine ⟨L.last π, by rw [hF.mate_nth_R hR (by omega), ite_eq_right hp, hseg], hcg,
      fun y hy => ?_⟩
    have := h.seg_bound hT hseg .refl hy
    simpa [hsrc, hcg] using this

/-- **Lemma 4.1, the crossings of (F).** On a full path re-paired by (F), the pair of a start
other than the pivot and the last one ends with the last leg of a passenger `π` of the path,
other than its last passenger; that leg leaves a city `z` after a leg `k` of the plan, and the
pair can be flown through `z`: it is the chain of `π`, or the segment that this leg ends. -/
theorem OK.FullHead.mate_midF (hT : N.ATriHub2) (hF : h.FullHead s₀) (hR : ¬ h.ModeR s₀) {i : ℕ}
    (hne : i ≠ h.pivF s₀) (hl : i + 1 < h.len s₀) :
    ∃ π j z k, j + 2 < h.len s₀ ∧ L.first π = h.nth s₀ j ∧
      h.mate (h.nth s₀ i) = some (L.last π) ∧ (L.leg (L.last π)).src = .city z ∧
      L.succ k = some (L.last π) ∧ (L.leg k).dst = .city z ∧
      (L.leg (h.nth s₀ i)).dep + N.d z + N.dbar z ≤ (L.leg (L.last π)).arr ∧
      (i < h.pivF s₀ → j = i) ∧ (h.pivF s₀ < i → j + 1 = i) := by
  have hj := hF.pivF_spec.1
  have hsrc := hF.src_nth hl
  by_cases hlt : i < h.pivF s₀
  · obtain ⟨π, hπ, hseg, hcg⟩ := hF.seg_nth_succ hl
    obtain ⟨q, z, hq, hql, hz₁, hz₂⟩ := h.exists_cnext_last π
    obtain ⟨k, hk₁, hk₂⟩ := h.exists_pred_of_src_city hz₂
    refine ⟨π, i, z, k, by omega, hπ, by
      rw [hF.mate_nth_F hR (by omega), ite_eq_left (by omega), ite_eq_left hlt, hseg], hz₂, hk₁,
      hk₂, ?_, fun _ => rfl, fun h' => absurd h' (by omega)⟩
    have := h.chain_bound hT hq hz₁
    rwa [hπ] at this
  · obtain ⟨π, hπ, hseg, hcg⟩ := hF.seg_nth_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hseg
    obtain ⟨q, z, hq, hql, hz₁, hz₂⟩ := h.exists_cnext_last π
    obtain ⟨k, hk₁, hk₂⟩ := h.exists_pred_of_src_city hz₂
    refine ⟨π, i - 1, z, k, by omega, hπ, by
      rw [hF.mate_nth_F hR (by omega), ite_eq_right (by omega), hseg], hz₂, hk₁, hk₂, ?_,
      fun h' => absurd h' hlt, fun _ => by omega⟩
    have := h.seg_bound hT hseg (h.reach_pred_of_seg hseg hk₁ hz₂) hk₂
    simpa [hsrc, hcg] using this

/-- **Lemma 4.1.** Every pair with a paying leg can be flown through the city `x` where that leg
lands: `σ + dur(h, x) + dur(x, h') ≤ φ`. -/
theorem OK.pair_flown (hT : N.ATriHub2) (hAl : N.Aligned) (hN : L.Normal) {e ℓ : ι}
    (hs : L.IsStart s) (hm : h.mate s = some e) (hp : (h.role s).pay = some ℓ) :
    ∃ x, (L.leg ℓ).dst = .city x ∧
      (L.leg s).dep + N.hubDur (L.leg s).src x + N.hubDur (L.leg e).dst x ≤ (L.leg e).arr := by
  by_cases hon : h.OnFull s
  · obtain ⟨s₀, i, hF, hi, rfl⟩ := hon.exists_nth
    have hlen := hF.two_le_len
    have hdl := hF.dropIdx_lt
    by_cases hd : i = h.dropIdx s₀
    · subst hd
      obtain ⟨e₀, e₁, x, hm₀, hde₀, -, -, hx₁, -, hb, -⟩ := hF.link_data hT hAl
      rw [hF.role_drop] at hp
      obtain rfl : (h.link s₀).1 = ℓ := Option.some.inj hp
      obtain rfl : e₀ = e := Option.some.inj (hm₀.symm.trans hm)
      refine ⟨x, hx₁, ?_⟩
      simpa [hF.src_nth hdl, hde₀] using hb
    · by_cases hl : i + 1 = h.len s₀
      · obtain rfl : i = h.len s₀ - 1 := by omega
        obtain ⟨e₀, e₁, x, -, -, hm₁, hde₁, -, hx₂, -, hb, -⟩ := hF.link_data hT hAl
        rw [hF.role_pick] at hp
        have hℓ : L.succ ℓ = some (h.link s₀).2 := L.succ.eq_some_iff.mp hp
        obtain rfl : e₁ = e := Option.some.inj (hm₁.symm.trans hm)
        refine ⟨x, (h.succ_ok _ _ hℓ).1.trans hx₂, ?_⟩
        simpa [hF.src_last, hde₁] using hb
      · by_cases hR : h.ModeR s₀
        · have h0 : i ≠ 0 := by simpa [OK.dropIdx, hR] using hd
          obtain ⟨e', hm', hcg, hb⟩ := hF.mate_midR hT hR h0 (by omega)
          rw [hF.role_midR hR h0 (by omega)] at hp
          obtain rfl : h.nth s₀ i = ℓ := Option.some.inj hp
          obtain rfl : e' = e := Option.some.inj (hm'.symm.trans hm)
          obtain ⟨y, hy⟩ := h.exists_dst_of_isStart hs
          refine ⟨y, hy, ?_⟩
          simpa [hF.src_nth (i := i) (by omega), hcg] using hb y hy
        · have hne : i ≠ h.pivF s₀ := by simpa [OK.dropIdx, hR] using hd
          obtain ⟨π, j, z, k, -, -, hm', hz, hk₁, hk₂, hb, -⟩ :=
            hF.mate_midF hT hR hne (by omega)
          obtain rfl : L.last π = e := Option.some.inj (hm'.symm.trans hm)
          have hp' : L.succ.symm (L.last π) = some ℓ := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · rw [hF.role_midF_lt hR hlt, hm'] at hp
              exact hp
            · rw [hF.role_midF_gt hR hgt (by omega), hm'] at hp
              exact hp
          obtain rfl : k = ℓ := L.succ.inj hk₁ (L.succ.eq_some_iff.mp hp')
          refine ⟨z, hk₂, ?_⟩
          simpa [hF.src_nth (i := i) (by omega), (h.last_spec π).2.2] using hb
  · have hse : L.seg s = some e := by
      rw [← h.mate_of_not_onFull hon]
      exact hm
    rw [h.role_off hon] at hp
    by_cases hty : ∃ e', L.seg s = some e' ∧ (L.leg s).src ≠ (L.leg e').dst
    · rw [ite_eq_left hty] at hp
      have hℓ : h.freeStop s = ℓ := by
        split_ifs at hp <;> exact Option.some.inj hp
      obtain ⟨hr, ⟨x, hx⟩, -⟩ := h.freeStop_spec hN hs hon
      rw [hℓ] at hr hx
      exact ⟨x, hx, h.seg_bound hT hse hr hx⟩
    · rw [ite_eq_right hty] at hp
      cases hp

/-- A pair without a paying leg is a segment from a hub to itself. -/
theorem OK.pair_idle (hT : N.ATriHub2) {e : ι} (hm : h.mate s = some e)
    (hp : (h.role s).pay = none) :
    (L.leg s).src = (L.leg e).dst ∧ (L.leg s).dep ≤ (L.leg e).arr := by
  by_cases hon : h.OnFull s
  · exfalso
    obtain ⟨s₀, i, hF, hi, rfl⟩ := hon.exists_nth
    have hlen := hF.two_le_len
    have hdl := hF.dropIdx_lt
    by_cases hd : i = h.dropIdx s₀
    · subst hd
      rw [hF.role_drop] at hp
      cases hp
    · by_cases hl : i + 1 = h.len s₀
      · obtain rfl : i = h.len s₀ - 1 := by omega
        obtain ⟨π, w, -, -, -, -, -, hw⟩ := hF.link_spec
        obtain ⟨k, hk, -⟩ := h.exists_pred_of_src_city hw
        rw [hF.role_pick] at hp
        have hp' : L.succ.symm (h.link s₀).2 = none := hp
        rw [L.succ.eq_some_iff.mpr hk] at hp'
        cases hp'
      · by_cases hR : h.ModeR s₀
        · have h0 : i ≠ 0 := by simpa [OK.dropIdx, hR] using hd
          rw [hF.role_midR hR h0 (by omega)] at hp
          cases hp
        · have hne : i ≠ h.pivF s₀ := by simpa [OK.dropIdx, hR] using hd
          obtain ⟨π, j, z, k, -, -, hm', hz, hk₁, -⟩ := hF.mate_midF hT hR hne (by omega)
          have hp' : L.succ.symm (L.last π) = none := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · rw [hF.role_midF_lt hR hlt, hm'] at hp
              exact hp
            · rw [hF.role_midF_gt hR hgt (by omega), hm'] at hp
              exact hp
          rw [L.succ.eq_some_iff.mpr hk₁] at hp'
          cases hp'
  · have hse : L.seg s = some e := by
      rw [← h.mate_of_not_onFull hon]
      exact hm
    rw [h.role_off hon] at hp
    by_cases hty : ∃ e', L.seg s = some e' ∧ (L.leg s).src ≠ (L.leg e').dst
    · rw [ite_eq_left hty] at hp
      split_ifs at hp
    · refine ⟨?_, h.seg_dep_le_arr hT hse⟩
      by_contra hne
      exact hty ⟨e, hse, hne⟩

/-! ### The passengers of the pairs -/

/-- **Every passenger has a crossing or a link.** It enters with a pair `a` from `C_I` and exits
with a pair `b` to `C_G`, paid by legs that land in one city `x`: the same pair, or the drop-off
and the pick-up of a full path, which satisfy the link's inequality (L). -/
theorem OK.exists_pax_pair (hT : N.ATriHub2) (hAl : N.Aligned) (hN : L.Normal) (π : Fin t) :
    ∃ a b ea eb ℓa ℓb x, L.IsStart a ∧ L.IsStart b ∧ h.mate a = some ea ∧ h.mate b = some eb ∧
      (h.role a).ea = some π ∧ (h.role b).xb = some π ∧ (h.role a).pay = some ℓa ∧
      (h.role b).pay = some ℓb ∧ (L.leg ℓa).dst = .city x ∧ (L.leg ℓb).dst = .city x ∧
      (L.leg a).src = .ci ∧ (L.leg eb).dst = .cg ∧
      (a ≠ b → (L.leg ea).dst = .ci ∧ (L.leg b).src = .cg ∧
        (L.leg a).dep + N.d x + N.dbar x ≤ (L.leg eb).arr) := by
  have hsI : L.IsStart (L.first π) := by simp [IsStart, h.first_ci π]
  by_cases hon : h.OnFull (L.first π)
  · obtain ⟨s₀, i, hF, hi, hs⟩ := hon.exists_nth
    have hlen := hF.two_le_len
    have hdl := hF.dropIdx_lt
    have hll := hF.linkIdx_lt
    have hi' : i + 1 < h.len s₀ := by
      by_contra hge
      have hil : h.len s₀ - 1 = i := by omega
      have hcg := hF.src_last
      rw [hil, hs, h.first_ci π] at hcg
      cases hcg
    have hrid : L.rider (h.nth s₀ i) = some π := by
      rw [hs]
      exact h.rider_first π
    by_cases hlk : i = h.linkIdx s₀
    · -- The passenger of the link.
      subst hlk
      obtain ⟨e₀, e₁, x, hm₀, hde₀, hm₁, hde₁, hx₁, hx₂, -, -, hL⟩ := hF.link_data hT hAl
      obtain ⟨k, hk₁, hk₂⟩ := h.exists_pred_of_src_city hx₂
      refine ⟨h.nth s₀ (h.dropIdx s₀), h.nth s₀ (h.len s₀ - 1), e₀, e₁, (h.link s₀).1, k, x,
        hF.isStart_nth (by omega), hF.isStart_nth (by omega), hm₀, hm₁, ?_, ?_, ?_, ?_, hx₁,
        hk₂, hF.src_nth hdl, hde₁, fun _ => ⟨hde₀, hF.src_last, hL⟩⟩
      · rw [hF.role_drop]
        exact hrid
      · rw [hF.role_pick]
        exact hrid
      · rw [hF.role_drop]
      · rw [hF.role_pick]
        exact L.succ.eq_some_iff.mpr hk₁
    · by_cases hR : h.ModeR s₀
      · -- (R): the pair of its own start.
        have h0 : i ≠ 0 := by simpa [OK.linkIdx, hR] using hlk
        obtain ⟨e, hm, hcg, -⟩ := hF.mate_midR hT hR h0 hi'
        obtain ⟨y, hy⟩ := h.exists_dst_of_isStart (hF.isStart_nth hi)
        have hrole := hF.role_midR hR h0 hi'
        exact ⟨h.nth s₀ i, h.nth s₀ i, e, e, h.nth s₀ i, h.nth s₀ i, y, hF.isStart_nth hi,
          hF.isStart_nth hi, hm, hm, by rw [hrole]; exact hrid, by rw [hrole]; exact hrid,
          by rw [hrole], by rw [hrole], hy, hy, hF.src_nth hi', hcg, fun hne => absurd rfl hne⟩
      · -- (F): the pair that ends with its last leg.
        have hlast : i ≠ h.len s₀ - 2 := by simpa [OK.linkIdx, hR] using hlk
        have hj := hF.pivF_spec.1
        by_cases hlt : i < h.pivF s₀
        · obtain ⟨π', j, z, k, -, hπ', hm, hz, hk₁, hk₂, -, hj', -⟩ :=
            hF.mate_midF hT hR (i := i) (by omega) hi'
          obtain rfl : π' = π := h.first_inj (by rw [hπ', hj' hlt, hs])
          have hrole := hF.role_midF_lt hR hlt
          have hpay : (h.mate (h.nth s₀ i)).bind L.succ.symm = some k := by
            rw [hm]
            exact L.succ.eq_some_iff.mpr hk₁
          exact ⟨h.nth s₀ i, h.nth s₀ i, L.last π', L.last π', k, k, z, hF.isStart_nth hi,
            hF.isStart_nth hi, hm, hm, by rw [hrole]; exact hrid, by rw [hrole]; exact hrid,
            by rw [hrole]; exact hpay, by rw [hrole]; exact hpay, hk₂, hk₂, hF.src_nth hi',
            (h.last_spec π').2.2, fun hne => absurd rfl hne⟩
        · obtain ⟨π', j, z, k, -, hπ', hm, hz, hk₁, hk₂, -, -, hj'⟩ :=
            hF.mate_midF hT hR (i := i + 1) (by omega) (by omega)
          have hji : j = i := by
            have := hj' (by omega)
            omega
          obtain rfl : π' = π := h.first_inj (by rw [hπ', hji, hs])
          have hrole := hF.role_midF_gt hR (i := i + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at hrole
          have hpay : (h.mate (h.nth s₀ (i + 1))).bind L.succ.symm = some k := by
            rw [hm]
            exact L.succ.eq_some_iff.mpr hk₁
          exact ⟨h.nth s₀ (i + 1), h.nth s₀ (i + 1), L.last π', L.last π', k, k, z,
            hF.isStart_nth (by omega), hF.isStart_nth (by omega), hm, hm,
            by rw [hrole]; exact hrid, by rw [hrole]; exact hrid, by rw [hrole]; exact hpay,
            by rw [hrole]; exact hpay, hk₂, hk₂, hF.src_nth (by omega), (h.last_spec π').2.2,
            fun hne => absurd rfl hne⟩
  · by_cases hE : h.EndsBbar (L.first π)
    · -- Off the full paths, towards a segment from `C_G`: the pair of its first leg.
      obtain ⟨e, hse⟩ := h.exists_seg hsI
      have hcg := h.dst_cg_of_endsBbar (h.first_ci π) hse hE hon
      have hty : ∃ e', L.seg (L.first π) = some e' ∧
          (L.leg (L.first π)).src ≠ (L.leg e').dst :=
        ⟨e, hse, by rw [h.first_ci π, hcg]; simp⟩
      obtain ⟨-, ⟨x, hx⟩, -⟩ := h.freeStop_spec hN hsI hon
      have hrole : h.role (L.first π) =
          ⟨some (h.freeStop (L.first π)), L.rider (L.first π), L.rider (L.first π)⟩ := by
        rw [h.role_off hon, ite_eq_left hty, ite_eq_left hE]
      have hm : h.mate (L.first π) = some e := by rw [h.mate_of_not_onFull hon, hse]
      exact ⟨L.first π, L.first π, e, e, _, _, x, hsI, hsI, hm, hm,
        by rw [hrole]; exact h.rider_first π, by rw [hrole]; exact h.rider_first π,
        by rw [hrole], by rw [hrole], hx, hx, h.first_ci π, hcg, fun hne => absurd rfl hne⟩
    · -- Otherwise: the pair of its last leg.
      have hcg := (h.last_spec π).2.2
      obtain ⟨s', hs'⟩ := h.exists_seg_symm (e := L.last π) (by simp [IsEnd, hcg])
      have ha : h.arrow (L.first π) = some s' := h.arrow_eq_some.mpr ⟨π, rfl, hs'⟩
      have hon' : ¬ h.OnFull s' := fun hc => hon ((h.onFull_of_arrow ha).mpr hc)
      have hE' : ¬ h.EndsBbar s' := fun hc => hE ((h.endsBbar_of_arrow ha).mpr hc)
      have hsI' := h.seg_isStart hs'
      have hci : (L.leg s').src = .ci := by
        unfold IsStart at hsI'
        rcases hsrc : (L.leg s').src with _ | y | _
        · rfl
        · simp [hsrc] at hsI'
        · exact absurd ⟨s', .refl, hsrc⟩ hE'
      have hty : ∃ e', L.seg s' = some e' ∧ (L.leg s').src ≠ (L.leg e').dst :=
        ⟨_, hs', by rw [hci, hcg]; simp⟩
      obtain ⟨-, ⟨x, hx⟩, -⟩ := h.freeStop_spec hN hsI' hon'
      have hrole : h.role s' =
          ⟨some (h.freeStop s'), (L.seg s').bind L.ender, (L.seg s').bind L.ender⟩ := by
        rw [h.role_off hon', ite_eq_left hty, ite_eq_right hE']
      have hend : (L.seg s').bind L.ender = some π := by
        rw [hs']
        exact h.ender_last π
      have hm : h.mate s' = some (L.last π) := by rw [h.mate_of_not_onFull hon', hs']
      exact ⟨s', s', _, _, _, _, x, hsI', hsI', hm, hm, by rw [hrole]; exact hend,
        by rw [hrole]; exact hend, by rw [hrole], by rw [hrole], hx, hx, hci, hcg,
        fun hne => absurd rfl hne⟩

/-! ### Lemma 5.1: the paying legs are distinct -/

/-- The pair of `s` is the drop-off or the pick-up of a full path, paid by the stop `ℓ` of its
link. -/
def OK.LinkPay (h : L.OK N) (s ℓ : ι) : Prop :=
  ∃ s₀, h.FullHead s₀ ∧ ((s = h.nth s₀ (h.dropIdx s₀) ∧ ℓ = (h.link s₀).1) ∨
    (s = h.nth s₀ (h.len s₀ - 1) ∧ L.succ ℓ = some (h.link s₀).2))

/-- The start lies on a full path re-paired by (R). -/
def OK.OnR (h : L.OK N) (s : ι) : Prop :=
  ∃ s₀ i, h.FullHead s₀ ∧ h.ModeR s₀ ∧ i < h.len s₀ ∧ s = h.nth s₀ i

/-- The pair of `s` is paid by a leg `ℓ` that is no stop of a link and lies in a segment `X`:
that of `s`, on a path re-paired by (R), or the segment that the end of the pair ends. -/
def OK.CrossPay (h : L.OK N) (s ℓ : ι) : Prop :=
  ¬ h.LinkLeg ℓ ∧ ∃ X, L.IsStart X ∧ Reach L.step X ℓ ∧
    ((X = s ∧ h.OnR s) ∨ (L.seg X = h.mate s ∧ ¬ h.OnR s))

/-- On a path re-paired by (R), the start of an inner segment is no stop of a link: it lies in
the chain of its own passenger, so by normality it takes no passenger, and it is the bringing
stop of no link. -/
theorem OK.FullHead.not_linkLeg_midR (hN : L.Normal) (hF : h.FullHead s₀) (hR : h.ModeR s₀)
    {i : ℕ} (h0 : i ≠ 0) (hi : i + 1 < h.len s₀) : ¬ h.LinkLeg (h.nth s₀ i) := by
  have key : ∀ s₁, h.FullHead s₁ → h.nth s₀ i ≠ (h.link s₁).1 := by
    intro s₁ hF₁ he
    have hst : L.IsStart (h.link s₁).1 := he ▸ hF.isStart_nth (by omega)
    have h₁ := hF₁.link_fst_eq_of_isStart hst
    have hl₁ := hF₁.linkIdx_lt
    obtain ⟨rfl, hidx⟩ := hF.unique hF₁ (i := i) (by omega) (by omega) (he.trans h₁)
    simp only [OK.linkIdx, hR, ↓reduceIte] at hidx
    exact h0 hidx
  rintro ⟨s₁, hF₁, hc | hc⟩
  · exact key s₁ hF₁ hc
  · obtain ⟨π, hπ, -⟩ := hF.exists_pax hi
    obtain ⟨x, hx⟩ := h.exists_cnext_of_first π
    rw [hπ] at hx
    obtain ⟨-, -, -, -, g₂, -⟩ := hF₁.link_spec
    by_cases hxc : x = (h.link s₁).2
    · exact key s₁ hF₁ (L.cnext.inj (hxc ▸ hx) g₂)
    · exact hN.false_of_brings_takes hx
        (fun he => hxc (Option.some.inj (he.symm.trans hc))) hc g₂

omit [DecidableEq ι] in
/-- On a path re-paired by (F), the leg before the last leg of a passenger other than the last
one is no stop of a link: its next leg lies in the chain of that passenger, so by normality it
brings no passenger, and it is the taking stop of no link. -/
theorem OK.FullHead.not_linkLeg_pred_last (hN : L.Normal) (hF : h.FullHead s₀)
    (hR : ¬ h.ModeR s₀) {π : Fin t} {j : ℕ} {ℓ : ι} (hj : j + 2 < h.len s₀)
    (hπ : L.first π = h.nth s₀ j) (hℓ : L.succ ℓ = some (L.last π)) : ¬ h.LinkLeg ℓ := by
  rintro ⟨s₁, hF₁, hc | hc⟩
  · obtain ⟨-, -, -, -, g₂, g₃, -⟩ := hF₁.link_spec
    obtain ⟨q, z, -, hq, -⟩ := h.exists_cnext_last π
    exact hN.false_of_brings_takes g₂ g₃ (hc ▸ hℓ) hq
  · obtain ⟨π₁, w, hπ₁, g₁, g₂, -⟩ := hF₁.link_spec
    have he : (h.link s₁).2 = L.last π := Option.some.inj (hc.symm.trans hℓ)
    have hchain : Reach L.cnext (L.first π₁) (L.last π) := he ▸ g₁.tail g₂
    obtain rfl := h.pax_unique hchain (h.last_spec π).1
    have hl₁ := hF₁.linkIdx_lt
    obtain ⟨rfl, hidx⟩ := hF₁.unique hF (i := h.linkIdx s₁) (by omega) (by omega)
      (hπ₁.symm.trans hπ)
    simp only [OK.linkIdx, hR, ↓reduceIte] at hidx
    omega

/-- The paying leg of a pair is a stop of a link, for a drop-off or a pick-up, or a leg of a
segment that is no stop of a link. -/
theorem OK.pay_cases (hT : N.ATriHub2) (hN : L.Normal) {ℓ : ι} (hs : L.IsStart s)
    (hp : (h.role s).pay = some ℓ) : h.LinkPay s ℓ ∨ h.CrossPay s ℓ := by
  by_cases hon : h.OnFull s
  · obtain ⟨s₀, i, hF, hi, rfl⟩ := hon.exists_nth
    have hlen := hF.two_le_len
    have hdl := hF.dropIdx_lt
    by_cases hd : i = h.dropIdx s₀
    · subst hd
      rw [hF.role_drop] at hp
      exact Or.inl ⟨s₀, hF, Or.inl ⟨rfl, (Option.some.inj hp).symm⟩⟩
    · by_cases hl : i + 1 = h.len s₀
      · obtain rfl : i = h.len s₀ - 1 := by omega
        rw [hF.role_pick] at hp
        exact Or.inl ⟨s₀, hF, Or.inr ⟨rfl, L.succ.eq_some_iff.mp hp⟩⟩
      · by_cases hR : h.ModeR s₀
        · have h0 : i ≠ 0 := by simpa [OK.dropIdx, hR] using hd
          rw [hF.role_midR hR h0 (by omega)] at hp
          obtain rfl : h.nth s₀ i = ℓ := Option.some.inj hp
          exact Or.inr ⟨hF.not_linkLeg_midR hN hR h0 (by omega), h.nth s₀ i, hs, .refl,
            Or.inl ⟨rfl, s₀, i, hF, hR, hi, rfl⟩⟩
        · have hne : i ≠ h.pivF s₀ := by simpa [OK.dropIdx, hR] using hd
          obtain ⟨π, j, z, k, hj, hπ, hm', hz, hk₁, hk₂, -⟩ :=
            hF.mate_midF hT hR hne (by omega)
          have hp' : L.succ.symm (L.last π) = some ℓ := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · rw [hF.role_midF_lt hR hlt, hm'] at hp
              exact hp
            · rw [hF.role_midF_gt hR hgt (by omega), hm'] at hp
              exact hp
          have hℓ := L.succ.eq_some_iff.mp hp'
          obtain ⟨X, hX⟩ := h.exists_seg_symm (e := L.last π)
            (by simp [IsEnd, (h.last_spec π).2.2])
          refine Or.inr ⟨hF.not_linkLeg_pred_last hN hR hj hπ hℓ, X, h.seg_isStart hX,
            h.reach_pred_of_seg hX hℓ hz, Or.inr ⟨hX.trans hm'.symm, ?_⟩⟩
          rintro ⟨s₁, i₁, hF₁, hR₁, hi₁, he⟩
          obtain ⟨rfl, -⟩ := hF.unique hF₁ hi hi₁ he
          exact hR hR₁
  · rw [h.role_off hon] at hp
    by_cases hty : ∃ e', L.seg s = some e' ∧ (L.leg s).src ≠ (L.leg e').dst
    · rw [ite_eq_left hty] at hp
      have hℓ : h.freeStop s = ℓ := by
        split_ifs at hp <;> exact Option.some.inj hp
      obtain ⟨hr, -, hnl⟩ := h.freeStop_spec hN hs hon
      rw [hℓ] at hr hnl
      refine Or.inr ⟨hnl, s, hs, hr, Or.inr ⟨(h.mate_of_not_onFull hon).symm, ?_⟩⟩
      rintro ⟨s₁, i₁, hF₁, -, hi₁, rfl⟩
      exact hon (hF₁.onFull_nth hi₁)
    · rw [ite_eq_right hty] at hp
      cases hp

/-- The re-pairing moves a start to a path re-paired by (R) only from that path. -/
theorem OK.onR_of_shift (hs : h.OnR (h.shift s)) : h.OnR s := by
  by_cases hon : h.OnFull s
  · obtain ⟨s₁, k, hF₁, hk, rfl⟩ := hon.exists_nth
    obtain ⟨j, hj, he⟩ := hF₁.exists_shift_nth hk
    rw [he] at hs
    obtain ⟨s₀, i, hF, hR, hi, he'⟩ := hs
    obtain ⟨rfl, -⟩ := hF₁.unique hF hj hi he'
    exact ⟨s₁, k, hF₁, hR, hk, rfl⟩
  · rwa [h.shift_of_not_onFull hon] at hs

/-- **Lemma 5.1 (payment).** Different pairs are paid by different legs of the plan. -/
theorem OK.pay_inj (hT : N.ATriHub2) (hN : L.Normal) {ℓ : ι} (hs : L.IsStart s)
    (hs' : L.IsStart s') (hp : (h.role s).pay = some ℓ) (hp' : (h.role s').pay = some ℓ) :
    s = s' := by
  have hlink : ∀ {a}, h.LinkPay a ℓ → h.LinkLeg ℓ := by
    rintro a ⟨s₀, hF, ⟨-, hl⟩ | ⟨-, hl⟩⟩
    · exact ⟨s₀, hF, Or.inl hl⟩
    · exact ⟨s₀, hF, Or.inr hl⟩
  rcases h.pay_cases hT hN hs hp with h₁ | h₁ <;> rcases h.pay_cases hT hN hs' hp' with h₂ | h₂
  · -- Two stops of links: they are the two stops of one link, and normality separates them.
    obtain ⟨s₀, hF, c₁⟩ := h₁
    obtain ⟨s₁, hF', c₂⟩ := h₂
    obtain ⟨-, -, -, -, g₂, g₃, -⟩ := hF.link_spec
    obtain ⟨-, -, -, -, g₂', g₃', -⟩ := hF'.link_spec
    rcases c₁ with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> rcases c₂ with ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩
    · obtain rfl := hF.eq_of_link hF' (Or.inl (hl.symm.trans hl'))
      rfl
    · exact (hN.false_of_brings_takes g₂ g₃ (hl ▸ hl') g₂').elim
    · exact (hN.false_of_brings_takes g₂' g₃' (hl' ▸ hl) g₂).elim
    · obtain rfl := hF.eq_of_link hF' (Or.inr (Option.some.inj (hl.symm.trans hl')))
      rfl
  · exact absurd (hlink h₁) h₂.1
  · exact absurd (hlink h₂) h₁.1
  · -- Two legs of segments: the segment gives the pair.
    obtain ⟨-, X, hX, hr, c₁⟩ := h₁
    obtain ⟨-, X', hX', hr', c₂⟩ := h₂
    obtain rfl := h.seg_start_unique hX hX' hr hr'
    obtain ⟨e, hse⟩ := h.exists_seg hX
    rcases c₁ with ⟨rfl, hR⟩ | ⟨he, hnR⟩ <;> rcases c₂ with ⟨rfl, hR'⟩ | ⟨he', hnR'⟩
    · rfl
    · exfalso
      rw [hse, OK.mate_apply] at he'
      exact hnR' (h.onR_of_shift (L.seg.inj hse he'.symm ▸ hR))
    · exfalso
      rw [hse, OK.mate_apply] at he
      exact hnR (h.onR_of_shift (L.seg.inj hse he.symm ▸ hR'))
    · exact h.mate.inj (he ▸ hse) (he' ▸ hse)

end LegSys

end ZenoFront
