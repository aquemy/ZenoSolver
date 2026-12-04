/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Aligned.LegSystem

/-!
# The normal form of a leg system (Lemma 1.4 of the aligned proof)

A *stop* is a leg `i` that lands in a central city together with the next leg `j` of its plane.
A junction `(i, k)` of a chain is a *hand-off* if `k` is not the next leg of the plane of `i`
(`LegSys.IsHandOff`): the stop of `i` *brings* the passenger, and the stop whose second leg is
`k` *takes* it. A leg system is *normal* if no stop both brings and takes (`LegSys.Normal`).

**Lemma 1.4** (`LegSys.OK.exists_normal`): every leg system has a normal one on the same legs,
with the same first legs of the passengers and of the planes; so the cost and the arrival times
are kept. If a stop `(i, j)` brings the passenger of the junction `(i, k)` and takes the one of
the junction `(l, j)`, one of two moves removes a hand-off (`doc/theory/aligned-conjecture.md`,
§1):

* `LegSys.OK.swap_step`, if `l` arrives no later than `k` leaves: the two passengers exchange
  the rest of their chains, `cnext i = j` and `cnext l = k`. The junction `(i, j)` is no
  hand-off.
* `LegSys.OK.exchange_step`, otherwise: the plane of `i` and the plane of the leg `τ` before `k`
  exchange their futures, `succ i = k` and `succ τ = j`; both are in the city when `k` leaves.
  The junction `(i, k)` is no hand-off any more, and a junction that starts at `τ` was one
  already.

The written proof has a third move for a chain that passes the city twice (the shortcut, which
deletes legs of the chain). Here the chains are a partial injection, which may have pieces that
carry no passenger: the swap then covers that case too, and leaves the deleted legs as such a
piece.

## Main results

* `ZenoFront.LegSys.IsHandOff`, `ZenoFront.LegSys.Normal`, `ZenoFront.LegSys.handOffs`.
* `ZenoFront.LegSys.OK.exists_normal`: **Lemma 1.4**.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LegSys

variable (L : LegSys n t p ι)

/-- A hand-off at leg `i`: the next leg of its passenger is not the next leg of its plane. -/
def IsHandOff (i : ι) : Prop := ∃ k, L.cnext i = some k ∧ L.succ i ≠ some k

/-- **Normal**: no stop both brings and takes. If the stop `(i, j)` brings (the junction
`(i, k)` has `k ≠ j`), then no junction `(l, j)` with `l ≠ i` ends at its second leg. -/
def Normal : Prop :=
  ∀ i j k l, L.succ i = some j → L.cnext i = some k → k ≠ j → L.cnext l = some j → l = i

open Classical in
/-- The number of hand-offs. -/
noncomputable def handOffs : ℕ := (univ.filter fun i => L.IsHandOff i).card

variable {L} {N : Network n}

/-- **Swap.** The stop `(i, j)` brings the passenger of `(i, k)` and takes the one of `(l, j)`,
and `l` arrives no later than `k` leaves: the two passengers exchange the rest of their chains. -/
theorem OK.swap_step (h : L.OK N) {i j k l : ι} (hij : L.succ i = some j)
    (hik : L.cnext i = some k) (hkj : k ≠ j) (hlj : L.cnext l = some j) (hli : l ≠ i)
    (htime : (L.leg l).arr ≤ (L.leg k).dep) :
    ∃ L' : LegSys n t p ι, L'.OK N ∧ L'.leg = L.leg ∧ L'.first = L.first ∧ L'.start = L.start ∧
      L'.handOffs < L.handOffs := by
  classical
  obtain ⟨x, hx₁, hx₂, -⟩ := h.cnext_ok i k hik
  obtain ⟨hd, ha⟩ := h.succ_ok i j hij
  obtain ⟨y, hy₁, hy₂, -⟩ := h.cnext_ok l j hlj
  obtain rfl : y = x := Loc.city.inj (hy₂.symm.trans (hd.symm.trans hx₁))
  refine ⟨{ L with cnext := (Equiv.swap i l).toPEquiv.trans L.cnext },
    ⟨h.flies, h.succ_ok, h.sink, h.source, h.start_inj, h.start_ci, ?_, h.first_ci, h.first_inj,
      ?_⟩, rfl, rfl, rfl, ?_⟩
  · intro a b hab
    have hab' : L.cnext (Equiv.swap i l a) = some b := hab
    by_cases hai : a = i
    · subst hai
      rw [Equiv.swap_apply_left] at hab'
      obtain rfl : j = b := Option.some.inj (hlj.symm.trans hab')
      exact ⟨y, hx₁, hy₂, ha⟩
    · by_cases hal : a = l
      · subst hal
        rw [Equiv.swap_apply_right] at hab'
        obtain rfl : k = b := Option.some.inj (hik.symm.trans hab')
        exact ⟨y, hy₁, hx₂, htime⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hai hal] at hab'
        exact h.cnext_ok a b hab'
  · intro a ha hnone
    have hnone' : L.cnext (Equiv.swap i l a) = none := hnone
    have hin : L.InChain a := by
      rcases ha with hf | ⟨b, hb⟩
      · exact Or.inl hf
      · exact Or.inr ⟨Equiv.swap i l b, hb⟩
    by_cases hai : a = i
    · subst hai
      rw [Equiv.swap_apply_left, hlj] at hnone'
      cases hnone'
    · by_cases hal : a = l
      · subst hal
        rw [Equiv.swap_apply_right, hik] at hnone'
        cases hnone'
      · rw [Equiv.swap_apply_of_ne_of_ne hai hal] at hnone'
        exact h.chain_end a hin hnone'
  · refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      obtain ⟨b, hb, hsb⟩ := ha.2
      have hb' : L.cnext (Equiv.swap i l a) = some b := hb
      have hsb' : L.succ a ≠ some b := hsb
      by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left] at hb'
        obtain rfl : j = b := Option.some.inj (hlj.symm.trans hb')
        exact absurd hij hsb'
      · by_cases hal : a = l
        · subst hal
          exact ⟨j, hlj, fun hs => hli (L.succ.inj hs hij)⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hai hal] at hb'
          exact ⟨b, hb', hsb'⟩
    · have hi : i ∈ univ.filter fun a => L.IsHandOff a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hik, fun hs =>
          hkj (Option.some.inj (hs.symm.trans hij))⟩
      obtain ⟨b, hb, hsb⟩ := (Finset.mem_filter.mp (hsub hi)).2
      have hb' : L.cnext (Equiv.swap i l i) = some b := hb
      rw [Equiv.swap_apply_left] at hb'
      obtain rfl : j = b := Option.some.inj (hlj.symm.trans hb')
      exact hsb hij

/-- **Exchange.** The stop `(i, j)` brings the passenger of `(i, k)` and takes the one of
`(l, j)`, and `k` leaves before `l` arrives: the plane of `i` and the plane of the leg before `k`
exchange their futures. -/
theorem OK.exchange_step (h : L.OK N) {i j k l : ι} (hij : L.succ i = some j)
    (hik : L.cnext i = some k) (hkj : k ≠ j) (hlj : L.cnext l = some j)
    (htime : (L.leg k).dep < (L.leg l).arr) :
    ∃ L' : LegSys n t p ι, L'.OK N ∧ L'.leg = L.leg ∧ L'.first = L.first ∧ L'.start = L.start ∧
      L'.handOffs < L.handOffs := by
  classical
  obtain ⟨x, hx₁, hx₂, hx₃⟩ := h.cnext_ok i k hik
  obtain ⟨hd, -⟩ := h.succ_ok i j hij
  obtain ⟨y, -, -, hy₃⟩ := h.cnext_ok l j hlj
  -- The leg before `k`.
  obtain ⟨τ, hτ⟩ : ∃ τ, L.succ τ = some k := by
    cases hs : L.succ.symm k with
    | none =>
      obtain ⟨k₀, rfl⟩ := (h.source k).mp hs
      rw [h.start_ci k₀] at hx₂
      cases hx₂
    | some τ => exact ⟨τ, L.succ.eq_some_iff.mp hs⟩
  have hτi : τ ≠ i := by
    rintro rfl
    exact hkj (Option.some.inj (hτ.symm.trans hij))
  obtain ⟨hdτ, haτ⟩ := h.succ_ok τ k hτ
  refine ⟨{ L with succ := (Equiv.swap i τ).toPEquiv.trans L.succ },
    ⟨h.flies, ?_, ?_, fun b => (swap_trans_symm_eq_none L.succ i τ b).trans (h.source b),
      h.start_inj, h.start_ci, h.cnext_ok, h.first_ci, h.first_inj, h.chain_end⟩,
    rfl, rfl, rfl, ?_⟩
  · intro a b hab
    have hab' : L.succ (Equiv.swap i τ a) = some b := hab
    by_cases hai : a = i
    · subst hai
      rw [Equiv.swap_apply_left] at hab'
      obtain rfl : k = b := Option.some.inj (hτ.symm.trans hab')
      exact ⟨hx₁.trans hx₂.symm, hx₃⟩
    · by_cases haτ' : a = τ
      · subst haτ'
        rw [Equiv.swap_apply_right] at hab'
        obtain rfl : j = b := Option.some.inj (hij.symm.trans hab')
        exact ⟨hdτ.trans (hx₂.trans (hx₁.symm.trans hd)),
          show (L.leg a).arr ≤ (L.leg j).dep by omega⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hai haτ'] at hab'
        exact h.succ_ok a b hab'
  · intro a hnone
    have hnone' : L.succ (Equiv.swap i τ a) = none := hnone
    by_cases hai : a = i
    · subst hai
      rw [Equiv.swap_apply_left, hτ] at hnone'
      cases hnone'
    · by_cases haτ' : a = τ
      · subst haτ'
        rw [Equiv.swap_apply_right, hij] at hnone'
        cases hnone'
      · rw [Equiv.swap_apply_of_ne_of_ne hai haτ'] at hnone'
        exact h.sink a hnone'
  · refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      obtain ⟨b, hb, hsb⟩ := ha.2
      have hb' : L.cnext a = some b := hb
      have hsb' : L.succ (Equiv.swap i τ a) ≠ some b := hsb
      by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left] at hsb'
        obtain rfl : k = b := Option.some.inj (hik.symm.trans hb')
        exact absurd hτ hsb'
      · by_cases haτ' : a = τ
        · subst haτ'
          refine ⟨b, hb', fun hs => ?_⟩
          obtain rfl : k = b := Option.some.inj (hτ.symm.trans hs)
          exact hai (L.cnext.inj hb' hik)
        · rw [Equiv.swap_apply_of_ne_of_ne hai haτ'] at hsb'
          exact ⟨b, hb', hsb'⟩
    · have hi : i ∈ univ.filter fun a => L.IsHandOff a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hik, fun hs =>
          hkj (Option.some.inj (hs.symm.trans hij))⟩
      obtain ⟨b, hb, hsb⟩ := (Finset.mem_filter.mp (hsub hi)).2
      have hb' : L.cnext i = some b := hb
      have hsb' : L.succ (Equiv.swap i τ i) ≠ some b := hsb
      rw [Equiv.swap_apply_left] at hsb'
      obtain rfl : k = b := Option.some.inj (hik.symm.trans hb')
      exact hsb' hτ

/-- **Lemma 1.4 (normal form).** Every leg system has a normal leg system on the same legs, with
the same first legs of the passengers and of the planes. -/
theorem OK.exists_normal (h : L.OK N) :
    ∃ L' : LegSys n t p ι, L'.OK N ∧ L'.Normal ∧ L'.leg = L.leg ∧ L'.first = L.first ∧
      L'.start = L.start := by
  generalize hm : L.handOffs = m
  induction m using Nat.strong_induction_on generalizing L with
  | _ m ih =>
    by_cases hN : L.Normal
    · exact ⟨L, h, hN, rfl, rfl, rfl⟩
    · unfold Normal at hN
      push Not at hN
      obtain ⟨i, j, k, l, hij, hik, hkj, hlj, hli⟩ := hN
      have key : ∃ L' : LegSys n t p ι, L'.OK N ∧ L'.leg = L.leg ∧ L'.first = L.first ∧
          L'.start = L.start ∧ L'.handOffs < L.handOffs := by
        rcases le_or_gt (L.leg l).arr (L.leg k).dep with ht | ht
        · exact h.swap_step hij hik hkj hlj hli ht
        · exact h.exchange_step hij hik hkj hlj ht
      obtain ⟨L', hOK, hleg, hfirst, hstart, hlt⟩ := key
      obtain ⟨L'', h₁, h₂, h₃, h₄, h₅⟩ := ih _ (hm ▸ hlt) hOK rfl
      exact ⟨L'', h₁, h₂, h₃.trans hleg, h₄.trans hfirst, h₅.trans hstart⟩

end LegSys

end ZenoFront
