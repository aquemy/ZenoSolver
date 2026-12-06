/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.System

/-!
# The moves on a thread system

Three moves on a sound thread system (`doc/theory/thread-configurations-lean.md`, §3.3). Each
gives a sound system with the same number of threads, no later arrival and no new landing.

* **Shortcut back** (`ThreadSys.OK.shortcut`): a thread passes the stop `x`, other stops, then
  a stop `y` that arrives where the plane of `x` leaves, no later than it leaves. The stops
  between them are deleted. This is the first case of Lemma 3.1 of the thread paper.
* **Contraction** (`ThreadSys.contract`) of a step `x → y` of a thread: the next leg of `x`
  becomes that of `y`; if the step is a flight, `y` is no longer flown, and if it is a wait
  back the next leg of `y` becomes the old next leg of `x` (the plane that brought the passenger
  leaves with it). The stop `y` leaves its thread. Soundness may fail at `x` only
  (`ThreadSys.Base.contract`, `ThreadSys.linkedAt_contract`).
* **Forward loop** (`ThreadSys.OK.loop`): a thread passes `x` and later `y`, which arrives where
  `x` does, and `x` arrives no later than the plane of `y` leaves. The steps from `x` to `y` are
  contracted one after the other; then the next leg of `x` is that of `y` and the system is
  sound again. This is the second case of Lemma 3.1 and Step 3 of Theorem 3.2(b) of the thread
  paper, and step B3 (ii) of Theorem 5.24(b) of the note.
* **Delay** (`ThreadSys.OK.delay`): a thread flies the leg `b` and then the leg `c` of one
  plane, and `b` arrives before `c` leaves. The leg `b` is flown later, so as to arrive when `c`
  leaves.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p r : ℕ} {ι : Type}

namespace ThreadSys

variable (S : ThreadSys n t p r ι) {U : FlightGraph n} {M : ℕ}

/-! ### Replacing a thread by a part of it -/

/-- The system with the thread `κ` replaced by the list `T`. -/
def setThread (κ : Fin r) (T : List ι) : ThreadSys n t p r ι :=
  { S with thread := Function.update S.thread κ T }

variable {S}

/-- Replacing a thread by a sublist with the same ends that is still joined by steps keeps
every condition. -/
theorem Base.setThread (h : S.Base U M) (κ : Fin r) {T : List ι}
    (hsub : T.Sublist (S.thread κ)) (hchain : T.IsChain S.Step)
    (hhead : T.head? = (S.thread κ).head?) (hlast : T.getLast? = (S.thread κ).getLast?) :
    (S.setThread κ T).Base U M where
  flies := h.flies
  pos := h.pos
  bound := h.bound
  succ_live := h.succ_live
  sink := h.sink
  source := h.source
  start_inj := h.start_inj
  start_live := h.start_live
  start_ci := h.start_ci
  stop κ' x hx := by
    by_cases hκ : κ' = κ
    · subst hκ
      exact h.stop κ' x (hsub.subset (by simpa [ThreadSys.setThread] using hx))
    · exact h.stop κ' x (by simpa [ThreadSys.setThread, hκ] using hx)
  chain κ' := by
    change (Function.update S.thread κ T κ').IsChain S.Step
    by_cases hκ : κ' = κ
    · subst hκ
      simpa using hchain
    · simpa [hκ] using h.chain κ'
  head κ' := by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa [ThreadSys.setThread, hhead] using h.head κ'
    · simpa [ThreadSys.setThread, hκ] using h.head κ'
  last κ' := by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa [ThreadSys.setThread, hlast] using h.last κ'
    · simpa [ThreadSys.setThread, hκ] using h.last κ'
  nodup := by
    refine h.nodup.sublist (List.Sublist.flatMap_right _ fun κ' _ => ?_)
    by_cases hκ : κ' = κ
    · subst hκ
      simpa [ThreadSys.setThread] using hsub
    · simp [ThreadSys.setThread, hκ]

/-- **Shortcut back.** If a thread passes `x`, then the stops `Q`, then a stop `y` that arrives
where the next leg `o` of `x` leaves, no later than it leaves, the stops `Q` can be deleted. -/
theorem OK.shortcut (h : S.OK U M) (κ : Fin r) {A Q B : List ι} {x y o : ι}
    (hT : S.thread κ = A ++ x :: (Q ++ y :: B)) (ho : S.succ x = some o)
    (hloc : (S.leg y).dst = (S.leg o).src) (htime : (S.leg y).arr ≤ (S.leg o).dep) :
    (S.setThread κ (A ++ x :: y :: B)).OK U M where
  toBase := by
    have hch := h.chain κ
    rw [hT] at hch
    refine h.toBase.setThread κ ?_ ?_ ?_ ?_
    · rw [hT]
      exact (List.Sublist.refl A).append
        ((List.sublist_append_right Q (y :: B)).cons_cons x)
    · rw [List.isChain_split] at hch ⊢
      refine ⟨hch.1, ?_⟩
      have h₂ : (y :: B).IsChain S.Step := by
        have := hch.2
        rw [← List.cons_append, List.isChain_split] at this
        exact this.2
      exact List.isChain_cons_cons.mpr ⟨Or.inr ⟨o, ho, hloc, htime⟩, h₂⟩
    · rw [hT]
      cases A <;> rfl
    · have e : (x :: (Q ++ y :: B)).getLast? = (y :: B).getLast? := by
        rw [← List.cons_append, List.getLast?_append]
        simp [List.getLast?_cons]
      rw [hT, List.getLast?_append, List.getLast?_append, e, List.getLast?_cons_cons]
  linked := h.linked

/-! ### Contraction -/

variable (S)

/-- The next leg after the contraction of the step `x → y`: that of `y` for `x`, that of `x`
for `y` unless it is `y` itself, and the same for the other legs. -/
def ContractRel (x y a b : ι) : Prop :=
  (a = x ∧ S.succ y = some b) ∨ (a = y ∧ S.succ x = some b ∧ b ≠ y) ∨
    (a ≠ x ∧ a ≠ y ∧ S.succ a = some b)

variable [DecidableEq ι]

/-- The next leg of the plane after the contraction of the step `x → y`. -/
noncomputable def contractSucc (x y : ι) (hxy : x ≠ y) : ι ≃. ι :=
  pequivOfRel (S.ContractRel x y)
    (fun a b b' h h' => by
      unfold ContractRel at h h'
      grind)
    (fun a a' b h h' => by
      have inj : ∀ a₁ a₂ : ι, S.succ a₁ = some b → S.succ a₂ = some b → a₁ = a₂ :=
        fun a₁ a₂ h₁ h₂ => S.succ.inj h₁ h₂
      unfold ContractRel at h h'
      grind)

/-- **The contraction of a step `x → y`.** The next leg of `x` becomes that of `y`. If `y` was
the next leg of `x` (a flight), `y` is no longer live; otherwise (a wait back) the next leg of
`y` becomes the old next leg of `x`. The stop `y` leaves the threads. -/
noncomputable def contract (x y : ι) (hxy : x ≠ y) : ThreadSys n t p r ι where
  leg := S.leg
  live := if S.succ x = some y then S.live.erase y else S.live
  succ := S.contractSucc x y hxy
  start := S.start
  thread κ := (S.thread κ).erase y

variable {S} {x y : ι} (hxy : x ≠ y)

theorem contract_succ_eq_some {a b : ι} :
    (S.contract x y hxy).succ a = some b ↔ S.ContractRel x y a b := by
  change S.contractSucc x y hxy a = some b ↔ _
  unfold contractSucc
  exact pequivOfRel_eq_some

theorem contract_succ_left : (S.contract x y hxy).succ x = S.succ y :=
  Option.ext fun b => by
    rw [contract_succ_eq_some]
    simp [ContractRel, hxy]

theorem contract_succ_of_ne {a : ι} (hx : a ≠ x) (hy : a ≠ y) :
    (S.contract x y hxy).succ a = S.succ a :=
  Option.ext fun b => by
    rw [contract_succ_eq_some]
    simp [ContractRel, hx, hy]

theorem contract_succ_right (h : S.succ x ≠ some y) :
    (S.contract x y hxy).succ y = S.succ x :=
  Option.ext fun b => by
    rw [contract_succ_eq_some]
    constructor
    · rintro (⟨e, -⟩ | ⟨-, hb, -⟩ | ⟨-, hy, -⟩)
      · exact absurd e.symm hxy
      · exact hb
      · exact absurd rfl hy
    · exact fun hb => Or.inr (Or.inl ⟨rfl, hb, fun hby => h (hby ▸ hb)⟩)

theorem contract_live_subset : (S.contract x y hxy).live ⊆ S.live := by
  unfold contract
  dsimp only
  split_ifs
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.refl _

theorem mem_contract_live {i : ι} :
    i ∈ (S.contract x y hxy).live ↔ i ∈ S.live ∧ (S.succ x = some y → i ≠ y) := by
  change i ∈ (if S.succ x = some y then S.live.erase y else S.live) ↔ _
  split_ifs with h
  · simp [h, and_comm]
  · simp [h]

/-- A step from a stop other than `x` and `y` is a step after the contraction. -/
theorem step_contract_of_ne {a b : ι} (hx : a ≠ x) (hy : a ≠ y) (h : S.Step a b) :
    (S.contract x y hxy).Step a b := by
  unfold Step
  rw [contract_succ_of_ne hxy hx hy]
  exact h

/-- A step from `y` is a step from `x` after the contraction. -/
theorem step_contract_left {b : ι} (h : S.Step y b) : (S.contract x y hxy).Step x b := by
  unfold Step
  rw [contract_succ_left hxy]
  exact h

/-- **The contraction of a step of a thread keeps every condition**, except that the next leg
of `x` leaves where `x` arrives, no earlier. -/
theorem Base.contract (h : S.Base U M) {κ : Fin r} {A B : List ι}
    (hT : S.thread κ = A ++ x :: y :: B) : (S.contract x y hxy).Base U M := by
  have hnd := h.thread_nodup κ
  rw [hT] at hnd
  have hxκ : x ∈ S.thread κ := by simp [hT]
  have hyκ : y ∈ S.thread κ := by simp [hT]
  have hyA : y ∉ A := fun hy => by
    have := (List.nodup_append.mp hnd).2.2 y hy y (by simp)
    exact this rfl
  have hyB : y ∉ B := fun hy => by
    have := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons] at this
    exact this.2.1 hy
  have hxA : x ∉ A := fun hx => by
    have := (List.nodup_append.mp hnd).2.2 x hx x (by simp)
    exact this rfl
  have hxB : x ∉ B := fun hx => by
    have := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.2 hx
  have hne : ∀ κ' a, a ∈ S.thread κ' → κ' ≠ κ → a ≠ x ∧ a ≠ y := fun κ' a ha hκ =>
    ⟨fun e => hκ (h.thread_inj ha (e ▸ hxκ)), fun e => hκ (h.thread_inj ha (e ▸ hyκ))⟩
  have hthread : (S.contract x y hxy).thread κ = A ++ x :: B := by
    change (S.thread κ).erase y = _
    rw [hT, List.erase_append_right _ hyA, List.erase_cons_tail (by simpa using hxy),
      List.erase_cons_head]
  have hthread' : ∀ κ', κ' ≠ κ → (S.contract x y hxy).thread κ' = S.thread κ' := fun κ' hκ =>
    List.erase_of_not_mem fun hy => hκ (h.thread_inj hy hyκ)
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (h.stop κ y hyκ)
  have hch := h.chain κ
  rw [hT, List.isChain_append_cons_cons] at hch
  refine
    { flies := fun i hi => h.flies i (contract_live_subset hxy hi)
      pos := h.pos.imp fun _ hρ i hi => hρ i (contract_live_subset hxy hi)
      bound := fun i hi => h.bound i (contract_live_subset hxy hi)
      succ_live := ?_
      sink := ?_
      source := ?_
      start_inj := h.start_inj
      start_live := ?_
      start_ci := h.start_ci
      stop := ?_
      chain := ?_
      head := ?_
      last := ?_
      nodup := h.nodup.sublist
        (List.Sublist.flatMap_right _ fun κ' _ => List.erase_sublist) }
  · -- `succ` joins live legs
    intro i j hij
    rw [contract_succ_eq_some] at hij
    simp only [mem_contract_live]
    rcases hij with ⟨rfl, hj⟩ | ⟨rfl, hj, hjy⟩ | ⟨hix, hiy, hj⟩
    · exact ⟨⟨h.live_of_mem_thread hxκ, fun _ => hxy⟩, (h.succ_live _ _ hj).2,
        fun hxy' e => hxy (S.succ.inj hxy' (e ▸ hj))⟩
    · exact ⟨⟨h.live_of_mem_thread hyκ, fun hxy' => absurd (Option.some.inj
        (hj.symm.trans hxy')) hjy⟩, (h.succ_live _ _ hj).2, fun _ => hjy⟩
    · exact ⟨⟨(h.succ_live _ _ hj).1, fun _ => hiy⟩, (h.succ_live _ _ hj).2,
        fun hxy' e => hix (S.succ.inj (e ▸ hj) hxy')⟩
  · -- sinks
    intro i hi hnone
    by_cases hix : i = x
    · rw [hix, contract_succ_left hxy, ho'] at hnone
      cases hnone
    by_cases hiy : i = y
    · subst hiy
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (h.stop κ x hxκ)
      have hoy : S.succ x ≠ some i := fun e => ((mem_contract_live hxy).mp hi).2 e rfl
      rw [contract_succ_right hxy hoy, ho] at hnone
      cases hnone
    · rw [contract_succ_of_ne hxy hix hiy] at hnone
      exact h.sink i (contract_live_subset hxy hi) hnone
  · -- sources
    intro j hj
    change (S.contract x y hxy).succ.symm j = none ↔ ∃ k, S.start k = j
    rw [← h.source j (contract_live_subset hxy hj), Option.eq_none_iff_forall_ne_some,
      Option.eq_none_iff_forall_ne_some]
    simp only [ne_eq, PEquiv.eq_some_iff, contract_succ_eq_some]
    constructor
    · intro hall a ha
      by_cases hax : a = x
      · subst hax
        by_cases hjy : j = y
        · exact ((mem_contract_live hxy).mp hj).2 (hjy ▸ ha) hjy
        · exact hall y (Or.inr (Or.inl ⟨rfl, ha, hjy⟩))
      by_cases hay : a = y
      · exact hall x (Or.inl ⟨rfl, hay ▸ ha⟩)
      · exact hall a (Or.inr (Or.inr ⟨hax, hay, ha⟩))
    · rintro hall a (⟨-, ha⟩ | ⟨-, ha, -⟩ | ⟨-, -, ha⟩)
      · exact hall y ha
      · exact hall x ha
      · exact hall a ha
  · -- the first legs are live
    intro k
    refine (mem_contract_live hxy).mpr ⟨h.start_live k, fun hxy' e => ?_⟩
    have e' : S.start k = y := e
    have := (h.source _ (h.start_live k)).mpr ⟨k, rfl⟩
    rw [e', S.succ.eq_some_iff.mpr hxy'] at this
    cases this
  · -- the elements of the threads are stops
    intro κ' a ha
    have ha' : a ∈ S.thread κ' := List.mem_of_mem_erase ha
    by_cases hax : a = x
    · rw [hax, contract_succ_left hxy, ho']
      rfl
    · have hay : a ≠ y := by
        rintro rfl
        by_cases hκ : κ' = κ
        · subst hκ
          rw [hthread] at ha
          simp only [List.mem_append, List.mem_cons] at ha
          rcases ha with ha | ha | ha
          · exact hyA ha
          · exact hxy ha.symm
          · exact hyB ha
        · exact (hne κ' a ha' hκ).2 rfl
      rw [contract_succ_of_ne hxy hax hay]
      exact h.stop κ' a ha'
  · -- the steps
    intro κ'
    by_cases hκ : κ' = κ
    · subst hκ
      rw [hthread, List.isChain_split]
      have hA := List.isChain_append.mp hch.1
      have hBy := List.isChain_cons.mp hch.2.2
      refine ⟨List.isChain_append.mpr ⟨hA.1.imp_of_mem_imp fun a b ha _ hab =>
          step_contract_of_ne hxy (fun e => hxA (e ▸ ha)) (fun e => hyA (e ▸ ha)) hab,
          List.isChain_singleton x, fun a ha b hb => ?_⟩,
        List.isChain_cons.mpr ⟨fun b hb => step_contract_left hxy (hBy.1 b hb),
          hBy.2.imp_of_mem_imp fun a b ha _ hab => step_contract_of_ne hxy
            (fun e => hxB (e ▸ ha)) (fun e => hyB (e ▸ ha)) hab⟩⟩
      have haA : a ∈ A := List.mem_of_getLast? ha
      exact step_contract_of_ne hxy (fun e => hxA (e ▸ haA)) (fun e => hyA (e ▸ haA))
        (hA.2.2 a ha b hb)
    · rw [hthread' κ' hκ]
      exact (h.chain κ').imp_of_mem_imp fun a b ha _ hab =>
        step_contract_of_ne hxy (hne κ' a ha hκ).1 (hne κ' a ha hκ).2 hab
  · -- the first stops
    intro κ'
    by_cases hκ : κ' = κ
    · subst hκ
      obtain ⟨z, hz, hzd⟩ := h.head κ'
      refine ⟨z, ?_, hzd⟩
      rw [hthread, ← hz, hT]
      cases A <;> rfl
    · rw [hthread' κ' hκ]
      exact h.head κ'
  · -- the last stops
    intro κ'
    by_cases hκ : κ' = κ
    · subst hκ
      obtain ⟨z, o, hz, hzo, hsrc⟩ := h.last κ'
      rw [hT, List.getLast?_append, List.getLast?_cons_cons] at hz
      rw [hthread, List.getLast?_append]
      cases B with
      | nil =>
        simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hz
        subst hz
        exact ⟨x, o, by simp, by rw [contract_succ_left hxy, hzo], hsrc⟩
      | cons b B' =>
        rw [List.getLast?_cons_cons] at hz ⊢
        have hzB : z ∈ b :: B' := by
          have : (b :: B').getLast? = some z := by
            simpa [List.getLast?_cons] using hz
          exact List.mem_of_getLast? this
        exact ⟨z, o, hz, by
          rw [contract_succ_of_ne hxy (fun e => hxB (e ▸ hzB)) (fun e => hyB (e ▸ hzB)), hzo],
          hsrc⟩
    · rw [hthread' κ' hκ]
      obtain ⟨z, o, hz, hzo, hsrc⟩ := h.last κ'
      have hzκ : z ∈ S.thread κ' := List.mem_of_getLast? hz
      exact ⟨z, o, hz, by
        rw [contract_succ_of_ne hxy (hne κ' z hzκ hκ).1 (hne κ' z hzκ hκ).2, hzo], hsrc⟩

/-- After the contraction of a step `x → y`, the next leg of every stop other than `x` still
leaves where the stop arrives, no earlier. -/
theorem linkedAt_contract (hstep : S.Step x y) (hl : ∀ i, i ≠ x → S.LinkedAt i) :
    ∀ i, i ≠ x → (S.contract x y hxy).LinkedAt i := by
  intro i hix j hij
  change (S.leg i).dst = (S.leg j).src ∧ (S.leg i).arr ≤ (S.leg j).dep
  by_cases hiy : i = y
  · subst hiy
    rcases (contract_succ_eq_some hxy).mp hij with ⟨e, -⟩ | ⟨-, hj, hji⟩ | ⟨-, e, -⟩
    · exact absurd e hix
    · rcases hstep with hfly | ⟨o, ho, hloc, htime⟩
      · exact absurd (Option.some.inj (hj.symm.trans hfly)) hji
      · obtain rfl := Option.some.inj (hj.symm.trans ho)
        exact ⟨hloc, htime⟩
    · exact absurd rfl e
  · rw [contract_succ_of_ne hxy hix hiy] at hij
    exact hl i hix j hij

omit [DecidableEq ι] in
theorem Base.ne_of_thread_eq (h : S.Base U M) {κ : Fin r} {A B : List ι}
    (hT : S.thread κ = A ++ x :: y :: B) : x ≠ y := by
  have hnd := h.thread_nodup κ
  rw [hT] at hnd
  have := (List.nodup_append.mp hnd).2.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at this
  exact this.1.1

theorem Base.contract_thread (h : S.Base U M) {κ : Fin r} {A B : List ι}
    (hT : S.thread κ = A ++ x :: y :: B) : (S.contract x y hxy).thread κ = A ++ x :: B := by
  have hnd := h.thread_nodup κ
  rw [hT] at hnd
  have hyA : y ∉ A := fun hy => (List.nodup_append.mp hnd).2.2 y hy y (by simp) rfl
  change (S.thread κ).erase y = _
  rw [hT, List.erase_append_right _ hyA, List.erase_cons_tail (by simpa using hxy),
    List.erase_cons_head]

theorem Base.contract_thread_of_ne (h : S.Base U M) {κ κ' : Fin r} (hy : y ∈ S.thread κ)
    (hκ : κ' ≠ κ) : (S.contract x y hxy).thread κ' = S.thread κ' :=
  List.erase_of_not_mem fun hy' => hκ (h.thread_inj hy' hy)

/-- **Contraction of a part of a thread.** If a thread passes `x`, then the stops `Q`, then
`y`, the steps from `x` to `y` can be contracted one after the other: the thread then goes from
`x` on as it went from `y` on, the next leg of `x` is the old next leg of `y`, the legs are the
same and no leg is new. Soundness may fail at `x` only. -/
theorem Base.contract_loop (κ : Fin r) (A B : List ι) (x y : ι) :
    ∀ (Q : List ι) (S : ThreadSys n t p r ι), S.Base U M → (∀ i, i ≠ x → S.LinkedAt i) →
    S.thread κ = A ++ x :: (Q ++ y :: B) →
    ∃ S' : ThreadSys n t p r ι, S'.Base U M ∧ (∀ i, i ≠ x → S'.LinkedAt i) ∧
      S'.thread κ = A ++ x :: B ∧ S'.succ x = S.succ y ∧ S'.leg = S.leg ∧ S'.live ⊆ S.live ∧
      ∀ κ', κ' ≠ κ → S'.thread κ' = S.thread κ'
  | [], S, h, hl, hT => by
    have hxy := h.ne_of_thread_eq hT
    have hstep : S.Step x y := by
      have := h.chain κ
      rw [hT, List.nil_append, List.isChain_append_cons_cons] at this
      exact this.2.1
    exact ⟨S.contract x y hxy, h.contract hxy hT, linkedAt_contract hxy hstep hl,
      h.contract_thread hxy hT, contract_succ_left hxy, rfl, contract_live_subset hxy,
      fun κ' hκ => h.contract_thread_of_ne hxy (by simp [hT]) hκ⟩
  | q :: Q, S, h, hl, hT => by
    have hT' : S.thread κ = A ++ x :: q :: (Q ++ y :: B) := hT
    have hxq := h.ne_of_thread_eq hT'
    have hstep : S.Step x q := by
      have := h.chain κ
      rw [hT', List.isChain_append_cons_cons] at this
      exact this.2.1
    have hnd := h.thread_nodup κ
    rw [hT'] at hnd
    have hyx : y ≠ x := by
      have := (List.nodup_append.mp hnd).2.1
      simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at this
      exact fun e => this.1.2.2.1 e.symm
    have hyq : y ≠ q := by
      have := (List.nodup_append.mp hnd).2.1
      simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at this
      exact fun e => this.2.1.2.1 e.symm
    obtain ⟨S', hS', hl', hT'', hsucc, hleg, hlive, hother⟩ :=
      Base.contract_loop κ A B x y Q (S.contract x q hxq) (h.contract hxq hT')
        (linkedAt_contract hxq hstep hl) (h.contract_thread hxq hT')
    exact ⟨S', hS', hl', hT'', by rw [hsucc, contract_succ_of_ne hxq hyx hyq], hleg,
      hlive.trans (contract_live_subset hxq), fun κ' hκ => by
        rw [hother κ' hκ, h.contract_thread_of_ne hxq (by simp [hT']) hκ]⟩

/-- **Forward loop.** If a thread passes `x`, then the stops `Q`, then a stop `y` that arrives
where `x` does, and `x` arrives no later than the next leg `o'` of `y` leaves, there is a sound
system with the same legs, none new, fewer stops, and the thread going from `x` on as it went
from `y` on. -/
theorem OK.loop (h : S.OK U M) (κ : Fin r) {A Q B : List ι} {o' : ι}
    (hT : S.thread κ = A ++ x :: (Q ++ y :: B)) (ho' : S.succ y = some o')
    (hloc : (S.leg y).dst = (S.leg x).dst) (htime : (S.leg x).arr ≤ (S.leg o').dep) :
    ∃ S' : ThreadSys n t p r ι, S'.OK U M ∧ S'.leg = S.leg ∧ S'.live ⊆ S.live ∧
      S'.size < S.size := by
  obtain ⟨S', hS', hl', hT', hsucc, hleg, hlive, hother⟩ :=
    Base.contract_loop κ A B x y Q S h.toBase (fun i _ => h.linked i) hT
  refine ⟨S', ⟨hS', fun i => ?_⟩, hleg, hlive, ?_⟩
  · by_cases hix : i = x
    · subst hix
      intro j hj
      rw [hsucc, ho'] at hj
      obtain rfl := Option.some.inj hj
      rw [hleg]
      exact ⟨hloc ▸ (h.linked y _ ho').1, htime⟩
    · exact hl' i hix
  · refine Finset.sum_lt_sum (fun κ' _ => ?_) ⟨κ, Finset.mem_univ κ, ?_⟩
    · by_cases hκ : κ' = κ
      · subst hκ
        rw [hT', hT]
        simp only [List.length_append, List.length_cons]
        omega
      · rw [hother κ' hκ]
    · rw [hT', hT]
      simp only [List.length_append, List.length_cons]
      omega

/-! ### Delay -/

variable (S) in
/-- The leg `b`, flown later so as to arrive when the leg `c` leaves. -/
def delayLeg (b c : ι) : Leg n t :=
  ⟨(S.leg b).src, (S.leg b).dst, (S.leg c).dep - ((S.leg b).arr - (S.leg b).dep),
    (S.leg c).dep, (S.leg b).pax⟩

variable (S) in
/-- The system in which the leg `b` is flown later, so as to arrive when the leg `c` leaves. -/
def delay (b c : ι) : ThreadSys n t p r ι where
  leg := Function.update S.leg b (S.delayLeg b c)
  live := S.live
  succ := S.succ
  start := S.start
  thread := S.thread

theorem delay_leg_of_ne {b c i : ι} (h : i ≠ b) : (S.delay b c).leg i = S.leg i :=
  Function.update_of_ne h _ _

theorem delay_leg_self (b c : ι) : (S.delay b c).leg b = S.delayLeg b c :=
  Function.update_self ..

theorem delay_dst (b c i : ι) : ((S.delay b c).leg i).dst = (S.leg i).dst := by
  by_cases h : i = b
  · rw [h, delay_leg_self]
    rfl
  · rw [delay_leg_of_ne h]

theorem delay_src (b c i : ι) : ((S.delay b c).leg i).src = (S.leg i).src := by
  by_cases h : i = b
  · rw [h, delay_leg_self]
    rfl
  · rw [delay_leg_of_ne h]

/-- **Delay.** If a thread flies the leg `b` and then the leg `c` of one plane, and `b` arrives
before `c` leaves, the system in which `b` arrives when `c` leaves is sound, with the same live
legs, threads and landings, and a smaller slack. -/
theorem OK.delay (h : S.OK U M) (κ : Fin r) {A B : List ι} {a b c : ι}
    (hT : S.thread κ = A ++ a :: b :: c :: B) (hab : S.succ a = some b)
    (hbc : S.succ b = some c) (hlt : (S.leg b).arr < (S.leg c).dep) :
    (S.delay b c).OK U M ∧ (S.delay b c).slack M < S.slack M := by
  have hbκ : b ∈ S.thread κ := by simp [hT]
  have hblive := h.live_of_mem_thread hbκ
  have hposb := h.toBase.dep_le_arr hblive
  have hcb : c ≠ b := (h.succ_ne hbc).symm
  have hab' : a ≠ b := h.succ_ne hab
  have hlab := h.linked a b hab
  have hdep : ∀ i, (S.leg i).dep ≤ ((S.delay b c).leg i).dep := fun i => by
    by_cases hi : i = b
    · rw [hi, delay_leg_self]
      dsimp only [delayLeg]
      omega
    · rw [delay_leg_of_ne hi]
  have hstep : ∀ u v, v ≠ b → S.Step u v → (S.delay b c).Step u v := by
    rintro u v hv (hfly | ⟨o, ho, hloc, htime⟩)
    · exact Or.inl hfly
    · refine Or.inr ⟨o, ho, ?_, ?_⟩
      · rw [delay_dst, delay_src]
        exact hloc
      · rw [delay_leg_of_ne hv]
        exact htime.trans (hdep o)
  have hnd := h.thread_nodup κ
  rw [hT] at hnd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine
      { flies := ?_
        pos := ?_
        bound := ?_
        succ_live := h.succ_live
        sink := fun i hi hnone => by
          rw [delay_dst]
          exact h.sink i hi hnone
        source := h.source
        start_inj := h.start_inj
        start_live := h.start_live
        start_ci := fun k => by
          rw [delay_src]
          exact h.start_ci k
        stop := h.stop
        chain := ?_
        head := fun κ' => by
          obtain ⟨z, hz, hzd⟩ := h.head κ'
          exact ⟨z, hz, by rw [delay_dst]; exact hzd⟩
        last := fun κ' => by
          obtain ⟨z, o, hz, hzo, hsrc⟩ := h.last κ'
          exact ⟨z, o, hz, hzo, by rw [delay_src]; exact hsrc⟩
        nodup := h.nodup }
    · intro i hi
      by_cases hib : i = b
      · subst hib
        obtain ⟨τ, hτ, harr⟩ := h.flies i hi
        rw [delay_leg_self]
        exact ⟨τ, hτ, by dsimp only [delayLeg]; omega⟩
      · rw [delay_leg_of_ne hib]
        exact h.flies i hi
    · obtain ⟨ρ, hρ⟩ := h.pos
      refine ⟨ρ, fun i hi => ?_⟩
      by_cases hib : i = b
      · subst hib
        rw [delay_leg_self]
        rcases hρ i hi with hlt | hlt
        · left
          dsimp only [delayLeg]
          omega
        · exact Or.inr hlt
      · rw [delay_leg_of_ne hib]
        exact hρ i hi
    · intro i hi
      by_cases hib : i = b
      · subst hib
        rw [delay_leg_self]
        have hc := (h.succ_live _ _ hbc).2
        have := h.toBase.dep_le_arr hc
        have := h.bound c hc
        dsimp only [delayLeg]
        omega
      · rw [delay_leg_of_ne hib]
        exact h.bound i hi
    · intro κ'
      change (S.thread κ').IsChain (S.delay b c).Step
      by_cases hκ : κ' = κ
      · subst hκ
        have hch := h.chain κ'
        rw [hT, List.isChain_append_cons_cons] at hch ⊢
        have hbA : b ∉ A := fun hb => (List.nodup_append.mp hnd).2.2 b hb b (by simp) rfl
        have hbcB : b ∉ c :: B := by
          have := (List.nodup_append.mp hnd).2.1
          simp only [List.nodup_cons] at this
          exact this.2.1
        refine ⟨hch.1.imp_of_mem_imp fun u v _ hv huv => hstep u v ?_ huv, Or.inl hab,
          hch.2.2.imp_of_mem_tail_imp fun u v _ hv huv =>
            hstep u v (fun e => hbcB (e ▸ hv)) huv⟩
        rintro rfl
        rcases List.mem_append.mp hv with hv | hv
        · exact hbA hv
        · exact hab' (List.mem_singleton.mp hv).symm
      · exact (h.chain κ').imp_of_mem_imp fun u v _ hv huv =>
          hstep u v (fun e => hκ (h.thread_inj (e ▸ hv) hbκ)) huv
  · intro i j hij
    rw [delay_dst, delay_src]
    refine ⟨(h.linked i j hij).1, ?_⟩
    by_cases hib : i = b
    · subst hib
      obtain rfl := Option.some.inj (hij.symm.trans hbc)
      rw [delay_leg_self, delay_leg_of_ne hcb]
      exact le_refl _
    · rw [delay_leg_of_ne hib]
      exact (h.linked i j hij).2.trans (hdep j)
  · refine Finset.sum_lt_sum (fun i _ => Nat.sub_le_sub_left (hdep i) M)
      ⟨b, hblive, ?_⟩
    have hc := (h.succ_live _ _ hbc).2
    have := h.bound c hc
    have := h.toBase.dep_le_arr hc
    rw [delay_leg_self]
    dsimp only [delayLeg]
    omega

end ThreadSys

end ZenoFront
