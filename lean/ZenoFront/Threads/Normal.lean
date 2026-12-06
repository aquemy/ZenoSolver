/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Moves

/-!
# The normal form of a thread system (Lemma 3.1 of the thread paper, on legs)

A sound thread system is *normal* (`ThreadSys.Normal`) if none of the three moves of
`Moves.lean` applies: no shortcut back, no forward loop, no delay. Every sound system leads to a
normal one with the same number of threads, no later arrival and no new landing
(`ThreadSys.OK.exists_normal`): a shortcut keeps the legs and deletes stops, a forward loop
loses legs or keeps them and deletes stops, a delay keeps both and makes a leg leave later, so
(number of live legs, number of stops, total slack) decreases in the lexicographic order.

In a normal system the legs that a thread flies (`ThreadSys.flown`) form a walk from `C_G` to
`C_I` through distinct locations, and each leaves no later than the previous one arrives
(`ThreadSys.OK.flown_spec`): this is Lemma 3.1 of the thread paper together with the timetable
inequality of Definition 5.23 (thread paper: 2.1), and what `Extract.lean` reads a thread
configuration from.

## Main definitions

* `ZenoFront.ThreadSys.Normal`: no move applies.
* `ZenoFront.ThreadSys.flown`: the legs that a thread flies.
* `ZenoFront.ThreadSys.Flown`: the properties of the flown legs of a normal system.

## Main results

* `ZenoFront.ThreadSys.OK.exists_normal`: every sound system leads to a normal one.
* `ZenoFront.ThreadSys.OK.flown_spec`: the flown legs of a normal system.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p r : ℕ} {ι : Type}

namespace ThreadSys

variable (S : ThreadSys n t p r ι) {U : FlightGraph n} {M : ℕ}

/-- **A normal thread system**: no shortcut back, no forward loop and no delay applies. -/
structure Normal : Prop where
  /-- No shortcut back: a later stop of a thread, not the next one, that arrives where the plane
  of `x` leaves arrives after it leaves. -/
  no_back : ∀ (κ : Fin r) (A Q B : List ι) (x y o : ι), S.thread κ = A ++ x :: (Q ++ y :: B) →
    Q ≠ [] → S.succ x = some o → (S.leg y).dst = (S.leg o).src → (S.leg o).dep < (S.leg y).arr
  /-- No forward loop: the plane of a later stop of a thread that arrives where `x` does leaves
  before `x` arrives. -/
  no_loop : ∀ (κ : Fin r) (A Q B : List ι) (x y o' : ι), S.thread κ = A ++ x :: (Q ++ y :: B) →
    S.succ y = some o' → (S.leg y).dst = (S.leg x).dst → (S.leg o').dep < (S.leg x).arr
  /-- No delay: a plane does not wait between two legs that a thread flies. -/
  no_wait : ∀ (κ : Fin r) (A B : List ι) (a b c : ι), S.thread κ = A ++ a :: b :: c :: B →
    S.succ a = some b → S.succ b = some c → (S.leg c).dep ≤ (S.leg b).arr

variable {S}

/-! ### The measure -/

theorem landings_le_of_subset {S' : ThreadSys n t p r ι} (hleg : S'.leg = S.leg)
    (hlive : S'.live ⊆ S.live) : S'.landings ≤ S.landings := by
  unfold landings
  rw [hleg]
  exact Finset.sum_le_sum_of_subset hlive

theorem size_setThread_lt [DecidableEq ι] {κ : Fin r} {T : List ι}
    (h : T.length < (S.thread κ).length) : (S.setThread κ T).size < S.size := by
  refine Finset.sum_lt_sum (fun κ' _ => ?_) ⟨κ, Finset.mem_univ κ, ?_⟩
  · by_cases hκ : κ' = κ
    · subst hκ
      simpa [setThread] using h.le
    · simp [setThread, hκ]
  · simpa [setThread] using h

theorem landings_delay [DecidableEq ι] (b c : ι) : (S.delay b c).landings = S.landings :=
  Finset.sum_congr rfl fun i _ => by rw [delay_dst]

/-- **Every sound thread system leads to a normal one**, with arrivals at most `M` still and
landings among its own. -/
theorem OK.exists_normal [DecidableEq ι] : ∀ (c s k : ℕ) (S : ThreadSys n t p r ι),
    S.live.card = c → S.size = s → S.slack M = k → S.OK U M →
    ∃ S' : ThreadSys n t p r ι, S'.OK U M ∧ S'.Normal ∧ S'.landings ≤ S.landings := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro S hc hs hk h
  -- a smaller system gives the normal one
  have smaller : ∀ S' : ThreadSys n t p r ι, S'.OK U M → S'.landings ≤ S.landings →
      S'.live.card ≤ c → (S'.live.card = c → S'.size < s ∨ (S'.size = s ∧ S'.slack M < k)) →
      ∃ S'' : ThreadSys n t p r ι, S''.OK U M ∧ S''.Normal ∧ S''.landings ≤ S.landings := by
    intro S' h' hland hcard hrest
    have key : ∃ S'' : ThreadSys n t p r ι, S''.OK U M ∧ S''.Normal ∧
        S''.landings ≤ S'.landings := by
      rcases Nat.lt_or_eq_of_le hcard with hlt | heq
      · exact ihc _ hlt _ _ S' rfl rfl rfl h'
      · rcases hrest heq with hlt | ⟨heq', hlt⟩
        · exact ihs _ hlt _ S' heq rfl rfl h'
        · exact ihk _ hlt S' heq heq' rfl h'
    obtain ⟨S'', h₁, h₂, h₃⟩ := key
    exact ⟨S'', h₁, h₂, h₃.trans hland⟩
  by_cases hback : ∃ (κ : Fin r) (A Q B : List ι) (x y o : ι),
      S.thread κ = A ++ x :: (Q ++ y :: B) ∧ Q ≠ [] ∧ S.succ x = some o ∧
        (S.leg y).dst = (S.leg o).src ∧ (S.leg y).arr ≤ (S.leg o).dep
  · obtain ⟨κ, A, Q, B, x, y, o, hT, hQ, ho, hloc, htime⟩ := hback
    refine smaller _ (h.shortcut κ hT ho hloc htime) le_rfl hc.le fun _ => Or.inl ?_
    rw [← hs]
    refine size_setThread_lt ?_
    have := List.length_pos_iff.mpr hQ
    rw [hT]
    simp only [List.length_append, List.length_cons]
    omega
  by_cases hloop : ∃ (κ : Fin r) (A Q B : List ι) (x y o' : ι),
      S.thread κ = A ++ x :: (Q ++ y :: B) ∧ S.succ y = some o' ∧
        (S.leg y).dst = (S.leg x).dst ∧ (S.leg x).arr ≤ (S.leg o').dep
  · obtain ⟨κ, A, Q, B, x, y, o', hT, ho', hloc, htime⟩ := hloop
    obtain ⟨S', h', hleg, hlive, hsize⟩ := h.loop κ hT ho' hloc htime
    exact smaller S' h' (landings_le_of_subset hleg hlive)
      (hc ▸ Finset.card_le_card hlive) fun _ => Or.inl (hs ▸ hsize)
  by_cases hwait : ∃ (κ : Fin r) (A B : List ι) (a b c : ι),
      S.thread κ = A ++ a :: b :: c :: B ∧ S.succ a = some b ∧ S.succ b = some c ∧
        (S.leg b).arr < (S.leg c).dep
  · obtain ⟨κ, A, B, a, b, c', hT, hab, hbc, hlt⟩ := hwait
    obtain ⟨h', hslack⟩ := h.delay κ hT hab hbc hlt
    exact smaller _ h' (landings_delay b c').le hc.le fun _ => Or.inr ⟨hs, hk ▸ hslack⟩
  · refine ⟨S, h, ⟨?_, ?_, ?_⟩, le_rfl⟩
    · intro κ A Q B x y o hT hQ ho hloc
      by_contra hle
      exact hback ⟨κ, A, Q, B, x, y, o, hT, hQ, ho, hloc, not_lt.mp hle⟩
    · intro κ A Q B x y o' hT ho' hloc
      by_contra hle
      exact hloop ⟨κ, A, Q, B, x, y, o', hT, ho', hloc, not_lt.mp hle⟩
    · intro κ A B a b c' hT hab hbc
      by_contra hle
      exact hwait ⟨κ, A, B, a, b, c', hT, hab, hbc, not_le.mp hle⟩

/-! ### The flown legs -/

/-- A wait back does not change the location. -/
theorem OK.dst_eq_of_step (h : S.OK U M) {x y : ι} (hstep : S.Step x y)
    (hfly : S.succ x ≠ some y) : (S.leg y).dst = (S.leg x).dst := by
  rcases hstep with hf | ⟨o, ho, hloc, -⟩
  · exact absurd hf hfly
  · rw [hloc, (h.linked x o ho).1]

/-- **In a normal system two stops of a thread at one location follow one another**, the
second by a wait back, and the plane of the second leaves before the first arrives. -/
theorem OK.adjacent_of_dst_eq (h : S.OK U M) (hN : S.Normal) {κ : Fin r} {A Q B : List ι}
    {x y : ι} (hT : S.thread κ = A ++ x :: (Q ++ y :: B))
    (hd : (S.leg y).dst = (S.leg x).dst) :
    Q = [] ∧ S.succ x ≠ some y ∧ ∃ o', S.succ y = some o' ∧ (S.leg o').dep < (S.leg x).arr := by
  have hxκ : x ∈ S.thread κ := by simp [hT]
  have hyκ : y ∈ S.thread κ := by simp [hT]
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (h.stop κ x hxκ)
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (h.stop κ y hyκ)
  have h₁ := hN.no_loop κ A Q B x y o' hT ho' hd
  have h₂ := h.linked x o ho
  have h₃ := h.linked y o' ho'
  refine ⟨?_, ?_, o', ho', h₁⟩
  · by_contra hQ
    have := hN.no_back κ A Q B x y o hT hQ ho (hd.trans h₂.1)
    omega
  · intro hfly
    obtain rfl := Option.some.inj (ho.symm.trans hfly)
    have := h.toBase.dep_le_arr (h.live_of_mem_thread hyκ)
    omega

section Flown

variable [DecidableEq ι]

variable (S) in
/-- The legs that a thread flies: the stops that are the next leg of the stop before them. -/
def flown : List ι → List ι
  | a :: b :: rest => if S.succ a = some b then b :: flown (b :: rest) else flown (b :: rest)
  | _ => []

theorem flown_cons_cons_of_eq {a b : ι} {rest : List ι} (h : S.succ a = some b) :
    S.flown (a :: b :: rest) = b :: S.flown (b :: rest) := by
  simp [flown, h]

theorem flown_cons_cons_of_ne {a b : ι} {rest : List ι} (h : S.succ a ≠ some b) :
    S.flown (a :: b :: rest) = S.flown (b :: rest) := by
  simp [flown, h]

/-- A flown leg is the next leg of the stop before it. -/
theorem exists_of_mem_flown {g : ι} : ∀ (L : List ι) (c : ι), g ∈ S.flown (c :: L) →
    ∃ A u B, c :: L = A ++ u :: g :: B ∧ S.succ u = some g
  | [], _, h => by simp [flown] at h
  | d :: L, c, h => by
    by_cases hfly : S.succ c = some d
    · rw [flown_cons_cons_of_eq hfly] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨[], c, L, rfl, hfly⟩
      · obtain ⟨A, u, B, hL, hu⟩ := exists_of_mem_flown L d h
        exact ⟨c :: A, u, B, by rw [hL, List.cons_append], hu⟩
    · rw [flown_cons_cons_of_ne hfly] at h
      obtain ⟨A, u, B, hL, hu⟩ := exists_of_mem_flown L d h
      exact ⟨c :: A, u, B, by rw [hL, List.cons_append], hu⟩

theorem flown_sublist_tail : ∀ (L : List ι), (S.flown L).Sublist L.tail
  | [] => List.Sublist.refl _
  | [_] => List.Sublist.refl _
  | a :: b :: rest => by
    by_cases hfly : S.succ a = some b
    · rw [flown_cons_cons_of_eq hfly]
      exact (flown_sublist_tail (b :: rest)).cons_cons b
    · rw [flown_cons_cons_of_ne hfly]
      exact (flown_sublist_tail (b :: rest)).trans (List.sublist_cons_self b rest)

theorem flown_sublist (L : List ι) : (S.flown L).Sublist L :=
  (flown_sublist_tail L).trans (List.tail_sublist L)

/-- The first flown leg leaves from where the first stop is. -/
theorem OK.src_head_flown (h : S.OK U M) : ∀ (L : List ι) (c : ι), (c :: L).IsChain S.Step →
    ∀ g ∈ (S.flown (c :: L)).head?, (S.leg g).src = (S.leg c).dst
  | [], _, _, g, hg => by simp [flown] at hg
  | d :: L, c, hch, g, hg => by
    obtain ⟨hstep, hch'⟩ := List.isChain_cons_cons.mp hch
    by_cases hfly : S.succ c = some d
    · rw [flown_cons_cons_of_eq hfly] at hg
      obtain rfl : d = g := by simpa using hg
      exact (h.linked c d hfly).1.symm
    · rw [flown_cons_cons_of_ne hfly] at hg
      rw [h.src_head_flown L d hch' g hg, h.dst_eq_of_step hstep hfly]

/-- The last flown leg arrives where the last stop is. -/
theorem OK.dst_getLast_flown (h : S.OK U M) : ∀ (L : List ι) (c : ι),
    (c :: L).IsChain S.Step → ∃ z, (c :: L).getLast? = some z ∧
      ((S.flown (c :: L) = [] ∧ (S.leg z).dst = (S.leg c).dst) ∨
        ∃ g, (S.flown (c :: L)).getLast? = some g ∧ (S.leg g).dst = (S.leg z).dst)
  | [], c, _ => ⟨c, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | d :: L, c, hch => by
    obtain ⟨hstep, hch'⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨z, hz, hcases⟩ := h.dst_getLast_flown L d hch'
    refine ⟨z, by rwa [List.getLast?_cons_cons], ?_⟩
    by_cases hfly : S.succ c = some d
    · rw [flown_cons_cons_of_eq hfly]
      rcases hcases with ⟨hnil, hzd⟩ | ⟨g, hg, hgd⟩
      · exact Or.inr ⟨d, by rw [hnil]; rfl, hzd.symm⟩
      · refine Or.inr ⟨g, ?_, hgd⟩
        have hne : S.flown (d :: L) ≠ [] := fun hnil => by
          rw [hnil] at hg
          cases hg
        obtain ⟨g', F, hF⟩ := List.exists_cons_of_ne_nil hne
        rw [hF] at hg ⊢
        rwa [List.getLast?_cons_cons]
    · rw [flown_cons_cons_of_ne hfly]
      rcases hcases with ⟨hnil, hzd⟩ | ⟨g, hg, hgd⟩
      · exact Or.inl ⟨hnil, hzd.trans (h.dst_eq_of_step hstep hfly)⟩
      · exact Or.inr ⟨g, hg, hgd⟩

/-- The chain of the flown legs after a flown leg `f` whose stop, or the stop after it by a
wait back, is `c`. -/
theorem OK.isChain_cons_flown (h : S.OK U M) (hN : S.Normal) (κ : Fin r) :
    ∀ (L : List ι) (c : ι) (P : List ι) (f a : ι) (A : List ι), S.thread κ = P ++ c :: L →
    S.succ a = some f → ((f = c ∧ P = A ++ [a]) ∨
      (P = A ++ [a, f] ∧ S.succ f ≠ some c ∧ (S.leg c).dst = (S.leg f).dst)) →
    (f :: S.flown (c :: L)).IsChain fun f g =>
      (S.leg f).dst = (S.leg g).src ∧ (S.leg g).dep ≤ (S.leg f).arr
  | [], c, _, f, _, _, _, _, _ => by simp [flown]
  | d :: L, c, P, f, a, A, hT, haf, hcases => by
    have hT' : S.thread κ = (P ++ [c]) ++ d :: L := by rw [hT]; simp
    have hstep : S.Step c d := by
      have := h.chain κ
      rw [hT, List.isChain_append_cons_cons] at this
      exact this.2.1
    by_cases hfly : S.succ c = some d
    · rw [flown_cons_cons_of_eq hfly, List.isChain_cons_cons]
      refine ⟨?_, h.isChain_cons_flown hN κ L d (P ++ [c]) d c P hT' hfly (Or.inl ⟨rfl, rfl⟩)⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hnf, hd⟩
      · exact ⟨(h.linked f d hfly).1, hN.no_wait κ A L a f d (by rw [hT]; simp) haf hfly⟩
      · obtain ⟨-, -, o', ho', hlt⟩ := h.adjacent_of_dst_eq hN (κ := κ) (A := A ++ [a])
          (Q := []) (B := d :: L) (x := f) (y := c) (by rw [hT]; simp) hd
        obtain rfl := Option.some.inj (ho'.symm.trans hfly)
        exact ⟨hd ▸ (h.linked c o' hfly).1, hlt.le⟩
    · rw [flown_cons_cons_of_ne hfly]
      have hdc := h.dst_eq_of_step hstep hfly
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hnf, hd⟩
      · exact h.isChain_cons_flown hN κ L d (A ++ [a] ++ [f]) f a A hT' haf
          (Or.inr ⟨by simp, hfly, hdc⟩)
      · exfalso
        obtain ⟨hQ, -, -⟩ := h.adjacent_of_dst_eq hN (κ := κ) (A := A ++ [a])
          (Q := [c]) (B := L) (x := f) (y := d) (by rw [hT]; simp) (hdc.trans hd)
        cases hQ

/-- **In a normal system every flown leg of a thread leaves where the previous one arrives, no
later than it arrives.** -/
theorem OK.isChain_flown (h : S.OK U M) (hN : S.Normal) (κ : Fin r) :
    ∀ (L : List ι) (c : ι) (P : List ι), S.thread κ = P ++ c :: L →
    (S.flown (c :: L)).IsChain fun f g =>
      (S.leg f).dst = (S.leg g).src ∧ (S.leg g).dep ≤ (S.leg f).arr
  | [], _, _, _ => by simp [flown]
  | d :: L, c, P, hT => by
    have hT' : S.thread κ = (P ++ [c]) ++ d :: L := by rw [hT]; simp
    by_cases hfly : S.succ c = some d
    · rw [flown_cons_cons_of_eq hfly]
      exact h.isChain_cons_flown hN κ L d (P ++ [c]) d c P hT' hfly (Or.inl ⟨rfl, rfl⟩)
    · rw [flown_cons_cons_of_ne hfly]
      exact h.isChain_flown hN κ L d (P ++ [c]) hT'

/-- In a normal system two flown legs of a thread arrive at different locations. -/
theorem OK.eq_of_mem_flown_of_dst_eq (h : S.OK U M) (hN : S.Normal) (κ : Fin r) {f g : ι}
    (hf : f ∈ S.flown (S.thread κ)) (hg : g ∈ S.flown (S.thread κ))
    (hd : (S.leg f).dst = (S.leg g).dst) : f = g := by
  by_contra hne
  obtain ⟨c, hc, -⟩ := h.head κ
  obtain ⟨L, hL⟩ : ∃ L, S.thread κ = c :: L := by
    cases hT : S.thread κ with
    | nil => rw [hT] at hc; cases hc
    | cons c' L => rw [hT] at hc; exact ⟨L, by rw [Option.some.inj hc]⟩
  have hnd := h.thread_nodup κ
  rw [hL] at hf hg
  obtain ⟨A, u, B, hT, hu⟩ := exists_of_mem_flown L c hg
  obtain ⟨A', u', B', hT', hu'⟩ := exists_of_mem_flown L c hf
  rw [← hL] at hT hT'
  have hfT : f ∈ A ++ u :: g :: B := by rw [← hT, hT']; simp
  simp only [List.mem_append, List.mem_cons] at hfT
  rcases hfT with hfA | rfl | hfg | hfB
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hfA
    obtain ⟨hQ, -, -⟩ := h.adjacent_of_dst_eq hN (κ := κ) (A := A₁) (Q := A₂ ++ [u]) (B := B)
      (x := f) (y := g) (by rw [hT]; simp) hd.symm
    simp at hQ
  · exact (h.adjacent_of_dst_eq hN (κ := κ) (A := A) (Q := []) (B := B) (x := f) (y := g)
      (by rw [hT]; simp) hd.symm).2.1 hu
  · exact hne hfg
  · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hfB
    obtain ⟨rfl, hnf, -⟩ := h.adjacent_of_dst_eq hN (κ := κ) (A := A ++ [u]) (Q := B₁)
      (B := B₂) (x := g) (y := f) (by rw [hT]; simp) hd
    rw [hT] at hnd hT'
    have hnd' : ((A ++ [u, g]) ++ f :: B₂).Nodup := by simpa using hnd
    have hfA : f ∉ A ++ [u, g] := fun hm =>
      (List.nodup_append.mp hnd').2.2 f hm f (by simp) rfl
    have hfB₂ : f ∉ B₂ := by
      have := (List.nodup_append.mp hnd').2.1
      exact (List.nodup_cons.mp this).1
    have heq : (A' ++ [u']) ++ f :: B' = (A ++ [u, g]) ++ f :: B₂ := by simpa using hT'.symm
    obtain ⟨h₁, -, -⟩ := (List.append_cons_inj_of_notMem hfA hfB₂).mp heq.symm
    have h₂ : (A ++ [u]) ++ [g] = A' ++ [u'] := by simpa using h₁
    obtain rfl : g = u' := by simpa using (List.append_inj' h₂ rfl).2
    exact hnf hu'

/-- The flown legs of the threads of a normal system: live legs; for every thread a walk from
`C_G` to `C_I` through distinct locations, each leg leaving no later than the previous one
arrives; and no leg flown twice. -/
structure Flown (S : ThreadSys n t p r ι) (F : Fin r → List ι) : Prop where
  /-- The flown legs are live. -/
  live : ∀ κ, ∀ f ∈ F κ, f ∈ S.live
  /-- The first flown leg of a thread leaves `C_G`. -/
  head : ∀ κ, ∃ f, (F κ).head? = some f ∧ (S.leg f).src = .cg
  /-- The last flown leg of a thread arrives in `C_I`. -/
  last : ∀ κ, ∃ f, (F κ).getLast? = some f ∧ (S.leg f).dst = .ci
  /-- Each flown leg leaves where the previous one arrives, no later than it arrives. -/
  chain : ∀ κ, (F κ).IsChain fun f g =>
    (S.leg f).dst = (S.leg g).src ∧ (S.leg g).dep ≤ (S.leg f).arr
  /-- The flown legs of a thread arrive at different locations, none at `C_G`. -/
  nodup_dst : ∀ κ, (Loc.cg :: (F κ).map fun f => (S.leg f).dst).Nodup
  /-- No leg is flown by two threads, or twice by one. -/
  nodup : ((List.finRange r).flatMap F).Nodup

/-- **The flown legs of a normal thread system** (Lemma 3.1 of the thread paper, on legs): every
thread flies a walk from `C_G` to `C_I` through distinct locations, and each of its legs leaves
no later than the previous one arrives. -/
theorem OK.flown_spec (h : S.OK U M) (hN : S.Normal) :
    S.Flown fun κ => S.flown (S.thread κ) := by
  have hcons : ∀ κ, ∃ c L, S.thread κ = c :: L ∧ (S.leg c).dst = .cg := fun κ => by
    obtain ⟨c, hc, hcd⟩ := h.head κ
    cases hT : S.thread κ with
    | nil => rw [hT] at hc; cases hc
    | cons c' L => rw [hT] at hc; exact ⟨c', L, rfl, by rwa [Option.some.inj hc]⟩
  have hlast : ∀ κ, ∃ g, (S.flown (S.thread κ)).getLast? = some g ∧ (S.leg g).dst = .ci := by
    intro κ
    obtain ⟨c, L, hT, hcd⟩ := hcons κ
    obtain ⟨z', o, hz', hzo, hsrc⟩ := h.last κ
    have hch := h.chain κ
    rw [hT] at hch hz' ⊢
    obtain ⟨z, hz, hcases⟩ := h.dst_getLast_flown L c hch
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    have hzd : (S.leg z).dst = .ci := by rw [(h.linked z o hzo).1, hsrc]
    rcases hcases with ⟨-, hzc⟩ | ⟨g, hg, hgd⟩
    · rw [hzd, hcd] at hzc
      cases hzc
    · exact ⟨g, hg, hgd.trans hzd⟩
  refine
    { live := fun κ f hf => h.live_of_mem_thread ((flown_sublist _).subset hf)
      head := fun κ => ?_
      last := hlast
      chain := fun κ => ?_
      nodup_dst := fun κ => ?_
      nodup := h.nodup.sublist (List.Sublist.flatMap_right _ fun κ _ => flown_sublist _) }
  · obtain ⟨c, L, hT, hcd⟩ := hcons κ
    obtain ⟨g, hg, -⟩ := hlast κ
    have hch := h.chain κ
    rw [hT] at hch hg ⊢
    cases hF : S.flown (c :: L) with
    | nil => rw [hF] at hg; cases hg
    | cons g₀ F =>
      exact ⟨g₀, rfl, by rw [h.src_head_flown L c hch g₀ (by rw [hF]; rfl), hcd]⟩
  · obtain ⟨c, L, hT, -⟩ := hcons κ
    rw [hT]
    exact h.isChain_flown hN κ L c [] (by rw [hT]; rfl)
  · rw [List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨f, hf, hfd⟩ := List.mem_map.mp hmem
      obtain ⟨c, L, hT, hcd⟩ := hcons κ
      rw [hT] at hf
      obtain ⟨A, u, B, hTA, hu⟩ := exists_of_mem_flown L c hf
      have hdd : (S.leg f).dst = (S.leg c).dst := by rw [hfd, hcd]
      cases A with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj hTA
        exact (h.adjacent_of_dst_eq hN (κ := κ) (A := []) (Q := []) (B := B) (x := c) (y := f)
          (by rw [hT, hTA]; rfl) hdd).2.1 hu
      | cons a A' =>
        obtain ⟨rfl, hL⟩ := List.cons.inj hTA
        obtain ⟨hQ, -, -⟩ := h.adjacent_of_dst_eq hN (κ := κ) (A := []) (Q := A' ++ [u])
          (B := B) (x := c) (y := f) (by rw [hT, hL]; simp) hdd
        simp at hQ
    · exact ((h.thread_nodup κ).sublist (flown_sublist _)).map_on fun f hf g hg hd =>
        h.eq_of_mem_flown_of_dst_eq hN κ hf hg hd

end Flown

end ThreadSys

end ZenoFront
