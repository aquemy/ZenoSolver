/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.System
public import ZenoFront.Threads.Shortest

/-!
# The threads of a plan (Lemma 1.2(b) of the thread paper, on legs)

A feasible plan with `p` planes and `p + r` passengers has a thread system of size `r` on its
legs (`Feasible.exists_threadSys`). Every passenger has a chain of legs that carry it, from `C_I`
to `C_G` (`Feasible.exists_chain_idx`). A partial injection `ψ` on the legs sends a leg `ℓ`, with
next leg `o` on its plane, to `o` if `o` is in no chain (the plane flies `o` empty: a flight
step), and to the leg before `o` in its chain otherwise (the passenger of `o` waited for the
plane: a wait back). It is undefined on the last leg of a plane and where `o` is the first leg
of a chain. The track of `ψ` from the last leg of a passenger's chain is a list of stops joined
by steps, from `C_G`; the `p + r` tracks do not meet, and at most `p` of them end at the last leg
of a plane. The others end where a plane leaves `C_I`: they are threads.

The legs from a location to itself are removed first (`dropLoops`), so that every leg lasts at
least `1` under `Network.Positive`, and every leg of duration `0` climbs for the rank of
`Network.ZeroAcyclic`: the thread paper ignores these flights.

## Main definitions

* `ZenoFront.dropLoops`: a plan without its legs from a location to itself.

## Main results

* `ZenoFront.GFeasible.dropLoops`, `ZenoFront.Feasible.dropLoops`: that plan is feasible, ends
  no later, and lands among the landings of the plan, on a flight graph and on a network.
* `ZenoFront.GFeasible.exists_threadSys`: **Lemma 1.2(b)**, on legs, for a flight graph: the
  flights may be directed, some may be missing, and the hubs may be joined.
* `ZenoFront.Feasible.exists_threadSys`: its case for a network.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p r : ℕ} {N : Network n} {U : FlightGraph n}

/-! ### Plans without legs from a location to itself -/

/-- A plan without its legs from a location to itself. -/
def dropLoops (P : Plan n t p) : Plan n t p :=
  fun k => (P k).filter fun ℓ => decide (ℓ.src ≠ ℓ.dst)

/-- Removing the legs from a location to itself from a route leaves a route with the same end,
no later. -/
theorem isRoute_filter_loops : ∀ (L : List (Leg n t)) (x : Loc n) (τ : ℕ),
    (∀ ℓ ∈ L, ℓ.dep ≤ ℓ.arr) → IsRoute x τ L →
    IsRoute x τ (L.filter fun ℓ => decide (ℓ.src ≠ ℓ.dst)) ∧
      finalLoc x (L.filter fun ℓ => decide (ℓ.src ≠ ℓ.dst)) = finalLoc x L ∧
      endTime τ (L.filter fun ℓ => decide (ℓ.src ≠ ℓ.dst)) ≤ endTime τ L
  | [], _, _, _, _ => ⟨trivial, rfl, le_rfl⟩
  | ℓ :: L, x, τ, hle, ⟨hsrc, hτ, hr⟩ => by
    obtain ⟨ih₁, ih₂, ih₃⟩ := isRoute_filter_loops L ℓ.dst ℓ.arr
      (fun m hm => hle m (List.mem_cons_of_mem _ hm)) hr
    have hℓ := hle ℓ List.mem_cons_self
    by_cases hloop : ℓ.src = ℓ.dst
    · rw [List.filter_cons_of_neg (by simpa using hloop)]
      have hx : ℓ.dst = x := hloop ▸ hsrc
      rw [hx] at ih₁ ih₂
      exact ⟨ih₁.mono (hτ.trans hℓ), by rw [ih₂, finalLoc_cons, hx],
        (endTime_mono (hτ.trans hℓ) _).trans ih₃⟩
    · rw [List.filter_cons_of_pos (by simpa using hloop)]
      exact ⟨⟨hsrc, hτ, ih₁⟩, ih₂, ih₃⟩

theorem routeLandings_filter_le (q : Leg n t → Bool) : ∀ L : List (Leg n t),
    routeLandings (L.filter q) ≤ routeLandings L
  | [] => le_rfl
  | ℓ :: L => by
    have ih := routeLandings_filter_le q L
    by_cases hq : q ℓ = true
    · rw [List.filter_cons_of_pos hq]
      unfold routeLandings
      split
      · exact Multiset.cons_le_cons _ ih
      · exact ih
    · rw [List.filter_cons_of_neg hq]
      refine ih.trans ?_
      conv_rhs => unfold routeLandings
      split
      · exact Multiset.le_cons_self _ _
      · exact le_rfl

/-- **The legs from a location to itself can be removed from a feasible plan of a flight
graph**: the plan obtained is feasible, has no such leg, ends no later, and its landings are
among those of the plan. -/
theorem GFeasible.dropLoops {P : Plan n t p} (hP : GFeasible U P) :
    GFeasible U (dropLoops P) ∧ (∀ k, ∀ ℓ ∈ dropLoops P k, ℓ.src ≠ ℓ.dst) ∧
      planMakespan (dropLoops P) ≤ planMakespan P ∧
      planLandings (dropLoops P) ≤ planLandings P := by
  have hle : ∀ k, ∀ ℓ ∈ P k, ℓ.dep ≤ ℓ.arr := fun k ℓ hℓ => by
    obtain ⟨τ, -, h⟩ := (hP.planes k).flies ℓ hℓ
    omega
  refine ⟨⟨fun k => ?_, fun π => ?_⟩, fun k ℓ hℓ => by simpa using (List.mem_filter.mp hℓ).2,
    Finset.sup_mono_fun fun k _ => ?_, Finset.sum_le_sum fun k _ => routeLandings_filter_le _ _⟩
  · obtain ⟨h₁, h₂, -⟩ := isRoute_filter_loops (P k) .ci 0 (hle k) (hP.planes k).route
    exact ⟨fun ℓ hℓ => (hP.planes k).flies ℓ (List.mem_filter.mp hℓ).1, h₁,
      h₂.trans (hP.planes k).ends⟩
  · obtain ⟨route, hperm, hroute, hfin⟩ := hP.pax π
    have hle' : ∀ ℓ ∈ route, ℓ.dep ≤ ℓ.arr := fun ℓ hℓ => by
      obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp
        (mem_allLegs_of_mem_paxLegs (hperm.mem_iff.mp hℓ)).1
      exact hle k ℓ hk
    obtain ⟨h₁, h₂, -⟩ := isRoute_filter_loops route .ci 0 hle' hroute
    refine ⟨route.filter fun ℓ => decide (ℓ.src ≠ ℓ.dst), ?_, h₁, h₂.trans hfin⟩
    have : paxLegs (ZenoFront.dropLoops P) π =
        (paxLegs P π).filter fun ℓ => decide (ℓ.src ≠ ℓ.dst) := by
      unfold paxLegs allLegs ZenoFront.dropLoops
      rw [← List.filter_flatMap, List.filter_comm]
    rw [this]
    exact hperm.filter _
  · exact (isRoute_filter_loops (P k) .ci 0 (hle k) (hP.planes k).route).2.2

/-- **The legs from a location to itself can be removed from a feasible plan**: the plan
obtained is feasible, has no such leg, ends no later, and its landings are among those of the
plan. -/
theorem Feasible.dropLoops {P : Plan n t p} (hP : Feasible N P) :
    Feasible N (dropLoops P) ∧ (∀ k, ∀ ℓ ∈ dropLoops P k, ℓ.src ≠ ℓ.dst) ∧
      planMakespan (dropLoops P) ≤ planMakespan P ∧
      planLandings (dropLoops P) ≤ planLandings P := by
  obtain ⟨h₁, h₂⟩ := ((feasible_iff_gFeasible N P).mp hP).dropLoops
  exact ⟨(feasible_iff_gFeasible N _).mpr h₁, h₂⟩

/-! ### Threads from the chains of the passengers -/

section Threads

variable {ι : Type} (S : ThreadSys n t p r ι) (ch : Fin t → List ι) (hnd : ∀ π, (ch π).Nodup)
  (hdisj : ∀ π π' a, a ∈ ch π → a ∈ ch π' → π = π')

/-- The stop after a stop on a thread: for a leg with next leg `o`, the leg `o` if it is in no
chain, and the leg before `o` in its chain otherwise. -/
noncomputable def threadNext : ι ≃. ι :=
  pequivOfRel (fun a b => ∃ o, S.succ a = some o ∧
      (chainNext ch hnd hdisj b = some o ∨ (b = o ∧ ∀ π, o ∉ ch π)))
    (fun a b b' ⟨o, ho, h⟩ ⟨o', ho', h'⟩ => by
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
      · exact (chainNext ch hnd hdisj).inj h h'
      · obtain ⟨π, i, -, hi⟩ := chainNext_eq_some.mp h
        exact absurd (List.mem_of_getElem? hi) (h' π)
      · obtain ⟨π, i, -, hi⟩ := chainNext_eq_some.mp h'
        exact absurd (List.mem_of_getElem? hi) (h π)
      · rfl)
    (fun a a' b ⟨o, ho, h⟩ ⟨o', ho', h'⟩ => by
      have : o = o' := by
        rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
        · exact Option.some.inj (h.symm.trans h')
        · obtain ⟨π, i, hi, -⟩ := chainNext_eq_some.mp h
          exact absurd (List.mem_of_getElem? hi) (h' π)
        · obtain ⟨π, i, hi, -⟩ := chainNext_eq_some.mp h'
          exact absurd (List.mem_of_getElem? hi) (h π)
        · rfl
      subst this
      exact S.succ.inj ho ho')

variable {S ch hnd hdisj}

theorem threadNext_eq_some {a b : ι} : threadNext S ch hnd hdisj a = some b ↔
    ∃ o, S.succ a = some o ∧
      (chainNext ch hnd hdisj b = some o ∨ (b = o ∧ ∀ π, o ∉ ch π)) := by
  unfold threadNext
  exact pequivOfRel_eq_some

/-- Two consecutive legs of a chain meet in a central city. -/
theorem hop_of_chainNext (hhop : ∀ π, (ch π).IsChain (Hop S.leg)) {b o : ι}
    (h : chainNext ch hnd hdisj b = some o) : Hop S.leg b o := by
  obtain ⟨π, i, hb, ho⟩ := chainNext_eq_some.mp h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ho
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact (hhop π).getElem i hi

/-- The next stop on a thread is joined by a step. -/
theorem step_of_threadNext (hhop : ∀ π, (ch π).IsChain (Hop S.leg)) {a b : ι}
    (h : threadNext S ch hnd hdisj a = some b) : S.Step a b := by
  obtain ⟨o, ho, h | ⟨rfl, -⟩⟩ := threadNext_eq_some.mp h
  · obtain ⟨x, hx, hx', hle⟩ := hop_of_chainNext hhop h
    exact Or.inr ⟨o, ho, by rw [hx, hx'], hle⟩
  · exact Or.inl ho

/-- A stop without next stop whose plane goes on: the plane leaves `C_I`, with a passenger on
the first leg of its chain. -/
theorem src_of_threadNext_eq_none {a : Fin t → ι} (ha : ∀ π, (ch π).head? = some (a π))
    (hsrc : ∀ π, (S.leg (a π)).src = .ci) {e o : ι} (h : threadNext S ch hnd hdisj e = none)
    (ho : S.succ e = some o) : (S.leg o).src = .ci := by
  rw [threadNext, pequivOfRel_eq_none] at h
  have h₁ : ∃ π, o ∈ ch π := by
    by_contra hall
    push Not at hall
    exact h o ⟨o, ho, Or.inr ⟨rfl, hall⟩⟩
  obtain ⟨π, hπ⟩ := h₁
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hπ
  cases i with
  | zero =>
    rw [← List.head?_eq_getElem?, ha π] at hi
    rw [← Option.some.inj hi]
    exact hsrc π
  | succ i =>
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    exact h ((ch π)[i]'(by omega)) ⟨o, ho, Or.inl (chainNext_eq_some.mpr
      ⟨π, i, List.getElem?_eq_getElem (by omega), hi⟩)⟩

/-- No stop comes before the last leg of a chain. -/
theorem threadNext_symm_last (hhop : ∀ π, (ch π).IsChain (Hop S.leg)) {z : Fin t → ι}
    (hz : ∀ π, (ch π).getLast? = some (z π)) (hdst : ∀ π, (S.leg (z π)).dst = .cg)
    (π : Fin t) : (threadNext S ch hnd hdisj).symm (z π) = none := by
  rw [threadNext, pequivOfRel_symm_eq_none]
  rintro a ⟨o, -, h | ⟨rfl, h⟩⟩
  · obtain ⟨x, hx, -, -⟩ := hop_of_chainNext hhop h
    rw [hdst π] at hx
    cases hx
  · exact h π (List.mem_of_getLast? (hz π))

variable [Fintype ι]

/-- **The threads of a system with chains.** If every passenger has a chain of legs from `C_I`
to `C_G` that meet in central cities, the chains do not meet, and at most `p` legs have no next
leg, then `r = t - p` tracks of `threadNext` from the last legs of chains are threads: lists of
stops joined by steps, from `C_G` to a plane that leaves `C_I`, without common stop. -/
theorem exists_threads_of_chains (hnd : ∀ π, (ch π).Nodup)
    (hdisj : ∀ π π' a, a ∈ ch π → a ∈ ch π' → π = π')
    (hhop : ∀ π, (ch π).IsChain (Hop S.leg)) {a z : Fin t → ι}
    (ha : ∀ π, (ch π).head? = some (a π)) (hz : ∀ π, (ch π).getLast? = some (z π))
    (hsrc : ∀ π, (S.leg (a π)).src = .ci) (hdst : ∀ π, (S.leg (z π)).dst = .cg)
    (hsink : (univ.filter fun i => S.succ i = none).card ≤ p) (ht : p + r ≤ t) :
    ∃ T : Fin r → List ι, (∀ κ, ∀ x ∈ T κ, (S.succ x).isSome) ∧
      (∀ κ, (T κ).IsChain S.Step) ∧ (∀ κ, ∃ x, (T κ).head? = some x ∧ (S.leg x).dst = .cg) ∧
      (∀ κ, ∃ x o, (T κ).getLast? = some x ∧ S.succ x = some o ∧ (S.leg o).src = .ci) ∧
      ((List.finRange r).flatMap T).Nodup := by
  classical
  set ψ := threadNext S ch hnd hdisj with hψ
  have hsource : ∀ π, ψ.symm (z π) = none := threadNext_symm_last hhop hz hdst
  have hon : ∀ π, OnTrack ψ (z π) := fun π => onTrack_of_source (hsource π)
  have hzinj : Function.Injective z := fun π π' h =>
    hdisj π π' (z π) (List.mem_of_getLast? (hz π)) (h ▸ List.mem_of_getLast? (hz π'))
  choose sk hsk hsknone using fun π => (hon π).exists_sink
  -- a stop of the track without next stop is its end
  have hend : ∀ π x, Reach ψ (z π) x → ψ x = none → x = sk π := fun π x hx hnone => by
    rcases Reach.total_right hx (hsk π) with h | h
    · exact h.eq_of_sink hnone
    · exact (h.eq_of_sink (hsknone π)).symm
  have hskinj : Function.Injective sk := fun π π' h => by
    apply hzinj
    rcases Reach.total_left (hsk π) (h ▸ hsk π') with h' | h'
    · exact h'.eq_of_source (hsource π')
    · exact (h'.eq_of_source (hsource π)).symm
  -- at most `p` tracks end at the last leg of a plane
  have hbad : (univ.filter fun π => S.succ (sk π) = none).card ≤ p :=
    (Finset.card_le_card_of_injOn sk (fun π hπ => by simpa using hπ)
      hskinj.injOn).trans hsink
  have hgood : r ≤ (univ.filter fun π => ¬ S.succ (sk π) = none).card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
      (fun π => S.succ (sk π) = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨G, hG, hGcard⟩ := Finset.exists_subset_card_eq hgood
  set e : Fin r → Fin t := fun κ => ((G.equivFinOfCardEq hGcard).symm κ).1 with he
  have heinj : Function.Injective e := fun κ κ' h =>
    (G.equivFinOfCardEq hGcard).symm.injective (Subtype.ext h)
  have hegood : ∀ κ, ¬ S.succ (sk (e κ)) = none := fun κ =>
    (Finset.mem_filter.mp (hG ((G.equivFinOfCardEq hGcard).symm κ).2)).2
  refine ⟨fun κ => walk ψ (z (e κ)), fun κ x hx => ?_, fun κ => ?_, fun κ => ?_, fun κ => ?_, ?_⟩
  · have hreach := (mem_walk (hon (e κ))).mp hx
    cases hnext : ψ x with
    | none =>
      rw [hend (e κ) x hreach hnext]
      exact Option.isSome_iff_ne_none.mpr (hegood κ)
    | some y =>
      obtain ⟨o, ho, -⟩ := threadNext_eq_some.mp hnext
      rw [ho]
      rfl
  · exact (walk_isChain (hon (e κ))).imp fun _ _ h => step_of_threadNext hhop h
  · exact ⟨z (e κ), walk_head? (hon (e κ)), hdst (e κ)⟩
  · obtain ⟨z', hz', hnone⟩ := walk_getLast? (hon (e κ))
    have hmem : z' ∈ walk ψ (z (e κ)) := List.mem_of_getLast? hz'
    obtain rfl := hend (e κ) z' ((mem_walk (hon (e κ))).mp hmem) hnone
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp (hegood κ)
    exact ⟨_, o, hz', ho, src_of_threadNext_eq_none ha hsrc hnone ho⟩
  · refine List.nodup_flatMap.mpr ⟨fun κ _ => walk_nodup (hon (e κ)), ?_⟩
    refine (List.nodup_finRange r).pairwise_of_forall_ne fun κ _ κ' _ hκ => ?_
    intro x hx hx'
    exact hκ (heinj (hzinj (source_eq_of_mem_walk (hsource (e κ)) (hsource (e κ')) hx hx')))

end Threads

/-! ### The thread system of a plan -/

theorem routeLandings_eq_sum_map : ∀ L : List (Leg n t),
    routeLandings L = (L.map fun ℓ => ℓ.dst.cities).sum
  | [] => rfl
  | ⟨src, dst, dep, arr, pax⟩ :: L => by
    have ih := routeLandings_eq_sum_map L
    cases dst <;> simp [routeLandings, Loc.cities, ih]

/-- **Lemma 1.2(b), on legs (the threads of a plan of a flight graph).** A feasible plan with
`p` planes and `p + r` passengers, without leg from a location to itself, in a flight graph
whose flights of duration `0` between different locations form no closed walk, gives a sound
thread system of size `r` on its legs: all of them are live, they arrive by the makespan of the
plan, and their landings are those of the plan. The graph may be directed, lack any flight and
have flights between the hubs. -/
theorem GFeasible.exists_threadSys (hpos : U.ZeroAcyclic) {P : Plan n (p + r) p}
    (hP : GFeasible U P) (hnl : ∀ k, ∀ ℓ ∈ P k, ℓ.src ≠ ℓ.dst) :
    ∃ S : ThreadSys n (p + r) p r (PlanIdx P), S.OK U (planMakespan P) ∧
      S.landings = planLandings P := by
  classical
  choose a c hnd hpax hsrc hch z hz hzd using fun π =>
    exists_chain_idx_of_route P π (hP.pax π) fun b hs hd =>
      hnl b.1 _ (planLeg_mem b) (hs.trans hd.symm)
  have hdisj : ∀ π π' b, b ∈ a π :: c π → b ∈ a π' :: c π' → π = π' := fun π π' b hb hb' =>
    Option.some.inj ((hpax π b hb).symm.trans (hpax π' b hb'))
  have hlen : ∀ k, 0 < (P k).length := fun k => by
    rw [List.length_pos_iff]
    rintro he
    have := (hP.planes k).ends
    rw [he] at this
    cases this
  set S₀ : ThreadSys n (p + r) p r (PlanIdx P) :=
    ⟨planLeg P, univ, planSucc P, fun k => ⟨k, ⟨0, hlen k⟩⟩, fun _ => []⟩ with hS₀
  have hsink : (univ.filter fun i => S₀.succ i = none).card ≤ p := by
    have := Finset.card_le_card_of_injOn (s := univ.filter fun i => S₀.succ i = none)
      (t := (univ : Finset (Fin p))) (fun i : PlanIdx P => i.1) (fun _ _ => Finset.mem_univ _)
      (fun ⟨k, i⟩ hi ⟨k', j⟩ hj hij => by
        have hi' := planSucc_eq_none.mp (Finset.mem_filter.mp hi).2
        have hj' := planSucc_eq_none.mp (Finset.mem_filter.mp hj).2
        dsimp only at hij hi' hj'
        subst hij
        exact PlanIdx.ext' rfl (by dsimp only; omega))
    simpa using this
  obtain ⟨T, hstop, hchain, hhead, hlast, hnodup⟩ := exists_threads_of_chains (S := S₀)
    (ch := fun π => a π :: c π) hnd hdisj hch (a := a) (z := z) (fun _ => rfl) hz hsrc hzd hsink
    le_rfl
  have hfl : ∀ b : PlanIdx P, GFlies U (planLeg P b) := fun b =>
    (hP.planes b.1).flies _ (planLeg_mem b)
  refine ⟨⟨planLeg P, univ, planSucc P, fun k => ⟨k, ⟨0, hlen k⟩⟩, T⟩, ⟨?_, ?_⟩, ?_⟩
  · refine
      { flies := fun b _ => hfl b
        pos := ?_
        bound := fun b _ => ?_
        succ_live := fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        sink := ?_
        source := ?_
        start_inj := fun k k' h => congrArg Sigma.fst h
        start_live := fun _ => Finset.mem_univ _
        start_ci := ?_
        stop := hstop
        chain := hchain
        head := hhead
        last := hlast
        nodup := hnodup }
    · obtain ⟨ρ, hρ⟩ := hpos
      refine ⟨ρ, fun b _ => ?_⟩
      obtain ⟨τ, hτ, harr⟩ := hfl b
      rcases Nat.eq_zero_or_pos τ with rfl | hpos'
      · exact Or.inr (hρ _ _ (hnl b.1 _ (planLeg_mem b)) hτ)
      · left
        dsimp only
        omega
    · exact (arr_le_endTime (P b.1) .ci 0 (hP.planes b.1).route (fun ℓ hℓ => by
        obtain ⟨τ, -, h⟩ := (hP.planes b.1).flies ℓ hℓ
        omega) _ (planLeg_mem b)).trans (endTime_le_planMakespan P b.1)
    · rintro ⟨k, i⟩ - h
      have hi := planSucc_eq_none.mp h
      dsimp only at hi
      have hne : P k ≠ [] := List.length_pos_iff.mp (hlen k)
      have hend := (hP.planes k).ends
      rw [finalLoc_eq_getLast _ _ hne, List.getLast_eq_getElem] at hend
      rw [← hend]
      change ((P k)[i.val]).dst = _
      exact congrArg Leg.dst (getElem_congr_idx (by omega))
    · intro b _
      change (planSucc P).symm b = none ↔ _
      rw [planSucc_symm_eq_none]
      constructor
      · intro h
        exact ⟨b.1, PlanIdx.ext' rfl h.symm⟩
      · rintro ⟨k, rfl⟩
        rfl
    · intro k
      have hr := (hP.planes k).route
      have hne : P k ≠ [] := List.length_pos_iff.mp (hlen k)
      obtain ⟨ℓ, rest, he⟩ := List.exists_cons_of_ne_nil hne
      rw [he] at hr
      change ((P k)[0]'(hlen k)).src = .ci
      simp only [he, List.getElem_cons_zero]
      exact hr.1
  · rintro ⟨k, i⟩ ⟨k', j⟩ h
    obtain ⟨h₁, h₂⟩ := planSucc_eq_some.mp h
    dsimp only at h₁ h₂
    subst h₁
    obtain ⟨j, hj⟩ := j
    dsimp only at h₂
    subst h₂
    exact IsRoute.getElem_succ (hP.planes k).route i.val hj
  · change ∑ b ∈ (univ : Finset (PlanIdx P)), (planLeg P b).dst.cities = _
    rw [planLandings, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [routeLandings_eq_sum_map]
    exact sum_fin_getElem (P k) fun ℓ => ℓ.dst.cities

/-- **Lemma 1.2(b), on legs (the threads of a plan).** A feasible plan with `p` planes and
`p + r` passengers, without leg from a location to itself, in a network whose flights of
duration `0` between different locations form no closed walk, gives a sound thread system of
size `r` on its legs, the legs of the flight graph of the network: all of them are live, they
arrive by the makespan of the plan, and their landings are those of the plan. -/
theorem Feasible.exists_threadSys (hpos : N.ZeroAcyclic) {P : Plan n (p + r) p}
    (hP : Feasible N P) (hnl : ∀ k, ∀ ℓ ∈ P k, ℓ.src ≠ ℓ.dst) :
    ∃ S : ThreadSys n (p + r) p r (PlanIdx P), S.OK N.toGraph (planMakespan P) ∧
      S.landings = planLandings P :=
  ((feasible_iff_gFeasible N P).mp hP).exists_threadSys (U := N.toGraph) hpos hnl

end ZenoFront
