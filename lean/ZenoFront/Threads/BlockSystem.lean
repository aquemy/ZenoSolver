/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Config
public import ZenoFront.Threads.LongestPath

/-!
# Block systems: the precedence graph that two families of configurations share

A thread configuration on a network (`ThreadConfig`) and one on a flight graph (`GThreadConfig`)
have the same timetables up to one function: the duration of the way of a plane between two
flights of its block, `h(a, b)` on a network and the flight time of a simple path on a graph.
A *block system* keeps what the timetables read: the lengths of the routes, the blocks, the
origins, destinations and durations of the flights, and that function. The precedence graph, the
longest-walk formula and the computed makespan are proved once here, and
`Threads/Precedence.lean` and `Threads/GraphPrecedence.lean` read them for the two families.

The *precedence graph* has a source, a sink and the flights as vertices, and the arcs

* `e_{i+1} → e_i` of weight `-ℓ_i` along every route (the thread does not wait forward);
* for the block `(f₁, …, f_j)` of a plane: source `→ f₁` of weight `g₀`, `f_i → f_{i+1}` of
  weight `ℓ(f_i) + g_i` and `f_j →` sink of weight `ℓ(f_j) + g_j`, where `g_i` is the duration
  of the `i`-th way of the plane; for a plane without block, source `→` sink of weight `g₀`.

## Main definitions

* `ZenoFront.PNode`: the vertices.
* `ZenoFront.BlockSys`: a block system; `ZenoFront.BlockSys.Covered`: every flight of a route is
  in a block.
* `ZenoFront.BlockSys.IsTimetable`, `ZenoFront.BlockSys.arrival`, `ZenoFront.BlockSys.makespan`.
* `ZenoFront.BlockSys.arcs`: the arcs of the precedence graph.
* `ZenoFront.BlockSys.makespanLP`: the makespan computed by the Bellman–Ford iteration.

## Main results

* `ZenoFront.BlockSys.feasible_pot_iff`: departures are a timetable with every plane in `C_G` by
  `M` iff they solve the constraints of the graph, with `0` at the source and `M` at the sink.
* `ZenoFront.BlockSys.Covered.exists_isTimetable_iff_noPosCycle`: a covered system has a
  timetable iff no closed walk of its graph has a positive weight.
* `ZenoFront.BlockSys.Covered.makespan_eq_makespanLP`: the makespan, defined as the least latest
  arrival over the timetables, is the computed one.
* `ZenoFront.BlockSys.Covered.isGreatest_weight_of_makespan_eq`: a finite makespan is the
  largest weight of a walk from the source to the sink.
-/

@[expose] public section

namespace ZenoFront

open LongestPath

/-- The vertices of the precedence graph of a thread configuration with `r` routes: the source,
the sink and the flights. -/
inductive PNode (r : ℕ) where
  | src : PNode r
  | snk : PNode r
  | fl (f : Fin r × ℕ) : PNode r
  deriving DecidableEq

/-- The values of departures at the vertices: `0` at the source, `M` at the sink. -/
def PNode.pot {r : ℕ} (dep : Fin r × ℕ → ℕ) (M : ℤ) : PNode r → ℤ
  | .src => 0
  | .snk => M
  | .fl f => dep f

/-- **A block system** for `p` planes and `r` routes: what the timetables of a thread
configuration read. The flight `(κ, i)` is the `i`-th flight of route `κ`, counted from `0`, and
route `κ` has the flights `(κ, 0), …, (κ, rlen κ)`. -/
structure BlockSys (n p r : ℕ) where
  /-- The number of cities of a route: it has one flight more. -/
  rlen : Fin r → ℕ
  /-- The block of a plane: the flights that it flies, in order. -/
  block : Fin p → List (Fin r × ℕ)
  /-- The origin of a flight. -/
  orig : Fin r × ℕ → Loc n
  /-- The destination of a flight. -/
  dest : Fin r × ℕ → Loc n
  /-- The duration of a flight. -/
  len : Fin r × ℕ → ℕ
  /-- The duration of the `j`-th way of plane `k`, from one location to another. -/
  gap : Fin p → ℕ → Loc n → Loc n → ℕ

namespace BlockSys

variable {n p r : ℕ} (S : BlockSys n p r)

/-- The plane `k`, free in `a` at time `τ`, can fly the flights `fs` at the departures `dep`,
the first of them being the `j`-th of its block. -/
def BlockOK (dep : Fin r × ℕ → ℕ) (k : Fin p) : Loc n → ℕ → ℕ → List (Fin r × ℕ) → Prop
  | _, _, _, [] => True
  | a, τ, j, f :: fs => τ + S.gap k j a (S.orig f) ≤ dep f ∧
      BlockOK dep k (S.dest f) (dep f + S.len f) (j + 1) fs

/-- When the plane `k`, free in `a` at time `τ`, arrives in `C_G` after the flights `fs`. -/
def blockArr (dep : Fin r × ℕ → ℕ) (k : Fin p) : Loc n → ℕ → ℕ → List (Fin r × ℕ) → ℕ
  | a, τ, j, [] => τ + S.gap k j a .cg
  | _, _, j, f :: fs => blockArr dep k (S.dest f) (dep f + S.len f) (j + 1) fs

/-- **A timetable**: departures that every plane can fly along its block, and such that every
flight of a route leaves no later than the previous one arrives. -/
structure IsTimetable (dep : Fin r × ℕ → ℕ) : Prop where
  /-- Every plane can fly its block. -/
  block : ∀ k, S.BlockOK dep k .ci 0 0 (S.block k)
  /-- No thread waits forward. -/
  thread : ∀ κ i, i < S.rlen κ → dep (κ, i + 1) ≤ dep (κ, i) + S.len (κ, i)

/-- The latest arrival of a plane in `C_G`, for the departures `dep`. -/
def arrival (dep : Fin r × ℕ → ℕ) : ℕ :=
  Finset.univ.sup fun k => S.blockArr dep k .ci 0 0 (S.block k)

/-- The makespan: the least latest arrival over the timetables, `⊤` if there is none. -/
noncomputable def makespan : WithTop ℕ :=
  ⨅ dep : {dep // S.IsTimetable dep}, (S.arrival dep.1 : WithTop ℕ)

/-- Every flight of a route is in a block. -/
def Covered : Prop := ∀ κ i, i ≤ S.rlen κ → ∃ k, (κ, i) ∈ S.block k

/-! ### The precedence graph -/

/-- The arcs of the routes: `e_{i+1} → e_i` of weight `-ℓ_i`. -/
def threadArcs : List (Arc (PNode r)) :=
  (List.finRange r).flatMap fun κ => (List.range (S.rlen κ)).map fun i =>
    (.fl (κ, i + 1), .fl (κ, i), -(S.len (κ, i) : ℤ))

/-- The arcs of the plane `k`, at the vertex `u` and in `a` a time `δ` after the departure of
`u`, before the flights `fs`, the first of them being the `j`-th of its block. -/
def blockArcs (k : Fin p) : Loc n → PNode r → ℤ → ℕ → List (Fin r × ℕ) → List (Arc (PNode r))
  | a, u, δ, j, [] => [(u, .snk, δ + S.gap k j a .cg)]
  | a, u, δ, j, f :: fs => (u, .fl f, δ + S.gap k j a (S.orig f)) ::
      blockArcs k (S.dest f) (.fl f) (S.len f) (j + 1) fs

/-- **The precedence graph** of a block system. -/
def arcs : List (Arc (PNode r)) :=
  S.threadArcs ++ (List.finRange p).flatMap fun k => S.blockArcs k .ci .src 0 0 (S.block k)

variable {S}

theorem mem_threadArcs {e : Arc (PNode r)} : e ∈ S.threadArcs ↔
    ∃ κ i, i < S.rlen κ ∧ e = (.fl (κ, i + 1), .fl (κ, i), -(S.len (κ, i) : ℤ)) := by
  simp only [threadArcs, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range,
    true_and]
  constructor
  · rintro ⟨κ, i, hi, rfl⟩
    exact ⟨κ, i, hi, rfl⟩
  · rintro ⟨κ, i, hi, rfl⟩
    exact ⟨κ, i, hi, rfl⟩

theorem mem_arcs {e : Arc (PNode r)} : e ∈ S.arcs ↔
    e ∈ S.threadArcs ∨ ∃ k, e ∈ S.blockArcs k .ci .src 0 0 (S.block k) := by
  simp [arcs]

/-! ### The arcs of a block -/

/-- The constraints of the arcs of a block are the block inequalities of a timetable, and the
arrival of the plane in `C_G` by the value of the sink. -/
theorem blockArcs_iff (x : PNode r → ℤ) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (u : PNode r) (δ : ℤ) (τ j : ℕ),
      (∀ f ∈ fs, x (.fl f) = dep f) → x u + δ = τ →
      ((∀ e ∈ S.blockArcs k a u δ j fs, x e.1 + e.2.2 ≤ x e.2.1) ↔
        S.BlockOK dep k a τ j fs ∧ (S.blockArr dep k a τ j fs : ℤ) ≤ x .snk)
  | [], a, u, δ, τ, j, _, hu => by
    simp only [blockArcs, List.forall_mem_singleton, BlockOK, blockArr, true_and]
    push_cast
    constructor <;> intro h <;> omega
  | f :: fs, a, u, δ, τ, j, hfs, hu => by
    have hf := hfs f List.mem_cons_self
    have ih := blockArcs_iff x dep k fs (S.dest f) (.fl f) (S.len f) (dep f + S.len f)
      (j + 1) (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) (by push_cast; omega)
    simp only [blockArcs, List.forall_mem_cons, BlockOK, blockArr, ih, and_assoc]
    refine and_congr_left' ?_
    constructor <;> intro h <;> omega

/-- The values of a solution are nonnegative at the flights of a block. -/
theorem blockArcs_nonneg (x : PNode r → ℤ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (u : PNode r) (δ : ℤ) (j : ℕ),
      (∀ e ∈ S.blockArcs k a u δ j fs, x e.1 + e.2.2 ≤ x e.2.1) → 0 ≤ x u + δ →
      ∀ f ∈ fs, 0 ≤ x (.fl f)
  | [], _, _, _, _, _, _ => by simp
  | f :: fs, a, u, δ, j, h, hu => by
    simp only [blockArcs, List.forall_mem_cons] at h
    have hf : 0 ≤ x (.fl f) := by
      have := h.1
      omega
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact blockArcs_nonneg x k fs _ _ _ _ h.2 (by omega) g hg

/-- A table that is finite at a vertex is finite at the head of an arc that it satisfies. -/
theorem ne_bot_of_add_le {a b : WithBot ℤ} {w : ℤ} (ha : a ≠ ⊥) (h : a + (w : WithBot ℤ) ≤ b) :
    b ≠ ⊥ := fun hb => by
  rw [hb, le_bot_iff, WithBot.add_eq_bot] at h
  exact h.elim ha WithBot.coe_ne_bot

/-- A closed table that is finite where a block starts is finite at its flights and at the
sink. -/
theorem blockArcs_ne_bot (d : PNode r → WithBot ℤ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (u : PNode r) (δ : ℤ) (j : ℕ),
      (∀ e ∈ S.blockArcs k a u δ j fs, d e.1 + (e.2.2 : WithBot ℤ) ≤ d e.2.1) → d u ≠ ⊥ →
      (∀ f ∈ fs, d (.fl f) ≠ ⊥) ∧ d .snk ≠ ⊥
  | [], _, _, _, _, h, hu => by
    simp only [blockArcs, List.forall_mem_singleton] at h
    exact ⟨by simp, ne_bot_of_add_le hu h⟩
  | f :: fs, a, u, δ, j, h, hu => by
    simp only [blockArcs, List.forall_mem_cons] at h
    have hf := ne_bot_of_add_le hu h.1
    obtain ⟨h₁, h₂⟩ := blockArcs_ne_bot d k fs _ _ _ _ h.2 hf
    refine ⟨fun g hg => ?_, h₂⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact h₁ g hg

/-- An arc of a block leaves the vertex where the block starts or one of its flights, and
does not enter the source. -/
theorem blockArcs_ends (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (u : PNode r) (δ : ℤ) (j : ℕ),
      ∀ e ∈ S.blockArcs k a u δ j fs, (e.1 = u ∨ ∃ f ∈ fs, e.1 = .fl f) ∧ e.2.1 ≠ .src
  | [], _, _, _, _, e, he => by
    obtain rfl : e = _ := List.mem_singleton.mp he
    exact ⟨Or.inl rfl, by simp⟩
  | f :: fs, a, u, δ, j, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Or.inl rfl, by simp⟩
    · obtain ⟨h₁, h₂⟩ := blockArcs_ends k fs _ _ _ _ e he
      refine ⟨Or.inr ?_, h₂⟩
      rcases h₁ with h₁ | ⟨g, hg, h₁⟩
      · exact ⟨f, List.mem_cons_self, h₁⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, h₁⟩

/-! ### Timetables are the solutions -/

theorem blockArr_le_arrival (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    S.blockArr dep k .ci 0 0 (S.block k) ≤ S.arrival dep :=
  Finset.le_sup (f := fun k => S.blockArr dep k .ci 0 0 (S.block k)) (Finset.mem_univ k)

/-- The constraints of the precedence graph, route by route and block by block. -/
theorem feasible_arcs_iff (x : PNode r → ℤ) : LongestPath.Feasible S.arcs x ↔
    (∀ κ i, i < S.rlen κ → x (.fl (κ, i + 1)) - S.len (κ, i) ≤ x (.fl (κ, i))) ∧
      ∀ k, ∀ e ∈ S.blockArcs k .ci .src 0 0 (S.block k), x e.1 + e.2.2 ≤ x e.2.1 := by
  constructor
  · intro h
    refine ⟨fun κ i hi => ?_, fun k e he => h e (mem_arcs.mpr (Or.inr ⟨k, he⟩))⟩
    have := h _ (mem_arcs.mpr (Or.inl (mem_threadArcs.mpr ⟨κ, i, hi, rfl⟩)))
    simp only at this
    omega
  · rintro ⟨h₁, h₂⟩ e he
    rcases mem_arcs.mp he with he | ⟨k, he⟩
    · obtain ⟨κ, i, hi, rfl⟩ := mem_threadArcs.mp he
      have := h₁ κ i hi
      simp only
      omega
    · exact h₂ k e he

/-- **Timetables are the solutions of the precedence graph**: departures are a timetable with
every plane in `C_G` by `M` iff, with `0` at the source and `M` at the sink, they satisfy the
constraints of the arcs. -/
theorem feasible_pot_iff (dep : Fin r × ℕ → ℕ) (M : ℤ) :
    LongestPath.Feasible S.arcs (PNode.pot dep M) ↔
      S.IsTimetable dep ∧ ∀ k, (S.blockArr dep k .ci 0 0 (S.block k) : ℤ) ≤ M := by
  rw [feasible_arcs_iff]
  have hb : ∀ k, (∀ e ∈ S.blockArcs k .ci .src 0 0 (S.block k),
      PNode.pot dep M e.1 + e.2.2 ≤ PNode.pot dep M e.2.1) ↔
        S.BlockOK dep k .ci 0 0 (S.block k) ∧ (S.blockArr dep k .ci 0 0 (S.block k) : ℤ) ≤ M :=
    fun k => blockArcs_iff (PNode.pot dep M) dep k (S.block k) .ci .src 0 0 0 (fun _ _ => rfl) rfl
  simp only [hb, forall_and]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨h₂, fun κ i hi => ?_⟩, h₃⟩
    have := h₁ κ i hi
    simp only [PNode.pot] at this
    omega
  · rintro ⟨⟨h₂, h₁⟩, h₃⟩
    refine ⟨fun κ i hi => ?_, h₂, h₃⟩
    have := h₁ κ i hi
    simp only [PNode.pot]
    omega

/-- **A solution of the precedence graph of a covered system gives a timetable** with every
plane in `C_G` by the value of the sink. -/
theorem Covered.exists_isTimetable_of_feasible (hS : S.Covered) {x : PNode r → ℤ}
    (hx : LongestPath.Feasible S.arcs x) (hs : x .src = 0) :
    ∃ dep, S.IsTimetable dep ∧ ∀ k, (S.blockArr dep k .ci 0 0 (S.block k) : ℤ) ≤ x .snk := by
  obtain ⟨hth, hbl⟩ := (feasible_arcs_iff x).mp hx
  have hnn : ∀ k, ∀ f ∈ S.block k, 0 ≤ x (.fl f) := fun k =>
    blockArcs_nonneg x k (S.block k) .ci .src 0 0 (hbl k) (by omega)
  have hfl : ∀ κ i, i ≤ S.rlen κ → 0 ≤ x (.fl (κ, i)) := fun κ i hi => by
    obtain ⟨k, hk⟩ := hS κ i hi
    exact hnn k _ hk
  have hblock := fun k => (blockArcs_iff x (fun f => (x (.fl f)).toNat) k (S.block k) .ci .src
    0 0 0 (fun f hf => (Int.toNat_of_nonneg (hnn k f hf)).symm) (by simp [hs])).mp (hbl k)
  refine ⟨fun f => (x (.fl f)).toNat, ⟨fun k => (hblock k).1, fun κ i hi => ?_⟩,
    fun k => (hblock k).2⟩
  have h₁ := hfl κ (i + 1) (by omega)
  have h₂ := hfl κ i (by omega)
  have := hth κ i hi
  omega

/-! ### The computed makespan -/

variable (S)

/-- The table of the Bellman–Ford iteration on the precedence graph, from the source, after as
many rounds as there are arcs. -/
def lpTable : PNode r → WithBot ℤ := dist S.arcs .src S.arcs.length

/-- **The makespan as a longest walk**, computed: if the table is closed, its value at the sink
(the largest weight of a walk from the source to the sink; `0` without plane), and `⊤`
otherwise. -/
def makespanLP : WithTop ℕ :=
  if Closed S.arcs S.lpTable then (((S.lpTable .snk).unbotD 0).toNat : WithTop ℕ) else ⊤

variable {S}

/-- The makespan is at most the latest arrival of every timetable. -/
theorem IsTimetable.makespan_le {dep : Fin r × ℕ → ℕ} (h : S.IsTimetable dep) :
    S.makespan ≤ S.arrival dep :=
  iInf_le (fun d : {dep // S.IsTimetable dep} => (S.arrival d.1 : WithTop ℕ)) ⟨dep, h⟩

/-- **The makespan is attained**: a finite makespan is the latest arrival of a timetable. -/
theorem exists_isTimetable_of_makespan_eq {M : ℕ} (h : S.makespan = M) :
    ∃ dep, S.IsTimetable dep ∧ S.arrival dep = M := by
  by_cases hne : Nonempty {dep // S.IsTimetable dep}
  · obtain ⟨d, hd⟩ := csInf_mem (Set.range_nonempty fun d : {dep // S.IsTimetable dep} =>
      (S.arrival d.1 : WithTop ℕ))
    exact ⟨d.1, d.2, WithTop.coe_injective (hd.trans h)⟩
  · rw [not_nonempty_iff] at hne
    rw [makespan, iInf_of_empty] at h
    exact absurd h WithTop.top_ne_coe

/-- A timetable, with its latest arrival at the sink, solves the precedence graph. -/
theorem IsTimetable.feasible_pot {dep : Fin r × ℕ → ℕ} (h : S.IsTimetable dep) :
    LongestPath.Feasible S.arcs (PNode.pot dep (S.arrival dep)) :=
  (feasible_pot_iff dep (S.arrival dep)).mpr
    ⟨h, fun k => by exact_mod_cast blockArr_le_arrival dep k⟩

/-- The table of a system with a timetable is closed. -/
theorem IsTimetable.closed_lpTable {dep : Fin r × ℕ → ℕ} (h : S.IsTimetable dep) :
    Closed S.arcs S.lpTable :=
  closed_dist_of_noPosCycle h.feasible_pot.noPosCycle _

theorem arcs_head_ne_src : ∀ e ∈ S.arcs, e.2.1 ≠ .src := fun e he => by
  rcases mem_arcs.mp he with he | ⟨k, he⟩
  · obtain ⟨κ, i, -, rfl⟩ := mem_threadArcs.mp he
    simp
  · exact (blockArcs_ends k _ _ _ _ _ e he).2

theorem lpTable_src : S.lpTable .src = 0 := dist_self_eq_zero arcs_head_ne_src _

/-- The closed table of a covered system is finite at the origin of every arc, and at the sink
if there is a plane. -/
theorem Covered.lpTable_ne_bot (hS : S.Covered) (h : Closed S.arcs S.lpTable) :
    (∀ e ∈ S.arcs, S.lpTable e.1 ≠ ⊥) ∧ (0 < p → S.lpTable .snk ≠ ⊥) := by
  have hsrc : S.lpTable .src ≠ ⊥ := by simp [lpTable_src]
  have hbl := fun k => blockArcs_ne_bot S.lpTable k (S.block k) .ci .src 0 0
    (fun e he => h e (mem_arcs.mpr (Or.inr ⟨k, he⟩))) hsrc
  have hfl : ∀ κ i, i ≤ S.rlen κ → S.lpTable (.fl (κ, i)) ≠ ⊥ := fun κ i hi => by
    obtain ⟨k, hk⟩ := hS κ i hi
    exact (hbl k).1 _ hk
  refine ⟨fun e he => ?_, fun hp => (hbl ⟨0, hp⟩).2⟩
  rcases mem_arcs.mp he with he | ⟨k, he⟩
  · obtain ⟨κ, i, hi, rfl⟩ := mem_threadArcs.mp he
    exact hfl κ (i + 1) (by omega)
  · rcases (blockArcs_ends k _ _ _ _ _ e he).1 with h₁ | ⟨f, hf, h₁⟩
    · rw [h₁]
      exact hsrc
    · rw [h₁]
      exact (hbl k).1 f hf

/-- **A covered system whose table is closed has a timetable** with every plane in `C_G` by the
value of the table at the sink. -/
theorem Covered.exists_isTimetable_of_closed (hS : S.Covered) (h : Closed S.arcs S.lpTable) :
    ∃ dep, S.IsTimetable dep ∧
      ∀ k, (S.blockArr dep k .ci 0 0 (S.block k) : ℤ) ≤ (S.lpTable .snk).unbotD 0 :=
  hS.exists_isTimetable_of_feasible (h.feasible (hS.lpTable_ne_bot h).1) (by simp [lpTable_src])

/-- **A covered system has a timetable iff no closed walk of its precedence graph has a positive
weight.** -/
theorem Covered.exists_isTimetable_iff_noPosCycle (hS : S.Covered) :
    (∃ dep, S.IsTimetable dep) ↔ NoPosCycle S.arcs :=
  ⟨fun ⟨_, h⟩ => h.feasible_pot.noPosCycle,
    fun h =>
      let ⟨dep, hdep, _⟩ := hS.exists_isTimetable_of_closed (closed_dist_of_noPosCycle h _)
      ⟨dep, hdep⟩⟩

/-- A covered system has a timetable iff its table is closed, which is decidable. -/
theorem Covered.exists_isTimetable_iff_closed (hS : S.Covered) :
    (∃ dep, S.IsTimetable dep) ↔ Closed S.arcs S.lpTable :=
  ⟨fun ⟨_, h⟩ => h.closed_lpTable,
    fun h => let ⟨dep, hdep, _⟩ := hS.exists_isTimetable_of_closed h; ⟨dep, hdep⟩⟩

/-- The value of the table at the sink is at most the latest arrival of every timetable. -/
theorem IsTimetable.lpTable_snk_le {dep : Fin r × ℕ → ℕ} (h : S.IsTimetable dep) :
    ((S.lpTable .snk).unbotD 0).toNat ≤ S.arrival dep := by
  have hx := h.feasible_pot
  rcases eq_bot_or_coe (S.lpTable .snk) with hz | ⟨z, hz⟩
  · simp [hz]
  · have := hx.dist_le hz
    simp only [PNode.pot] at this
    rw [hz, WithBot.unbotD_coe]
    omega

/-- **The makespan is a longest walk, computed.** The makespan of a covered system, the least
latest arrival over its timetables, is the value that the Bellman–Ford iteration gives: the
value of the closed table at the sink, and `⊤` if the table is not closed. -/
theorem Covered.makespan_eq_makespanLP (hS : S.Covered) : S.makespan = S.makespanLP := by
  unfold makespanLP
  split_ifs with hc
  · refine le_antisymm ?_ (le_iInf (f := fun d : {dep // S.IsTimetable dep} =>
      (S.arrival d.1 : WithTop ℕ)) fun d => WithTop.coe_le_coe.mpr d.2.lpTable_snk_le)
    obtain ⟨dep, hdep, harr⟩ := hS.exists_isTimetable_of_closed hc
    refine hdep.makespan_le.trans (WithTop.coe_le_coe.mpr ?_)
    unfold arrival
    refine Finset.sup_le (α := ℕ) fun k _ => ?_
    simpa using Int.toNat_le_toNat (harr k)
  · have : IsEmpty {dep // S.IsTimetable dep} := ⟨fun d => hc d.2.closed_lpTable⟩
    exact iInf_of_empty _

/-- **A finite makespan is the largest weight of a walk from the source to the sink** of the
precedence graph, for a covered system with at least one plane. -/
theorem Covered.isGreatest_weight_of_makespan_eq (hS : S.Covered) (hp : 0 < p) {M : ℕ}
    (h : S.makespan = M) :
    IsGreatest {w | ∃ l, IsWalk S.arcs .src l .snk ∧ weight l = w} (M : ℤ) := by
  obtain ⟨dep, hdep, harr⟩ := exists_isTimetable_of_makespan_eq h
  have hc := hdep.closed_lpTable
  have hA := (hS.exists_isTimetable_iff_noPosCycle).mp ⟨dep, hdep⟩
  obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp ((hS.lpTable_ne_bot hc).2 hp)
  rw [hS.makespan_eq_makespanLP] at h
  simp only [makespanLP, hc, ↓reduceIte, ← hz, WithBot.unbotD_coe] at h
  have hM : z.toNat = M := WithTop.coe_injective h
  obtain ⟨dep', -, harr'⟩ := hS.exists_isTimetable_of_closed hc
  have h0 := harr' ⟨0, hp⟩
  rw [← hz, WithBot.unbotD_coe] at h0
  have hzM : z = M := by omega
  exact (dist_eq_coe_iff_isGreatest hA).mp (hzM ▸ hz.symm)

/-! ### Two systems with the same timetables -/

/-- If every timetable of `S'` is a timetable of `S` with the same latest arrival, the makespan
of `S` is at most that of `S'`. -/
theorem makespan_le_of_forall {S S' : BlockSys n p r}
    (h : ∀ dep, S'.IsTimetable dep → S.IsTimetable dep ∧ S.arrival dep = S'.arrival dep) :
    S.makespan ≤ S'.makespan :=
  le_iInf (f := fun d : {dep // S'.IsTimetable dep} => (S'.arrival d.1 : WithTop ℕ)) fun d => by
    obtain ⟨h₁, h₂⟩ := h d.1 d.2
    exact h₂ ▸ h₁.makespan_le

end BlockSys

end ZenoFront
