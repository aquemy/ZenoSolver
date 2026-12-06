/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphFront
public import ZenoFront.Threads.GraphPrecedence
public import ZenoFront.Threads.Finite

/-!
# The thread configurations on a flight graph form a finite family, and their front is computed

For a flight graph `U`, `p` planes and `r` routes, the valid thread configurations on `U` are
finitely many, up to the ways that no plane flies. This file lists them, and computes the front
of the family with the makespan of `Threads/GraphPrecedence.lean`.

The return routes are the lists of distinct cities `y₁, …, y_{m-1}` such that `C_G → y₁`, …,
`y_{m-1} → C_I` are flights of `U` (the list is empty for the flight `C_G → C_I`): the simple
paths of `U` from `C_G` to `C_I`. The ways are the simple paths of `U` between the ends that the
blocks prescribe, listed by `simplePaths` (`Extensions/Graph.lean`), which is proved complete
here.

## Main definitions

* `ZenoFront.wayLists`: the ways of `U` from one location to another, by their landings.
* `ZenoFront.GThreadConfig.Agree`: two configurations with the same routes and blocks, and the
  same way for every place of every block.
* `ZenoFront.GThreadConfig.routeLists`: the return routes of `U`.
* `ZenoFront.GThreadConfig.enum`: the list of the configurations on `U` for `p` and `r`.
* `ZenoFront.gThreadPointList`: the points (cost, makespan) of the listed configurations that
  have a timetable.
* `ZenoFront.gThreadFront`: the minimal points of `gThreadPointList`.

## Main results

* `ZenoFront.mem_simplePaths`: `simplePaths U a b` lists the simple paths of `U` from `a` to
  `b`, all of them.
* `ZenoFront.GThreadConfig.valid_of_mem_enum`, `ZenoFront.GThreadConfig.Valid.exists_mem_enum`:
  every listed configuration is valid on `U`, and every valid configuration agrees with a listed
  one.
* `ZenoFront.gThreadPoints_eq_enum`, `ZenoFront.mem_gThreadPointList`: the points of the thread
  configurations on `U` are those of the listed ones.
* `ZenoFront.isParetoFront_gThreadPoints_gThreadFront`: `gThreadFront` is the Pareto front of
  the thread configurations on `U`, for every flight graph.
* `ZenoFront.isParetoFront_gAchievable_gThreadFront`: if the flights of duration `0` between
  different locations form no closed walk, `gThreadFront` is the Pareto front of the feasible
  plans of `U` with `p` planes and `p + r` passengers.
* `ZenoFront.isParetoFront_achievable_gThreadFront`: the same for a network, without triangle
  inequality.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ}

/-! ### The simple paths of a flight graph -/

theorem walkEnd_mem : ∀ {w : List (Loc n)} (a : Loc n), w ≠ [] → walkEnd a w ∈ w
  | [], _, h => absurd rfl h
  | [b], _, _ => List.mem_singleton_self b
  | b :: c :: w, _, _ => List.mem_cons_of_mem _ (walkEnd_mem b (List.cons_ne_nil c w))

/-- A way from a location to itself has no flight. -/
theorem FlightGraph.IsWay.eq_nil {U : FlightGraph n} {a : Loc n} {w : List (Loc n)}
    (h : U.IsWay a w a) : w = [] := by
  by_contra hw
  have := walkEnd_mem a hw
  rw [h.2.1] at this
  exact (List.nodup_cons.mp h.2.2).1 this

/-- The lists of `simplePathsFrom` are the simple paths from `x` to `b` that avoid `seen` and
have at most `f` vertices. -/
theorem mem_simplePathsFrom {U : FlightGraph n} {b : Loc n} :
    ∀ {f : ℕ} {seen : List (Loc n)} {x : Loc n} {l : List (Loc n)},
      l ∈ simplePathsFrom U b f seen x ↔
        ∃ w, l = x :: w ∧ U.IsWay x w b ∧ (∀ y ∈ w, y ∉ seen) ∧ w.length < f
  | 0, seen, x, l => by simp [simplePathsFrom]
  | f + 1, seen, x, l => by
    rw [simplePathsFrom]
    split_ifs with hxb
    · subst hxb
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], rfl, ⟨trivial, rfl, by simp⟩, by simp, by simp⟩
      · rintro ⟨w, rfl, hw, -, -⟩
        rw [hw.eq_nil]
    · simp only [List.mem_flatMap, mem_allLocs, true_and]
      constructor
      · rintro ⟨y, hy⟩
        split_ifs at hy with hc
        · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hy
          obtain ⟨w, rfl, hw, hseen, hlen⟩ := mem_simplePathsFrom.mp hl'
          have hyx : y ≠ x := fun h => hc.2 (h ▸ List.mem_cons_self)
          refine ⟨y :: w, rfl, ⟨⟨hc.1, hw.1⟩, hw.2.1, List.nodup_cons.mpr ⟨?_, hw.2.2⟩⟩, ?_,
            by simpa using hlen⟩
          · intro hx
            rcases List.mem_cons.mp hx with hx | hx
            · exact hyx hx.symm
            · exact hseen x hx List.mem_cons_self
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact fun h => hc.2 (List.mem_cons_of_mem _ h)
            · exact fun h => hseen z hz (List.mem_cons_of_mem _ h)
        · simp at hy
      · rintro ⟨w, rfl, ⟨hwalk, hend, hnd⟩, hseen, hlen⟩
        cases w with
        | nil => exact absurd hend hxb
        | cons y w =>
          obtain ⟨hxw, hnd'⟩ := List.nodup_cons.mp hnd
          have hy : (U.dur x y).isSome ∧ y ∉ x :: seen := ⟨hwalk.1, fun h => by
            rcases List.mem_cons.mp h with h | h
            · exact hxw (h ▸ List.mem_cons_self)
            · exact hseen y List.mem_cons_self h⟩
          refine ⟨y, ?_⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
          refine List.mem_map.mpr ⟨y :: w, mem_simplePathsFrom.mpr ⟨w, rfl, ⟨hwalk.2, hend, hnd'⟩,
            fun z hz h => ?_, by simpa using hlen⟩, rfl⟩
          rcases List.mem_cons.mp h with h | h
          · exact hxw (h ▸ List.mem_cons_of_mem _ hz)
          · exact hseen z (List.mem_cons_of_mem _ hz) h

/-- A way has at most `n + 1` flights. -/
theorem FlightGraph.IsWay.length_lt {U : FlightGraph n} {a b : Loc n} {w : List (Loc n)}
    (h : U.IsWay a w b) : w.length < n + 2 := by
  have := (List.subperm_of_subset h.2.2 fun x _ => mem_allLocs x).length_le
  simp only [List.length_cons, allLocs, List.length_append, List.length_map,
    List.length_finRange, List.length_nil] at this
  omega

/-- **`simplePaths` is sound and complete**: its lists are the simple paths of the graph from
`a` to `b`, by their vertices, all of them. -/
theorem mem_simplePaths {U : FlightGraph n} {a b : Loc n} {l : List (Loc n)} :
    l ∈ simplePaths U a b ↔ ∃ w, l = a :: w ∧ U.IsWay a w b := by
  rw [simplePaths, mem_simplePathsFrom]
  exact ⟨fun ⟨w, hl, hw, _, _⟩ => ⟨w, hl, hw⟩,
    fun ⟨w, hl, hw⟩ => ⟨w, hl, hw, by simp, hw.length_lt⟩⟩

/-- The ways of the graph from `a` to `b`, by their landings. -/
def wayLists (U : FlightGraph n) (a b : Loc n) : List (List (Loc n)) :=
  (simplePaths U a b).map List.tail

/-- **The listed ways are the ways.** -/
theorem mem_wayLists {U : FlightGraph n} {a b : Loc n} {w : List (Loc n)} :
    w ∈ wayLists U a b ↔ U.IsWay a w b := by
  simp only [wayLists, List.mem_map, mem_simplePaths]
  constructor
  · rintro ⟨l, ⟨w', rfl, hw'⟩, rfl⟩
    exact hw'
  · exact fun h => ⟨a :: w, ⟨w, rfl, h⟩, rfl⟩

/-! ### Lists that take one element in each list -/

theorem mem_prodLists {α : Type*} : ∀ {Ss : List (List α)} {W : List α},
    W ∈ prodLists Ss ↔ List.Forall₂ (fun a S => a ∈ S) W Ss
  | [], W => by simp [prodLists]
  | S :: Ss, W => by
    simp only [prodLists, List.mem_flatMap, List.mem_map, mem_prodLists (Ss := Ss)]
    constructor
    · rintro ⟨a, ha, W', hW', rfl⟩
      exact List.Forall₂.cons ha hW'
    · intro h
      obtain ⟨a, W', ha, hW', rfl⟩ := List.forall₂_cons_right_iff.mp h
      exact ⟨a, ha, W', hW', rfl⟩

/-- The `k`-th element of a list that takes one element in each list `g b`, `b` in `B`. -/
theorem getD_mem_of_mem_prodLists {α β : Type*} {B : List β} {g : β → List α} {W : List α}
    (h : W ∈ prodLists (B.map g)) {k : ℕ} (hk : k < B.length) (d : α) (e : β) :
    W.getD k d ∈ g (B.getD k e) := by
  have h₂ := List.forall₂_map_right_iff.mp (mem_prodLists.mp h)
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp h₂
  have h₁ : W.getD k d = W[k]'(hlen ▸ hk) := List.getD_eq_getElem _ _ _
  have h₃ : B.getD k e = B[k] := List.getD_eq_getElem _ _ _
  rw [h₁, h₃]
  exact hget k (hlen ▸ hk) hk

namespace GThreadConfig

/-! ### Configurations that agree -/

/-- Two configurations on a flight graph *agree* if they have the same routes and blocks, and
the same way for every place of every block (the `j`-th way of a plane exists for `j` at most
the length of its block). -/
structure Agree (K K' : GThreadConfig n p r) : Prop where
  /-- The routes are the same. -/
  route : K'.route = K.route
  /-- The blocks are the same. -/
  block : K'.block = K.block
  /-- The ways are the same. -/
  way : ∀ k j, j ≤ (K.block k).length → K'.way k j = K.way k j

namespace Agree

variable {K K' : GThreadConfig n p r} (h : K.Agree K')
include h

theorem skel_eq : K'.skel = K.skel := by
  simp only [skel, h.route]

theorem dest_eq (f : Fin r × ℕ) : K'.dest f = K.dest f := by
  change K'.skel.dest f = K.skel.dest f
  rw [h.skel_eq]

theorem orig_eq (f : Fin r × ℕ) : K'.orig f = K.orig f := by
  change K'.skel.orig f = K.skel.orig f
  rw [h.skel_eq]

theorem flights_eq : K'.flights = K.flights := by
  change K'.skel.flights = K.skel.flights
  rw [h.skel_eq]

theorem len_eq (U : FlightGraph n) (f : Fin r × ℕ) : K'.len U f = K.len U f := by
  simp only [len, h.orig_eq, h.dest_eq]

theorem waysOK_iff (U : FlightGraph n) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (j : ℕ), j + fs.length ≤ (K.block k).length →
      (K'.WaysOK U k a j fs ↔ K.WaysOK U k a j fs)
  | [], _, j, hj => by
    simp only [WaysOK, h.way k j (by simpa using hj)]
  | f :: fs, a, j, hj => by
    simp only [List.length_cons] at hj
    simp only [WaysOK, h.way k j (by omega), h.orig_eq, h.dest_eq,
      waysOK_iff U k fs _ (j + 1) (by omega)]

theorem valid_iff (U : FlightGraph n) : K'.Valid U ↔ K.Valid U := by
  have hw : ∀ k, K'.WaysOK U k .ci 0 (K'.block k) ↔ K.WaysOK U k .ci 0 (K.block k) := fun k => by
    rw [h.block]
    exact h.waysOK_iff U k _ _ 0 (by omega)
  constructor
  · intro hK
    refine ⟨fun κ => h.route ▸ hK.route_nodup κ, fun f hf => ?_, h.block ▸ h.flights_eq ▸ hK.blocks,
      fun k => (hw k).mp (hK.ways k)⟩
    have := hK.flight f (h.flights_eq ▸ hf)
    rwa [h.orig_eq, h.dest_eq] at this
  · intro hK
    refine ⟨fun κ => h.route.symm ▸ hK.route_nodup κ, fun f hf => ?_,
      h.block.symm ▸ h.flights_eq.symm ▸ hK.blocks, fun k => (hw k).mpr (hK.ways k)⟩
    have := hK.flight f (h.flights_eq ▸ hf)
    rwa [← h.orig_eq, ← h.dest_eq] at this

theorem blockOK_iff (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), j + fs.length ≤ (K.block k).length →
      (K'.BlockOK U dep k a τ j fs ↔ K.BlockOK U dep k a τ j fs)
  | [], _, _, _, _ => Iff.rfl
  | f :: fs, a, τ, j, hj => by
    simp only [List.length_cons] at hj
    simp only [BlockOK, h.way k j (by omega), h.dest_eq, h.len_eq,
      blockOK_iff U dep k fs _ _ (j + 1) (by omega)]

theorem blockArr_eq (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), j + fs.length ≤ (K.block k).length →
      K'.blockArr U dep k a τ j fs = K.blockArr U dep k a τ j fs
  | [], _, _, j, hj => by
    simp only [blockArr, h.way k j (by simpa using hj)]
  | f :: fs, a, τ, j, hj => by
    simp only [List.length_cons] at hj
    simp only [blockArr, h.dest_eq, h.len_eq, blockArr_eq U dep k fs _ _ (j + 1) (by omega)]

theorem blockLandings_eq (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (j : ℕ), j + fs.length ≤ (K.block k).length →
      K'.blockLandings k j fs = K.blockLandings k j fs
  | [], j, hj => by
    simp only [blockLandings, h.way k j (by simpa using hj)]
  | f :: fs, j, hj => by
    simp only [List.length_cons] at hj
    simp only [blockLandings, h.way k j (by omega), h.dest_eq,
      blockLandings_eq k fs (j + 1) (by omega)]

theorem isTimetable_iff (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) :
    K'.IsTimetable U dep ↔ K.IsTimetable U dep := by
  have hb : ∀ k, K'.BlockOK U dep k .ci 0 0 (K'.block k) ↔ K.BlockOK U dep k .ci 0 0 (K.block k) :=
    fun k => by
      rw [h.block]
      exact h.blockOK_iff U dep k _ _ _ 0 (by omega)
  constructor
  · intro ht
    exact ⟨fun k => (hb k).mp (ht.block k), fun κ i hi => by
      have := ht.thread κ i (by rwa [h.route])
      rwa [h.len_eq] at this⟩
  · intro ht
    exact ⟨fun k => (hb k).mpr (ht.block k), fun κ i hi => by
      have := ht.thread κ i (by rwa [← h.route])
      rwa [h.len_eq]⟩

theorem arrival_eq (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) :
    K'.arrival U dep = K.arrival U dep := by
  unfold arrival
  congr 1
  funext k
  rw [h.block]
  exact h.blockArr_eq U dep k _ _ _ 0 (by omega)

theorem landings_eq : K'.landings = K.landings := by
  unfold landings
  congr 1
  funext k
  rw [h.block]
  exact h.blockLandings_eq k _ 0 (by omega)

theorem cost_eq (c : Fin n → ℕ) : K'.cost c = K.cost c := by
  simp only [cost, h.landings_eq]

theorem makespan_eq (U : FlightGraph n) : K'.makespan U = K.makespan U := by
  refine le_antisymm ?_ ?_
  · refine le_iInf (f := fun d : {dep // K.IsTimetable U dep} =>
      (K.arrival U d.1 : WithTop ℕ)) fun d => ?_
    have := ((h.isTimetable_iff U d.1).mpr d.2).makespan_le
    rwa [h.arrival_eq] at this
  · refine le_iInf (f := fun d : {dep // K'.IsTimetable U dep} =>
      (K'.arrival U d.1 : WithTop ℕ)) fun d => ?_
    have := ((h.isTimetable_iff U d.1).mp d.2).makespan_le
    rwa [← h.arrival_eq] at this

end Agree

/-! ### The list of the configurations -/

/-- The routes given by a list, as a thread configuration without plane: the flights, their
origins and their destinations are read on it. -/
def skelOf (R : List (List (Fin n))) : ThreadConfig n 0 r :=
  ⟨fun κ => R.getD κ [], fun k => k.elim0, fun k => k.elim0⟩

/-- The configuration given by lists: the routes, the blocks, and for every plane its ways; a
list that is too short gives the route, the block or the way without flight. -/
def ofLists (R : List (List (Fin n))) (B : List (List (Fin r × ℕ)))
    (W : List (List (List (Loc n)))) : GThreadConfig n p r where
  route κ := R.getD κ []
  block k := B.getD k []
  way k j := (W.getD k []).getD j []

/-- Every flight of the return route through the cities `l` is a flight of the graph. -/
def RouteOK (U : FlightGraph n) (l : List (Fin n)) : Prop :=
  ∀ i < l.length + 1, (U.dur ((skelOf (r := 1) [l]).orig (0, i))
    ((skelOf (r := 1) [l]).dest (0, i))).isSome

instance (U : FlightGraph n) (l : List (Fin n)) : Decidable (RouteOK U l) :=
  inferInstanceAs (Decidable (∀ i < l.length + 1, _))

/-- **The return routes of a flight graph**: the lists of distinct cities `y₁, …, y_{m-1}` such
that `C_G → y₁`, …, `y_{m-1} → C_I` are flights of the graph, that is, its simple paths from
`C_G` to `C_I`. -/
def routeLists (U : FlightGraph n) : List (List (Fin n)) :=
  (nodupLists (List.finRange n) n).filter fun l => RouteOK U l

theorem mem_routeLists {U : FlightGraph n} {l : List (Fin n)} :
    l ∈ routeLists U ↔ l.Nodup ∧ RouteOK U l := by
  simp only [routeLists, List.mem_filter, mem_nodupLists, List.mem_finRange, implies_true,
    and_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, by simpa using h.1.length_le_card⟩, h.2⟩

/-- The origin and the destination of a flight are read on its route alone. -/
theorem orig_dest_eq_skelOf (K : GThreadConfig n p r) (κ : Fin r) (i : ℕ) :
    K.orig (κ, i) = (skelOf (r := 1) [K.route κ]).orig (0, i) ∧
      K.dest (κ, i) = (skelOf (r := 1) [K.route κ]).dest (0, i) := by
  cases i <;> exact ⟨rfl, rfl⟩

/-- The flights of the routes of a configuration are flights of the graph iff every route is a
route of the graph. -/
theorem flight_iff_routeOK (K : GThreadConfig n p r) (U : FlightGraph n) :
    (∀ f ∈ K.flights, (U.dur (K.orig f) (K.dest f)).isSome) ↔ ∀ κ, RouteOK U (K.route κ) := by
  constructor
  · intro h κ i hi
    have := h (κ, i) ((K.skel.mem_flights (f := (κ, i))).mpr (Nat.le_of_lt_succ hi))
    rwa [(K.orig_dest_eq_skelOf κ i).1, (K.orig_dest_eq_skelOf κ i).2] at this
  · rintro h ⟨κ, i⟩ hf
    have hi : i ≤ (K.route κ).length := (K.skel.mem_flights (f := (κ, i))).mp hf
    rw [(K.orig_dest_eq_skelOf κ i).1, (K.orig_dest_eq_skelOf κ i).2]
    exact h κ i (by omega)

/-- The lists of the ways of a plane in `a` before the flights `fs`: a way to the origin of
every flight, and a way to `C_G` after the last one. -/
def wayChoices (U : FlightGraph n) (S : ThreadConfig n 0 r) :
    Loc n → List (Fin r × ℕ) → List (List (List (Loc n)))
  | a, [] => (wayLists U a .cg).map fun w => [w]
  | a, f :: fs => (wayLists U a (S.orig f)).flatMap fun w =>
      (wayChoices U S (S.dest f) fs).map (w :: ·)

/-- A listed choice of ways is made of ways of the graph between the right locations. -/
theorem waysOK_of_mem_wayChoices {U : FlightGraph n} (K : GThreadConfig n p r) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (j : ℕ) (V : List (List (Loc n))),
      V ∈ wayChoices U K.skel a fs → (∀ i ≤ fs.length, K.way k (j + i) = V.getD i []) →
      K.WaysOK U k a j fs
  | [], a, j, V, hV, hway => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hV
    have := hway 0 le_rfl
    simp only [Nat.add_zero, List.getD_cons_zero] at this
    simpa only [WaysOK, this] using mem_wayLists.mp hw
  | f :: fs, a, j, V, hV, hway => by
    simp only [wayChoices, List.mem_flatMap, List.mem_map] at hV
    obtain ⟨w, hw, V', hV', rfl⟩ := hV
    have h0 := hway 0 (Nat.zero_le _)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    refine ⟨h0 ▸ mem_wayLists.mp hw,
      waysOK_of_mem_wayChoices K k fs _ (j + 1) V' hV' fun i hi => ?_⟩
    have := hway (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The ways of a plane of a valid configuration are a listed choice. -/
theorem mem_wayChoices_of_waysOK {U : FlightGraph n} (K : GThreadConfig n p r) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (j : ℕ), K.WaysOK U k a j fs →
      (List.range (fs.length + 1)).map (fun i => K.way k (j + i)) ∈ wayChoices U K.skel a fs
  | [], a, j, h => by
    simp only [wayChoices, List.mem_map]
    exact ⟨K.way k j, mem_wayLists.mpr h, by simp⟩
  | f :: fs, a, j, h => by
    simp only [wayChoices, List.mem_flatMap, List.mem_map]
    refine ⟨K.way k j, mem_wayLists.mpr h.1, _, mem_wayChoices_of_waysOK K k fs _ (j + 1) h.2, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map (n := fs.length + 1), List.map_cons, List.map_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- **The list of the thread configurations on a flight graph** for `p` planes and `r` routes:
every list of `r` return routes of the graph, every order of their flights, every way to cut it
into `p` blocks, and every choice of a simple path of the graph for every way. -/
def enum (U : FlightGraph n) (p r : ℕ) : List (GThreadConfig n p r) :=
  (listsOfLength (routeLists U) r).flatMap fun R =>
    (skelOf (r := r) R).flights.permutations'.flatMap fun π =>
      (splits p π).flatMap fun B =>
        (prodLists (B.map fun b => wayChoices U (skelOf R) .ci b)).map fun W => ofLists R B W

/-- **Every listed configuration is valid on the graph.** -/
theorem valid_of_mem_enum {U : FlightGraph n} {K : GThreadConfig n p r} (h : K ∈ enum U p r) :
    K.Valid U := by
  simp only [enum, List.mem_flatMap, List.mem_map, mem_listsOfLength,
    List.mem_permutations', mem_splits] at h
  obtain ⟨R, ⟨hRlen, hR⟩, π, hπ, B, ⟨hBlen, hB⟩, W, hW, rfl⟩ := h
  have hroute : ∀ κ : Fin r, R.getD κ [] ∈ routeLists U := fun κ =>
    hR _ (getD_mem (by omega) _)
  refine ⟨fun κ => (mem_routeLists.mp (hroute κ)).1,
    (flight_iff_routeOK _ U).mpr fun κ => (mem_routeLists.mp (hroute κ)).2, ?_, fun k => ?_⟩
  · have : ((List.finRange p).flatMap (ofLists (p := p) R B W).block) = π := by
      rw [← hB]
      exact flatMap_getD hBlen
    rw [this]
    exact hπ
  · exact waysOK_of_mem_wayChoices (ofLists R B W) k _ .ci 0 (W.getD k [])
      (getD_mem_of_mem_prodLists hW (by omega) [] []) fun i _ => by simp [ofLists]

/-- **Every valid configuration on the graph agrees with a listed one.** -/
theorem Valid.exists_mem_enum {U : FlightGraph n} {K : GThreadConfig n p r} (hK : K.Valid U) :
    ∃ K' ∈ enum U p r, K.Agree K' := by
  set R := List.ofFn K.route with hRdef
  set B := List.ofFn K.block with hBdef
  set W := List.ofFn fun k => (List.range ((K.block k).length + 1)).map (K.way k) with hWdef
  have hroute : (ofLists (p := p) R B W).route = K.route := funext fun κ => ofFn_getD_fin _ κ _
  have hskel : skelOf (r := r) R = K.skel := by
    simp only [skelOf, skel]
    congr 1
  have hblock : (ofLists (p := p) R B W).block = K.block := funext fun k => ofFn_getD_fin _ k _
  refine ⟨ofLists R B W, ?_, hroute, hblock, fun k j hj => ?_⟩
  · simp only [enum, List.mem_flatMap, List.mem_map, mem_listsOfLength,
      List.mem_permutations', mem_splits]
    refine ⟨R, ⟨by simp [hRdef], fun l hl => ?_⟩, (List.finRange p).flatMap K.block, ?_, B,
      ⟨by simp [hBdef], ?_⟩, W, ?_, rfl⟩
    · obtain ⟨κ, rfl⟩ := List.mem_ofFn.mp hl
      exact mem_routeLists.mpr ⟨hK.route_nodup κ, (flight_iff_routeOK K U).mp hK.flight κ⟩
    · rw [hskel]
      exact hK.blocks
    · rw [hBdef, List.ofFn_eq_map, List.flatMap_def]
    · rw [hBdef, List.map_ofFn, hWdef, hskel]
      refine ofFn_mem_prodLists _ _ fun k => ?_
      have := mem_wayChoices_of_waysOK K k _ .ci 0 (hK.ways k)
      simpa using this
  · change ((List.ofFn fun k => (List.range ((K.block k).length + 1)).map (K.way k)).getD k
      []).getD j [] = K.way k j
    rw [ofFn_getD_fin, List.getD_eq_getElem _ _
      (by simp only [List.length_map, List.length_range]; omega)]
    simp

end GThreadConfig

/-! ### The points and the front of the family -/

/-- **The points of the thread configurations on a flight graph are those of the listed
ones.** -/
theorem gThreadPoints_eq_enum (U : FlightGraph n) (c : Fin n → ℕ) :
    gThreadPoints U c p r = {x | ∃ K ∈ GThreadConfig.enum U p r, ∃ dep, K.IsTimetable U dep ∧
      (K.cost c, K.arrival U dep) = x} := by
  ext x
  constructor
  · rintro ⟨K, hK, dep, hdep, rfl⟩
    obtain ⟨K', hK', h⟩ := hK.exists_mem_enum
    exact ⟨K', hK', dep, (h.isTimetable_iff U dep).mpr hdep, by rw [h.cost_eq, h.arrival_eq]⟩
  · rintro ⟨K, hK, dep, hdep, rfl⟩
    exact ⟨K, GThreadConfig.valid_of_mem_enum hK, dep, hdep, rfl⟩

/-- The points (cost, makespan) of the listed configurations that have a timetable, the makespan
being computed as a longest walk. -/
def gThreadPointList (U : FlightGraph n) (c : Fin n → ℕ) (p r : ℕ) : List (ℕ × ℕ) :=
  (GThreadConfig.enum U p r).filterMap fun K =>
    if h : K.makespanLP U = ⊤ then none else some (K.cost c, (K.makespanLP U).untop h)

/-- **The computed list is the set of the points (cost, makespan)** of the valid thread
configurations on the graph with a timetable. -/
theorem mem_gThreadPointList {U : FlightGraph n} {c : Fin n → ℕ} {x : ℕ × ℕ} :
    x ∈ gThreadPointList U c p r ↔ x ∈ gThreadMakespanPoints U c p r := by
  simp only [gThreadPointList, List.mem_filterMap]
  constructor
  · rintro ⟨K, hK, hx⟩
    have hv := GThreadConfig.valid_of_mem_enum hK
    split_ifs at hx with hM
    obtain rfl := Option.some.inj hx
    exact ⟨K, hv, hv.makespan_eq_makespanLP.trans (WithTop.coe_untop _ hM).symm, rfl⟩
  · rintro ⟨K, hK, hM, hC⟩
    obtain ⟨K', hK', h⟩ := hK.exists_mem_enum
    refine ⟨K', hK', ?_⟩
    have hM' : K'.makespanLP U = (x.2 : WithTop ℕ) := by
      rw [← (GThreadConfig.valid_of_mem_enum hK').makespan_eq_makespanLP, h.makespan_eq, hM]
    have hne : K'.makespanLP U ≠ ⊤ := by
      rw [hM']
      exact WithTop.coe_ne_top
    have hun : (K'.makespanLP U).untop hne = x.2 := (WithTop.untop_eq_iff hne).mpr hM'
    simp only [hne, ↓reduceDIte, h.cost_eq, hC, hun]

/-- **The front of the thread configurations on a flight graph, computed**: the minimal points
(cost, makespan) of the listed configurations. -/
def gThreadFront (U : FlightGraph n) (c : Fin n → ℕ) (p r : ℕ) : List (ℕ × ℕ) :=
  minimalList (gThreadPointList U c p r)

/-- The computed front is the Pareto front of the points (cost, makespan) of the thread
configurations on the graph. -/
theorem isParetoFront_gThreadMakespanPoints_gThreadFront (U : FlightGraph n) (c : Fin n → ℕ) :
    IsParetoFront (gThreadMakespanPoints U c p r) (gThreadFront U c p r) := by
  have : gThreadMakespanPoints U c p r = {x | x ∈ gThreadPointList U c p r} :=
    Set.ext fun x => mem_gThreadPointList.symm
  rw [this]
  exact isParetoFront_minimalList _

/-- **The computed front is the Pareto front of the thread configurations on the graph**, for
every flight graph: the family is finite and its front is the list `gThreadFront`. -/
theorem isParetoFront_gThreadPoints_gThreadFront (U : FlightGraph n) (c : Fin n → ℕ) :
    IsParetoFront (gThreadPoints U c p r) (gThreadFront U c p r) :=
  (isParetoFront_iff_of_subset_of_dominated (gThreadMakespanPoints_subset U c)
    (gThreadPoints_dominated U c) _).mp (isParetoFront_gThreadMakespanPoints_gThreadFront U c)

/-- **The front of a flight graph for `t = p + r`, computed.** If the flights of duration `0`
between different locations form no closed walk, the Pareto front of the feasible plans of the
flight graph with `p` planes and `p + r` passengers is the list `gThreadFront`. The graph may be
directed, lack any flight and have flights between the hubs. -/
theorem isParetoFront_gAchievable_gThreadFront {U : FlightGraph n} (hZ : U.ZeroAcyclic)
    (c : Fin n → ℕ) : IsParetoFront (gAchievable U c (p + r) p) (gThreadFront U c p r) :=
  (isParetoFront_gAchievable_iff_gThreadPoints hZ c _).mpr
    (isParetoFront_gThreadPoints_gThreadFront U c)

/-- **The front of a flight graph for `t = p + r`, computed, under (P).** -/
theorem isParetoFront_gAchievable_gThreadFront_of_positive {U : FlightGraph n}
    (hpos : U.Positive) (c : Fin n → ℕ) :
    IsParetoFront (gAchievable U c (p + r) p) (gThreadFront U c p r) :=
  isParetoFront_gAchievable_gThreadFront hpos.zeroAcyclic c

/-- **The front of a network for `t = p + r`, computed, without triangle inequality.** If the
flights of duration `0` between different locations form no closed walk, the Pareto front of
the feasible plans of a network with `p` planes and `p + r` passengers is the list
`gThreadFront` of its flight graph. Neither (AΔ) nor the hub triangles (T) are assumed; the ways
are the simple paths of the complete network. -/
theorem isParetoFront_achievable_gThreadFront {N : Network n} (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) :
    IsParetoFront (achievable N c (p + r) p) (gThreadFront N.toGraph c p r) :=
  (isParetoFront_achievable_iff_gThreadPoints hZ c _).mpr
    (isParetoFront_gThreadPoints_gThreadFront N.toGraph c)

end ZenoFront
