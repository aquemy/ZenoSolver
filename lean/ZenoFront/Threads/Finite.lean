/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Front
public import ZenoFront.Threads.Precedence
public import Mathlib.Order.Preorder.Finite

/-!
# The thread configurations form a finite family, and their front is computed

For given `n`, `p` and `r` the valid thread configurations are finitely many, up to the cities
of the connections that no way uses. This file lists them, and computes the front of the family
with the makespan of `Threads/Precedence.lean`.

## Main definitions

* `ZenoFront.ThreadConfig.Agree`: two configurations with the same routes and blocks, and the
  same city for every way of every plane.
* `ZenoFront.ThreadConfig.enum`: the list of the configurations for `n`, `p` and `r`.
* `ZenoFront.threadPointList`: the points (cost, makespan) of the listed configurations that
  have a timetable.
* `ZenoFront.minimalList`: the minimal points of a list of points.
* `ZenoFront.threadFront`: the minimal points of `threadPointList`.

## Main results

* `ZenoFront.ThreadConfig.valid_of_mem_enum`, `ZenoFront.ThreadConfig.Valid.exists_mem_enum`:
  every listed configuration is valid, and every valid configuration agrees with a listed one.
* `ZenoFront.threadPoints_eq_enum`, `ZenoFront.mem_threadPointList`: the points of the thread
  configurations are those of the listed ones.
* `ZenoFront.isParetoFront_threadPoints_threadFront`: `threadFront` is the Pareto front of the
  thread configurations, for every network.
* `ZenoFront.isParetoFront_achievable_threadFront`: under the hypotheses of Theorem 5.24(b) (thread
  paper: 3.2(b)), `threadFront` is the Pareto front of the feasible plans with `p` planes and
  `p + r` passengers.
-/

@[expose] public section

namespace ZenoFront

/-! ### Lists of lists -/

section Lists

variable {α : Type*}

/-- The lists of length `m` of elements of `S`. -/
def listsOfLength (S : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => S.flatMap fun a => (listsOfLength S m).map (a :: ·)

theorem mem_listsOfLength {S : List α} : ∀ {m : ℕ} {l : List α},
    l ∈ listsOfLength S m ↔ l.length = m ∧ ∀ a ∈ l, a ∈ S
  | 0, l => by
    simp only [listsOfLength, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact fun h => h.1
  | m + 1, l => by
    simp only [listsOfLength, List.mem_flatMap, List.mem_map, mem_listsOfLength (m := m)]
    constructor
    · rintro ⟨a, ha, l', ⟨hlen, hl'⟩, rfl⟩
      exact ⟨by simp [hlen], by simpa using ⟨ha, hl'⟩⟩
    · rintro ⟨hlen, hl⟩
      rcases l with _ | ⟨a, l'⟩
      · simp at hlen
      · exact ⟨a, hl a List.mem_cons_self, l', ⟨by simpa using hlen,
          fun b hb => hl b (List.mem_cons_of_mem _ hb)⟩, rfl⟩

/-- The lists without repetition of at most `m` elements of `S`. -/
def nodupLists [DecidableEq α] (S : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => [] :: S.flatMap fun a => ((nodupLists S m).filter fun l => a ∉ l).map (a :: ·)

theorem mem_nodupLists [DecidableEq α] {S : List α} : ∀ {m : ℕ} {l : List α},
    l ∈ nodupLists S m ↔ l.Nodup ∧ l.length ≤ m ∧ ∀ a ∈ l, a ∈ S
  | 0, l => by
    simp only [nodupLists, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact fun h => h.2.1
  | m + 1, l => by
    simp only [nodupLists, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_filter,
      mem_nodupLists (m := m), decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨a, ha, l', ⟨⟨hnd, hlen, hl'⟩, hal'⟩, rfl⟩)
      · simp
      · exact ⟨List.nodup_cons.mpr ⟨hal', hnd⟩, by simp [hlen], by simpa using ⟨ha, hl'⟩⟩
    · rintro ⟨hnd, hlen, hl⟩
      rcases l with _ | ⟨a, l'⟩
      · exact Or.inl rfl
      · obtain ⟨hal', hnd'⟩ := List.nodup_cons.mp hnd
        exact Or.inr ⟨a, hl a List.mem_cons_self, l', ⟨⟨hnd', by simpa using hlen,
          fun b hb => hl b (List.mem_cons_of_mem _ hb)⟩, hal'⟩, rfl⟩

/-- The ways to cut a list into `p` consecutive pieces. -/
def splits : ℕ → List α → List (List (List α))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | p + 1, l => (List.range (l.length + 1)).flatMap fun i =>
      (splits p (l.drop i)).map (l.take i :: ·)

theorem mem_splits : ∀ {p : ℕ} {l : List α} {B : List (List α)},
    B ∈ splits p l ↔ B.length = p ∧ B.flatten = l
  | 0, [], B => by
    simp only [splits, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact fun h => h.1
  | 0, a :: l, B => by
    simp only [splits, List.not_mem_nil, List.length_eq_zero_iff, false_iff, not_and]
    rintro rfl
    simp
  | p + 1, l, B => by
    simp only [splits, List.mem_flatMap, List.mem_range, List.mem_map, mem_splits (p := p)]
    constructor
    · rintro ⟨i, -, B', ⟨hlen, hfl⟩, rfl⟩
      exact ⟨by simp [hlen], by simp [hfl]⟩
    · rintro ⟨hlen, rfl⟩
      rcases B with _ | ⟨b, B'⟩
      · simp at hlen
      · exact ⟨b.length, by simp, B', ⟨by simpa using hlen, by simp⟩, by simp⟩

/-- The lists that take one element in each list of a list of lists. -/
def prodLists : List (List α) → List (List α)
  | [] => [[]]
  | S :: Ss => S.flatMap fun a => (prodLists Ss).map (a :: ·)

theorem ofFn_mem_prodLists : ∀ {m : ℕ} (g : Fin m → α) (S : Fin m → List α),
    (∀ k, g k ∈ S k) → List.ofFn g ∈ prodLists (List.ofFn S)
  | 0, _, _, _ => by simp [prodLists]
  | m + 1, g, S, h => by
    rw [List.ofFn_succ (f := g), List.ofFn_succ (f := S)]
    simp only [prodLists, List.mem_flatMap, List.mem_map]
    exact ⟨g 0, h 0, _, ofFn_mem_prodLists _ _ fun k => h k.succ, rfl⟩

theorem ofFn_getD_fin {m : ℕ} (f : Fin m → α) (k : Fin m) (d : α) : (List.ofFn f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The pieces of a list of `p` lists, taken in order, are its concatenation. -/
theorem flatMap_getD {p : ℕ} {B : List (List α)} (h : B.length = p) :
    ((List.finRange p).flatMap fun k : Fin p => B.getD k.val []) = B.flatten := by
  subst h
  rw [List.flatMap_def, ← List.ofFn_eq_map]
  congr 1
  conv_rhs => rw [← List.ofFn_getElem (xs := B)]
  congr 1
  funext k
  exact List.getD_eq_getElem _ _ k.isLt

theorem getD_mem {l : List α} {k : ℕ} (h : k < l.length) (d : α) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

end Lists

/-! ### The minimal points of a list -/

/-- A point is added to a list of pairwise incomparable points: nothing changes if a point of
the list is below it, and otherwise it replaces the points above it. -/
def insertMinimal (x : ℕ × ℕ) (F : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if F.any fun y => decide (y ≤ x) then F else x :: F.filter fun y => !decide (x ≤ y)

/-- The minimal points of a list of points, without repetition. -/
def minimalList (S : List (ℕ × ℕ)) : List (ℕ × ℕ) := S.foldr insertMinimal []

/-- **The minimal points of a list are its Pareto front.** -/
theorem isParetoFront_minimalList : ∀ S : List (ℕ × ℕ),
    IsParetoFront {x | x ∈ S} (minimalList S)
  | [] => ⟨by simp [minimalList], by simp, by simp [minimalList]⟩
  | x :: S => by
    have ih := isParetoFront_minimalList S
    have hfold : minimalList (x :: S) = insertMinimal x (minimalList S) := rfl
    rw [hfold, insertMinimal]
    split_ifs with hdom
    · obtain ⟨z, hz, hzx⟩ := List.any_eq_true.mp hdom
      refine ⟨fun y hy => List.mem_cons_of_mem _ (ih.achieved y hy), fun y hy => ?_, ih.antichain⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨z, hz, of_decide_eq_true hzx⟩
      · exact ih.dominates y hy
    · have hnd : ∀ z ∈ minimalList S, ¬z ≤ x := fun z hz hzx =>
        hdom (List.any_eq_true.mpr ⟨z, hz, decide_eq_true hzx⟩)
      refine ⟨fun y hy => ?_, fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.achieved y (List.mem_filter.mp hy).1)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨y, List.mem_cons_self, le_rfl⟩
        · obtain ⟨z, hz, hzy⟩ := ih.dominates y hy
          by_cases hxz : x ≤ z
          · exact ⟨x, List.mem_cons_self, hxz.trans hzy⟩
          · exact ⟨z, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hz, by simpa using hxz⟩), hzy⟩
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih.antichain.filter _⟩
        obtain ⟨hz, hxz⟩ := List.mem_filter.mp hz
        exact ⟨by simpa using hxz, hnd z hz⟩

namespace ThreadConfig

variable {n p r : ℕ}

/-! ### Configurations that agree -/

/-- Two configurations *agree* if they have the same routes and blocks, and the same city for
every way of every plane (the `j`-th way of a plane exists for `j` at most the length of its
block). -/
structure Agree (K K' : ThreadConfig n p r) : Prop where
  /-- The routes are the same. -/
  route : K'.route = K.route
  /-- The blocks are the same. -/
  block : K'.block = K.block
  /-- The cities of the ways are the same. -/
  via : ∀ k j, j ≤ (K.block k).length → K'.via k j = K.via k j

namespace Agree

variable {K K' : ThreadConfig n p r} (h : K.Agree K')
include h

theorem dest_eq (f : Fin r × ℕ) : K'.dest f = K.dest f := by
  simp only [dest, h.route]

theorem orig_eq (f : Fin r × ℕ) : K'.orig f = K.orig f := by
  obtain ⟨k, i⟩ := f
  cases i with
  | zero => rfl
  | succ i => exact h.dest_eq (k, i)

theorem len_eq (N : Network n) (f : Fin r × ℕ) : K'.len N f = K.len N f := by
  simp only [len, h.orig_eq, h.dest_eq]

theorem flights_eq : K'.flights = K.flights := by
  simp only [flights, h.route]

theorem valid_iff : K'.Valid ↔ K.Valid :=
  ⟨fun hK => ⟨fun k => h.route ▸ hK.route_ne_nil k, fun k => h.route ▸ hK.route_nodup k,
      h.block ▸ h.flights_eq ▸ hK.blocks⟩,
    fun hK => ⟨fun k => h.route.symm ▸ hK.route_ne_nil k, fun k => h.route.symm ▸ hK.route_nodup k,
      h.block.symm ▸ h.flights_eq.symm ▸ hK.blocks⟩⟩

theorem blockOK_iff (N : Network n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), j + fs.length ≤ (K.block k).length →
      (K'.BlockOK N dep k a τ j fs ↔ K.BlockOK N dep k a τ j fs)
  | [], _, _, _, _ => Iff.rfl
  | f :: fs, a, τ, j, hj => by
    simp only [List.length_cons] at hj
    simp only [BlockOK, h.via k j (by omega), h.orig_eq, h.dest_eq, h.len_eq,
      blockOK_iff N dep k fs _ _ (j + 1) (by omega)]

theorem blockArr_eq (N : Network n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), j + fs.length ≤ (K.block k).length →
      K'.blockArr N dep k a τ j fs = K.blockArr N dep k a τ j fs
  | [], _, _, j, hj => by
    simp only [blockArr, h.via k j (by omega)]
  | f :: fs, a, τ, j, hj => by
    simp only [List.length_cons] at hj
    simp only [blockArr, h.dest_eq, h.len_eq, blockArr_eq N dep k fs _ _ (j + 1) (by omega)]

theorem blockLandings_eq (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (j : ℕ), j + fs.length ≤ (K.block k).length →
      K'.blockLandings k a j fs = K.blockLandings k a j fs
  | [], _, j, hj => by
    simp only [blockLandings, h.via k j (by omega)]
  | f :: fs, a, j, hj => by
    simp only [List.length_cons] at hj
    simp only [blockLandings, h.via k j (by omega), h.orig_eq, h.dest_eq,
      blockLandings_eq k fs _ (j + 1) (by omega)]

theorem isTimetable_iff (N : Network n) (dep : Fin r × ℕ → ℕ) :
    K'.IsTimetable N dep ↔ K.IsTimetable N dep := by
  have hb : ∀ k, K'.BlockOK N dep k .ci 0 0 (K'.block k) ↔ K.BlockOK N dep k .ci 0 0 (K.block k) :=
    fun k => by
      rw [h.block]
      exact h.blockOK_iff N dep k _ _ _ 0 (by omega)
  constructor
  · intro ht
    exact ⟨fun k => (hb k).mp (ht.block k), fun k i hi => by
      have := ht.thread k i (by rwa [h.route])
      rwa [h.len_eq] at this⟩
  · intro ht
    exact ⟨fun k => (hb k).mpr (ht.block k), fun k i hi => by
      have := ht.thread k i (by rwa [← h.route])
      rwa [h.len_eq]⟩

theorem arrival_eq (N : Network n) (dep : Fin r × ℕ → ℕ) : K'.arrival N dep = K.arrival N dep := by
  unfold arrival
  congr 1
  funext k
  rw [h.block]
  exact h.blockArr_eq N dep k _ _ _ 0 (by omega)

theorem landings_eq : K'.landings = K.landings := by
  unfold landings
  congr 1
  funext k
  rw [h.block]
  exact h.blockLandings_eq k _ _ 0 (by omega)

theorem cost_eq (c : Fin n → ℕ) : K'.cost c = K.cost c := by
  simp only [cost, h.landings_eq]

theorem makespan_eq (N : Network n) : K'.makespan N = K.makespan N := by
  refine le_antisymm ?_ ?_
  · refine le_iInf (f := fun d : {dep // K.IsTimetable N dep} =>
      (K.arrival N d.1 : WithTop ℕ)) fun d => ?_
    have := ((h.isTimetable_iff N d.1).mpr d.2).makespan_le
    rwa [h.arrival_eq] at this
  · refine le_iInf (f := fun d : {dep // K'.IsTimetable N dep} =>
      (K'.arrival N d.1 : WithTop ℕ)) fun d => ?_
    have := ((h.isTimetable_iff N d.1).mp d.2).makespan_le
    rwa [← h.arrival_eq] at this

end Agree

/-! ### The list of the configurations -/

/-- The configuration given by lists: the routes, the blocks, and for every plane the cities of
its ways; `z` is the city where a list is too short. -/
def ofLists (z : Fin n) (R : List (List (Fin n))) (B : List (List (Fin r × ℕ)))
    (V : List (List (Fin n))) : ThreadConfig n p r where
  route k := R.getD k []
  block k := B.getD k []
  via k j := (V.getD k []).getD j z

/-- The return routes: the lists of distinct cities with at least one city. -/
def routeLists (n : ℕ) : List (List (Fin n)) :=
  (nodupLists (List.finRange n) n).filter fun l => !l.isEmpty

theorem mem_routeLists {l : List (Fin n)} : l ∈ routeLists n ↔ l.Nodup ∧ l ≠ [] := by
  simp only [routeLists, List.mem_filter, mem_nodupLists, List.mem_finRange, implies_true,
    and_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, by simpa using h.1.length_le_card⟩, h.2⟩

/-- The configurations for at least one city: every list of `r` routes, every order of their
flights, every way to cut it into `p` blocks, and every choice of a city for every way. -/
def enumFrom (z : Fin n) (p r : ℕ) : List (ThreadConfig n p r) :=
  (listsOfLength (routeLists n) r).flatMap fun R =>
    (ofLists (p := p) z R [] []).flights.permutations'.flatMap fun π =>
      (splits p π).flatMap fun B =>
        (prodLists (B.map fun b => listsOfLength (List.finRange n) (b.length + 1))).map fun V =>
          ofLists z R B V

/-- **The list of the thread configurations** for `n` cities, `p` planes and `r` routes. Without
city there is one, for no plane and no route. -/
def enum : (n p r : ℕ) → List (ThreadConfig n p r)
  | 0, 0, 0 => [⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩]
  | 0, _, _ => []
  | _ + 1, p, r => enumFrom 0 p r

theorem valid_of_mem_enumFrom {z : Fin n} {K : ThreadConfig n p r} (h : K ∈ enumFrom z p r) :
    K.Valid := by
  simp only [enumFrom, List.mem_flatMap, List.mem_map, mem_listsOfLength,
    List.mem_permutations', mem_splits] at h
  obtain ⟨R, ⟨hRlen, hR⟩, π, hπ, B, ⟨hBlen, hB⟩, V, -, rfl⟩ := h
  have hroute : ∀ k : Fin r, R.getD k [] ∈ routeLists n := fun k =>
    hR _ (getD_mem (by omega) _)
  refine ⟨fun k => (mem_routeLists.mp (hroute k)).2, fun k => (mem_routeLists.mp (hroute k)).1, ?_⟩
  have : ((List.finRange p).flatMap (ofLists (p := p) z R B V).block) = π := by
    rw [← hB]
    exact flatMap_getD hBlen
  rw [this]
  exact hπ

/-- **Every listed configuration is valid.** -/
theorem valid_of_mem_enum : ∀ {n p r : ℕ} {K : ThreadConfig n p r}, K ∈ enum n p r → K.Valid
  | 0, 0, 0, K, _ => ⟨fun k => k.elim0, fun k => k.elim0, by simp [flights]⟩
  | 0, 0, _ + 1, _, h => by simp [enum] at h
  | 0, _ + 1, _, _, h => by simp [enum] at h
  | _ + 1, _, _, _, h => valid_of_mem_enumFrom h

theorem Valid.exists_mem_enumFrom {K : ThreadConfig n p r} (hK : K.Valid) (z : Fin n) :
    ∃ K' ∈ enumFrom z p r, K.Agree K' := by
  set R := List.ofFn K.route with hRdef
  set B := List.ofFn K.block with hBdef
  set V := List.ofFn fun k => (List.range ((K.block k).length + 1)).map (K.via k) with hVdef
  have hroute : (ofLists (p := p) z R B V).route = K.route := funext fun k => ofFn_getD_fin _ k _
  have hroute' : (ofLists (p := p) (r := r) z R [] []).route = K.route :=
    funext fun k => ofFn_getD_fin _ k _
  have hblock : (ofLists (p := p) z R B V).block = K.block := funext fun k => ofFn_getD_fin _ k _
  refine ⟨ofLists z R B V, ?_, hroute, hblock, fun k j hj => ?_⟩
  · simp only [enumFrom, List.mem_flatMap, List.mem_map, mem_listsOfLength,
      List.mem_permutations', mem_splits]
    refine ⟨R, ⟨by simp [hRdef], fun l hl => ?_⟩, (List.finRange p).flatMap K.block, ?_, B,
      ⟨by simp [hBdef], ?_⟩, V, ?_, rfl⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
      exact mem_routeLists.mpr ⟨hK.route_nodup k, hK.route_ne_nil k⟩
    · have : (ofLists (p := p) (r := r) z R [] []).flights = K.flights := by
        simp only [flights, hroute']
      rw [this]
      exact hK.blocks
    · rw [hBdef, List.ofFn_eq_map, List.flatMap_def]
    · rw [hBdef, List.map_ofFn, hVdef]
      refine ofFn_mem_prodLists _ _ fun k => mem_listsOfLength.mpr ⟨by simp, by simp⟩
  · change ((List.ofFn fun k => (List.range ((K.block k).length + 1)).map (K.via k)).getD k
      []).getD j z = K.via k j
    rw [ofFn_getD_fin, List.getD_eq_getElem _ _
      (by simp only [List.length_map, List.length_range]; omega)]
    simp

/-- **Every valid configuration agrees with a listed one.** -/
theorem Valid.exists_mem_enum : ∀ {n p r : ℕ} {K : ThreadConfig n p r}, K.Valid →
    ∃ K' ∈ enum n p r, K.Agree K'
  | 0, 0, 0, K, _ => ⟨_, List.mem_singleton_self _, funext fun k => k.elim0,
      funext fun k => k.elim0, fun k => k.elim0⟩
  | 0, 0, _ + 1, K, hK => by
    have := hK.route_ne_nil 0
    rcases hl : K.route 0 with _ | ⟨a, -⟩
    · exact absurd hl this
    · exact a.elim0
  | 0, _ + 1, _, K, _ => (K.via 0 0).elim0
  | _ + 1, _, _, _, hK => hK.exists_mem_enumFrom 0

end ThreadConfig

/-! ### The points and the front of the family -/

variable {n p r : ℕ}

/-- **The points of the thread configurations are those of the listed ones.** -/
theorem threadPoints_eq_enum (N : Network n) (c : Fin n → ℕ) :
    threadPoints N c p r = {x | ∃ K ∈ ThreadConfig.enum n p r, ∃ dep, K.IsTimetable N dep ∧
      (K.cost c, K.arrival N dep) = x} := by
  ext x
  constructor
  · rintro ⟨K, hK, dep, hdep, rfl⟩
    obtain ⟨K', hK', h⟩ := hK.exists_mem_enum
    exact ⟨K', hK', dep, (h.isTimetable_iff N dep).mpr hdep, by rw [h.cost_eq, h.arrival_eq]⟩
  · rintro ⟨K, hK, dep, hdep, rfl⟩
    exact ⟨K, ThreadConfig.valid_of_mem_enum hK, dep, hdep, rfl⟩

/-- The points (cost, makespan) of the listed configurations that have a timetable, the makespan
being computed as a longest walk. -/
def threadPointList (N : Network n) (c : Fin n → ℕ) (p r : ℕ) : List (ℕ × ℕ) :=
  (ThreadConfig.enum n p r).filterMap fun K =>
    if h : K.makespanLP N = ⊤ then none else some (K.cost c, (K.makespanLP N).untop h)

/-- **The computed list is the set of the points (cost, makespan)** of the valid thread
configurations with a timetable. -/
theorem mem_threadPointList {N : Network n} {c : Fin n → ℕ} {x : ℕ × ℕ} :
    x ∈ threadPointList N c p r ↔ x ∈ threadMakespanPoints N c p r := by
  simp only [threadPointList, List.mem_filterMap]
  constructor
  · rintro ⟨K, hK, hx⟩
    have hv := ThreadConfig.valid_of_mem_enum hK
    split_ifs at hx with hM
    obtain rfl := Option.some.inj hx
    exact ⟨K, hv, hv.makespan_eq_makespanLP.trans (WithTop.coe_untop _ hM).symm, rfl⟩
  · rintro ⟨K, hK, hM, hC⟩
    obtain ⟨K', hK', h⟩ := hK.exists_mem_enum
    refine ⟨K', hK', ?_⟩
    have hM' : K'.makespanLP N = (x.2 : WithTop ℕ) := by
      rw [← (ThreadConfig.valid_of_mem_enum hK').makespan_eq_makespanLP, h.makespan_eq, hM]
    have hne : K'.makespanLP N ≠ ⊤ := by
      rw [hM']
      exact WithTop.coe_ne_top
    have hun : (K'.makespanLP N).untop hne = x.2 := (WithTop.untop_eq_iff hne).mpr hM'
    simp only [hne, ↓reduceDIte, h.cost_eq, hC, hun]

/-- **The front of the thread configurations, computed**: the minimal points (cost, makespan)
of the listed configurations. -/
def threadFront (N : Network n) (c : Fin n → ℕ) (p r : ℕ) : List (ℕ × ℕ) :=
  minimalList (threadPointList N c p r)

/-- The computed front is the Pareto front of the points (cost, makespan) of the thread
configurations. -/
theorem isParetoFront_threadMakespanPoints_threadFront (N : Network n) (c : Fin n → ℕ) :
    IsParetoFront (threadMakespanPoints N c p r) (threadFront N c p r) := by
  have : threadMakespanPoints N c p r = {x | x ∈ threadPointList N c p r} :=
    Set.ext fun x => mem_threadPointList.symm
  rw [this]
  exact isParetoFront_minimalList _

/-- **The computed front is the Pareto front of the thread configurations**, for every network:
the family is finite and its front is the list `threadFront`. -/
theorem isParetoFront_threadPoints_threadFront (N : Network n) (c : Fin n → ℕ) :
    IsParetoFront (threadPoints N c p r) (threadFront N c p r) :=
  (isParetoFront_iff_of_subset_of_dominated (threadMakespanPoints_subset N c)
    (threadPoints_dominated N c) _).mp (isParetoFront_threadMakespanPoints_threadFront N c)

/-- **The front for `t = p + r`, computed.** Under (AΔ), with flights between different
locations that last at least `1`, the Pareto front of the feasible plans with `p` planes and
`p + r` passengers is the list `threadFront`. -/
theorem isParetoFront_achievable_threadFront {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    (c : Fin n → ℕ) : IsParetoFront (achievable N c (p + r) p) (threadFront N c p r) :=
  (isParetoFront_achievable_iff_threadPoints hA hpos c _).mpr
    (isParetoFront_threadPoints_threadFront N c)

/-- **The front for `t = p + r`, computed, with flights of duration `0`.** Under (AΔ), if the
flights of duration `0` between different locations form no closed walk, the Pareto front of
the feasible plans with `p` planes and `p + r` passengers is the list `threadFront`. -/
theorem isParetoFront_achievable_threadFront_of_zeroAcyclic {N : Network n} (hA : N.ATri)
    (hZ : N.ZeroAcyclic) (c : Fin n → ℕ) :
    IsParetoFront (achievable N c (p + r) p) (threadFront N c p r) :=
  (isParetoFront_achievable_iff_threadPoints_of_zeroAcyclic hA hZ c _).mpr
    (isParetoFront_threadPoints_threadFront N c)

/-- **The front for `t = p + r`, computed, under `Network.WayShortest`**: if every way of a
thread configuration is a shortest route and the flights of duration `0` between different
locations form no closed walk, the Pareto front of the feasible plans with `p` planes and
`p + r` passengers is the list `threadFront`. -/
theorem isParetoFront_achievable_threadFront_of_wayShortest {N : Network n} (hW : N.WayShortest)
    (hZ : N.ZeroAcyclic) (c : Fin n → ℕ) :
    IsParetoFront (achievable N c (p + r) p) (threadFront N c p r) :=
  (isParetoFront_achievable_iff_threadPoints_of_wayShortest hW hZ c _).mpr
    (isParetoFront_threadPoints_threadFront N c)

end ZenoFront
