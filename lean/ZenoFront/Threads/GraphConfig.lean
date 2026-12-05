/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Config
public import ZenoFront.Extensions.Graph

/-!
# Thread configurations on a flight graph (Definition 4.1 of the graph paper)

`doc/theory/general-graphs.md` describes the plans of a flight graph `U` with `p` planes and
`p + r` passengers by *thread configurations on `U`*: `r` return routes, simple paths of `U` from
`C_G` to `C_I` whose flights are flown empty, a partition of these flights into `p` ordered
*blocks*, and, for every plane, its *ways*: a simple path of `U` from `C_I` to the origin of the
first flight of its block, from the destination of a flight to the origin of the next one, and
to `C_G` after the last one.

Against `ThreadConfig` (Definition 5.23 of the note, on a network): a way is a list of locations
in place of a city, its landings are counted, and a route may be the single flight `C_G → C_I`.
A way is given by the locations where the plane lands, in order: the way from `a` with the
landings `w` visits `a :: w`, and has no flight if `w = []`.

## Main definitions

* `ZenoFront.FlightGraph.IsWalk`, `ZenoFront.walkEnd`, `ZenoFront.FlightGraph.IsWay`: walks and
  simple paths of a flight graph, given by their landings.
* `ZenoFront.GThreadConfig`: the routes, the blocks and the ways.
* `ZenoFront.GThreadConfig.Valid`: the routes and the ways are simple paths of the graph and the
  blocks partition the flights.
* `ZenoFront.GThreadConfig.IsTimetable`, `ZenoFront.GThreadConfig.arrival`,
  `ZenoFront.GThreadConfig.makespan`: the timetables, their latest arrival, and the least one.
* `ZenoFront.GThreadConfig.landings`, `ZenoFront.GThreadConfig.cost`: the central landings of the
  planes and their cost.
* `ZenoFront.gThreadPoints`: the points (cost, latest arrival) of the configurations with a
  timetable.

## Main results

* `ZenoFront.GThreadConfig.Valid.getElem?_inj`: a flight is at one place of one block.
* `ZenoFront.GThreadConfig.IsTimetable.min`: the earlier of two timetables, flight by flight, is
  a timetable.
* `ZenoFront.GThreadConfig.exists_isTimetable_of_makespan_eq`: the makespan is attained.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ}

/-! ### Walks and simple paths, by their landings -/

/-- The walk from `a` that lands in the locations `w`, in order, is made of flights of `U`. -/
def FlightGraph.IsWalk (U : FlightGraph n) : Loc n → List (Loc n) → Prop
  | _, [] => True
  | a, b :: w => (U.dur a b).isSome ∧ U.IsWalk b w

/-- Where the walk from `a` with the landings `w` ends. -/
def walkEnd : Loc n → List (Loc n) → Loc n
  | a, [] => a
  | _, b :: w => walkEnd b w

/-- **A way** from `a` to `b`: a simple path of `U`, given by its landings `w`. Its locations
`a :: w` are distinct, consecutive ones are joined by a flight of `U`, and the last one is
`b`. -/
def FlightGraph.IsWay (U : FlightGraph n) (a : Loc n) (w : List (Loc n)) (b : Loc n) : Prop :=
  U.IsWalk a w ∧ walkEnd a w = b ∧ (a :: w).Nodup

/-- The central landings of a way: the cities among its landings. -/
def wayCities (w : List (Loc n)) : Multiset (Fin n) := (w.map Loc.cities).sum

@[simp] theorem wayCities_nil : wayCities ([] : List (Loc n)) = 0 := rfl

@[simp] theorem wayCities_cons (b : Loc n) (w : List (Loc n)) :
    wayCities (b :: w) = b.cities + wayCities w := by
  simp [wayCities]

@[simp] theorem pathDur_singleton (U : FlightGraph n) (a : Loc n) : pathDur U [a] = 0 := rfl

@[simp] theorem pathDur_cons_cons (U : FlightGraph n) (a b : Loc n) (w : List (Loc n)) :
    pathDur U (a :: b :: w) = (U.dur a b).getD 0 + pathDur U (b :: w) := rfl

instance FlightGraph.decidableIsWalk (U : FlightGraph n) :
    ∀ (w : List (Loc n)) (a : Loc n), Decidable (U.IsWalk a w)
  | [], _ => isTrue trivial
  | b :: w, _ => @instDecidableAnd _ _ _ (FlightGraph.decidableIsWalk U w b)

instance (U : FlightGraph n) (a : Loc n) (w : List (Loc n)) (b : Loc n) :
    Decidable (U.IsWay a w b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **A thread configuration on a flight graph** (Definition 4.1 of the graph paper) for `p`
planes and `r` return routes. The flight `(k, i)` is the `i`-th flight of route `k`, counted
from `0`. -/
structure GThreadConfig (n p r : ℕ) where
  /-- The cities `y₁, …, y_{m-1}` of the return route `C_G → y₁ → … → y_{m-1} → C_I`; none if
  the route is the flight `C_G → C_I`. -/
  route : Fin r → List (Fin n)
  /-- The block of a plane: the flights that it flies, in order. -/
  block : Fin p → List (Fin r × ℕ)
  /-- The locations where plane `k` lands on its way to its `j`-th flight (to `C_G`, after its
  last one), in order; none if it is already there. -/
  way : Fin p → ℕ → List (Loc n)

namespace GThreadConfig

variable (K : GThreadConfig n p r)

/-- The routes of the configuration, as a thread configuration of Definition 5.23 without
plane: the flights of the routes, their origins and their destinations are read on it. -/
def skel : ThreadConfig n 0 r := ⟨K.route, fun k => k.elim0, fun k => k.elim0⟩

/-- The destination of a flight: the `i`-th city of the route, `C_I` after the last one. -/
abbrev dest (f : Fin r × ℕ) : Loc n := K.skel.dest f

/-- The origin of a flight: `C_G` for the first one, the destination of the previous one
otherwise. -/
abbrev orig (f : Fin r × ℕ) : Loc n := K.skel.orig f

/-- All the flights of the routes. -/
abbrev flights : List (Fin r × ℕ) := K.skel.flights

/-- The duration of a flight. -/
def len (U : FlightGraph n) (f : Fin r × ℕ) : ℕ := (U.dur (K.orig f) (K.dest f)).getD 0

/-- The ways of plane `k`, in `a` before the flights `fs`, the first of them being the `j`-th
of its block, are simple paths of `U` between the right locations. -/
def WaysOK (U : FlightGraph n) (k : Fin p) : Loc n → ℕ → List (Fin r × ℕ) → Prop
  | a, j, [] => U.IsWay a (K.way k j) .cg
  | a, j, f :: fs => U.IsWay a (K.way k j) (K.orig f) ∧ WaysOK U k (K.dest f) (j + 1) fs

/-- A configuration is valid on `U` if every route passes through distinct cities, every flight
of a route is a flight of `U`, the blocks partition the flights, and the ways of every plane are
simple paths of `U` from `C_I` to the origin of its first flight, from the destination of a
flight to the origin of the next one, and to `C_G`. -/
structure Valid (U : FlightGraph n) : Prop where
  /-- The cities of a route are distinct. -/
  route_nodup : ∀ κ, (K.route κ).Nodup
  /-- Every flight of a route is a flight of the graph. -/
  flight : ∀ f ∈ K.flights, (U.dur (K.orig f) (K.dest f)).isSome
  /-- Every flight is in one block, once. -/
  blocks : ((List.finRange p).flatMap K.block).Perm K.flights
  /-- The ways of every plane are simple paths of the graph. -/
  ways : ∀ k, K.WaysOK U k .ci 0 (K.block k)

/-- The plane `k`, free in `a` at time `τ`, can fly the flights `fs` at the departures `dep`,
the first of them being the `j`-th of its block. -/
def BlockOK (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    Loc n → ℕ → ℕ → List (Fin r × ℕ) → Prop
  | _, _, _, [] => True
  | a, τ, j, f :: fs => τ + pathDur U (a :: K.way k j) ≤ dep f ∧
      BlockOK U dep k (K.dest f) (dep f + K.len U f) (j + 1) fs

/-- When the plane `k`, free in `a` at time `τ`, arrives in `C_G` after the flights `fs`. -/
def blockArr (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    Loc n → ℕ → ℕ → List (Fin r × ℕ) → ℕ
  | a, τ, j, [] => τ + pathDur U (a :: K.way k j)
  | _, _, j, f :: fs => blockArr U dep k (K.dest f) (dep f + K.len U f) (j + 1) fs

/-- **A timetable** (Definition 4.1): departures that every plane can fly along its block, and
such that every flight of a route leaves no later than the previous one arrives. -/
structure IsTimetable (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) : Prop where
  /-- Every plane can fly its block. -/
  block : ∀ k, K.BlockOK U dep k .ci 0 0 (K.block k)
  /-- No thread waits forward. -/
  thread : ∀ κ i, i < (K.route κ).length → dep (κ, i + 1) ≤ dep (κ, i) + K.len U (κ, i)

/-- The latest arrival of a plane in `C_G`, for the departures `dep`. -/
def arrival (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) : ℕ :=
  Finset.univ.sup fun k => K.blockArr U dep k .ci 0 0 (K.block k)

/-- The makespan of a configuration: the least latest arrival over its timetables, `⊤` if it has
none. -/
noncomputable def makespan (U : FlightGraph n) : WithTop ℕ :=
  ⨅ dep : {dep // K.IsTimetable U dep}, (K.arrival U dep.1 : WithTop ℕ)

/-- The central landings of the plane `k` from its `j`-th way on, before the flights `fs`. -/
def blockLandings (k : Fin p) : ℕ → List (Fin r × ℕ) → Multiset (Fin n)
  | j, [] => wayCities (K.way k j)
  | j, f :: fs => wayCities (K.way k j) + (K.dest f).cities + blockLandings k (j + 1) fs

/-- The central landings of the planes of a configuration: those of its ways and of the flights
of its routes. -/
def landings : Multiset (Fin n) := ∑ k, K.blockLandings k 0 (K.block k)

/-- The cost of a configuration: that of the landings of its planes. -/
def cost (c : Fin n → ℕ) : ℕ := ZenoFront.cost c K.landings

variable {K}

/-! ### The blocks -/

theorem Valid.nodup_blocks {U : FlightGraph n} (hK : K.Valid U) :
    ((List.finRange p).flatMap K.block).Nodup :=
  hK.blocks.nodup_iff.mpr K.skel.nodup_flights

theorem Valid.mem_flights_of_mem {U : FlightGraph n} (hK : K.Valid U) {k : Fin p}
    {f : Fin r × ℕ} (h : f ∈ K.block k) : f ∈ K.flights :=
  hK.blocks.mem_iff.mp (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, h⟩)

theorem Valid.mem_flights_of_getElem? {U : FlightGraph n} (hK : K.Valid U) {k : Fin p} {j : ℕ}
    {f : Fin r × ℕ} (h : (K.block k)[j]? = some f) : f ∈ K.flights :=
  hK.mem_flights_of_mem (List.mem_of_getElem? h)

/-- Every flight is in a block. -/
theorem Valid.exists_getElem? {U : FlightGraph n} (hK : K.Valid U) {f : Fin r × ℕ}
    (h : f ∈ K.flights) : ∃ (k : Fin p) (j : ℕ), (K.block k)[j]? = some f := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp (hK.blocks.mem_iff.mpr h)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
  exact ⟨k, j, hj⟩

/-- A flight is at one place of one block. -/
theorem Valid.getElem?_inj {U : FlightGraph n} (hK : K.Valid U) {k k' : Fin p} {j j' : ℕ}
    {f : Fin r × ℕ} (h : (K.block k)[j]? = some f) (h' : (K.block k')[j']? = some f) :
    k = k' ∧ j = j' :=
  getElem?_inj_of_nodup_flatMap hK.nodup_blocks h h'

/-- A flight of a route of a valid configuration is a flight of the graph, of duration
`K.len U f`. -/
theorem Valid.dur_eq {U : FlightGraph n} (hK : K.Valid U) {f : Fin r × ℕ} (h : f ∈ K.flights) :
    U.dur (K.orig f) (K.dest f) = some (K.len U f) := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hK.flight f h)
  simp [len, hτ]

/-! ### Decidability

The conditions on a configuration and on a timetable are decidable, so that a given
configuration is checked by the kernel. -/

instance decidableWaysOK (U : FlightGraph n) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (j : ℕ), Decidable (K.WaysOK U k a j fs)
  | [], a, j => inferInstanceAs (Decidable (U.IsWay a (K.way k j) .cg))
  | f :: fs, _, j => @instDecidableAnd _ _ _ (decidableWaysOK U k fs (K.dest f) (j + 1))

instance (U : FlightGraph n) : Decidable (K.Valid U) :=
  decidable_of_iff ((∀ κ, (K.route κ).Nodup) ∧
      (∀ f ∈ K.flights, (U.dur (K.orig f) (K.dest f)).isSome) ∧
      ((List.finRange p).flatMap K.block).Perm K.flights ∧ ∀ k, K.WaysOK U k .ci 0 (K.block k))
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

instance decidableBlockOK (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), Decidable (K.BlockOK U dep k a τ j fs)
  | [], _, _, _ => isTrue trivial
  | f :: fs, _, _, j =>
    @instDecidableAnd _ _ (Nat.decLe _ _)
      (decidableBlockOK U dep k fs (K.dest f) (dep f + K.len U f) (j + 1))

instance (U : FlightGraph n) (dep : Fin r × ℕ → ℕ) : Decidable (K.IsTimetable U dep) :=
  decidable_of_iff ((∀ k, K.BlockOK U dep k .ci 0 0 (K.block k)) ∧
      ∀ κ i, i < (K.route κ).length → dep (κ, i + 1) ≤ dep (κ, i) + K.len U (κ, i))
    ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### The makespan -/

theorem BlockOK.min {U : FlightGraph n} {d₁ d₂ : Fin r × ℕ → ℕ} {k : Fin p} :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ₁ τ₂ j : ℕ), K.BlockOK U d₁ k a τ₁ j fs →
    K.BlockOK U d₂ k a τ₂ j fs → K.BlockOK U (fun f => min (d₁ f) (d₂ f)) k a (min τ₁ τ₂) j fs
  | [], _, _, _, _, _, _ => trivial
  | f :: fs, a, τ₁, τ₂, j, h₁, h₂ => by
    refine ⟨?_, ?_⟩
    · have := h₁.1
      have := h₂.1
      dsimp only
      omega
    · have := BlockOK.min fs (K.dest f) _ _ (j + 1) h₁.2 h₂.2
      rwa [Nat.add_min_add_right] at this

/-- **The departures of two timetables, the earlier of the two for every flight, are a
timetable**: the conditions are difference constraints. -/
theorem IsTimetable.min {U : FlightGraph n} {d₁ d₂ : Fin r × ℕ → ℕ} (h₁ : K.IsTimetable U d₁)
    (h₂ : K.IsTimetable U d₂) : K.IsTimetable U fun f => min (d₁ f) (d₂ f) where
  block k := by simpa using BlockOK.min (K.block k) .ci 0 0 0 (h₁.block k) (h₂.block k)
  thread κ i hi := by
    have := h₁.thread κ i hi
    have := h₂.thread κ i hi
    omega

/-- The makespan is at most the latest arrival of every timetable. -/
theorem IsTimetable.makespan_le {U : FlightGraph n} {dep : Fin r × ℕ → ℕ}
    (h : K.IsTimetable U dep) : K.makespan U ≤ K.arrival U dep :=
  iInf_le (fun d : {dep // K.IsTimetable U dep} => (K.arrival U d.1 : WithTop ℕ)) ⟨dep, h⟩

/-- **The makespan is attained**: a finite makespan is the latest arrival of a timetable. -/
theorem exists_isTimetable_of_makespan_eq {U : FlightGraph n} {M : ℕ} (h : K.makespan U = M) :
    ∃ dep, K.IsTimetable U dep ∧ K.arrival U dep = M := by
  by_cases hne : Nonempty {dep // K.IsTimetable U dep}
  · obtain ⟨d, hd⟩ := csInf_mem (Set.range_nonempty fun d : {dep // K.IsTimetable U dep} =>
      (K.arrival U d.1 : WithTop ℕ))
    exact ⟨d.1, d.2, WithTop.coe_injective (hd.trans h)⟩
  · rw [not_nonempty_iff] at hne
    rw [makespan, iInf_of_empty] at h
    exact absurd h WithTop.top_ne_coe

end GThreadConfig

/-- The points (cost, latest arrival) of the thread configurations on a flight graph with a
timetable. -/
def gThreadPoints (U : FlightGraph n) (c : Fin n → ℕ) (p r : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ K : GThreadConfig n p r, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
    (K.cost c, K.arrival U dep) = x}

end ZenoFront
