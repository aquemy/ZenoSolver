/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Symmetric.Converse
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Lattice.Nat

/-!
# Thread configurations (Definition 5.23 of the note; thread paper: 2.1)

`doc/theory/thread-configurations.md` describes the plans with `p` planes and `p + r` passengers
by *thread configurations*: `r` return routes `C_G → y₁ → … → y_{m-1} → C_I` through distinct
cities, whose flights are flown empty, a partition of these flights into `p` ordered *blocks*
(the flights that one plane flies, in order), and a city for every *connection* (a plane that
goes from `C_I` to `C_G` between two flights of its block, before the first, after the last, or
because it has no block).

## Main definitions

* `ZenoFront.ThreadConfig`: the routes, the blocks and the cities of the connections.
* `ZenoFront.ThreadConfig.Valid`: the routes pass through distinct cities and the blocks
  partition the flights.
* `ZenoFront.Network.hop`: the duration `h(a, b)` of the way of a plane from `a` to `b`.
* `ZenoFront.ThreadConfig.IsTimetable`: the departures of the flights that the planes can fly
  and that let no thread wait forward.
* `ZenoFront.ThreadConfig.arrival`, `ZenoFront.ThreadConfig.makespan`: the latest arrival of a
  timetable, and the least one over the timetables.
* `ZenoFront.ThreadConfig.landings`, `ZenoFront.ThreadConfig.cost`: the central landings of the
  planes and their cost.
* `ZenoFront.threadPoints`: the points (cost, latest arrival) of the configurations with a
  timetable.

## Main results

* `ZenoFront.ThreadConfig.Valid.duration_eq`: the flights of the routes are flights of the
  network.
* `ZenoFront.ThreadConfig.Valid.getElem?_inj`: a flight is at one place of one block.
* `ZenoFront.ThreadConfig.IsTimetable.min`: the earlier of two timetables, flight by flight, is a
  timetable.
* `ZenoFront.ThreadConfig.exists_isTimetable_of_makespan_eq`: the makespan is attained.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ}

/-- An element of a family of lists that are without repetition and do not meet is at one place
of one list. -/
theorem getElem?_inj_of_nodup_flatMap {α : Type*} {m : ℕ} {F : Fin m → List α}
    (hnd : ((List.finRange m).flatMap F).Nodup) {k k' : Fin m} {j j' : ℕ} {a : α}
    (h : (F k)[j]? = some a) (h' : (F k')[j']? = some a) : k = k' ∧ j = j' := by
  obtain ⟨hnd, hdisj⟩ := List.nodup_flatMap.mp hnd
  have hk : k = k' := by
    by_contra hne
    have : Std.Symm (Function.onFun List.Disjoint F) := ⟨fun _ _ h => h.symm⟩
    exact List.disjoint_left.mp
      (hdisj.forall (List.mem_finRange k) (List.mem_finRange k') hne)
      (List.mem_of_getElem? h) (List.mem_of_getElem? h')
  subst hk
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨rfl, ((hnd k (List.mem_finRange k)).getElem?_inj hj).mp (h.trans h'.symm)⟩

/-- The duration of the way of a plane from `a` to `b`: nothing if it is there, the direct
flight if there is one, and `C_I → z → C_G` otherwise (the only pair of different locations
without flight that a configuration uses is `C_I`, `C_G`). -/
def Network.hop (N : Network n) (z : Fin n) (a b : Loc n) : ℕ :=
  if a = b then 0 else
    match N.duration a b with
    | some τ => τ
    | none => N.d z + N.dbar z

/-- The central landings of the way of a plane from `a` to `b`: none if it is there, `z` if it
goes from `C_I` to `C_G`, and `b` if `b` is a city. -/
def hopLandings (z : Fin n) (a b : Loc n) : Multiset (Fin n) :=
  if a = b then 0 else
    match a, b with
    | .ci, .cg => {z}
    | _, .city x => {x}
    | _, _ => 0

/-- The city of a location, as a multiset: empty at a hub. -/
def Loc.cities : Loc n → Multiset (Fin n)
  | .city x => {x}
  | _ => 0

theorem routeLandings_cons {t : ℕ} (ℓ : Leg n t) (L : List (Leg n t)) :
    routeLandings (ℓ :: L) = ℓ.dst.cities + routeLandings L := by
  obtain ⟨src, dst, dep, arr, pax⟩ := ℓ
  cases dst <;> simp [routeLandings, Loc.cities]

/-- **A thread configuration** (Definition 5.23; thread paper: 2.1) for `p` planes and `r` return
routes. The flight `(k, i)` is the `i`-th flight of route `k`, counted from `0`. -/
structure ThreadConfig (n p r : ℕ) where
  /-- The cities `y₁, …, y_{m-1}` of the return route `C_G → y₁ → … → y_{m-1} → C_I`. -/
  route : Fin r → List (Fin n)
  /-- The block of a plane: the flights that it flies, in order. -/
  block : Fin p → List (Fin r × ℕ)
  /-- The city through which plane `k` goes from `C_I` to `C_G` on its way to its `j`-th flight
  (to `C_G`, after its last one), if that way is a connection. -/
  via : Fin p → ℕ → Fin n

namespace ThreadConfig

variable (K : ThreadConfig n p r)

/-- The destination of a flight: the `i`-th city of the route, `C_I` after the last one. -/
def dest (f : Fin r × ℕ) : Loc n :=
  match (K.route f.1)[f.2]? with
  | some x => .city x
  | none => .ci

/-- The origin of a flight: `C_G` for the first one, the destination of the previous one
otherwise. -/
def orig (f : Fin r × ℕ) : Loc n :=
  match f.2 with
  | 0 => .cg
  | i + 1 => K.dest (f.1, i)

/-- All the flights of the routes. -/
def flights : List (Fin r × ℕ) :=
  (List.finRange r).flatMap fun k => (List.range ((K.route k).length + 1)).map fun i => (k, i)

/-- A configuration is valid if every route passes through at least one city, through distinct
cities, and the blocks partition the flights. -/
structure Valid : Prop where
  /-- Every route has a city: there is no flight between the hubs. -/
  route_ne_nil : ∀ k, K.route k ≠ []
  /-- The cities of a route are distinct. -/
  route_nodup : ∀ k, (K.route k).Nodup
  /-- Every flight is in one block, once. -/
  blocks : ((List.finRange p).flatMap K.block).Perm K.flights

/-- The duration of a flight. -/
def len (N : Network n) (f : Fin r × ℕ) : ℕ := (N.duration (K.orig f) (K.dest f)).getD 0

/-- The plane `k`, free in `a` at time `τ`, can fly the flights `fs` at the departures `dep`,
the first of them being the `j`-th of its block. -/
def BlockOK (N : Network n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    Loc n → ℕ → ℕ → List (Fin r × ℕ) → Prop
  | _, _, _, [] => True
  | a, τ, j, f :: fs => τ + N.hop (K.via k j) a (K.orig f) ≤ dep f ∧
      BlockOK N dep k (K.dest f) (dep f + K.len N f) (j + 1) fs

/-- When the plane `k`, free in `a` at time `τ`, arrives in `C_G` after the flights `fs`. -/
def blockArr (N : Network n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    Loc n → ℕ → ℕ → List (Fin r × ℕ) → ℕ
  | a, τ, j, [] => τ + N.hop (K.via k j) a .cg
  | _, _, j, f :: fs => blockArr N dep k (K.dest f) (dep f + K.len N f) (j + 1) fs

/-- **A timetable** (Definition 5.23; thread paper: 2.1): departures that every plane can fly along
its block, and such that every flight of a route leaves no later than the previous one arrives. -/
structure IsTimetable (N : Network n) (dep : Fin r × ℕ → ℕ) : Prop where
  /-- Every plane can fly its block. -/
  block : ∀ k, K.BlockOK N dep k .ci 0 0 (K.block k)
  /-- No thread waits forward. -/
  thread : ∀ k i, i < (K.route k).length → dep (k, i + 1) ≤ dep (k, i) + K.len N (k, i)

/-- The latest arrival of a plane in `C_G`, for the departures `dep`. -/
def arrival (N : Network n) (dep : Fin r × ℕ → ℕ) : ℕ :=
  Finset.univ.sup fun k => K.blockArr N dep k .ci 0 0 (K.block k)

/-- The makespan of a configuration: the least latest arrival over its timetables, `⊤` if it has
none. -/
noncomputable def makespan (N : Network n) : WithTop ℕ :=
  ⨅ dep : {dep // K.IsTimetable N dep}, (K.arrival N dep.1 : WithTop ℕ)

/-- The central landings of the plane `k`, in `a` before the flights `fs`. -/
def blockLandings (k : Fin p) : Loc n → ℕ → List (Fin r × ℕ) → Multiset (Fin n)
  | a, j, [] => hopLandings (K.via k j) a .cg
  | a, j, f :: fs => hopLandings (K.via k j) a (K.orig f) + (K.dest f).cities +
      blockLandings k (K.dest f) (j + 1) fs

/-- The central landings of the planes of a configuration. -/
def landings : Multiset (Fin n) := ∑ k, K.blockLandings k .ci 0 (K.block k)

/-- The cost of a configuration: that of the landings of its planes. -/
def cost (c : Fin n → ℕ) : ℕ := ZenoFront.cost c K.landings

/-! ### Flights -/

@[simp] theorem orig_zero (k : Fin r) : K.orig (k, 0) = .cg := rfl

@[simp] theorem orig_succ (k : Fin r) (i : ℕ) : K.orig (k, i + 1) = K.dest (k, i) := rfl

theorem dest_ne_cg (f : Fin r × ℕ) : K.dest f ≠ .cg := by
  unfold dest
  split <;> simp

theorem dest_eq_ci {f : Fin r × ℕ} (h : (K.route f.1).length ≤ f.2) : K.dest f = .ci := by
  simp [dest, List.getElem?_eq_none h]

theorem dest_eq_city {f : Fin r × ℕ} (h : f.2 < (K.route f.1).length) :
    K.dest f = .city (K.route f.1)[f.2] := by
  simp [dest, List.getElem?_eq_getElem h]

theorem mem_flights {f : Fin r × ℕ} : f ∈ K.flights ↔ f.2 ≤ (K.route f.1).length := by
  obtain ⟨k, i⟩ := f
  simp only [flights, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range,
    Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨k', j, hj, rfl, rfl⟩
    omega
  · intro h
    exact ⟨k, i, by omega, rfl, rfl⟩

theorem nodup_flights : K.flights.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
  · exact List.nodup_range.map fun i j h => (Prod.mk.inj h).2
  · refine (List.nodup_finRange r).pairwise_of_forall_ne fun k _ k' _ hkk' => ?_
    intro f hf hf'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hf'
    exact hkk' (Prod.mk.inj hj).1.symm

/-- A flight of a route does not leave `C_I`. -/
theorem orig_ne_ci {f : Fin r × ℕ} (h : f ∈ K.flights) : K.orig f ≠ .ci := by
  obtain ⟨k, i⟩ := f
  rw [mem_flights] at h
  cases i with
  | zero => simp
  | succ i =>
    rw [orig_succ, K.dest_eq_city (f := (k, i)) (by simpa using h)]
    simp

variable {K}

/-- A flight of a route of a valid configuration is a flight of the network. -/
theorem Valid.duration_eq (hK : K.Valid) (N : Network n) {f : Fin r × ℕ} (h : f ∈ K.flights) :
    N.duration (K.orig f) (K.dest f) = some (K.len N f) := by
  suffices h' : ∃ τ, N.duration (K.orig f) (K.dest f) = some τ by
    obtain ⟨τ, hτ⟩ := h'
    simp [len, hτ]
  obtain ⟨k, i⟩ := f
  rw [mem_flights] at h
  have hne := hK.route_ne_nil k
  have hpos : 0 < (K.route k).length := List.length_pos_iff.mpr hne
  cases i with
  | zero =>
    rw [orig_zero, K.dest_eq_city (f := (k, 0)) hpos]
    exact ⟨_, rfl⟩
  | succ i =>
    rw [orig_succ, K.dest_eq_city (f := (k, i)) (by simpa using h)]
    rcases Nat.lt_or_ge (i + 1) (K.route k).length with h' | h'
    · rw [K.dest_eq_city (f := (k, i + 1)) h']
      exact ⟨_, rfl⟩
    · rw [K.dest_eq_ci (f := (k, i + 1)) h']
      exact ⟨_, rfl⟩

theorem Valid.nodup_blocks (hK : K.Valid) : ((List.finRange p).flatMap K.block).Nodup :=
  hK.blocks.nodup_iff.mpr K.nodup_flights

theorem Valid.mem_flights_of_getElem? (hK : K.Valid) {k : Fin p} {j : ℕ} {f : Fin r × ℕ}
    (h : (K.block k)[j]? = some f) : f ∈ K.flights :=
  hK.blocks.mem_iff.mp
    (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_of_getElem? h⟩)

/-- Every flight is in a block. -/
theorem Valid.exists_getElem? (hK : K.Valid) {f : Fin r × ℕ} (h : f ∈ K.flights) :
    ∃ (k : Fin p) (j : ℕ), (K.block k)[j]? = some f := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp (hK.blocks.mem_iff.mpr h)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
  exact ⟨k, j, hj⟩

/-- A flight is at one place of one block. -/
theorem Valid.getElem?_inj (hK : K.Valid) {k k' : Fin p} {j j' : ℕ} {f : Fin r × ℕ}
    (h : (K.block k)[j]? = some f) (h' : (K.block k')[j']? = some f) : k = k' ∧ j = j' :=
  getElem?_inj_of_nodup_flatMap hK.nodup_blocks h h'

/-! ### Decidability

The conditions on a configuration and on a timetable are decidable, so that a given
configuration is checked by the kernel (`Examples.lean`). -/

instance : Decidable K.Valid :=
  decidable_of_iff ((∀ k, K.route k ≠ []) ∧ (∀ k, (K.route k).Nodup) ∧
      ((List.finRange p).flatMap K.block).Perm K.flights)
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

instance decidableBlockOK (N : Network n) (dep : Fin r × ℕ → ℕ) (k : Fin p) :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ j : ℕ), Decidable (K.BlockOK N dep k a τ j fs)
  | [], _, _, _ => isTrue trivial
  | f :: fs, _, _, j =>
    @instDecidableAnd _ _ (Nat.decLe _ _)
      (decidableBlockOK N dep k fs (K.dest f) (dep f + K.len N f) (j + 1))

instance (N : Network n) (dep : Fin r × ℕ → ℕ) : Decidable (K.IsTimetable N dep) :=
  decidable_of_iff ((∀ k, K.BlockOK N dep k .ci 0 0 (K.block k)) ∧
      ∀ k i, i < (K.route k).length → dep (k, i + 1) ≤ dep (k, i) + K.len N (k, i))
    ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### The makespan -/

theorem BlockOK.min {N : Network n} {d₁ d₂ : Fin r × ℕ → ℕ} {k : Fin p} :
    ∀ (fs : List (Fin r × ℕ)) (a : Loc n) (τ₁ τ₂ j : ℕ), K.BlockOK N d₁ k a τ₁ j fs →
    K.BlockOK N d₂ k a τ₂ j fs → K.BlockOK N (fun f => min (d₁ f) (d₂ f)) k a (min τ₁ τ₂) j fs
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
theorem IsTimetable.min {N : Network n} {d₁ d₂ : Fin r × ℕ → ℕ} (h₁ : K.IsTimetable N d₁)
    (h₂ : K.IsTimetable N d₂) : K.IsTimetable N fun f => min (d₁ f) (d₂ f) where
  block k := by simpa using BlockOK.min (K.block k) .ci 0 0 0 (h₁.block k) (h₂.block k)
  thread k i hi := by
    have := h₁.thread k i hi
    have := h₂.thread k i hi
    omega


/-- The makespan is at most the latest arrival of every timetable. -/
theorem IsTimetable.makespan_le {N : Network n} {dep : Fin r × ℕ → ℕ}
    (h : K.IsTimetable N dep) : K.makespan N ≤ K.arrival N dep :=
  iInf_le (fun d : {dep // K.IsTimetable N dep} => (K.arrival N d.1 : WithTop ℕ)) ⟨dep, h⟩

/-- **The makespan is attained**: a finite makespan is the latest arrival of a timetable. -/
theorem exists_isTimetable_of_makespan_eq {N : Network n} {M : ℕ} (h : K.makespan N = M) :
    ∃ dep, K.IsTimetable N dep ∧ K.arrival N dep = M := by
  by_cases hne : Nonempty {dep // K.IsTimetable N dep}
  · obtain ⟨d, hd⟩ := csInf_mem (Set.range_nonempty fun d : {dep // K.IsTimetable N dep} =>
      (K.arrival N d.1 : WithTop ℕ))
    exact ⟨d.1, d.2, WithTop.coe_injective (hd.trans h)⟩
  · rw [not_nonempty_iff] at hne
    rw [makespan, iInf_of_empty] at h
    exact absurd h WithTop.top_ne_coe

end ThreadConfig

/-- The points (cost, latest arrival) of the thread configurations with a timetable. -/
def threadPoints (N : Network n) (c : Fin n → ℕ) (p r : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
    (K.cost c, K.arrival N dep) = x}

end ZenoFront
