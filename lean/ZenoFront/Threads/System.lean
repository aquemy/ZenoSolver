/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Config
public import ZenoFront.Aligned.LegSystem
public import ZenoFront.Extensions.Graph

/-!
# Thread systems on legs (Definition 1.1 of the thread paper, on legs)

The thread paper states its Definition 1.1 on the time-expanded network: a thread is a path of
the residual graph of the plane flow, and `r` threads satisfy a packing condition on every arc.
Here the same notion is stated on legs that keep their identity
(`doc/theory/thread-configurations-lean.md`, §3.1).

A *system* (`ThreadSys`) is a family of legs, some of them *live*, a partial injection `succ`,
the next leg of the plane, and the `p` first legs of the planes. A *stop* is a leg with a next
leg: the plane arrives by the leg and leaves by the next one. A *step* (`ThreadSys.Step`) from a
stop `x`, with next leg `o`, to a stop `y` is a *flight*, `y = o` (the thread flies `o`, which is
then empty), or a *wait back*: `y` arrives where `o` leaves, no later than it leaves (a
passenger brought by `y` waits for the plane of `x`). A *thread* is a list of stops, each
followed by a step, from `C_G` to `C_I`, and **no stop occurs in two threads or twice in one**:
this is the packing condition, in a form that lists of stops keep when they lose elements.

`ThreadSys.Base` holds every condition except that the next leg of a plane leaves where the leg
arrives, no earlier (`ThreadSys.LinkedAt`), so that a move may break that condition at one stop
and restore it later; `ThreadSys.OK` is both.

## Main definitions

* `ZenoFront.ThreadSys`, `ZenoFront.ThreadSys.Step`, `ZenoFront.ThreadSys.Base`,
  `ZenoFront.ThreadSys.OK`: thread systems on legs.
* `ZenoFront.ThreadSys.landings`: the central landings of the live legs.
* `ZenoFront.ThreadSys.track`: the legs of a plane, in order.

## Main results

* `ZenoFront.ThreadSys.OK.onTrack`: every live leg is a leg of a plane (the time increases along
  `succ`, so there is no closed part).
* `ZenoFront.ThreadSys.OK.isRoute_track`, `ZenoFront.ThreadSys.OK.finalLoc_track`: the legs of a
  plane form a route from `C_I` to `C_G`.
* `ZenoFront.ThreadSys.OK.exists_mem_track`, `ZenoFront.ThreadSys.OK.track_inj`: every live leg is
  on the track of one plane.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p r : ℕ} {ι : Type}

/-- Legs that follow one another, each leaving where the previous one arrives, no earlier, form
a route. -/
theorem isRoute_map_of_isChain (leg : ι → Leg n t) : ∀ (a : ι) (L : List ι) (τ : ℕ),
    (a :: L).IsChain (fun x y => (leg x).dst = (leg y).src ∧ (leg x).arr ≤ (leg y).dep) →
    τ ≤ (leg a).dep → IsRoute (leg a).src τ ((a :: L).map leg)
  | a, [], τ, _, hτ => ⟨rfl, hτ, trivial⟩
  | a, b :: L, τ, h, hτ => by
    obtain ⟨⟨hloc, htime⟩, h'⟩ := List.isChain_cons_cons.mp h
    refine ⟨rfl, hτ, ?_⟩
    rw [hloc]
    exact isRoute_map_of_isChain leg b L _ h' htime

/-- **A thread system on legs**: the legs, the live ones, the next leg of the plane, the first
leg of every plane, and the threads, as lists of stops. -/
structure ThreadSys (n t p r : ℕ) (ι : Type) where
  /-- The legs. -/
  leg : ι → Leg n t
  /-- The legs that the planes fly. -/
  live : Finset ι
  /-- The next leg of the plane. -/
  succ : ι ≃. ι
  /-- The first leg of every plane. -/
  start : Fin p → ι
  /-- The threads: lists of stops. -/
  thread : Fin r → List ι

namespace ThreadSys

variable (S : ThreadSys n t p r ι)

/-- A step of a thread from the stop `x` to the stop `y`: a flight (`y` is the next leg of `x`)
or a wait back (`y` arrives where the next leg of `x` leaves, no later than it leaves). -/
def Step (x y : ι) : Prop :=
  S.succ x = some y ∨
    ∃ o, S.succ x = some o ∧ (S.leg y).dst = (S.leg o).src ∧ (S.leg y).arr ≤ (S.leg o).dep

/-- The next leg of `i` leaves where `i` arrives, no earlier. -/
def LinkedAt (i : ι) : Prop :=
  ∀ j, S.succ i = some j → (S.leg i).dst = (S.leg j).src ∧ (S.leg i).arr ≤ (S.leg j).dep

/-- The conditions on a thread system that the moves never break: the live legs are flights
that arrive by `M`, those of duration `0` form no closed walk, `succ` joins live legs, the live
legs without next leg arrive in `C_G`, those without previous leg are the first legs of the
planes and leave `C_I`, and the threads are lists of stops joined by steps, from `C_G` to `C_I`,
without common stop. -/
structure Base (U : FlightGraph n) (M : ℕ) : Prop where
  /-- Every live leg is a flight. -/
  flies : ∀ i ∈ S.live, GFlies U (S.leg i)
  /-- Every live leg lasts at least `1` or climbs for a rank of the locations: the live legs of
  duration `0` form no closed walk. -/
  pos : ∃ ρ : Loc n → ℕ, ∀ i ∈ S.live,
    (S.leg i).dep < (S.leg i).arr ∨ ρ (S.leg i).src < ρ (S.leg i).dst
  /-- Every live leg arrives by `M`. -/
  bound : ∀ i ∈ S.live, (S.leg i).arr ≤ M
  /-- `succ` joins live legs. -/
  succ_live : ∀ i j, S.succ i = some j → i ∈ S.live ∧ j ∈ S.live
  /-- A live leg without next leg arrives in `C_G`. -/
  sink : ∀ i ∈ S.live, S.succ i = none → (S.leg i).dst = .cg
  /-- The live legs without previous leg are the first legs of the planes. -/
  source : ∀ j ∈ S.live, S.succ.symm j = none ↔ ∃ k, S.start k = j
  /-- Two planes have different first legs. -/
  start_inj : Function.Injective S.start
  /-- The first leg of a plane is live. -/
  start_live : ∀ k, S.start k ∈ S.live
  /-- The first leg of a plane leaves `C_I`. -/
  start_ci : ∀ k, (S.leg (S.start k)).src = .ci
  /-- The elements of a thread are stops. -/
  stop : ∀ κ, ∀ x ∈ S.thread κ, (S.succ x).isSome
  /-- Two consecutive stops of a thread are joined by a step. -/
  chain : ∀ κ, (S.thread κ).IsChain S.Step
  /-- A thread starts at `C_G`. -/
  head : ∀ κ, ∃ x, (S.thread κ).head? = some x ∧ (S.leg x).dst = .cg
  /-- A thread ends at `C_I`: the plane of its last stop leaves from there. -/
  last : ∀ κ, ∃ x o, (S.thread κ).getLast? = some x ∧ S.succ x = some o ∧ (S.leg o).src = .ci
  /-- No stop is in two threads, or twice in one. -/
  nodup : ((List.finRange r).flatMap S.thread).Nodup

/-- **A sound thread system**: the conditions of `Base`, and every leg is followed by a leg that
leaves where it arrives, no earlier. -/
structure OK (U : FlightGraph n) (M : ℕ) : Prop extends S.Base U M where
  /-- The next leg of a plane leaves where the leg arrives, no earlier. -/
  linked : ∀ i, S.LinkedAt i

/-- The central landings of the live legs. -/
def landings : Multiset (Fin n) := ∑ i ∈ S.live, (S.leg i).dst.cities

/-- The number of stops of the threads. -/
def size : ℕ := ∑ κ, (S.thread κ).length

/-- The total time by which the departures of the live legs are before `M`. -/
def slack (M : ℕ) : ℕ := ∑ i ∈ S.live, (M - (S.leg i).dep)

/-- The legs of plane `k`, in order. -/
noncomputable def track [Fintype ι] (k : Fin p) : List ι := walk S.succ (S.start k)

variable {S} {U : FlightGraph n} {M : ℕ}

theorem Base.live_of_mem_thread (h : S.Base U M) {κ : Fin r} {x : ι} (hx : x ∈ S.thread κ) :
    x ∈ S.live := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (h.stop κ x hx)
  exact (h.succ_live x o ho).1

theorem Base.thread_nodup (h : S.Base U M) (κ : Fin r) : (S.thread κ).Nodup :=
  (List.nodup_flatMap.mp h.nodup).1 κ (List.mem_finRange κ)

/-- A stop is in one thread. -/
theorem Base.thread_inj (h : S.Base U M) {κ κ' : Fin r} {x : ι} (hx : x ∈ S.thread κ)
    (hx' : x ∈ S.thread κ') : κ = κ' := by
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint S.thread) := ⟨fun _ _ h => h.symm⟩
  exact List.disjoint_left.mp ((List.nodup_flatMap.mp h.nodup).2.forall (List.mem_finRange κ)
    (List.mem_finRange κ') hne) hx hx'

/-- A live leg does not arrive before it leaves. -/
theorem Base.dep_le_arr (h : S.Base U M) {i : ι} (hi : i ∈ S.live) :
    (S.leg i).dep ≤ (S.leg i).arr := by
  obtain ⟨τ, -, harr⟩ := h.flies i hi
  omega

/-- A rank of the locations is bounded. -/
theorem rank_le_sum (ρ : Loc n → ℕ) (a : Loc n) :
    ρ a ≤ ρ .ci + ρ .cg + ∑ x : Fin n, ρ (.city x) := by
  rcases a with _ | x | _
  · omega
  · have := Finset.single_le_sum (f := fun x : Fin n => ρ (.city x)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
    omega
  · omega

/-- **A key that increases along `succ`**: the arrival, then the rank of the destination. The
time does not decrease along `succ`, and a leg of duration `0` climbs for the rank. -/
theorem OK.exists_key (h : S.OK U M) :
    ∃ key : ι → ℕ, ∀ i j, S.succ i = some j → key i < key j := by
  obtain ⟨ρ, hρ⟩ := h.pos
  obtain ⟨B, hB⟩ : ∃ B, ∀ a, ρ a ≤ B := ⟨_, rank_le_sum ρ⟩
  refine ⟨fun i => (S.leg i).arr * (B + 1) + ρ (S.leg i).dst, fun i j hij => ?_⟩
  obtain ⟨hloc, htime⟩ := h.linked i j hij
  have hj := (h.succ_live i j hij).2
  have hle := h.dep_le_arr hj
  have hbi := hB (S.leg i).dst
  beta_reduce
  rcases hρ j hj with hlt | hlt
  · have h₁ : ((S.leg i).arr + 1) * (B + 1) ≤ (S.leg j).arr * (B + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₁
    omega
  · have h₁ : (S.leg i).arr * (B + 1) ≤ (S.leg j).arr * (B + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hloc] at hbi ⊢
    omega

/-- A leg is not its own next leg. -/
theorem OK.succ_ne (h : S.OK U M) {i j : ι} (hij : S.succ i = some j) : i ≠ j := by
  obtain ⟨key, hkey⟩ := h.exists_key
  rintro rfl
  exact lt_irrefl _ (hkey i i hij)

/-- **Every live leg is a leg of a plane**: a key increases along `succ`, so no live leg lies on
a closed part. -/
theorem OK.onTrack (h : S.OK U M) (i : ι) : OnTrack S.succ i := by
  obtain ⟨key, hkey⟩ := h.exists_key
  suffices H : ∀ (a : ℕ) (i : ι), key i = a → OnTrack S.succ i from H _ i rfl
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro i ha
    cases hj : S.succ.symm i with
    | none => exact onTrack_of_source hj
    | some j =>
      have hji : S.succ j = some i := S.succ.eq_some_iff.mp hj
      have := hkey j i hji
      exact (ih (key j) (by omega) j rfl).step hji

theorem OK.onTrack_start (h : S.OK U M) (k : Fin p) : OnTrack S.succ (S.start k) :=
  h.onTrack _

variable [Fintype ι]

theorem OK.live_of_mem_track (h : S.OK U M) {k : Fin p} {i : ι} (hi : i ∈ S.track k) :
    i ∈ S.live := by
  have hr : Reach S.succ (S.start k) i := (mem_walk (h.onTrack_start k)).mp hi
  rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨j, -, hji⟩
  · rw [heq]
    exact h.start_live k
  · exact (h.succ_live j i hji).2

/-- Every live leg is on the track of a plane. -/
theorem OK.exists_mem_track (h : S.OK U M) {i : ι} (hi : i ∈ S.live) : ∃ k, i ∈ S.track k := by
  obtain ⟨s, hs, hr⟩ := h.onTrack i
  have hslive : s ∈ S.live := by
    rcases Relation.ReflTransGen.cases_head hr with heq | ⟨j, hsj, -⟩
    · rwa [heq]
    · exact (h.succ_live s j hsj).1
  obtain ⟨k, rfl⟩ := (h.source s hslive).mp hs
  exact ⟨k, (mem_walk (h.onTrack_start k)).mpr hr⟩

/-- A leg is on the track of one plane. -/
theorem OK.track_inj (h : S.OK U M) {k k' : Fin p} {i : ι} (hi : i ∈ S.track k)
    (hi' : i ∈ S.track k') : k = k' :=
  h.start_inj (source_eq_of_mem_walk ((h.source _ (h.start_live k)).mpr ⟨k, rfl⟩)
    ((h.source _ (h.start_live k')).mpr ⟨k', rfl⟩) hi hi')

theorem OK.track_nodup (h : S.OK U M) (k : Fin p) : (S.track k).Nodup :=
  walk_nodup (h.onTrack_start k)

/-- **The legs of a plane form a route from `C_I`.** -/
theorem OK.isRoute_track (h : S.OK U M) (k : Fin p) :
    IsRoute .ci 0 ((S.track k).map S.leg) := by
  have hon := h.onTrack_start k
  obtain ⟨a, L, hL⟩ := List.exists_cons_of_ne_nil (walk_ne_nil hon)
  have ha : a = S.start k := by
    have := walk_head? hon
    rw [hL] at this
    exact Option.some.inj this
  have hch := walk_isChain hon
  unfold track
  rw [hL] at hch ⊢
  have := isRoute_map_of_isChain S.leg a L 0 (hch.imp fun x y hxy => h.linked x y hxy)
    (Nat.zero_le _)
  have hsrc : (S.leg a).src = .ci := by rw [ha, h.start_ci]
  rwa [hsrc] at this

/-- **The legs of a plane end in `C_G`.** -/
theorem OK.finalLoc_track (h : S.OK U M) (k : Fin p) :
    finalLoc .ci ((S.track k).map S.leg) = .cg := by
  have hon := h.onTrack_start k
  obtain ⟨z, hz, hnone⟩ := walk_getLast? hon
  have hne : (S.track k).map S.leg ≠ [] := by simpa [track] using walk_ne_nil hon
  rw [finalLoc_eq_getLast _ _ hne, List.getLast_map (by simpa using hne)]
  have hzmem : z ∈ S.track k := List.mem_of_getLast? hz
  have : (S.track k).getLast (by simpa using hne) = z := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast, ← hz, track]
  rw [this]
  exact h.sink z (h.live_of_mem_track hzmem) hnone

theorem OK.flies_of_mem_track (h : S.OK U M) {k : Fin p} {ℓ : Leg n t}
    (hℓ : ℓ ∈ (S.track k).map S.leg) : GFlies U ℓ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hℓ
  exact h.flies i (h.live_of_mem_track hi)

end ThreadSys

end ZenoFront
