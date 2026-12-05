/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.ConfigPlan

/-!
# Under (AΔ) the way of a configuration is a shortest route

Under the triangle inequality (`Network.ATri`) a route of flights from `a` to `b` lasts at least
as long as the direct flight, and a route from `C_I` to `C_G` at least `d z + d̄ z` for the city
`z` of its first landing. These are the two facts that Theorem 3.2(b) of the thread paper takes
from the flow paper (its Lemma 2.1 and (N8)). They are proved with two potentials: the duration
of the flight *to* a city (`Network.toward`), which decreases by at most the duration along every
flight, and the duration of the flight *from* a city (`Network.away`), which increases by at most
the duration.

## Main definitions

* `ZenoFront.Network.Positive`: every flight between two different locations lasts at least `1`.
* `ZenoFront.Network.toward`, `ZenoFront.Network.away`: the durations of the flights to and from
  a city.

## Main results

* `ZenoFront.Network.ATri.hop_add_le_endTime`: a route from `a` to `b` lasts at least
  `Network.hop z a b`, the duration of the way of a thread configuration, where `z` is the city
  of its first landing.
* `ZenoFront.hopLandings_le_routeLandings`: the landings of that way are among those of the
  route.
-/

@[expose] public section

namespace ZenoFront

variable {n t : ℕ}

/-- Every flight between two different locations lasts at least `1`. (The flights from a city
to itself, of duration `dc x x`, are not constrained.) -/
def Network.Positive (N : Network n) : Prop :=
  ∀ a b : Loc n, a ≠ b → ∀ τ, N.duration a b = some τ → 0 < τ

/-- **The flights of duration `0` between two different locations form no closed walk**: some
rank of the locations increases along each of them. (The flights from a city to itself are not
constrained.) -/
def Network.ZeroAcyclic (N : Network n) : Prop :=
  ∃ ρ : Loc n → ℕ, ∀ a b : Loc n, a ≠ b → N.duration a b = some 0 → ρ a < ρ b

/-- A network whose flights between different locations last at least `1` has no flight of
duration `0` between them. -/
theorem Network.Positive.zeroAcyclic {N : Network n} (h : N.Positive) : N.ZeroAcyclic :=
  ⟨fun _ => 0, fun a b hab h0 => absurd (h a b hab 0 h0) (lt_irrefl 0)⟩

/-- The duration of the flight to the city `b` (`0` from `b` itself). -/
def Network.toward (N : Network n) (b : Fin n) : Loc n → ℕ
  | .ci => N.d b
  | .cg => N.dbar b
  | .city x => if x = b then 0 else N.dc x b

/-- The duration of the flight from the city `a` (`0` to `a` itself). -/
def Network.away (N : Network n) (a : Fin n) : Loc n → ℕ
  | .ci => N.d a
  | .cg => N.dbar a
  | .city x => if x = a then 0 else N.dc a x

variable {N : Network n}

theorem Network.toward_eq_duration {b : Fin n} {x : Loc n} (h : x ≠ .city b) :
    N.duration x (.city b) = some (N.toward b x) := by
  rcases x with _ | x | _
  · rfl
  · have : x ≠ b := fun h' => h (by rw [h'])
    simp [Network.duration, Network.toward, this]
  · rfl

theorem Network.away_eq_duration {a : Fin n} {x : Loc n} (h : x ≠ .city a) :
    N.duration (.city a) x = some (N.away a x) := by
  rcases x with _ | x | _
  · rfl
  · have : x ≠ a := fun h' => h (by rw [h'])
    simp [Network.duration, Network.away, this]
  · rfl

/-- Under (AΔ), the duration of the flight to `b` decreases by at most the duration along a
flight. -/
theorem Network.ATri.toward_le (hA : N.ATri) (b : Fin n) {x y : Loc n} {δ : ℕ}
    (h : N.duration x y = some δ) : N.toward b x ≤ δ + N.toward b y := by
  by_cases hx : x = .city b
  · subst hx
    simp [Network.toward]
  by_cases hy : y = .city b
  · subst hy
    rw [Network.toward_eq_duration hx] at h
    obtain rfl := Option.some.inj h
    exact Nat.le_add_right _ _
  · exact hA x y (.city b) hx _ _ _ (Network.toward_eq_duration hx) h
      (Network.toward_eq_duration hy)

/-- Under (AΔ), the duration of the flight from `a` increases by at most the duration along a
flight. -/
theorem Network.ATri.away_le (hA : N.ATri) (a : Fin n) {x y : Loc n} {δ : ℕ}
    (h : N.duration x y = some δ) : N.away a y ≤ N.away a x + δ := by
  by_cases hy : y = .city a
  · subst hy
    simp [Network.away]
  by_cases hx : x = .city a
  · subst hx
    rw [Network.away_eq_duration hy] at h
    obtain rfl := Option.some.inj h
    exact Nat.le_add_left _ _
  · exact hA (.city a) x y (Ne.symm hy) _ _ _ (Network.away_eq_duration hy)
      (Network.away_eq_duration hx) h

/-- Under (AΔ), a route to the city `b` lasts at least as long as the flight to `b`. -/
theorem Network.ATri.toward_add_le_endTime (hA : N.ATri) (b : Fin n) :
    ∀ (L : List (Leg n t)) (x : Loc n) (τ : ℕ), (∀ ℓ ∈ L, Flies N ℓ) → IsRoute x τ L →
    τ + N.toward b x ≤ endTime τ L + N.toward b (finalLoc x L)
  | [], _, _, _, _ => le_rfl
  | ℓ :: L, x, τ, hfl, hr => by
    obtain ⟨δ, hδ, harr⟩ := hfl ℓ List.mem_cons_self
    obtain ⟨rfl, hτ, hr'⟩ := hr
    have ih := hA.toward_add_le_endTime b L ℓ.dst ℓ.arr
      (fun m hm => hfl m (List.mem_cons_of_mem _ hm)) hr'
    have := hA.toward_le b hδ
    rw [endTime_cons, finalLoc_cons]
    omega

/-- Under (AΔ), a route from the city `a` lasts at least as long as the flight from `a` to its
end. -/
theorem Network.ATri.away_add_le_endTime (hA : N.ATri) (a : Fin n) :
    ∀ (L : List (Leg n t)) (x : Loc n) (τ σ : ℕ), (∀ ℓ ∈ L, Flies N ℓ) → IsRoute x τ L →
    σ + N.away a x ≤ τ → σ + N.away a (finalLoc x L) ≤ endTime τ L
  | [], _, _, _, _, _, h => h
  | ℓ :: L, x, τ, σ, hfl, hr, h => by
    obtain ⟨δ, hδ, harr⟩ := hfl ℓ List.mem_cons_self
    obtain ⟨rfl, hτ, hr'⟩ := hr
    have := hA.away_le a hδ
    exact hA.away_add_le_endTime a L ℓ.dst ℓ.arr σ
      (fun m hm => hfl m (List.mem_cons_of_mem _ hm)) hr' (by omega)

/-- **Under (AΔ) a way of a configuration is a shortest route.** A route of flights from `a`,
other than `C_G`, to `b`, other than `C_I`, lasts at least `Network.hop z a b`: nothing if
`a = b`, the direct flight if there is one, and `d z + d̄ z` from `C_I` to `C_G`, for the city
`z` of its first landing. -/
theorem Network.ATri.hop_add_le_endTime (hA : N.ATri) {L : List (Leg n t)} {a b : Loc n} {τ : ℕ}
    (hfl : ∀ ℓ ∈ L, Flies N ℓ) (hr : IsRoute a τ L) (hfin : finalLoc a L = b) (ha : a ≠ .cg)
    (hb : b ≠ .ci) (z : Fin n)
    (hz : a = .ci → b = .cg → ∃ ℓ rest, L = ℓ :: rest ∧ ℓ.dst = .city z) :
    τ + N.hop z a b ≤ endTime τ L := by
  unfold Network.hop
  split_ifs with hab
  · exact le_endTime L a τ hr fun ℓ hℓ => by
      obtain ⟨δ, -, h⟩ := hfl ℓ hℓ
      omega
  rcases b with _ | y | _
  · exact absurd rfl hb
  · -- to a city: the flight to it
    have := hA.toward_add_le_endTime y L a τ hfl hr
    rw [hfin] at this
    rw [Network.toward_eq_duration hab]
    simpa [Network.toward] using this
  · rcases a with _ | x | _
    · -- from `C_I` to `C_G`: the first landing
      obtain ⟨ℓ, rest, rfl, hdst⟩ := hz rfl rfl
      obtain ⟨δ, hδ, harr⟩ := hfl ℓ List.mem_cons_self
      obtain ⟨hsrc, hτ, hr'⟩ := hr
      rw [hsrc, hdst] at hδ
      rw [hdst] at hr'
      rw [finalLoc_cons, hdst] at hfin
      have := hA.away_add_le_endTime z rest (.city z) ℓ.arr ℓ.arr
        (fun m hm => hfl m (List.mem_cons_of_mem _ hm)) hr' (by simp [Network.away])
      rw [hfin] at this
      have hδ' : δ = N.d z := (Option.some.inj hδ).symm
      simp only [Network.duration, endTime_cons, Network.away] at this ⊢
      omega
    · -- from a city to `C_G`: the flight from it
      have := hA.away_add_le_endTime x L (.city x) τ τ hfl hr (by simp [Network.away])
      rw [hfin] at this
      simpa [Network.duration, Network.away] using this
    · exact absurd rfl ha

/-- A route that ends in a city other than its origin lands there. -/
theorem mem_routeLandings_of_finalLoc {y : Fin n} : ∀ (L : List (Leg n t)) (x : Loc n),
    finalLoc x L = .city y → x ≠ .city y → y ∈ routeLandings L
  | [], _, h, hx => absurd h hx
  | ℓ :: L, _, h, _ => by
    rw [finalLoc_cons] at h
    by_cases hd : ℓ.dst = .city y
    · exact mem_routeLandings.mpr ⟨ℓ, List.mem_cons_self, hd⟩
    · obtain ⟨m, hm, hmd⟩ := mem_routeLandings.mp (mem_routeLandings_of_finalLoc L ℓ.dst h hd)
      exact mem_routeLandings.mpr ⟨m, List.mem_cons_of_mem _ hm, hmd⟩

/-- **The landings of a way are among those of a route between the same locations**: the last
landing of the route if it ends in a city, its first landing from `C_I` to `C_G`. -/
theorem hopLandings_le_routeLandings {L : List (Leg n t)} {a b : Loc n}
    (hfin : finalLoc a L = b) (z : Fin n)
    (hz : a = .ci → b = .cg → ∃ ℓ rest, L = ℓ :: rest ∧ ℓ.dst = .city z) :
    hopLandings z a b ≤ routeLandings L := by
  unfold hopLandings
  split_ifs with hab
  · exact Multiset.zero_le _
  rcases b with _ | y | _
  · rcases a with _ | x | _ <;> simp
  · have := mem_routeLandings_of_finalLoc L a hfin hab
    rcases a with _ | x | _ <;> simpa using this
  · rcases a with _ | x | _
    · obtain ⟨ℓ, rest, rfl, hdst⟩ := hz rfl rfl
      simpa using mem_routeLandings.mpr ⟨ℓ, List.mem_cons_self, hdst⟩
    · simp
    · simp

end ZenoFront
