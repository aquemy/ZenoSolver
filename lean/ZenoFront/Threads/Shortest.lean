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
`z` of its first landing. These are step B6 of Theorem 5.24(b) of the note, and the two facts
that Theorem 3.2(b) of the thread paper takes from the flow paper (its Lemma 2.1 and (N8)). They
are proved with two potentials: the duration of the flight *to* a city (`Network.toward`), which
decreases by at most the duration along every flight, and the duration of the flight *from* a city
(`Network.away`), which increases by at most the duration.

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

/-- **Every way of a thread configuration is a shortest route**: a route of flights from `a`,
other than `C_G`, to `b`, other than `C_I`, lasts at least `Network.hop z a b`, where `z` is the
city of its first landing. This is what Theorem 5.24(b) of the note (thread paper: 3.2(b)) uses of
the triangle inequality. -/
def Network.WayShortest (N : Network n) : Prop :=
  ∀ (t : ℕ) (L : List (Leg n t)) (a b : Loc n) (τ : ℕ) (z : Fin n), (∀ ℓ ∈ L, Flies N ℓ) →
    IsRoute a τ L → finalLoc a L = b → a ≠ .cg → b ≠ .ci →
    (a = .ci → b = .cg → ∃ ℓ rest, L = ℓ :: rest ∧ ℓ.dst = .city z) →
    τ + N.hop z a b ≤ endTime τ L

/-- (AΔ) implies that every way is a shortest route. -/
theorem Network.ATri.wayShortest (hA : N.ATri) : N.WayShortest :=
  fun _ _ _ _ _ z hfl hr hfin ha hb hz => hA.hop_add_le_endTime hfl hr hfin ha hb z hz

/-- **What "every way is a shortest route" says of a triangle**: the triangle inequality for
the flights `a → b` that neither leave `C_G` nor arrive in `C_I`. -/
theorem Network.WayShortest.le_add (hW : N.WayShortest) {a x b : Loc n} {u v w : ℕ}
    (hab : a ≠ b) (ha : a ≠ .cg) (hb : b ≠ .ci) (h₁ : N.duration a b = some u)
    (h₂ : N.duration a x = some v) (h₃ : N.duration x b = some w) : u ≤ v + w := by
  obtain ⟨z⟩ : Nonempty (Fin n) := by
    rcases a with _ | i | _
    · rcases b with _ | j | _
      · exact absurd rfl hb
      · exact ⟨j⟩
      · cases h₁
    · exact ⟨i⟩
    · exact absurd rfl ha
  have h := hW 0 [⟨a, x, 0, v, none⟩, ⟨x, b, v, v + w, none⟩] a b 0 z
    (by
      intro ℓ hℓ
      rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact ⟨v, h₂, by simp⟩
      · obtain rfl := List.mem_singleton.mp hℓ
        exact ⟨w, h₃, rfl⟩)
    ⟨rfl, le_rfl, rfl, le_rfl, trivial⟩ rfl ha hb
    (fun ha' hb' => by
      rw [ha', hb'] at h₁
      cases h₁)
  simp only [Network.hop, hab, ↓reduceIte, h₁, endTime_cons, endTime_nil] at h
  omega

/-- The halves of the hub triangles (T) that "every way is a shortest route" gives: the flight
from `C_I` to a city and the flight from a city to `C_G` are no longer than through another
city. -/
theorem Network.WayShortest.hub_half (hW : N.WayShortest) (i j : Fin n) :
    N.d j ≤ N.d i + N.dc i j ∧ N.dbar i ≤ N.dc i j + N.dbar j := by
  by_cases hij : i = j
  · subst hij
    exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  · exact ⟨hW.le_add (a := .ci) (x := .city i) (b := .city j) (by simp) (by simp) (by simp)
        rfl rfl rfl,
      hW.le_add (a := .city i) (x := .city j) (b := .cg) (by simp) (by simp) (by simp)
        rfl rfl rfl⟩

/-- With a symmetric central table the duration of a flight does not depend on its direction. -/
theorem Network.duration_comm (hs : ∀ i j, N.dc i j = N.dc j i) (a b : Loc n) :
    N.duration a b = N.duration b a := by
  rcases a with _ | i | _ <;> rcases b with _ | j | _ <;> simp [Network.duration, hs]

/-- **With a symmetric central table, "every way is a shortest route" is (AΔ)**: the weaker
hypothesis gains nothing there. -/
theorem Network.WayShortest.aTri_of_symm (hW : N.WayShortest)
    (hs : ∀ i j, N.dc i j = N.dc j i) : N.ATri := by
  intro a x b hab u v w h₁ h₂ h₃
  by_cases ha : a = .cg
  · subst ha
    rw [N.duration_comm hs] at h₁ h₂ h₃
    have := hW.le_add (Ne.symm hab) (Ne.symm hab) (by simp) h₁ h₃ h₂
    omega
  by_cases hb : b = .ci
  · subst hb
    rw [N.duration_comm hs] at h₁ h₂ h₃
    have := hW.le_add (Ne.symm hab) (by simp) hab h₁ h₃ h₂
    omega
  · exact hW.le_add hab ha hb h₁ h₂ h₃

/-- A function that decreases by at most the duration along every flight bounds the duration of
a route from below. -/
theorem add_le_endTime_of_potential (φ : Loc n → ℕ)
    (hφ : ∀ x y δ, N.duration x y = some δ → φ x ≤ δ + φ y) :
    ∀ (L : List (Leg n t)) (x : Loc n) (τ : ℕ), (∀ ℓ ∈ L, Flies N ℓ) → IsRoute x τ L →
    τ + φ x ≤ endTime τ L + φ (finalLoc x L)
  | [], _, _, _, _ => le_rfl
  | ℓ :: L, x, τ, hfl, hr => by
    obtain ⟨δ, hδ, harr⟩ := hfl ℓ List.mem_cons_self
    obtain ⟨rfl, hτ, hr'⟩ := hr
    have ih := add_le_endTime_of_potential φ hφ L ℓ.dst ℓ.arr
      (fun m hm => hfl m (List.mem_cons_of_mem _ hm)) hr'
    have := hφ _ _ _ hδ
    rw [endTime_cons, finalLoc_cons]
    omega

/-- **A certificate that every way is a shortest route**: for every location `b` a function
`ψ b`, `0` at `b`, that decreases by at most the duration along every flight, is at least the
duration of every flight to `b` that does not leave `C_G`, and at least `d̄ z` at every city
`z` for `b = C_G`. (The distances to `b` are such functions when the hypothesis holds.) -/
theorem Network.wayShortest_of_potential (ψ : Loc n → Loc n → ℕ)
    (hstep : ∀ b x y δ, N.duration x y = some δ → ψ b x ≤ δ + ψ b y) (hself : ∀ b, ψ b b = 0)
    (hdir : ∀ a b u, a ≠ .cg → b ≠ .ci → N.duration a b = some u → u ≤ ψ b a) :
    N.WayShortest := by
  intro t L a b τ z hfl hr hfin ha hb hz
  have key := add_le_endTime_of_potential (ψ b) (hstep b) L a τ hfl hr
  rw [hfin, hself] at key
  unfold Network.hop
  split_ifs with hab
  · exact le_endTime L a τ hr fun ℓ hℓ => by
      obtain ⟨δ, -, h⟩ := hfl ℓ hℓ
      omega
  rcases b with _ | y | _
  · exact absurd rfl hb
  · have := hdir a (.city y) _ ha hb (Network.toward_eq_duration hab)
    rw [Network.toward_eq_duration hab]
    dsimp only
    omega
  · rcases a with _ | x | _
    · obtain ⟨ℓ, rest, rfl, hdst⟩ := hz rfl rfl
      obtain ⟨δ, hδ, harr⟩ := hfl ℓ List.mem_cons_self
      obtain ⟨hsrc, hτ, hr'⟩ := hr
      rw [hsrc, hdst] at hδ
      rw [hdst] at hr'
      rw [finalLoc_cons, hdst] at hfin
      have h₁ := add_le_endTime_of_potential (ψ .cg) (hstep .cg) rest (.city z) ℓ.arr
        (fun m hm => hfl m (List.mem_cons_of_mem _ hm)) hr'
      rw [hfin, hself] at h₁
      have h₂ := hdir (.city z) .cg _ (by simp) (by simp) rfl
      have hδ' : δ = N.d z := (Option.some.inj hδ).symm
      simp only [Network.duration, endTime_cons] at h₂ ⊢
      omega
    · have := hdir (.city x) .cg _ ha hb rfl
      simp only [Network.duration] at this ⊢
      omega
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
