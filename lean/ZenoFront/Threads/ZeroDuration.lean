/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.FiniteExamples

/-!
# An instance with a flight of duration `0`

Theorem 5.24(b) of the note (thread paper: 3.2(b)) asks that every flight between two different
locations lasts at least `1`. The proof on legs needs less: the flights of duration `0` between
different locations must form no closed walk (`Network.ZeroAcyclic`). This file checks that the
weaker hypothesis covers an instance that the stronger one excludes.

The network has two cities at `2` from both hubs, a flight of duration `0` from the first to
the second and of duration `1` back. It satisfies (AΔ), it is not `Network.Positive`, and it is
`Network.ZeroAcyclic`. The kernel computes its front for one plane and two passengers from the
list of the thread configurations.
-/

@[expose] public section

namespace ZenoFront.ThreadExamples

/-- `Network.ZeroAcyclic` from the finitely many flights of a network and a rank. -/
theorem zeroAcyclic_of_forall_mem {n : ℕ} {N : Network n} (ρ : Loc n → ℕ)
    (h : ∀ a ∈ allLocs n, ∀ b ∈ allLocs n, a ≠ b → N.duration a b = some 0 → ρ a < ρ b) :
    N.ZeroAcyclic :=
  ⟨ρ, fun a b hab h0 => h a (mem_allLocs a) b (mem_allLocs b) hab h0⟩

namespace ZeroFlight

/-- Two cities at `2` from both hubs; the flight from the first to the second lasts `0`, the
flight back lasts `1`. -/
def net : Network 2 :=
  ⟨ofList [2, 2], ofList [2, 2], fun i j => if i = 0 ∧ j = 1 then 0 else if i = 1 ∧ j = 0 then 1
    else 0⟩

/-- The costs. -/
def c : Fin 2 → ℕ := ofList [1, 2]

theorem net_aTri : net.ATri := aTri_of_forall_mem (by decide +kernel)

/-- The flight from the first city to the second lasts `0`. -/
theorem net_not_positive : ¬net.Positive := fun h =>
  absurd (h (.city 0) (.city 1) (by decide) 0 rfl) (lt_irrefl 0)

/-- The rank `1` at the second city and `0` elsewhere increases along the flight of duration
`0`. -/
theorem net_zeroAcyclic : net.ZeroAcyclic :=
  zeroAcyclic_of_forall_mem (fun a => if a = .city 1 then 1 else 0) (by decide +kernel)

set_option maxRecDepth 1000000 in
/-- The front of the `224` thread configurations for one plane and one route, evaluated by the
kernel. -/
theorem threadFront_one : threadFront net c 1 1 = [(3, 12)] := by decide +kernel

/-- **The front of an instance with a flight of duration `0`**, for one plane and two
passengers, obtained from the family of thread configurations. -/
theorem isParetoFront_one : IsParetoFront (achievable net c (1 + 1) 1) [(3, 12)] :=
  threadFront_one ▸ isParetoFront_achievable_threadFront_of_zeroAcyclic net_aTri net_zeroAcyclic c

end ZeroFlight

end ZenoFront.ThreadExamples
