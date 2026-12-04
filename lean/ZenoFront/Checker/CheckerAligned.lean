/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Checker.CheckerV2
public import ZenoFront.Aligned.AlignedDomination

/-!
# The v2 checker on certificates that rest on Theorem 5.12 (Theorem 8.8)

A certificate of format v2 may list the assumption `T+AL` in place of `A1-NS`: the hub triangles
(T) (`Network.ATriHub2`) for aligned durations (`Network.Aligned`). The two halves are treated
differently, because a certificate holds the durations to the hubs and not the central table:

* **alignment is tested.** `Cert2.check` computes `Cert2.aligned` from the durations `d` and `d̄`
  of the certificate, and rejects a certificate that lists `T+AL` with a crossed pair of cities
  (`Cert2.check_eq_false_of_crossed`);
* **(T) is assumed.** It is a property of the central table, so the soundness theorem
  quantifies over the tables that satisfy it, as `Cert2.check_sound_A1NS` does for (A1-NS).

Theorem 5.12 (`schedDominated_of_aligned`) then gives schedulable domination, which is all that
the `roles`, `lagrangian`, `balanced` and `search` bounds of the checker use
(`Cert2.check_sound_of_schedDominated`, CheckerV2.lean). This file is separate from
CheckerV2.lean so that the checker of the other certificates does not import the proof of
Theorem 5.12.

## Main results

* `ZenoFront.Cert2.network_aligned_of_check`: an accepted certificate that lists `T+AL` is the
  certificate of an aligned instance, whatever the central table.
* `ZenoFront.Cert2.check_sound_aligned` (**Theorem 8.8**): if `check` accepts a certificate that
  lists `T+AL`, its points are the Pareto front of the feasible plans for every central table
  that satisfies (T).
* `ZenoFront.Cert2.check_sound_aligned_ATri`: in particular for every table that satisfies (AΔ).
* `ZenoFront.Cert2.check_sound_listed`: for any accepted certificate, the points are the front
  for every central table that satisfies the assumptions it lists, (A1-NS) for `A1-NS` and (T)
  for `T+AL` and for `T`.
* `ZenoFront.Cert2.check_sound_price` (**Theorem 8.10(c)**): for any accepted certificate, in
  particular one that uses `price`, the points are the front for every central table that
  satisfies (T), and (A1-NS) if the certificate lists `A1-NS`.
-/

@[expose] public section

namespace ZenoFront

namespace Cert2

variable (C : Cert2)

/-- An accepted certificate that lists `T+AL` is the certificate of an aligned instance, whatever
the central table: the checker has tested that no pair of cities is crossed. -/
theorem network_aligned_of_check (h : C.check = true)
    (hAL : C.assumptions.contains "T+AL" = true) (dc : Fin C.n → Fin C.n → ℕ) :
    (C.network dc).Aligned :=
  (C.aligned_iff dc).mp (C.aligned_of_check h hAL)

/-- **Theorem 8.8 (v2 checker, aligned certificates).** If `check` accepts a certificate that
lists `T+AL`, its points are exactly the Pareto front of every feasible plan, for every table
`dc` of central flight durations that satisfies the hub triangles (T). The checker has tested
that the durations are aligned (`aligned_of_check`), so Theorem 5.12 gives schedulable
domination, which the `roles`, `lagrangian`, `balanced` and `search` bounds need. The table may
violate (A1-NS). -/
theorem check_sound_aligned (h : C.check = true) (hAL : C.assumptions.contains "T+AL" = true)
    (dc : Fin C.n → Fin C.n → ℕ) (hT : (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_of_schedDominated h dc (fun _ =>
    schedDominated_of_aligned hT (C.network_aligned_of_check h hAL dc) (C.le_of_check h))
    fun _ => hT

/-- **Theorem 8.8 under (AΔ)**, which implies (T). -/
theorem check_sound_aligned_ATri (h : C.check = true)
    (hAL : C.assumptions.contains "T+AL" = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATri) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_aligned h hAL dc hT.hub2

/-- **Theorem 8.8, minimal-elements form.** -/
theorem check_sound_aligned_minimal (h : C.check = true)
    (hAL : C.assumptions.contains "T+AL" = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATriHub2) (x : ℕ × ℕ) :
    x ∈ C.front ↔ Minimal (· ∈ achievable (C.network dc) C.c C.t C.p) x :=
  (C.check_sound_aligned h hAL dc hT).mem_iff_minimal x

/-- **Soundness of the v2 checker, for the assumptions a certificate lists.** If `check` accepts
a certificate, its points are exactly the Pareto front of every feasible plan, for every table
`dc` of central flight durations that satisfies (A1-NS) if the certificate lists `A1-NS` and the
hub triangles (T) if it lists `T+AL` or `T`; so for **every** table if it lists none of them. If
it lists `A1-NS` and `T+AL`, either assumption suffices (`check_sound_A1NS`,
`check_sound_aligned`). -/
theorem check_sound_listed (h : C.check = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hA : C.assumptions.contains "A1-NS" = true → (C.network dc).A1NS)
    (hT : C.assumptions.contains "T+AL" = true → (C.network dc).ATriHub2)
    (hW : C.assumptions.contains "T" = true → (C.network dc).ATriHub2) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front := by
  by_cases hAL : C.assumptions.contains "T+AL" = true
  · exact C.check_sound_aligned h hAL dc (hT hAL)
  · exact C.check_sound h (Bool.eq_false_iff.mpr hAL) dc hA hW

/-- **Theorem 8.10(c) (v2 checker, the price bound).** If `check` accepts a certificate, its
points are exactly the Pareto front of every feasible plan, for every table `dc` of central flight
durations that satisfies the hub triangles (T), and (A1-NS) if the certificate lists `A1-NS`.
A certificate that uses `price` lists `T` or `T+AL` (`price_of_check`,
`fastest_price_of_check`); its bounds are checked on the least table that (T) allows, so they hold
for every such table (`Network.ATriHub2.priceBounded`), and also under (A1-NS)
(`check_sound_A1NS`). -/
theorem check_sound_price (h : C.check = true) (dc : Fin C.n → Fin C.n → ℕ)
    (hT : (C.network dc).ATriHub2)
    (hA : C.assumptions.contains "A1-NS" = true → (C.network dc).A1NS) :
    IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front :=
  C.check_sound_listed h dc hA (fun _ => hT) fun _ => hT

end Cert2

end ZenoFront
